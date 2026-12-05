module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Figuera, "Notarized Agents:
   Receiver-Attested Confidential Receipts for AI Agent Actions", arXiv:2606.04193,
   https://arxiv.org/abs/2606.04193. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Primitives.Hash.SHA2
public import Papers.arxiv_2606_04193.Integrity
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.PPT.Composition
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Data.List.GetD

/-!
# Tamper-Evidence, Integrated-Time Revocation, Deduplication, and Retrieval Completeness

Formalization of Claim 5.4, Section 4.4 integrated-time revocation and additive key rotation,
Section 5.3 compromise damage window, Section 5.5 service replay deduplication and suppression
attack, Section 6 retrieval gap and completeness mechanisms, and Section 7.2 wire-format size
independence from Juan Figuera, "Notarized Agents: Receiver-Attested Confidential Receipts for AI
Agent Actions" (`arXiv:2606.04193`).

## Main definitions

* `ReceiptBindingOutput`, `encReceiptBindingOutput`, `ReceiptTamperAdversary`,
  `receiptBreaksBinding`, `receiptTamperGame`: Claim 5.4 Merkle receipt tamper-evidence game built
  directly on `Cslib.Crypto.merkleVerify` and `Cslib.Crypto.MerklePositionBinding`.
* `WitnessRewriteAdversary`, `witnessRewriteGame`: Claim 5.4 witness-cosigned root immutability
  game against a malicious log operator attempting to silently rewrite the Merkle root.
* `DedupKey`, `dedupKey`, `deduplicateReceipts`: Section 5.5 owner-side service-replay
  deduplication rule (`main.tex:893–897`).
* `sha256Bits`: 256-bit SHA-256 digest serialization via `Cslib.Crypto.SHA2.sha256Bytes`.

## Main results

* `claim_5_4_merkle_modification_collision`, `claim_5_4_merkle_honest_log_collision`,
  `claim_5_4_receipt_tamper_evidence`: Claim 5.4 (`main.tex:854–866`) — modifying or removing a
  logged receipt under a fixed Merkle root yields an explicit hash collision and succeeds only
  with negligible probability under `Cslib.Crypto.HashFamily H`.
* `claim_5_4_witness_root_immutability`: Claim 5.4 (`main.tex:858–860`) — silently rewriting a
  witness-cosigned Merkle checkpoint without an honest witness's signature succeeds only with
  negligible probability under `witnessSig.EUFCMA`.
* `verifyReceipt_preserved_after_rotation`, `verifyReceipt_eq_none_of_revoked`,
  `revocation_resists_backdating`, `historical_receipt_verifiable_after_revocation`,
  `claim_5_3_compromise_damage_window`: Section 4.4 / 5.3 additive rotation, backdating-resistant
  integrated-time revocation, historical record preservation, and bounded compromise window
  `[tCompromise, revokedAt)`.
* `dedupKey_eq_of_service_replay`, `deduplicateReceipts_collapses_replay`,
  `dedupKey_ne_of_different_second`, `AgentStep`, `emittedReceipts`,
  `emittedReceipts_eq_nil_of_all_local`, `suppression_attack_indistinguishable`: Section 5.5 replay
  deduplication and suppression limitation.
* `section_6_retrieval_gap_general`, `section_6_retrieval_gap_ten_of_twenty`,
  `section_6_full_log_audit_complete`, `section_6_multi_log_redundancy_complete`: Section 6
  per-receipt verification vs. set-completeness separation (including a concrete 10-of-20 omission
  witness) plus completeness under full-log audit and multi-log redundancy.
* `receiptBody_encoded_length_independent_of_action_io`: Section 7.2 wire-format size
  independence from raw action input/output lengths under SHA-256 hashing.
-/

public section

namespace Papers.arxiv_2606_04193

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

/-! ### Section 5.4 (Claim 5.4): Tamper-Evidence of the Receipt Set -/

/-- **Claim 5.4 — Deterministic Modification Collision Extraction (`main.tex:854–860`)**:
If two distinct Sello receipt entries `(env₁, t₁) ≠ (env₂, t₂)` both pass `verifyLogInclusion` at
the same leaf position `i` against the same Merkle root and tree depth `d`, then
`extractMerkleCollision` extracts an explicit collision of `H hashKey`. -/
theorem claim_5_4_merkle_modification_collision
    (H : List Bool → List Bool → List Bool) (hashKey : List Bool)
    (witnessSig : WordSignatureScheme) (trustedWitnesses : List (List Bool))
    {env₁ env₂ : SelloEnvelope} {proof₁ proof₂ : LogInclusionProof}
    (hinc₁ : verifyLogInclusion H hashKey witnessSig trustedWitnesses env₁ proof₁ = true)
    (hinc₂ : verifyLogInclusion H hashKey witnessSig trustedWitnesses env₂ proof₂ = true)
    (hroot : proof₁.checkpoint.root = proof₂.checkpoint.root)
    (hdepth : proof₁.checkpoint.treeDepth = proof₂.checkpoint.treeDepth)
    (hidx : proof₁.leafIndex = proof₂.leafIndex)
    (hne : (env₁, proof₁.integratedTime) ≠ (env₂, proof₂.integratedTime)) (n : ℕ) :
    let col := extractMerkleCollision H hashKey
      (logLeaf env₁ proof₁.integratedTime) (logLeaf env₂ proof₂.integratedTime)
      proof₁.leafIndex proof₁.path proof₂.path
    isCollision H (fun _ _ => true) n hashKey col.1 col.2 = true := by
  have hm₁ := ((verifyLogInclusion_eq_true_iff ..).mp hinc₁).2
  have hm₂ := ((verifyLogInclusion_eq_true_iff ..).mp hinc₂).2
  rw [← hroot, ← hdepth, ← hidx] at hm₂
  have hleafNe : logLeaf env₁ proof₁.integratedTime ≠ logLeaf env₂ proof₂.integratedTime :=
    fun heq => hne (logLeaf_injective heq)
  exact isCollision_of_merkleVerify hm₁ hm₂ hleafNe n

/-- **Claim 5.4 — Tamper-Evidence Against an Honest Merkle Log (Modification or Removal)**:
Given an honest Merkle tree over `leaves` storing `logLeaf env integratedTime` at index `i`, if a
malicious log attempts to present any altered or removed leaf `altLeaf ≠ logLeaf env integratedTime`
(for example `altLeaf = []` for removal) with an inclusion proof verifying against the original root
at depth `Nat.clog 2 leaves.length`, then `extractMerkleCollision` yields an explicit collision of
`H hashKey`. -/
theorem claim_5_4_merkle_honest_log_collision
    (H : List Bool → List Bool → List Bool) (hashKey : List Bool)
    {leaves : List (List Bool)} {i integratedTime : ℕ} {env : SelloEnvelope}
    (hleaf : leaves.getD i [] = logLeaf env integratedTime)
    {altLeaf : List Bool} {altPath : List (List Bool)}
    (halt : merkleVerify H hashKey (Nat.clog 2 leaves.length) (merkleRoot H hashKey leaves)
      i altLeaf altPath = true)
    (hne : altLeaf ≠ logLeaf env integratedTime) (n : ℕ) :
    let col := extractMerkleCollision H hashKey altLeaf (leaves.getD i []) i altPath
      (merklePath H hashKey leaves i)
    isCollision H (fun _ _ => true) n hashKey col.1 col.2 = true := by
  have hne' : altLeaf ≠ leaves.getD i [] := by rw [hleaf]; exact hne
  exact isCollision_of_merkleVerify_merklePath rfl halt hne' n

/-- Output of a Sello Merkle receipt tamper-evidence adversary: a root, a unary position, and two
candidate Sello receipt openings `(env, integratedTime, path)` for that position. -/
@[ext]
structure ReceiptBindingOutput where
  /-- Claimed Merkle root. -/
  root : List Bool
  /-- Opened leaf index (encoded in unary, matching `Cslib.Crypto.MerkleBindingOutput`). -/
  position : ℕ
  /-- First candidate Sello envelope. -/
  firstEnv : SelloEnvelope
  /-- First candidate integrated timestamp. -/
  firstTime : ℕ
  /-- Authentication path for `(firstEnv, firstTime)`. -/
  firstPath : List (List Bool)
  /-- Second candidate Sello envelope. -/
  secondEnv : SelloEnvelope
  /-- Second candidate integrated timestamp. -/
  secondTime : ℕ
  /-- Authentication path for `(secondEnv, secondTime)`. -/
  secondPath : List (List Bool)
  deriving DecidableEq, Repr, Inhabited

/-- Tuple representation of `ReceiptBindingOutput`. -/
abbrev ReceiptBindingTuple :=
  (List Bool × ℕ) ×
  ((SelloEnvelope × ℕ) × List (List Bool)) ×
  ((SelloEnvelope × ℕ) × List (List Bool))

/-- Equivalence between `ReceiptBindingOutput` and `ReceiptBindingTuple`. -/
@[expose] def receiptBindingEquiv : ReceiptBindingOutput ≃ ReceiptBindingTuple where
  toFun o := ((o.root, o.position),
    ((o.firstEnv, o.firstTime), o.firstPath),
    ((o.secondEnv, o.secondTime), o.secondPath))
  invFun t := ⟨t.1.1, t.1.2, t.2.1.1.1, t.2.1.1.2, t.2.1.2, t.2.2.1.1, t.2.2.1.2, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical injective encoding of `ReceiptBindingOutput` (with `position` in unary so an efficient
adversary operates on polynomially indexed Merkle trees, matching `encMerkleBindingOutput`). -/
@[expose] def encReceiptBindingOutput : ReceiptBindingOutput ↪ List Bool :=
  encOfEquiv receiptBindingEquiv
    (encPair (encPair encBits encUnary)
      (encPair (encPair (encPair encSelloEnvelope encNat) (encList encBits))
        (encPair (encPair encSelloEnvelope encNat) (encList encBits))))

/-- A Merkle receipt tamper-evidence adversary receives `(n, hashKey)` and outputs two receipt
openings of a single position against a single root. -/
abbrev ReceiptTamperAdversary := ℕ → List Bool → ProbComp ReceiptBindingOutput

/-- Winning predicate for Sello Merkle receipt tamper-evidence: both `(firstEnv, firstTime)` and
`(secondEnv, secondTime)` open position `out.position` against `out.root` at depth
`out.firstPath.length`, and the two receipt entries differ. -/
def receiptBreaksBinding (H : List Bool → List Bool → List Bool) (k : List Bool)
    (out : ReceiptBindingOutput) : Bool :=
  merkleVerify H k out.firstPath.length out.root out.position
      (logLeaf out.firstEnv out.firstTime) out.firstPath &&
    merkleVerify H k out.firstPath.length out.root out.position
      (logLeaf out.secondEnv out.secondTime) out.secondPath &&
    decide ((out.firstEnv, out.firstTime) ≠ (out.secondEnv, out.secondTime))

/-- Asymptotic Sello receipt tamper-evidence experiment against a keyed Merkle log hash `H`. -/
noncomputable def receiptTamperGame (H : List Bool → List Bool → List Bool)
    (adversary : ReceiptTamperAdversary) (n : ℕ) : ProbComp Bool := do
  let k ← BitString.sampleList n
  let out ← adversary n k
  return receiptBreaksBinding H k out

/-- Map a `ReceiptBindingOutput` to a `Cslib.Crypto.MerkleBindingOutput` by encoding each receipt
entry via `logLeaf`. -/
def receiptBindingToMerkleOutput (out : ReceiptBindingOutput) : MerkleBindingOutput :=
  ⟨out.root, out.position,
    ⟨logLeaf out.firstEnv out.firstTime, out.firstPath⟩,
    ⟨logLeaf out.secondEnv out.secondTime, out.secondPath⟩⟩

/-- Reduction from a `ReceiptTamperAdversary` to a `Cslib.Crypto.MerkleBindingAdversary`. -/
def receiptTamperToMerkle (adversary : ReceiptTamperAdversary) : MerkleBindingAdversary :=
  fun n k => receiptBindingToMerkleOutput <$> adversary n k

/-- `receiptTamperToMerkle` preserves uniform strict PPT admissibility. -/
theorem isPPT_receiptTamperToMerkle {adversary : ReceiptTamperAdversary}
    (hadversary : IsPPT encReceiptBindingOutput adversary) :
    IsPPT encMerkleBindingOutput (receiptTamperToMerkle adversary) := by
  have hmap : ComputableInPolyTime receiptBindingToMerkleOutput
      encReceiptBindingOutput encMerkleBindingOutput := by
    let E := encPair (encPair encBits encUnary)
      (encPair (encPair (encPair encSelloEnvelope encNat) (encList encBits))
        (encPair (encPair encSelloEnvelope encNat) (encList encBits)))
    have hfields : ComputableInPolyTime receiptBindingEquiv encReceiptBindingOutput E :=
      ComputableInPolyTime.of_eq fun _ => rfl
    have hRP := hfields.fst'
    have hLeaf1 : ComputableInPolyTime (fun o : ReceiptBindingOutput =>
        logLeaf o.firstEnv o.firstTime) encReceiptBindingOutput encBits :=
      hfields.snd'.fst'.fst'.of_enc_eq fun _ => rfl
    have hPath1 : ComputableInPolyTime (fun o : ReceiptBindingOutput => o.firstPath)
        encReceiptBindingOutput (encList encBits) := hfields.snd'.fst'.snd'
    have hLeaf2 : ComputableInPolyTime (fun o : ReceiptBindingOutput =>
        logLeaf o.secondEnv o.secondTime) encReceiptBindingOutput encBits :=
      hfields.snd'.snd'.fst'.of_enc_eq fun _ => rfl
    have hPath2 : ComputableInPolyTime (fun o : ReceiptBindingOutput => o.secondPath)
        encReceiptBindingOutput (encList encBits) := hfields.snd'.snd'.snd'
    have hOpen1 : ComputableInPolyTime (fun o : ReceiptBindingOutput =>
        MerkleOpening.mk (logLeaf o.firstEnv o.firstTime) o.firstPath)
        encReceiptBindingOutput encMerkleOpening :=
      ComputableInPolyTime.of_enc_eq (hLeaf1.prod hPath1) fun _ => rfl
    have hOpen2 : ComputableInPolyTime (fun o : ReceiptBindingOutput =>
        MerkleOpening.mk (logLeaf o.secondEnv o.secondTime) o.secondPath)
        encReceiptBindingOutput encMerkleOpening :=
      ComputableInPolyTime.of_enc_eq (hLeaf2.prod hPath2) fun _ => rfl
    exact ComputableInPolyTime.of_enc_eq (hRP.prod (hOpen1.prod hOpen2)) fun _ => rfl
  exact hadversary.map hmap

/-- Every winning `ReceiptBindingOutput` induces a winning `MerkleBindingOutput` on `H`. -/
theorem merkleBreaksBinding_receiptBindingToMerkleOutput
    {H : List Bool → List Bool → List Bool} {n : ℕ} {k : List Bool}
    {out : ReceiptBindingOutput} (h : receiptBreaksBinding H k out = true) :
    merkleBreaksBinding H (fun _ _ => true) n k (receiptBindingToMerkleOutput out) = true := by
  simp only [receiptBreaksBinding, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨hm₁, hm₂⟩, hne⟩
  have hleafNe : logLeaf out.firstEnv out.firstTime ≠ logLeaf out.secondEnv out.secondTime :=
    fun heq => hne (logLeaf_injective heq)
  simp [merkleBreaksBinding, receiptBindingToMerkleOutput, hm₁, hm₂, hleafNe]

/-- **Claim 5.4 — Computational Tamper-Evidence of Logged Receipts (`main.tex:854–866`)**:
Under collision resistance of the Merkle log's hash family `H` (`Cslib.Crypto.HashFamily H`),
no uniform strict PPT adversary can open any position of a Merkle root to two distinct Sello
receipt entries `(env₁, t₁) ≠ (env₂, t₂)`, except with negligible probability. Reduces directly to
`Cslib.Crypto.merklePositionBinding_of_hashFamily`. -/
theorem claim_5_4_receipt_tamper_evidence {H : List Bool → List Bool → List Bool}
    (hH : HashFamily H) :
    Game.Indistinguishable
      (fun adversary n => ProbComp.eval (receiptTamperGame H adversary n))
      (fun _ _ => PMF.pure false)
      (IsPPT encReceiptBindingOutput) := by
  have hbind : MerklePositionBinding H (fun _ _ => true) :=
    merklePositionBinding_of_hashFamily hH (fun _ _ => true)
  refine hbind.of_succProbability_reduction receiptTamperToMerkle
    (fun _ hA => isPPT_receiptTamperToMerkle hA) fun adversary _ n => ?_
  apply Game.succProbability_mono
  simp only [receiptTamperGame, merkleBindingGame, receiptTamperToMerkle, pmf_norm]
  refine PMF.bind_apply_mono_on_support _ _ fun k _ => ?_
  refine PMF.bind_apply_mono_on_support _ _ fun out _ => ?_
  cases h : receiptBreaksBinding H k out
  · simp
  · rw [merkleBreaksBinding_receiptBindingToMerkleOutput h]

/-! ### Claim 5.4 (Part 2): Witness-Cosigned Root Immutability -/

/-- A malicious log-operator adversary attempting to silently rewrite a Merkle root without an
honest witness's cosignature (`main.tex:858–860`): receives `(n, honestWitnessPk)`, queries the
honest witness's cosigning oracle on legitimate checkpoints `checkpointSigInput logUrl d root`,
and outputs a forged `WitnessedCheckpoint`. -/
abbrev WitnessRewriteAdversary := ℕ → List Bool → WordOracleComp Unit WitnessedCheckpoint

/-- Witness-cosigned root rewrite experiment: sample `(witnessPk, witnessSk) ← witnessSig.keyGen n`,
run `adversary` with oracle access to `witnessSig.signingOracle witnessSk`, and accept iff the
adversary produces a `WitnessedCheckpoint` `cp` accepted by `verifyCheckpoint` under a witness
quorum containing `witnessPk` (`witnessPk :: otherWitnesses`) whose `(logUrl, treeDepth, root)`
was never cosigned by `witnessPk`. -/
def witnessRewriteGame (witnessSig : WordSignatureScheme)
    (otherWitnesses : List (List Bool)) (adversary : WitnessRewriteAdversary) (n : ℕ) :
    ProbComp Bool := do
  let keys ← witnessSig.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (witnessSig.signingOracle keys.2)) (adversary n keys.1)).run []
  let cp := out.1
  let msg := checkpointSigInput cp.logUrl cp.treeDepth cp.root
  return !out.2.contains msg &&
    verifyCheckpoint witnessSig (keys.1 :: otherWitnesses) cp

/-- Extract a valid signature for `witnessPk` on `cp` from `cp.witnessSigs`, or `[]` if none. -/
def extractWitnessSig (witnessSig : WordSignatureScheme) (witnessPk : List Bool)
    (cp : WitnessedCheckpoint) : List Bool :=
  let msg := checkpointSigInput cp.logUrl cp.treeDepth cp.root
  match cp.witnessSigs.find? (fun ws =>
      (ws.1 == witnessPk) && witnessSig.verify witnessPk msg ws.2) with
  | none => []
  | some ws => ws.2

/-- Reduction from a `WitnessRewriteAdversary` to a `WordSignatureScheme` EUF-CMA `Forger`. -/
def witnessRewriteToForger (witnessSig : WordSignatureScheme)
    (adversary : WitnessRewriteAdversary) : Forger :=
  fun n witnessPk =>
    (fun cp : WitnessedCheckpoint =>
      (checkpointSigInput cp.logUrl cp.treeDepth cp.root,
        extractWitnessSig witnessSig witnessPk cp)) <$>
      adversary n witnessPk

/-- `witnessRewriteToForger` preserves uniform strict oracle PPT admissibility. -/
theorem isOraclePPT_witnessRewriteToForger (witnessSig : WordSignatureScheme)
    {adversary : WitnessRewriteAdversary}
    (hadversary : IsOraclePPT encWitnessedCheckpoint adversary) :
    IsOraclePPT (encPair encBits encBits) (witnessRewriteToForger witnessSig adversary) := by
  let In := ℕ × List Bool
  let encIn : In ↪ List Bool := encPair encUnary encBits
  let Pair := In × WitnessedCheckpoint
  let encP : Pair ↪ List Bool := encPair encIn encWitnessedCheckpoint
  have hCpFields : ComputableInPolyTime witnessedCheckpointEquiv encWitnessedCheckpoint
      (encPair encBits (encPair encNat (encPair encBits (encList (encPair encBits encBits))))) :=
    ComputableInPolyTime.of_eq fun _ => rfl
  have hCp := ComputableInPolyTime.snd encIn encWitnessedCheckpoint
  have hWpk : ComputableInPolyTime (fun p : Pair => p.1.2) encP encBits :=
    (ComputableInPolyTime.fst encIn encWitnessedCheckpoint).snd'
  have hFields := hCpFields.comp hCp
  have hMsg : ComputableInPolyTime
      (fun p : Pair => checkpointSigInput p.2.logUrl p.2.treeDepth p.2.root) encP encBits :=
    (hFields.fst'.prod (hFields.snd'.fst'.prod hFields.snd'.snd'.fst')).of_enc_eq fun _ => rfl
  have hSigs : ComputableInPolyTime (fun p : Pair => p.2.witnessSigs) encP
      (encList (encPair encBits encBits)) := hFields.snd'.snd'.snd'
  have hFind : ComputableInPolyTime
      (fun p : Pair => p.2.witnessSigs.find? fun ws =>
        (ws.1 == p.1.2) &&
          witnessSig.verify p.1.2 (checkpointSigInput p.2.logUrl p.2.treeDepth p.2.root) ws.2)
      encP (encOption (encPair encBits encBits)) := by
    let Q := Pair × (List Bool × List Bool)
    let encQ : Q ↪ List Bool := encPair encP (encPair encBits encBits)
    have hQFst := ComputableInPolyTime.fst encP (encPair encBits encBits)
    have hQSnd := ComputableInPolyTime.snd encP (encPair encBits encBits)
    have hTest : ComputableInPolyTime
        (fun q : Q =>
          (q.2.1 == q.1.1.2) &&
            witnessSig.verify q.1.1.2
              (checkpointSigInput q.1.2.logUrl q.1.2.treeDepth q.1.2.root) q.2.2)
        encQ encBool :=
      (ComputableInPolyTime.beq hQSnd.fst' (hWpk.comp hQFst)).bool_and'
        (witnessSig.computableInPolyTime_verify_comp (hWpk.comp hQFst) (hMsg.comp hQFst)
          hQSnd.snd')
    exact ComputableInPolyTime.findWithInput hSigs hTest
  have hSig : ComputableInPolyTime
      (fun p : Pair => extractWitnessSig witnessSig p.1.2 p.2) encP encBits := by
    have hElim : ComputableInPolyTime
        (fun p : Pair =>
          (p.2.witnessSigs.find? fun ws =>
            (ws.1 == p.1.2) &&
              witnessSig.verify p.1.2
                (checkpointSigInput p.2.logUrl p.2.treeDepth p.2.root) ws.2).elim
            ([] : List Bool) (fun ws => ws.2))
        encP encBits :=
      hFind.optionElimWithInput (ComputableInPolyTime.const [])
        ((ComputableInPolyTime.snd encP (encPair encBits encBits)).snd')
    exact hElim.of_enc_eq fun p => by
      dsimp only [extractWitnessSig]
      cases (p.2.witnessSigs.find? fun ws =>
        (ws.1 == p.1.2) &&
          witnessSig.verify p.1.2
            (checkpointSigInput p.2.logUrl p.2.treeDepth p.2.root) ws.2) <;> rfl
  exact (hadversary.on.map_with (hMsg.prod hSig)).isOraclePPT

/-- **Claim 5.4 — Witness-Cosigned Root Immutability (`main.tex:858–860`)**:
Under EUF-CMA security of the witness signature scheme `witnessSig`, no uniform strict oracle-PPT
malicious log operator can silently rewrite a Merkle root (to omit or modify a logged receipt) and
produce a `WitnessedCheckpoint` accepted by a quorum containing an honest witness `witnessPk`,
except with negligible probability. -/
theorem claim_5_4_witness_root_immutability {witnessSig : WordSignatureScheme}
    (hEUF : witnessSig.EUFCMA) (otherWitnesses : List (List Bool)) :
    Game.Indistinguishable
      (fun adversary n =>
        ProbComp.eval (witnessRewriteGame witnessSig otherWitnesses adversary n))
      (fun _ _ => PMF.pure false)
      (IsOraclePPT encWitnessedCheckpoint) := by
  refine hEUF.of_succProbability_reduction (witnessRewriteToForger witnessSig)
    (fun _ hA => isOraclePPT_witnessRewriteToForger witnessSig hA) fun adversary _ n => ?_
  apply Game.succProbability_mono
  simp only [witnessRewriteGame, WordSignatureScheme.eufCmaGame, witnessRewriteToForger,
    ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.bind_apply_mono_on_support _ _ fun keys _ => ?_
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.eval_run_interpret_eq_runWith,
    ProbOracleComp.runWith_map, PMF.bind_map]
  refine PMF.bind_apply_mono_on_support _ _ fun x _ => ?_
  rcases x with ⟨cp, queried⟩
  dsimp only [Function.comp_apply, Prod.map_apply, id_eq]
  cases hwin : (!queried.contains (checkpointSigInput cp.logUrl cp.treeDepth cp.root) &&
      verifyCheckpoint witnessSig (keys.1 :: otherWitnesses) cp)
  · simp
  · simp only [Bool.and_eq_true] at hwin
    rcases hwin with ⟨hfresh, hcp⟩
    obtain ⟨-, hall⟩ := (verifyCheckpoint_eq_true_iff ..).mp hcp
    obtain ⟨sig, hmem, hver⟩ := hall keys.1 (List.mem_cons_self)
    have hfind : ∃ ws, cp.witnessSigs.find? (fun ws =>
        (ws.1 == keys.1) &&
          witnessSig.verify keys.1 (checkpointSigInput cp.logUrl cp.treeDepth cp.root) ws.2) =
        some ws :=
      Option.isSome_iff_exists.mp (List.find?_isSome.mpr
        ⟨(keys.1, sig), hmem, by simp [hver]⟩)
    obtain ⟨ws, hws⟩ := hfind
    have hpred := List.find?_some hws
    simp only [Bool.and_eq_true, beq_iff_eq] at hpred
    have hextr : extractWitnessSig witnessSig keys.1 cp = ws.2 := by
      simp [extractWitnessSig, hws]
    rw [hextr, hpred.2, hfresh]
    simp

/-! ### Section 4.4 & Section 5.3: Additive Rotation & Backdating-Resistant Revocation -/

/-- **Additive Key Rotation Preserves Historical Verification (Section 4.4, `main.tex:761–762`)**:
Appending a new service key entry via `reg.rotateKey newEntry` preserves `verifyReceipt` for all
previously verifiable receipts. -/
theorem verifyReceipt_preserved_after_rotation
    (serviceSig witnessSig : WordSignatureScheme) (hpke : HPKEScheme)
    (H : List Bool → List Bool → List Bool) (hashKey : List Bool)
    (tokenHash : List Bool → List Bool) (n : ℕ)
    (ownerSk : List Bool) (tok : AuthToken) (reg : IdentityRegistry)
    (newEntry : ServiceEntry)
    (trustedWitnesses : List (List Bool)) (queriedLogUrl : List Bool)
    (env : SelloEnvelope) (proof : LogInclusionProof) (body : ReceiptBody)
    (hver : verifyReceipt serviceSig witnessSig hpke H hashKey tokenHash n ownerSk tok reg
      trustedWitnesses queriedLogUrl env proof = some body) :
    verifyReceipt serviceSig witnessSig hpke H hashKey tokenHash n ownerSk tok
      (reg.rotateKey newEntry) trustedWitnesses queriedLogUrl env proof = some body := by
  rw [verifyReceipt_eq_some_iff] at hver ⊢
  obtain ⟨h1, h2, h3, h4, entry, hres, hrev, hsig, hopen⟩ := hver
  exact ⟨h1, h2, h3, h4, entry,
    reg.resolveKey_rotateKey_of_isSome newEntry env.protectedHeader.kid entry hres,
    by simpa using hrev, hsig, hopen⟩

/-- **Revocation Rejection Rule (Section 4.4, `main.tex:765–768`)**:
Any receipt whose `kid` appears in `reg.revoked` with `revokedAt ≤ proof.integratedTime` is
unconditionally rejected by `verifyReceipt` (`= none`). -/
theorem verifyReceipt_eq_none_of_revoked
    (serviceSig witnessSig : WordSignatureScheme) (hpke : HPKEScheme)
    (H : List Bool → List Bool → List Bool) (hashKey : List Bool)
    (tokenHash : List Bool → List Bool) (n : ℕ)
    (ownerSk : List Bool) (tok : AuthToken) (reg : IdentityRegistry)
    (trustedWitnesses : List (List Bool)) (queriedLogUrl : List Bool)
    (env : SelloEnvelope) (proof : LogInclusionProof) {tRev : ℕ}
    (hrev : reg.revokedAt? env.protectedHeader.kid = some tRev)
    (hge : tRev ≤ proof.integratedTime) :
    verifyReceipt serviceSig witnessSig hpke H hashKey tokenHash n ownerSk tok reg
      trustedWitnesses queriedLogUrl env proof = none := by
  cases h : verifyReceipt serviceSig witnessSig hpke H hashKey tokenHash n ownerSk tok reg
      trustedWitnesses queriedLogUrl env proof with
  | none => rfl
  | some body =>
    exfalso
    rw [verifyReceipt_eq_some_iff] at h
    obtain ⟨-, -, -, -, -, -, hnotRev, -, -⟩ := h
    have hlt := (reg.isRevokedAt_eq_false_iff ..).mp hnotRev tRev hrev
    omega

/-- **Backdating Resistance of Integrated-Time Revocation (Section 4.4, `main.tex:772–780`)**:
Even if a compromised service possesses its private signing key and embeds an arbitrarily backdated
self-asserted timestamp `body.timestamp < tRev` (e.g. `0`) inside an honestly encrypted and signed
`SelloEnvelope` with a valid witnessed Merkle inclusion proof, `verifyReceipt` unconditionally
rejects the receipt whenever the transparency log's integrated time satisfies
`tRev ≤ proof.integratedTime`. -/
theorem revocation_resists_backdating
    (serviceSig witnessSig : WordSignatureScheme) (hpke : HPKEScheme)
    (H : List Bool → List Bool → List Bool) (hashKey : List Bool)
    (tokenHash : List Bool → List Bool) (n : ℕ)
    (ownerSk : List Bool) (tok : AuthToken) (reg : IdentityRegistry)
    (trustedWitnesses : List (List Bool)) (queriedLogUrl : List Bool)
    (env : SelloEnvelope) (proof : LogInclusionProof) {tRev : ℕ}
    (kid : List Bool) (hkid : env.protectedHeader.kid = kid)
    (hge : tRev ≤ proof.integratedTime) :
    verifyReceipt serviceSig witnessSig hpke H hashKey tokenHash n ownerSk tok
      (reg.revokeKey kid tRev) trustedWitnesses queriedLogUrl env proof = none :=
  verifyReceipt_eq_none_of_revoked serviceSig witnessSig hpke H hashKey tokenHash n ownerSk tok
    (reg.revokeKey kid tRev) trustedWitnesses queriedLogUrl env proof
    (by rw [hkid]; exact reg.revokedAt?_revokeKey_self kid tRev) hge

/-- **Historical Record Preservation After Revocation (Section 4.4, `main.tex:768–770`)**:
Receipts whose transparency-log integrated time strictly precedes `revokedAt` remain verifiable
after `reg.revokeKey kid revokedAt`, regardless of the service-asserted `body.timestamp`. -/
theorem historical_receipt_verifiable_after_revocation
    (serviceSig witnessSig : WordSignatureScheme) (hpke : HPKEScheme)
    (H : List Bool → List Bool → List Bool) (hashKey : List Bool)
    (tokenHash : List Bool → List Bool) (n : ℕ)
    (ownerSk : List Bool) (tok : AuthToken) (reg : IdentityRegistry)
    (trustedWitnesses : List (List Bool)) (queriedLogUrl : List Bool)
    (env : SelloEnvelope) (proof : LogInclusionProof) (body : ReceiptBody)
    {kid : List Bool} {tRev : ℕ} (hkid : env.protectedHeader.kid = kid)
    (hlt : proof.integratedTime < tRev)
    (hver : verifyReceipt serviceSig witnessSig hpke H hashKey tokenHash n ownerSk tok reg
      trustedWitnesses queriedLogUrl env proof = some body) :
    verifyReceipt serviceSig witnessSig hpke H hashKey tokenHash n ownerSk tok
      (reg.revokeKey kid tRev) trustedWitnesses queriedLogUrl env proof = some body := by
  rw [verifyReceipt_eq_some_iff] at hver ⊢
  obtain ⟨h1, h2, h3, h4, entry, hres, -, hsig, hopen⟩ := hver
  refine ⟨h1, h2, h3, h4, entry, by simpa using hres, ?_, hsig, hopen⟩
  rw [IdentityRegistry.isRevokedAt_eq_false_iff]
  intro t' ht'
  rw [hkid, reg.revokedAt?_revokeKey_self] at ht'
  cases Option.some.inj ht'
  exact hlt

/-- **Claim 5.3 — Bounded Compromise Damage Window (`main.tex:841–846`)**:
If a service key `kid` is compromised at time `tCompromise` and revoked at `revokedAt`
(`tCompromise ≤ revokedAt`), then under `reg.revokeKey kid revokedAt`:
1. Every receipt attributed to `kid` accepted by `verifyReceipt` has log integrated time
   strictly less than `revokedAt` (so all accepted post-compromise receipts lie in
   `[tCompromise, revokedAt)` and post-revocation receipts are rejected).
2. Every historical receipt attributed to `kid` integrated before compromise
   (`proof.integratedTime < tCompromise`) that verified under `reg` remains verifiable after
   revocation. -/
theorem claim_5_3_compromise_damage_window
    (serviceSig witnessSig : WordSignatureScheme) (hpke : HPKEScheme)
    (H : List Bool → List Bool → List Bool) (hashKey : List Bool)
    (tokenHash : List Bool → List Bool) (n : ℕ)
    (ownerSk : List Bool) (tok : AuthToken) (reg : IdentityRegistry)
    (trustedWitnesses : List (List Bool)) (queriedLogUrl : List Bool)
    (kid : List Bool) {tCompromise revokedAt : ℕ}
    (hcomp : tCompromise ≤ revokedAt) :
    (∀ env proof body,
      env.protectedHeader.kid = kid →
      verifyReceipt serviceSig witnessSig hpke H hashKey tokenHash n ownerSk tok
        (reg.revokeKey kid revokedAt) trustedWitnesses queriedLogUrl env proof = some body →
      proof.integratedTime < revokedAt) ∧
    (∀ env proof body,
      env.protectedHeader.kid = kid →
      proof.integratedTime < tCompromise →
      verifyReceipt serviceSig witnessSig hpke H hashKey tokenHash n ownerSk tok reg
        trustedWitnesses queriedLogUrl env proof = some body →
      verifyReceipt serviceSig witnessSig hpke H hashKey tokenHash n ownerSk tok
        (reg.revokeKey kid revokedAt) trustedWitnesses queriedLogUrl env proof = some body) := by
  refine ⟨?_, ?_⟩
  · intro env proof body hkid hver
    rw [verifyReceipt_eq_some_iff] at hver
    obtain ⟨-, -, -, -, -, -, hnotRev, -, -⟩ := hver
    have hrev := ((reg.revokeKey kid revokedAt).isRevokedAt_eq_false_iff ..).mp hnotRev revokedAt
    rw [hkid] at hrev
    exact hrev (reg.revokedAt?_revokeKey_self kid revokedAt)
  · intro env proof body hkid hpre hver
    exact historical_receipt_verifiable_after_revocation serviceSig witnessSig hpke H hashKey
      tokenHash n ownerSk tok reg trustedWitnesses queriedLogUrl env proof body hkid
      (lt_of_lt_of_le hpre hcomp) hver

/-- **Concrete Non-Vacuity Witness for Integrated-Time Revocation and Backdating Resistance**:
On a single service key `kid = [true]` revoked at `revokedAt = 1000`, a historical receipt
integrated at `t = 500 < 1000` remains accepted after revocation, whereas a compromised-service
receipt with a valid signature and a backdated body timestamp `0 < 1000` integrated at
`t = 1000 ≥ 1000` is rejected. -/
theorem revocation_backdating_witness :
    let claims : AuthTokenClaims :=
      { extraClaims := [true, false]
        ownerHpkePk := [true, true]
        selloLogs := [[true, true, false]] }
    let tok : AuthToken :=
      ⟨claims, encPair encBits encBits ([false, true], encAuthTokenClaims claims)⟩
    let reg : IdentityRegistry :=
      { entries := [⟨[true], [false, true], [true, false]⟩]
        revoked := [] }
    let H : List Bool → List Bool → List Bool := fun _ x => [x.length % 2 == 0, true]
    ∃ (bodyHist bodyBack : ReceiptBody) (envHist envBack : SelloEnvelope)
      (proofHist proofBack : LogInclusionProof),
      bodyBack.timestamp = 0 ∧
      proofHist.integratedTime = 500 ∧
      proofBack.integratedTime = 1000 ∧
      verifyReceipt demoWordSig demoWordSig demoHPKE H [true, false] id 4
        [false, false] tok (reg.revokeKey [true] 1000) [[true, false]] [true, true, false]
        envHist proofHist = some bodyHist ∧
      verifyReceipt demoWordSig demoWordSig demoHPKE H [true, false] id 4
        [false, false] tok reg [[true, false]] [true, true, false]
        envBack proofBack = some bodyBack ∧
      verifyReceipt demoWordSig demoWordSig demoHPKE H [true, false] id 4
        [false, false] tok (reg.revokeKey [true] 1000) [[true, false]] [true, true, false]
        envBack proofBack = none := by
  intro claims tok reg H
  let bodyHist : ReceiptBody :=
    ⟨[true], [false, true], [true, true], [false, false], .success, 500000, none⟩
  let bodyBack : ReceiptBody :=
    ⟨[true], [false, true], [true, true], [false, false], .success, 0, none⟩
  let hdr : ProtectedHeader :=
    ⟨eddsaAlg, [true], selloVersionV01, encAuthToken tok, [true, true, false]⟩
  let payHist := encPair encBits (encPair encBits encBits)
    ([true, true], (encReceiptBody bodyHist, encProtectedHeader hdr))
  let payBack := encPair encBits (encPair encBits encBits)
    ([true, true], (encReceiptBody bodyBack, encProtectedHeader hdr))
  let envHist : SelloEnvelope :=
    ⟨hdr, payHist, encPair encBits encBits ([false, true], coseSigInput hdr payHist)⟩
  let envBack : SelloEnvelope :=
    ⟨hdr, payBack, encPair encBits encBits ([false, true], coseSigInput hdr payBack)⟩
  let leaves := [logLeaf envHist 500, logLeaf envBack 1000]
  let root := merkleRoot H [true, false] leaves
  let wsig := encPair encBits encBits
    ([false, true], checkpointSigInput [true, true, false] (Nat.clog 2 leaves.length) root)
  let cp : WitnessedCheckpoint :=
    ⟨[true, true, false], Nat.clog 2 leaves.length, root, [([true, false], wsig)]⟩
  let proofHist : LogInclusionProof := ⟨0, 500, merklePath H [true, false] leaves 0, cp⟩
  let proofBack : LogInclusionProof := ⟨1, 1000, merklePath H [true, false] leaves 1, cp⟩
  have htok : verifyAuthToken demoWordSig [true, false] tok = true :=
    (verifyAuthToken_eq_true_iff ..).mpr (by simp [tok])
  have hwit : verifyCheckpoint demoWordSig [[true, false]] cp = true :=
    (verifyCheckpoint_eq_true_iff ..).mpr
      ⟨by simp, fun wpk hwpk => by
        simp only [List.mem_singleton] at hwpk
        subst hwpk
        exact ⟨wsig, List.mem_singleton_self _, by simp [cp, wsig, root]⟩⟩
  have hHistPre : verifyReceipt demoWordSig demoWordSig demoHPKE H [true, false] id 4
      [false, false] tok reg [[true, false]] [true, true, false] envHist proofHist =
      some bodyHist :=
    verifyReceipt_createReceipt demoWordSig demoWordSig demoWordSig demoHPKE H [true, false]
      (ℓ := 2) (fun _ => rfl) id (n := 4)
      (ownerPk := [true, true]) (ownerSk := [false, false])
      (issuerPk := [true, false]) (issuerSk := [false, true])
      (svcPk := [true, false]) (svcSk := [false, true])
      (by simp) (by simp) (by simp) rfl (by simp [tok])
      (serviceId := [false, true])
      (IdentityRegistry.resolveKey_cons_self ⟨[true], [false, true], [true, false]⟩ [] [])
      (env := envHist)
      (mem_support_createReceipt_of_valid demoWordSig demoWordSig demoHPKE id 4
        [true, false] [false, true] [true] [true, true, false] tok bodyHist htok
        (by simp [payHist, tok, claims, hdr]) (by simp [hdr]))
      (leaves := leaves) (i := 0) (integratedTime := 500)
      (by simp [leaves]) (by simp [leaves]) (IdentityRegistry.isRevokedAt_nil _ _ _) hwit
  have hBackPre : verifyReceipt demoWordSig demoWordSig demoHPKE H [true, false] id 4
      [false, false] tok reg [[true, false]] [true, true, false] envBack proofBack =
      some bodyBack :=
    verifyReceipt_createReceipt demoWordSig demoWordSig demoWordSig demoHPKE H [true, false]
      (ℓ := 2) (fun _ => rfl) id (n := 4)
      (ownerPk := [true, true]) (ownerSk := [false, false])
      (issuerPk := [true, false]) (issuerSk := [false, true])
      (svcPk := [true, false]) (svcSk := [false, true])
      (by simp) (by simp) (by simp) rfl (by simp [tok])
      (serviceId := [false, true])
      (IdentityRegistry.resolveKey_cons_self ⟨[true], [false, true], [true, false]⟩ [] [])
      (env := envBack)
      (mem_support_createReceipt_of_valid demoWordSig demoWordSig demoHPKE id 4
        [true, false] [false, true] [true] [true, true, false] tok bodyBack htok
        (by simp [payBack, tok, claims, hdr]) (by simp [hdr]))
      (leaves := leaves) (i := 1) (integratedTime := 1000)
      (by simp [leaves]) (by simp [leaves]) (IdentityRegistry.isRevokedAt_nil _ _ _) hwit
  refine ⟨bodyHist, bodyBack, envHist, envBack, proofHist, proofBack, rfl, rfl, rfl, ?_, hBackPre,
    ?_⟩
  · exact historical_receipt_verifiable_after_revocation demoWordSig demoWordSig demoHPKE H
      [true, false] id 4 [false, false] tok reg [[true, false]] [true, true, false]
      envHist proofHist bodyHist (kid := [true]) (tRev := 1000) rfl (by decide) hHistPre
  · exact revocation_resists_backdating demoWordSig demoWordSig demoHPKE H [true, false] id 4
      [false, false] tok reg [[true, false]] [true, true, false] envBack proofBack
      (tRev := 1000) [true] rfl (le_refl 1000)

/-! ### Section 5.5: Service Replay Deduplication and Suppression Attack -/

/-- Owner-side deduplication tuple for mitigating service replay attacks (Section 5.5,
`main.tex:893–895`):
`(kid, sello_token_ref, timestamp-truncated-to-seconds, action-type, action-input-hash,
action-output-hash)`. -/
@[ext]
structure DedupKey where
  /-- Signing service key identifier (`kid`). -/
  kid : List Bool
  /-- Token reference (`sello_token_ref`). -/
  selloTokenRef : List Bool
  /-- Service timestamp truncated to whole seconds (`body.timestamp / 1000`). -/
  timestampSec : ℕ
  /-- Action type string. -/
  actionType : List Bool
  /-- Action input hash digest. -/
  actionInputHash : List Bool
  /-- Action output hash digest. -/
  actionOutputHash : List Bool
  deriving DecidableEq, Repr, Inhabited

/-- Compute the Section 5.5 owner-side deduplication key for a verified `(env, body)` receipt. -/
def dedupKey (env : SelloEnvelope) (body : ReceiptBody) : DedupKey where
  kid := env.protectedHeader.kid
  selloTokenRef := env.protectedHeader.selloTokenRef
  timestampSec := body.timestamp / 1000
  actionType := body.actionType
  actionInputHash := body.actionInputHash
  actionOutputHash := body.actionOutputHash

/-- Owner-side deduplication pass: collapses any sequence of verified receipts sharing the same
`DedupKey` into a single logical event, preserving first occurrence order. -/
def deduplicateReceipts (receipts : List (SelloEnvelope × ReceiptBody)) :
    List (SelloEnvelope × ReceiptBody) :=
  let rec go (seen : List DedupKey) :
      List (SelloEnvelope × ReceiptBody) → List (SelloEnvelope × ReceiptBody)
    | [] => []
    | r :: rs =>
      let k := dedupKey r.1 r.2
      if seen.contains k then go seen rs else r :: go (k :: seen) rs
  go [] receipts

/-- **Service Replay Deduplication Equivalence (Section 5.5, `main.tex:888–895`)**:
Re-encrypting and re-signing the same logical event with fresh HPKE randomness (producing
distinct `encryptedPayload` and `signature`, and even differing sub-second millisecond timestamps
within the same UTC second) produces the identical `DedupKey`. -/
theorem dedupKey_eq_of_service_replay {env₁ env₂ : SelloEnvelope} {body₁ body₂ : ReceiptBody}
    (hkid : env₁.protectedHeader.kid = env₂.protectedHeader.kid)
    (htok : env₁.protectedHeader.selloTokenRef = env₂.protectedHeader.selloTokenRef)
    (hsec : body₁.timestamp / 1000 = body₂.timestamp / 1000)
    (htype : body₁.actionType = body₂.actionType)
    (hin : body₁.actionInputHash = body₂.actionInputHash)
    (hout : body₁.actionOutputHash = body₂.actionOutputHash) :
    dedupKey env₁ body₁ = dedupKey env₂ body₂ := by
  ext <;> simp [dedupKey, hkid, htok, hsec, htype, hin, hout]

/-- Two verified receipts sharing the same `DedupKey` (such as an original and a same-second
re-encrypted replay) are collapsed by `deduplicateReceipts` to a single logical event. -/
theorem deduplicateReceipts_collapses_replay {r₁ r₂ : SelloEnvelope × ReceiptBody}
    (hkey : dedupKey r₁.1 r₁.2 = dedupKey r₂.1 r₂.2) :
    deduplicateReceipts [r₁, r₂] = [r₁] := by
  simp [deduplicateReceipts, deduplicateReceipts.go, hkey]

/-- A replay whose timestamp crosses a whole-second boundary (`t₁ / 1000 ≠ t₂ / 1000`) receives a
distinct `DedupKey` and is not collapsed by `deduplicateReceipts` (Section 5.5,
`main.tex:895–897`). -/
theorem dedupKey_ne_of_different_second {env₁ env₂ : SelloEnvelope} {body₁ body₂ : ReceiptBody}
    (hsec : body₁.timestamp / 1000 ≠ body₂.timestamp / 1000) :
    dedupKey env₁ body₁ ≠ dedupKey env₂ body₂ := by
  intro heq
  exact hsec (congrArg DedupKey.timestampSec heq)

/-- An execution step of an AI agent in Sello's model (Section 5.5, `main.tex:872–878`): either an
off-network local action (producing no service receipt) or a call to a participating Sello service
(emitting a signed envelope and log inclusion proof). -/
inductive AgentStep where
  /-- An off-network local action carrying arbitrary action data. -/
  | localAction (data : List Bool)
  /-- A call to a participating Sello service emitting `(env, proof)` to the transparency log. -/
  | serviceCall (env : SelloEnvelope) (proof : LogInclusionProof)
  deriving DecidableEq, Repr

/-- Extract the transparency-log receipt entries produced by an agent execution trace. -/
def emittedReceipts : List AgentStep → List (SelloEnvelope × LogInclusionProof)
  | [] => []
  | .localAction _ :: rest => emittedReceipts rest
  | .serviceCall env proof :: rest => (env, proof) :: emittedReceipts rest

/-- **Suppression Attack (General Form, Section 5.5, `main.tex:872–878`)**:
Any agent execution trace consisting solely of off-network local actions emits the empty receipt
log `[]`, identical to an idle agent trace `[]`. -/
theorem emittedReceipts_eq_nil_of_all_local (trace : List AgentStep)
    (hlocal : ∀ s ∈ trace, ∃ data, s = .localAction data) :
    emittedReceipts trace = [] := by
  induction trace with
  | nil => rfl
  | cons s rest ih =>
    obtain ⟨data, rfl⟩ := hlocal s List.mem_cons_self
    exact ih fun s' hs' => hlocal s' (List.mem_cons_of_mem _ hs')

/-- **Suppression Attack Observational Indistinguishability Witness (Section 5.5,
`main.tex:872–878`)**:
There exist distinct agent traces (`idleTrace ≠ offNetworkTrace`, one idle and one performing
off-network local actions) whose emitted Sello receipt logs are both empty and hence identical to
the owner. -/
theorem suppression_attack_indistinguishable :
    ∃ idleTrace offNetworkTrace : List AgentStep,
      idleTrace ≠ offNetworkTrace ∧
      emittedReceipts idleTrace = [] ∧
      emittedReceipts offNetworkTrace = [] :=
  ⟨[], [.localAction [true, false, true]], by simp, rfl, rfl⟩

/-! ### Section 6: Completeness and the Retrieval Gap -/

/-- **Section 6 — The Retrieval Gap (General Form, `main.tex:925–938`)**:
Suppose a witness-cosigned Merkle transparency log stores `k` valid receipts matching `tok`
(whose `k` leaves occupy positions `0, ..., k - 1`), and a log operator or metadata indexer
returns only a proper subset of indices `returned` (with `∀ i ∈ returned, i < k` and
`returned.length < k`). Then EVERY returned receipt passes 100% of owner cryptographic checks
(`verifyReceipt = some body_i`), while at least one logged matching receipt is omitted. -/
theorem section_6_retrieval_gap_general
    (serviceSig witnessSig : WordSignatureScheme) (hpke : HPKEScheme)
    (H : List Bool → List Bool → List Bool) (hashKey : List Bool)
    (tokenHash : List Bool → List Bool) (n : ℕ)
    (ownerSk : List Bool) (tok : AuthToken) (reg : IdentityRegistry)
    (trustedWitnesses : List (List Bool)) (queriedLogUrl : List Bool)
    {k : ℕ} (envs : Fin k → SelloEnvelope) (proofs : Fin k → LogInclusionProof)
    (bodies : Fin k → ReceiptBody)
    (hAllValid : ∀ i : Fin k,
      verifyReceipt serviceSig witnessSig hpke H hashKey tokenHash n ownerSk tok reg
        trustedWitnesses queriedLogUrl (envs i) (proofs i) = some (bodies i))
    (returned : List (Fin k)) (hStrict : returned.length < k) :
    (∀ i ∈ returned,
      verifyReceipt serviceSig witnessSig hpke H hashKey tokenHash n ownerSk tok reg
        trustedWitnesses queriedLogUrl (envs i) (proofs i) = some (bodies i)) ∧
    ∃ missing : Fin k, missing ∉ returned := by
  refine ⟨fun i _ => hAllValid i, ?_⟩
  by_contra hnone
  push Not at hnone
  have hsub : (Finset.univ : Finset (Fin k)) ⊆ returned.toFinset :=
    fun x _ => List.mem_toFinset.mpr (hnone x)
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_univ, Fintype.card_fin] at hcard
  exact Nat.not_lt.mpr (hcard.trans (List.toFinset_card_le returned)) hStrict

/-- **Section 6 — Concrete 10-of-20 Retrieval-Gap Witness (`main.tex:927–930`)**:
Constructs an explicit honest witness-cosigned Merkle transparency log containing `20` distinct
valid Sello receipts matching the same `sello_token_ref`. Returning only the first `10` receipts
passes `verifyReceipt` on every single returned receipt while silently withholding the remaining
`10` valid receipts. -/
theorem section_6_retrieval_gap_ten_of_twenty :
    let claims : AuthTokenClaims :=
      { extraClaims := [true, false, true, false]
        ownerHpkePk := [true, true]
        selloLogs := [[true, true, false]] }
    let tok : AuthToken :=
      ⟨claims, encPair encBits encBits ([false, true], encAuthTokenClaims claims)⟩
    let reg : IdentityRegistry :=
      { entries := [⟨[true], [false, true], [true, false]⟩]
        revoked := [] }
    let H : List Bool → List Bool → List Bool := fun _ x => [x.length % 2 == 0, true]
    ∃ (envs : Fin 20 → SelloEnvelope) (proofs : Fin 20 → LogInclusionProof)
      (bodies : Fin 20 → ReceiptBody),
      Function.Injective bodies ∧
      (∀ i : Fin 20,
        verifyReceipt demoWordSig demoWordSig demoHPKE H [true, false] id 4
          [false, false] tok reg [[true, false]] [true, true, false]
          (envs i) (proofs i) = some (bodies i)) ∧
      let returned : List (Fin 20) := (List.finRange 20).take 10
      returned.length = 10 ∧
      (∀ i ∈ returned,
        verifyReceipt demoWordSig demoWordSig demoHPKE H [true, false] id 4
          [false, false] tok reg [[true, false]] [true, true, false]
          (envs i) (proofs i) = some (bodies i)) ∧
      (∀ i : Fin 20, 10 ≤ i.val → i ∉ returned) := by
  intro claims tok reg H
  let bodies : Fin 20 → ReceiptBody := fun i =>
    { agentIdentifier := [true, false, true]
      actionType := [false, true, true]
      actionInputHash := List.replicate 8 true
      actionOutputHash := List.replicate 8 false
      resultStatus := .success
      timestamp := 1780000000000 + i.val * 1000
      serviceDefinedFields := none }
  let hdr : ProtectedHeader :=
    { alg := eddsaAlg
      kid := [true]
      selloVersion := selloVersionV01
      selloTokenRef := encAuthToken tok
      selloLogUrl := [true, true, false] }
  let payloadOf : Fin 20 → List Bool := fun i =>
    encPair encBits (encPair encBits encBits)
      ([true, true], (encReceiptBody (bodies i), encProtectedHeader hdr))
  let sigOf : Fin 20 → List Bool := fun i =>
    encPair encBits encBits ([false, true], coseSigInput hdr (payloadOf i))
  let envs : Fin 20 → SelloEnvelope := fun i => ⟨hdr, payloadOf i, sigOf i⟩
  let leaves : List (List Bool) :=
    (List.finRange 20).map fun i => logLeaf (envs i) (1780000001 + i.val)
  let root := merkleRoot H [true, false] leaves
  let wsig := encPair encBits encBits
    ([false, true], checkpointSigInput [true, true, false] (Nat.clog 2 leaves.length) root)
  let cp : WitnessedCheckpoint :=
    ⟨[true, true, false], Nat.clog 2 leaves.length, root, [([true, false], wsig)]⟩
  let proofs : Fin 20 → LogInclusionProof := fun i =>
    ⟨i.val, 1780000001 + i.val, merklePath H [true, false] leaves i.val, cp⟩
  have hinj : Function.Injective bodies := by
    intro i j hij
    have hts : (bodies i).timestamp = (bodies j).timestamp :=
      congrArg ReceiptBody.timestamp hij
    dsimp only [bodies] at hts
    exact Fin.ext (by omega)
  have hvalid : ∀ i : Fin 20,
      verifyReceipt demoWordSig demoWordSig demoHPKE H [true, false] id 4
        [false, false] tok reg [[true, false]] [true, true, false]
        (envs i) (proofs i) = some (bodies i) := by
    intro i
    have htok : verifyAuthToken demoWordSig [true, false] tok = true :=
      (verifyAuthToken_eq_true_iff ..).mpr (by simp [tok])
    have henv : some (envs i) ∈ (ProbComp.eval (createReceipt demoWordSig demoWordSig demoHPKE id 4
        [true, false] [false, true] [true] [true, true, false] tok (bodies i))).support :=
      mem_support_createReceipt_of_valid demoWordSig demoWordSig demoHPKE id 4
        [true, false] [false, true] [true] [true, true, false] tok (bodies i) htok
        (by simp [payloadOf, tok, claims, hdr]) (by simp [sigOf, hdr])
    have hiLen : i.val < leaves.length := by
      simp [leaves, i.isLt]
    have hleaf : leaves.getD i.val [] = logLeaf (envs i) (1780000001 + i.val) := by
      rw [List.getD_eq_getElem _ _ hiLen]
      simp [leaves]
    have hwit : verifyCheckpoint demoWordSig [[true, false]] cp = true :=
      (verifyCheckpoint_eq_true_iff ..).mpr
        ⟨by simp, fun wpk hwpk => by
          simp only [List.mem_singleton] at hwpk
          subst hwpk
          exact ⟨wsig, List.mem_singleton_self _, by simp [cp, wsig, root]⟩⟩
    exact verifyReceipt_createReceipt demoWordSig demoWordSig demoWordSig demoHPKE H [true, false]
      (ℓ := 2) (fun _ => rfl) id (n := 4)
      (ownerPk := [true, true]) (ownerSk := [false, false])
      (issuerPk := [true, false]) (issuerSk := [false, true])
      (svcPk := [true, false]) (svcSk := [false, true])
      (by simp) (by simp) (by simp)
      rfl (by simp [tok])
      (serviceId := [false, true])
      (IdentityRegistry.resolveKey_cons_self ⟨[true], [false, true], [true, false]⟩ [] [])
      (env := envs i) henv (leaves := leaves) (i := i.val) (integratedTime := 1780000001 + i.val)
      hiLen hleaf
      (IdentityRegistry.isRevokedAt_nil _ _ _)
      hwit
  refine ⟨envs, proofs, bodies, hinj, hvalid, ?_, fun i _ => hvalid i, ?_⟩
  · simp
  · intro i hi hmem
    obtain ⟨j, hj, heq⟩ := List.mem_iff_getElem.mp hmem
    have hjlt : j < 10 := by simpa using hj
    have hval : ((List.finRange 20).take 10)[j]'hj = ⟨j, by omega⟩ := by
      simp [List.getElem_take]
    rw [hval] at heq
    have : j = i.val := congrArg Fin.val heq
    omega

/-- **Section 6 — Full Log Audit Completeness (`main.tex:956–959`)**:
Suppose a transparency log commits to the full sequence of `(SelloEnvelope, integratedTime)`
entries `entries` under Merkle root `merkleRoot H hashKey (entries.map fun e => logLeaf e.1 e.2)`.
When the owner downloads the full list `entries` and filters locally for
`sello_token_ref = tokenHash (encAuthToken tok)`, EVERY valid entry `entries[i]` passing
`verifyReceipt` (with its canonical Merkle proof at index `i`) is recovered with zero omissions. -/
theorem section_6_full_log_audit_complete
    (serviceSig witnessSig : WordSignatureScheme) (hpke : HPKEScheme)
    (H : List Bool → List Bool → List Bool) (hashKey : List Bool)
    (tokenHash : List Bool → List Bool) (n : ℕ)
    (ownerSk : List Bool) (tok : AuthToken) (reg : IdentityRegistry)
    (trustedWitnesses : List (List Bool)) (queriedLogUrl : List Bool)
    (entries : List (SelloEnvelope × ℕ)) (witnessSigs : List (List Bool × List Bool))
    {i : ℕ} (hi : i < entries.length) {body : ReceiptBody}
    (hver :
      let leaves := entries.map fun e => logLeaf e.1 e.2
      let cp : WitnessedCheckpoint :=
        ⟨queriedLogUrl, Nat.clog 2 leaves.length, merkleRoot H hashKey leaves, witnessSigs⟩
      let proof : LogInclusionProof :=
        ⟨i, (entries[i]'hi).2, merklePath H hashKey leaves i, cp⟩
      verifyReceipt serviceSig witnessSig hpke H hashKey tokenHash n ownerSk tok reg
        trustedWitnesses queriedLogUrl (entries[i]'hi).1 proof = some body) :
    entries[i]'hi ∈
      entries.filter (fun x => x.1.protectedHeader.selloTokenRef ==
        tokenHash (encAuthToken tok)) := by
  rw [verifyReceipt_eq_some_iff] at hver
  exact List.mem_filter.mpr ⟨List.getElem_mem hi, beq_iff_eq.mpr hver.1⟩

/-- **Section 6 — Multi-Log Redundancy Completeness (`main.tex:960–963`)**:
If every receipt in `submitted` is replicated to all logs listed in `tok.claims.selloLogs`, and at
least one honest log `ℓ ∈ tok.claims.selloLogs` returns a complete set covering `submitted`, then
querying every log in `tok.claims.selloLogs` and taking the union (`flatMap`) recovers every
submitted receipt with zero omissions. -/
theorem section_6_multi_log_redundancy_complete
    (tok : AuthToken)
    (queryLog : List Bool → List (SelloEnvelope × LogInclusionProof))
    (submitted : List (SelloEnvelope × LogInclusionProof))
    (hHonest : ∃ ℓ ∈ tok.claims.selloLogs, ∀ e ∈ submitted, e ∈ queryLog ℓ) :
    ∀ e ∈ submitted, e ∈ tok.claims.selloLogs.flatMap queryLog := by
  obtain ⟨ℓ, hℓ, hcomp⟩ := hHonest
  intro e he
  exact List.mem_flatMap.mpr ⟨ℓ, hℓ, hcomp e he⟩

/-! ### Section 7.2: Wire-Format Size Independence from Action Input/Output Length -/

/-- Big-endian 256-bit serialization of `Cslib.Crypto.SHA2.sha256Bytes`. -/
def sha256Bits (raw : List Byte) : List Bool :=
  bytesToBitsBE (SHA2.sha256Bytes raw)

/-- `sha256Bits` always produces a fixed 256-bit digest, independent of `raw.length`. -/
@[simp]
theorem length_sha256Bits (raw : List Byte) : (sha256Bits raw).length = 256 := by
  rw [sha256Bits, length_bytesToBitsBE, SHA2.sha256Bytes_eq_toList, FixedBytes.length_toList]

/-- **Section 7.2 — Fixed-Size Receipt Body Independence (`main.tex:1057–1060, 1078–1080`)**:
Because action inputs and outputs are referenced by SHA-256 digest (`sha256Bits`) rather than
included verbatim in `ReceiptBody`, replacing raw action inputs/outputs of arbitrary byte lengths
produces an encoded `ReceiptBody` of the exact same bit length. -/
theorem receiptBody_encoded_length_independent_of_action_io
    (agentId actionType : List Bool) (status : ResultStatus) (ts : ℕ)
    (ext : Option (List Bool)) (in₁ out₁ in₂ out₂ : List Byte) :
    (encReceiptBody
      ⟨agentId, actionType, sha256Bits in₁, sha256Bits out₁, status, ts, ext⟩).length =
    (encReceiptBody
      ⟨agentId, actionType, sha256Bits in₂, sha256Bits out₂, status, ts, ext⟩).length := by
  rw [length_encReceiptBody, length_encReceiptBody]
  simp only [length_sha256Bits]

end Papers.arxiv_2606_04193
