/-
Copyright (c) 2026 Formal Papers Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Sheng Wang, "VA-DAR: A PQC-Ready,
   Vendor-Agnostic Deterministic Artifact Resolution for Serverless, Enumeration-Resistant
   Wallet Recovery", arXiv:2603.02690, https://arxiv.org/abs/2603.02690. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_02690.OptionAMappingIntegrity

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.EraseDupsBy
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Sum
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Decoder.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Frame
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Internal.BinaryComparison
import CslibFrontier.Computability.Probabilistic.Memoize
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Computability.Probabilistic.Oracle.Traverse
import CslibFrontier.Computability.Probabilistic.PPT.Capture
import CslibFrontier.Computability.Probabilistic.Sampling
import CslibFrontier.Tactic.PolyTime

/-!
# Option A PRF Distinguisher and PPT Certificate (Remark 3)

This module defines `OptAPrfState`, `mapOptAPrfHandler`, and `mapOptAToPrfDistinguisher` and
certifies `mapOptAToPrfDistinguisher` as a strict uniform oracle-PPT distinguisher
(`isOraclePPT_mapOptAToPrfDistinguisher`).

## Main definitions

* `Papers.arxiv_2603_02690.OptAPrfState`, `mapOptAPrfHandler`, `mapOptAToPrfDistinguisher`

## Main results

* `Papers.arxiv_2603_02690.isOraclePPT_mapOptAToPrfDistinguisher`
-/

public section

namespace Papers.arxiv_2603_02690

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal

/-- State for the Option A PRF distinguisher: `(K_Argon cache, K_HKDF cache)` paired with
`(registry state, (unqueried candidate forgery pairs (paddedMsg, tag), hit flag))`. -/
abbrev OptAPrfState :=
  (KdfCache × KdfCache) × (RegistryState × (List (List Bool × List Bool) × Bool))

/-- Open handler for `mapOptAToPrfDistinguisher`:
* `O_Argon`, `O_HKDF`: lazy `memoize`.
* `Write` on `did ≠ didStar`: executed locally via `applyRegistryOpCompact (fun _ _ _ => true)`.
* `Write` on `did == didStar`: records structurally valid `(optAPad (inLen n) payload, auth)` in
  `cands` and replies `encBool false` (never querying the PRF oracle during `A`'s writes).
* `HonestUpdate` on `didStar`: queries the external PRF oracle on `optAPad (inLen n) msg` (when
  `msg.length < inLen n`, reading `outLen n` bits), checks whether any prior candidate in `cands`
  already predicted `(padded, tag)` (recording this in `won` and removing `padded` from `cands`),
  and updates `reg` locally. -/
@[expose] noncomputable def mapOptAPrfHandler
    (inLen outLen verCap : ℕ → ℕ) (n : ℕ) (didStar : List Bool)
    (req : (Bool ⊕ Bool) × List Bool) :
    StateT OptAPrfState (WordOracleComp Unit) (List Bool) :=
  fun ⟨⟨cA, cH⟩, ⟨reg, ⟨cands, won⟩⟩⟩ =>
    match req.1 with
    | Sum.inl false =>
        ProbOracleComp.sample
          ((fun r => (r.1, ((r.2, cH), (reg, (cands, won))))) <$>
            memoize (fun _ => BitString.sampleList n) req.2 cA)
    | Sum.inl true =>
        ProbOracleComp.sample
          ((fun r => (r.1, ((cA, r.2), (reg, (cands, won))))) <$>
            memoize (fun _ => BitString.sampleList n) req.2 cH)
    | Sum.inr true =>
        let op := decodeRegistryOp req.2
        if op.targetDid == didStar then
          let cands' :=
            if optAIsStructValidWrite (inLen n) didStar reg op then
              (optAPad (inLen n) op.authPayload, op.authProof) :: cands
            else cands
          pure (encBool false, ((cA, cH), (reg, (cands', won))))
        else
          let (acc, reg') := applyRegistryOpCompact (fun _ _ _ => true) reg op
          pure (encBool acc, ((cA, cH), (reg', (cands, won))))
    | Sum.inr false =>
        let (cid, commit) := (Decoder.pair Decoder.bits Decoder.bits).decode req.2
        match registryLookup reg didStar with
        | some old =>
            if !old.tombstoned && decide (old.ver < 2 + verCap n) then
              let newVer := old.ver + 1
              let msg := authMessage didStar cid newVer commit
              if decide (msg.length < inLen n) then
                let padded := optAPad (inLen n) msg
                (fun tag =>
                  let hit := cands.any fun c => (c.1 == padded) && (c.2 == tag)
                  let cands' := cands.filter fun c => c.1 != padded
                  let reg' := registryReplace reg didStar
                    (RegistryRecord.mk cid newVer commit old.pkOwner tag false none)
                  (encPair encNat encBits (newVer, tag),
                    ((cA, cH), (reg', (cands', won || hit))))) <$>
                  (List.take (outLen n) <$> ProbOracleComp.query ((), padded))
              else
                pure (encPair encNat encBits (newVer, []), ((cA, cH), (reg, (cands, won))))
            else pure ([], ((cA, cH), (reg, (cands, won))))
        | none => pure ([], ((cA, cH), (reg, (cands, won))))

/-- Explicit `OracleDistinguisher` reducing decoupled Option A mapping integrity to
`PseudorandomFunctionOver inLen outLen hmac`:
1. Samples `K_idx`, computes `DID*`, and queries the external oracle on `optAPad (inLen n) m₁`
   (when `m₁.length < inLen n`) to form `initTag`.
2. Runs `A` under `mapOptAPrfHandler`, recording structurally valid candidate forgery pairs
   `(paddedMsg, tag)` on `DID*` while replying `false`, and checking/evicting any candidate whose
   message is later queried by an honest update.
3. Deduplicates remaining unqueried candidate messages via `eraseDupsBy`, queries the external
   oracle once per distinct message, and returns `true` iff `won` or any remaining candidate
   matches the oracle output. -/
@[expose] noncomputable def mapOptAToPrfDistinguisher
    (inLen outLen verCap : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (ctxDid normId initCid initCommit : ℕ → List Bool)
    (A : MapDAdversary) : OracleDistinguisher :=
  fun n _ => do
    let kIdx ← ProbOracleComp.sample (BitString.sampleList n)
    let did := didFromKey inLen hmac ctxDid normId n kIdx
    let m₁ := authMessage did (initCid n) 1 (initCommit n)
    let initTag ←
      if decide (m₁.length < inLen n) then
        List.take (outLen n) <$> ProbOracleComp.query ((), optAPad (inLen n) m₁)
      else pure []
    let view := encOptAView (did, initCid n, initCommit n, initTag)
    let out ← (OracleComp.interpret
      (OracleComp.sumHandler
        (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
        (mapOptAPrfHandler inLen outLen verCap n did))
      (A n view)).run (([], []), (mapOptAInitReg did (initCid n) (initCommit n), ([], false)))
    let cands := out.2.2.2.1
    let won := out.2.2.2.2
    let uniqueMsgs := (cands.map Prod.fst).eraseDupsBy (fun a b => a == b)
    let tags ← uniqueMsgs.mapM fun x =>
      List.take (outLen n) <$> ProbOracleComp.query ((), x)
    return won || (uniqueMsgs.zip tags).any fun pair =>
      cands.any fun c => (c.1 == pair.1) && (c.2 == pair.2)

/-- Expansion of `mapOptAToPrfDistinguisher` into initial query, handler run, and batch check. -/
theorem mapOptAToPrfDistinguisher_eq
    (inLen outLen verCap : ℕ → ℕ) (hmac : List Bool → List Bool → List Bool)
    (ctxDid normId initCid initCommit : ℕ → List Bool) (A : MapDAdversary)
    (n : ℕ) (input : List Bool) :
    mapOptAToPrfDistinguisher inLen outLen verCap hmac ctxDid normId initCid initCommit A
        n input = do
      let kIdx ← ProbOracleComp.sample (BitString.sampleList n)
      let did := didFromKey inLen hmac ctxDid normId n kIdx
      let m₁ := authMessage did (initCid n) 1 (initCommit n)
      let initTag ←
        if decide (m₁.length < inLen n) then
          List.take (outLen n) <$> ProbOracleComp.query ((), optAPad (inLen n) m₁)
        else pure []
      let view := encOptAView (did, initCid n, initCommit n, initTag)
      let out ← (OracleComp.interpret
        (OracleComp.sumHandler
          (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
          (mapOptAPrfHandler inLen outLen verCap n did))
        (A n view)).run (([], []), (mapOptAInitReg did (initCid n) (initCommit n), ([], false)))
      let cands := out.2.2.2.1
      let won := out.2.2.2.2
      let uniqueMsgs := (cands.map Prod.fst).eraseDupsBy (fun a b => a == b)
      let tags ← uniqueMsgs.mapM fun x =>
        List.take (outLen n) <$> ProbOracleComp.query ((), x)
      return won || (uniqueMsgs.zip tags).any fun pair =>
        cands.any fun c => (c.1 == pair.1) && (c.2 == pair.2) := rfl

private lemma length_encKState_optA (cA cH : KdfCache) :
    (encPair (encMemoCache encBits encBits) (encMemoCache encBits encBits) (cA, cH)).length =
      2 * (encMemoCache encBits encBits cA).length + 1 + (encMemoCache encBits encBits cH).length :=
  length_encPair (cA, cH)

private lemma length_encList_filter_le {α : Type} (enc : α ↪ List Bool) (p : α → Bool)
    (l : List α) : (encList enc (l.filter p)).length ≤ (encList enc l).length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
      simp only [List.filter_cons, encList_cons, List.length_append]
      split_ifs
      · simp only [encList_cons, List.length_append]; omega
      · omega

private theorem isOraclePPTOn_mapOptAPrfHandler
    {inLen outLen verCap : ℕ → ℕ} {hmac : List Bool → List Bool → List Bool}
    {ctxDid normId : ℕ → List Bool}
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hverCap : ComputableInPolyTime verCap encUnary encUnary)
    (hhmac : ComputableInPolyTime (fun p : List Bool × List Bool => hmac p.1 p.2)
      (encPair encBits encBits) encBits)
    (hctx : ComputableInPolyTime ctxDid encUnary encBits)
    (hnorm : ComputableInPolyTime normId encUnary encBits) :
    let E0 := encPair encUnary encBits
    let E1 := encPair E0 encBits
    let Caller := ((ℕ × List Bool) × List Bool) × List Bool
    let encCaller : Caller ↪ List Bool := encPair E1 encBits
    let KState := KdfCache × KdfCache
    let encKState : KState ↪ List Bool :=
      encPair (encMemoCache encBits encBits) (encMemoCache encBits encBits)
    let CState := List (List Bool × List Bool) × Bool
    let encCState : CState ↪ List Bool :=
      encPair (encList (encPair encBits encBits)) encBool
    let RState := RegistryState × CState
    let encRState : RState ↪ List Bool := encPair encRegistryState encCState
    let encState : OptAPrfState ↪ List Bool := encPair encKState encRState
    IsOraclePPTOn (Operation := Unit)
      (encHandlerCall encCaller (encSum encBool encBool) encState)
      (encPair encBits encState)
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × OptAPrfState =>
        mapOptAPrfHandler inLen outLen verCap p.1.1.1.1
          (didFromKey inLen hmac ctxDid normId p.1.1.1.1 p.1.1.2) p.2.1 p.2.2) := by
  intro E0 E1 Caller encCaller KState encKState CState encCState RState encRState encState
  let ECall := encHandlerCall encCaller (encSum encBool encBool) encState
  have hcall_c : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × OptAPrfState => p.1) ECall encCaller :=
    ComputableInPolyTime.fst _ _
  have hcall_e1 : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × OptAPrfState => p.1.1) ECall E1 :=
    (ComputableInPolyTime.fst _ _).comp hcall_c
  have hcall_n : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × OptAPrfState => p.1.1.1.1) ECall encUnary :=
    (ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hcall_e1)
  have hcall_kIdx : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × OptAPrfState => p.1.1.2) ECall encBits :=
    (ComputableInPolyTime.snd _ _).comp hcall_e1
  have hcall_op : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × OptAPrfState => p.2.1.1)
      ECall (encSum encBool encBool) :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hcall_arg : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × OptAPrfState => p.2.1.2) ECall encBits :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
  have hcall_kSt : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × OptAPrfState => p.2.2.1) ECall encKState :=
    (ComputableInPolyTime.fst _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hcall_cA : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × OptAPrfState => p.2.2.1.1)
      ECall (encMemoCache encBits encBits) := (ComputableInPolyTime.fst _ _).comp hcall_kSt
  have hcall_cH : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × OptAPrfState => p.2.2.1.2)
      ECall (encMemoCache encBits encBits) := (ComputableInPolyTime.snd _ _).comp hcall_kSt
  have hcall_rSt : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × OptAPrfState => p.2.2.2) ECall encRState :=
    (ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _))
  have hcall_reg : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × OptAPrfState => p.2.2.2.1)
      ECall encRegistryState := (ComputableInPolyTime.fst _ _).comp hcall_rSt
  have hcall_cSt : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × OptAPrfState => p.2.2.2.2)
      ECall encCState := (ComputableInPolyTime.snd _ _).comp hcall_rSt
  have hcall_cands : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × OptAPrfState => p.2.2.2.2.1)
      ECall (encList (encPair encBits encBits)) := (ComputableInPolyTime.fst _ _).comp hcall_cSt
  have hcall_won : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × OptAPrfState => p.2.2.2.2.2)
      ECall encBool := (ComputableInPolyTime.snd _ _).comp hcall_cSt
  have hcall_did : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × OptAPrfState =>
        didFromKey inLen hmac ctxDid normId p.1.1.1.1 p.1.1.2) ECall encBits :=
    computableInPolyTime_prfOracle_comp hhmac (hinLen.comp hcall_n) hcall_kIdx
      (((hctx.comp hcall_n).prod (hnorm.comp hcall_n)).of_enc_eq fun _ => rfl)
  have hisLeft : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × OptAPrfState => p.2.1.1.isLeft)
      ECall encBool :=
    (ComputableInPolyTime.sumElim (encA := encBool) (encB := encBool) (encC := encBool)
      (.const true) (.const false)).comp hcall_op |>.of_enc_eq fun p => by
        rcases p with ⟨_, ⟨op, _⟩, _⟩; cases op <;> rfl
  have hkdfCh : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × OptAPrfState =>
        p.2.1.1.elim id (fun _ => false)) ECall encBool :=
    (ComputableInPolyTime.sumElim (encA := encBool) (encB := encBool) (encC := encBool)
      .id' (.const false)).comp hcall_op
  have hregCh : ComputableInPolyTime
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × OptAPrfState =>
        p.2.1.1.elim (fun _ => false) id) ECall encBool :=
    (ComputableInPolyTime.sumElim (encA := encBool) (encB := encBool) (encC := encBool)
      (.const false) .id').comp hcall_op
  have hArgonBranch : IsOraclePPTOn (Operation := Unit) ECall (encPair encBits encState)
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × OptAPrfState =>
        ProbOracleComp.sample
          ((fun r => (r.1, ((r.2, p.2.2.1.2), p.2.2.2))) <$>
            memoize (fun _ => BitString.sampleList p.1.1.1.1) p.2.1.2 p.2.2.1.1)) := by
    have hm : IsPPTOn ECall (encPair encBits (encMemoCache encBits encBits))
        (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × OptAPrfState =>
          memoize (fun _ => BitString.sampleList p.1.1.1.1) p.2.1.2 p.2.2.1.1) :=
      IsPPTOn.memoize (ComputableInPolyTime.sampleList hcall_n) hcall_arg hcall_cA
    have hf1 := ComputableInPolyTime.fst ECall (encPair encBits (encMemoCache encBits encBits))
    have hf2 := ComputableInPolyTime.snd ECall (encPair encBits (encMemoCache encBits encBits))
    have hpost : ComputableInPolyTime
        (fun pr : (Caller × ((Bool ⊕ Bool) × List Bool) × OptAPrfState) ×
            (List Bool × KdfCache) =>
          (pr.2.1, ((pr.2.2, pr.1.2.2.1.2), pr.1.2.2.2)))
        (encPair ECall (encPair encBits (encMemoCache encBits encBits)))
        (encPair encBits encState) :=
      ((ComputableInPolyTime.fst _ _).comp hf2).prod
        ((((ComputableInPolyTime.snd _ _).comp hf2).prod (hcall_cH.comp hf1)).prod
          (hcall_rSt.comp hf1))
    exact (hm.map_with hpost).isOraclePPTOn (Operation := Unit)
  have hHkdfBranch : IsOraclePPTOn (Operation := Unit) ECall (encPair encBits encState)
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × OptAPrfState =>
        ProbOracleComp.sample
          ((fun r => (r.1, ((p.2.2.1.1, r.2), p.2.2.2))) <$>
            memoize (fun _ => BitString.sampleList p.1.1.1.1) p.2.1.2 p.2.2.1.2)) := by
    have hm : IsPPTOn ECall (encPair encBits (encMemoCache encBits encBits))
        (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × OptAPrfState =>
          memoize (fun _ => BitString.sampleList p.1.1.1.1) p.2.1.2 p.2.2.1.2) :=
      IsPPTOn.memoize (ComputableInPolyTime.sampleList hcall_n) hcall_arg hcall_cH
    have hf1 := ComputableInPolyTime.fst ECall (encPair encBits (encMemoCache encBits encBits))
    have hf2 := ComputableInPolyTime.snd ECall (encPair encBits (encMemoCache encBits encBits))
    have hpost : ComputableInPolyTime
        (fun pr : (Caller × ((Bool ⊕ Bool) × List Bool) × OptAPrfState) ×
            (List Bool × KdfCache) =>
          (pr.2.1, ((pr.1.2.2.1.1, pr.2.2), pr.1.2.2.2)))
        (encPair ECall (encPair encBits (encMemoCache encBits encBits)))
        (encPair encBits encState) :=
      ((ComputableInPolyTime.fst _ _).comp hf2).prod
        (((hcall_cA.comp hf1).prod ((ComputableInPolyTime.snd _ _).comp hf2)).prod
          (hcall_rSt.comp hf1))
    exact (hm.map_with hpost).isOraclePPTOn (Operation := Unit)
  have hWriteBranch : IsOraclePPTOn (Operation := Unit) ECall (encPair encBits encState)
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × OptAPrfState =>
        let did := didFromKey inLen hmac ctxDid normId p.1.1.1.1 p.1.1.2
        let op := decodeRegistryOp p.2.1.2
        if op.targetDid == did then
          let cands' :=
            if optAIsStructValidWrite (inLen p.1.1.1.1) did p.2.2.2.1 op then
              (optAPad (inLen p.1.1.1.1) op.authPayload, op.authProof) :: p.2.2.2.2.1
            else p.2.2.2.2.1
          pure (encBool false, (p.2.2.1, p.2.2.2.1, cands', p.2.2.2.2.2))
        else
          let res := applyRegistryOpCompact (fun _ _ _ => true) p.2.2.2.1 op
          pure (encBool res.1, (p.2.2.1, res.2, p.2.2.2.2))) := by
    obtain ⟨htarget, hpay, hproof⟩ := computableInPolyTime_decodedOpMeta hcall_arg
    have hEqDid := ComputableInPolyTime.beq htarget hcall_did
    have hvalid := computableInPolyTime_optAIsStructValidWrite
      (hinLen.comp hcall_n) hcall_did hcall_reg hcall_arg
    have hpad := computableInPolyTime_optAPad (hinLen.comp hcall_n) hpay
    have hcands' := ComputableInPolyTime.ite' hvalid
      (ComputableInPolyTime.cons' (hpad.prod hproof) hcall_cands) hcall_cands
    have hThen := (ComputableInPolyTime.const (encOut := encBits) (encBool false)).prod
      (hcall_kSt.prod (hcall_reg.prod (hcands'.prod hcall_won)))
    have happ := computableInPolyTime_applyDecodedOp (verify := fun _ _ _ _ => true)
      (fun _ _ _ => .const true) hcall_reg hcall_arg
    have hacc := (ComputableInPolyTime.fst _ _).comp happ
    have hreg' := (ComputableInPolyTime.snd _ _).comp happ
    have hreply : ComputableInPolyTime
        (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × OptAPrfState =>
          encBool (applyRegistryOpCompact (fun _ _ _ => true) p.2.2.2.1
            (decodeRegistryOp p.2.1.2)).1) ECall encBits := hacc.of_enc_eq fun _ => rfl
    have hElse := hreply.prod (hcall_kSt.prod (hreg'.prod hcall_cSt))
    refine ((ComputableInPolyTime.ite' hEqDid hThen hElse).isPPTOn.isOraclePPTOn
      (Operation := Unit)).congr fun p _ _ _ => ?_
    dsimp only [Function.comp_def]; split_ifs <;> simp
  have hUpdBranch : IsOraclePPTOn ECall (encPair encBits encState)
      (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × OptAPrfState =>
        let did := didFromKey inLen hmac ctxDid normId p.1.1.1.1 p.1.1.2
        let (cid, commit) := (Decoder.pair Decoder.bits Decoder.bits).decode p.2.1.2
        match registryLookup p.2.2.2.1 did with
        | some old =>
            if !old.tombstoned && decide (old.ver < 2 + verCap p.1.1.1.1) then
              let newVer := old.ver + 1
              let msg := authMessage did cid newVer commit
              if decide (msg.length < inLen p.1.1.1.1) then
                let padded := optAPad (inLen p.1.1.1.1) msg
                (fun tag =>
                  let hit := p.2.2.2.2.1.any fun c => (c.1 == padded) && (c.2 == tag)
                  let cands' := p.2.2.2.2.1.filter fun c => c.1 != padded
                  let reg' := registryReplace p.2.2.2.1 did
                    (RegistryRecord.mk cid newVer commit old.pkOwner tag false none)
                  (encPair encNat encBits (newVer, tag),
                    (p.2.2.1, reg', cands', p.2.2.2.2.2 || hit))) <$>
                  (List.take (outLen p.1.1.1.1) <$> ProbOracleComp.query ((), padded))
              else
                pure (encPair encNat encBits (newVer, []), (p.2.2.1, p.2.2.2.1, p.2.2.2.2))
            else pure ([], (p.2.2.1, p.2.2.2.1, p.2.2.2.2))
        | none => pure ([], (p.2.2.1, p.2.2.2.1, p.2.2.2.2))) := by
    have hdec := (Decoder.pair Decoder.bits Decoder.bits).computableInPolyTime.comp hcall_arg
    have hcid := (ComputableInPolyTime.fst _ _).comp hdec
    have hcom := (ComputableInPolyTime.snd _ _).comp hdec
    have hlook := computableInPolyTime_registryLookup hcall_reg hcall_did
    let defaultRec : RegistryRecord := RegistryRecord.mk [] 0 [] [] [] false none
    have hold := ComputableInPolyTime.optionGetDWithInput hlook (.const defaultRec)
    have hisSome := ComputableInPolyTime.optionIsSome hlook
    obtain ⟨_, hfver, _, hfpk, _, hftomb, _⟩ := computableInPolyTime_registryRecord_fields
    have hcapBin : ComputableInPolyTime
        (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × OptAPrfState => 2 + verCap p.1.1.1.1)
        ECall encNat :=
      ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.unary_add.comp
          ((ComputableInPolyTime.const 2).prod (hverCap.comp hcall_n)))
    have hguard := (hisSome.bool_and'
      (ComputableInPolyTime.bool_not.comp (hftomb.comp hold))).bool_and'
      (ComputableInDegree.natLt.computableInPolyTime.comp ((hfver.comp hold).prod hcapBin))
    have hnewVer := ComputableInDegree.natSucc.computableInPolyTime.comp (hfver.comp hold)
    have hmsg := computableInPolyTime_authMessage hcall_did hcid hnewVer hcom
    have hltIn := ComputableInDegree.natLt.computableInPolyTime.comp
      ((ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.length_bits.comp hmsg)).prod
        (ComputableInPolyTime.unary_to_binary.comp (hinLen.comp hcall_n)))
    have hpad := computableInPolyTime_optAPad (hinLen.comp hcall_n) hmsg
    have hq : IsOraclePPTOn ECall encBits
        (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × OptAPrfState =>
          let did := didFromKey inLen hmac ctxDid normId p.1.1.1.1 p.1.1.2
          let old := (registryLookup p.2.2.2.1 did).getD defaultRec
          let cc := (Decoder.pair Decoder.bits Decoder.bits).decode p.2.1.2
          List.take (outLen p.1.1.1.1) <$>
            ProbOracleComp.query ((), optAPad (inLen p.1.1.1.1)
              (authMessage did cc.1 (old.ver + 1) cc.2))) :=
      IsOraclePPTOn.query_take () hpad (houtLen.comp hcall_n)
    have hf1 := ComputableInPolyTime.fst ECall encBits
    have htag := ComputableInPolyTime.snd ECall encBits
    have hpadPV := hpad.comp hf1
    have hreply : ComputableInPolyTime
        (fun pv : (Caller × ((Bool ⊕ Bool) × List Bool) × OptAPrfState) × List Bool =>
          let did := didFromKey inLen hmac ctxDid normId pv.1.1.1.1.1 pv.1.1.1.2
          let old := (registryLookup pv.1.2.2.2.1 did).getD defaultRec
          encPair encNat encBits (old.ver + 1, pv.2))
        (encPair ECall encBits) encBits :=
      ((hnewVer.comp hf1).prod htag).of_enc_eq fun _ => rfl
    have hupdRec := computableInPolyTime_mkRegistryRecord
      (hcid.comp hf1) (hnewVer.comp hf1) (hcom.comp hf1)
      ((hfpk.comp hold).comp hf1) htag (.const false) (.const none)
    have hreg' := computableInPolyTime_registryReplace (hcall_reg.comp hf1) (hcall_did.comp hf1)
      hupdRec
    have hhit : ComputableInPolyTime
        (fun pv : (Caller × ((Bool ⊕ Bool) × List Bool) × OptAPrfState) × List Bool =>
          let did := didFromKey inLen hmac ctxDid normId pv.1.1.1.1.1 pv.1.1.1.2
          let old := (registryLookup pv.1.2.2.2.1 did).getD defaultRec
          let cc := (Decoder.pair Decoder.bits Decoder.bits).decode pv.1.2.1.2
          let padded := optAPad (inLen pv.1.1.1.1.1) (authMessage did cc.1 (old.ver + 1) cc.2)
          pv.1.2.2.2.2.1.any fun c => (c.1 == padded) && (c.2 == pv.2))
        (encPair ECall encBits) encBool := by
      refine ComputableInPolyTime.anyWithInput (hcall_cands.comp hf1) ?_
      have hpv := ComputableInPolyTime.fst (encPair ECall encBits) (encPair encBits encBits)
      have hc := ComputableInPolyTime.snd (encPair ECall encBits) (encPair encBits encBits)
      exact (ComputableInPolyTime.beq ((ComputableInPolyTime.fst _ _).comp hc)
        (hpadPV.comp hpv)).bool_and'
        (ComputableInPolyTime.beq ((ComputableInPolyTime.snd _ _).comp hc) (htag.comp hpv))
    have hcands' : ComputableInPolyTime
        (fun pv : (Caller × ((Bool ⊕ Bool) × List Bool) × OptAPrfState) × List Bool =>
          let did := didFromKey inLen hmac ctxDid normId pv.1.1.1.1.1 pv.1.1.1.2
          let old := (registryLookup pv.1.2.2.2.1 did).getD defaultRec
          let cc := (Decoder.pair Decoder.bits Decoder.bits).decode pv.1.2.1.2
          let padded := optAPad (inLen pv.1.1.1.1.1) (authMessage did cc.1 (old.ver + 1) cc.2)
          pv.1.2.2.2.2.1.filter fun c => c.1 != padded)
        (encPair ECall encBits) (encList (encPair encBits encBits)) := by
      refine ComputableInPolyTime.filterWithInput (hcall_cands.comp hf1) ?_
      have hpv := ComputableInPolyTime.fst (encPair ECall encBits) (encPair encBits encBits)
      have hc := ComputableInPolyTime.snd (encPair ECall encBits) (encPair encBits encBits)
      exact (ComputableInPolyTime.bool_not.comp
        (ComputableInPolyTime.beq ((ComputableInPolyTime.fst _ _).comp hc)
          (hpadPV.comp hpv))).of_enc_eq fun _ => rfl
    have hwon' := (hcall_won.comp hf1).bool_or' hhit
    let postFn (p : Caller × ((Bool ⊕ Bool) × List Bool) × OptAPrfState) (tag : List Bool) :
        List Bool × OptAPrfState :=
      let did := didFromKey inLen hmac ctxDid normId p.1.1.1.1 p.1.1.2
      let old := (registryLookup p.2.2.2.1 did).getD defaultRec
      let cc := (Decoder.pair Decoder.bits Decoder.bits).decode p.2.1.2
      let padded := optAPad (inLen p.1.1.1.1) (authMessage did cc.1 (old.ver + 1) cc.2)
      let hit := p.2.2.2.2.1.any fun c => (c.1 == padded) && (c.2 == tag)
      let cands' := p.2.2.2.2.1.filter fun c => c.1 != padded
      let reg' := registryReplace p.2.2.2.1 did
        (RegistryRecord.mk cc.1 (old.ver + 1) cc.2 old.pkOwner tag false none)
      (encPair encNat encBits (old.ver + 1, tag), (p.2.2.1, reg', cands', p.2.2.2.2.2 || hit))
    have hpost : ComputableInPolyTime (fun pv => postFn pv.1 pv.2)
        (encPair ECall encBits) (encPair encBits encState) :=
      (hreply.prod ((hcall_kSt.comp hf1).prod (hreg'.prod (hcands'.prod hwon')))).of_enc_eq
        fun _ => rfl
    have hQueryBranch := hq.map_with (f := postFn) hpost
    have hTooLong : IsOraclePPTOn (Operation := Unit) ECall (encPair encBits encState)
        (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × OptAPrfState =>
          let did := didFromKey inLen hmac ctxDid normId p.1.1.1.1 p.1.1.2
          let old := (registryLookup p.2.2.2.1 did).getD defaultRec
          pure (encPair encNat encBits (old.ver + 1, []), (p.2.2.1, p.2.2.2.1, p.2.2.2.2))) :=
      (((hnewVer.prod (.const [])).of_enc_eq fun _ => rfl).prod
        (hcall_kSt.prod (hcall_reg.prod hcall_cSt))).isPPTOn.isOraclePPTOn (Operation := Unit)
    have hIdle : IsOraclePPTOn (Operation := Unit) ECall (encPair encBits encState)
        (fun p : Caller × ((Bool ⊕ Bool) × List Bool) × OptAPrfState =>
          pure ([], (p.2.2.1, p.2.2.2.1, p.2.2.2.2))) :=
      ((ComputableInPolyTime.const []).prod
        (hcall_kSt.prod (hcall_reg.prod hcall_cSt))).isPPTOn.isOraclePPTOn (Operation := Unit)
    refine (IsOraclePPTOn.cond hguard (IsOraclePPTOn.cond hltIn hQueryBranch hTooLong) hIdle).congr
      fun p _ _ _ => ?_
    cases hl : registryLookup p.2.2.2.1
        (didFromKey inLen hmac ctxDid normId p.1.1.1.1 p.1.1.2) with
    | none => simp [hl]
    | some old =>
        by_cases hok : (!old.tombstoned && decide (old.ver < 2 + verCap p.1.1.1.1)) = true
        · by_cases hltm :
              (authMessage (didFromKey inLen hmac ctxDid normId p.1.1.1.1 p.1.1.2)
                ((Decoder.pair Decoder.bits Decoder.bits).decode p.2.1.2).1 (old.ver + 1)
                ((Decoder.pair Decoder.bits Decoder.bits).decode p.2.1.2).2).length <
                inLen p.1.1.1.1
          · simp [hl, hok, hltm, postFn]
          · simp [hl, hok, hltm]
        · simp [hl, Bool.eq_false_iff.mpr hok]
  have hRegBranch := IsOraclePPTOn.cond hregCh hWriteBranch hUpdBranch
  have hKdfBranch := IsOraclePPTOn.cond hkdfCh hHkdfBranch hArgonBranch
  refine (IsOraclePPTOn.cond hisLeft hKdfBranch hRegBranch).congr fun p _ _ _ => ?_
  rcases p with ⟨c, ⟨op, arg⟩, ⟨⟨cA, cH⟩, ⟨reg, ⟨cands, won⟩⟩⟩⟩
  cases op with
  | inl b => cases b <;> simp only [Sum.isLeft_inl, Sum.elim_inl, id_eq, Bool.false_eq_true,
      ↓reduceIte, mapOptAPrfHandler]
  | inr b =>
      cases b with
      | true => simp only [Sum.isLeft_inr, Sum.elim_inr, id_eq, Bool.false_eq_true,
          ↓reduceIte, mapOptAPrfHandler]
      | false =>
          simp only [Sum.isLeft_inr, Sum.elim_inr, id_eq, Bool.false_eq_true,
            ↓reduceIte, mapOptAPrfHandler]

/-- `mapOptAToPrfDistinguisher` preserves strict uniform oracle-PPT admissibility
(`IsOraclePPT`). -/
theorem isOraclePPT_mapOptAToPrfDistinguisher
    {inLen outLen verCap : ℕ → ℕ} {hmac : List Bool → List Bool → List Bool}
    {ctxDid normId initCid initCommit : ℕ → List Bool}
    (hinLen : ComputableInPolyTime inLen encUnary encUnary)
    (houtLen : ComputableInPolyTime outLen encUnary encUnary)
    (hverCap : ComputableInPolyTime verCap encUnary encUnary)
    (hhmac : ComputableInPolyTime (fun p : List Bool × List Bool => hmac p.1 p.2)
      (encPair encBits encBits) encBits)
    (hctx : ComputableInPolyTime ctxDid encUnary encBits)
    (hnorm : ComputableInPolyTime normId encUnary encBits)
    (hinitCid : ComputableInPolyTime initCid encUnary encBits)
    (hinitCommit : ComputableInPolyTime initCommit encUnary encBits)
    {A : MapDAdversary} (hA : IsOraclePPT (encFinEnum Unit) A) :
    IsOraclePPT encBool
      (mapOptAToPrfDistinguisher inLen outLen verCap hmac ctxDid normId initCid initCommit A) := by
  let E0 := encPair encUnary encBits
  let E1 := encPair E0 encBits
  let Caller := ((ℕ × List Bool) × List Bool) × List Bool
  let encCaller : Caller ↪ List Bool := encPair E1 encBits
  let KState := KdfCache × KdfCache
  let encKState : KState ↪ List Bool :=
    encPair (encMemoCache encBits encBits) (encMemoCache encBits encBits)
  let CState := List (List Bool × List Bool) × Bool
  let encCState : CState ↪ List Bool :=
    encPair (encList (encPair encBits encBits)) encBool
  let RState := RegistryState × CState
  let encRState : RState ↪ List Bool := encPair encRegistryState encCState
  let encState : OptAPrfState ↪ List Bool := encPair encKState encRState
  have hsamp : IsOraclePPTOn (Operation := Unit) E0 encBits
      (fun p : ℕ × List Bool => ProbOracleComp.sample (BitString.sampleList p.1)) :=
    (ComputableInPolyTime.sampleList (ComputableInPolyTime.fst encUnary encBits)).isOraclePPTOn
      (Operation := Unit)
  have h1n : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.1.1) E1 encUnary :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have h1k : ComputableInPolyTime (fun p : (ℕ × List Bool) × List Bool => p.2) E1 encBits :=
    ComputableInPolyTime.snd _ _
  have h1did : ComputableInPolyTime
      (fun p : (ℕ × List Bool) × List Bool => didFromKey inLen hmac ctxDid normId p.1.1 p.2)
      E1 encBits :=
    computableInPolyTime_prfOracle_comp hhmac (hinLen.comp h1n) h1k
      (((hctx.comp h1n).prod (hnorm.comp h1n)).of_enc_eq fun _ => rfl)
  have h1m1 := computableInPolyTime_authMessage h1did (hinitCid.comp h1n) (.const 1)
    (hinitCommit.comp h1n)
  have h1lt := ComputableInDegree.natLt.computableInPolyTime.comp
    ((ComputableInPolyTime.unary_to_binary.comp (ComputableInPolyTime.length_bits.comp h1m1)).prod
      (ComputableInPolyTime.unary_to_binary.comp (hinLen.comp h1n)))
  have h1pad := computableInPolyTime_optAPad (hinLen.comp h1n) h1m1
  have hq1 : IsOraclePPTOn E1 encBits
      (fun p : (ℕ × List Bool) × List Bool =>
        let did := didFromKey inLen hmac ctxDid normId p.1.1 p.2
        let m₁ := authMessage did (initCid p.1.1) 1 (initCommit p.1.1)
        if decide (m₁.length < inLen p.1.1) then
          List.take (outLen p.1.1) <$> ProbOracleComp.query ((), optAPad (inLen p.1.1) m₁)
        else pure []) :=
    IsOraclePPTOn.cond h1lt (IsOraclePPTOn.query_take () h1pad (houtLen.comp h1n))
      ((ComputableInPolyTime.const []).isPPTOn.isOraclePPTOn (Operation := Unit))
  have hcn : ComputableInPolyTime (fun c : Caller => c.1.1.1) encCaller encUnary :=
    h1n.comp (ComputableInPolyTime.fst _ _)
  have hckIdx : ComputableInPolyTime (fun c : Caller => c.1.2) encCaller encBits :=
    h1k.comp (ComputableInPolyTime.fst _ _)
  have hctag : ComputableInPolyTime (fun c : Caller => c.2) encCaller encBits :=
    ComputableInPolyTime.snd _ _
  have hcdid : ComputableInPolyTime
      (fun c : Caller => didFromKey inLen hmac ctxDid normId c.1.1.1 c.1.2) encCaller encBits :=
    h1did.comp (ComputableInPolyTime.fst _ _)
  have hcview : ComputableInPolyTime
      (fun c : Caller => encOptAView
        (didFromKey inLen hmac ctxDid normId c.1.1.1 c.1.2,
          initCid c.1.1.1, initCommit c.1.1.1, c.2)) encCaller encBits :=
    (hcdid.prod ((hinitCid.comp hcn).prod ((hinitCommit.comp hcn).prod hctag))).of_enc_eq
      fun _ => rfl
  have hprep : ComputableInPolyTime
      (fun c : Caller => (c.1.1.1, encOptAView
        (didFromKey inLen hmac ctxDid normId c.1.1.1 c.1.2,
          initCid c.1.1.1, initCommit c.1.1.1, c.2)))
      encCaller (encPair encUnary encBits) := hcn.prod hcview
  have hinitSt : ComputableInPolyTime
      (fun c : Caller =>
        ((([], []), (mapOptAInitReg (didFromKey inLen hmac ctxDid normId c.1.1.1 c.1.2)
          (initCid c.1.1.1) (initCommit c.1.1.1), ([], false))) : OptAPrfState))
      encCaller encState := by
    have hrec := computableInPolyTime_mkRegistryRecord (hinitCid.comp hcn) (.const 1)
      (hinitCommit.comp hcn) (.const []) (.const []) (.const false) (.const none)
    have hreg : ComputableInPolyTime
        (fun c : Caller =>
          mapOptAInitReg (didFromKey inLen hmac ctxDid normId c.1.1.1 c.1.2)
            (initCid c.1.1.1) (initCommit c.1.1.1))
        encCaller encRegistryState :=
      ComputableInPolyTime.cons' (hcdid.prod hrec) (.const [])
    have hnilK : ComputableInPolyTime (fun _ : Caller => (([], []) : KdfCache × KdfCache))
        encCaller encKState := .const ([], [])
    have hnilC : ComputableInPolyTime (fun _ : Caller => (([], false) : CState))
        encCaller encCState := .const ([], false)
    exact hnilK.prod (hreg.prod hnilC)
  obtain ⟨cd, dd, hdecBound⟩ := decRegistryOpTuple.computableInPolyTime.polyBounded_length.exists_le
  let decP (wLen : ℕ) : ℕ := cd * (wLen + 1) ^ dd
  let resources (c : Caller) (w : List Bool) : ℕ :=
    80 * decP w.length + 32 * w.length + 16 * c.1.1.1 + 16 * inLen c.1.1.1 +
      16 * outLen c.1.1.1 + 16 * (2 + verCap c.1.1.1) + 220
  have hresPoly : ComputableInPolyTime (fun p : Caller × List Bool => resources p.1 p.2)
      (encPair encCaller encBits) encUnary := by
    have hp1 := ComputableInPolyTime.fst encCaller encBits
    have hpn := hcn.comp hp1
    have hpIn := (hinLen.comp hcn).comp hp1
    have hpOut := (houtLen.comp hcn).comp hp1
    have hpVerCap := (hverCap.comp hcn).comp hp1
    have hpWLen :=
      ComputableInPolyTime.length_bits.comp (ComputableInPolyTime.snd encCaller encBits)
    have hdecP : ComputableInPolyTime (fun p : Caller × List Bool => decP p.2.length)
        (encPair encCaller encBits) encUnary := by dsimp only [decP]; polytime
    dsimp only [resources]
    polytime
  have hrun : IsOraclePPTOn encCaller (encPair (encFinEnum Unit) encState)
      (fun c : Caller =>
        let did := didFromKey inLen hmac ctxDid normId c.1.1.1 c.1.2
        let view := encOptAView (did, initCid c.1.1.1, initCommit c.1.1.1, c.2)
        (OracleComp.interpret
          (OracleComp.sumHandler
            (fun k => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin k)))
            (mapOptAPrfHandler inLen outLen verCap c.1.1.1 did))
          (A c.1.1.1 view)).run
          (([], []),
            (mapOptAInitReg did (initCid c.1.1.1) (initCommit c.1.1.1), ([], false)))) := by
    apply hA.run_interpret_preprocess_open
      (operationEncoding := encSum encBool encBool) (stateEncoding := encState)
      (handler := fun c =>
        mapOptAPrfHandler inLen outLen verCap c.1.1.1
          (didFromKey inLen hmac ctxDid normId c.1.1.1 c.1.2))
      (prepare := fun c : Caller =>
        (c.1.1.1, encOptAView (didFromKey inLen hmac ctxDid normId c.1.1.1 c.1.2,
          initCid c.1.1.1, initCommit c.1.1.1, c.2)))
      (initial := fun c : Caller =>
        (([], []),
          (mapOptAInitReg (didFromKey inLen hmac ctxDid normId c.1.1.1 c.1.2)
            (initCid c.1.1.1) (initCommit c.1.1.1), ([], false))))
      (resources := resources)
      hprep (isOraclePPTOn_mapOptAPrfHandler hinLen houtLen hverCap hhmac hctx hnorm)
      hinitSt
      (fun c st =>
        (∀ e ∈ st.1.1, e.2.length ≤ c.1.1.1) ∧ (∀ e ∈ st.1.2, e.2.length ≤ c.1.1.1))
      (fun _ => ⟨(fun _ h => nomatch h), (fun _ h => nomatch h)⟩)
      hresPoly
    intro c req st hinv res hres
    rcases req with ⟨op, arg⟩
    rcases st with ⟨⟨cA, cH⟩, ⟨reg, ⟨cands, won⟩⟩⟩
    rcases hinv with ⟨hinvA, hinvH⟩
    cases op with
    | inl b =>
        cases b with
        | false =>
            simp only [mapOptAPrfHandler, ProbOracleComp.support_sample, ProbComp.eval_map,
              ProbComp.eval_memoize, BitString.eval_sampleList, PMF.mem_support_map_iff] at hres
            obtain ⟨r, hr, rfl⟩ := hres
            have hcall := memoize_call_size_le encBits encBits
              (fun _ => BitString.uniformList c.1.1.1) arg cA c.1.1.1
              (by simpa [encBits_apply] using hinvA)
              (fun _ hv => le_of_eq (BitString.length_of_mem_support_uniformList hv)) r hr
            simp only [encBits_apply] at hcall; rcases hcall with ⟨hr1, hr2, hgrow⟩
            have hs1 : (encState ((r.2, cH), (reg, (cands, won)))).length =
                2 * (encKState (r.2, cH)).length + 1 + (encRState (reg, (cands, won))).length :=
              length_encPair ((r.2, cH), (reg, (cands, won)))
            have hs0 : (encState ((cA, cH), (reg, (cands, won)))).length =
                2 * (encKState (cA, cH)).length + 1 + (encRState (reg, (cands, won))).length :=
              length_encPair ((cA, cH), (reg, (cands, won)))
            have hk1 := length_encKState_optA r.2 cH
            have hk0 := length_encKState_optA cA cH
            dsimp only [resources, encKState] at *
            exact ⟨⟨hr2, hinvH⟩, by omega, by omega⟩
        | true =>
            simp only [mapOptAPrfHandler, ProbOracleComp.support_sample, ProbComp.eval_map,
              ProbComp.eval_memoize, BitString.eval_sampleList, PMF.mem_support_map_iff] at hres
            obtain ⟨r, hr, rfl⟩ := hres
            have hcall := memoize_call_size_le encBits encBits
              (fun _ => BitString.uniformList c.1.1.1) arg cH c.1.1.1
              (by simpa [encBits_apply] using hinvH)
              (fun _ hv => le_of_eq (BitString.length_of_mem_support_uniformList hv)) r hr
            simp only [encBits_apply] at hcall; rcases hcall with ⟨hr1, hr2, hgrow⟩
            have hs1 : (encState ((cA, r.2), (reg, (cands, won)))).length =
                2 * (encKState (cA, r.2)).length + 1 + (encRState (reg, (cands, won))).length :=
              length_encPair ((cA, r.2), (reg, (cands, won)))
            have hs0 : (encState ((cA, cH), (reg, (cands, won)))).length =
                2 * (encKState (cA, cH)).length + 1 + (encRState (reg, (cands, won))).length :=
              length_encPair ((cA, cH), (reg, (cands, won)))
            have hk1 := length_encKState_optA cA r.2
            have hk0 := length_encKState_optA cA cH
            dsimp only [resources, encKState] at *
            exact ⟨⟨hinvA, hr2⟩, by omega, by omega⟩
    | inr ch =>
        set did := didFromKey inLen hmac ctxDid normId c.1.1.1 c.1.2
        cases ch with
        | true =>
            simp only [mapOptAPrfHandler] at hres
            by_cases htEq : (decodeRegistryOp arg).targetDid = did
            · simp only [htEq, beq_self_eq_true, ↓reduceIte] at hres
              have heq := OracleComp.eq_of_mem_supportWith_pure hres
              subst heq; dsimp only
              refine ⟨⟨hinvA, hinvH⟩, (by
                simp only [encBool_apply, List.length_singleton, resources]; omega), ?_⟩
              have hdecL : (encRegistryOpTuple (decRegistryOpTuple.decode arg)).length ≤
                  decP arg.length := by simpa [decP, encBits_apply] using hdecBound arg
              set cands' : List (List Bool × List Bool) :=
                if optAIsStructValidWrite (inLen c.1.1.1) did reg (decodeRegistryOp arg) then
                  (optAPad (inLen c.1.1.1) (decodeRegistryOp arg).authPayload,
                    (decodeRegistryOp arg).authProof) :: cands
                else cands
              have hs1 : (encState ((cA, cH), (reg, (cands', won)))).length =
                  2 * (encKState (cA, cH)).length + 1 + (encRState (reg, (cands', won))).length :=
                length_encPair ((cA, cH), (reg, (cands', won)))
              have hs0 : (encState ((cA, cH), (reg, (cands, won)))).length =
                  2 * (encKState (cA, cH)).length + 1 + (encRState (reg, (cands, won))).length :=
                length_encPair ((cA, cH), (reg, (cands, won)))
              by_cases hval : optAIsStructValidWrite (inLen c.1.1.1) did reg
                  (decodeRegistryOp arg) = true
              · have hc' : cands' =
                    (optAPad (inLen c.1.1.1) (decodeRegistryOp arg).authPayload,
                      (decodeRegistryOp arg).authProof) :: cands := by simp [cands', hval]
                rw [hc'] at hs1
                change (encState ((cA, cH), (reg, (cands', won)))).length ≤ _
                rw [hc']
                have hltp : (decodeRegistryOp arg).authPayload.length < inLen c.1.1.1 := by
                  simp only [optAIsStructValidWrite_eq, Bool.and_eq_true,
                    decide_eq_true_eq] at hval
                  exact hval.1.2
                have hproofL : (decodeRegistryOp arg).authProof.length ≤ decP arg.length :=
                  (length_decodedOp_authProof_le arg).trans hdecL
                have hr1 : (encRState (reg,
                    ((optAPad (inLen c.1.1.1) (decodeRegistryOp arg).authPayload,
                      (decodeRegistryOp arg).authProof) :: cands, won))).length =
                    2 * (encRegistryState reg).length + 1 +
                    (2 * (2 * (2 * (optAPad (inLen c.1.1.1)
                        (decodeRegistryOp arg).authPayload).length +
                      1 + (decodeRegistryOp arg).authProof.length) + 1 +
                      (encList (encPair encBits encBits) cands).length) + 1 +
                      (encBool won).length) := by
                  have h1 := length_encPair (enc₁ := encRegistryState) (enc₂ := encCState)
                    (reg, ((optAPad (inLen c.1.1.1) (decodeRegistryOp arg).authPayload,
                      (decodeRegistryOp arg).authProof) :: cands, won))
                  have h2 := length_encPair (enc₁ := encList (encPair encBits encBits))
                    (enc₂ := encBool)
                    ((optAPad (inLen c.1.1.1) (decodeRegistryOp arg).authPayload,
                      (decodeRegistryOp arg).authProof) :: cands, won)
                  have h3 : (encList (encPair encBits encBits)
                      ((optAPad (inLen c.1.1.1) (decodeRegistryOp arg).authPayload,
                        (decodeRegistryOp arg).authProof) :: cands)).length =
                      2 * (2 * (optAPad (inLen c.1.1.1)
                          (decodeRegistryOp arg).authPayload).length +
                        1 + (decodeRegistryOp arg).authProof.length) + 1 +
                        (encList (encPair encBits encBits) cands).length := by
                    simp only [encList_cons, List.length_append, length_frame, length_encPair,
                      encBits_apply]
                  dsimp only [encRState, encCState] at h1 h2 ⊢; omega
                have hr0 : (encRState (reg, (cands, won))).length =
                    2 * (encRegistryState reg).length + 1 +
                    (2 * (encList (encPair encBits encBits) cands).length + 1 +
                      (encBool won).length) := by
                  have h1 := length_encPair (enc₁ := encRegistryState) (enc₂ := encCState)
                    (reg, (cands, won))
                  have h2 := length_encPair (enc₁ := encList (encPair encBits encBits))
                    (enc₂ := encBool) (cands, won)
                  dsimp only [encRState, encCState] at h1 h2 ⊢; omega
                rw [optAPad_length hltp] at hr1
                dsimp only [resources] at *; omega
              · have hc' : cands' = cands := by simp [cands', hval]
                change (encState ((cA, cH), (reg, (cands', won)))).length ≤ _
                rw [hc']; omega
            · simp only [beq_eq_false_iff_ne.mpr htEq, Bool.false_eq_true, ↓reduceIte] at hres
              have heq := OracleComp.eq_of_mem_supportWith_pure hres
              subst heq; dsimp only
              have hdecL : (encRegistryOpTuple (decRegistryOpTuple.decode arg)).length ≤
                  decP arg.length := by simpa [decP, encBits_apply] using hdecBound arg
              have hregL : (encRegistryState (applyRegistryOpCompact (fun _ _ _ => true) reg
                  (decodeRegistryOp arg)).2).length ≤
                  (encRegistryState reg).length + 24 * decP arg.length + 30 :=
                (length_applyRegistryOpCompact_decode_le _ reg arg).trans (by omega)
              have hs1 : (encState ((cA, cH), ((applyRegistryOpCompact (fun _ _ _ => true) reg
                  (decodeRegistryOp arg)).2, (cands, won)))).length =
                  2 * (encKState (cA, cH)).length + 1 +
                  (2 * (encRegistryState (applyRegistryOpCompact (fun _ _ _ => true) reg
                    (decodeRegistryOp arg)).2).length + 1 +
                    (encCState (cands, won)).length) := by
                simp only [encState, encRState, length_encPair]
              have hs0 : (encState ((cA, cH), (reg, (cands, won)))).length =
                  2 * (encKState (cA, cH)).length + 1 +
                  (2 * (encRegistryState reg).length + 1 +
                    (encCState (cands, won)).length) := by
                simp only [encState, encRState, length_encPair]
              dsimp only [resources]
              exact ⟨⟨hinvA, hinvH⟩, (by simp only [encBool_apply, List.length_singleton]; omega),
                by omega⟩
        | false =>
            simp only [mapOptAPrfHandler] at hres
            cases hl : registryLookup reg did with
            | none =>
                rw [hl] at hres
                have heq := OracleComp.eq_of_mem_supportWith_pure hres
                subst heq; exact ⟨⟨hinvA, hinvH⟩, by simp, by dsimp only; omega⟩
            | some old =>
                rw [hl] at hres; dsimp only at hres
                by_cases hok : (!old.tombstoned && decide (old.ver < 2 + verCap c.1.1.1)) = true
                · have hlt : old.ver < 2 + verCap c.1.1.1 := by
                    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok; exact hok.2
                  have hnatLen : (encNat (old.ver + 1)).length ≤ 2 + verCap c.1.1.1 := by
                    have hsz : (encNat (old.ver + 1)).length ≤ old.ver + 1 := by
                      rw [encNat_apply, Nat.size_eq_bits_len]
                      exact Nat.size_le.mpr Nat.lt_two_pow_self
                    omega
                  by_cases hltm : (authMessage did
                      ((Decoder.pair Decoder.bits Decoder.bits).decode arg).1 (old.ver + 1)
                      ((Decoder.pair Decoder.bits Decoder.bits).decode arg).2).length <
                      inLen c.1.1.1
                  · simp only [hok, hltm, decide_true, ↓reduceIte,
                      OracleComp.mem_supportWith_map_iff] at hres
                    obtain ⟨tag, htag, rfl⟩ := hres
                    obtain ⟨rawTag, _, rfl⟩ := htag
                    dsimp only
                    have htagL : (List.take (outLen c.1.1.1) rawTag).length ≤ outLen c.1.1.1 :=
                      List.length_take_le _ _
                    have hpair := length_unframe_add_dropFrame_le arg
                    set cid := ((Decoder.pair Decoder.bits Decoder.bits).decode arg).1
                    set com := ((Decoder.pair Decoder.bits Decoder.bits).decode arg).2
                    have hcidL : cid.length ≤ arg.length := by
                      change (unframe arg).length ≤ arg.length; omega
                    have hcomL : com.length ≤ arg.length := by
                      change (dropFrame arg).length ≤ arg.length; omega
                    have hreplyL : (encPair encNat encBits
                        (old.ver + 1, List.take (outLen c.1.1.1) rawTag)).length ≤
                        2 * (2 + verCap c.1.1.1) + outLen c.1.1.1 + 1 := by
                      rw [length_encPair]; simp only [encBits_apply]; omega
                    set reg' := registryReplace reg did
                      (RegistryRecord.mk cid (old.ver + 1) com old.pkOwner
                        (List.take (outLen c.1.1.1) rawTag) false none)
                    have hregL : (encRegistryState reg').length ≤
                        (encRegistryState reg).length + 8 * arg.length +
                          4 * (2 + verCap c.1.1.1) + 4 * outLen c.1.1.1 + 16 := by
                      have hrr := length_registryReplace_of_lookup_some reg hl
                        (RegistryRecord.mk cid (old.ver + 1) com old.pkOwner
                          (List.take (outLen c.1.1.1) rawTag) false none)
                      rw [length_encRegistryRecord, length_encRegistryRecord] at hrr
                      have hnone : (encOption encBits none).length = 0 := by simp
                      simp only [hnone] at hrr; dsimp only [reg']; omega
                    set padded := optAPad (inLen c.1.1.1) (authMessage did cid (old.ver + 1) com)
                    have hfiltL : (encList (encPair encBits encBits)
                        (cands.filter fun c => c.1 != padded)).length ≤
                        (encList (encPair encBits encBits) cands).length :=
                      length_encList_filter_le (encPair encBits encBits) _ cands
                    have hs1 : (encState ((cA, cH), (reg', (cands.filter fun c => c.1 != padded,
                        won || cands.any fun c0 => (c0.1 == padded) &&
                          (c0.2 == List.take (outLen c.1.1.1) rawTag))))).length =
                        2 * (encKState (cA, cH)).length + 1 +
                        (2 * (encRegistryState reg').length + 1 +
                          (2 * (encList (encPair encBits encBits)
                            (cands.filter fun c => c.1 != padded)).length + 1 + 1)) := by
                      have h1 := length_encPair (enc₁ := encKState) (enc₂ := encRState)
                        ((cA, cH), (reg', (cands.filter fun c => c.1 != padded,
                          won || cands.any fun c0 => (c0.1 == padded) &&
                            (c0.2 == List.take (outLen c.1.1.1) rawTag))))
                      have h2 := length_encPair (enc₁ := encRegistryState) (enc₂ := encCState)
                        (reg', (cands.filter fun c => c.1 != padded,
                          won || cands.any fun c0 => (c0.1 == padded) &&
                            (c0.2 == List.take (outLen c.1.1.1) rawTag)))
                      have h3 := length_encPair (enc₁ := encList (encPair encBits encBits))
                        (enc₂ := encBool)
                        (cands.filter fun c => c.1 != padded,
                          won || cands.any fun c0 => (c0.1 == padded) &&
                            (c0.2 == List.take (outLen c.1.1.1) rawTag))
                      have hb : (encBool (won || cands.any fun c0 => (c0.1 == padded) &&
                          (c0.2 == List.take (outLen c.1.1.1) rawTag))).length = 1 := by
                        simp [encBool_apply]
                      dsimp only [encState, encRState, encCState] at h1 h2 h3 ⊢; omega
                    have hs0 : (encState ((cA, cH), (reg, (cands, won)))).length =
                        2 * (encKState (cA, cH)).length + 1 +
                        (2 * (encRegistryState reg).length + 1 +
                          (2 * (encList (encPair encBits encBits) cands).length + 1 + 1)) := by
                      have h1 := length_encPair (enc₁ := encKState) (enc₂ := encRState)
                        ((cA, cH), (reg, (cands, won)))
                      have h2 := length_encPair (enc₁ := encRegistryState) (enc₂ := encCState)
                        (reg, (cands, won))
                      have h3 := length_encPair (enc₁ := encList (encPair encBits encBits))
                        (enc₂ := encBool) (cands, won)
                      have hb : (encBool won).length = 1 := by simp [encBool_apply]
                      dsimp only [encState, encRState, encCState] at h1 h2 h3 ⊢; omega
                    dsimp only [resources]
                    exact ⟨⟨hinvA, hinvH⟩, by omega, by omega⟩
                  · simp only [hok, hltm, decide_false, Bool.false_eq_true, ↓reduceIte] at hres
                    have heq := OracleComp.eq_of_mem_supportWith_pure hres
                    subst heq; dsimp only
                    have hreplyL : (encPair encNat encBits (old.ver + 1, [])).length ≤
                        2 * (2 + verCap c.1.1.1) + 1 := by
                      rw [length_encPair]; simp only [encBits_apply, List.length_nil]; omega
                    dsimp only [resources]
                    exact ⟨⟨hinvA, hinvH⟩, by omega, by omega⟩
                · simp only [Bool.eq_false_iff.mpr hok, Bool.false_eq_true, ↓reduceIte] at hres
                  have heq := OracleComp.eq_of_mem_supportWith_pure hres
                  subst heq; exact ⟨⟨hinvA, hinvH⟩, by simp, by dsimp only; omega⟩
  let EOut := encPair encCaller (encPair (encFinEnum Unit) encState)
  have hout_c : ComputableInPolyTime (fun p : Caller × Unit × OptAPrfState => p.1)
      EOut encCaller := ComputableInPolyTime.fst _ _
  have hout_n : ComputableInPolyTime (fun p : Caller × Unit × OptAPrfState => p.1.1.1.1)
      EOut encUnary := hcn.comp hout_c
  have hout_cSt : ComputableInPolyTime
      (fun p : Caller × Unit × OptAPrfState => p.2.2.2.2) EOut encCState :=
    (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)))
  have hout_cands : ComputableInPolyTime
      (fun p : Caller × Unit × OptAPrfState => p.2.2.2.2.1)
      EOut (encList (encPair encBits encBits)) := (ComputableInPolyTime.fst _ _).comp hout_cSt
  have hout_won : ComputableInPolyTime
      (fun p : Caller × Unit × OptAPrfState => p.2.2.2.2.2) EOut encBool :=
    (ComputableInPolyTime.snd _ _).comp hout_cSt
  have hout_msgs : ComputableInPolyTime
      (fun p : Caller × Unit × OptAPrfState => p.2.2.2.2.1.map Prod.fst)
      EOut (encList encBits) :=
    ComputableInPolyTime.mapWith (par := fun _ : Caller × Unit × OptAPrfState => ())
      (f := fun q : Unit × (List Bool × List Bool) => q.2.1)
      ((ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _))
      (.const (encOut := encFinEnum Unit) ()) hout_cands
  have hout_uniq : ComputableInPolyTime
      (fun p : Caller × Unit × OptAPrfState =>
        (p.2.2.2.2.1.map Prod.fst).eraseDupsBy (fun a b => a == b))
      EOut (encList encBits) :=
    ComputableInPolyTime.eraseDupsByWithInput hout_msgs
      (ComputableInPolyTime.beq
        ((ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _))
        (ComputableInPolyTime.snd _ _))
  have hmapM : IsOraclePPTOn EOut (encList encBits)
      (fun p : Caller × Unit × OptAPrfState =>
        ((p.2.2.2.2.1.map Prod.fst).eraseDupsBy (fun a b => a == b)).mapM fun x =>
          List.take (outLen p.1.1.1.1) <$> ProbOracleComp.query ((), x)) :=
    IsOraclePPTOn.mapM_query_take () hout_uniq (houtLen.comp hout_n)
  let EFin := encPair EOut (encList encBits)
  have hf1 : ComputableInPolyTime
      (fun q : (Caller × Unit × OptAPrfState) × List (List Bool) => q.1) EFin EOut :=
    ComputableInPolyTime.fst _ _
  have hf2 : ComputableInPolyTime
      (fun q : (Caller × Unit × OptAPrfState) × List (List Bool) => q.2) EFin (encList encBits) :=
    ComputableInPolyTime.snd _ _
  have hzip : ComputableInPolyTime
      (fun q : (Caller × Unit × OptAPrfState) × List (List Bool) =>
        ((q.1.2.2.2.2.1.map Prod.fst).eraseDupsBy (fun a b => a == b)).zip q.2)
      EFin (encList (encPair encBits encBits)) :=
    (ComputableInPolyTime.zip encBits encBits).comp ((hout_uniq.comp hf1).prod hf2)
  have hany : ComputableInPolyTime
      (fun q : (Caller × Unit × OptAPrfState) × List (List Bool) =>
        (((q.1.2.2.2.2.1.map Prod.fst).eraseDupsBy (fun a b => a == b)).zip q.2).any fun pair =>
          q.1.2.2.2.2.1.any fun c => (c.1 == pair.1) && (c.2 == pair.2))
      EFin encBool := by
    refine ComputableInPolyTime.anyWithInput hzip ?_
    refine ComputableInPolyTime.anyWithInput
      ((hout_cands.comp hf1).comp (ComputableInPolyTime.fst _ _)) ?_
    have hp1 := ComputableInPolyTime.fst
      (encPair EFin (encPair encBits encBits)) (encPair encBits encBits)
    have hpair := (ComputableInPolyTime.snd _ _).comp hp1
    have hc := ComputableInPolyTime.snd
      (encPair EFin (encPair encBits encBits)) (encPair encBits encBits)
    exact (ComputableInPolyTime.beq ((ComputableInPolyTime.fst _ _).comp hc)
      ((ComputableInPolyTime.fst _ _).comp hpair)).bool_and'
      (ComputableInPolyTime.beq ((ComputableInPolyTime.snd _ _).comp hc)
        ((ComputableInPolyTime.snd _ _).comp hpair))
  have hcheck : ComputableInPolyTime
      (fun q : (Caller × Unit × OptAPrfState) × List (List Bool) =>
        q.1.2.2.2.2.2 ||
        (((q.1.2.2.2.2.1.map Prod.fst).eraseDupsBy (fun a b => a == b)).zip q.2).any fun pair =>
          q.1.2.2.2.2.1.any fun c => (c.1 == pair.1) && (c.2 == pair.2))
      EFin encBool := (hout_won.comp hf1).bool_or' hany
  have hpostStep : IsOraclePPTOn EOut encBool
      (fun p : Caller × Unit × OptAPrfState => do
        let cands := p.2.2.2.2.1
        let won := p.2.2.2.2.2
        let uniqueMsgs := (cands.map Prod.fst).eraseDupsBy (fun a b => a == b)
        let tags ← uniqueMsgs.mapM fun x =>
          List.take (outLen p.1.1.1.1) <$> ProbOracleComp.query ((), x)
        return won || (uniqueMsgs.zip tags).any fun pair =>
          cands.any fun c => (c.1 == pair.1) && (c.2 == pair.2)) :=
    (hmapM.map_with (f := fun p tags =>
      p.2.2.2.2.2 ||
      (((p.2.2.2.2.1.map Prod.fst).eraseDupsBy (fun a b => a == b)).zip tags).any fun pair =>
        p.2.2.2.2.1.any fun c => (c.1 == pair.1) && (c.2 == pair.2)) hcheck).congr
      fun _ _ _ _ => by simp [ProbOracleComp.runWith_map]
  have hstep1 := hrun.keep_input.bind hpostStep
  have hstep0 := hq1.keep_input.bind hstep1
  have hfull := hsamp.keep_input.bind hstep0
  refine (hfull.congr fun p _ _ _ => ?_).isOraclePPT
  dsimp only [mapOptAToPrfDistinguisher]
  simp only [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map, PMF.bind_map,
    Function.comp_def]
  congr 1; funext kIdx
  dsimp only [Prod.map, id_eq]
  split_ifs <;> simp [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_map,
    PMF.map, Prod.map, Function.comp_def]

end Papers.arxiv_2603_02690
