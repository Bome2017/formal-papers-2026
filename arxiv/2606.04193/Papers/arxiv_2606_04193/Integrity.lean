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

public import Papers.arxiv_2606_04193.Defs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Probabilistic.Oracle.Composition
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Languages.Probabilistic.Norm
import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Probability.PMF.Bind

/-!
# Integrity, Owner-Key Binding, and Independence of Attestation

Formalization of Sello's signature-based security guarantees from Juan Figuera,
"Notarized Agents: Receiver-Attested Confidential Receipts for AI Agent Actions"
(`arXiv:2606.04193`, Sections 4.2, 5.1, and 5.3).

## Main definitions

* `TokenSubstitutionAdversary`, `ownerKeySubstitutionGame`: Section 4.2 adaptive JWS owner-key
  binding security game.
* `ReceiptIntegrityAdversary`, `receiptIntegrityGame`: Section 5.1 receipt header/payload
  modification game under adaptive chosen-message access to the service signing key.
* `wordSufSigningOracle`, `wordSufCmaGame`, `wordSUFCMA`, `hasUniqueSignatures`: strong
  existential unforgeability (SUF-CMA) on arbitrary bit words, capturing modification of the
  signature field itself (Ed25519).
* `strongReceiptIntegrityGame`: Section 5.1 full envelope integrity game covering modification of
  the protected header, encrypted payload, or signature itself.
* `encWitnessedCheckpoint`, `encLogInclusionProof`, `AgentOperatorAdversary`,
  `agentOperatorForgeryGame`: Section 5.3 forgery game for an adversary controlling the agent,
  operator, tokens, transparency log, and other compromised services.

## Main results

* `owner_key_binding_secure`, `owner_key_substitution_negligible`: Section 4.2 JWS owner-key
  binding reduces with zero loss to `tokSig.EUFCMA`; substituting `ownerHpkePk` in a captured
  token succeeds only with negligible probability.
* `claim_5_1_receipt_integrity`: Claim 5.1 (`main.tex:797–807`) — modifying any field of the
  protected header or encrypted payload of a legitimate service receipt without detection reduces
  with zero loss to `serviceSig.EUFCMA`.
* `wordSUFCMA_of_unique_eufcma`, `claim_5_1_strong_envelope_integrity`,
  `claim_5_1_strong_envelope_integrity_of_unique_eufcma`: Claim 5.1 full envelope integrity
  including signature-field modification under `SUFCMA` (and hence under `EUFCMA` for unique-
  signature schemes such as deterministic canonical Ed25519).
* `claim_5_3_independence_of_attestation`, `verifyReceipt_requires_honest_service_sig`: Claim 5.3
  (`main.tex:830–840`) — an adversary controlling the agent, operator, owner keys, tokens, log,
  and arbitrary other services cannot forge a receipt attributed to an uncompromised service that
  passes `verifyReceipt`, except with negligible probability under `serviceSig.EUFCMA`.
-/

public section

namespace Papers.arxiv_2606_04193

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Section 4.2: JWS Owner-Key Binding Security -/

/-- An adaptive adversary attacking Section 4.2 JWS owner-key binding: receives `(n, issuerPk)`,
queries the token issuer's JWS signing oracle on chosen encoded claims, and outputs a candidate
`AuthToken`. -/
abbrev TokenSubstitutionAdversary := ℕ → List Bool → WordOracleComp Unit AuthToken

/-- The Section 4.2 JWS owner-key binding experiment: sample `(issuerPk, issuerSk) ← tokSig.keyGen`,
run `adversary` with oracle access to `tokSig.signingOracle issuerSk`, and accept when the output
`tok` passes `verifyAuthToken` on claims `encAuthTokenClaims tok.claims` never signed by the
issuer. -/
def ownerKeySubstitutionGame (tokSig : WordSignatureScheme)
    (adversary : TokenSubstitutionAdversary) (n : ℕ) : ProbComp Bool := do
  let keys ← tokSig.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (tokSig.signingOracle keys.2)) (adversary n keys.1)).run []
  let tok := out.1
  return !out.2.contains (encAuthTokenClaims tok.claims) &&
    verifyAuthToken tokSig keys.1 tok

/-- Deterministic key-substitution lemma (Section 4.2, `main.tex:662–666`): if every legitimately
issued token in `issued` binds `ownerHpkePk` to `honestOwnerPk`, then substituting a different
recipient key `tok.claims.ownerHpkePk ≠ honestOwnerPk` produces encoded claims distinct from every
issued token. -/
theorem encAuthTokenClaims_not_mem_of_ownerHpkePk_ne {issued : List AuthTokenClaims}
    {honestOwnerPk : List Bool}
    (hissued : ∀ c ∈ issued, c.ownerHpkePk = honestOwnerPk)
    {tok : AuthToken} (hsub : tok.claims.ownerHpkePk ≠ honestOwnerPk) :
    encAuthTokenClaims tok.claims ∉ issued.map encAuthTokenClaims := by
  intro hmem
  rw [List.mem_map] at hmem
  obtain ⟨c, hc, heq⟩ := hmem
  have hclaims : c = tok.claims := encAuthTokenClaims.injective heq
  rw [← hclaims] at hsub
  exact hsub (hissued c hc)

/-- Reduction from a `TokenSubstitutionAdversary` to a `WordSignatureScheme` EUF-CMA `Forger`. -/
def tokenSubToForger (adversary : TokenSubstitutionAdversary) : Forger :=
  fun n pk => (fun tok : AuthToken => (encAuthTokenClaims tok.claims, tok.signature)) <$>
    adversary n pk

/-- `tokenSubToForger` preserves uniform strict oracle PPT admissibility. -/
theorem isOraclePPT_tokenSubToForger {adversary : TokenSubstitutionAdversary}
    (hadversary : IsOraclePPT encAuthToken adversary) :
    IsOraclePPT (encPair encBits encBits) (tokenSubToForger adversary) := by
  have hmap : ComputableInPolyTime
      (fun tok : AuthToken => (encAuthTokenClaims tok.claims, tok.signature))
      encAuthToken (encPair encBits encBits) :=
    (computableInPolyTime_encAuthTokenClaims
      (computableInPolyTime_authToken_claims (ComputableInPolyTime.id' (encIn := encAuthToken))))
      |>.prod
      (computableInPolyTime_authToken_signature (ComputableInPolyTime.id' (encIn := encAuthToken)))
  exact (hadversary.on.map hmap).isOraclePPT

/-- **Exact distributional reduction for JWS owner-key binding**: running `adversary` in
`ownerKeySubstitutionGame` produces the exact same Boolean distribution as running
`tokenSubToForger adversary` in `tokSig.eufCmaGame`. -/
theorem eval_ownerKeySubstitutionGame_eq_eufCmaGame (tokSig : WordSignatureScheme)
    (adversary : TokenSubstitutionAdversary) (n : ℕ) :
    ProbComp.eval (ownerKeySubstitutionGame tokSig adversary n) =
      ProbComp.eval (tokSig.eufCmaGame (tokenSubToForger adversary) n) := by
  simp only [ownerKeySubstitutionGame, WordSignatureScheme.eufCmaGame, tokenSubToForger,
    ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.bind_congr_on_support _ _ _ fun keys _ => ?_
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.eval_run_interpret_eq_runWith,
    ProbOracleComp.runWith_map, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun x _ => ?_
  rcases x with ⟨tok, queried⟩
  simp only [Function.comp_apply, Prod.map_apply, id_eq]
  congr 2
  exact Bool.eq_iff_iff.mpr (verifyAuthToken_eq_true_iff ..)

/-- **Section 4.2 JWS Owner-Key Binding Security (`main.tex:662–666`)**:
Under EUF-CMA security of the token issuer's JWS signature scheme `tokSig`, no uniform strict
oracle-PPT adversary can forge a valid authorization token with modified claims (in particular, a
substituted `owner_hpke_pk` recipient key) except with negligible probability. -/
theorem owner_key_binding_secure {tokSig : WordSignatureScheme} (hEUF : tokSig.EUFCMA) :
    Game.Indistinguishable
      (fun adversary n => ProbComp.eval (ownerKeySubstitutionGame tokSig adversary n))
      (fun _ _ => PMF.pure false)
      (IsOraclePPT encAuthToken) :=
  hEUF.of_succProbability_reduction tokenSubToForger
    (fun _ hA => isOraclePPT_tokenSubToForger hA)
    fun adversary _ n => le_of_eq (congrArg Game.succProbability
      (eval_ownerKeySubstitutionGame_eq_eufCmaGame tokSig adversary n))

/-- Explicit negligible-probability form of Section 4.2 JWS owner-key binding security. -/
theorem owner_key_substitution_negligible {tokSig : WordSignatureScheme} (hEUF : tokSig.EUFCMA)
    (adversary : TokenSubstitutionAdversary) (hadversary : IsOraclePPT encAuthToken adversary) :
    Negligible (fun n =>
      Game.succProbability (ProbComp.eval (ownerKeySubstitutionGame tokSig adversary n))) :=
  (owner_key_binding_secure hEUF).negligible_succProbability adversary hadversary

/-! ### Section 5.1 (Claim 5.1): Integrity of Recorded Actions -/

/-- An adaptive adversary attacking Section 5.1 receipt integrity: receives `(n, svcPk)`, queries
the legitimate service's COSE\_Sign1 signing oracle on chosen `(hdr, payload)` inputs, and outputs
a candidate `SelloEnvelope`. -/
abbrev ReceiptIntegrityAdversary := ℕ → List Bool → WordOracleComp Unit SelloEnvelope

/-- Deterministic header-tampering lemma: modifying any field of `protectedHeader` changes the
signed `coseSigInput` message. -/
theorem coseSigInput_ne_of_header_ne {h₁ h₂ : ProtectedHeader} {p₁ p₂ : List Bool}
    (hne : h₁ ≠ h₂) : coseSigInput h₁ p₁ ≠ coseSigInput h₂ p₂ :=
  fun heq => hne (coseSigInput_eq_iff.mp heq).1

/-- Deterministic payload-tampering lemma: modifying `encryptedPayload` changes the signed
`coseSigInput` message. -/
theorem coseSigInput_ne_of_payload_ne {h₁ h₂ : ProtectedHeader} {p₁ p₂ : List Bool}
    (hne : p₁ ≠ p₂) : coseSigInput h₁ p₁ ≠ coseSigInput h₂ p₂ :=
  fun heq => hne (coseSigInput_eq_iff.mp heq).2

/-- Failure of COSE\_Sign1 verification at Step 6 unconditionally causes full owner verification
`verifyReceipt` to reject (`= none`). -/
theorem verifyReceipt_eq_none_of_cose_invalid
    (serviceSig witnessSig : WordSignatureScheme) (hpke : HPKEScheme)
    (H : List Bool → List Bool → List Bool) (hashKey : List Bool)
    (tokenHash : List Bool → List Bool) (n : ℕ)
    (ownerSk : List Bool) (tok : AuthToken) (reg : IdentityRegistry)
    (trustedWitnesses : List (List Bool)) (queriedLogUrl : List Bool)
    (env : SelloEnvelope) (proof : LogInclusionProof) {entry : ServiceEntry}
    (hres : reg.resolveKey env.protectedHeader.kid = some entry)
    (hinvalid : serviceSig.verify entry.publicKey
      (coseSigInput env.protectedHeader env.encryptedPayload) env.signature = false) :
    verifyReceipt serviceSig witnessSig hpke H hashKey tokenHash n ownerSk tok reg
      trustedWitnesses queriedLogUrl env proof = none := by
  cases h : verifyReceipt serviceSig witnessSig hpke H hashKey tokenHash n ownerSk tok reg
      trustedWitnesses queriedLogUrl env proof with
  | none => rfl
  | some body =>
    exfalso
    rw [verifyReceipt_eq_some_iff] at h
    obtain ⟨-, -, -, -, entry', hres', -, hsig, -⟩ := h
    rw [hres] at hres'
    cases Option.some.inj hres'
    rw [hinvalid] at hsig
    exact Bool.false_ne_true hsig

/-- Section 5.1 receipt integrity experiment (header/payload tampering): sample a legitimate
service's signing key pair `(svcPk, svcSk) ← serviceSig.keyGen n`, run `adversary` with adaptive
access to the service signing oracle, and accept when the adversary outputs a `SelloEnvelope`
whose `(protectedHeader, encryptedPayload)` was never signed by the service yet passes COSE\_Sign1
verification under `svcPk`. -/
def receiptIntegrityGame (serviceSig : WordSignatureScheme)
    (adversary : ReceiptIntegrityAdversary) (n : ℕ) : ProbComp Bool := do
  let keys ← serviceSig.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (serviceSig.signingOracle keys.2)) (adversary n keys.1)).run []
  let env := out.1
  let msg := coseSigInput env.protectedHeader env.encryptedPayload
  return !out.2.contains msg && serviceSig.verify keys.1 msg env.signature

/-- Reduction from a `ReceiptIntegrityAdversary` to an EUF-CMA `Forger`. -/
def receiptIntegrityToForger (adversary : ReceiptIntegrityAdversary) : Forger :=
  fun n pk =>
    (fun env : SelloEnvelope =>
      (coseSigInput env.protectedHeader env.encryptedPayload, env.signature)) <$>
      adversary n pk

/-- `receiptIntegrityToForger` preserves uniform strict oracle PPT admissibility. -/
theorem isOraclePPT_receiptIntegrityToForger {adversary : ReceiptIntegrityAdversary}
    (hadversary : IsOraclePPT encSelloEnvelope adversary) :
    IsOraclePPT (encPair encBits encBits) (receiptIntegrityToForger adversary) := by
  have hId := ComputableInPolyTime.id' (encIn := encSelloEnvelope)
  have hmap : ComputableInPolyTime
      (fun env : SelloEnvelope =>
        (coseSigInput env.protectedHeader env.encryptedPayload, env.signature))
      encSelloEnvelope (encPair encBits encBits) :=
    (computableInPolyTime_coseSigInput
      (computableInPolyTime_selloEnvelope_protectedHeader hId)
      (computableInPolyTime_selloEnvelope_encryptedPayload hId)).prod
      (computableInPolyTime_selloEnvelope_signature hId)
  exact (hadversary.on.map hmap).isOraclePPT

/-- **Exact distributional reduction for Claim 5.1 (header/payload integrity)**: running `adversary`
in `receiptIntegrityGame` has the exact same distribution as `receiptIntegrityToForger adversary`
in `serviceSig.eufCmaGame`. -/
theorem eval_receiptIntegrityGame_eq_eufCmaGame (serviceSig : WordSignatureScheme)
    (adversary : ReceiptIntegrityAdversary) (n : ℕ) :
    ProbComp.eval (receiptIntegrityGame serviceSig adversary n) =
      ProbComp.eval (serviceSig.eufCmaGame (receiptIntegrityToForger adversary) n) := by
  simp only [receiptIntegrityGame, WordSignatureScheme.eufCmaGame, receiptIntegrityToForger,
    ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.bind_congr_on_support _ _ _ fun keys _ => ?_
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.eval_run_interpret_eq_runWith,
    ProbOracleComp.runWith_map, PMF.bind_map]
  rfl

/-- **Claim 5.1 — Integrity of Recorded Actions (`main.tex:797–807`)**:
Under EUF-CMA unforgeability of the service's signature scheme `serviceSig`, no uniform strict
oracle-PPT adversary can modify any field of a legitimate service receipt's protected header or
HPKE-encrypted payload without invalidating COSE\_Sign1 verification, except with negligible
probability. -/
theorem claim_5_1_receipt_integrity {serviceSig : WordSignatureScheme}
    (hEUF : serviceSig.EUFCMA) :
    Game.Indistinguishable
      (fun adversary n => ProbComp.eval (receiptIntegrityGame serviceSig adversary n))
      (fun _ _ => PMF.pure false)
      (IsOraclePPT encSelloEnvelope) :=
  hEUF.of_succProbability_reduction receiptIntegrityToForger
    (fun _ hA => isOraclePPT_receiptIntegrityToForger hA)
    fun adversary _ n => le_of_eq (congrArg Game.succProbability
      (eval_receiptIntegrityGame_eq_eufCmaGame serviceSig adversary n))

/-! ### Strong Envelope Integrity (Including Signature-Field Modification, Section 5.1) -/

/-- Stateful signing oracle recording `(message, signature)` pairs for strong unforgeability
(`SUFCMA`). -/
def wordSufSigningOracle (S : WordSignatureScheme) (sk : List Bool)
    (request : Unit × List Bool) :
    StateT (List (List Bool × List Bool)) ProbComp (List Bool) :=
  fun queried => do
    let sig ← S.sign sk request.2
    return (sig, (request.2, sig) :: queried)

/-- Strong existential unforgeability (SUF-CMA) experiment for a `WordSignatureScheme`: accepts a
valid `(msg, sig)` pair whenever the exact pair `(msg, sig)` was never returned by the signing
oracle. -/
def wordSufCmaGame (S : WordSignatureScheme) (adversary : Forger) (n : ℕ) : ProbComp Bool := do
  let keys ← S.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (wordSufSigningOracle S keys.2)) (adversary n keys.1)).run []
  let (msg, sig) := out.1
  return !out.2.contains (msg, sig) && S.verify keys.1 msg sig

/-- Strong existential unforgeability under adaptive chosen-message attack (`SUFCMA`) on arbitrary
bit strings. -/
def wordSUFCMA (S : WordSignatureScheme) : Prop :=
  Game.Indistinguishable
    (fun adversary n => ProbComp.eval (wordSufCmaGame S adversary n))
    (fun _ _ => PMF.pure false)
    (IsOraclePPT (encPair encBits encBits))

/-- Unique valid signatures (satisfied by deterministic canonical Ed25519 verification): for every
supported key pair `(pk, sk)` and message `msg`, at most one signature `sig` verifies. -/
def hasUniqueSignatures (S : WordSignatureScheme) : Prop :=
  ∀ n pk sk, (pk, sk) ∈ (ProbComp.eval (S.keyGen n)).support →
    ∀ msg s₁ s₂, S.verify pk msg s₁ = true → S.verify pk msg s₂ = true → s₁ = s₂

/-- For a `WordSignatureScheme` with unique valid signatures, the strong forgery experiment
`wordSufCmaGame` and the existential forgery experiment `eufCmaGame` have the exact same Boolean
output distribution for every forger. -/
theorem eval_wordSufCmaGame_eq_eufCmaGame_of_unique {S : WordSignatureScheme}
    (huniq : hasUniqueSignatures S) (adversary : Forger) (n : ℕ) :
    ProbComp.eval (wordSufCmaGame S adversary n) =
      ProbComp.eval (S.eufCmaGame adversary n) := by
  simp only [wordSufCmaGame, WordSignatureScheme.eufCmaGame, ProbComp.eval_bind,
    ProbComp.eval_pure]
  refine PMF.bind_congr_on_support _ _ _ fun keys hkeys => ?_
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.eval_run_interpret_eq_runWith]
  let inv : List (List Bool × List Bool) → Prop :=
    fun log => ∀ p ∈ log, S.verify keys.1 p.1 p.2 = true
  have hinv_preserve : ∀ (q : Unit × List Bool) (s : List (List Bool × List Bool)), inv s →
      ∀ a s', (a, s') ∈ (ProbComp.eval (wordSufSigningOracle S keys.2 q s)).support → inv s' := by
    intro q s hs a s' hmem
    simp only [wordSufSigningOracle, ProbComp.eval_bind, ProbComp.eval_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff, Prod.mk.injEq] at hmem
    obtain ⟨sig, hsig, h1, h2⟩ := hmem
    subst h1
    subst h2
    intro p hp
    rcases List.mem_cons.mp hp with rfl | htail
    · exact S.verify_sign n keys.1 keys.2 hkeys q.2 a hsig
    · exact hs p htail
  have hinv_step : ∀ (q : Unit × List Bool) (s : List (List Bool × List Bool)), inv s →
      (ProbComp.eval (wordSufSigningOracle S keys.2 q s)).map
        (fun (a, s') => (a, s'.map Prod.fst)) =
      ProbComp.eval (S.signingOracle keys.2 q (s.map Prod.fst)) := by
    intro q s _
    simp only [wordSufSigningOracle, WordSignatureScheme.signingOracle,
      SignatureScheme.signingOracleOf, SignatureScheme.signingOracleOn, ↓reduceIte,
      ProbComp.eval_bind, ProbComp.eval_pure, pmf_norm, List.map_cons]
  have hsim := ProbOracleComp.runWith_map_state_of_invariant
    (oracle := fun q s => ProbComp.eval (wordSufSigningOracle S keys.2 q s))
    (oracle' := fun q s => ProbComp.eval (S.signingOracle keys.2 q s))
    (represent := List.map Prod.fst) (invariant := inv)
    hinv_preserve hinv_step (adversary n keys.1) [] (by intro p hp; cases hp)
  simp only [List.map_nil] at hsim
  have hsupport_inv : ∀ x ∈ (ProbOracleComp.runWith
      (fun q s => ProbComp.eval (wordSufSigningOracle S keys.2 q s))
      (adversary n keys.1) []).support, inv x.2 := by
    intro x hx
    exact ProbOracleComp.runWith_invariant
      (oracle := fun q s => ProbComp.eval (wordSufSigningOracle S keys.2 q s))
      (invariant := inv)
      hinv_preserve (adversary n keys.1) [] (by intro p hp; cases hp) x.1 x.2 hx
  rw [← hsim, PMF.bind_map]
  refine PMF.bind_congr_on_support _ _ _ fun x hx => ?_
  have hxinv := hsupport_inv x hx
  rcases x with ⟨⟨msg, sig⟩, log⟩
  dsimp only [Function.comp_apply]
  cases hver : S.verify keys.1 msg sig
  · simp
  · simp only [Bool.and_true]
    congr 2
    rw [Bool.eq_iff_iff, List.contains_iff_mem, List.contains_iff_mem, List.mem_map]
    constructor
    · intro hmem
      exact ⟨(msg, sig), hmem, rfl⟩
    · rintro ⟨⟨m', s'⟩, hmem, rfl⟩
      have hs' : s' = sig := huniq n keys.1 keys.2 hkeys m' s' sig (hxinv _ hmem) hver
      subst hs'
      exact hmem

/-- **Unique-signature `EUFCMA` implies `wordSUFCMA`** (generalizing
`sufCmaExperiment_eq_eufCmaExperiment` to uniform PPT `WordSignatureScheme`s). -/
theorem wordSUFCMA_of_unique_eufcma {S : WordSignatureScheme}
    (hEUF : S.EUFCMA) (huniq : hasUniqueSignatures S) : wordSUFCMA S :=
  hEUF.of_succProbability_reduction id (fun _ hA => hA) fun adversary _ n =>
    le_of_eq (congrArg Game.succProbability
      (eval_wordSufCmaGame_eq_eufCmaGame_of_unique huniq adversary n))

/-- Section 5.1 strong envelope integrity experiment: accepts when the adversary outputs a valid
`SelloEnvelope` whose `(coseSigInput env.protectedHeader env.encryptedPayload, env.signature)`
pair was never emitted by the service — detecting modifications to the protected header, the
encrypted payload, **or the signature itself** (`main.tex:801–803`). -/
def strongReceiptIntegrityGame (serviceSig : WordSignatureScheme)
    (adversary : ReceiptIntegrityAdversary) (n : ℕ) : ProbComp Bool := do
  let keys ← serviceSig.keyGen n
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (wordSufSigningOracle serviceSig keys.2)) (adversary n keys.1)).run []
  let env := out.1
  let msg := coseSigInput env.protectedHeader env.encryptedPayload
  return !out.2.contains (msg, env.signature) && serviceSig.verify keys.1 msg env.signature

/-- Exact distributional reduction from `strongReceiptIntegrityGame` to `wordSufCmaGame`. -/
theorem eval_strongReceiptIntegrityGame_eq_wordSufCmaGame (serviceSig : WordSignatureScheme)
    (adversary : ReceiptIntegrityAdversary) (n : ℕ) :
    ProbComp.eval (strongReceiptIntegrityGame serviceSig adversary n) =
      ProbComp.eval (wordSufCmaGame serviceSig (receiptIntegrityToForger adversary) n) := by
  simp only [strongReceiptIntegrityGame, wordSufCmaGame, receiptIntegrityToForger,
    ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.bind_congr_on_support _ _ _ fun keys _ => ?_
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.eval_run_interpret_eq_runWith,
    ProbOracleComp.runWith_map, PMF.bind_map]
  rfl

/-- **Claim 5.1 — Full Envelope Integrity under SUF-CMA (`main.tex:797–807`)**:
Under strong unforgeability `wordSUFCMA serviceSig`, modifying the protected header, the encrypted
payload, or the signature itself cannot pass COSE\_Sign1 verification except with negligible
probability. -/
theorem claim_5_1_strong_envelope_integrity {serviceSig : WordSignatureScheme}
    (hSUF : wordSUFCMA serviceSig) :
    Game.Indistinguishable
      (fun adversary n => ProbComp.eval (strongReceiptIntegrityGame serviceSig adversary n))
      (fun _ _ => PMF.pure false)
      (IsOraclePPT encSelloEnvelope) :=
  hSUF.of_succProbability_reduction receiptIntegrityToForger
    (fun _ hA => isOraclePPT_receiptIntegrityToForger hA)
    fun adversary _ n => le_of_eq (congrArg Game.succProbability
      (eval_strongReceiptIntegrityGame_eq_wordSufCmaGame serviceSig adversary n))

/-- **Claim 5.1 — Full Envelope Integrity for Unique-Signature EUF-CMA Schemes** (modeling
deterministic canonical Ed25519): EUF-CMA plus signature uniqueness implies full envelope
integrity (header, payload, and signature). -/
theorem claim_5_1_strong_envelope_integrity_of_unique_eufcma {serviceSig : WordSignatureScheme}
    (hEUF : serviceSig.EUFCMA) (huniq : hasUniqueSignatures serviceSig) :
    Game.Indistinguishable
      (fun adversary n => ProbComp.eval (strongReceiptIntegrityGame serviceSig adversary n))
      (fun _ _ => PMF.pure false)
      (IsOraclePPT encSelloEnvelope) :=
  claim_5_1_strong_envelope_integrity (wordSUFCMA_of_unique_eufcma hEUF huniq)

/-! ### Section 5.3 (Claim 5.3): Independence of Attestation -/

/-- Equivalence between `WitnessedCheckpoint` and its flat tuple of fields. -/
@[expose] def witnessedCheckpointEquiv :
    WitnessedCheckpoint ≃ List Bool × ℕ × List Bool × List (List Bool × List Bool) where
  toFun cp := (cp.logUrl, cp.treeDepth, cp.root, cp.witnessSigs)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical injective bit-string encoding of `WitnessedCheckpoint`. -/
@[expose] def encWitnessedCheckpoint : WitnessedCheckpoint ↪ List Bool :=
  encOfEquiv witnessedCheckpointEquiv
    (encPair encBits (encPair encNat (encPair encBits (encList (encPair encBits encBits)))))

/-- Equivalence between `LogInclusionProof` and its flat tuple of fields. -/
@[expose] def logInclusionProofEquiv :
    LogInclusionProof ≃ ℕ × ℕ × List (List Bool) × WitnessedCheckpoint where
  toFun p := (p.leafIndex, p.integratedTime, p.path, p.checkpoint)
  invFun t := ⟨t.1, t.2.1, t.2.2.1, t.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Canonical injective bit-string encoding of `LogInclusionProof`. -/
@[expose] def encLogInclusionProof : LogInclusionProof ↪ List Bool :=
  encOfEquiv logInclusionProofEquiv
    (encPair encNat (encPair encNat (encPair (encList encBits) encWitnessedCheckpoint)))

/-- An adaptive adversary modeling Section 3.2 / 5.3 (`main.tex:489–518, 830–840`):
controls the agent, the operator, authorization tokens, the transparency log (and may fabricate
arbitrary inclusion proofs and checkpoints), and arbitrary other compromised services, while
receiving only the honest service's public key and oracle access to legitimate calls to that
service; outputs a candidate `(SelloEnvelope, LogInclusionProof)`. -/
abbrev AgentOperatorAdversary :=
  ℕ → List Bool → WordOracleComp Unit (SelloEnvelope × LogInclusionProof)

/-- Deterministic multi-service isolation lemma (Section 3.2 / 5.3): if `honestKid` resolves to
`honestEntry` in `reg`, then any receipt attributed to `honestKid` accepted by `verifyReceipt`
must carry a valid COSE\_Sign1 signature under `honestEntry.publicKey` — regardless of how many
other services in `reg` are compromised. -/
theorem verifyReceipt_requires_honest_service_sig
    (serviceSig witnessSig : WordSignatureScheme) (hpke : HPKEScheme)
    (H : List Bool → List Bool → List Bool) (hashKey : List Bool)
    (tokenHash : List Bool → List Bool) (n : ℕ)
    (ownerSk : List Bool) (tok : AuthToken) (reg : IdentityRegistry)
    (trustedWitnesses : List (List Bool)) (queriedLogUrl : List Bool)
    {honestKid : List Bool} {honestEntry : ServiceEntry}
    (hres : reg.resolveKey honestKid = some honestEntry)
    {env : SelloEnvelope} {proof : LogInclusionProof} {body : ReceiptBody}
    (hkid : env.protectedHeader.kid = honestKid)
    (hver : verifyReceipt serviceSig witnessSig hpke H hashKey tokenHash n ownerSk tok reg
      trustedWitnesses queriedLogUrl env proof = some body) :
    serviceSig.verify honestEntry.publicKey
      (coseSigInput env.protectedHeader env.encryptedPayload) env.signature = true := by
  rw [verifyReceipt_eq_some_iff] at hver
  obtain ⟨-, -, -, -, entry, hres', -, hsig, -⟩ := hver
  rw [hkid, hres] at hres'
  cases Option.some.inj hres'
  exact hsig

/-- Section 5.3 compromised-agent / compromised-operator forgery experiment:
sample the honest service's key pair `(honestSvcPk, honestSvcSk) ← serviceSig.keyGen n`, register
`⟨honestKid, honestServiceId, honestSvcPk⟩` ahead of arbitrary other (possibly compromised)
`otherEntries` in `reg`, run `adversary` with oracle access to the honest service's signing oracle,
and accept iff the adversary produces `(env, proof)` attributed to `honestKid` for an unqueried
`(protectedHeader, encryptedPayload)` that passes full owner verification `verifyReceipt`. -/
def agentOperatorForgeryGame (serviceSig witnessSig : WordSignatureScheme) (hpke : HPKEScheme)
    (H : List Bool → List Bool → List Bool) (hashKey : List Bool)
    (tokenHash : List Bool → List Bool) (ownerSk : List Bool) (tok : AuthToken)
    (honestKid honestServiceId : List Bool)
    (otherEntries : List ServiceEntry) (revoked : List RevocationEntry)
    (trustedWitnesses : List (List Bool)) (queriedLogUrl : List Bool)
    (adversary : AgentOperatorAdversary) (n : ℕ) : ProbComp Bool := do
  let keys ← serviceSig.keyGen n
  let reg : IdentityRegistry :=
    { entries := ⟨honestKid, honestServiceId, keys.1⟩ :: otherEntries
      revoked := revoked }
  let out ← (OracleComp.interpret
    (OracleComp.sumHandler (fun k => StateT.lift (ProbComp.unifFin k))
      (serviceSig.signingOracle keys.2)) (adversary n keys.1)).run []
  let (env, proof) := out.1
  let msg := coseSigInput env.protectedHeader env.encryptedPayload
  return (env.protectedHeader.kid == honestKid) &&
    !out.2.contains msg &&
    (verifyReceipt serviceSig witnessSig hpke H hashKey tokenHash n ownerSk tok reg
      trustedWitnesses queriedLogUrl env proof).isSome

/-- Reduction from an `AgentOperatorAdversary` to a `WordSignatureScheme` EUF-CMA `Forger`. -/
def agentOperatorToForger (adversary : AgentOperatorAdversary) : Forger :=
  fun n pk =>
    (fun p : SelloEnvelope × LogInclusionProof =>
      (coseSigInput p.1.protectedHeader p.1.encryptedPayload, p.1.signature)) <$>
      adversary n pk

/-- `agentOperatorToForger` preserves uniform strict oracle PPT admissibility. -/
theorem isOraclePPT_agentOperatorToForger {adversary : AgentOperatorAdversary}
    (hadversary : IsOraclePPT (encPair encSelloEnvelope encLogInclusionProof) adversary) :
    IsOraclePPT (encPair encBits encBits) (agentOperatorToForger adversary) := by
  have hEnv : ComputableInPolyTime (fun p : SelloEnvelope × LogInclusionProof => p.1)
      (encPair encSelloEnvelope encLogInclusionProof) encSelloEnvelope :=
    ComputableInPolyTime.fst _ _
  have hmap : ComputableInPolyTime
      (fun p : SelloEnvelope × LogInclusionProof =>
        (coseSigInput p.1.protectedHeader p.1.encryptedPayload, p.1.signature))
      (encPair encSelloEnvelope encLogInclusionProof) (encPair encBits encBits) :=
    (computableInPolyTime_coseSigInput
      (computableInPolyTime_selloEnvelope_protectedHeader hEnv)
      (computableInPolyTime_selloEnvelope_encryptedPayload hEnv)).prod
      (computableInPolyTime_selloEnvelope_signature hEnv)
  exact (hadversary.on.map hmap).isOraclePPT

/-- **Quantitative reduction for Claim 5.3**: at every security parameter `n`, the probability that
a compromised agent/operator forges an accepted receipt attributed to an uncompromised service is
at most the EUF-CMA forgery probability of `agentOperatorToForger adversary` against `serviceSig`.
-/
theorem succProbability_agentOperatorForgeryGame_le
    (serviceSig witnessSig : WordSignatureScheme) (hpke : HPKEScheme)
    (H : List Bool → List Bool → List Bool) (hashKey : List Bool)
    (tokenHash : List Bool → List Bool) (ownerSk : List Bool) (tok : AuthToken)
    (honestKid honestServiceId : List Bool)
    (otherEntries : List ServiceEntry) (revoked : List RevocationEntry)
    (trustedWitnesses : List (List Bool)) (queriedLogUrl : List Bool)
    (adversary : AgentOperatorAdversary) (n : ℕ) :
    Game.succProbability (ProbComp.eval
      (agentOperatorForgeryGame serviceSig witnessSig hpke H hashKey tokenHash ownerSk tok
        honestKid honestServiceId otherEntries revoked trustedWitnesses queriedLogUrl
        adversary n)) ≤
    Game.succProbability (ProbComp.eval
      (serviceSig.eufCmaGame (agentOperatorToForger adversary) n)) := by
  apply Game.succProbability_mono
  simp only [agentOperatorForgeryGame, WordSignatureScheme.eufCmaGame, agentOperatorToForger,
    ProbComp.eval_bind, ProbComp.eval_pure]
  refine PMF.bind_apply_mono_on_support _ _ fun keys _ => ?_
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.eval_run_interpret_eq_runWith,
    ProbOracleComp.runWith_map, PMF.bind_map]
  refine PMF.bind_apply_mono_on_support _ _ fun x _ => ?_
  rcases x with ⟨⟨env, proof⟩, queried⟩
  dsimp only
  cases hwin : ((env.protectedHeader.kid == honestKid) &&
      !queried.contains (coseSigInput env.protectedHeader env.encryptedPayload) &&
      (verifyReceipt serviceSig witnessSig hpke H hashKey tokenHash n ownerSk tok
        { entries := ⟨honestKid, honestServiceId, keys.1⟩ :: otherEntries, revoked := revoked }
        trustedWitnesses queriedLogUrl env proof).isSome)
  · simp
  · simp only [Bool.and_eq_true, beq_iff_eq, Option.isSome_iff_exists] at hwin
    rcases hwin with ⟨⟨hkid, hfresh⟩, ⟨body, hbody⟩⟩
    let reg : IdentityRegistry :=
      ⟨⟨honestKid, honestServiceId, keys.1⟩ :: otherEntries, revoked⟩
    have hres : reg.resolveKey honestKid = some ⟨honestKid, honestServiceId, keys.1⟩ :=
      IdentityRegistry.resolveKey_cons_self ⟨honestKid, honestServiceId, keys.1⟩
        otherEntries revoked
    have hsig := verifyReceipt_requires_honest_service_sig serviceSig witnessSig hpke H hashKey
      tokenHash n ownerSk tok reg trustedWitnesses queriedLogUrl hres hkid hbody
    simp only [Function.comp_apply, Prod.map_apply, id_eq, hfresh, hsig, Bool.and_self, le_refl]

/-- **Claim 5.3 — Independence of Attestation (`main.tex:830–840`)**:
Under EUF-CMA unforgeability of the service's signature scheme `serviceSig`, no uniform strict
oracle-PPT adversary that compromises the agent, controls the operator, inspects authorization
tokens and owner keys, submits arbitrary entries/proofs to the transparency log, or compromises
other services in `otherEntries` can forge a receipt attributed to an uncompromised service
(`honestKid`) that passes full owner verification `verifyReceipt`, except with negligible
probability. -/
theorem claim_5_3_independence_of_attestation
    {serviceSig : WordSignatureScheme} (hEUF : serviceSig.EUFCMA)
    (witnessSig : WordSignatureScheme) (hpke : HPKEScheme)
    (H : List Bool → List Bool → List Bool) (hashKey : List Bool)
    (tokenHash : List Bool → List Bool) (ownerSk : List Bool) (tok : AuthToken)
    (honestKid honestServiceId : List Bool)
    (otherEntries : List ServiceEntry) (revoked : List RevocationEntry)
    (trustedWitnesses : List (List Bool)) (queriedLogUrl : List Bool) :
    Game.Indistinguishable
      (fun adversary n => ProbComp.eval
        (agentOperatorForgeryGame serviceSig witnessSig hpke H hashKey tokenHash ownerSk tok
          honestKid honestServiceId otherEntries revoked trustedWitnesses queriedLogUrl
          adversary n))
      (fun _ _ => PMF.pure false)
      (IsOraclePPT (encPair encSelloEnvelope encLogInclusionProof)) :=
  hEUF.of_succProbability_reduction agentOperatorToForger
    (fun _ hA => isOraclePPT_agentOperatorToForger hA)
    fun adversary _ n =>
      succProbability_agentOperatorForgeryGame_le serviceSig witnessSig hpke H hashKey
        tokenHash ownerSk tok honestKid honestServiceId otherEntries revoked trustedWitnesses
        queriedLogUrl adversary n

end Papers.arxiv_2606_04193
