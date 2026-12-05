module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Sheng Wang, "HFIPay:
   Privacy-Preserving, Cross-Chain Cryptocurrency Payments to Human-Friendly Identifiers",
   arXiv:2603.26970, https://arxiv.org/abs/2603.26970. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Crypto.Computational.CollisionResistant
public import Papers.arxiv_2603_26970.Defs
import CslibFrontier.Crypto.Game.Order
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import Mathlib.Tactic.Linarith

/-!
# HFIPay Protocol Execution, Lifecycle Invariants, Cross-Chain n-VM, and Lemma 3.1

Formalizes Section 3 (Algorithms 1–3, intent lifecycle, front-running resistance, exact-amount
release, and Lemma 3.1 `lem:quote-claim`) and Section 4 (n-VM cross-chain deposit/wrap/claim/unwrap
and replay separation) of `arXiv:2603.26970`.

## Main definitions

* `Papers.arxiv_2603_26970.ChainKind`, `RegisteredIntent`, `LedgerState`: on-chain registry and
  deposit ledger supporting EVM, Solana SOL, and Solana SPL token flows (Algorithms 1–3).
* `Papers.arxiv_2603_26970.fundIntent`, `claimIntent`, `expireIntent`, `refundIntent`: executable
  state transitions for Funding (Algorithm 1, `main.tex:444-460`), Claim (Algorithms 2–3,
  `main.tex:530-554`), and Refund (`main.tex:501-503, 557-569`).
* `Papers.arxiv_2603_26970.quoteClaimToCollisionFinder`: explicit
  `Cslib.Crypto.CollisionFinderFor` reduction from a quote-to-claim handle mismatch adversary to
  structured-input collisions of $H$.
* `Papers.arxiv_2603_26970.CrossChainLedger`, `crossChainDepositWrap`, `crossChainClaimUnwrap`:
  n-VM cross-chain settlement state machine (`main.tex:591-622`).

## Main results

* `Papers.arxiv_2603_26970.quote_to_claim_eq_or_collision`: exact symbolic Quote-to-Claim
  Composition (Lemma 3.1, `lem:quote-claim`, `main.tex:505-528`).
* `Papers.arxiv_2603_26970.quote_to_claim_mismatch_prob_le` and
  `quote_to_claim_mismatch_negligible`: quantitative and asymptotic computational reduction of
  Lemma 3.1 to `Cslib.Crypto.CollisionResistantForOn` and proof-system extraction soundness.
* `Papers.arxiv_2603_26970.fundIntent_sets_funded_and_tuple`,
  `claimIntent_exact_release_and_surplus`, `refundIntent_exact_release_and_surplus`,
  `no_double_claim`, `no_claim_after_refund`, `no_refund_after_claim`: lifecycle and surplus-safety
  invariants.
* `Papers.arxiv_2603_26970.claimMessageInput_binds_destination`: front-running resistance of the
  claim message binding (`main.tex:496`).
* `Papers.arxiv_2603_26970.crossChain_wrap_claim_conserves_supply`,
  `crossChain_quote_to_claim_eq_or_collision`, `crossChain_replay_domain_separation`: n-VM
  cross-chain conservation, binding, and replay protection (`main.tex:596-622`).
* `Papers.arxiv_2603_26970.hfipay_end_to_end_witness`: unconditional non-degenerate
  intended-domain witness over real `Keccak-256` and `SHA-256` digests.
-/

public section

namespace Papers.arxiv_2603_26970

open Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal

/-! ### Lemma 3.1: Quote-to-Claim Composition (`lem:quote-claim`, `main.tex:505-528`) -/

/-- Exact symbolic Quote-to-Claim Composition (Lemma 3.1, `lem:quote-claim`, `main.tex:505-528`):
if a quote witness `u` satisfies `QuoteRelation` for `(intentId, rho, K)` and a claim witness `w`
satisfies `ClaimRelation` for the same `(intentId, rho)` and epoch `e`, then either `u = w.handle`
(so the claiming identity's epoch-`e` binding-key commitment equals the sender-verified attested
`K`), or `bindInput u intentId` and `bindInput w.handle intentId` form a structured collision of
`P.hash`. -/
theorem quote_to_claim_eq_or_collision (P : ProtocolParams)
    (zkAceAuth : List Byte → List Byte → List Byte → Prop)
    (qPub : QuotePublicInput) (cPub : ClaimPublicInput)
    (u : List Byte) (w : ClaimWitness)
    (hId : qPub.intentId = cPub.intentId)
    (hRho : qPub.rho = cPub.rho)
    (hQuote : QuoteRelation P qPub u)
    (hClaim : ClaimRelation P zkAceAuth cPub w) :
    (u = w.handle ∧
      bindingKeyCommitment P (epochBindingHandle P w.rev cPub.epoch) = qPub.bindKeyCom) ∨
    (bindInput u qPub.intentId ≠ bindInput w.handle qPub.intentId ∧
      P.hash (bindInput u qPub.intentId) = P.hash (bindInput w.handle qPub.intentId)) := by
  rw [quoteRelation_iff] at hQuote
  rw [claimRelation_iff] at hClaim
  rcases hQuote with ⟨hK, hRhoQ⟩
  rcases hClaim with ⟨_, hHandle, hRhoC, _⟩
  by_cases hu : u = w.handle
  · left
    refine ⟨hu, ?_⟩
    rw [← hHandle, ← hu, ← hK]
  · right
    refine ⟨fun hEq => hu (bindInput_injective_left qPub.intentId hEq), ?_⟩
    have h1 : P.hash (bindInput u qPub.intentId) = qPub.rho := hRhoQ.symm
    have h2 : P.hash (bindInput w.handle qPub.intentId) = cPub.rho := by
      rw [hId]
      exact hRhoC.symm
    rw [h1, h2, hRho]

/-- When `P.hash` is injective on structured `bindInput · intentId` inputs, Quote-to-Claim
Composition forces exact handle equality and attested binding-key match without the collision
branch (`lem:quote-claim`, `main.tex:505-528`). -/
theorem quote_to_claim_of_hash_inj_on_bind (P : ProtocolParams)
    (zkAceAuth : List Byte → List Byte → List Byte → Prop)
    (qPub : QuotePublicInput) (cPub : ClaimPublicInput)
    (u : List Byte) (w : ClaimWitness)
    (hId : qPub.intentId = cPub.intentId)
    (hRho : qPub.rho = cPub.rho)
    (hInj : ∀ u₁ u₂,
      P.hash (bindInput u₁ qPub.intentId) = P.hash (bindInput u₂ qPub.intentId) →
      bindInput u₁ qPub.intentId = bindInput u₂ qPub.intentId)
    (hQuote : QuoteRelation P qPub u)
    (hClaim : ClaimRelation P zkAceAuth cPub w) :
    u = w.handle ∧
      bindingKeyCommitment P (epochBindingHandle P w.rev cPub.epoch) = qPub.bindKeyCom := by
  rcases quote_to_claim_eq_or_collision P zkAceAuth qPub cPub u w hId hRho hQuote hClaim with
    hMatch | ⟨hNe, hHash⟩
  · exact hMatch
  · exact absurd (hInj u w.handle hHash) hNe

/-- Identical Quote-to-Claim Composition for the cross-chain n-VM claim relation
(`main.tex:603-612, 652`). -/
theorem crossChain_quote_to_claim_eq_or_collision (P : ProtocolParams)
    (zkAceAuth : List Byte → List Byte → List Byte → Prop)
    (qPub : QuotePublicInput) (cPub : CrossClaimPublicInput)
    (u : List Byte) (w : ClaimWitness)
    (hId : qPub.intentId = cPub.intentId)
    (hRho : qPub.rho = cPub.rho)
    (hQuote : QuoteRelation P qPub u)
    (hClaim : CrossClaimRelation P zkAceAuth cPub w) :
    (u = w.handle ∧
      bindingKeyCommitment P (epochBindingHandle P w.rev cPub.epoch) = qPub.bindKeyCom) ∨
    (bindInput u qPub.intentId ≠ bindInput w.handle qPub.intentId ∧
      P.hash (bindInput u qPub.intentId) = P.hash (bindInput w.handle qPub.intentId)) := by
  rw [quoteRelation_iff] at hQuote
  rw [crossClaimRelation_iff] at hClaim
  rcases hQuote with ⟨hK, hRhoQ⟩
  rcases hClaim with ⟨_, hHandle, hRhoC, _⟩
  by_cases hu : u = w.handle
  · left
    refine ⟨hu, ?_⟩
    rw [← hHandle, ← hu, ← hK]
  · right
    refine ⟨fun hEq => hu (bindInput_injective_left qPub.intentId hEq), ?_⟩
    have h1 : P.hash (bindInput u qPub.intentId) = qPub.rho := hRhoQ.symm
    have h2 : P.hash (bindInput w.handle qPub.intentId) = cPub.rho := by
      rw [hId]
      exact hRhoC.symm
    rw [h1, h2, hRho]

/-! ### Computational game-based reduction for Lemma 3.1 (`Cslib.Crypto.CollisionResistantForOn`) -/

/-- Candidate transcript produced by an adversary attempting to break Quote-to-Claim Composition:
a shared `intentId`, blinded binding `rho`, attested key `bindKeyCom`, and quote/claim proofs
together with extracted witness handles `(extractedQuoteHandle, extractedClaimHandle)`. -/
@[ext] structure QuoteClaimAttempt where
  /-- Intent identifier shared by quote and claim. -/
  intentId : List Byte
  /-- On-chain blinded binding $\rho$. -/
  rho : List Byte
  /-- Off-chain attested binding-key commitment $K_{B,e}$. -/
  bindKeyCom : List Byte
  /-- Quote proof $\pi^{\mathsf{quote}}$. -/
  quoteProof : List Byte
  /-- Claim proof $\pi$. -/
  claimProof : List Byte
  /-- Extracted quote handle $u$. -/
  extractedQuoteHandle : List Byte
  /-- Extracted claim handle $u'$. -/
  extractedClaimHandle : List Byte
  deriving DecidableEq, Repr

/-- Bitstring encoding of a structured bind preimage `bindInput u intentId`, feeding directly into
`Cslib.Crypto.CollisionResistantForOn`. -/
@[expose] def bindInputBits (u intentId : List Byte) : List Bool :=
  bytesToBitsBE (bindInput u intentId)

/-- Distinct handles map to distinct bitstring preimages `bindInputBits u intentId`. -/
theorem bindInputBits_injective_left (intentId : List Byte) :
    Function.Injective (fun u => bindInputBits u intentId) := by
  intro u₁ u₂ h
  exact bindInput_injective_left intentId (bytesToBitsBE_injective h)

/-- Boolean predicate indicating that a quote-to-claim attempt causes a binding mismatch: both
proofs verify while the extracted handles differ (`u ≠ u'`). -/
@[expose] def isQuoteClaimMismatch {Param : Type}
    (verifyQuote : Param → List Byte → List Byte → List Byte → List Byte → Bool)
    (verifyClaim : Param → List Byte → List Byte → List Byte → Bool)
    (d : Param) (a : QuoteClaimAttempt) : Bool :=
  verifyQuote d a.intentId a.rho a.bindKeyCom a.quoteProof &&
    verifyClaim d a.intentId a.rho a.claimProof &&
    (a.extractedQuoteHandle != a.extractedClaimHandle)

/-- Boolean predicate indicating that the quote extractor failed on an accepted quote proof (the
extracted handle does not hash to `rho`). -/
@[expose] def quoteExtractionFailed {Param : Type} {Digest : Param → Type}
    [∀ d, DecidableEq (Digest d)]
    (H : (d : Param) → List Bool → Digest d)
    (toDigest : (d : Param) → List Byte → Digest d)
    (verifyQuote : Param → List Byte → List Byte → List Byte → List Byte → Bool)
    (d : Param) (a : QuoteClaimAttempt) : Bool :=
  verifyQuote d a.intentId a.rho a.bindKeyCom a.quoteProof &&
    decide (H d (bindInputBits a.extractedQuoteHandle a.intentId) ≠ toDigest d a.rho)

/-- Boolean predicate indicating that the claim extractor failed on an accepted claim proof (the
extracted handle does not hash to `rho`). -/
@[expose] def claimExtractionFailed {Param : Type} {Digest : Param → Type}
    [∀ d, DecidableEq (Digest d)]
    (H : (d : Param) → List Bool → Digest d)
    (toDigest : (d : Param) → List Byte → Digest d)
    (verifyClaim : Param → List Byte → List Byte → List Byte → Bool)
    (d : Param) (a : QuoteClaimAttempt) : Bool :=
  verifyClaim d a.intentId a.rho a.claimProof &&
    decide (H d (bindInputBits a.extractedClaimHandle a.intentId) ≠ toDigest d a.rho)

/-- Explicit `Cslib.Crypto.CollisionFinderFor Param` reduction extracting a structured-input
collision `(bindInputBits u intentId, bindInputBits u' intentId)` from any quote-to-claim
adversary. -/
noncomputable def quoteClaimToCollisionFinder {Param : Type}
    (adversary : ℕ → Param → Cslib.ProbComp QuoteClaimAttempt) :
    CollisionFinderFor Param :=
  fun n d => do
    let a ← adversary n d
    return (bindInputBits a.extractedQuoteHandle a.intentId,
      bindInputBits a.extractedClaimHandle a.intentId)

/-- Game-based experiment for a quote-to-claim mismatch event under setup `setup`. -/
noncomputable def quoteClaimMismatchGame {Param : Type}
    (setup : ℕ → PMF Param)
    (verifyQuote : Param → List Byte → List Byte → List Byte → List Byte → Bool)
    (verifyClaim : Param → List Byte → List Byte → List Byte → Bool)
    (adversary : ℕ → Param → Cslib.ProbComp QuoteClaimAttempt) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let a ← adversary n d
    return isQuoteClaimMismatch verifyQuote verifyClaim d a

/-- Game-based experiment for quote-proof extraction soundness failure under setup `setup`. -/
noncomputable def quoteExtractionFailGame {Param : Type} {Digest : Param → Type}
    [∀ d, DecidableEq (Digest d)]
    (setup : ℕ → PMF Param)
    (H : (d : Param) → List Bool → Digest d)
    (toDigest : (d : Param) → List Byte → Digest d)
    (verifyQuote : Param → List Byte → List Byte → List Byte → List Byte → Bool)
    (adversary : ℕ → Param → Cslib.ProbComp QuoteClaimAttempt) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let a ← adversary n d
    return quoteExtractionFailed H toDigest verifyQuote d a

/-- Game-based experiment for claim-proof extraction soundness failure under setup `setup`. -/
noncomputable def claimExtractionFailGame {Param : Type} {Digest : Param → Type}
    [∀ d, DecidableEq (Digest d)]
    (setup : ℕ → PMF Param)
    (H : (d : Param) → List Bool → Digest d)
    (toDigest : (d : Param) → List Byte → Digest d)
    (verifyClaim : Param → List Byte → List Byte → List Byte → Bool)
    (adversary : ℕ → Param → Cslib.ProbComp QuoteClaimAttempt) (n : ℕ) : Game :=
  Game.withSetup (setup n) fun d => do
    let a ← adversary n d
    return claimExtractionFailed H toDigest verifyClaim d a

private theorem succProbability_map_le_add_three {α : Type*} (μ : PMF α)
    (p q r s : α → Bool)
    (himp : ∀ a ∈ μ.support, p a = true → q a = true ∨ r a = true ∨ s a = true) :
    Game.succProbability (μ.map p) ≤
      Game.succProbability (μ.map q) + Game.succProbability (μ.map r) +
        Game.succProbability (μ.map s) := by
  have h1 : ∀ a ∈ μ.support, p a = true → (q a || r a || s a) = true := by
    intro a ha hp
    rcases himp a ha hp with hq | hr | hs
    · simp [hq]
    · simp [hr]
    · simp [hs]
  have hle1 : Game.succProbability (μ.map p) ≤
      Game.succProbability (μ.map fun a => q a || r a || s a) := by
    apply ENNReal.toNNReal_mono (PMF.apply_ne_top _ _)
    rw [PMF.map_apply, PMF.map_apply]
    refine tsum_le_tsum fun a => ?_
    by_cases hsupp : a ∈ μ.support
    · by_cases hpa : p a = true
      · simp only [hpa, h1 a hsupp hpa, ↓reduceIte, le_rfl]
      · simp [hpa]
    · have hzero : μ a = 0 := by simpa [PMF.mem_support_iff] using hsupp
      simp [hzero]
  have hor : ∀ (f g : α → Bool),
      Game.succProbability (μ.map fun a => f a || g a) ≤
        Game.succProbability (μ.map f) + Game.succProbability (μ.map g) := by
    intro f g
    rw [← ENNReal.toNNReal_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)]
    apply ENNReal.toNNReal_mono
      (ENNReal.add_ne_top.mpr ⟨PMF.apply_ne_top _ _, PMF.apply_ne_top _ _⟩)
    rw [PMF.map_apply, PMF.map_apply, PMF.map_apply,
      ← Summable.tsum_add CompleteLattice.summable CompleteLattice.summable]
    refine tsum_le_tsum fun a => ?_
    cases f a <;> cases g a <;> simp
  calc Game.succProbability (μ.map p)
      ≤ Game.succProbability (μ.map fun a => q a || r a || s a) := hle1
    _ ≤ Game.succProbability (μ.map fun a => q a || r a) +
          Game.succProbability (μ.map s) := hor (fun a => q a || r a) s
    _ ≤ Game.succProbability (μ.map q) + Game.succProbability (μ.map r) +
          Game.succProbability (μ.map s) := by
        gcongr
        exact hor q r

/-- Concrete probability reduction for Lemma 3.1 (`lem:quote-claim`, `main.tex:505-528`):
the probability of a verified quote-to-claim handle mismatch is bounded by the sum of quote
extraction failure probability, claim extraction failure probability, and the structured-input
collision-finding probability of `quoteClaimToCollisionFinder` against `H`. -/
theorem quote_to_claim_mismatch_prob_le {Param : Type} {Digest : Param → Type}
    [∀ d, DecidableEq (Digest d)]
    (setup : ℕ → PMF Param)
    (H : (d : Param) → List Bool → Digest d)
    (valid : ℕ → Param → List Bool → Bool)
    (toDigest : (d : Param) → List Byte → Digest d)
    (verifyQuote : Param → List Byte → List Byte → List Byte → List Byte → Bool)
    (verifyClaim : Param → List Byte → List Byte → List Byte → Bool)
    (adversary : ℕ → Param → Cslib.ProbComp QuoteClaimAttempt) (n : ℕ)
    (hValid : ∀ d ∈ (setup n).support, ∀ a ∈ (Cslib.ProbComp.eval (adversary n d)).support,
      valid n d (bindInputBits a.extractedQuoteHandle a.intentId) = true ∧
      valid n d (bindInputBits a.extractedClaimHandle a.intentId) = true) :
    Game.succProbability
        (quoteClaimMismatchGame setup verifyQuote verifyClaim adversary n) ≤
      Game.succProbability
          (quoteExtractionFailGame setup H toDigest verifyQuote adversary n) +
        Game.succProbability
          (claimExtractionFailGame setup H toDigest verifyClaim adversary n) +
        Game.succProbability
          (collisionGameFor setup H valid (quoteClaimToCollisionFinder adversary) n) := by
  let μ : PMF (Param × QuoteClaimAttempt) :=
    (setup n).bind fun d => (Cslib.ProbComp.eval (adversary n d)).map (d, ·)
  have hMis : quoteClaimMismatchGame setup verifyQuote verifyClaim adversary n =
      μ.map (fun p => isQuoteClaimMismatch verifyQuote verifyClaim p.1 p.2) := by
    simp [quoteClaimMismatchGame, Game.withSetup, μ, PMF.map_bind, PMF.map_comp,
      Function.comp_def]
  have hQ : quoteExtractionFailGame setup H toDigest verifyQuote adversary n =
      μ.map (fun p => quoteExtractionFailed H toDigest verifyQuote p.1 p.2) := by
    simp [quoteExtractionFailGame, Game.withSetup, μ, PMF.map_bind, PMF.map_comp,
      Function.comp_def]
  have hC : claimExtractionFailGame setup H toDigest verifyClaim adversary n =
      μ.map (fun p => claimExtractionFailed H toDigest verifyClaim p.1 p.2) := by
    simp [claimExtractionFailGame, Game.withSetup, μ, PMF.map_bind, PMF.map_comp,
      Function.comp_def]
  have hCol : collisionGameFor setup H valid (quoteClaimToCollisionFinder adversary) n =
      μ.map (fun p => isCollisionFor H valid n p.1
        (bindInputBits p.2.extractedQuoteHandle p.2.intentId)
        (bindInputBits p.2.extractedClaimHandle p.2.intentId)) := by
    simp [collisionGameFor, collisionExperiment, quoteClaimToCollisionFinder, Game.withSetup, μ,
      PMF.map_bind, PMF.map_comp, Function.comp_def]
  rw [hMis, hQ, hC, hCol]
  refine succProbability_map_le_add_three μ _ _ _ _ ?_
  rintro ⟨d, a⟩ hmem hmis
  simp only [μ, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hmem
  rcases hmem with ⟨d', hd', a', ha', hpair⟩
  cases hpair
  obtain ⟨hv1, hv2⟩ := hValid d hd' a ha'
  simp only [isQuoteClaimMismatch, Bool.and_eq_true, bne_iff_ne] at hmis
  rcases hmis with ⟨⟨hVQ, hVC⟩, hNeHandle⟩
  by_cases hEqQ : H d (bindInputBits a.extractedQuoteHandle a.intentId) = toDigest d a.rho
  · by_cases hEqC : H d (bindInputBits a.extractedClaimHandle a.intentId) = toDigest d a.rho
    · right; right
      rw [isCollisionFor_eq_true_iff]
      refine ⟨hv1, hv2, fun hEqBits =>
        hNeHandle (bindInputBits_injective_left a.intentId hEqBits), ?_⟩
      rw [hEqQ, hEqC]
    · right; left
      simp [claimExtractionFailed, hVC, hEqC]
  · left
    simp [quoteExtractionFailed, hVQ, hEqQ]

/-- Asymptotic Quote-to-Claim Composition (Lemma 3.1, `lem:quote-claim`, `main.tex:505-528`):
under collision resistance of `H` (`Cslib.Crypto.CollisionResistantForOn`) and negligible quote and
claim extraction soundness errors, any adversary whose `quoteClaimToCollisionFinder` reduction is
PPT has negligible probability of producing a verified quote-to-claim handle mismatch. -/
theorem quote_to_claim_mismatch_negligible {Param : Type} {Digest : Param → Type}
    [∀ d, DecidableEq (Digest d)]
    {encParam : Param ↪ List Bool}
    (setup : ℕ → PMF Param)
    (H : (d : Param) → List Bool → Digest d)
    (valid : ℕ → Param → List Bool → Bool)
    (toDigest : (d : Param) → List Byte → Digest d)
    (verifyQuote : Param → List Byte → List Byte → List Byte → List Byte → Bool)
    (verifyClaim : Param → List Byte → List Byte → List Byte → Bool)
    (adversary : ℕ → Param → Cslib.ProbComp QuoteClaimAttempt)
    (hCR : CollisionResistantForOn encParam setup H valid)
    (hPPT : IsPPTOn (encPair encUnary encParam) (encPair encBits encBits)
      (fun p => quoteClaimToCollisionFinder adversary p.1 p.2))
    (hValid : ∀ n, ∀ d ∈ (setup n).support, ∀ a ∈ (Cslib.ProbComp.eval (adversary n d)).support,
      valid n d (bindInputBits a.extractedQuoteHandle a.intentId) = true ∧
      valid n d (bindInputBits a.extractedClaimHandle a.intentId) = true)
    (hQNeg : Negligible fun n =>
      Game.succProbability (quoteExtractionFailGame setup H toDigest verifyQuote adversary n))
    (hCNeg : Negligible fun n =>
      Game.succProbability (claimExtractionFailGame setup H toDigest verifyClaim adversary n)) :
    Negligible fun n =>
      Game.succProbability (quoteClaimMismatchGame setup verifyQuote verifyClaim adversary n) := by
  have hColNeg := hCR.negligible (quoteClaimToCollisionFinder adversary) hPPT
  have hSumNeg : Negligible (fun n =>
      Game.succProbability (quoteExtractionFailGame setup H toDigest verifyQuote adversary n) +
      Game.succProbability (claimExtractionFailGame setup H toDigest verifyClaim adversary n) +
      Game.succProbability
        (collisionGameFor setup H valid (quoteClaimToCollisionFinder adversary) n)) :=
    (hQNeg.add hCNeg).add hColNeg
  exact negligible_of_le hSumNeg fun n =>
    quote_to_claim_mismatch_prob_le setup H valid toDigest verifyQuote verifyClaim adversary n
      (hValid n)

/-! ### Algorithms 1–3, Intent Lifecycle, Surplus Safety, and Front-Running Resistance -/

/-- Chain-specific funding mode handled by Algorithm 1 (`main.tex:444-460`). -/
inductive ChainKind where
  /-- EVM-compatible chain (ETH or ERC-20 via CREATE2 factory). -/
  | evm
  /-- Solana native SOL transfer to state PDA. -/
  | solanaSOL
  /-- Solana SPL token transfer to PDA-owned token vault $\mathcal{V}_M$. -/
  | solanaSPL (mint : List Byte)
  deriving DecidableEq, Repr

/-- On-chain intent metadata record registered before funding and updated across the lifecycle
(`main.tex:400, 444-460, 557-569`). -/
@[ext] structure RegisteredIntent where
  /-- Random intent identifier $\texttt{intentId}$. -/
  intentId : List Byte
  /-- Deterministic payment address $\alpha = \mathsf{DeriveAddress}(c, \texttt{intentId})$. -/
  depositAddr : List Byte
  /-- Intent-specific blinded binding $\rho$. -/
  rho : List Byte
  /-- Chain identifier $c$. -/
  chain : List Byte
  /-- Quoted asset descriptor $a$. -/
  asset : List Byte
  /-- Quoted payment amount $v$. -/
  amount : ℕ
  /-- Coarse binding epoch label $e$. -/
  epoch : List Byte
  /-- Intent expiration timestamp $T_{\mathsf{exp}}$. -/
  expiry : ℕ
  /-- Optional pre-authorized refund destination $\gamma_A$. -/
  refundDest : Option (List Byte)
  /-- Optional hash commitment $h^{\mathsf{ref}} = H(\sigma_A^{\mathsf{ref}})$. -/
  refundAuthHash : Option (List Byte)
  /-- Current single-use lifecycle status. -/
  status : IntentStatus
  /-- Whether an SPL PDA-owned token vault $\mathcal{V}_M$ was created (`main.tex:456`). -/
  vaultCreated : Bool
  /-- Actual funds deposited at $\alpha$ (may exceed `amount` if accidental surplus was sent). -/
  depositBalance : ℕ
  deriving DecidableEq, Repr

/-- Simplified on-chain ledger state tracking registered intents, released balances, and used
claim replay-protection nonces. -/
structure LedgerState where
  /-- Mapping from `intentId` to its registered on-chain intent record. -/
  intents : List Byte → Option RegisteredIntent
  /-- Mapping `(address, asset) ↦ credited balance` from executed claims and refunds. -/
  balances : List Byte → List Byte → ℕ
  /-- Replay-protection nonces already consumed by completed claims. -/
  usedNonces : List ℕ

/-- Algorithm 1 (Funding Phase, `main.tex:444-460`): registers the quoted intent tuple and deposits
`deposited` units (requiring `deposited ≥ amount` and an unused `intentId`), creating a PDA vault
for Solana SPL tokens and transitioning the intent to `IntentStatus.funded`. -/
def fundIntent (P : ProtocolParams) (st : LedgerState) (kind : ChainKind)
    (intentId rho chain asset epoch : List Byte) (amount expiry deposited : ℕ)
    (refundDest refundAuthHash : Option (List Byte)) : Option LedgerState :=
  if (st.intents intentId).isSome || deposited < amount then
    none
  else
    let alpha := P.deriveAddr chain intentId
    let vault := match kind with
      | .solanaSPL _ => true
      | _ => false
    let entry : RegisteredIntent :=
      ⟨intentId, alpha, rho, chain, asset, amount, epoch, expiry,
       refundDest, refundAuthHash, IntentStatus.funded, vault, deposited⟩
    some
      { st with
        intents := fun id => if id = intentId then some entry else st.intents id }

/-- Algorithms 2 & 3 (Claim Phase on EVM and Solana, `main.tex:530-554`): checks that the stored
intent is `funded`, matches `(rho, chain, asset, epoch, amount, expiry)`, has an unused nonce and
sufficient balance, and passes claim-proof verification; then marks the intent `claimed` and
releases **exactly** `amount` units of `asset` to `pub.dest` without sweeping surplus. -/
def claimIntent (verifyClaim : ClaimPublicInput → List Byte → Bool)
    (st : LedgerState) (pub : ClaimPublicInput) (proof : List Byte) : Option LedgerState :=
  match st.intents pub.intentId with
  | none => none
  | some entry =>
    if entry.status ≠ IntentStatus.funded ||
       entry.rho ≠ pub.rho ||
       entry.chain ≠ pub.chain ||
       entry.asset ≠ pub.asset ||
       entry.epoch ≠ pub.epoch ||
       entry.amount ≠ pub.amount ||
       entry.expiry ≠ pub.expiry ||
       entry.depositBalance < pub.amount ||
       (pub.nonce ∈ st.usedNonces) ||
       !verifyClaim pub proof then
      none
    else
      let entry' : RegisteredIntent :=
        { entry with
          status := IntentStatus.claimed
          depositBalance := entry.depositBalance - pub.amount }
      some
        { intents := fun id => if id = pub.intentId then some entry' else st.intents id
          balances := fun addr asset =>
            if addr = pub.dest ∧ asset = pub.asset then
              st.balances addr asset + pub.amount
            else
              st.balances addr asset
          usedNonces := pub.nonce :: st.usedNonces }

/-- Transition a funded intent into `IntentStatus.expired` once `expiry < now`
(`main.tex:567`). -/
def expireIntent (st : LedgerState) (intentId : List Byte) (now : ℕ) : Option LedgerState :=
  match st.intents intentId with
  | none => none
  | some entry =>
    if entry.status ≠ IntentStatus.funded || now ≤ entry.expiry then
      none
    else
      let entry' := { entry with status := IntentStatus.expired }
      some { st with intents := fun id => if id = intentId then some entry' else st.intents id }

/-- Refund execution after expiry (`main.tex:398, 501-503, 568`): verifies that the intent is
`expired`, has refund destination `γ` and hash commitment `hRef`, checks
`P.hash revealedAuth = hRef` and `verifyRefundAuth γ msg revealedAuth`, transitions to `refunded`,
and releases **exactly** `entry.amount` to `γ` while leaving any surplus untouched. -/
def refundIntent (P : ProtocolParams)
    (verifyRefundAuth : List Byte → List Byte → List Byte → Bool)
    (st : LedgerState) (intentId revealedAuth : List Byte) : Option LedgerState :=
  match st.intents intentId with
  | none => none
  | some entry =>
    match entry.refundDest, entry.refundAuthHash with
    | some gamma, some hRef =>
      let msg := refundMessageInput P entry.chain entry.asset entry.intentId entry.rho
        entry.amount gamma entry.expiry
      if entry.status ≠ IntentStatus.expired ||
         entry.depositBalance < entry.amount ||
         P.hash revealedAuth ≠ hRef ||
         !verifyRefundAuth gamma msg revealedAuth then
        none
      else
        let entry' :=
          { entry with
            status := IntentStatus.refunded
            depositBalance := entry.depositBalance - entry.amount }
        some
          { intents := fun id => if id = intentId then some entry' else st.intents id
            balances := fun addr asset =>
              if addr = gamma ∧ asset = entry.asset then
                st.balances addr asset + entry.amount
              else
                st.balances addr asset
            usedNonces := st.usedNonces }
    | _, _ => none

/-- Algorithm 1 (`fundIntent`) stores the exact quoted tuple and deterministic address, transitions
to `funded`, and records deposited balance `≥ amount` (`main.tex:444-460`). -/
theorem fundIntent_sets_funded_and_tuple (P : ProtocolParams) (st st' : LedgerState)
    (kind : ChainKind) (intentId rho chain asset epoch : List Byte) (amount expiry deposited : ℕ)
    (refundDest refundAuthHash : Option (List Byte))
    (hFund : fundIntent P st kind intentId rho chain asset epoch amount expiry deposited
      refundDest refundAuthHash = some st') :
    ∃ entry, st'.intents intentId = some entry ∧
      entry.depositAddr = P.deriveAddr chain intentId ∧
      entry.rho = rho ∧ entry.asset = asset ∧ entry.amount = amount ∧ entry.epoch = epoch ∧
      entry.status = IntentStatus.funded ∧ entry.depositBalance = deposited ∧
      amount ≤ deposited := by
  unfold fundIntent at hFund
  split_ifs at hFund with hbad
  cases hFund
  simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, not_lt] at hbad
  refine ⟨⟨intentId, P.deriveAddr chain intentId, rho, chain, asset, amount, epoch, expiry,
    refundDest, refundAuthHash, IntentStatus.funded,
    (match kind with | .solanaSPL _ => true | _ => false), deposited⟩, ?_⟩
  simp [hbad.2]

/-- Algorithms 2 & 3 (`claimIntent`) release **exactly** the quoted amount `entry.amount` of
`pub.asset` to `pub.dest`, leave any accidental surplus `entry.depositBalance - entry.amount` in
place, and transition the intent to terminal status `claimed`
(`main.tex:492, 498-500, 530-554`). -/
theorem claimIntent_exact_release_and_surplus
    (verifyClaim : ClaimPublicInput → List Byte → Bool)
    (st st' : LedgerState) (pub : ClaimPublicInput) (proof : List Byte)
    (entry : RegisteredIntent)
    (hEntry : st.intents pub.intentId = some entry)
    (hClaim : claimIntent verifyClaim st pub proof = some st') :
    ∃ entry', st'.intents pub.intentId = some entry' ∧
      entry'.status = IntentStatus.claimed ∧
      entry'.depositBalance = entry.depositBalance - entry.amount ∧
      st'.balances pub.dest pub.asset = st.balances pub.dest pub.asset + entry.amount ∧
      pub.nonce ∈ st'.usedNonces := by
  unfold claimIntent at hClaim
  rw [hEntry] at hClaim
  dsimp only at hClaim
  split_ifs at hClaim with hbad
  cases hClaim
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, not_or] at hbad
  have hAmtEq : entry.amount = pub.amount := by
    by_contra hne
    exact hbad.1.1.1.1.2 hne
  refine ⟨{ entry with
    status := IntentStatus.claimed
    depositBalance := entry.depositBalance - pub.amount }, ?_⟩
  simp [hAmtEq]

/-- Once an intent is `claimed`, no second claim can succeed (`main.tex:559-565`). -/
theorem no_double_claim (verifyClaim : ClaimPublicInput → List Byte → Bool)
    (st st' : LedgerState) (pub₁ pub₂ : ClaimPublicInput) (proof₁ proof₂ : List Byte)
    (hSameId : pub₁.intentId = pub₂.intentId)
    (hClaim₁ : claimIntent verifyClaim st pub₁ proof₁ = some st') :
    claimIntent verifyClaim st' pub₂ proof₂ = none := by
  unfold claimIntent at hClaim₁
  cases hEntry : st.intents pub₁.intentId with
  | none => rw [hEntry] at hClaim₁; cases hClaim₁
  | some entry =>
    rw [hEntry] at hClaim₁
    dsimp only at hClaim₁
    split_ifs at hClaim₁ with hbad
    cases hClaim₁
    unfold claimIntent
    rw [← hSameId]
    simp

/-- Refund (`refundIntent`) releases **exactly** `entry.amount` to `γ`, preserves any accidental
surplus, and transitions the intent to `refunded` (`main.tex:501-503, 568`). -/
theorem refundIntent_exact_release_and_surplus (P : ProtocolParams)
    (verifyRefundAuth : List Byte → List Byte → List Byte → Bool)
    (st st' : LedgerState) (intentId revealedAuth gamma hRef : List Byte)
    (entry : RegisteredIntent)
    (hEntry : st.intents intentId = some entry)
    (hGamma : entry.refundDest = some gamma)
    (hHash : entry.refundAuthHash = some hRef)
    (hRef : refundIntent P verifyRefundAuth st intentId revealedAuth = some st') :
    ∃ entry', st'.intents intentId = some entry' ∧
      entry'.status = IntentStatus.refunded ∧
      entry'.depositBalance = entry.depositBalance - entry.amount ∧
      st'.balances gamma entry.asset = st.balances gamma entry.asset + entry.amount := by
  unfold refundIntent at hRef
  rw [hEntry] at hRef
  dsimp only at hRef
  rw [hGamma, hHash] at hRef
  dsimp only at hRef
  split_ifs at hRef with hbad
  cases hRef
  refine ⟨{ entry with
    status := IntentStatus.refunded
    depositBalance := entry.depositBalance - entry.amount }, ?_⟩
  simp [hGamma, hHash]

/-- A `claimed` intent can never subsequently be expired or refunded (`main.tex:559-565`). -/
theorem no_refund_after_claim (P : ProtocolParams)
    (verifyClaim : ClaimPublicInput → List Byte → Bool)
    (verifyRefundAuth : List Byte → List Byte → List Byte → Bool)
    (st st' : LedgerState) (pub : ClaimPublicInput) (proof revealedAuth : List Byte) (now : ℕ)
    (hClaim : claimIntent verifyClaim st pub proof = some st') :
    expireIntent st' pub.intentId now = none ∧
      refundIntent P verifyRefundAuth st' pub.intentId revealedAuth = none := by
  unfold claimIntent at hClaim
  cases hEntry : st.intents pub.intentId with
  | none => rw [hEntry] at hClaim; cases hClaim
  | some entry =>
    rw [hEntry] at hClaim
    dsimp only at hClaim
    split_ifs at hClaim with hbad
    cases hClaim
    constructor
    · unfold expireIntent
      simp
    · unfold refundIntent
      cases entry.refundDest <;> cases entry.refundAuthHash <;> simp

/-- A `refunded` intent can never subsequently be claimed (`main.tex:559-565`). -/
theorem no_claim_after_refund (P : ProtocolParams)
    (verifyClaim : ClaimPublicInput → List Byte → Bool)
    (verifyRefundAuth : List Byte → List Byte → List Byte → Bool)
    (st st' : LedgerState) (pub : ClaimPublicInput) (proof revealedAuth : List Byte)
    (hRef : refundIntent P verifyRefundAuth st pub.intentId revealedAuth = some st') :
    claimIntent verifyClaim st' pub proof = none := by
  unfold refundIntent at hRef
  cases hEntry : st.intents pub.intentId with
  | none => rw [hEntry] at hRef; cases hRef
  | some entry =>
    rw [hEntry] at hRef
    dsimp only at hRef
    cases hG : entry.refundDest with
    | none => rw [hG] at hRef; cases hRef
    | some gamma =>
      rw [hG] at hRef
      cases hH : entry.refundAuthHash with
      | none => rw [hH] at hRef; cases hRef
      | some hRefVal =>
        rw [hH] at hRef
        dsimp only at hRef
        split_ifs at hRef with hbad
        cases hRef
        unfold claimIntent
        simp

/-- Front-running resistance (`main.tex:496`): distinct destination addresses `β₁ ≠ β₂` always
yield distinct canonical `claimMessageInput` preimages, so a mempool observer cannot substitute an
attacker-chosen destination without colliding `H` or forging a claim proof. -/
theorem claimMessageInput_binds_destination (P : ProtocolParams)
    (c a e id rho dest₁ dest₂ : List Byte) (v exp n : ℕ)
    (hEq : claimMessageInput P c a e id rho v dest₁ exp n =
           claimMessageInput P c a e id rho v dest₂ exp n) :
    dest₁ = dest₂ := by
  have hlist := (encodeTagged_inj hEq).2
  simp only [List.cons.injEq] at hlist
  exact hlist.2.2.2.2.2.2.2.1

/-! ### Section 4: Cross-Chain n-VM Settlement (`sec:crosschain`, `main.tex:572-670`) -/

/-- Locked cross-chain wrapped intent record on the n-VM unified token ledger (`main.tex:596-617`).
-/
@[ext] structure WrappedIntent where
  /-- Intent identifier $\texttt{intentId}$. -/
  intentId : List Byte
  /-- Blinded binding $\rho$. -/
  rho : List Byte
  /-- Source chain identifier $c_s$. -/
  srcChain : List Byte
  /-- Source asset descriptor $a$. -/
  asset : List Byte
  /-- Binding epoch $e$. -/
  epoch : List Byte
  /-- Locked wrapped amount $v$. -/
  amount : ℕ
  /-- Intent expiration timestamp $T_{\mathsf{exp}}$. -/
  expiry : ℕ
  /-- Lifecycle status of the wrapped intent. -/
  status : IntentStatus
  deriving DecidableEq, Repr

/-- Unified n-VM cross-chain token ledger tracking total wrapped supply, locked wrapped intents,
and released destination balances (`main.tex:587-617`). -/
structure CrossChainLedger where
  /-- Outstanding wrapped supply of `wX` for each source asset `a`. -/
  wrappedSupply : List Byte → ℕ
  /-- Locked wrapped intents keyed by `intentId`. -/
  intents : List Byte → Option WrappedIntent
  /-- Released destination-chain balances `(dstChain, destAddr, asset) ↦ amount`. -/
  released : List Byte → List Byte → List Byte → ℕ
  /-- Replay-protection nonces consumed by cross-chain claims. -/
  usedNonces : List ℕ

/-- Steps 1–2 of Section 4.2 (`main.tex:597-601`): after source-chain deposit verification, the
n-VM runtime mints `v` units of wrapped asset `wX` and locks them against
`(intentId, rho, srcChain, asset, epoch, v)`. -/
def crossChainDepositWrap (st : CrossChainLedger)
    (intentId rho srcChain asset epoch : List Byte) (amount expiry : ℕ) :
    Option CrossChainLedger :=
  if (st.intents intentId).isSome then
    none
  else
    let entry : WrappedIntent :=
      ⟨intentId, rho, srcChain, asset, epoch, amount, expiry, IntentStatus.funded⟩
    some
      { st with
        wrappedSupply := fun a =>
          if a = asset then st.wrappedSupply a + amount else st.wrappedSupply a
        intents := fun id => if id = intentId then some entry else st.intents id }

/-- Steps 3–4 of Section 4.2 (`main.tex:602-616`): verifies the cross-chain ZK-ACE proof against
the stored tuple `(rho, srcChain, asset, epoch, amount)`, burns `v` units of `wX`, and releases `v`
units of `asset` to `pub.dest` on destination VM `pub.dstChain`. -/
def crossChainClaimUnwrap (verifyCrossClaim : CrossClaimPublicInput → List Byte → Bool)
    (st : CrossChainLedger) (pub : CrossClaimPublicInput) (proof : List Byte) :
    Option CrossChainLedger :=
  match st.intents pub.intentId with
  | none => none
  | some entry =>
    if entry.status ≠ IntentStatus.funded ||
       entry.rho ≠ pub.rho ||
       entry.srcChain ≠ pub.srcChain ||
       entry.asset ≠ pub.asset ||
       entry.epoch ≠ pub.epoch ||
       entry.amount ≠ pub.amount ||
       entry.expiry ≠ pub.expiry ||
       st.wrappedSupply entry.asset < pub.amount ||
       (pub.nonce ∈ st.usedNonces) ||
       !verifyCrossClaim pub proof then
      none
    else
      let entry' := { entry with status := IntentStatus.claimed }
      some
        { wrappedSupply := fun a =>
            if a = entry.asset then st.wrappedSupply a - pub.amount else st.wrappedSupply a
          intents := fun id => if id = pub.intentId then some entry' else st.intents id
          released := fun c addr a =>
            if c = pub.dstChain ∧ addr = pub.dest ∧ a = pub.asset then
              st.released c addr a + pub.amount
            else
              st.released c addr a
          usedNonces := pub.nonce :: st.usedNonces }

/-- Cross-chain conservation (`main.tex:598-616`): executing `crossChainDepositWrap` (`mint wX v`)
followed by `crossChainClaimUnwrap` (`burn wX v -> release X β_{c_d} v`) leaves the total wrapped
supply unchanged for every asset and credits exactly `v` to `pub.dest` on `pub.dstChain`. -/
theorem crossChain_wrap_claim_conserves_supply
    (verifyCrossClaim : CrossClaimPublicInput → List Byte → Bool)
    (st st₁ st₂ : CrossChainLedger)
    (pub : CrossClaimPublicInput) (proof : List Byte)
    (hWrap : crossChainDepositWrap st pub.intentId pub.rho pub.srcChain pub.asset pub.epoch
      pub.amount pub.expiry = some st₁)
    (hClaim : crossChainClaimUnwrap verifyCrossClaim st₁ pub proof = some st₂) :
    (∀ a, st₂.wrappedSupply a = st.wrappedSupply a) ∧
      st₂.released pub.dstChain pub.dest pub.asset =
        st.released pub.dstChain pub.dest pub.asset + pub.amount := by
  unfold crossChainDepositWrap at hWrap
  split_ifs at hWrap with hExists
  cases hWrap
  unfold crossChainClaimUnwrap at hClaim
  simp only [↓reduceIte] at hClaim
  split_ifs at hClaim with hBad
  cases hClaim
  constructor
  · intro a
    by_cases ha : a = pub.asset
    · subst ha
      simp
    · simp [ha]
  · simp

/-- Cross-deployment and cross-chain replay separation (`main.tex:621-622`): including the
deployment-domain tag `d_dep` and source/destination chain identifiers in `crossClaimMessageInput`
makes cross-claim preimages injective in `(depTag, srcChain, dstChain, intentId, dest)`. -/
theorem crossChain_replay_domain_separation (P₁ P₂ : ProtocolParams)
    (cs₁ cs₂ cd₁ cd₂ a e id₁ id₂ rho dest₁ dest₂ : List Byte) (v exp n₁ n₂ : ℕ)
    (hEq : crossClaimMessageInput P₁ cs₁ a e cd₁ id₁ rho v dest₁ exp n₁ =
           crossClaimMessageInput P₂ cs₂ a e cd₂ id₂ rho v dest₂ exp n₂) :
    P₁.depTag = P₂.depTag ∧ cs₁ = cs₂ ∧ cd₁ = cd₂ ∧
      id₁ = id₂ ∧ dest₁ = dest₂ := by
  have hlist := (encodeTagged_inj hEq).2
  simp only [List.cons.injEq] at hlist
  exact ⟨hlist.1, hlist.2.1, hlist.2.2.2.2.1, hlist.2.2.2.2.2.1,
    hlist.2.2.2.2.2.2.2.2.1⟩

/-! ### Unconditional Non-Degenerate End-to-End Protocol Witness -/

/-- Concrete intended-domain `ProtocolParams` instantiated with real `keccak256Bytes`
(`Cslib.Crypto.Keccak`) and EIP-1014 `evmCreate2Address` derivation. -/
def concreteEvmParams (factory initCode : List Byte) : ProtocolParams where
  depTag := stringToBytes "hfipay-mainnet-v1"
  idDomain := stringToBytes "zkace:id:v1"
  bindCtx := stringToBytes "hfipay:bind-ctx:v1"
  hash := keccak256Bytes
  derive := fun rev ctx => keccak256Bytes (rev ++ ctx)
  norm := id
  deriveAddr := fun _ intentId => evmCreate2Address factory intentId initCode

private theorem hfipay_end_to_end_witness_aux (P : ProtocolParams)
    (hAddrLen : (P.deriveAddr (stringToBytes "eip155:1")
      (stringToBytes "intent_0123456789abcdef01234567")).length = 20) :
    ∃ (P' : ProtocolParams) (I : BindingLayer) (req : PaymentRequest) (q : QuoteTuple)
      (cPub : ClaimPublicInput) (ccPub : CrossClaimPublicInput) (w : ClaimWitness)
      (st0 stFunded stClaimed stExp stRefunded : LedgerState)
      (cc0 ccWrapped ccClaimed : CrossChainLedger),
      q.depositAddr.length = 20 ∧
      (nvmEvmAddress cPub.idCom).length = 20 ∧
      (nvmSvmAddress cPub.idCom).length = 32 ∧
      (nvmBvmAddress cPub.idCom).length = 32 ∧
      QuoteRelation P' q.toPublicInput w.handle ∧
      ClaimRelation P' (fun _ _ _ => True) cPub w ∧
      senderVerifiesQuote P' I (fun _ _ => true) req q 1100 = true ∧
      q.bindKeyCom = bindingKeyCommitment P' (epochBindingHandle P' w.rev cPub.epoch) ∧
      fundIntent P' st0 ChainKind.evm cPub.intentId cPub.rho cPub.chain cPub.asset cPub.epoch
        1000 1500 1250 q.refundDest (some (P'.hash (stringToBytes "alice_refund_sig"))) =
        some stFunded ∧
      claimIntent (fun _ _ => true) stFunded cPub (stringToBytes "claim_proof") =
        some stClaimed ∧
      expireIntent stFunded cPub.intentId 1600 = some stExp ∧
      refundIntent P' (fun _ _ _ => true) stExp cPub.intentId (stringToBytes "alice_refund_sig") =
        some stRefunded ∧
      stFunded.balances cPub.dest cPub.asset = 0 ∧
      stClaimed.balances cPub.dest cPub.asset = 1000 ∧
      (∃ e, stClaimed.intents cPub.intentId = some e ∧
        e.status = IntentStatus.claimed ∧ e.depositBalance = 250) ∧
      (∃ e, stExp.intents cPub.intentId = some e ∧ e.status = IntentStatus.expired) ∧
      stRefunded.balances (stringToBytes "alice_refund_addr") cPub.asset = 1000 ∧
      (∃ e, stRefunded.intents cPub.intentId = some e ∧
        e.status = IntentStatus.refunded ∧ e.depositBalance = 250) ∧
      crossChainDepositWrap cc0 ccPub.intentId ccPub.rho ccPub.srcChain ccPub.asset ccPub.epoch
        1000 1500 = some ccWrapped ∧
      crossChainClaimUnwrap (fun _ _ => true) ccWrapped ccPub (stringToBytes "cc_proof") =
        some ccClaimed ∧
      ccWrapped.wrappedSupply cPub.asset = 1000 ∧
      ccClaimed.wrappedSupply cPub.asset = 0 ∧
      ccClaimed.released (stringToBytes "solana") cPub.dest cPub.asset = 1000 ∧
      st0.usedNonces = [] ∧ cc0.usedNonces = [] := by
  let I : BindingLayer := ⟨fun _ _ => true⟩
  let revB := stringToBytes "bob_deterministic_root_secret_256"
  let saltB := stringToBytes "bob_salt_01"
  let epoch := stringToBytes "2026-W13"
  let intentId := stringToBytes "intent_0123456789abcdef01234567"
  let chain := stringToBytes "eip155:1"
  let asset := stringToBytes "USDC"
  let destB := stringToBytes "bob_dest_address_01"
  let refundA := stringToBytes "alice_refund_addr"
  let emailB := stringToBytes "bob@example.com"
  let idComB := identityCommitment P ⟨revB, saltB⟩
  let uB := epochBindingHandle P revB epoch
  let kB := bindingKeyCommitment P uB
  let rho := blindedBinding P uB intentId
  let alpha := P.deriveAddr chain intentId
  let req : PaymentRequest := ⟨emailB, asset, 1000, chain, some refundA, 1500⟩
  let att : BindingAttestation :=
    ⟨P.norm emailB, kB, epoch, 2000, stringToBytes "attest_sig"⟩
  let q : QuoteTuple :=
    ⟨intentId, alpha, rho, asset, 1000, chain, epoch, some refundA, 1500,
     kB, 2000, att, stringToBytes "quote_proof", 1200⟩
  let cPub : ClaimPublicInput :=
    ⟨idComB, rho, chain, asset, epoch, intentId, 1000, destB, 1500, 7⟩
  let w : ClaimWitness := ⟨revB, saltB, uB, stringToBytes "zkace_auth_witness"⟩
  let refAuth := stringToBytes "alice_refund_sig"
  let hRef := P.hash refAuth
  let st0 : LedgerState := ⟨fun _ => none, fun _ _ => 0, []⟩
  let stFunded : LedgerState :=
    { st0 with
      intents := fun id => if id = intentId then
        some ⟨intentId, alpha, rho, chain, asset, 1000, epoch, 1500,
          some refundA, some hRef, IntentStatus.funded, false, 1250⟩
      else none }
  have hFund : fundIntent P st0 ChainKind.evm intentId rho chain asset epoch 1000 1500 1250
      (some refundA) (some hRef) = some stFunded := by
    simp [fundIntent, st0, stFunded, alpha]
  let stClaimed : LedgerState :=
    { intents := fun id => if id = intentId then
        some ⟨intentId, alpha, rho, chain, asset, 1000, epoch, 1500,
          some refundA, some hRef, IntentStatus.claimed, false, 250⟩
      else stFunded.intents id
      balances := fun addr a => if addr = destB ∧ a = asset then 1000 else 0
      usedNonces := [7] }
  have hClaim : claimIntent (fun _ _ => true) stFunded cPub (stringToBytes "claim_proof") =
      some stClaimed := by
    have hlt : ¬(1250 < 1000) := by decide
    simp only [claimIntent, stFunded, stClaimed, cPub, st0, ↓reduceIte, ne_eq, not_true_eq_false,
      decide_false, hlt, List.not_mem_nil, Bool.not_true, Bool.or_false, Bool.false_eq_true,
      Nat.zero_add]
  let stExp : LedgerState :=
    { stFunded with
      intents := fun id => if id = intentId then
        some ⟨intentId, alpha, rho, chain, asset, 1000, epoch, 1500,
          some refundA, some hRef, IntentStatus.expired, false, 1250⟩
      else stFunded.intents id }
  have hExp : expireIntent stFunded intentId 1600 = some stExp := by
    simp [expireIntent, stFunded, stExp]
  let stRefunded : LedgerState :=
    { intents := fun id => if id = intentId then
        some ⟨intentId, alpha, rho, chain, asset, 1000, epoch, 1500,
          some refundA, some hRef, IntentStatus.refunded, false, 250⟩
      else stExp.intents id
      balances := fun addr a => if addr = refundA ∧ a = asset then 1000 else 0
      usedNonces := [] }
  have hRefund : refundIntent P (fun _ _ _ => true) stExp intentId refAuth = some stRefunded := by
    have hlt : ¬(1250 < 1000) := by decide
    have hHashEq : P.hash refAuth = hRef := rfl
    simp only [refundIntent, stExp, stRefunded, stFunded, st0, ↓reduceIte, ne_eq,
      not_true_eq_false, decide_false, hlt, hHashEq, Bool.not_true, Bool.or_false,
      Bool.false_eq_true, Nat.zero_add]
  let ccPub : CrossClaimPublicInput :=
    ⟨idComB, rho, chain, asset, epoch, stringToBytes "solana", intentId, 1000, destB, 1500, 9⟩
  let cc0 : CrossChainLedger := ⟨fun _ => 0, fun _ => none, fun _ _ _ => 0, []⟩
  let ccWrapped : CrossChainLedger :=
    { cc0 with
      wrappedSupply := fun a => if a = asset then 1000 else 0
      intents := fun id => if id = intentId then
        some ⟨intentId, rho, chain, asset, epoch, 1000, 1500, IntentStatus.funded⟩
      else none }
  let ccClaimed : CrossChainLedger :=
    { wrappedSupply := fun _ => 0
      intents := fun id => if id = intentId then
        some ⟨intentId, rho, chain, asset, epoch, 1000, 1500, IntentStatus.claimed⟩
      else ccWrapped.intents id
      released := fun c addr a =>
        if c = stringToBytes "solana" ∧ addr = destB ∧ a = asset then 1000 else 0
      usedNonces := [9] }
  have hWrap : crossChainDepositWrap cc0 intentId rho chain asset epoch 1000 1500 =
      some ccWrapped := by
    simp [crossChainDepositWrap, cc0, ccWrapped]
  have hCC : crossChainClaimUnwrap (fun _ _ => true) ccWrapped ccPub (stringToBytes "cc_proof") =
      some ccClaimed := by
    simp only [crossChainClaimUnwrap, ccWrapped, ccClaimed, ccPub, cc0, ↓reduceIte, ne_eq,
      not_true_eq_false, decide_false, Nat.not_lt.mpr (le_refl 1000),
      List.not_mem_nil, Bool.not_true, Bool.or_false, Bool.false_eq_true, Nat.zero_add]
    congr 1
    congr 1
    funext a
    by_cases ha : a = asset <;> simp [ha]
  have hQR : QuoteRelation P q.toPublicInput w.handle :=
    (quoteRelation_iff P q.toPublicInput w.handle).mpr ⟨rfl, rfl⟩
  have hCR : ClaimRelation P (fun _ _ _ => True) cPub w :=
    (claimRelation_iff P (fun _ _ _ => True) cPub w).mpr ⟨rfl, rfl, rfl, trivial⟩
  have hAttValid : I.isValidAttestation q.attestation 1100 = true :=
    BindingLayer.isValidAttestation_eq_true I q.attestation 1100 (by decide : 1100 ≤ 2000) rfl
  have hSenderVer : senderVerifiesQuote P I (fun _ _ => true) req q 1100 = true :=
    senderVerifiesQuote_eq_true P I (fun _ _ => true) req q 1100 (by decide : 1100 ≤ 1200)
      rfl rfl rfl rfl hAttValid rfl rfl rfl rfl rfl rfl rfl
  refine ⟨P, I, req, q, cPub, ccPub, w, st0, stFunded, stClaimed, stExp, stRefunded,
    cc0, ccWrapped, ccClaimed,
    hAddrLen, length_nvmEvmAddress idComB, length_nvmSvmAddress idComB,
    length_nvmBvmAddress idComB, hQR, hCR, hSenderVer, rfl,
    hFund, hClaim, hExp, hRefund, rfl, by simp [stClaimed, cPub],
    ⟨_, by dsimp only [stClaimed, cPub]; simp only [↓reduceIte]; rfl, rfl, rfl⟩,
    ⟨_, by dsimp only [stExp, cPub]; simp only [↓reduceIte]; rfl, rfl⟩,
    by simp [stRefunded, refundA, cPub],
    ⟨_, by dsimp only [stRefunded, cPub]; simp only [↓reduceIte]; rfl, rfl, rfl⟩,
    hWrap, hCC,
    by simp [ccWrapped, cPub],
    rfl,
    by simp [ccClaimed, cPub], rfl, rfl⟩

/-- Unconditional non-degenerate intended-domain witness verifying joint satisfiability of
`QuoteRelation`, `ClaimRelation`, `senderVerifiesQuote`, Algorithm 1 (`fundIntent`), Algorithms 2–3
(`claimIntent` with exact release and surplus preservation), `expireIntent`, `refundIntent`,
`crossChainDepositWrap`, `crossChainClaimUnwrap`, and n-VM/EVM address derivations over real
`Keccak-256` and `SHA-256` digests (`docs/CHECKLIST.md`). -/
theorem hfipay_end_to_end_witness :
    ∃ (P : ProtocolParams) (I : BindingLayer) (req : PaymentRequest) (q : QuoteTuple)
      (cPub : ClaimPublicInput) (ccPub : CrossClaimPublicInput) (w : ClaimWitness)
      (st0 stFunded stClaimed stExp stRefunded : LedgerState)
      (cc0 ccWrapped ccClaimed : CrossChainLedger),
      q.depositAddr.length = 20 ∧
      (nvmEvmAddress cPub.idCom).length = 20 ∧
      (nvmSvmAddress cPub.idCom).length = 32 ∧
      (nvmBvmAddress cPub.idCom).length = 32 ∧
      QuoteRelation P q.toPublicInput w.handle ∧
      ClaimRelation P (fun _ _ _ => True) cPub w ∧
      senderVerifiesQuote P I (fun _ _ => true) req q 1100 = true ∧
      q.bindKeyCom = bindingKeyCommitment P (epochBindingHandle P w.rev cPub.epoch) ∧
      fundIntent P st0 ChainKind.evm cPub.intentId cPub.rho cPub.chain cPub.asset cPub.epoch
        1000 1500 1250 q.refundDest (some (P.hash (stringToBytes "alice_refund_sig"))) =
        some stFunded ∧
      claimIntent (fun _ _ => true) stFunded cPub (stringToBytes "claim_proof") =
        some stClaimed ∧
      expireIntent stFunded cPub.intentId 1600 = some stExp ∧
      refundIntent P (fun _ _ _ => true) stExp cPub.intentId (stringToBytes "alice_refund_sig") =
        some stRefunded ∧
      stFunded.balances cPub.dest cPub.asset = 0 ∧
      stClaimed.balances cPub.dest cPub.asset = 1000 ∧
      (∃ e, stClaimed.intents cPub.intentId = some e ∧
        e.status = IntentStatus.claimed ∧ e.depositBalance = 250) ∧
      (∃ e, stExp.intents cPub.intentId = some e ∧ e.status = IntentStatus.expired) ∧
      stRefunded.balances (stringToBytes "alice_refund_addr") cPub.asset = 1000 ∧
      (∃ e, stRefunded.intents cPub.intentId = some e ∧
        e.status = IntentStatus.refunded ∧ e.depositBalance = 250) ∧
      crossChainDepositWrap cc0 ccPub.intentId ccPub.rho ccPub.srcChain ccPub.asset ccPub.epoch
        1000 1500 = some ccWrapped ∧
      crossChainClaimUnwrap (fun _ _ => true) ccWrapped ccPub (stringToBytes "cc_proof") =
        some ccClaimed ∧
      ccWrapped.wrappedSupply cPub.asset = 1000 ∧
      ccClaimed.wrappedSupply cPub.asset = 0 ∧
      ccClaimed.released (stringToBytes "solana") cPub.dest cPub.asset = 1000 ∧
      st0.usedNonces = [] ∧ cc0.usedNonces = [] :=
  hfipay_end_to_end_witness_aux
    (concreteEvmParams (stringToBytes "hfipay_factory_v1___")
      (stringToBytes "eip1167_minimal_proxy_code"))
    (length_evmCreate2Address _ _ _)

end Papers.arxiv_2603_26970
