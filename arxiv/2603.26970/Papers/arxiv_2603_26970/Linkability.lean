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

public import CslibFrontier.Crypto.Game
public import CslibFrontier.Crypto.Game.HiddenBit
public import CslibFrontier.Foundations.Data.BitString.Basic
public import Papers.arxiv_2603_26970.Defs
public import Papers.arxiv_2603_26970.PrivacyG1
public import Papers.arxiv_2603_26970.PrivacyG2
import CslibFrontier.Crypto.Negligible.Basic
import CslibFrontier.Probability.PMF.Bind
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-!
# Post-Claim Leakage, Cross-Sender Linkability, Relay Compromise, and Privacy Witnesses

Formalizes Proposition 5.3 (Post-Claim Leakage Bound, `main.tex:794-798`), Proposition 5.4
(Cross-Sender Linkability in Verified-Quote Mode, `main.tex:800-805`), Section 5.4 (Relay
Compromise and Non-Custodiality, `main.tex:808-838`), and an unconditional non-degenerate
intended-domain witness for the G1, G2, and tag-linkability bounds of `arXiv:2603.26970`.

## Main definitions

* `Papers.arxiv_2603_26970.tagCollisionProb`, `tagLinkabilityGame`, `tagLinkabilityAdvantage`:
  exact linkability game and collision probability for any deterministically reused observable tag.
* `Papers.arxiv_2603_26970.PostClaimHiddenObserver`, `postClaimToPreClaimObserver`: post-claim
  linkability reduction when $\IDcom_B$ is hidden and destinations are freshly sampled.
* `Papers.arxiv_2603_26970.relayCompromiseG1Game`: retrospective deanonymization game after
  leaking a retained epoch handle $u_{B,e}$.

## Main results

* `Papers.arxiv_2603_26970.tagLinkabilityAdvantage_eq`: exact advantage `(1 - pCol) / 2` for the
  $O(1)$ equality distinguisher on any reused tag.
* `Papers.arxiv_2603_26970.post_claim_exposed_idcom_advantage`,
  `post_claim_reused_dest_advantage`, `post_claim_hidden_idcom_fresh_dest_reduces_to_g2`:
  Proposition 5.3 (`main.tex:794-798`).
* `Papers.arxiv_2603_26970.verified_quote_same_epoch_key_eq`,
  `colluding_senders_same_epoch_advantage`, `verified_quote_onchain_view_invariant`,
  `different_epoch_quote_unlinkable`: Proposition 5.4 (`main.tex:800-805`).
* `Papers.arxiv_2603_26970.relay_compromise_epoch_deanonymization`,
  `relay_compromise_purged_epoch_preserved`, `relay_compromise_requires_root_preimage`:
  Section 5.4 (`main.tex:808-838`).
* `Papers.arxiv_2603_26970.g1_g2_nondegenerate_witness`: unconditional non-degenerate
  intended-domain witness for the privacy games and separation counterexample.
-/

public section

namespace Papers.arxiv_2603_26970

open Cslib Cslib.Crypto Cslib.Probability
open scoped NNReal ENNReal

/-! ### Reusable Tag-Equality Linkability Lemma -/

/-- Collision probability $\Pr_{x,y \leftarrow \mu}[\mathsf{tag}(x) = \mathsf{tag}(y)]$ of an
observable tag under independent draws from `dist`. -/
noncomputable def tagCollisionProb {α Tag : Type} [DecidableEq Tag]
    (dist : PMF α) (tag : α → Tag) : ℝ≥0 :=
  Game.succProbability
    (dist.bind fun x => dist.map fun y => decide (tag x = tag y))

/-- Bit-guessing linkability game for an $O(1)$ equality distinguisher observing `(tag x, tag y)`:
when `b = false` both sessions come from the same `x ← dist` (`tag x = tag x`); when `b = true`
the two sessions draw independent `x, y ← dist`. -/
noncomputable def tagLinkabilityGame {α Tag : Type} [DecidableEq Tag]
    (dist : PMF α) (tag : α → Tag) : Game :=
  (PMF.uniformOfFintype Bool).bind fun b =>
    (if b then
      dist.bind fun x => dist.map fun y => !decide (tag x = tag y)
    else
      dist.map fun x => !decide (tag x = tag x)).map (· == b)

/-- Guessing advantage of the $O(1)$ equality distinguisher in `tagLinkabilityGame`. -/
noncomputable def tagLinkabilityAdvantage {α Tag : Type} [DecidableEq Tag]
    (dist : PMF α) (tag : α → Tag) : ℝ≥0 :=
  Game.guessingAdvantage (tagLinkabilityGame dist tag)

/-- Exact linkability advantage formula: whenever an observable tag is reused across same-recipient
sessions (`b = 0`) and drawn independently for different recipients (`b = 1`), the $O(1)$ equality
distinguisher achieves exact advantage `(1 - tagCollisionProb dist tag) / 2`. -/
theorem tagLinkabilityAdvantage_eq {α Tag : Type} [DecidableEq Tag]
    (dist : PMF α) (tag : α → Tag) :
    (tagLinkabilityAdvantage dist tag : ℝ) =
      (1 - (tagCollisionProb dist tag : ℝ)) / 2 := by
  have hSame : (dist.map fun x => !decide (tag x = tag x)) = PMF.pure false := by
    have hfun : (fun x => !decide (tag x = tag x)) = Function.const α false := by
      funext x
      simp [Function.const]
    rw [hfun, PMF.map_const]
  have hDiffMap :
      (dist.bind fun x => dist.map fun y => !decide (tag x = tag y)) =
      (dist.bind fun x => dist.map fun y => decide (tag x = tag y)).map Bool.not := by
    rw [PMF.map_bind]
    refine congrArg _ (funext fun x => ?_)
    rw [PMF.map_comp]
    rfl
  have h2 := Game.advantage_eq_two_mul_guessingAdvantage_uniform_bool_beq
    (fun b : Bool => if b then
      dist.bind fun x => dist.map fun y => !decide (tag x = tag y)
    else
      dist.map fun x => !decide (tag x = tag x))
  have h2' :
      Game.advantage
        (PMF.pure false)
        ((dist.bind fun x => dist.map fun y => decide (tag x = tag y)).map Bool.not) =
      2 * tagLinkabilityAdvantage dist tag := by
    change Game.advantage
      (dist.map fun x => !decide (tag x = tag x))
      (dist.bind fun x => dist.map fun y => !decide (tag x = tag y)) =
      2 * tagLinkabilityAdvantage dist tag at h2
    rw [hSame, hDiffMap] at h2
    exact h2
  have hcoe := congrArg (fun r : ℝ≥0 => (r : ℝ)) h2'
  rw [Game.coe_advantage, Game.succProbability_not, Game.failProbability_eq] at hcoe
  have h0 : (Game.succProbability (PMF.pure false) : ℝ) = 0 := by
    simp [Game.succProbability]
  have hle : tagCollisionProb dist tag ≤ 1 := Game.succProbability_le_one _
  have hsub : ((((1 : ℝ≥0) - tagCollisionProb dist tag) : ℝ≥0) : ℝ) =
      1 - (tagCollisionProb dist tag : ℝ) := by
    rw [NNReal.coe_sub hle, NNReal.coe_one]
  rw [h0] at hcoe
  change |0 - ((((1 : ℝ≥0) - tagCollisionProb dist tag) : ℝ≥0) : ℝ)| =
    (2 : ℝ) * (tagLinkabilityAdvantage dist tag : ℝ) at hcoe
  rw [hsub, zero_sub, abs_neg,
    abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle))] at hcoe
  linarith

/-- For a uniform tag distribution over a finite type `Tag`, the collision probability is exactly
`1 / Fintype.card Tag`. -/
theorem tagCollisionProb_uniform_id {Tag : Type} [Fintype Tag] [Nonempty Tag] [DecidableEq Tag] :
    tagCollisionProb (PMF.uniformOfFintype Tag) id = (1 : ℝ≥0) / (Fintype.card Tag : ℝ≥0) := by
  unfold tagCollisionProb
  have hrow : ∀ x : Tag,
      ((PMF.uniformOfFintype Tag).map fun y => decide (x = y)) true =
        (Fintype.card Tag : ℝ≥0∞)⁻¹ := by
    intro x
    rw [PMF.map_apply]
    trans (∑' y : Tag, if y = x then (PMF.uniformOfFintype Tag) y else 0)
    · refine tsum_congr fun y => ?_
      by_cases h : y = x
      · subst h
        simp
      · simp [h, Ne.symm h]
    · rw [tsum_ite_eq, PMF.uniformOfFintype_apply]
  have hbind :
      ((PMF.uniformOfFintype Tag).bind fun x =>
        (PMF.uniformOfFintype Tag).map fun y => decide (x = y)) true =
      (Fintype.card Tag : ℝ≥0∞)⁻¹ := by
    rw [PMF.bind_apply]
    simp_rw [hrow]
    rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
  unfold Game.succProbability
  dsimp only [id]
  rw [hbind]
  have hpos : (Fintype.card Tag : ℝ≥0) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply NNReal.coe_injective
  rw [ENNReal.toNNReal_inv, ENNReal.toNNReal_natCast, NNReal.coe_inv, NNReal.coe_natCast,
    NNReal.coe_div, NNReal.coe_one, NNReal.coe_natCast, one_div]

/-- For a uniform `κ`-bit tag (`BitString κ`), the equality distinguisher achieves exact advantage
`(1 - 1 / 2^κ) / 2` (at least `1 / 4` for every `κ ≥ 1`, hence non-negligible). -/
theorem tagLinkabilityAdvantage_uniform_bitString (kap : ℕ) :
    (tagLinkabilityAdvantage (PMF.uniformOfFintype (BitString kap)) id : ℝ) =
      (1 - (1 : ℝ) / (2 : ℝ) ^ kap) / 2 := by
  rw [tagLinkabilityAdvantage_eq, tagCollisionProb_uniform_id]
  have hcard : Fintype.card (BitString kap) = 2 ^ kap := by simp [BitString]
  rw [hcard]
  push_cast
  rfl

/-! ### Proposition 5.3: Post-Claim Leakage Bound (`main.tex:794-798`) -/

/-- Proposition 5.3, Part 1 (`main.tex:794-798`): if the verifier interface exposes the recipient's
identity commitment $\IDcom_B$ on-chain, then claims by the same recipient share $\IDcom_B$ and
are immediately linkable with exact advantage `(1 - tagCollisionProb recDist idComOf) / 2`. -/
theorem post_claim_exposed_idcom_advantage {Recipient : Type}
    (recDist : PMF Recipient) (idComOf : Recipient → List Byte) :
    (tagLinkabilityAdvantage recDist idComOf : ℝ) =
      (1 - (tagCollisionProb recDist idComOf : ℝ)) / 2 :=
  tagLinkabilityAdvantage_eq recDist idComOf

/-- Proposition 5.3, Part 1b (`main.tex:795-796`): when `BitString (κ n)` identity commitments are
exposed uniformly across recipients with `1 ≤ κ n`, post-claim linkability advantage is at least
`1 / 4` and therefore **not** `Cslib.Crypto.Negligible`. -/
theorem post_claim_exposed_idcom_not_negligible (kap : ℕ → ℕ) (hpos : ∀ n, 1 ≤ kap n) :
    ¬ Negligible fun n =>
      tagLinkabilityAdvantage (PMF.uniformOfFintype (BitString (kap n))) id := by
  intro hNeg
  have hge : ∀ n, (1 / 4 : ℝ≥0) ≤
      tagLinkabilityAdvantage (PMF.uniformOfFintype (BitString (kap n))) id := by
    intro n
    have hval := tagLinkabilityAdvantage_uniform_bitString (kap n)
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (kap n) := by
      have h1 : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ (kap n) := pow_le_pow_right₀ (by norm_num) (hpos n)
      simpa using h1
    have hdiv : (1 : ℝ) / (2 : ℝ) ^ (kap n) ≤ 1 / 2 := by
      exact one_div_le_one_div_of_le (by norm_num) h2
    have hreal : (1 / 4 : ℝ) ≤
        (tagLinkabilityAdvantage (PMF.uniformOfFintype (BitString (kap n))) id : ℝ) := by
      rw [hval]
      linarith
    exact_mod_cast hreal
  exact not_negligible_const (c := (1 / 4 : ℝ≥0)) (by norm_num)
    (negligible_of_le hNeg hge)

/-- Proposition 5.3, Part 2 (`main.tex:795`): reusing the same public destination address $\beta$
across claims leaks common control with exact advantage `(1 - tagCollisionProb recDist destOf) /
2`. -/
theorem post_claim_reused_dest_advantage {Recipient : Type}
    (recDist : PMF Recipient) (destOf : Recipient → List Byte) :
    (tagLinkabilityAdvantage recDist destOf : ℝ) =
      (1 - (tagCollisionProb recDist destOf : ℝ)) / 2 :=
  tagLinkabilityAdvantage_eq recDist destOf

/-- Type of a post-claim observer when $\IDcom_B$ is hidden behind the verifier interface
(`exposedIdCom = none`) and fresh destination addresses `(β₁, β₂)` are generated independently of
the recipient identity (`main.tex:797`). -/
abbrev PostClaimHiddenObserver (IntentId Digest Dest : Type) :=
  IntentId → List Byte → Digest → PublicMetadata → Dest →
  IntentId → List Byte → Digest → PublicMetadata → Dest →
  ProbComp Bool

/-- Reduce any post-claim observer (seeing hidden-`idCom` claims with fresh independent destinations
`β₁, β₂ ← destDist`) to a pre-claim `G2Observer` that locally samples `β₁, β₂`. -/
noncomputable def postClaimToPreClaimObserver {IntentId Digest Dest : Type}
    [Fintype Dest] [Nonempty Dest]
    (postObs : PostClaimHiddenObserver IntentId Digest Dest) :
    G2Observer IntentId Digest :=
  fun id₁ a₁ r₁ m₁ id₂ a₂ r₂ m₂ => do
    let d₁ ← ProbComp.uniform Dest
    let d₂ ← ProbComp.uniform Dest
    postObs id₁ a₁ r₁ m₁ d₁ id₂ a₂ r₂ m₂ d₂

/-- Proposition 5.3, Part 3 (mitigation upper bound, `main.tex:797`): when the verifier hides
$\IDcom_B$ and each claim uses a fresh destination sampled independently from `Dest`, the
post-claim linkability advantage equals the pre-claim `g2Advantage` of
`postClaimToPreClaimObserver postObs` (and therefore inherits the negligible G2 bounds). -/
theorem post_claim_hidden_idcom_fresh_dest_reduces_to_g2 {Handle IntentId Digest Dest : Type}
    [Fintype Dest] [Nonempty Dest]
    (bindFn : Handle → IntentId → Digest)
    (deriveAddr : List Byte → IntentId → List Byte)
    (handleDist : PMF Handle)
    (intentIdDist : PMF IntentId)
    (m₁ m₂ : PublicMetadata)
    (postObs : PostClaimHiddenObserver IntentId Digest Dest) :
    Game.guessingAdvantage
      ((PMF.uniformOfFintype Bool).bind fun b =>
        (if b then
          handleDist.bind fun u₁ =>
            handleDist.bind fun u₂ =>
              intentIdDist.bind fun id₁ =>
                intentIdDist.bind fun id₂ =>
                  (PMF.uniformOfFintype Dest).bind fun d₁ =>
                    (PMF.uniformOfFintype Dest).bind fun d₂ =>
                      ProbComp.eval (postObs id₁ (deriveAddr m₁.chain id₁) (bindFn u₁ id₁) m₁ d₁
                        id₂ (deriveAddr m₂.chain id₂) (bindFn u₂ id₂) m₂ d₂)
        else
          handleDist.bind fun u =>
            intentIdDist.bind fun id₁ =>
              intentIdDist.bind fun id₂ =>
                (PMF.uniformOfFintype Dest).bind fun d₁ =>
                  (PMF.uniformOfFintype Dest).bind fun d₂ =>
                    ProbComp.eval (postObs id₁ (deriveAddr m₁.chain id₁) (bindFn u id₁) m₁ d₁
                      id₂ (deriveAddr m₂.chain id₂) (bindFn u id₂) m₂ d₂)).map (· == b)) =
    g2Advantage bindFn deriveAddr handleDist intentIdDist m₁ m₂
      (postClaimToPreClaimObserver postObs) := by
  unfold postClaimToPreClaimObserver
  exact g2Advantage_with_fresh_aux bindFn deriveAddr handleDist intentIdDist m₁ m₂ postObs

/-! ### Proposition 5.4: Cross-Sender Linkability in Verified-Quote Mode (`main.tex:800-805`) -/

/-- Proposition 5.4, Part 1 (`main.tex:801`): any two valid quotes issued in the verified-quote
deployment for the same recipient `B` within the same binding epoch `e` (witnessing the same
epoch-scoped handle $u_{B,e}$) carry identical off-chain binding-key commitments $K_{B,e}$. -/
theorem verified_quote_same_epoch_key_eq (P : ProtocolParams)
    (rev epoch : List Byte) (q₁ q₂ : QuoteTuple)
    (hQ₁ : QuoteRelation P q₁.toPublicInput (epochBindingHandle P rev epoch))
    (hQ₂ : QuoteRelation P q₂.toPublicInput (epochBindingHandle P rev epoch)) :
    q₁.bindKeyCom = q₂.bindKeyCom ∧
      q₁.bindKeyCom = bindingKeyCommitment P (epochBindingHandle P rev epoch) := by
  rw [quoteRelation_iff] at hQ₁ hQ₂
  have h1 : q₁.bindKeyCom = bindingKeyCommitment P (epochBindingHandle P rev epoch) := hQ₁.1
  have h2 : q₂.bindKeyCom = bindingKeyCommitment P (epochBindingHandle P rev epoch) := hQ₂.1
  exact ⟨h1.trans h2.symm, h1⟩

/-- Proposition 5.4, Part 2 (`main.tex:802`): colluding senders who receive quotes for a recipient
within the same binding epoch and compare their off-chain binding-key commitments $K_{B,e}$
distinguish same-recipient from independent-recipient quotes before claim with exact advantage
`(1 - tagCollisionProb handleDist (bindingKeyCommitment P)) / 2`. -/
theorem colluding_senders_same_epoch_advantage (P : ProtocolParams)
    (handleDist : PMF (List Byte)) :
    (tagLinkabilityAdvantage handleDist (bindingKeyCommitment P) : ℝ) =
      (1 - (tagCollisionProb handleDist (bindingKeyCommitment P) : ℝ)) / 2 :=
  tagLinkabilityAdvantage_eq handleDist (bindingKeyCommitment P)

/-- Proposition 5.4, Part 3 (`main.tex:803`): on-chain observer invariance. Two quote tuples
sharing `(intentId, depositAddr, rho, chain, asset, amount, epoch)` produce identical
`PreClaimIntentView` projections regardless of their off-chain verified-quote fields
`(bindKeyCom, bindHorizon, attestation, quoteProof, quoteExpiry)`, because $K_{B,e}$ is never
committed on-chain. -/
theorem verified_quote_onchain_view_invariant (q₁ q₂ : QuoteTuple)
    (timestamp : ℕ) (status : IntentStatus)
    (hId : q₁.intentId = q₂.intentId)
    (hAddr : q₁.depositAddr = q₂.depositAddr)
    (hRho : q₁.rho = q₂.rho)
    (hChain : q₁.chain = q₂.chain)
    (hAsset : q₁.asset = q₂.asset)
    (hAmt : q₁.amount = q₂.amount)
    (hEpoch : q₁.epoch = q₂.epoch) :
    q₁.toPreClaimView timestamp status = q₂.toPreClaimView timestamp status := by
  apply PreClaimIntentView.ext
  · exact hId
  · exact hAddr
  · exact hRho
  · apply PublicMetadata.ext
    · exact hChain
    · exact hAsset
    · exact hAmt
    · exact hEpoch
    · rfl
    · rfl

/-- Proposition 5.4, Part 4 (`main.tex:804`): across distinct epochs whose handles are rotated
independently from `handleDist`, the colluding-sender binding-key comparison has exact advantage
`0`, formalizing why shorter binding epochs reduce the cross-sender collusion window. -/
theorem different_epoch_quote_unlinkable {Handle Key : Type} [DecidableEq Key]
    (handleDist : PMF Handle) (keyOf : Handle → Key) :
    Game.guessingAdvantage
      ((PMF.uniformOfFintype Bool).bind fun b =>
        (handleDist.bind fun u₁ => handleDist.map fun u₂ => !decide (keyOf u₁ = keyOf u₂)).map
          (· == b)) = 0 := by
  have h2 := Game.advantage_eq_two_mul_guessingAdvantage_uniform_bool_beq
    (fun _ : Bool =>
      handleDist.bind fun u₁ => handleDist.map fun u₂ => !decide (keyOf u₁ = keyOf u₂))
  rw [Game.advantage_self] at h2
  exact (mul_eq_zero.mp h2.symm).resolve_left (by norm_num)

/-! ### Section 5.4: Relay Compromise and Non-Custodiality (`main.tex:808-838`) -/

/-- Retrospective deanonymization game after compromising a retained epoch handle $u_{B,e}$
(`main.tex:816-821`): given leaked handle $u_0$, the adversary tests
`!decide (bindFn u_0 id = rho)` against public intent `(id, rho)`. -/
noncomputable def relayCompromiseG1Game {Handle IntentId Digest : Type} [DecidableEq Digest]
    (bindFn : Handle → IntentId → Digest)
    (uTarget : Handle) (compHandleDist : PMF Handle) (intentIdDist : PMF IntentId) : Game :=
  (PMF.uniformOfFintype Bool).bind fun b =>
    (if b then
      compHandleDist.bind fun u' =>
        intentIdDist.map fun id => !decide (bindFn uTarget id = bindFn u' id)
    else
      intentIdDist.map fun id => !decide (bindFn uTarget id = bindFn uTarget id)).map (· == b)

/-- Section 5.4 (`main.tex:816-821`): compromising a retained epoch handle $u_{B,e}$ lets an
adversary retrospectively deanonymize every public intent in that epoch with exact advantage
`(1 - p_col) / 2`, where `p_col` is the probability that an independent comparison handle collides
with `bindFn uTarget id`. -/
theorem relay_compromise_epoch_deanonymization {Handle IntentId Digest : Type}
    [DecidableEq Digest]
    (bindFn : Handle → IntentId → Digest)
    (uTarget : Handle) (compHandleDist : PMF Handle) (intentIdDist : PMF IntentId) :
    (Game.guessingAdvantage
        (relayCompromiseG1Game bindFn uTarget compHandleDist intentIdDist) : ℝ) =
      (1 - (Game.succProbability
        (compHandleDist.bind fun u' =>
          intentIdDist.map fun id => decide (bindFn uTarget id = bindFn u' id)) : ℝ)) / 2 := by
  have hSame :
      (intentIdDist.map fun id => !decide (bindFn uTarget id = bindFn uTarget id)) =
        PMF.pure false := by
    have hfun : (fun id => !decide (bindFn uTarget id = bindFn uTarget id)) =
        Function.const IntentId false := by
      funext id
      simp [Function.const]
    rw [hfun, PMF.map_const]
  have hDiffMap :
      (compHandleDist.bind fun u' =>
        intentIdDist.map fun id => !decide (bindFn uTarget id = bindFn u' id)) =
      (compHandleDist.bind fun u' =>
        intentIdDist.map fun id => decide (bindFn uTarget id = bindFn u' id)).map Bool.not := by
    rw [PMF.map_bind]
    refine congrArg _ (funext fun u' => ?_)
    rw [PMF.map_comp]
    rfl
  have h2 := Game.advantage_eq_two_mul_guessingAdvantage_uniform_bool_beq
    (fun b : Bool => if b then
      compHandleDist.bind fun u' =>
        intentIdDist.map fun id => !decide (bindFn uTarget id = bindFn u' id)
    else
      intentIdDist.map fun id => !decide (bindFn uTarget id = bindFn uTarget id))
  have h2' :
      Game.advantage
        (PMF.pure false)
        ((compHandleDist.bind fun u' =>
          intentIdDist.map fun id => decide (bindFn uTarget id = bindFn u' id)).map Bool.not) =
      2 * Game.guessingAdvantage
        (relayCompromiseG1Game bindFn uTarget compHandleDist intentIdDist) := by
    change Game.advantage
      (intentIdDist.map fun id => !decide (bindFn uTarget id = bindFn uTarget id))
      (compHandleDist.bind fun u' =>
        intentIdDist.map fun id => !decide (bindFn uTarget id = bindFn u' id)) =
      2 * Game.guessingAdvantage
        (relayCompromiseG1Game bindFn uTarget compHandleDist intentIdDist) at h2
    rw [hSame, hDiffMap] at h2
    exact h2
  have hcoe := congrArg (fun r : ℝ≥0 => (r : ℝ)) h2'
  rw [Game.coe_advantage, Game.succProbability_not, Game.failProbability_eq] at hcoe
  have h0 : (Game.succProbability (PMF.pure false) : ℝ) = 0 := by
    simp [Game.succProbability]
  have hle : Game.succProbability
      (compHandleDist.bind fun u' =>
        intentIdDist.map fun id => decide (bindFn uTarget id = bindFn u' id)) ≤ 1 :=
    Game.succProbability_le_one _
  have hsub :
      ((((1 : ℝ≥0) - Game.succProbability
        (compHandleDist.bind fun u' =>
          intentIdDist.map fun id => decide (bindFn uTarget id = bindFn u' id))) : ℝ≥0) : ℝ) =
      1 - (Game.succProbability
        (compHandleDist.bind fun u' =>
          intentIdDist.map fun id => decide (bindFn uTarget id = bindFn u' id)) : ℝ) := by
    rw [NNReal.coe_sub hle, NNReal.coe_one]
  rw [h0] at hcoe
  change |0 - ((((1 : ℝ≥0) - Game.succProbability
      (compHandleDist.bind fun u' =>
        intentIdDist.map fun id => decide (bindFn uTarget id = bindFn u' id))) : ℝ≥0) : ℝ)| =
    (2 : ℝ) * (Game.guessingAdvantage
      (relayCompromiseG1Game bindFn uTarget compHandleDist intentIdDist) : ℝ) at hcoe
  rw [hsub, zero_sub, abs_neg,
    abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hle))] at hcoe
  linarith

/-- Section 5.4 (`main.tex:830`): leaking a compromised handle from an older epoch `e₁` yields zero
enumeration advantage on an independent rotated/purged epoch `e₂` whose hidden handle is drawn
from `handleDist` independently of the leaked value. -/
theorem relay_compromise_purged_epoch_preserved {Handle IntentId Digest : Type}
    (bindFn : Handle → IntentId → Digest)
    (deriveAddr : List Byte → IntentId → List Byte)
    (handleDist : PMF Handle)
    (intentIdDist : PMF IntentId)
    (leakedOldHandle : Handle)
    (targetEmail : List Byte)
    (metadata : PublicMetadata)
    (obs : Handle → List Byte → IntentId → List Byte → Digest → PublicMetadata → ProbComp Bool) :
    g1Advantage bindFn deriveAddr handleDist handleDist intentIdDist targetEmail metadata
      (obs leakedOldHandle) = 0 :=
  g1Advantage_eq_zero_of_same_handleDist bindFn deriveAddr handleDist intentIdDist
    targetEmail metadata (obs leakedOldHandle)

/-- Section 5.4 non-custodiality (`main.tex:825, 964`): any valid `ClaimWitness` satisfying
`ClaimRelation` for a registered intent must supply a deterministic identity root `w.rev` that
simultaneously opens both $\IDcom_B$ and $u_{B,e}$ (neither of which reveals $\mathsf{REV}_B$ in
the relay's directory). -/
theorem relay_compromise_requires_root_preimage (P : ProtocolParams)
    (zkAceAuth : List Byte → List Byte → List Byte → Prop)
    (pub : ClaimPublicInput) (w : ClaimWitness)
    (hClaim : ClaimRelation P zkAceAuth pub w) :
    identityCommitment P ⟨w.rev, w.salt⟩ = pub.idCom ∧
      epochBindingHandle P w.rev pub.epoch = w.handle ∧
      blindedBinding P w.handle pub.intentId = pub.rho := by
  rw [claimRelation_iff] at hClaim
  exact ⟨hClaim.1.symm, hClaim.2.1.symm, hClaim.2.2.1.symm⟩

/-! ### Mandatory Unconditional Non-Degenerate Privacy Witness -/

/-- Unconditional non-degenerate witness for the G1/G2 privacy bounds and the `bitLeakBind`
separation counterexample on a concrete 8-bit (`256`-element) domain (`docs/CHECKLIST.md`). -/
theorem g1_g2_nondegenerate_witness :
    ∃ (m₁ m₂ : PublicMetadata)
      (deriveAddr : List Byte → BitString 8 → List Byte)
      (bindFn : BitString 8 → BitString 8 → BitString 8)
      (obsG1 : List Byte → BitString 8 → List Byte → BitString 8 → PublicMetadata → ProbComp Bool),
      g1Advantage bindFn deriveAddr (PMF.uniformOfFintype (BitString 8))
        (PMF.uniformOfFintype (BitString 8)) (PMF.uniformOfFintype (BitString 8))
        (stringToBytes "alice@example.com") m₁ obsG1 = 0 ∧
      g2Advantage (bitLeakBind (fun u _ => fun i => u i.succ)) deriveAddr
        (PMF.uniformOfFintype (BitString 8)) (PMF.uniformOfFintype (BitString 8))
        m₁ m₂ firstBitG2Observer = 1 / 4 ∧
      (tagLinkabilityAdvantage (PMF.uniformOfFintype (BitString 8)) id : ℝ) =
        (1 - (1 : ℝ) / 256) / 2 := by
  let m₁ : PublicMetadata :=
    ⟨stringToBytes "eip155:1", stringToBytes "USDC", 1000, stringToBytes "2026-W13",
     1711500000, IntentStatus.funded⟩
  let m₂ : PublicMetadata :=
    ⟨stringToBytes "eip155:1", stringToBytes "USDC", 2500, stringToBytes "2026-W13",
     1711500300, IntentStatus.funded⟩
  let deriveAddr : List Byte → BitString 8 → List Byte :=
    fun c id => c ++ [⟨(List.ofFn id).length, by simp⟩]
  let bindFn : BitString 8 → BitString 8 → BitString 8 :=
    fun u id i => xor (u i) (id i)
  let obsG1 : List Byte → BitString 8 → List Byte → BitString 8 → PublicMetadata → ProbComp Bool :=
    fun _ _ _ rho _ => pure (rho 0)
  refine ⟨m₁, m₂, deriveAddr, bindFn, obsG1,
    g1Advantage_eq_zero_of_same_handleDist _ _ _ _ _ _ _,
    bitLeakBind_g2Advantage_eq_quarter (k := 7) (fun u _ i => u i.succ) deriveAddr
      (PMF.uniformOfFintype (BitString 8)) m₁ m₂, ?_⟩
  rw [tagLinkabilityAdvantage_uniform_bitString 8]
  norm_num

end Papers.arxiv_2603_26970
