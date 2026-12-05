module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pragyaan Gaur, "How long is a game of Uno?
   A counting law for large hands and the Wild Draw Four hoard", arXiv:2610.14076 (v1),
   https://arxiv.org/abs/2610.14076v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2610_14076.Rules
import Mathlib.Basic.Real.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Notation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The Counting Law for Large Hands and the Wild Draw Four Hoard

Formalizes Sections 5.1 and 5.2 (`\label{sec:law}`, and `\label{prop:hoard}`)
of Pragyaan Gaur,
*How long is a game of Uno? A counting law for large hands and the Wild Draw Four hoard*
(`arXiv:2610.14076v1`), under standard Lean axioms.

## Main declarations

- `infiniteDeckMeasure`: the normalized empirical probability measure on `Card` induced by the
  108-card standard Uno deck.
- `infiniteDeckMeasure_drawTwo`, `infiniteDeckMeasure_wildDrawFour`,
  `infiniteDeckMeasure_nonWildDrawFour`: exact deck probabilities `8/108`, `4/108`, and `104/108`.
- `countCards`, `integrable_countCards`, `wald_stopped_count_expectation`: Wald's identity for
  stopped i.i.d. card counts.
- `counting_law_penalty`, `counting_law_turns`: when every turn is a play and every card held is
  played, the expected number of penalty cards is `(8/19) * N * M` and the expected round length
  is `(27/19) * N * M`.
- `wildDrawFour_hoard_penalty`, `wildDrawFour_hoard_played`, `wildDrawFour_hoard_size`: under the
  official Wild Draw Four restriction, before non-Wild-Draw-Four cards run out, a player draws
  `(4/23) * M` penalty cards, plays `(26/23) * M` cards, and hoards `(1/23) * M` Wild Draw Fours
  in expectation.

## Source correspondence

- `uno.tex`, Section 5.1 (`\label{thm:law}`, lines 109–123).
- `uno.tex`, Section 5.2 (`\label{prop:hoard}`, lines 141–151).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2610_14076

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

public section

/-- Discrete measurable space structure on Uno cards. -/
instance instMeasurableSpaceCard : MeasurableSpace Card := ⊤

/-- Discrete measurable space instance for `Card`. -/
instance instDiscreteMeasurableSpaceCard : DiscreteMeasurableSpace Card :=
  ⟨fun _ ↦ trivial⟩

/-- The infinite-deck probability measure on `Card`: the normalized empirical distribution of the
108-card standard Uno deck, assigning mass `standardDeck.count c / 108` to each card `c`. -/
noncomputable def infiniteDeckMeasure : Measure Card :=
  ∑ c : Card, ((standardDeck.count c : ℝ≥0∞) / 108) • Measure.dirac c

private lemma sum_count_mul_ite (m : Multiset Card) (p : Card → Prop) [DecidablePred p] :
    ∑ c : Card, m.count c * (if p c then 1 else 0) = m.countP p := by
  rw [Multiset.countP_eq_card_filter, ← Multiset.toFinset_sum_count_eq (m.filter p)]
  rw [Finset.sum_subset (Finset.subset_univ (m.filter p).toFinset) (fun c _ hc ↦ by
    simp only [Multiset.mem_toFinset] at hc
    exact Multiset.count_eq_zero.mpr hc)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [Multiset.count_filter]
  split_ifs <;> simp

private lemma sum_standardDeck_count : ∑ c : Card, standardDeck.count c = 108 := by
  have h := sum_count_mul_ite standardDeck (fun _ ↦ True)
  simp only [↓reduceIte, mul_one, Multiset.countP_true, standardDeck_card] at h
  exact h

private lemma measure_finset_sum_apply {α ι : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ i ∈ s, μ i) A = ∑ i ∈ s, μ i A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, add_apply, ih]

/-- The infinite-deck distribution on `Card` is a probability measure. -/
instance instIsProbabilityMeasureInfiniteDeck : IsProbabilityMeasure infiniteDeckMeasure where
  measure_univ := by
    simp only [infiniteDeckMeasure, measure_finset_sum_apply, smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply, mul_one,
      div_eq_mul_inv]
    rw [← Finset.sum_mul, ← Nat.cast_sum, sum_standardDeck_count, Nat.cast_ofNat]
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

/-- General evaluation of `infiniteDeckMeasure` on a Boolean card predicate `P`. -/
theorem infiniteDeckMeasure_setOf_bool (P : Card → Bool) :
    (infiniteDeckMeasure {c | P c = true}).toReal =
      (standardDeck.countP (fun c ↦ P c = true) : ℝ) / 108 := by
  have hmeas : MeasurableSet {c : Card | P c = true} := trivial
  simp only [infiniteDeckMeasure, measure_finset_sum_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hmeas, Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]
  have hterm : ∀ c ∈ (Finset.univ : Finset Card),
      ((standardDeck.count c : ℝ≥0∞) / 108) * (if P c = true then (1 : ℝ≥0∞) else 0) =
        ((standardDeck.count c * (if P c = true then 1 else 0) : ℕ) : ℝ≥0∞) * (108 : ℝ≥0∞)⁻¹ := by
    intro c _
    by_cases hPc : P c = true <;> simp [hPc, div_eq_mul_inv]
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← Nat.cast_sum,
    sum_count_mul_ite standardDeck (fun c ↦ P c = true),
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv]
  norm_num
  ring

/-- The fraction of Draw Two cards in the infinite deck is `8 / 108`. -/
@[simp] theorem infiniteDeckMeasure_drawTwo :
    (infiniteDeckMeasure {c | c.isDrawTwo = true}).toReal = 8 / 108 := by
  rw [infiniteDeckMeasure_setOf_bool Card.isDrawTwo, standardDeck_count_drawTwo]
  norm_num

/-- The fraction of Wild Draw Four cards in the infinite deck is `4 / 108`. -/
@[simp] theorem infiniteDeckMeasure_wildDrawFour :
    (infiniteDeckMeasure {c | c.isWildDrawFour = true}).toReal = 4 / 108 := by
  rw [infiniteDeckMeasure_setOf_bool Card.isWildDrawFour, standardDeck_count_wildDrawFour]
  norm_num

/-- The fraction of non-Wild-Draw-Four cards in the infinite deck is `104 / 108`. -/
@[simp] theorem infiniteDeckMeasure_nonWildDrawFour :
    (infiniteDeckMeasure {c | c.isWildDrawFour = false}).toReal = 104 / 108 := by
  have hset : {c : Card | c.isWildDrawFour = false} = {c : Card | (!c.isWildDrawFour) = true} := by
    ext c
    simp
  have hpart := Multiset.card_eq_countP_add_countP (p := fun c : Card ↦ c.isWildDrawFour = true)
    standardDeck
  rw [standardDeck_card, standardDeck_count_wildDrawFour] at hpart
  have hcnt : standardDeck.countP (fun c : Card ↦ (!c.isWildDrawFour) = true) = 104 := by
    have hcongr : standardDeck.countP (fun c : Card ↦ (!c.isWildDrawFour) = true) =
        standardDeck.countP (fun c : Card ↦ ¬ c.isWildDrawFour = true) :=
      Multiset.countP_congr rfl fun c _ ↦ by cases c.isWildDrawFour <;> simp
    omega
  rw [hset, infiniteDeckMeasure_setOf_bool (fun c ↦ !c.isWildDrawFour), hcnt]
  norm_num

/-- Number of cards among the first `H ω` cards `X 0 ω, ..., X (H ω - 1) ω` that satisfy the
Boolean predicate `P`. -/
def countCards {Ω : Type*} (P : Card → Bool) (X : ℕ → Ω → Card) (H : Ω → ℕ) (ω : Ω) : ℕ :=
  ((Finset.range (H ω)).filter (fun k ↦ P (X k ω) = true)).card

/-- Pointwise bound: the number of matching cards among the first `H ω` cards is at most `H ω`. -/
theorem countCards_le {Ω : Type*} (P : Card → Bool) (X : ℕ → Ω → Card) (H : Ω → ℕ) (ω : Ω) :
    countCards P X H ω ≤ H ω := by
  calc
    countCards P X H ω ≤ (Finset.range (H ω)).card := Finset.card_filter_le _ _
    _ = H ω := Finset.card_range (H ω)

private noncomputable def cardIndicator {Ω : Type*} (P : Card → Bool) (X : ℕ → Ω → Card)
    (k : ℕ) (ω : Ω) : ℝ :=
  if P (X k ω) = true then 1 else 0

private noncomputable def beforeStopIndicator {Ω : Type*} (H : Ω → ℕ) (k : ℕ) (ω : Ω) : ℝ :=
  {ω | k < H ω}.indicator (fun _ ↦ (1 : ℝ)) ω

private noncomputable def stoppedCardTerm {Ω : Type*} (P : Card → Bool) (X : ℕ → Ω → Card)
    (H : Ω → ℕ) (k : ℕ) (ω : Ω) : ℝ :=
  {ω | k < H ω}.indicator (cardIndicator P X k) ω

private lemma stoppedCardTerm_eq_mul {Ω : Type*} (P : Card → Bool) (X : ℕ → Ω → Card)
    (H : Ω → ℕ) (k : ℕ) :
    stoppedCardTerm P X H k = cardIndicator P X k * beforeStopIndicator H k := by
  funext ω
  simp only [stoppedCardTerm, beforeStopIndicator, Pi.mul_apply, Set.indicator]
  split_ifs <;> ring

private lemma tsum_beforeStopIndicator {Ω : Type*} (H : Ω → ℕ) (ω : Ω) :
    ∑' k : ℕ, beforeStopIndicator H k ω = (H ω : ℝ) := by
  have hsupp : Function.support (fun k : ℕ ↦ beforeStopIndicator H k ω) ⊆ Finset.range (H ω) := by
    intro k hk
    simp only [Function.mem_support, beforeStopIndicator, Set.indicator, Set.mem_ofPred_eq,
      ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hk
    exact Finset.mem_range.mpr hk
  rw [tsum_eq_sum (s := Finset.range (H ω)) (fun k hk ↦ by
    by_contra hne
    exact hk (hsupp hne))]
  have hterm : ∀ k ∈ Finset.range (H ω), beforeStopIndicator H k ω = 1 := by
    intro k hk
    simp [beforeStopIndicator, Finset.mem_range.mp hk]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]

private lemma tsum_stoppedCardTerm {Ω : Type*} (P : Card → Bool) (X : ℕ → Ω → Card)
    (H : Ω → ℕ) (ω : Ω) :
    ∑' k : ℕ, stoppedCardTerm P X H k ω = (countCards P X H ω : ℝ) := by
  have hsupp : Function.support (fun k : ℕ ↦ stoppedCardTerm P X H k ω) ⊆ Finset.range (H ω) := by
    intro k hk
    simp only [Function.mem_support, stoppedCardTerm, Set.indicator, Set.mem_ofPred_eq,
      ne_eq, ite_eq_right_iff] at hk
    by_contra hnot
    simp only [Finset.coe_range, Set.mem_Iio, not_lt] at hnot
    exact hk (fun hlt ↦ absurd hlt (not_lt.mpr hnot))
  rw [tsum_eq_sum (s := Finset.range (H ω)) (fun k hk ↦ by
    by_contra hne
    exact hk (hsupp hne))]
  have hterm : ∀ k ∈ Finset.range (H ω),
      stoppedCardTerm P X H k ω = (if P (X k ω) = true then 1 else 0) := by
    intro k hk
    simp [stoppedCardTerm, cardIndicator, Finset.mem_range.mp hk]
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole, countCards]

private lemma measurable_cardIndicator {Ω : Type*} [MeasurableSpace Ω] (P : Card → Bool)
    {X : ℕ → Ω → Card} (hX : ∀ k, Measurable (X k)) (k : ℕ) :
    Measurable (cardIndicator P X k) := by
  have hcomp : cardIndicator P X k = (fun c : Card ↦ if P c = true then (1 : ℝ) else 0) ∘ X k :=
    rfl
  rw [hcomp]
  exact (measurable_of_countable _).comp (hX k)

private lemma measurable_beforeStopIndicator {Ω : Type*} [MeasurableSpace Ω] {H : Ω → ℕ}
    (hH : Measurable H) (k : ℕ) :
    Measurable (beforeStopIndicator H k) := by
  have hset : MeasurableSet {ω : Ω | k < H ω} := hH measurableSet_Ioi
  exact measurable_const.indicator hset

private lemma measurable_stoppedCardTerm {Ω : Type*} [MeasurableSpace Ω] (P : Card → Bool)
    {X : ℕ → Ω → Card} (hX : ∀ k, Measurable (X k)) {H : Ω → ℕ} (hH : Measurable H) (k : ℕ) :
    Measurable (stoppedCardTerm P X H k) := by
  have hset : MeasurableSet {ω : Ω | k < H ω} := hH measurableSet_Ioi
  exact (measurable_cardIndicator P hX k).indicator hset

private lemma measurable_countCards {Ω : Type*} [MeasurableSpace Ω] (P : Card → Bool)
    {X : ℕ → Ω → Card} (hX : ∀ k, Measurable (X k)) {H : Ω → ℕ} (hH : Measurable H) :
    Measurable (countCards P X H) := by
  refine measurable_to_countable' fun n ↦ ?_
  have heq : countCards P X H ⁻¹' {n} =
      ⋃ m : ℕ, ({ω : Ω | H ω = m} ∩
        {ω : Ω | ((Finset.range m).filter (fun k ↦ P (X k ω) = true)).card = n}) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_ofPred_eq, countCards]
    constructor
    · intro h
      exact ⟨H ω, rfl, h⟩
    · rintro ⟨m, rfl, h⟩
      exact h
  rw [heq]
  refine MeasurableSet.iUnion fun m ↦ (hH (measurableSet_singleton m)).inter ?_
  have hfin : Measurable (fun ω : Ω ↦
      ((Finset.range m).filter (fun k ↦ P (X k ω) = true)).card) := by
    have hsum : (fun ω : Ω ↦ ((Finset.range m).filter (fun k ↦ P (X k ω) = true)).card) =
        fun ω ↦ ∑ k ∈ Finset.range m, if P (X k ω) = true then 1 else 0 := by
      funext ω
      simp [Finset.sum_boole]
    rw [hsum]
    refine Finset.measurable_sum _ fun k _ ↦ ?_
    exact (measurable_of_countable (fun c : Card ↦ if P c = true then (1 : ℕ) else 0)).comp (hX k)
  exact hfin (measurableSet_singleton n)

private lemma integral_cardIndicator {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (P : Card → Bool) {X : Ω → Card} (hX_meas : Measurable X)
    (hX_dist : Measure.map X μ = infiniteDeckMeasure) :
    ∫ ω, (if P (X ω) = true then (1 : ℝ) else 0) ∂μ =
      (infiniteDeckMeasure {c | P c = true}).toReal := by
  have hind : (fun ω ↦ if P (X ω) = true then (1 : ℝ) else 0) =
      {ω | P (X ω) = true}.indicator (fun _ ↦ (1 : ℝ)) := by
    funext ω
    simp [Set.indicator]
  have hmeas_c : MeasurableSet {c : Card | P c = true} := trivial
  have hmeas_set : MeasurableSet {ω : Ω | P (X ω) = true} := hX_meas hmeas_c
  have hset : {ω : Ω | P (X ω) = true} = X ⁻¹' {c | P c = true} := rfl
  rw [hind, integral_indicator_const (1 : ℝ) hmeas_set, smul_eq_mul, mul_one, hset,
    Measure.real_def, ← Measure.map_apply hX_meas hmeas_c, hX_dist]

private lemma tsum_enorm_beforeStopIndicator_ne_top {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {H : Ω → ℕ} (hH_meas : Measurable H) (hH_int : Integrable (fun ω ↦ (H ω : ℝ)) μ) :
    ∑' k : ℕ, ∫⁻ ω, ‖beforeStopIndicator H k ω‖ₑ ∂μ ≠ ∞ := by
  have hmeas : ∀ k : ℕ, Measurable (fun ω ↦ ‖beforeStopIndicator H k ω‖ₑ) := fun k ↦
    (measurable_beforeStopIndicator hH_meas k).eNorm
  rw [← lintegral_tsum (fun k ↦ (hmeas k).aemeasurable)]
  have hpt : (fun ω ↦ ∑' k : ℕ, ‖beforeStopIndicator H k ω‖ₑ) =
      fun ω ↦ ‖(H ω : ℝ)‖ₑ := by
    funext ω
    have hnonneg : ∀ k : ℕ, 0 ≤ beforeStopIndicator H k ω := fun k ↦ by
      simp only [beforeStopIndicator, Set.indicator]
      split_ifs <;> norm_num
    have hH_nonneg : (0 : ℝ) ≤ (H ω : ℝ) := Nat.cast_nonneg _
    simp only [Real.eNorm_eq_ofReal (hnonneg _), Real.eNorm_eq_ofReal hH_nonneg]
    rw [← ENNReal.ofReal_tsum_of_nonneg hnonneg, tsum_beforeStopIndicator]
    have hsupp : Function.support (fun k : ℕ ↦ beforeStopIndicator H k ω) ⊆ Finset.range (H ω) := by
      intro k hk
      simp only [Function.mem_support, beforeStopIndicator, Set.indicator, Set.mem_ofPred_eq,
        ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hk
      exact Finset.mem_range.mpr hk
    exact summable_of_ne_finset_zero fun k hk ↦ by
      by_contra hne
      exact hk (hsupp hne)
  rw [hpt]
  exact hH_int.2.ne

private lemma integral_tsum_beforeStopIndicator {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {H : Ω → ℕ} (hH_meas : Measurable H) (hH_int : Integrable (fun ω ↦ (H ω : ℝ)) μ) :
    ∑' k : ℕ, ∫ ω, beforeStopIndicator H k ω ∂μ = ∫ ω, (H ω : ℝ) ∂μ := by
  rw [← integral_tsum (fun k ↦ (measurable_beforeStopIndicator hH_meas k).aestronglyMeasurable)
    (tsum_enorm_beforeStopIndicator_ne_top hH_meas hH_int)]
  congr 1
  funext ω
  exact tsum_beforeStopIndicator H ω

/-- Integrability of the stopped card count `countCards P X H` whenever `H` is integrable and `X`
and `H` are measurable. -/
theorem integrable_countCards {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (P : Card → Bool) {X : ℕ → Ω → Card} (hX_meas : ∀ k, Measurable (X k))
    {H : Ω → ℕ} (hH_meas : Measurable H) (hH_int : Integrable (fun ω ↦ (H ω : ℝ)) μ) :
    Integrable (fun ω ↦ (countCards P X H ω : ℝ)) μ := by
  have hmeas : Measurable (fun ω ↦ (countCards P X H ω : ℝ)) :=
    measurable_from_top.comp (measurable_countCards P hX_meas hH_meas)
  refine hH_int.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.cast_le.mpr (countCards_le P X H ω)

/-- Wald's identity for stopped i.i.d. card counts: if each card `X k` has distribution
`infiniteDeckMeasure` and is independent of the pre-stopping indicator `{ω | k < H ω}`, then the
expected number of `P`-cards among the first `H` cards equals `ℙ(P) * 𝔼[H]`. -/
theorem wald_stopped_count_expectation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (P : Card → Bool) {X : ℕ → Ω → Card} (hX_meas : ∀ k, Measurable (X k))
    (hX_dist : ∀ k, Measure.map (X k) μ = infiniteDeckMeasure)
    {H : Ω → ℕ} (hH_meas : Measurable H) (hH_int : Integrable (fun ω ↦ (H ω : ℝ)) μ)
    (hIndep : ∀ k, IndepFun (X k) ({ω | k < H ω}.indicator (fun _ ↦ (1 : ℝ))) μ) :
    ∫ ω, (countCards P X H ω : ℝ) ∂μ =
      (infiniteDeckMeasure {c | P c = true}).toReal * ∫ ω, (H ω : ℝ) ∂μ := by
  have hfin_before := tsum_enorm_beforeStopIndicator_ne_top hH_meas hH_int
  have hfin_term : ∑' k : ℕ, ∫⁻ ω, ‖stoppedCardTerm P X H k ω‖ₑ ∂μ ≠ ∞ := by
    refine ne_top_of_le_ne_top hfin_before (tsum_le_tsum fun k ↦ ?_)
    refine lintegral_mono fun ω ↦ ?_
    have hnonneg1 : 0 ≤ stoppedCardTerm P X H k ω := by
      simp only [stoppedCardTerm, cardIndicator, Set.indicator]
      split_ifs <;> norm_num
    have hnonneg2 : 0 ≤ beforeStopIndicator H k ω := by
      simp only [beforeStopIndicator, Set.indicator]
      split_ifs <;> norm_num
    simp only [Real.eNorm_eq_ofReal hnonneg1, Real.eNorm_eq_ofReal hnonneg2]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [stoppedCardTerm, beforeStopIndicator, cardIndicator, Set.indicator]
    split_ifs <;> norm_num
  have hstep1 : ∫ ω, (countCards P X H ω : ℝ) ∂μ = ∑' k : ℕ, ∫ ω, stoppedCardTerm P X H k ω ∂μ := by
    have hfun : (fun ω ↦ (countCards P X H ω : ℝ)) =
        fun ω ↦ ∑' k : ℕ, stoppedCardTerm P X H k ω := by
      funext ω
      exact (tsum_stoppedCardTerm P X H ω).symm
    rw [hfun]
    exact integral_tsum
      (fun k ↦ (measurable_stoppedCardTerm P hX_meas hH_meas k).aestronglyMeasurable) hfin_term
  have hstep2 : ∀ k : ℕ, ∫ ω, stoppedCardTerm P X H k ω ∂μ =
      (infiniteDeckMeasure {c | P c = true}).toReal * ∫ ω, beforeStopIndicator H k ω ∂μ := by
    intro k
    rw [stoppedCardTerm_eq_mul]
    have hind_fg : IndepFun (cardIndicator P X k) (beforeStopIndicator H k) μ := by
      have hf : Measurable (fun c : Card ↦ if P c = true then (1 : ℝ) else 0) :=
        measurable_of_countable _
      exact (hIndep k).comp hf measurable_id
    have hmul := hind_fg.integral_mul_eq_mul_integral
      (measurable_cardIndicator P hX_meas k).aestronglyMeasurable
      (measurable_beforeStopIndicator hH_meas k).aestronglyMeasurable
    simp only [Pi.mul_apply] at hmul ⊢
    rw [hmul]
    dsimp only [cardIndicator]
    rw [integral_cardIndicator P (hX_meas k) (hX_dist k)]
  rw [hstep1]
  simp_rw [hstep2]
  rw [tsum_mul_left, integral_tsum_beforeStopIndicator hH_meas hH_int]

private lemma shiftedCount_integrable_and_expectation {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (c : ℕ) {R : Ω → ℕ}
    (hR_int : Integrable (fun ω ↦ (R ω : ℝ)) μ) :
    Integrable (fun ω ↦ ((c + R ω : ℕ) : ℝ)) μ ∧
      ∫ ω, ((c + R ω : ℕ) : ℝ) ∂μ = (c : ℝ) + ∫ ω, (R ω : ℝ) ∂μ := by
  have hcast : (fun ω ↦ ((c + R ω : ℕ) : ℝ)) = fun ω ↦ (c : ℝ) + (R ω : ℝ) := by
    funext ω
    simp [Nat.cast_add]
  rw [hcast]
  refine ⟨(integrable_const (c : ℝ)).add hR_int, ?_⟩
  rw [integral_add (integrable_const _) hR_int, integral_const, probReal_univ, one_smul]

/-- Under the infinite-deck assumptions where every turn is a play and every card held is played
before the round ends, the expected total number of penalty cards drawn is `(8 / 19) * N * M`. -/
theorem counting_law_penalty {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (N M : ℕ) {R : Ω → ℕ} {X : ℕ → Ω → Card}
    (hX_meas : ∀ k, Measurable (X k))
    (hX_dist : ∀ k, Measure.map (X k) μ = infiniteDeckMeasure)
    (hR_meas : Measurable R) (hR_int : Integrable (fun ω ↦ (R ω : ℝ)) μ)
    (hIndep : ∀ k, IndepFun (X k) ({ω | k < N * M + R ω}.indicator (fun _ ↦ (1 : ℝ))) μ)
    (hR_eq : ∀ ω, R ω =
      2 * countCards Card.isDrawTwo X (fun ω ↦ N * M + R ω) ω +
      4 * countCards Card.isWildDrawFour X (fun ω ↦ N * M + R ω) ω) :
    ∫ ω, (R ω : ℝ) ∂μ = (8 / 19 : ℝ) * ((N : ℝ) * (M : ℝ)) := by
  have hH_meas : Measurable (fun ω ↦ N * M + R ω) := measurable_const.add hR_meas
  obtain ⟨hH_int, hH_exp⟩ := shiftedCount_integrable_and_expectation (N * M) hR_int
  let f2 : Ω → ℝ := fun ω ↦ 2 * (countCards Card.isDrawTwo X (fun ω ↦ N * M + R ω) ω : ℝ)
  let f4 : Ω → ℝ := fun ω ↦ 4 * (countCards Card.isWildDrawFour X (fun ω ↦ N * M + R ω) ω : ℝ)
  have hR_cast : (fun ω ↦ (R ω : ℝ)) = fun ω ↦ f2 ω + f4 ω := by
    funext ω
    have hωR : (R ω : ℝ) = ((2 * countCards Card.isDrawTwo X (fun ω ↦ N * M + R ω) ω +
        4 * countCards Card.isWildDrawFour X (fun ω ↦ N * M + R ω) ω : ℕ) : ℝ) :=
      congrArg Nat.cast (hR_eq ω)
    simpa [f2, f4, Nat.cast_add, Nat.cast_mul] using hωR
  have hint2 : Integrable f2 μ :=
    (integrable_countCards Card.isDrawTwo hX_meas hH_meas hH_int).const_mul 2
  have hint4 : Integrable f4 μ :=
    (integrable_countCards Card.isWildDrawFour hX_meas hH_meas hH_int).const_mul 4
  have hR_exp : ∫ ω, (R ω : ℝ) ∂μ =
      2 * ∫ ω, (countCards Card.isDrawTwo X (fun ω ↦ N * M + R ω) ω : ℝ) ∂μ +
      4 * ∫ ω, (countCards Card.isWildDrawFour X (fun ω ↦ N * M + R ω) ω : ℝ) ∂μ := by
    rw [hR_cast, integral_add hint2 hint4]
    dsimp only [f2, f4]
    rw [integral_const_mul, integral_const_mul]
  rw [wald_stopped_count_expectation Card.isDrawTwo hX_meas hX_dist hH_meas hH_int hIndep,
    wald_stopped_count_expectation Card.isWildDrawFour hX_meas hX_dist hH_meas hH_int hIndep,
    infiniteDeckMeasure_drawTwo, infiniteDeckMeasure_wildDrawFour, hH_exp] at hR_exp
  push_cast at hR_exp
  linarith

/-- Under the infinite-deck assumptions where every turn is a play and every card held is played
before the round ends, the expected round length is `(27 / 19) * N * M` turns. -/
theorem counting_law_turns {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (N M : ℕ) {T R : Ω → ℕ} {X : ℕ → Ω → Card}
    (hX_meas : ∀ k, Measurable (X k))
    (hX_dist : ∀ k, Measure.map (X k) μ = infiniteDeckMeasure)
    (hR_meas : Measurable R) (hR_int : Integrable (fun ω ↦ (R ω : ℝ)) μ)
    (hIndep : ∀ k, IndepFun (X k) ({ω | k < N * M + R ω}.indicator (fun _ ↦ (1 : ℝ))) μ)
    (hT_eq : ∀ ω, T ω = N * M + R ω)
    (hR_eq : ∀ ω, R ω =
      2 * countCards Card.isDrawTwo X (fun ω ↦ N * M + R ω) ω +
      4 * countCards Card.isWildDrawFour X (fun ω ↦ N * M + R ω) ω) :
    ∫ ω, (T ω : ℝ) ∂μ = (27 / 19 : ℝ) * ((N : ℝ) * (M : ℝ)) := by
  have hT_cast : (fun ω ↦ (T ω : ℝ)) = fun ω ↦ (N : ℝ) * (M : ℝ) + (R ω : ℝ) := by
    funext ω
    have hωR : (T ω : ℝ) = ((N * M + R ω : ℕ) : ℝ) := congrArg Nat.cast (hT_eq ω)
    simpa [Nat.cast_add, Nat.cast_mul] using hωR
  rw [hT_cast, integral_add (integrable_const _) hR_int, integral_const, probReal_univ, one_smul,
    counting_law_penalty N M hX_meas hX_dist hR_meas hR_int hIndep hR_eq]
  ring

/-- Under the official Wild Draw Four rule, before a player's hand runs out of non-Wild-Draw-Four
cards, the expected number of penalty cards received by the player is `(4 / 23) * M`. -/
theorem wildDrawFour_hoard_penalty {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (M : ℕ) {R_i : Ω → ℕ} {X : ℕ → Ω → Card}
    (hX_meas : ∀ k, Measurable (X k))
    (hX_dist : ∀ k, Measure.map (X k) μ = infiniteDeckMeasure)
    (hR_meas : Measurable R_i) (hR_int : Integrable (fun ω ↦ (R_i ω : ℝ)) μ)
    (hIndep : ∀ k, IndepFun (X k) ({ω | k < M + R_i ω}.indicator (fun _ ↦ (1 : ℝ))) μ)
    (hR_eq : ∀ ω, R_i ω = 2 * countCards Card.isDrawTwo X (fun ω ↦ M + R_i ω) ω) :
    ∫ ω, (R_i ω : ℝ) ∂μ = (4 / 23 : ℝ) * (M : ℝ) := by
  have hH_meas : Measurable (fun ω ↦ M + R_i ω) := measurable_const.add hR_meas
  obtain ⟨hH_int, hH_exp⟩ := shiftedCount_integrable_and_expectation M hR_int
  have hR_cast : (fun ω ↦ (R_i ω : ℝ)) =
      fun ω ↦ 2 * (countCards Card.isDrawTwo X (fun ω ↦ M + R_i ω) ω : ℝ) := by
    funext ω
    have hωR : (R_i ω : ℝ) = ((2 * countCards Card.isDrawTwo X (fun ω ↦ M + R_i ω) ω : ℕ) : ℝ) :=
      congrArg Nat.cast (hR_eq ω)
    simpa [Nat.cast_mul] using hωR
  have hR_exp : ∫ ω, (R_i ω : ℝ) ∂μ =
      2 * ∫ ω, (countCards Card.isDrawTwo X (fun ω ↦ M + R_i ω) ω : ℝ) ∂μ := by
    rw [hR_cast, integral_const_mul]
  rw [wald_stopped_count_expectation Card.isDrawTwo hX_meas hX_dist hH_meas hH_int hIndep,
    infiniteDeckMeasure_drawTwo, hH_exp] at hR_exp
  linarith

private lemma wildDrawFour_hoard_total_expectation {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (M : ℕ) {R_i : Ω → ℕ} {X : ℕ → Ω → Card}
    (hX_meas : ∀ k, Measurable (X k))
    (hX_dist : ∀ k, Measure.map (X k) μ = infiniteDeckMeasure)
    (hR_meas : Measurable R_i) (hR_int : Integrable (fun ω ↦ (R_i ω : ℝ)) μ)
    (hIndep : ∀ k, IndepFun (X k) ({ω | k < M + R_i ω}.indicator (fun _ ↦ (1 : ℝ))) μ)
    (hR_eq : ∀ ω, R_i ω = 2 * countCards Card.isDrawTwo X (fun ω ↦ M + R_i ω) ω) :
    Integrable (fun ω ↦ ((M + R_i ω : ℕ) : ℝ)) μ ∧
      ∫ ω, ((M + R_i ω : ℕ) : ℝ) ∂μ = (27 / 23 : ℝ) * (M : ℝ) := by
  obtain ⟨hH_int, hH_exp⟩ := shiftedCount_integrable_and_expectation M hR_int
  refine ⟨hH_int, ?_⟩
  rw [hH_exp, wildDrawFour_hoard_penalty M hX_meas hX_dist hR_meas hR_int hIndep hR_eq]
  ring

/-- Under the official Wild Draw Four rule, before a player's hand runs out of non-Wild-Draw-Four
cards, the expected number of non-Wild-Draw-Four cards played by the player is `(26 / 23) * M`. -/
theorem wildDrawFour_hoard_played {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (M : ℕ) {R_i played : Ω → ℕ} {X : ℕ → Ω → Card}
    (hX_meas : ∀ k, Measurable (X k))
    (hX_dist : ∀ k, Measure.map (X k) μ = infiniteDeckMeasure)
    (hR_meas : Measurable R_i) (hR_int : Integrable (fun ω ↦ (R_i ω : ℝ)) μ)
    (hIndep : ∀ k, IndepFun (X k) ({ω | k < M + R_i ω}.indicator (fun _ ↦ (1 : ℝ))) μ)
    (hR_eq : ∀ ω, R_i ω = 2 * countCards Card.isDrawTwo X (fun ω ↦ M + R_i ω) ω)
    (hPlayed_eq : ∀ ω, played ω =
      countCards (fun c ↦ !c.isWildDrawFour) X (fun ω ↦ M + R_i ω) ω) :
    ∫ ω, (played ω : ℝ) ∂μ = (26 / 23 : ℝ) * (M : ℝ) := by
  have hH_meas : Measurable (fun ω ↦ M + R_i ω) := measurable_const.add hR_meas
  obtain ⟨hH_int, hH_exp⟩ :=
    wildDrawFour_hoard_total_expectation M hX_meas hX_dist hR_meas hR_int hIndep hR_eq
  have hPlayed_fun : (fun ω ↦ (played ω : ℝ)) =
      fun ω ↦ (countCards (fun c ↦ !c.isWildDrawFour) X (fun ω ↦ M + R_i ω) ω : ℝ) := by
    funext ω
    exact congrArg Nat.cast (hPlayed_eq ω)
  have hnonWD4 :
      (infiniteDeckMeasure {c | (!c.isWildDrawFour) = true}).toReal = 104 / 108 := by
    have hset :
        {c : Card | (!c.isWildDrawFour) = true} = {c : Card | c.isWildDrawFour = false} := by
      ext c
      simp
    rw [hset, infiniteDeckMeasure_nonWildDrawFour]
  rw [hPlayed_fun, wald_stopped_count_expectation (fun c ↦ !c.isWildDrawFour)
      hX_meas hX_dist hH_meas hH_int hIndep, hnonWD4, hH_exp]
  ring

/-- Under the official Wild Draw Four rule, when a player's hand runs out of non-Wild-Draw-Four
cards, the expected size of the player's Wild Draw Four hoard is `(1 / 23) * M`. -/
theorem wildDrawFour_hoard_size {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (M : ℕ) {R_i hoard : Ω → ℕ} {X : ℕ → Ω → Card}
    (hX_meas : ∀ k, Measurable (X k))
    (hX_dist : ∀ k, Measure.map (X k) μ = infiniteDeckMeasure)
    (hR_meas : Measurable R_i) (hR_int : Integrable (fun ω ↦ (R_i ω : ℝ)) μ)
    (hIndep : ∀ k, IndepFun (X k) ({ω | k < M + R_i ω}.indicator (fun _ ↦ (1 : ℝ))) μ)
    (hR_eq : ∀ ω, R_i ω = 2 * countCards Card.isDrawTwo X (fun ω ↦ M + R_i ω) ω)
    (hHoard_eq : ∀ ω, hoard ω = countCards Card.isWildDrawFour X (fun ω ↦ M + R_i ω) ω) :
    ∫ ω, (hoard ω : ℝ) ∂μ = (1 / 23 : ℝ) * (M : ℝ) := by
  have hH_meas : Measurable (fun ω ↦ M + R_i ω) := measurable_const.add hR_meas
  obtain ⟨hH_int, hH_exp⟩ :=
    wildDrawFour_hoard_total_expectation M hX_meas hX_dist hR_meas hR_int hIndep hR_eq
  have hHoard_fun : (fun ω ↦ (hoard ω : ℝ)) =
      fun ω ↦ (countCards Card.isWildDrawFour X (fun ω ↦ M + R_i ω) ω : ℝ) := by
    funext ω
    exact congrArg Nat.cast (hHoard_eq ω)
  rw [hHoard_fun,
    wald_stopped_count_expectation Card.isWildDrawFour hX_meas hX_dist hH_meas hH_int hIndep,
    infiniteDeckMeasure_wildDrawFour, hH_exp]
  ring

end

end Papers.arxiv_2610_14076
