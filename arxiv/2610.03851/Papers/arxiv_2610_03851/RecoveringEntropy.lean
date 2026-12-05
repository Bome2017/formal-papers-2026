module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simone Costa, "An Improved Upper Bound for
   Recovering Pairs", arXiv:2610.03851, https://arxiv.org/abs/2610.03851. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2610_03851.Potentials

import Mathlib.Tactic.Positivity

/-!
# Recovering-Pair Entropy Bounds

This module formalizes the entropy projection bounds, exact remainder decomposition, conditional
remainder lower bound, integrated excess bound, and the resulting `V̂_λ` and `W_{λ,τ}` upper
bounds for recovering pairs from Simone Costa's paper (`arXiv:2610.03851`).

## Main declarations

* `Papers.arxiv_2610_03851.maxWeight`, `Papers.arxiv_2610_03851.intervalIntegral_ite_lt_eq`,
  `Papers.arxiv_2610_03851.intervalIntegral_sum_filter_lt`,
  `Papers.arxiv_2610_03851.intervalIntegral_ite_le_eq`,
  `Papers.arxiv_2610_03851.intervalIntegral_sum_filter_le`: empty-safe coordinate weight maxima
  and step-function interval-integral identities.
* `Papers.arxiv_2610_03851.projection_remainder_eq`,
  `Papers.arxiv_2610_03851.weighted_projection_remainder_eq`,
  `Papers.arxiv_2610_03851.projection_bound`,
  `Papers.arxiv_2610_03851.weighted_projection_bound`: projection remainder identities and
  unweighted/weighted projection inequalities for arbitrary independent random subsets.
* `Papers.arxiv_2610_03851.shannonEntropyRVTwo_diffZ_eq_add_sum`,
  `Papers.arxiv_2610_03851.shannonEntropyRVTwo_diffW_eq_add_sum`,
  `Papers.arxiv_2610_03851.logb_card_mul_le_sum_vHat`: recovery-entropy decomposition and the
  `V̂_λ` upper bound.
* `Papers.arxiv_2610_03851.sigmaZ`, `Papers.arxiv_2610_03851.sigmaW`,
  `Papers.arxiv_2610_03851.condEntropyRVTwo_setRestrict_sndSet_diffZ_ge`,
  `Papers.arxiv_2610_03851.condEntropyRVTwo_setRestrict_fstSet_diffW_ge`: conditional remainder
  lower bounds.
* `Papers.arxiv_2610_03851.integrated_excess_bound`,
  `Papers.arxiv_2610_03851.logb_card_mul_le_sum_wBound`: integrated excess lower bound and the
  two-parameter `W_{λ,τ}` upper bound.

## Source correspondence

In `recovering_pairs_arxiv_v23.tex`:
* Section 3.1:
  - , `\eqref{eq:projection}`, `\eqref{eq:weighted-proj}`:
    `projection_bound`, `weighted_projection_bound`.
  - , `\eqref{eq:recoveryentropy}`, `\eqref{eq:projection-B}`,
    `\eqref{eq:projection-A}`, `\eqref{eq:integrated-upper}`, `\eqref{eq:strongV}`:
    `shannonEntropyRVTwo_diffZ_eq_add_sum`, `shannonEntropyRVTwo_diffW_eq_add_sum`,
    `sum_prob_setEnt_sndSet_ge`,
    `sum_prob_setEnt_fstSet_ge`, `one_add_mul_logb_card_mul_le_sub`, `logb_card_mul_le_sum_vHat`.
  - , `\eqref{eq:conditional-projection}`, `\eqref{eq:marginal-projection}`,
    `\eqref{eq:conditional-TC}`, `\eqref{eq:remainder}`, `\eqref{eq:weighted-remainder}`:
    `condEntropyRVTwo_setRestrict_sdiff_eq_sum`, `sum_one_sub_mul_binEntropyTwo_eq_sum_powerset`,
    `sum_one_sub_mul_binEntropyTwo_sub_condEntropyRVTwo_eq`, `projection_remainder_eq`,
    `projection_remainder_terms_nonneg`, `weighted_projection_remainder_eq`.
  - , `\eqref{eq:conditional}`:
    `sigmaZ`, `sigmaW`, `condEntropyRVTwo_setRestrict_sndSet_diffZ_ge`,
    `condEntropyRVTwo_setRestrict_fstSet_diffW_ge`.
  - , `\eqref{eq:integrated}`: `integrated_excess_bound`.
  - , `\eqref{eq:Wglobal}`: `logb_card_mul_le_sum_wBound`.

## Formalization Notes

None.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Finset
open MeasureTheory ProbabilityTheory InformationTheory Set

namespace Papers.arxiv_2610_03851

/-! ### 1. Maximum Coordinate Weight and Step-Function Interval Integrals -/

section WeightMaxAndIntegrals

/-- Maximum coordinate weight `max_{i ∈ α} t i`, returning `0` when the ground type `α` is
empty. -/
def maxWeight {α : Type*} [Fintype α] (t : α → ℝ) : ℝ :=
  if h : (Finset.univ : Finset α).Nonempty then Finset.univ.sup' h t else 0

/-- Definitional unfolding of `maxWeight`. -/
theorem maxWeight_def {α : Type*} [Fintype α] (t : α → ℝ) :
    maxWeight t =
      if h : (Finset.univ : Finset α).Nonempty then Finset.univ.sup' h t else 0 := by rfl

/-- On an empty ground type, `maxWeight t = 0`. -/
@[simp, grind =] theorem maxWeight_of_isEmpty {α : Type*} [Fintype α] [IsEmpty α]
    (t : α → ℝ) : maxWeight t = 0 := by
  rw [maxWeight_def]; split_ifs with h
  · obtain ⟨i, _⟩ := h; exact False.elim (IsEmpty.false i)
  · rfl

/-- Every coordinate weight is bounded above by `maxWeight t`. -/
theorem le_maxWeight {α : Type*} [Fintype α] (t : α → ℝ) (i : α) : t i ≤ maxWeight t := by
  rw [maxWeight_def]; split_ifs with h
  · exact Finset.le_sup' t (Finset.mem_univ i)
  · exact False.elim (h ⟨i, Finset.mem_univ i⟩)

/-- Nonnegativity `0 ≤ maxWeight t` when every coordinate weight is nonnegative. -/
theorem maxWeight_nonneg {α : Type*} [Fintype α] {t : α → ℝ} (ht : ∀ i, 0 ≤ t i) :
    0 ≤ maxWeight t := by
  rw [maxWeight_def]; split_ifs with h
  · obtain ⟨i, hi⟩ := h; exact (ht i).trans (Finset.le_sup' t hi)
  · exact le_rfl

/-- Upper bound `maxWeight t ≤ M` when `0 ≤ M` and every coordinate weight satisfies `t i ≤ M`. -/
theorem maxWeight_le_of_forall_le {α : Type*} [Fintype α] {t : α → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (ht : ∀ i, t i ≤ M) : maxWeight t ≤ M := by
  rw [maxWeight_def]; split_ifs with h
  · exact Finset.sup'_le h t fun i _ ↦ ht i
  · exact hM

/-- When every coordinate weight lies in `[0, 1]`, so does `maxWeight t`. -/
theorem maxWeight_mem_Icc {α : Type*} [Fintype α] {t : α → ℝ}
    (ht : ∀ i, t i ∈ Set.Icc 0 1) : maxWeight t ∈ Set.Icc 0 1 :=
  ⟨maxWeight_nonneg fun i ↦ (ht i).1, maxWeight_le_of_forall_le zero_le_one fun i ↦ (ht i).2⟩

/-- Above `maxWeight t`, the superlevel threshold set `{i | u < t i}` is empty. -/
theorem filter_gt_eq_empty_of_maxWeight_le {α : Type*} [Fintype α] {t : α → ℝ} {u : ℝ}
    (hu : maxWeight t ≤ u) : (Finset.univ.filter fun i ↦ u < t i) = ∅ := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
    iff_false, not_lt]; exact (le_maxWeight t i).trans hu

private lemma intervalIntegrable_indicator_const (c : ℝ) {s : Set ℝ} (hs : MeasurableSet s)
    (a b : ℝ) : IntervalIntegrable (s.indicator fun _ ↦ c) volume a b :=
  ⟨(intervalIntegrable_const (c := c) (μ := volume) (a := a) (b := b)).1.indicator hs,
   (intervalIntegrable_const (c := c) (μ := volume) (a := a) (b := b)).2.indicator hs⟩

/-- Interval integrability of the lower step indicator `u ↦ if u < c then r else 0`. -/
theorem intervalIntegrable_ite_lt (c r a b : ℝ) :
    IntervalIntegrable (fun u ↦ if u < c then r else 0) volume a b := by
  have heq : (fun u : ℝ ↦ if u < c then r else 0) = (Set.Iio c).indicator (fun _ ↦ r) := by
    ext u; simp [Set.indicator_apply]
  rw [heq]; exact intervalIntegrable_indicator_const r measurableSet_Iio a b

/-- Evaluation of the step integral `∫ u in (0 : ℝ)..b, (if u < c then r else 0) = c * r` when
`0 ≤ c ≤ b`. -/
theorem intervalIntegral_ite_lt_eq {c b : ℝ} (hc0 : 0 ≤ c) (hcb : c ≤ b) (r : ℝ) :
    (∫ u in (0 : ℝ)..b, if u < c then r else 0) = c * r := by
  let f : ℝ → ℝ := fun u ↦ if u < c then r else 0
  have h0c : (∫ u in (0 : ℝ)..c, f u) = c * r := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hc0 (g := fun _ ↦ r)
      (fun u hu ↦ by simp [f, hu.2]), intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  have hcb_int : (∫ u in c..b, f u) = 0 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le hcb (g := fun _ ↦ 0)
      (fun u hu ↦ by simp [f, hu.1.not_gt]), intervalIntegral.integral_zero]
  rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_ite_lt c r 0 c)
      (intervalIntegrable_ite_lt c r c b), h0c, hcb_int, add_zero]

/-- Interval integrability of `u ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ u < t i), f i`. -/
theorem intervalIntegrable_sum_filter_lt {α : Type*} [Fintype α] (t f : α → ℝ) (a b : ℝ) :
    IntervalIntegrable (fun u ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ u < t i), f i) volume a b := by
  have heq : (fun u : ℝ ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ u < t i), f i) =
      ∑ i : α, (fun u : ℝ ↦ if u < t i then f i else 0) := by
    ext u; rw [Finset.sum_apply, Finset.sum_filter]
  rw [heq]
  exact IntervalIntegrable.sum Finset.univ fun i _ ↦ intervalIntegrable_ite_lt (t i) (f i) a b

/-- Evaluation of `∫ u in (0 : ℝ)..b, ∑ i ∈ Finset.univ.filter (fun i ↦ u < t i), f i` as
`∑ i, t i * f i` when `0 ≤ t i ≤ b` for all `i`. -/
theorem intervalIntegral_sum_filter_lt {α : Type*} [Fintype α] {t : α → ℝ}
    (ht0 : ∀ i, 0 ≤ t i) {b : ℝ} (htb : ∀ i, t i ≤ b) (f : α → ℝ) :
    (∫ u in (0 : ℝ)..b, ∑ i ∈ Finset.univ.filter (fun i ↦ u < t i), f i) =
      ∑ i : α, t i * f i := by
  simp_rw [Finset.sum_filter]
  rw [intervalIntegral.integral_finsetSum fun i _ ↦ intervalIntegrable_ite_lt (t i) (f i) 0 b]
  exact Finset.sum_congr rfl fun i _ ↦ intervalIntegral_ite_lt_eq (ht0 i) (htb i) (f i)

/-- Interval integrability of the upper step indicator `v ↦ if x ≤ v then r else 0`. -/
theorem intervalIntegrable_ite_le (x r a b : ℝ) :
    IntervalIntegrable (fun v ↦ if x ≤ v then r else 0) volume a b := by
  have heq : (fun v : ℝ ↦ if x ≤ v then r else 0) = (Set.Ici x).indicator (fun _ ↦ r) := by
    ext v; simp [Set.indicator_apply]
  rw [heq]; exact intervalIntegrable_indicator_const r measurableSet_Ici a b

/-- Evaluation of `∫ v in lam..tau, (if x ≤ v then r else 0) = (tau - max lam x)⁺ * r`
when `lam ≤ tau`. -/
theorem intervalIntegral_ite_le_eq {lam tau : ℝ} (hlt : lam ≤ tau) (x r : ℝ) :
    (∫ v in lam..tau, if x ≤ v then r else 0) = (tau - max lam x)⁺ * r := by
  let f : ℝ → ℝ := fun v ↦ if x ≤ v then r else 0
  set m : ℝ := max lam x
  rcases le_or_gt tau m with htm | hmt
  · have hcongr : (Set.Ioo lam tau).EqOn f (fun _ ↦ 0) := fun v hv ↦ by
      have hlt_tau : lam < tau := hv.1.trans hv.2
      have hxm : m = x :=
        max_eq_right (le_of_not_gt fun hxl ↦ absurd (htm.trans_eq (max_eq_left hxl.le))
          hlt_tau.not_ge)
      simp [f, (hv.2.trans_le (htm.trans_eq hxm)).not_ge]
    rw [posPart_eq_zero.mpr (sub_nonpos.mpr htm), zero_mul,
      intervalIntegral.integral_congr_Ioo_of_le hlt hcongr, intervalIntegral.integral_zero]
  · have hlm : lam ≤ m := le_max_left lam x
    have h1 : (∫ v in lam..m, f v) = 0 := by
      rcases eq_or_lt_of_le hlm with hlm_eq | hlm_lt
      · rw [← hlm_eq, intervalIntegral.integral_same]
      · have hx_eq : m = x :=
          max_eq_right (le_of_not_gt fun hxl ↦ hlm_lt.ne (max_eq_left hxl.le).symm)
        rw [intervalIntegral.integral_congr_Ioo_of_le hlm (g := fun _ ↦ 0)
            (fun v hv ↦ by simp [f, (hv.2.trans_eq hx_eq).not_ge]),
          intervalIntegral.integral_zero]
    have h2 : (∫ v in m..tau, f v) = (tau - m) * r := by
      rw [intervalIntegral.integral_congr_Ioo_of_le hmt.le (g := fun _ ↦ r)
          (fun v hv ↦ by simp [f, (le_max_right lam x).trans hv.1.le]),
        intervalIntegral.integral_const, smul_eq_mul]
    rw [← intervalIntegral.integral_add_adjacent_intervals (intervalIntegrable_ite_le x r lam m)
        (intervalIntegrable_ite_le x r m tau), h1, h2, zero_add,
      posPart_eq_self.mpr (sub_nonneg.mpr hmt.le)]

/-- Interval integrability of `v ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ t i ≤ v), f i`. -/
theorem intervalIntegrable_sum_filter_le {α : Type*} [Fintype α] (t f : α → ℝ) (a b : ℝ) :
    IntervalIntegrable (fun v ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ t i ≤ v), f i) volume a b := by
  have heq : (fun v : ℝ ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ t i ≤ v), f i) =
      ∑ i : α, (fun v : ℝ ↦ if t i ≤ v then f i else 0) := by
    ext v; rw [Finset.sum_apply, Finset.sum_filter]
  rw [heq]
  exact IntervalIntegrable.sum Finset.univ fun i _ ↦ intervalIntegrable_ite_le (t i) (f i) a b

/-- Evaluation of `∫ v in lam..tau, ∑ i ∈ Finset.univ.filter (fun i ↦ t i ≤ v), f i` as
`∑ i, (tau - max lam (t i))⁺ * f i` when `lam ≤ tau`. -/
theorem intervalIntegral_sum_filter_le {α : Type*} [Fintype α] {lam tau : ℝ} (hlt : lam ≤ tau)
    (t f : α → ℝ) :
    (∫ v in lam..tau, ∑ i ∈ Finset.univ.filter (fun i ↦ t i ≤ v), f i) =
      ∑ i : α, (tau - max lam (t i))⁺ * f i := by
  simp_rw [Finset.sum_filter]
  rw [intervalIntegral.integral_finsetSum fun i _ ↦ intervalIntegrable_ite_le (t i) (f i) lam tau]
  exact Finset.sum_congr rfl fun i _ ↦ intervalIntegral_ite_le_eq hlt (t i) (f i)

private lemma intervalIntegrable_comp_filter {α : Type*} [Fintype α] (F : Finset α → ℝ)
    (P : α → ℝ → Prop) [∀ i u, Decidable (P i u)] (hP : ∀ i, MeasurableSet {v : ℝ | P i v})
    (a b : ℝ) :
    IntervalIntegrable (fun u ↦ F (Finset.univ.filter fun i ↦ P i u)) volume a b := by
  let _ : DecidableEq (Finset α) := Classical.decEq _
  let S : Finset α → Set ℝ := fun J ↦ {v : ℝ | Finset.univ.filter (fun i ↦ P i v) = J}
  have hS_meas : ∀ J : Finset α, MeasurableSet (S J) := fun J ↦ by
    have hset : S J = (⋂ i ∈ J, {v | P i v}) ∩ (⋂ (i : α) (_ : i ∉ J), {v | ¬ P i v}) := by
      ext v
      simp only [S, Set.mem_ofPred_eq, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ,
        true_and, Set.mem_inter_iff, Set.mem_iInter]
      exact ⟨fun h ↦ ⟨fun i hi ↦ (h i).mpr hi, fun i hi hPi ↦ hi ((h i).mp hPi)⟩,
        fun ⟨h1, h2⟩ i ↦ ⟨fun hPi ↦ by_contra fun hi ↦ h2 i hi hPi, fun hi ↦ h1 i hi⟩⟩
    rw [hset]; exact (MeasurableSet.biInter (Finset.countable_toSet J) fun i _ ↦ hP i).inter
      (MeasurableSet.iInter fun i ↦ MeasurableSet.iInter fun _ ↦ (hP i).compl)
  have hfun : (fun u ↦ F (Finset.univ.filter fun i ↦ P i u)) =
      ∑ J : Finset α, (S J).indicator (fun _ ↦ F J) := by
    ext u
    rw [Finset.sum_apply, Finset.sum_eq_single (Finset.univ.filter fun i ↦ P i u)]
    · simp [S]
    · intro J _ hJ; simp [S, Ne.symm hJ]
    · simp
  rw [hfun]
  exact IntervalIntegrable.sum Finset.univ fun J _ ↦
    intervalIntegrable_indicator_const (F J) (hS_meas J) a b

/-- Any set function composed with the superlevel filter `u ↦ Finset.univ.filter (u < t ·)` is
interval integrable on every interval. -/
theorem intervalIntegrable_comp_filter_lt {α : Type*} [Fintype α] (F : Finset α → ℝ) (t : α → ℝ)
    (a b : ℝ) :
    IntervalIntegrable (fun u ↦ F (Finset.univ.filter fun i ↦ u < t i)) volume a b :=
  intervalIntegrable_comp_filter F (fun i v ↦ v < t i) (fun _ ↦ measurableSet_Iio) a b

/-- Any set function composed with the sublevel filter `v ↦ Finset.univ.filter (t · ≤ v)` is
interval integrable on every interval. -/
theorem intervalIntegrable_comp_filter_le {α : Type*} [Fintype α] (F : Finset α → ℝ) (t : α → ℝ)
    (a b : ℝ) :
    IntervalIntegrable (fun v ↦ F (Finset.univ.filter fun i ↦ t i ≤ v)) volume a b :=
  intervalIntegrable_comp_filter F (fun i v ↦ t i ≤ v) (fun _ ↦ measurableSet_Ici) a b

end WeightMaxAndIntegrals

/-! ### 2. Projection Remainder Identity and Projection Bounds -/

section ProjectionRemainderAndBounds

private lemma measurable_decide_mem {α : Type*} [DecidableEq α] (i : α) :
    Measurable (fun S : Finset α ↦ decide (i ∈ S)) := by
  have heq : (fun S : Finset α ↦ decide (i ∈ S)) = fun S ↦ if i ∈ S then true else false := by
    ext S; by_cases h : i ∈ S <;> simp [h]
  rw [heq]; exact Measurable.ite (measurableSet_mem_finset i) measurable_const measurable_const

private lemma measurable_decide_notMem {α : Type*} [DecidableEq α] (i : α) :
    Measurable (fun S : Finset α ↦ decide (i ∉ S)) := by
  have heq : (fun S : Finset α ↦ decide (i ∉ S)) = fun S ↦ !(decide (i ∈ S)) := by
    ext S; by_cases h : i ∈ S <;> simp [h]
  rw [heq]; exact Measurable.of_discrete.comp (measurable_decide_mem i)

private lemma measurable_setRestrict_map {α : Type*} [DecidableEq α] (J : Finset α) :
    Measurable (fun S : Finset α ↦ fun k : ↥J ↦ decide (k.1 ∈ S)) :=
  measurable_pi_iff.mpr fun k ↦ measurable_decide_mem k.1

private lemma shannonEntropyRVTwo_comp_injective {Ω E F : Type*} [MeasurableSpace Ω] [Fintype E]
    [MeasurableSpace E] [MeasurableSingletonClass E] [Fintype F] [MeasurableSpace F]
    [MeasurableSingletonClass F] {P : Measure Ω} {f : Ω → E} (hf : AEMeasurable f P)
    {ι : E → F} (hι : Function.Injective ι) (hι_meas : Measurable ι) :
    shannonEntropyRVTwo (ι ∘ f) P = shannonEntropyRVTwo f P := by
  classical
  rw [shannonEntropyRVTwo_eq_sum (hι_meas.comp_aemeasurable hf), shannonEntropyRVTwo_eq_sum hf]
  have hzero : ∀ y ∈ (Finset.univ : Finset F),
      y ∉ (Finset.univ : Finset E).image ι →
        -(P.real {ω | (ι ∘ f) ω = y}) * Real.logb 2 (P.real {ω | (ι ∘ f) ω = y}) = 0 := by
    intro y _ hy
    have hemp : {ω : Ω | ι (f ω) = y} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun heq ↦ hy (Finset.mem_image.mpr ⟨f ω, Finset.mem_univ _, heq⟩)
    simp only [Function.comp_apply, hemp, measureReal_empty, neg_zero, zero_mul]
  rw [← Finset.sum_subset (Finset.subset_univ ((Finset.univ : Finset E).image ι)) hzero,
    Finset.sum_image (fun a _ b _ hab ↦ hι hab)]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hpre : {ω : Ω | (ι ∘ f) ω = ι x} = {ω : Ω | f ω = x} := by ext ω; exact hι.eq_iff
  rw [hpre]

private lemma aemeasurable_sdiff_finset {Ω α : Type*} [MeasurableSpace Ω] [DecidableEq α]
    {A B : Ω → Finset α} {P : Measure Ω} (hA : AEMeasurable A P) (hB : AEMeasurable B P) :
    AEMeasurable (fun ω ↦ A ω \ B ω) P :=
  (measurable_fst.sdiff_finset measurable_snd).comp_aemeasurable (hA.prodMk hB)

private lemma probReal_not_mem_finset {Ω α : Type*} [MeasurableSpace Ω]
    {X : Ω → Finset α} {P : Measure Ω} [IsProbabilityMeasure P] (hX : AEMeasurable X P)
    (i : α) : P.real {ω | i ∉ X ω} = 1 - P.real {ω | i ∈ X ω} := by
  classical
  have hY : AEMeasurable (setCoord X i) P := aemeasurable_setCoord hX i
  have hf : (P.map (setCoord X i)).real {false} = P.real {ω | i ∉ X ω} := by
    rw [Measure.real, Measure.map_apply_of_aemeasurable hY (measurableSet_singleton false),
      Measure.real]
    congr 2; ext ω; simp [setCoord_eq_false_iff]
  have ht : (P.map (setCoord X i)).real {true} = P.real {ω | i ∈ X ω} := by
    rw [Measure.real, Measure.map_apply_of_aemeasurable hY (measurableSet_singleton true),
      Measure.real]
    congr 2; ext ω; simp [setCoord_eq_true_iff]
  have hsum : (P.map (setCoord X i)).real {true} +
      (P.map (setCoord X i)).real {false} = 1 := by
    have hu : (Set.univ : Set Bool) = {true} ∪ {false} := by ext b; cases b <;> simp
    have h1 := probReal_univ (μ := P.map (setCoord X i))
    rw [hu, measureReal_union (by simp) (measurableSet_singleton false)] at h1
    exact h1
  linarith

private lemma probReal_mem_sdiff_of_indepFun {Ω α : Type*} [MeasurableSpace Ω] [DecidableEq α]
    {A B : Ω → Finset α} {P : Measure Ω} [IsProbabilityMeasure P]
    (hB : AEMeasurable B P) (hind : A ⟂ᵢ[P] B) (i : α) :
    P.real {ω | i ∈ A ω \ B ω} = P.real {ω | i ∈ A ω} * (1 - P.real {ω | i ∈ B ω}) := by
  have hind_coord : setCoord A i ⟂ᵢ[P] setCoord B i := by
    have hA_eq : setCoord A i = (fun S : Finset α ↦ decide (i ∈ S)) ∘ A :=
      funext (setCoord_def A i)
    have hB_eq : setCoord B i = (fun S : Finset α ↦ decide (i ∈ S)) ∘ B :=
      funext (setCoord_def B i)
    rw [hA_eq, hB_eq]
    exact hind.comp (measurable_decide_mem i) (measurable_decide_mem i)
  have hpre : ({ω : Ω | i ∈ A ω \ B ω} : Set Ω) =
      (setCoord A i ⁻¹' {true}) ∩ (setCoord B i ⁻¹' {false}) := by
    ext ω; simp [setCoord_eq_true_iff, setCoord_eq_false_iff, Finset.mem_sdiff]
  have hf : P.real (setCoord B i ⁻¹' {false}) = 1 - P.real {ω | i ∈ B ω} := by
    rw [← probReal_not_mem_finset hB i]
    congr 1; ext ω; simp [setCoord_eq_false_iff]
  have ht : P.real (setCoord A i ⁻¹' {true}) = P.real {ω | i ∈ A ω} := by
    congr 1; ext ω; simp [setCoord_eq_true_iff]
  rw [hpre, Measure.real,
    hind_coord.measure_inter_preimage_eq_mul {true} {false} (measurableSet_singleton true)
      (measurableSet_singleton false),
    ENNReal.toReal_mul, ← Measure.real, ← Measure.real, ht, hf]

private def setRestrictPowersetEquiv {α : Type*} [DecidableEq α] (J : Finset α) :
    (↥J → Bool) ≃ ↥J.powerset where
  toFun y :=
    ⟨(Finset.univ.filter fun k : ↥J ↦ y k = true).map ⟨Subtype.val, Subtype.val_injective⟩,
      Finset.mem_powerset.mpr fun _ ha ↦ by
        obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp ha; exact k.2⟩
  invFun U k := decide (k.1 ∈ U.1)
  left_inv y := by
    ext k
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right]
    cases hy : y k <;> simp [hy]
  right_inv U := by
    ext a
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
      Function.Embedding.coeFn_mk, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨fun ⟨_, haU⟩ ↦ haU, fun haU ↦ ⟨Finset.mem_powerset.mp U.2 haU, haU⟩⟩

private lemma setRestrict_eq_iff_inter_eq_equiv {Ω α : Type*} [DecidableEq α] (J : Finset α)
    (X : Ω → Finset α) (y : ↥J → Bool) (ω : Ω) :
    setRestrict J X ω = y ↔ X ω ∩ J = (setRestrictPowersetEquiv J y).1 := by
  have heq : y = (setRestrictPowersetEquiv J).symm (setRestrictPowersetEquiv J y) :=
    ((setRestrictPowersetEquiv J).symm_apply_apply y).symm
  conv_lhs => rw [heq]
  set U := setRestrictPowersetEquiv J y
  simp only [setRestrictPowersetEquiv, Equiv.coe_fn_symm_mk, funext_iff, setRestrict_apply,
    setCoord_def, decide_eq_decide, Subtype.forall, Finset.ext_iff, Finset.mem_inter]
  exact ⟨fun h a ↦ ⟨fun ⟨ha, haJ⟩ ↦ (h a haJ).mp ha,
      fun haU ↦ ⟨(h a (Finset.mem_powerset.mp U.2 haU)).mpr haU,
        Finset.mem_powerset.mp U.2 haU⟩⟩,
    fun h a haJ ↦ ⟨fun ha ↦ (h a).mp ⟨ha, haJ⟩, fun haU ↦ ((h a).mpr haU).1⟩⟩

private lemma sum_probReal_inter_eq_not_mem {Ω α : Type*} [MeasurableSpace Ω] [DecidableEq α]
    {B : Ω → Finset α} {P : Measure Ω} [IsProbabilityMeasure P] (hB : AEMeasurable B P)
    (J : Finset α) {i : α} (hiJ : i ∈ J) :
    ∑ U ∈ J.powerset.filter (i ∉ ·), P.real {ω | B ω ∩ J = U} = 1 - P.real {ω | i ∈ B ω} := by
  classical
  have hBJ : AEMeasurable (setRestrict J B) P :=
    aemeasurable_setRestrict (aemeasurable_setCoord hB)
  let μ : Measure (↥J → Bool) := P.map (setRestrict J B)
  let s : Finset (↥J → Bool) := Finset.univ.filter fun y : ↥J → Bool ↦ y ⟨i, hiJ⟩ = false
  have hmem : (setRestrict J B) ⁻¹' (s : Set (↥J → Bool)) = {ω | i ∉ B ω} := by
    ext ω; simp [s, setRestrict_apply, setCoord_eq_false_iff]
  have hs_real : μ.real (s : Set (↥J → Bool)) = 1 - P.real {ω | i ∈ B ω} := by
    rw [Measure.real, Measure.map_apply_of_aemeasurable hBJ MeasurableSet.of_discrete,
      ← Measure.real, hmem, probReal_not_mem_finset hB i]
  have hs_sum : μ.real (s : Set (↥J → Bool)) = ∑ y ∈ s, μ.real {y} := by
    rw [Measure.real, ← sum_measure_singleton (μ := μ),
      ENNReal.toReal_sum fun _ _ ↦ measure_ne_top μ _]
    rfl
  have hbij : ∀ y : ↥J → Bool,
      μ.real {y} = P.real {ω | B ω ∩ J = (setRestrictPowersetEquiv J y).1} := fun y ↦ by
    rw [Measure.real, Measure.map_apply_of_aemeasurable hBJ (measurableSet_singleton y),
      ← Measure.real]
    congr 1; ext ω; exact setRestrict_eq_iff_inter_eq_equiv J B y ω
  have hsum_eq : ∑ y ∈ s, μ.real {y} =
      ∑ U ∈ J.powerset.filter (i ∉ ·), P.real {ω | B ω ∩ J = U} := by
    have heq_y : ∑ y ∈ s, μ.real {y} =
        ∑ U : ↥J.powerset, if i ∉ U.1 then P.real {ω | B ω ∩ J = U.1} else 0 := by
      dsimp only [s]
      rw [Finset.sum_filter,
        ← (setRestrictPowersetEquiv J).symm.sum_comp (fun y ↦ if y ⟨i, hiJ⟩ = false then
          μ.real {y} else 0)]
      refine Finset.sum_congr rfl fun U _ ↦ ?_
      have hsym : (setRestrictPowersetEquiv J).symm U ⟨i, hiJ⟩ = false ↔ i ∉ U.1 := by
        simp [setRestrictPowersetEquiv]
      rw [hbij]
      simp only [(setRestrictPowersetEquiv J).apply_symm_apply U, hsym]
    rw [heq_y, Finset.sum_filter, ← Finset.sum_coe_sort J.powerset
      (fun U ↦ if i ∉ U then P.real {ω | B ω ∩ J = U} else 0)]
  rw [← hsum_eq, ← hs_sum, hs_real]

/-- Conditional entropy of `(A \ B)_J` given `B_J` expands over realizations `U ⊆ J` of `B_J`. -/
theorem condEntropyRVTwo_setRestrict_sdiff_eq_sum {Ω α : Type*} [MeasurableSpace Ω] [DecidableEq α]
    {A B : Ω → Finset α} {P : Measure Ω} (hA : AEMeasurable A P)
    (hB : AEMeasurable B P) (hind : A ⟂ᵢ[P] B) (J : Finset α) :
    condEntropyRVTwo (setRestrict J (fun ω ↦ A ω \ B ω)) (setRestrict J B) P =
      ∑ U ∈ J.powerset, P.real {ω | B ω ∩ J = U} * setEnt A P (J \ U) := by
  classical
  let φ : Finset α → (↥J → Bool) → (↥J → Bool) := fun S y k ↦ decide (k.1 ∈ S) && !(y k)
  have hφ_meas : Measurable (Function.uncurry φ) := by
    rw [measurable_pi_iff]; intro k
    exact (Measurable.of_discrete (f := fun b : Bool × Bool ↦ b.1 && !b.2)).comp
      (((measurable_decide_mem k.1).comp measurable_fst).prodMk
        ((measurable_pi_apply k).comp measurable_snd))
  have hJB_eq : setRestrict J B = (fun S : Finset α ↦ fun k : ↥J ↦ decide (k.1 ∈ S)) ∘ B := by
    funext ω k; rw [Function.comp_apply, setRestrict_apply, setCoord_def]
  have hind_JB : A ⟂ᵢ[P] setRestrict J B := by
    rw [hJB_eq]; exact hind.comp measurable_id (measurable_setRestrict_map J)
  have hZ_eq : setRestrict J (fun ω ↦ A ω \ B ω) = fun ω ↦ φ (A ω) (setRestrict J B ω) := by
    ext ω k; simp [φ, setRestrict_apply, setCoord_def]
  have hBJ : AEMeasurable (setRestrict J B) P := aemeasurable_setRestrict (aemeasurable_setCoord hB)
  rw [hZ_eq, condEntropyRVTwo_fun_of_indepFun hA hBJ hind_JB φ hφ_meas]
  have hfiber : ∀ y : ↥J → Bool,
      shannonEntropyRVTwo (fun ω ↦ φ (A ω) y) P =
        setEnt A P (J \ (setRestrictPowersetEquiv J y).1) := fun y ↦ by
    let U := (setRestrictPowersetEquiv J y).1
    let ι : (↥(J \ U) → Bool) → (↥J → Bool) := fun f k ↦
      if h : k.1 ∈ U then false else f ⟨k.1, Finset.mem_sdiff.mpr ⟨k.2, h⟩⟩
    have hι_inj : Function.Injective ι := fun f₁ f₂ hEq ↦ by
      ext j
      have hj := congrFun hEq ⟨j.1, (Finset.mem_sdiff.mp j.2).1⟩
      have hnot : j.1 ∉ U := (Finset.mem_sdiff.mp j.2).2
      simpa [ι, hnot] using hj
    have hcomp : (fun ω ↦ φ (A ω) y) = ι ∘ setRestrict (J \ U) A := by
      ext ω k
      by_cases hkU : k.1 ∈ U
      · have hyk : y k = true := by simpa [U, setRestrictPowersetEquiv] using hkU
        simp [φ, ι, hkU, hyk]
      · have hyk : y k = false := by
          cases hy : y k
          · rfl
          · have hmem : k.1 ∈ U := by simp [U, setRestrictPowersetEquiv, hy]
            exact False.elim (hkU hmem)
        simp [φ, ι, hkU, hyk, setRestrict_apply, setCoord_def]
    rw [hcomp,
      shannonEntropyRVTwo_comp_injective (aemeasurable_setRestrict (aemeasurable_setCoord hA))
        hι_inj Measurable.of_discrete, ← setEnt_eq_shannonEntropyRVTwo_setRestrict]
  have hterm : ∀ y : ↥J → Bool,
      P.real {ω | setRestrict J B ω = y} * shannonEntropyRVTwo (fun ω ↦ φ (A ω) y) P =
        P.real {ω | B ω ∩ J = (setRestrictPowersetEquiv J y).1} *
          setEnt A P (J \ (setRestrictPowersetEquiv J y).1) := fun y ↦ by
    rw [hfiber y]; congr 2; ext ω; exact setRestrict_eq_iff_inter_eq_equiv J B y ω
  simp_rw [hterm]
  rw [(setRestrictPowersetEquiv J).sum_comp
      (fun U : ↥J.powerset ↦ P.real {ω | B ω ∩ J = U.1} * setEnt A P (J \ U.1)),
    Finset.sum_coe_sort J.powerset (fun U ↦ P.real {ω | B ω ∩ J = U} * setEnt A P (J \ U))]

/-- Marginal-entropy complement identity over powerset realizations of `B_J`. -/
theorem sum_one_sub_mul_binEntropyTwo_eq_sum_powerset {Ω α : Type*} [MeasurableSpace Ω]
    [DecidableEq α]
    {A B : Ω → Finset α} {P : Measure Ω} [IsProbabilityMeasure P] (hB : AEMeasurable B P)
    (J : Finset α) :
    ∑ i ∈ J, (1 - P.real {ω | i ∈ B ω}) * binEntropyTwo (P.real {ω | i ∈ A ω}) =
      ∑ U ∈ J.powerset, P.real {ω | B ω ∩ J = U} *
        ∑ i ∈ J \ U, binEntropyTwo (P.real {ω | i ∈ A ω}) := by
  classical
  have hterm : ∀ U ∈ J.powerset,
      P.real {ω | B ω ∩ J = U} * ∑ i ∈ J \ U, binEntropyTwo (P.real {ω | i ∈ A ω}) =
        ∑ i ∈ J, if i ∉ U then
          P.real {ω | B ω ∩ J = U} * binEntropyTwo (P.real {ω | i ∈ A ω}) else 0 := fun U _ ↦ by
    rw [Finset.mul_sum, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun i _ ↦ rfl
    ext i; simp [Finset.mem_sdiff]
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]; refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← Finset.sum_filter, ← Finset.sum_mul, sum_probReal_inter_eq_not_mem hB J hi]

/-- Conditional total-correlation identity for `(A \ B)_J` given `B_J`. -/
theorem sum_one_sub_mul_binEntropyTwo_sub_condEntropyRVTwo_eq {Ω α : Type*} [MeasurableSpace Ω]
    [DecidableEq α]
    {A B : Ω → Finset α} {P : Measure Ω} [IsProbabilityMeasure P] (hA : AEMeasurable A P)
    (hB : AEMeasurable B P) (hind : A ⟂ᵢ[P] B) (J : Finset α) :
    ∑ i ∈ J, (1 - P.real {ω | i ∈ B ω}) * binEntropyTwo (P.real {ω | i ∈ A ω}) -
        condEntropyRVTwo (setRestrict J (fun ω ↦ A ω \ B ω)) (setRestrict J B) P =
      ∑ U ∈ J.powerset, P.real {ω | B ω ∩ J = U} * totalCorr A P (J \ U) := by
  rw [sum_one_sub_mul_binEntropyTwo_eq_sum_powerset hB J,
    condEntropyRVTwo_setRestrict_sdiff_eq_sum hA hB hind J, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun U _ ↦ by rw [totalCorr_def, mul_sub]

/-- Exact projection remainder identity for independent random subsets `A, B` on any subset
`J : Finset α`. -/
theorem projection_remainder_eq {Ω α : Type*} [MeasurableSpace Ω] [Fintype α] [DecidableEq α]
    {A B : Ω → Finset α} {P : Measure Ω} [IsProbabilityMeasure P]
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) (hind : A ⟂ᵢ[P] B) (J : Finset α) :
    totalCorr (fun ω ↦ A ω \ B ω) P Finset.univ + setEnt B P J -
        ∑ i ∈ J, gEnt (P.real {ω | i ∈ A ω}) (P.real {ω | i ∈ B ω}) =
      (totalCorr (fun ω ↦ A ω \ B ω) P Finset.univ -
          totalCorr (fun ω ↦ A ω \ B ω) P J) +
        condEntropyRVTwo (setRestrict J B) (setRestrict J (fun ω ↦ A ω \ B ω)) P +
        ∑ U ∈ J.powerset, P.real {ω | B ω ∩ J = U} * totalCorr A P (J \ U) := by
  let Z : Ω → Finset α := fun ω ↦ A ω \ B ω
  have hZ : AEMeasurable Z P := aemeasurable_sdiff_finset hA hB
  have hg : ∑ i ∈ J, gEnt (P.real {ω | i ∈ A ω}) (P.real {ω | i ∈ B ω}) =
      (∑ i ∈ J, binEntropyTwo (P.real {ω | i ∈ Z ω})) -
        ∑ i ∈ J, (1 - P.real {ω | i ∈ B ω}) * binEntropyTwo (P.real {ω | i ∈ A ω}) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [gEnt_def, probReal_mem_sdiff_of_indepFun hB hind i]
  have hchain : setEnt B P J - setEnt Z P J =
      condEntropyRVTwo (setRestrict J B) (setRestrict J Z) P -
        condEntropyRVTwo (setRestrict J Z) (setRestrict J B) P := by
    have hBJ : AEMeasurable (setRestrict J B) P :=
      aemeasurable_setRestrict (aemeasurable_setCoord hB)
    have hZJ : AEMeasurable (setRestrict J Z) P :=
      aemeasurable_setRestrict (aemeasurable_setCoord hZ)
    have h1 := shannonEntropyRVTwo_prod_eq_left hBJ hZJ
    have h2 := shannonEntropyRVTwo_prod_eq_right hBJ hZJ
    rw [setEnt_eq_shannonEntropyRVTwo_setRestrict, setEnt_eq_shannonEntropyRVTwo_setRestrict]
    linarith
  have htcZ := totalCorr_def Z P J
  have hcond := sum_one_sub_mul_binEntropyTwo_sub_condEntropyRVTwo_eq hA hB hind J; linarith

/-- Each of the three remainder terms in `projection_remainder_eq` is nonnegative. -/
theorem projection_remainder_terms_nonneg {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    [DecidableEq α] {A B : Ω → Finset α} {P : Measure Ω} [IsProbabilityMeasure P]
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) (J : Finset α) :
    0 ≤ totalCorr (fun ω ↦ A ω \ B ω) P Finset.univ - totalCorr (fun ω ↦ A ω \ B ω) P J ∧
      0 ≤ condEntropyRVTwo (setRestrict J B) (setRestrict J (fun ω ↦ A ω \ B ω)) P ∧
      0 ≤ ∑ U ∈ J.powerset, P.real {ω | B ω ∩ J = U} * totalCorr A P (J \ U) :=
  ⟨sub_nonneg.mpr (totalCorr_le_totalCorr_univ
      (aemeasurable_setCoord (aemeasurable_sdiff_finset hA hB)) J),
    condEntropyRVTwo_nonneg _ _ P,
    Finset.sum_nonneg fun U _ ↦
      mul_nonneg measureReal_nonneg (totalCorr_nonneg (aemeasurable_setCoord hA) (J \ U))⟩

/-- Exact weighted projection remainder identity obtained by integrating `projection_remainder_eq`
over superlevel sets `J_u = {i | u < t i}` for `u ∈ [0, maxWeight t]`. -/
theorem weighted_projection_remainder_eq {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    [DecidableEq α] {A B : Ω → Finset α} {P : Measure Ω} [IsProbabilityMeasure P]
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) (hind : A ⟂ᵢ[P] B) {t : α → ℝ}
    (ht : ∀ i, t i ∈ Set.Icc 0 1) {n : ℕ} (π : Fin n ≃ α) (ht_anti : Antitone (t ∘ π)) :
    totalCorr (fun ω ↦ A ω \ B ω) P Finset.univ + ∑ i : α, t i * coordCondEnt π B P i -
        ∑ i : α, t i * gEnt (P.real {ω | i ∈ A ω}) (P.real {ω | i ∈ B ω}) =
      (1 - maxWeight t) * totalCorr (fun ω ↦ A ω \ B ω) P Finset.univ +
        ∫ u in (0 : ℝ)..maxWeight t,
          ((totalCorr (fun ω ↦ A ω \ B ω) P Finset.univ -
              totalCorr (fun ω ↦ A ω \ B ω) P (Finset.univ.filter fun i ↦ u < t i)) +
            condEntropyRVTwo (setRestrict (Finset.univ.filter fun i ↦ u < t i) B)
              (setRestrict (Finset.univ.filter fun i ↦ u < t i) (fun ω ↦ A ω \ B ω)) P +
            ∑ U ∈ (Finset.univ.filter fun i ↦ u < t i).powerset,
              P.real {ω | B ω ∩ (Finset.univ.filter fun i ↦ u < t i) = U} *
                totalCorr A P ((Finset.univ.filter fun i ↦ u < t i) \ U)) := by
  let Z : Ω → Finset α := fun ω ↦ A ω \ B ω
  let J : ℝ → Finset α := fun u ↦ Finset.univ.filter fun i ↦ u < t i
  let f1 : ℝ → ℝ := fun _ ↦ totalCorr Z P Finset.univ
  let f2 : ℝ → ℝ := fun u ↦ ∑ i ∈ J u, coordCondEnt π B P i
  let f3 : ℝ → ℝ := fun u ↦ ∑ i ∈ J u, gEnt (P.real {ω | i ∈ A ω}) (P.real {ω | i ∈ B ω})
  let b : ℝ := maxWeight t
  have hcongr : ∀ u : ℝ,
      ((totalCorr Z P Finset.univ - totalCorr Z P (J u)) +
          condEntropyRVTwo (setRestrict (J u) B) (setRestrict (J u) Z) P +
          ∑ U ∈ (J u).powerset, P.real {ω | B ω ∩ J u = U} * totalCorr A P (J u \ U)) =
        f1 u + f2 u - f3 u := fun u ↦ by
    rw [← projection_remainder_eq hA hB hind (J u),
      setEnt_filter_gt_eq_sum_coordCondEnt π (aemeasurable_setCoord hB) ht_anti u]
  rw [intervalIntegral.integral_congr fun u _ ↦ hcongr u]
  have hi1 : IntervalIntegrable f1 volume 0 b := intervalIntegrable_const
  have hi2 : IntervalIntegrable f2 volume 0 b :=
    intervalIntegrable_sum_filter_lt t (coordCondEnt π B P) 0 b
  have hi3 : IntervalIntegrable f3 volume 0 b :=
    intervalIntegrable_sum_filter_lt t
      (fun i ↦ gEnt (P.real {ω | i ∈ A ω}) (P.real {ω | i ∈ B ω})) 0 b
  rw [intervalIntegral.integral_sub (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2]
  have hint1 : (∫ u in (0 : ℝ)..b, f1 u) = b * totalCorr Z P Finset.univ := by
    simp [f1, sub_zero, smul_eq_mul]
  have hint2 : (∫ u in (0 : ℝ)..b, f2 u) = ∑ i : α, t i * coordCondEnt π B P i :=
    intervalIntegral_sum_filter_lt (fun i ↦ (ht i).1) (le_maxWeight t) (coordCondEnt π B P)
  have hint3 : (∫ u in (0 : ℝ)..b, f3 u) =
      ∑ i : α, t i * gEnt (P.real {ω | i ∈ A ω}) (P.real {ω | i ∈ B ω}) :=
    intervalIntegral_sum_filter_lt (fun i ↦ (ht i).1) (le_maxWeight t)
      (fun i ↦ gEnt (P.real {ω | i ∈ A ω}) (P.real {ω | i ∈ B ω}))
  rw [hint1, hint2, hint3]
  ring

/-- Projection bound for any subset `J : Finset α`:
`∑ i ∈ J, g(a_i, b_i) ≤ TC(A \ B) + H(B_J)`. -/
theorem projection_bound {Ω α : Type*} [MeasurableSpace Ω] [Fintype α] [DecidableEq α]
    {A B : Ω → Finset α} {P : Measure Ω} [IsProbabilityMeasure P]
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) (hind : A ⟂ᵢ[P] B) (J : Finset α) :
    ∑ i ∈ J, gEnt (P.real {ω | i ∈ A ω}) (P.real {ω | i ∈ B ω}) ≤
      totalCorr (fun ω ↦ A ω \ B ω) P Finset.univ + setEnt B P J := by
  obtain ⟨h1, h2, h3⟩ := projection_remainder_terms_nonneg hA hB J
  linarith [projection_remainder_eq hA hB hind J]

/-- Weighted projection bound for weights `t_i ∈ [0, 1]` ordered decreasingly by `π`:
`∑ i, t_i g(a_i, b_i) ≤ TC(A \ B) + ∑ i, t_i c_i^B`. -/
theorem weighted_projection_bound {Ω α : Type*} [MeasurableSpace Ω] [Fintype α] [DecidableEq α]
    {A B : Ω → Finset α} {P : Measure Ω} [IsProbabilityMeasure P]
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) (hind : A ⟂ᵢ[P] B) {t : α → ℝ}
    (ht : ∀ i, t i ∈ Set.Icc 0 1) {n : ℕ} (π : Fin n ≃ α) (ht_anti : Antitone (t ∘ π)) :
    ∑ i : α, t i * gEnt (P.real {ω | i ∈ A ω}) (P.real {ω | i ∈ B ω}) ≤
      totalCorr (fun ω ↦ A ω \ B ω) P Finset.univ + ∑ i : α, t i * coordCondEnt π B P i := by
  have hb_mem := maxWeight_mem_Icc ht
  have htc : 0 ≤ totalCorr (fun ω ↦ A ω \ B ω) P Finset.univ :=
    totalCorr_nonneg (aemeasurable_setCoord (aemeasurable_sdiff_finset hA hB)) Finset.univ
  have hlead : 0 ≤ (1 - maxWeight t) * totalCorr (fun ω ↦ A ω \ B ω) P Finset.univ :=
    mul_nonneg (sub_nonneg.mpr hb_mem.2) htc
  have hint_nn : 0 ≤ ∫ u in (0 : ℝ)..maxWeight t,
      ((totalCorr (fun ω ↦ A ω \ B ω) P Finset.univ -
          totalCorr (fun ω ↦ A ω \ B ω) P (Finset.univ.filter fun i ↦ u < t i)) +
        condEntropyRVTwo (setRestrict (Finset.univ.filter fun i ↦ u < t i) B)
          (setRestrict (Finset.univ.filter fun i ↦ u < t i) (fun ω ↦ A ω \ B ω)) P +
        ∑ U ∈ (Finset.univ.filter fun i ↦ u < t i).powerset,
          P.real {ω | B ω ∩ (Finset.univ.filter fun i ↦ u < t i) = U} *
            totalCorr A P ((Finset.univ.filter fun i ↦ u < t i) \ U)) := by
    refine intervalIntegral.integral_nonneg hb_mem.1 fun u _ ↦ ?_
    obtain ⟨h1, h2, h3⟩ :=
      projection_remainder_terms_nonneg hA hB (Finset.univ.filter fun i ↦ u < t i)
    linarith
  linarith [weighted_projection_remainder_eq hA hB hind ht π ht_anti]

end ProjectionRemainderAndBounds

/-! ### 3. Thresholded Recovering Potential Bound -/

section StrongVBound

private lemma coordCondEnt_uniformPairMeasure_swap {α : Type*} [Finite α] [DecidableEq α] {n : ℕ}
    (π : Fin n ≃ α) {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) (i : α) :
    coordCondEnt π fstSet (uniformPairMeasure h𝒜 hℬ) i =
      coordCondEnt π sndSet (uniformPairMeasure hℬ h𝒜) i := by
  rw [coordCondEnt_def, coordCondEnt_def, ← sndSet_comp_swap,
    setEnt_uniformPairMeasure_swap h𝒜 hℬ sndSet _,
    setEnt_uniformPairMeasure_swap h𝒜 hℬ sndSet _]

/-- Recovery-entropy identity for `Z = A \ B`:
`H(Z) = H(A) + ∑_{S ⊆ α} P(A = S) H(B_S)`. -/
theorem shannonEntropyRVTwo_diffZ_eq_add_sum {α : Type*} [Fintype α] [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty)
    (hrec : Finset.IsRecoveringPair 𝒜 ℬ) :
    shannonEntropyRVTwo diffZ (uniformPairMeasure h𝒜 hℬ) =
      shannonEntropyRVTwo fstSet (uniformPairMeasure h𝒜 hℬ) +
        ∑ S : Finset α, (uniformPairMeasure h𝒜 hℬ).real {ω | fstSet ω = S} *
          setEnt sndSet (uniformPairMeasure h𝒜 hℬ) S := by
  let P := uniformPairMeasure h𝒜 hℬ
  have hZ_eq : shannonEntropyRVTwo diffZ P =
      shannonEntropyRVTwo fstSet P + condEntropyRVTwo diffZ fstSet P := by
    rw [← shannonEntropyRVTwo_fstSet_diffZ h𝒜 hℬ hrec,
      shannonEntropyRVTwo_prod_eq_left measurable_fstSet.aemeasurable measurable_diffZ.aemeasurable]
  let φ : Finset α → Finset α → Finset α := fun B S ↦ S \ B
  have hφ_meas : Measurable (Function.uncurry φ) := measurable_snd.sdiff_finset measurable_fst
  have hcond : condEntropyRVTwo diffZ fstSet P =
      ∑ S : Finset α, P.real {ω | fstSet ω = S} * shannonEntropyRVTwo (fun ω ↦ S \ sndSet ω) P := by
    have hdiff_eq : diffZ = fun ω ↦ φ (sndSet ω) (fstSet ω) := by
      funext ω; rw [diffZ_def, fstSet_apply, sndSet_apply]
    rw [hdiff_eq]
    exact condEntropyRVTwo_fun_of_indepFun measurable_sndSet.aemeasurable
      measurable_fstSet.aemeasurable (indepFun_fstSet_sndSet h𝒜 hℬ).symm φ hφ_meas
  have hfiber : ∀ S : Finset α,
      shannonEntropyRVTwo (fun ω ↦ S \ sndSet ω) P = setEnt sndSet P S := fun S ↦ by
    let ι : (↥S → Bool) → Finset α := fun f ↦ S.filter fun i ↦ ∃ h : i ∈ S, f ⟨i, h⟩ = false
    have hι_inj : Function.Injective ι := fun f₁ f₂ hEq ↦ by
      ext j
      have hj := congrArg (j.1 ∈ ·) hEq
      simp only [ι, Finset.mem_filter, j.2, exists_true_left, true_and, eq_iff_iff] at hj
      cases h1 : f₁ j <;> cases h2 : f₂ j <;> simp_all
    have hcomp : (fun ω ↦ S \ sndSet ω) = ι ∘ setRestrict S sndSet := by
      ext ω i
      simp only [Function.comp_apply, ι, Finset.mem_filter, Finset.mem_sdiff, setRestrict_apply,
        setCoord_eq_false_iff]
      exact ⟨fun ⟨hiS, hiB⟩ ↦ ⟨hiS, hiS, hiB⟩, fun ⟨hiS, _, hiB⟩ ↦ ⟨hiS, hiB⟩⟩
    rw [hcomp, shannonEntropyRVTwo_comp_injective (aemeasurable_setRestrict (aemeasurable_setCoord
        measurable_sndSet.aemeasurable)) hι_inj Measurable.of_discrete,
      ← setEnt_eq_shannonEntropyRVTwo_setRestrict]
  rw [hZ_eq, hcond]; exact congrArg _ (Finset.sum_congr rfl fun S _ ↦ by rw [hfiber S])

/-- Recovery-entropy identity for `W = B \ A`:
`H(W) = H(B) + ∑_{S ⊆ α} P(B = S) H(A_S)`. -/
theorem shannonEntropyRVTwo_diffW_eq_add_sum {α : Type*} [Fintype α] [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty)
    (hrec : Finset.IsRecoveringPair 𝒜 ℬ) :
    shannonEntropyRVTwo diffW (uniformPairMeasure h𝒜 hℬ) =
      shannonEntropyRVTwo sndSet (uniformPairMeasure h𝒜 hℬ) +
        ∑ S : Finset α, (uniformPairMeasure h𝒜 hℬ).real {ω | sndSet ω = S} *
          setEnt fstSet (uniformPairMeasure h𝒜 hℬ) S := by
  have hswap := shannonEntropyRVTwo_diffZ_eq_add_sum hℬ h𝒜 hrec.symm
  rw [shannonEntropyRVTwo_uniformPairMeasure_swap h𝒜 hℬ diffZ, diffZ_comp_swap,
    shannonEntropyRVTwo_uniformPairMeasure_swap h𝒜 hℬ fstSet, fstSet_comp_swap] at hswap
  rw [hswap]; congr 1
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  rw [setEnt_uniformPairMeasure_swap h𝒜 hℬ sndSet S, sndSet_comp_swap,
    uniformPairMeasure_real_fstSet_eq hℬ h𝒜 S, uniformPairMeasure_real_sndSet_eq h𝒜 hℬ S]

private lemma sum_prob_fstSet_mem_eq_margProb {α : Type*} [Fintype α] [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) (i : α) :
    ∑ S : Finset α, (if i ∈ S then (uniformPairMeasure h𝒜 hℬ).real {ω | fstSet ω = S} else 0) =
      margProb 𝒜 i := by
  simp_rw [uniformPairMeasure_real_fstSet_eq h𝒜 hℬ]
  have h1 : (∑ S : Finset α, if i ∈ S then (if S ∈ 𝒜 then (#𝒜 : ℝ)⁻¹ else 0) else 0) =
      ∑ S ∈ 𝒜.filter (i ∈ ·), (#𝒜 : ℝ)⁻¹ := by
    rw [Finset.sum_filter]
    trans ∑ S : Finset α, if S ∈ 𝒜 then (if i ∈ S then (#𝒜 : ℝ)⁻¹ else 0) else 0
    · refine Finset.sum_congr rfl fun S _ ↦ ?_
      by_cases hi : i ∈ S <;> by_cases hS : S ∈ 𝒜 <;> simp [hi, hS]
    · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [h1, Finset.sum_const, nsmul_eq_mul, margProb_def, div_eq_mul_inv]

/-- Lower bound on `∑ S, P(A = S) H(B_S)` in terms of ordered coordinate conditional entropies
of `B`. -/
theorem sum_prob_setEnt_sndSet_ge {α : Type*} [Fintype α] [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) {n : ℕ} (π : Fin n ≃ α)
    (lam : ℝ) :
    lam * shannonEntropyRVTwo sndSet (uniformPairMeasure h𝒜 hℬ) +
        ∑ i : α, (margProb 𝒜 i - lam)⁺ *
          coordCondEnt π sndSet (uniformPairMeasure h𝒜 hℬ) i -
        ∑ i : α, (lam - margProb 𝒜 i)⁺ * binEntropyTwo (margProb ℬ i) ≤
      ∑ S : Finset α, (uniformPairMeasure h𝒜 hℬ).real {ω | fstSet ω = S} *
        setEnt sndSet (uniformPairMeasure h𝒜 hℬ) S := by
  let P := uniformPairMeasure h𝒜 hℬ
  have hB_coord : ∀ i, AEMeasurable (setCoord sndSet i) P :=
    aemeasurable_setCoord measurable_sndSet.aemeasurable
  have hstep1 : ∑ i : α, margProb 𝒜 i * coordCondEnt π sndSet P i ≤
      ∑ S : Finset α, P.real {ω | fstSet ω = S} * setEnt sndSet P S := by
    have hsum_swap : ∑ i : α, margProb 𝒜 i * coordCondEnt π sndSet P i =
        ∑ S : Finset α, P.real {ω | fstSet ω = S} * ∑ i ∈ S, coordCondEnt π sndSet P i := by
      have hterm : ∀ S : Finset α,
          P.real {ω | fstSet ω = S} * ∑ i ∈ S, coordCondEnt π sndSet P i =
            ∑ i : α, if i ∈ S then
              P.real {ω | fstSet ω = S} * coordCondEnt π sndSet P i else 0 := fun S ↦ by
        rw [Finset.mul_sum, ← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun i _ ↦ rfl; ext i; simp
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← sum_prob_fstSet_mem_eq_margProb h𝒜 hℬ i, Finset.sum_mul]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      dsimp only [P]; split_ifs <;> simp
    rw [hsum_swap]
    exact Finset.sum_le_sum fun S _ ↦
      mul_le_mul_of_nonneg_left (sum_coordCondEnt_le_setEnt π hB_coord S) measureReal_nonneg
  have hdecomp : ∑ i : α, margProb 𝒜 i * coordCondEnt π sndSet P i =
      lam * shannonEntropyRVTwo sndSet P +
        ∑ i : α, (margProb 𝒜 i - lam)⁺ * coordCondEnt π sndSet P i -
        ∑ i : α, (lam - margProb 𝒜 i)⁺ * coordCondEnt π sndSet P i := by
    have hterm : ∀ i : α, margProb 𝒜 i * coordCondEnt π sndSet P i =
        lam * coordCondEnt π sndSet P i +
          (margProb 𝒜 i - lam)⁺ * coordCondEnt π sndSet P i -
          (lam - margProb 𝒜 i)⁺ * coordCondEnt π sndSet P i := fun i ↦ by
      conv_lhs => rw [eq_add_posPart_sub_posPart (margProb 𝒜 i) lam]
      ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [sum_coordCondEnt_eq_setEnt_univ π hB_coord, setEnt_univ_sndSet h𝒜 hℬ,
      shannonEntropyRVTwo_sndSet h𝒜 hℬ]
  have hupper : ∑ i : α, (lam - margProb 𝒜 i)⁺ * coordCondEnt π sndSet P i ≤
      ∑ i : α, (lam - margProb 𝒜 i)⁺ * binEntropyTwo (margProb ℬ i) := by
    refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left ?_ (posPart_nonneg _)
    rw [← uniformPairMeasure_real_mem_sndSet h𝒜 hℬ i]
    exact coordCondEnt_le_binEntropyTwo π hB_coord i
  linarith

/-- Symmetric lower bound on `∑ S, P(B = S) H(A_S)` in terms of ordered coordinate conditional
entropies of `A`. -/
theorem sum_prob_setEnt_fstSet_ge {α : Type*} [Fintype α] [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) {n : ℕ} (σ : Fin n ≃ α)
    (lam : ℝ) :
    lam * shannonEntropyRVTwo fstSet (uniformPairMeasure h𝒜 hℬ) +
        ∑ i : α, (margProb ℬ i - lam)⁺ *
          coordCondEnt σ fstSet (uniformPairMeasure h𝒜 hℬ) i -
        ∑ i : α, (lam - margProb ℬ i)⁺ * binEntropyTwo (margProb 𝒜 i) ≤
      ∑ S : Finset α, (uniformPairMeasure h𝒜 hℬ).real {ω | sndSet ω = S} *
        setEnt fstSet (uniformPairMeasure h𝒜 hℬ) S := by
  have h := sum_prob_setEnt_sndSet_ge hℬ h𝒜 σ lam
  rw [shannonEntropyRVTwo_uniformPairMeasure_swap h𝒜 hℬ sndSet, sndSet_comp_swap] at h
  simp_rw [← coordCondEnt_uniformPairMeasure_swap σ h𝒜 hℬ] at h
  have hsum : ∑ S : Finset α, (uniformPairMeasure hℬ h𝒜).real {ω | fstSet ω = S} *
        setEnt sndSet (uniformPairMeasure hℬ h𝒜) S =
      ∑ S : Finset α, (uniformPairMeasure h𝒜 hℬ).real {ω | sndSet ω = S} *
        setEnt fstSet (uniformPairMeasure h𝒜 hℬ) S :=
    Finset.sum_congr rfl fun S _ ↦ by
      rw [uniformPairMeasure_real_fstSet_eq hℬ h𝒜 S, uniformPairMeasure_real_sndSet_eq h𝒜 hℬ S,
        setEnt_uniformPairMeasure_swap h𝒜 hℬ sndSet S, sndSet_comp_swap]
  rwa [hsum] at h

/-- Intermediate upper bound on `(1 + lam) * log₂ (|𝒜| |ℬ|)` in terms of the two weighted total
correlation plus conditional-entropy sums. -/
theorem one_add_mul_logb_card_mul_le_sub {α : Type*} [Fintype α] [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty)
    (hrec : Finset.IsRecoveringPair 𝒜 ℬ) {n m : ℕ} (π : Fin n ≃ α) (σ : Fin m ≃ α)
    (lam : ℝ) :
    (1 + lam) * Real.logb 2 ((#𝒜 : ℝ) * (#ℬ : ℝ)) ≤
      (∑ i : α, (binEntropyTwo (margProb 𝒜 i * (1 - margProb ℬ i)) +
          binEntropyTwo (margProb ℬ i * (1 - margProb 𝒜 i)) +
          (lam - margProb 𝒜 i)⁺ * binEntropyTwo (margProb ℬ i) +
          (lam - margProb ℬ i)⁺ * binEntropyTwo (margProb 𝒜 i))) -
        (totalCorr diffZ (uniformPairMeasure h𝒜 hℬ) Finset.univ +
          ∑ i : α, (margProb 𝒜 i - lam)⁺ *
            coordCondEnt π sndSet (uniformPairMeasure h𝒜 hℬ) i) -
        (totalCorr diffW (uniformPairMeasure h𝒜 hℬ) Finset.univ +
          ∑ i : α, (margProb ℬ i - lam)⁺ *
            coordCondEnt σ fstSet (uniformPairMeasure h𝒜 hℬ) i) := by
  let P := uniformPairMeasure h𝒜 hℬ
  have hZ_tc : shannonEntropyRVTwo diffZ P =
      (∑ i : α, binEntropyTwo (margProb 𝒜 i * (1 - margProb ℬ i))) -
        totalCorr diffZ P Finset.univ := by
    dsimp only [P]
    rw [totalCorr_def, setEnt_univ_eq_shannonEntropyRVTwo_finset measurable_diffZ.aemeasurable]
    simp_rw [uniformPairMeasure_real_mem_diffZ h𝒜 hℬ]; ring
  have hW_tc : shannonEntropyRVTwo diffW P =
      (∑ i : α, binEntropyTwo (margProb ℬ i * (1 - margProb 𝒜 i))) -
        totalCorr diffW P Finset.univ := by
    dsimp only [P]
    rw [totalCorr_def, setEnt_univ_eq_shannonEntropyRVTwo_finset measurable_diffW.aemeasurable]
    simp_rw [uniformPairMeasure_real_mem_diffW h𝒜 hℬ]; ring
  have hlog : Real.logb 2 ((#𝒜 : ℝ) * (#ℬ : ℝ)) =
      shannonEntropyRVTwo fstSet P + shannonEntropyRVTwo sndSet P := by
    rw [shannonEntropyRVTwo_fstSet h𝒜 hℬ, shannonEntropyRVTwo_sndSet h𝒜 hℬ,
      Real.logb_mul (Nat.cast_ne_zero.mpr h𝒜.card_ne_zero) (Nat.cast_ne_zero.mpr hℬ.card_ne_zero)]
  have hsum4 : ∑ i : α, (binEntropyTwo (margProb 𝒜 i * (1 - margProb ℬ i)) +
        binEntropyTwo (margProb ℬ i * (1 - margProb 𝒜 i)) +
        (lam - margProb 𝒜 i)⁺ * binEntropyTwo (margProb ℬ i) +
        (lam - margProb ℬ i)⁺ * binEntropyTwo (margProb 𝒜 i)) =
      (∑ i : α, binEntropyTwo (margProb 𝒜 i * (1 - margProb ℬ i))) +
        (∑ i : α, binEntropyTwo (margProb ℬ i * (1 - margProb 𝒜 i))) +
        (∑ i : α, (lam - margProb 𝒜 i)⁺ * binEntropyTwo (margProb ℬ i)) +
        (∑ i : α, (lam - margProb ℬ i)⁺ * binEntropyTwo (margProb 𝒜 i)) := by
    simp only [Finset.sum_add_distrib]
  rw [hlog, hsum4]
  linarith [shannonEntropyRVTwo_diffZ_eq_add_sum h𝒜 hℬ hrec,
    shannonEntropyRVTwo_diffW_eq_add_sum h𝒜 hℬ hrec,
    sum_prob_setEnt_sndSet_ge h𝒜 hℬ π lam, sum_prob_setEnt_fstSet_ge h𝒜 hℬ σ lam]

/-- Thresholded recovering-pair upper bound: for every `lam ≥ 0`,
`log₂ (|𝒜| |ℬ|) ≤ ∑ i, vHat lam (margProb 𝒜 i) (margProb ℬ i)`. -/
theorem logb_card_mul_le_sum_vHat {α : Type*} [Fintype α] [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty)
    (hrec : Finset.IsRecoveringPair 𝒜 ℬ) {lam : ℝ} (hlam : 0 ≤ lam) :
    Real.logb 2 ((#𝒜 : ℝ) * (#ℬ : ℝ)) ≤ ∑ i : α, vHat lam (margProb 𝒜 i) (margProb ℬ i) := by
  let t : α → ℝ := fun i ↦ (margProb 𝒜 i - lam)⁺
  let s : α → ℝ := fun i ↦ (margProb ℬ i - lam)⁺
  have ht : ∀ i, t i ∈ Set.Icc 0 1 := fun i ↦
    ⟨posPart_nonneg _, by dsimp only [t]; rw [posPart_def]
                          exact sup_le (by linarith [margProb_le_one h𝒜 i]) zero_le_one⟩
  have hs : ∀ i, s i ∈ Set.Icc 0 1 := fun i ↦
    ⟨posPart_nonneg _, by dsimp only [s]; rw [posPart_def]
                          exact sup_le (by linarith [margProb_le_one hℬ i]) zero_le_one⟩
  obtain ⟨π, hπ⟩ := exists_equiv_fin_antitone t
  obtain ⟨σ, hσ⟩ := exists_equiv_fin_antitone s
  have hp1 := weighted_projection_bound measurable_fstSet.aemeasurable
    measurable_sndSet.aemeasurable (indepFun_fstSet_sndSet h𝒜 hℬ) ht π hπ
  have hp2 := weighted_projection_bound measurable_sndSet.aemeasurable
    measurable_fstSet.aemeasurable (indepFun_fstSet_sndSet h𝒜 hℬ).symm hs σ hσ
  simp_rw [uniformPairMeasure_real_mem_fstSet h𝒜 hℬ, uniformPairMeasure_real_mem_sndSet h𝒜 hℬ]
    at hp1 hp2
  dsimp only [t, s] at hp1 hp2
  have hdiffZ_eq : (fun ω : Finset α × Finset α ↦ fstSet ω \ sndSet ω) = diffZ := by
    funext ω; rw [fstSet_apply, sndSet_apply, diffZ_def]
  have hdiffW_eq : (fun ω : Finset α × Finset α ↦ sndSet ω \ fstSet ω) = diffW := by
    funext ω; rw [fstSet_apply, sndSet_apply, diffW_def]
  rw [hdiffZ_eq] at hp1; rw [hdiffW_eq] at hp2
  have hup := one_add_mul_logb_card_mul_le_sub h𝒜 hℬ hrec π σ lam
  have hmul : (1 + lam) * Real.logb 2 ((#𝒜 : ℝ) * (#ℬ : ℝ)) ≤
      (1 + lam) * ∑ i : α, vHat lam (margProb 𝒜 i) (margProb ℬ i) := by
    rw [Finset.mul_sum]
    have hterm : ∀ i : α, (1 + lam) * vHat lam (margProb 𝒜 i) (margProb ℬ i) =
        (binEntropyTwo (margProb 𝒜 i * (1 - margProb ℬ i)) +
          binEntropyTwo (margProb ℬ i * (1 - margProb 𝒜 i)) +
          (lam - margProb 𝒜 i)⁺ * binEntropyTwo (margProb ℬ i) +
          (lam - margProb ℬ i)⁺ * binEntropyTwo (margProb 𝒜 i)) -
        (margProb 𝒜 i - lam)⁺ * gEnt (margProb 𝒜 i) (margProb ℬ i) -
        (margProb ℬ i - lam)⁺ * gEnt (margProb ℬ i) (margProb 𝒜 i) :=
      fun i ↦ one_add_mul_vHat hlam _ _
    simp_rw [hterm, Finset.sum_sub_distrib]
    linarith only [hp1, hp2, hup]
  exact (mul_le_mul_iff_right₀ (by linarith)).mp hmul

end StrongVBound

/-! ### 4. Conditional Remainder Lower Bound -/

section ConditionalLowerBound

/-- Marginal binary-entropy sum `Σ_Z = ∑ i, h(a_i (1 - b_i))`. -/
def sigmaZ {α : Type*} [Fintype α] [DecidableEq α] (𝒜 ℬ : Finset (Finset α)) : ℝ :=
  ∑ i : α, binEntropyTwo (margProb 𝒜 i * (1 - margProb ℬ i))

/-- Definitional unfolding of `sigmaZ`. -/
theorem sigmaZ_def {α : Type*} [Fintype α] [DecidableEq α] (𝒜 ℬ : Finset (Finset α)) :
    sigmaZ 𝒜 ℬ = ∑ i : α, binEntropyTwo (margProb 𝒜 i * (1 - margProb ℬ i)) := by rfl

/-- Marginal binary-entropy sum `Σ_W = ∑ i, h(b_i (1 - a_i))`. -/
def sigmaW {α : Type*} [Fintype α] [DecidableEq α] (𝒜 ℬ : Finset (Finset α)) : ℝ :=
  ∑ i : α, binEntropyTwo (margProb ℬ i * (1 - margProb 𝒜 i))

/-- Definitional unfolding of `sigmaW`. -/
theorem sigmaW_def {α : Type*} [Fintype α] [DecidableEq α] (𝒜 ℬ : Finset (Finset α)) :
    sigmaW 𝒜 ℬ = ∑ i : α, binEntropyTwo (margProb ℬ i * (1 - margProb 𝒜 i)) := by rfl

/-- Symmetry `sigmaW 𝒜 ℬ = sigmaZ ℬ 𝒜`. -/
theorem sigmaW_eq_sigmaZ_swap {α : Type*} [Fintype α] [DecidableEq α] (𝒜 ℬ : Finset (Finset α)) :
    sigmaW 𝒜 ℬ = sigmaZ ℬ 𝒜 := by rfl

private lemma condEntropyRVTwo_congr_right {Ω E F : Type*} [MeasurableSpace Ω] [Fintype E]
    [MeasurableSpace E] [Fintype F] [MeasurableSpace F] {P : Measure Ω} (U : Ω → E)
    {V₁ V₂ : Ω → F} (hV : V₁ =ᵐ[P] V₂) :
    condEntropyRVTwo U V₁ P = condEntropyRVTwo U V₂ P := by
  rw [condEntropyRVTwo_def, condEntropyRVTwo_def, condEntropyRVReal_def, condEntropyRVReal_def]
  have hae : (fun ω ↦ (U ω, V₁ ω)) =ᵐ[P] (fun ω ↦ (U ω, V₂ ω)) := by
    filter_upwards [hV] with ω hω; rw [hω]
  rw [Measure.map_congr hae]

private lemma condEntropyRVTwo_sndSet_diffZ_eq {α : Type*} [Fintype α] [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty)
    (hrec : Finset.IsRecoveringPair 𝒜 ℬ) :
    condEntropyRVTwo sndSet diffZ (uniformPairMeasure h𝒜 hℬ) =
      Real.logb 2 ((#𝒜 : ℝ) * (#ℬ : ℝ)) - shannonEntropyRVTwo diffZ (uniformPairMeasure h𝒜 hℬ) := by
  have hAB : AEMeasurable (fun ω ↦ (fstSet ω, sndSet ω)) (uniformPairMeasure h𝒜 hℬ) :=
    measurable_fstSet.aemeasurable.prodMk measurable_sndSet.aemeasurable
  have hZ : AEMeasurable diffZ (uniformPairMeasure h𝒜 hℬ) := measurable_diffZ.aemeasurable
  have hdetZ :
      condEntropyRVTwo diffZ (fun ω ↦ (fstSet ω, sndSet ω))
        (uniformPairMeasure h𝒜 hℬ) = 0 := by
    have heq : diffZ = (fun p : Finset α × Finset α ↦ p.1 \ p.2) ∘
        fun ω ↦ (fstSet ω, sndSet ω) := by
      funext ω; rw [Function.comp_apply, fstSet_apply, sndSet_apply, diffZ_def]
    rw [heq]
    exact condEntropyRVTwo_comp_self (measurable_fst.sdiff_finset measurable_snd) hAB
  have hjoint :
      shannonEntropyRVTwo (fun ω ↦ ((fstSet ω, sndSet ω), diffZ ω)) (uniformPairMeasure h𝒜 hℬ) =
      Real.logb 2 ((#𝒜 : ℝ) * (#ℬ : ℝ)) := by
    rw [shannonEntropyRVTwo_prod_eq_left hAB hZ, hdetZ, add_zero,
      shannonEntropyRVTwo_pair_fstSet_sndSet h𝒜 hℬ]
  have hzeroA :
      condEntropyRVTwo fstSet (fun ω ↦ (sndSet ω, diffZ ω)) (uniformPairMeasure h𝒜 hℬ) = 0 :=
    le_antisymm ((condEntropyRVTwo_prod_right_le measurable_fstSet.aemeasurable
        measurable_sndSet.aemeasurable hZ).trans_eq
        (condEntropyRVTwo_fstSet_diffZ_eq_zero h𝒜 hℬ hrec))
      (condEntropyRVTwo_nonneg _ _ (uniformPairMeasure h𝒜 hℬ))
  have hcond : condEntropyRVTwo (fun ω ↦ (fstSet ω, sndSet ω)) diffZ (uniformPairMeasure h𝒜 hℬ) =
      condEntropyRVTwo sndSet diffZ (uniformPairMeasure h𝒜 hℬ) := by
    rw [condEntropyRVTwo_prod_left measurable_fstSet.aemeasurable measurable_sndSet.aemeasurable hZ,
      hzeroA, add_zero]
  rw [shannonEntropyRVTwo_prod_eq_right hAB hZ, hcond] at hjoint; linarith only [hjoint]

private lemma condEntropyRVTwo_setRestrict_compl_sndSet_diffZ_le {α : Type*} [Fintype α]
    [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty)
    (hrec : Finset.IsRecoveringPair 𝒜 ℬ) (J : Finset α) :
    condEntropyRVTwo (setRestrict Jᶜ sndSet) diffZ (uniformPairMeasure h𝒜 hℬ) ≤
      ∑ i ∈ Jᶜ, (1 - margProb 𝒜 i) * binEntropyTwo (margProb ℬ i) := by
  have hB : AEMeasurable (setRestrict Jᶜ sndSet) (uniformPairMeasure h𝒜 hℬ) :=
    aemeasurable_setRestrict (aemeasurable_setCoord measurable_sndSet.aemeasurable)
  have hA : AEMeasurable fstSet (uniformPairMeasure h𝒜 hℬ) := measurable_fstSet.aemeasurable
  have hZ : AEMeasurable diffZ (uniformPairMeasure h𝒜 hℬ) := measurable_diffZ.aemeasurable
  let g : Finset α → Finset α × Finset α := fun z ↦ (recoverLeft h𝒜 hℬ z, z)
  have hae : (fun ω ↦ (fstSet ω, diffZ ω)) =ᵐ[uniformPairMeasure h𝒜 hℬ] g ∘ diffZ := by
    filter_upwards [ae_fstSet_eq_recoverLeft_diffZ h𝒜 hℬ hrec] with ω hω
    exact Prod.ext hω rfl
  have hstep1 : condEntropyRVTwo (setRestrict Jᶜ sndSet) diffZ (uniformPairMeasure h𝒜 hℬ) ≤
      condEntropyRVTwo (setRestrict Jᶜ sndSet) (fun ω ↦ (fstSet ω, diffZ ω))
        (uniformPairMeasure h𝒜 hℬ) := by
    rw [condEntropyRVTwo_congr_right (setRestrict Jᶜ sndSet) hae]
    exact condEntropyRVTwo_le_comp_right hB hZ ((measurable_recoverLeft h𝒜 hℬ).prodMk measurable_id)
  let M : Finset α × Finset α → (↥Jᶜ → Bool) :=
    fun ω i ↦ decide (i.1 ∉ fstSet ω) && decide (i.1 ∈ sndSet ω)
  have hM : AEMeasurable M (uniformPairMeasure h𝒜 hℬ) := by
    refine AEMeasurable.of_eval fun i ↦ ?_
    have heq : (fun ω ↦ M ω i) =
        fun ω ↦ !(setCoord fstSet i.1 ω) && setCoord sndSet i.1 ω := by
      ext ω; by_cases h : i.1 ∈ ω.1 <;> simp [M, setCoord_def, h]
    rw [heq]
    exact (Measurable.of_discrete (f := fun b : Bool × Bool ↦ !b.1 && b.2)).comp_aemeasurable
      ((aemeasurable_setCoord hA i.1).prodMk
        (aemeasurable_setCoord measurable_sndSet.aemeasurable i.1))
  let ψ : (↥Jᶜ → Bool) × (Finset α × Finset α) → (↥Jᶜ → Bool) × (Finset α × Finset α) :=
    fun p ↦ (fun i ↦ if i.1 ∈ p.2.1 then !(decide (i.1 ∈ p.2.2)) else p.1 i, p.2)
  have hψ : Measurable ψ := by
    refine Measurable.prodMk (measurable_pi_iff.mpr fun i ↦ ?_) measurable_snd
    exact Measurable.ite
      ((measurableSet_mem_finset i.1).preimage (measurable_fst.comp measurable_snd))
      (Measurable.of_discrete.comp
        ((measurable_decide_mem i.1).comp (measurable_snd.comp measurable_snd)))
      ((measurable_pi_apply i).comp measurable_fst)
  have hcomp_ψ : (fun ω ↦ (setRestrict Jᶜ sndSet ω, (fstSet ω, diffZ ω))) =
      ψ ∘ (fun ω ↦ (M ω, (fstSet ω, diffZ ω))) := by
    funext ω; refine Prod.ext ?_ rfl; funext i
    by_cases h1 : i.1 ∈ ω.1 <;> by_cases h2 : i.1 ∈ ω.2 <;>
      simp [ψ, M, setRestrict_apply, setCoord_def, diffZ_def, h1, h2]
  have hstep2 : condEntropyRVTwo (setRestrict Jᶜ sndSet) (fun ω ↦ (fstSet ω, diffZ ω))
        (uniformPairMeasure h𝒜 hℬ) ≤
      condEntropyRVTwo M (fun ω ↦ (fstSet ω, diffZ ω)) (uniformPairMeasure h𝒜 hℬ) := by
    have hent := shannonEntropyRVTwo_comp_le (hM.prodMk (hA.prodMk hZ)) hψ
    rw [← hcomp_ψ, shannonEntropyRVTwo_prod_eq_right hB (hA.prodMk hZ),
      shannonEntropyRVTwo_prod_eq_right hM (hA.prodMk hZ)] at hent; linarith only [hent]
  have hstep3 : condEntropyRVTwo M (fun ω ↦ (fstSet ω, diffZ ω)) (uniformPairMeasure h𝒜 hℬ) ≤
      condEntropyRVTwo M fstSet (uniformPairMeasure h𝒜 hℬ) :=
    condEntropyRVTwo_prod_left_le hM hA hZ
  let φ : Finset α → Finset α → (↥Jᶜ → Bool) :=
    fun B S i ↦ decide (i.1 ∉ S) && decide (i.1 ∈ B)
  have hφ_meas : Measurable (Function.uncurry φ) := by
    rw [measurable_pi_iff]; intro i
    exact (Measurable.of_discrete (f := fun b : Bool × Bool ↦ b.1 && b.2)).comp
      (((measurable_decide_notMem i.1).comp measurable_snd).prodMk
        ((measurable_decide_mem i.1).comp measurable_fst))
  have hstep4 : condEntropyRVTwo M fstSet (uniformPairMeasure h𝒜 hℬ) =
      ∑ S : Finset α, (uniformPairMeasure h𝒜 hℬ).real {ω | fstSet ω = S} *
        setEnt sndSet (uniformPairMeasure h𝒜 hℬ) (Jᶜ \ S) := by
    change condEntropyRVTwo (fun ω ↦ φ (sndSet ω) (fstSet ω)) fstSet (uniformPairMeasure h𝒜 hℬ) = _
    rw [condEntropyRVTwo_fun_of_indepFun measurable_sndSet.aemeasurable hA
      (indepFun_fstSet_sndSet h𝒜 hℬ).symm φ hφ_meas]
    refine Finset.sum_congr rfl fun S _ ↦ congrArg _ ?_
    let ι : (↥(Jᶜ \ S) → Bool) → (↥Jᶜ → Bool) := fun f i ↦
      if h : i.1 ∈ S then false else f ⟨i.1, Finset.mem_sdiff.mpr ⟨i.2, h⟩⟩
    have hι_inj : Function.Injective ι := fun f₁ f₂ hEq ↦ by
      ext j; have hj := congrFun hEq ⟨j.1, (Finset.mem_sdiff.mp j.2).1⟩
      simpa [ι, (Finset.mem_sdiff.mp j.2).2] using hj
    have hcomp_S : (fun ω ↦ φ (sndSet ω) S) = ι ∘ setRestrict (Jᶜ \ S) sndSet := by
      funext ω i
      by_cases hi : i.1 ∈ S
      · simp [φ, ι, hi]
      · by_cases h2 : i.1 ∈ ω.2 <;> simp [φ, ι, hi, h2, setRestrict_apply, setCoord_def]
    rw [hcomp_S, shannonEntropyRVTwo_comp_injective (aemeasurable_setRestrict (aemeasurable_setCoord
        measurable_sndSet.aemeasurable)) hι_inj Measurable.of_discrete,
      ← setEnt_eq_shannonEntropyRVTwo_setRestrict]
  have hstep5 : ∑ S : Finset α, (uniformPairMeasure h𝒜 hℬ).real {ω | fstSet ω = S} *
        setEnt sndSet (uniformPairMeasure h𝒜 hℬ) (Jᶜ \ S) ≤
      ∑ i ∈ Jᶜ, (1 - margProb 𝒜 i) * binEntropyTwo (margProb ℬ i) := by
    have hsub : ∀ S : Finset α, (uniformPairMeasure h𝒜 hℬ).real {ω | fstSet ω = S} *
          setEnt sndSet (uniformPairMeasure h𝒜 hℬ) (Jᶜ \ S) ≤
        (uniformPairMeasure h𝒜 hℬ).real {ω | fstSet ω = S} *
          ∑ i ∈ Jᶜ \ S, binEntropyTwo (margProb ℬ i) := fun S ↦ by
      refine mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
      simp_rw [← uniformPairMeasure_real_mem_sndSet h𝒜 hℬ]
      exact setEnt_le_sum_singleton (aemeasurable_setCoord measurable_sndSet.aemeasurable) (Jᶜ \ S)
    have hswap : ∑ S : Finset α, (uniformPairMeasure h𝒜 hℬ).real {ω | fstSet ω = S} *
          ∑ i ∈ Jᶜ \ S, binEntropyTwo (margProb ℬ i) =
        ∑ i ∈ Jᶜ, (1 - margProb 𝒜 i) * binEntropyTwo (margProb ℬ i) := by
      have hterm : ∀ S : Finset α,
          (uniformPairMeasure h𝒜 hℬ).real {ω | fstSet ω = S} *
              ∑ i ∈ Jᶜ \ S, binEntropyTwo (margProb ℬ i) =
            ∑ i ∈ Jᶜ, if i ∉ S then
              (uniformPairMeasure h𝒜 hℬ).real {ω | fstSet ω = S} *
                binEntropyTwo (margProb ℬ i) else 0 :=
        fun S ↦ by
          rw [Finset.mul_sum, ← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun i _ ↦ rfl; ext i; simp [Finset.mem_sdiff]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsum_ite : (∑ S : Finset α, if i ∉ S then
            (uniformPairMeasure h𝒜 hℬ).real {ω | fstSet ω = S} *
              binEntropyTwo (margProb ℬ i) else 0) =
          (∑ S : Finset α, if i ∉ S then
            (uniformPairMeasure h𝒜 hℬ).real {ω | fstSet ω = S} else 0) *
            binEntropyTwo (margProb ℬ i) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun S _ ↦ by split_ifs <;> ring
      have hprob_not : (∑ S : Finset α, if i ∉ S then
            (uniformPairMeasure h𝒜 hℬ).real {ω | fstSet ω = S} else 0) = 1 - margProb 𝒜 i := by
        simp_rw [uniformPairMeasure_real_fstSet_eq h𝒜 hℬ]
        have h1 : (∑ S : Finset α, if i ∉ S then (if S ∈ 𝒜 then (#𝒜 : ℝ)⁻¹ else 0) else 0) =
            ∑ S ∈ 𝒜.filter (i ∉ ·), (#𝒜 : ℝ)⁻¹ := by
          rw [Finset.sum_filter]
          trans ∑ S : Finset α, if S ∈ 𝒜 then (if i ∉ S then (#𝒜 : ℝ)⁻¹ else 0) else 0
          · refine Finset.sum_congr rfl fun S _ ↦ ?_
            by_cases hi : i ∈ S <;> by_cases hS : S ∈ 𝒜 <;> simp [hi, hS]
          · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
        have hcard : (#(𝒜.filter (i ∉ ·)) : ℝ) + (#(𝒜.filter (i ∈ ·)) : ℝ) = (#𝒜 : ℝ) := by
          norm_cast; rw [add_comm]; exact Finset.card_filter_add_card_filter_not _
        have hne : (#𝒜 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h𝒜.card_ne_zero
        rw [h1, Finset.sum_const, nsmul_eq_mul, margProb_def]; field_simp [hne]; linarith
      rw [hsum_ite, hprob_not]
    exact (Finset.sum_le_sum fun S _ ↦ hsub S).trans_eq hswap
  exact ((hstep1.trans hstep2).trans hstep3).trans (hstep4.trans_le hstep5)

private lemma shannonEntropyRVTwo_diffZ_le_sigmaZ {α : Type*} [Fintype α] [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty) :
    shannonEntropyRVTwo diffZ (uniformPairMeasure h𝒜 hℬ) ≤ sigmaZ 𝒜 ℬ := by
  rw [← setEnt_univ_eq_shannonEntropyRVTwo_finset measurable_diffZ.aemeasurable, sigmaZ_def]
  simp_rw [← uniformPairMeasure_real_mem_diffZ h𝒜 hℬ]
  exact setEnt_le_sum_singleton (aemeasurable_setCoord measurable_diffZ.aemeasurable) Finset.univ

private lemma condEntropyRVTwo_finset_split_compl_eq {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    [DecidableEq α] (X Z : Ω → Finset α) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hZ : AEMeasurable Z P) (J : Finset α) :
    condEntropyRVTwo X Z P =
      condEntropyRVTwo (setRestrict J X) Z P +
        condEntropyRVTwo (setRestrict Jᶜ X) (fun ω ↦ (setRestrict J X ω, Z ω)) P := by
  have hXJ : AEMeasurable (setRestrict J X) P :=
    aemeasurable_setRestrict (aemeasurable_setCoord hX)
  have hXJc : AEMeasurable (setRestrict Jᶜ X) P :=
    aemeasurable_setRestrict (aemeasurable_setCoord hX)
  let ι : Finset α × Finset α → ((↥Jᶜ → Bool) × (↥J → Bool)) × Finset α :=
    fun p ↦ ((fun i : ↥Jᶜ ↦ decide (i.1 ∈ p.1), fun i : ↥J ↦ decide (i.1 ∈ p.1)), p.2)
  have hι_inj : Function.Injective ι := fun ⟨A₁, B₁⟩ ⟨A₂, B₂⟩ hEq ↦ by
    have hfst := (Prod.ext_iff.mp hEq).1
    refine Prod.ext (Finset.ext fun a ↦ ?_) (Prod.ext_iff.mp hEq).2
    by_cases ha : a ∈ J
    · simpa [ι] using congrFun (Prod.ext_iff.mp hfst).2 ⟨a, ha⟩
    · simpa [ι] using congrFun (Prod.ext_iff.mp hfst).1 ⟨a, Finset.mem_compl.mpr ha⟩
  have hι_meas : Measurable ι :=
    (((measurable_pi_iff.mpr fun i : ↥Jᶜ ↦ measurable_decide_mem i.1).comp measurable_fst).prodMk
      ((measurable_pi_iff.mpr fun i : ↥J ↦ measurable_decide_mem i.1).comp
        measurable_fst)).prodMk measurable_snd
  have hent := shannonEntropyRVTwo_comp_injective (hX.prodMk hZ) hι_inj hι_meas
  have hι_eq : ι ∘ (fun ω ↦ (X ω, Z ω)) =
      fun ω ↦ ((setRestrict Jᶜ X ω, setRestrict J X ω), Z ω) := by
    funext ω
    refine Prod.ext (Prod.ext ?_ ?_) rfl
    · funext i; simp [ι, setRestrict_apply, setCoord_def]
    · funext i; simp [ι, setRestrict_apply, setCoord_def]
  rw [hι_eq] at hent
  rw [shannonEntropyRVTwo_prod_eq_right (hXJc.prodMk hXJ) hZ,
    shannonEntropyRVTwo_prod_eq_right hX hZ] at hent
  rw [← condEntropyRVTwo_prod_left hXJc hXJ hZ]; linarith only [hent]

private lemma condEntropyRVTwo_finset_split_compl_le {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    [DecidableEq α] (X Z : Ω → Finset α) (P : Measure Ω) [IsProbabilityMeasure P]
    (hX : AEMeasurable X P) (hZ : AEMeasurable Z P) (J : Finset α) :
    condEntropyRVTwo X Z P ≤
      condEntropyRVTwo (setRestrict J X) (setRestrict J Z) P +
        condEntropyRVTwo (setRestrict Jᶜ X) Z P := by
  have hXJ : AEMeasurable (setRestrict J X) P :=
    aemeasurable_setRestrict (aemeasurable_setCoord hX)
  have hXJc : AEMeasurable (setRestrict Jᶜ X) P :=
    aemeasurable_setRestrict (aemeasurable_setCoord hX)
  have hdrop : condEntropyRVTwo (setRestrict Jᶜ X) (fun ω ↦ (setRestrict J X ω, Z ω)) P ≤
      condEntropyRVTwo (setRestrict Jᶜ X) Z P :=
    condEntropyRVTwo_prod_right_le hXJc hXJ hZ
  have hproj : condEntropyRVTwo (setRestrict J X) Z P ≤
      condEntropyRVTwo (setRestrict J X) (setRestrict J Z) P := by
    have h := condEntropyRVTwo_le_comp_right hXJ hZ (measurable_setRestrict_map J)
    have heq :
        (fun S : Finset α ↦ fun k : ↥J ↦ decide (k.1 ∈ S)) ∘ Z = setRestrict J Z := by
      funext ω k; rw [Function.comp_apply, setRestrict_apply, setCoord_def]
    rwa [heq] at h
  rw [condEntropyRVTwo_finset_split_compl_eq X Z P hX hZ J]; exact add_le_add hproj hdrop

/-- Lower bound on `H(B_J | Z_J)` for any subset `J : Finset α`:
`[log₂ (|𝒜| |ℬ|) - Σ_Z - ∑_{i ∉ J} (1 - a_i) h(b_i)]_+ ≤ H(B_J | Z_J)`. -/
theorem condEntropyRVTwo_setRestrict_sndSet_diffZ_ge {α : Type*} [Fintype α] [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty)
    (hrec : Finset.IsRecoveringPair 𝒜 ℬ) (J : Finset α) :
    (Real.logb 2 ((#𝒜 : ℝ) * (#ℬ : ℝ)) - sigmaZ 𝒜 ℬ -
        ∑ i ∈ Jᶜ, (1 - margProb 𝒜 i) * binEntropyTwo (margProb ℬ i))⁺ ≤
      condEntropyRVTwo (setRestrict J sndSet) (setRestrict J diffZ) (uniformPairMeasure h𝒜 hℬ) := by
  have h1 := condEntropyRVTwo_sndSet_diffZ_eq h𝒜 hℬ hrec
  have h2 := condEntropyRVTwo_setRestrict_compl_sndSet_diffZ_le h𝒜 hℬ hrec J
  have h3 := shannonEntropyRVTwo_diffZ_le_sigmaZ h𝒜 hℬ
  have hsplit := condEntropyRVTwo_finset_split_compl_le sndSet diffZ (uniformPairMeasure h𝒜 hℬ)
    measurable_sndSet.aemeasurable measurable_diffZ.aemeasurable J
  have hlin : Real.logb 2 ((#𝒜 : ℝ) * (#ℬ : ℝ)) - sigmaZ 𝒜 ℬ -
      ∑ i ∈ Jᶜ, (1 - margProb 𝒜 i) * binEntropyTwo (margProb ℬ i) ≤
      condEntropyRVTwo (setRestrict J sndSet) (setRestrict J diffZ) (uniformPairMeasure h𝒜 hℬ) :=
    calc Real.logb 2 ((#𝒜 : ℝ) * (#ℬ : ℝ)) - sigmaZ 𝒜 ℬ -
          ∑ i ∈ Jᶜ, (1 - margProb 𝒜 i) * binEntropyTwo (margProb ℬ i)
      _ ≤ Real.logb 2 ((#𝒜 : ℝ) * (#ℬ : ℝ)) - shannonEntropyRVTwo diffZ (uniformPairMeasure h𝒜 hℬ) -
            condEntropyRVTwo (setRestrict Jᶜ sndSet) diffZ (uniformPairMeasure h𝒜 hℬ) :=
          sub_le_sub (sub_le_sub_left h3 _) h2
      _ = condEntropyRVTwo sndSet diffZ (uniformPairMeasure h𝒜 hℬ) -
            condEntropyRVTwo (setRestrict Jᶜ sndSet) diffZ (uniformPairMeasure h𝒜 hℬ) := by rw [h1]
      _ ≤ condEntropyRVTwo (setRestrict J sndSet) (setRestrict J diffZ)
            (uniformPairMeasure h𝒜 hℬ) :=
          sub_le_iff_le_add.mpr hsplit
  rw [posPart_def]; exact sup_le hlin (condEntropyRVTwo_nonneg _ _ _)

/-- Symmetric lower bound on `H(A_J | W_J)` for any subset `J : Finset α`:
`[log₂ (|𝒜| |ℬ|) - Σ_W - ∑_{i ∉ J} (1 - b_i) h(a_i)]_+ ≤ H(A_J | W_J)`. -/
theorem condEntropyRVTwo_setRestrict_fstSet_diffW_ge {α : Type*} [Fintype α] [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty)
    (hrec : Finset.IsRecoveringPair 𝒜 ℬ) (J : Finset α) :
    (Real.logb 2 ((#𝒜 : ℝ) * (#ℬ : ℝ)) - sigmaW 𝒜 ℬ -
        ∑ i ∈ Jᶜ, (1 - margProb ℬ i) * binEntropyTwo (margProb 𝒜 i))⁺ ≤
      condEntropyRVTwo (setRestrict J fstSet) (setRestrict J diffW) (uniformPairMeasure h𝒜 hℬ) := by
  have h := condEntropyRVTwo_setRestrict_sndSet_diffZ_ge hℬ h𝒜 hrec.symm J
  rw [mul_comm (#ℬ : ℝ) (#𝒜 : ℝ), ← sigmaW_eq_sigmaZ_swap] at h
  rwa [condEntropyRVTwo_uniformPairMeasure_swap h𝒜 hℬ (setRestrict J sndSet)
    (setRestrict J diffZ), setRestrict_comp, setRestrict_comp, sndSet_comp_swap,
    diffZ_comp_swap] at h

end ConditionalLowerBound

/-! ### 5. Integrated Excess Bound and Two-Parameter `W`-Bound -/

section IntegratedAndWBound

private lemma integral_filter_le_remainder {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    [DecidableEq α] {A B : Ω → Finset α} {P : Measure Ω} [IsProbabilityMeasure P]
    (hA : AEMeasurable A P) (hB : AEMeasurable B P) (hind : A ⟂ᵢ[P] B) {t : α → ℝ}
    (ht : ∀ i, t i ∈ Set.Icc 0 1) {n : ℕ} (π : Fin n ≃ α) (ht_anti : Antitone (t ∘ π))
    {lhs : Finset α → ℝ}
    (hcond : ∀ J,
      lhs J ≤ condEntropyRVTwo (setRestrict J B) (setRestrict J (fun ω ↦ A ω \ B ω)) P) :
    (∫ u in (0 : ℝ)..maxWeight t, lhs (Finset.univ.filter fun i ↦ u < t i)) ≤
      totalCorr (fun ω ↦ A ω \ B ω) P Finset.univ + ∑ i : α, t i * coordCondEnt π B P i -
        ∑ i : α, t i * gEnt (P.real {ω | i ∈ A ω}) (P.real {ω | i ∈ B ω}) := by
  have ht_max := maxWeight_mem_Icc ht
  have hlead : 0 ≤ (1 - maxWeight t) * totalCorr (fun ω ↦ A ω \ B ω) P Finset.univ :=
    mul_nonneg (sub_nonneg.mpr ht_max.2)
      (totalCorr_nonneg (aemeasurable_setCoord (aemeasurable_sdiff_finset hA hB)) Finset.univ)
  have hmono : (∫ u in (0 : ℝ)..maxWeight t, lhs (Finset.univ.filter fun i ↦ u < t i)) ≤
      ∫ u in (0 : ℝ)..maxWeight t,
        ((totalCorr (fun ω ↦ A ω \ B ω) P Finset.univ -
            totalCorr (fun ω ↦ A ω \ B ω) P (Finset.univ.filter fun i ↦ u < t i)) +
          condEntropyRVTwo (setRestrict (Finset.univ.filter fun i ↦ u < t i) B)
            (setRestrict (Finset.univ.filter fun i ↦ u < t i) (fun ω ↦ A ω \ B ω)) P +
          ∑ U ∈ (Finset.univ.filter fun i ↦ u < t i).powerset,
            P.real {ω | B ω ∩ (Finset.univ.filter fun i ↦ u < t i) = U} *
              totalCorr A P ((Finset.univ.filter fun i ↦ u < t i) \ U)) := by
    refine intervalIntegral.integral_mono_on ht_max.1
      (intervalIntegrable_comp_filter_lt lhs t 0 (maxWeight t))
      (intervalIntegrable_comp_filter_lt
        (fun U ↦ (totalCorr (fun ω ↦ A ω \ B ω) P Finset.univ -
            totalCorr (fun ω ↦ A ω \ B ω) P U) +
          condEntropyRVTwo (setRestrict U B) (setRestrict U (fun ω ↦ A ω \ B ω)) P +
          ∑ V ∈ U.powerset, P.real {ω | B ω ∩ U = V} * totalCorr A P (U \ V))
        t 0 (maxWeight t))
      fun u _ ↦ ?_
    obtain ⟨h1, _, h3⟩ :=
      projection_remainder_terms_nonneg hA hB (Finset.univ.filter fun i ↦ u < t i)
    linarith [hcond (Finset.univ.filter fun i ↦ u < t i)]
  linarith [weighted_projection_remainder_eq hA hB hind ht π ht_anti]

/-- Integrated excess lower bound: `(1 + λ) (∑ V̂_λ - log₂ T)` dominates the sum of the two
integrated positive-part remainder bounds over `u ∈ [0, t_max]` and `u ∈ [0, s_max]`. -/
theorem integrated_excess_bound {α : Type*} [Fintype α] [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty)
    (hrec : Finset.IsRecoveringPair 𝒜 ℬ) {lam : ℝ} (hlam : 0 ≤ lam) :
    (∫ u in (0 : ℝ)..maxWeight (fun i ↦ (margProb 𝒜 i - lam)⁺),
        (Real.logb 2 ((#𝒜 : ℝ) * (#ℬ : ℝ)) - sigmaZ 𝒜 ℬ -
          ∑ i ∈ (Finset.univ.filter fun j ↦ u < (margProb 𝒜 j - lam)⁺)ᶜ,
            (1 - margProb 𝒜 i) * binEntropyTwo (margProb ℬ i))⁺) +
      (∫ u in (0 : ℝ)..maxWeight (fun i ↦ (margProb ℬ i - lam)⁺),
        (Real.logb 2 ((#𝒜 : ℝ) * (#ℬ : ℝ)) - sigmaW 𝒜 ℬ -
          ∑ i ∈ (Finset.univ.filter fun j ↦ u < (margProb ℬ j - lam)⁺)ᶜ,
            (1 - margProb ℬ i) * binEntropyTwo (margProb 𝒜 i))⁺) ≤
      (1 + lam) * ((∑ i : α, vHat lam (margProb 𝒜 i) (margProb ℬ i)) -
        Real.logb 2 ((#𝒜 : ℝ) * (#ℬ : ℝ))) := by
  let t : α → ℝ := fun i ↦ (margProb 𝒜 i - lam)⁺
  let s : α → ℝ := fun i ↦ (margProb ℬ i - lam)⁺
  have ht : ∀ i, t i ∈ Set.Icc 0 1 := fun i ↦
    ⟨posPart_nonneg _, by dsimp only [t]; rw [posPart_def]
                          exact sup_le (by linarith [margProb_le_one h𝒜 i]) zero_le_one⟩
  have hs : ∀ i, s i ∈ Set.Icc 0 1 := fun i ↦
    ⟨posPart_nonneg _, by dsimp only [s]; rw [posPart_def]
                          exact sup_le (by linarith [margProb_le_one hℬ i]) zero_le_one⟩
  obtain ⟨π, hπ⟩ := exists_equiv_fin_antitone t
  obtain ⟨σ, hσ⟩ := exists_equiv_fin_antitone s
  have hup := one_add_mul_logb_card_mul_le_sub h𝒜 hℬ hrec π σ lam
  have hVsum : (1 + lam) * ∑ i : α, vHat lam (margProb 𝒜 i) (margProb ℬ i) =
      (∑ i : α, (binEntropyTwo (margProb 𝒜 i * (1 - margProb ℬ i)) +
          binEntropyTwo (margProb ℬ i * (1 - margProb 𝒜 i)) +
          (lam - margProb 𝒜 i)⁺ * binEntropyTwo (margProb ℬ i) +
          (lam - margProb ℬ i)⁺ * binEntropyTwo (margProb 𝒜 i))) -
        (∑ i : α, t i * gEnt (margProb 𝒜 i) (margProb ℬ i)) -
        (∑ i : α, s i * gEnt (margProb ℬ i) (margProb 𝒜 i)) := by
    rw [Finset.mul_sum]
    have hterm : ∀ i : α, (1 + lam) * vHat lam (margProb 𝒜 i) (margProb ℬ i) =
        (binEntropyTwo (margProb 𝒜 i * (1 - margProb ℬ i)) +
          binEntropyTwo (margProb ℬ i * (1 - margProb 𝒜 i)) +
          (lam - margProb 𝒜 i)⁺ * binEntropyTwo (margProb ℬ i) +
          (lam - margProb ℬ i)⁺ * binEntropyTwo (margProb 𝒜 i)) -
        t i * gEnt (margProb 𝒜 i) (margProb ℬ i) -
        s i * gEnt (margProb ℬ i) (margProb 𝒜 i) := fun i ↦ one_add_mul_vHat hlam _ _
    simp_rw [hterm, Finset.sum_sub_distrib]
  have hdiffZ_eq : (fun ω : Finset α × Finset α ↦ fstSet ω \ sndSet ω) = diffZ := by
    funext ω; rw [fstSet_apply, sndSet_apply, diffZ_def]
  have hdiffW_eq : (fun ω : Finset α × Finset α ↦ sndSet ω \ fstSet ω) = diffW := by
    funext ω; rw [fstSet_apply, sndSet_apply, diffW_def]
  have hcond1 : ∀ J : Finset α,
      (Real.logb 2 ((#𝒜 : ℝ) * (#ℬ : ℝ)) - sigmaZ 𝒜 ℬ -
        ∑ i ∈ Jᶜ, (1 - margProb 𝒜 i) * binEntropyTwo (margProb ℬ i))⁺ ≤
      condEntropyRVTwo (setRestrict J sndSet)
        (setRestrict J fun ω ↦ fstSet ω \ sndSet ω) (uniformPairMeasure h𝒜 hℬ) := fun J ↦ by
    rw [hdiffZ_eq]; exact condEntropyRVTwo_setRestrict_sndSet_diffZ_ge h𝒜 hℬ hrec J
  have hcond2 : ∀ J : Finset α,
      (Real.logb 2 ((#𝒜 : ℝ) * (#ℬ : ℝ)) - sigmaW 𝒜 ℬ -
        ∑ i ∈ Jᶜ, (1 - margProb ℬ i) * binEntropyTwo (margProb 𝒜 i))⁺ ≤
      condEntropyRVTwo (setRestrict J fstSet)
        (setRestrict J fun ω ↦ sndSet ω \ fstSet ω) (uniformPairMeasure h𝒜 hℬ) := fun J ↦ by
    rw [hdiffW_eq]; exact condEntropyRVTwo_setRestrict_fstSet_diffW_ge h𝒜 hℬ hrec J
  have hbound1 := integral_filter_le_remainder measurable_fstSet.aemeasurable
    measurable_sndSet.aemeasurable (indepFun_fstSet_sndSet h𝒜 hℬ) ht π hπ hcond1
  have hbound2 := integral_filter_le_remainder measurable_sndSet.aemeasurable
    measurable_fstSet.aemeasurable (indepFun_fstSet_sndSet h𝒜 hℬ).symm hs σ hσ hcond2
  simp_rw [uniformPairMeasure_real_mem_fstSet h𝒜 hℬ, uniformPairMeasure_real_mem_sndSet h𝒜 hℬ]
    at hbound1 hbound2
  rw [hdiffZ_eq] at hbound1; rw [hdiffW_eq] at hbound2
  linarith [show (1 + lam) * ((∑ i : α, vHat lam (margProb 𝒜 i) (margProb ℬ i)) -
      Real.logb 2 ((#𝒜 : ℝ) * (#ℬ : ℝ))) =
    (1 + lam) * ∑ i : α, vHat lam (margProb 𝒜 i) (margProb ℬ i) -
      (1 + lam) * Real.logb 2 ((#𝒜 : ℝ) * (#ℬ : ℝ)) by ring]

private lemma integrated_slice_lower_bound {α : Type*} [Fintype α] [DecidableEq α]
    (a b : α → ℝ) {T sigma : ℝ}
    (h0 : Real.logb 2 T - sigma - ∑ i : α, (1 - a i) * binEntropyTwo (b i) ≤ 0)
    {lam tau : ℝ} (hlt : lam ≤ tau) (htau1 : tau ≤ 1) :
    (tau - lam) * (Real.logb 2 T - sigma) -
        ∑ i : α, (tau - max lam (a i))⁺ * ((1 - a i) * binEntropyTwo (b i)) ≤
      ∫ u in (0 : ℝ)..maxWeight (fun i ↦ (a i - lam)⁺),
        (Real.logb 2 T - sigma -
          ∑ i ∈ (Finset.univ.filter fun j ↦ u < (a j - lam)⁺)ᶜ,
            (1 - a i) * binEntropyTwo (b i))⁺ := by
  let t : α → ℝ := fun i ↦ (a i - lam)⁺
  let C : ℝ → ℝ :=
    fun v ↦ ∑ i ∈ Finset.univ.filter (fun i ↦ a i ≤ v), (1 - a i) * binEntropyTwo (b i)
  let f : ℝ → ℝ := fun u ↦ (Real.logb 2 T - sigma - C (lam + u))⁺
  let g : ℝ → ℝ := fun u ↦ (Real.logb 2 T - sigma -
    ∑ i ∈ (Finset.univ.filter fun j ↦ u < t j)ᶜ, (1 - a i) * binEntropyTwo (b i))⁺
  have ht0 : ∀ i, 0 ≤ t i := fun i ↦ posPart_nonneg _
  have htm_nn : 0 ≤ maxWeight t := maxWeight_nonneg ht0
  have hfg_eq : ∀ {u : ℝ}, 0 ≤ u → g u = f u := fun {u} hu ↦ by
    have hfilt : (Finset.univ.filter fun j ↦ u < t j)ᶜ =
        Finset.univ.filter fun i ↦ a i ≤ lam + u := by
      ext i
      rw [Finset.mem_compl, Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, not_lt, t, posPart_def, sup_le_iff]
      exact ⟨fun h ↦ by linarith [h.1], fun h ↦ ⟨by linarith, hu⟩⟩
    simp only [g, f, C, hfilt]
  have hf_int_eq : (∫ u in (0 : ℝ)..maxWeight t, f u) = ∫ u in (0 : ℝ)..maxWeight t, g u := by
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le htm_nn] at hu
    exact (hfg_eq hu.1).symm
  have hf_zero : ∀ u ∈ Set.Icc (maxWeight t) (1 - lam), f u = 0 := fun u hu ↦ by
    have hall : Finset.univ.filter (fun i ↦ a i ≤ lam + u) = Finset.univ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      linarith [le_posPart (a i - lam), (le_maxWeight t i).trans hu.1]
    have hCu : C (lam + u) = ∑ i : α, (1 - a i) * binEntropyTwo (b i) := by simp [C, hall]
    dsimp only [f]; rw [hCu]; exact posPart_eq_zero.mpr h0
  have hint_f : ∀ c d : ℝ, IntervalIntegrable f volume c d := fun c d ↦ by
    let F : Finset α → ℝ :=
      fun U ↦ (Real.logb 2 T - sigma - ∑ i ∈ U, (1 - a i) * binEntropyTwo (b i))⁺
    have hcomp := (intervalIntegrable_comp_filter_le F a (c + lam) (d + lam)).comp_add_right lam
    simpa [f, F, C, add_comm _ lam] using hcomp
  have htau_sub_nn : 0 ≤ tau - lam := sub_nonneg.mpr hlt
  have hupper : ∫ u in (0 : ℝ)..(tau - lam), f u ≤ ∫ u in (0 : ℝ)..maxWeight t, f u := by
    rcases le_or_gt (maxWeight t) (tau - lam) with hle | hgt
    · have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hint_f 0 (maxWeight t)) (hint_f (maxWeight t) (tau - lam))
      have hrest : ∫ u in maxWeight t..(tau - lam), f u = 0 := by
        have hcongr : (Set.Ioo (maxWeight t) (tau - lam)).EqOn f (fun _ ↦ 0) :=
          fun u hu ↦ hf_zero u ⟨hu.1.le, hu.2.le.trans (sub_le_sub_right htau1 lam)⟩
        rw [intervalIntegral.integral_congr_Ioo_of_le hle hcongr, intervalIntegral.integral_zero]
      linarith
    · have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hint_f 0 (tau - lam)) (hint_f (tau - lam) (maxWeight t))
      have hrest : 0 ≤ ∫ u in (tau - lam)..maxWeight t, f u :=
        intervalIntegral.integral_nonneg hgt.le fun u _ ↦ posPart_nonneg _
      linarith
  let h : ℝ → ℝ := fun u ↦ Real.logb 2 T - sigma - C (lam + u)
  have hint_C : IntervalIntegrable (fun u ↦ C (lam + u)) volume 0 (tau - lam) := by
    have hC_int := (intervalIntegrable_sum_filter_le a
      (fun i ↦ (1 - a i) * binEntropyTwo (b i)) (0 + lam) ((tau - lam) + lam)).comp_add_right lam
    simpa [C, add_comm _ lam] using hC_int
  have hdrop_pos : ∫ u in (0 : ℝ)..(tau - lam), h u ≤ ∫ u in (0 : ℝ)..(tau - lam), f u :=
    intervalIntegral.integral_mono_on htau_sub_nn (intervalIntegrable_const.sub hint_C)
      (hint_f 0 (tau - lam)) fun u _ ↦ le_posPart _
  have heval_h : ∫ u in (0 : ℝ)..(tau - lam), h u =
      (tau - lam) * (Real.logb 2 T - sigma) -
        ∑ i : α, (tau - max lam (a i))⁺ * ((1 - a i) * binEntropyTwo (b i)) := by
    have hsplit : (∫ u in (0 : ℝ)..(tau - lam), h u) =
        (∫ u in (0 : ℝ)..(tau - lam), (Real.logb 2 T - sigma)) -
          ∫ u in (0 : ℝ)..(tau - lam), C (lam + u) :=
      intervalIntegral.integral_sub intervalIntegrable_const hint_C
    have hc1 : (∫ u in (0 : ℝ)..(tau - lam), (Real.logb 2 T - sigma)) =
        (tau - lam) * (Real.logb 2 T - sigma) := by
      simp [sub_zero, smul_eq_mul]; ring
    have hc2 : ∫ u in (0 : ℝ)..(tau - lam), C (lam + u) =
        ∑ i : α, (tau - max lam (a i))⁺ * ((1 - a i) * binEntropyTwo (b i)) := by
      rw [intervalIntegral.integral_comp_add_left C lam, add_zero, add_sub_cancel]
      exact intervalIntegral_sum_filter_le hlt a fun i ↦ (1 - a i) * binEntropyTwo (b i)
    rw [hsplit, hc1, hc2]
  linarith

private lemma condEntropyRVTwo_setRestrict_empty_eq_zero {Ω α : Type*} [MeasurableSpace Ω]
    [DecidableEq α] (X : Ω → Finset α) {Y : Ω → Finset α} {P : Measure Ω}
    [IsProbabilityMeasure P] (hY : AEMeasurable Y P) :
    condEntropyRVTwo (setRestrict (∅ : Finset α) X) (setRestrict (∅ : Finset α) Y) P = 0 := by
  let x₀ : ↥(∅ : Finset α) → Bool := fun i ↦ False.elim (Finset.notMem_empty _ i.2)
  have hconst : setRestrict (∅ : Finset α) X = fun _ ↦ x₀ := by
    ext ω i; exact False.elim (Finset.notMem_empty _ i.2)
  rw [hconst]
  exact condEntropyRVTwo_const_left x₀ (aemeasurable_setRestrict (aemeasurable_setCoord hY))

/-- Two-parameter integrated recovering-pair bound: for all `0 ≤ lam ≤ tau ≤ 1`,
`log₂ (|𝒜| |ℬ|) ≤ ∑ i, wBound lam tau (margProb 𝒜 i) (margProb ℬ i)`. -/
theorem logb_card_mul_le_sum_wBound {α : Type*} [Fintype α] [DecidableEq α]
    {𝒜 ℬ : Finset (Finset α)} (h𝒜 : 𝒜.Nonempty) (hℬ : ℬ.Nonempty)
    (hrec : Finset.IsRecoveringPair 𝒜 ℬ) {lam tau : ℝ} (hlam : 0 ≤ lam) (htau : lam ≤ tau)
    (htau1 : tau ≤ 1) :
    Real.logb 2 ((#𝒜 : ℝ) * (#ℬ : ℝ)) ≤ ∑ i : α, wBound lam tau (margProb 𝒜 i) (margProb ℬ i) := by
  have h_empty_Z := condEntropyRVTwo_setRestrict_sndSet_diffZ_ge h𝒜 hℬ hrec ∅
  have h_empty_W := condEntropyRVTwo_setRestrict_fstSet_diffW_ge h𝒜 hℬ hrec ∅
  rw [condEntropyRVTwo_setRestrict_empty_eq_zero sndSet measurable_diffZ.aemeasurable,
    Finset.compl_empty] at h_empty_Z
  rw [condEntropyRVTwo_setRestrict_empty_eq_zero fstSet measurable_diffW.aemeasurable,
    Finset.compl_empty] at h_empty_W
  have h0Z : Real.logb 2 ((#𝒜 : ℝ) * (#ℬ : ℝ)) - sigmaZ 𝒜 ℬ -
      ∑ i : α, (1 - margProb 𝒜 i) * binEntropyTwo (margProb ℬ i) ≤ 0 :=
    (le_posPart _).trans h_empty_Z
  have h0W : Real.logb 2 ((#𝒜 : ℝ) * (#ℬ : ℝ)) - sigmaW 𝒜 ℬ -
      ∑ i : α, (1 - margProb ℬ i) * binEntropyTwo (margProb 𝒜 i) ≤ 0 :=
    (le_posPart _).trans h_empty_W
  have hsliceZ := integrated_slice_lower_bound (margProb 𝒜) (margProb ℬ) h0Z htau htau1
  have hsliceW := integrated_slice_lower_bound (margProb ℬ) (margProb 𝒜) h0W htau htau1
  have hint_ex := integrated_excess_bound h𝒜 hℬ hrec hlam
  have hsig_sum : sigmaZ 𝒜 ℬ + sigmaW 𝒜 ℬ =
      ∑ i : α, (binEntropyTwo (margProb 𝒜 i * (1 - margProb ℬ i)) +
        binEntropyTwo (margProb ℬ i * (1 - margProb 𝒜 i))) := by
    rw [sigmaZ_def, sigmaW_def, ← Finset.sum_add_distrib]
  have hmul : (1 + 2 * tau - lam) * Real.logb 2 ((#𝒜 : ℝ) * (#ℬ : ℝ)) ≤
      (1 + 2 * tau - lam) * ∑ i : α, wBound lam tau (margProb 𝒜 i) (margProb ℬ i) := by
    rw [Finset.mul_sum]
    have hterm : ∀ i : α, (1 + 2 * tau - lam) * wBound lam tau (margProb 𝒜 i) (margProb ℬ i) =
        (1 + lam) * vHat lam (margProb 𝒜 i) (margProb ℬ i) +
          (tau - lam) * (binEntropyTwo (margProb 𝒜 i * (1 - margProb ℬ i)) +
            binEntropyTwo (margProb ℬ i * (1 - margProb 𝒜 i))) +
          (1 - margProb 𝒜 i) * binEntropyTwo (margProb ℬ i) * (tau - max lam (margProb 𝒜 i))⁺ +
          (1 - margProb ℬ i) * binEntropyTwo (margProb 𝒜 i) * (tau - max lam (margProb ℬ i))⁺ :=
      fun i ↦ one_add_two_mul_sub_mul_wBound hlam htau _ _
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hrearr1 : ∑ i : α, (1 - margProb 𝒜 i) * binEntropyTwo (margProb ℬ i) *
          (tau - max lam (margProb 𝒜 i))⁺ =
        ∑ i : α, (tau - max lam (margProb 𝒜 i))⁺ *
          ((1 - margProb 𝒜 i) * binEntropyTwo (margProb ℬ i)) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    have hrearr2 : ∑ i : α, (1 - margProb ℬ i) * binEntropyTwo (margProb 𝒜 i) *
          (tau - max lam (margProb ℬ i))⁺ =
        ∑ i : α, (tau - max lam (margProb ℬ i))⁺ *
          ((1 - margProb ℬ i) * binEntropyTwo (margProb 𝒜 i)) :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hrearr1, hrearr2, ← hsig_sum]
    linarith
  exact (mul_le_mul_iff_right₀ (by linarith)).mp hmul

end IntegratedAndWBound

end Papers.arxiv_2610_03851

end
