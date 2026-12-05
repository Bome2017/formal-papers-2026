module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kohler, Adam Krzyżak, Vincent
   Molinero Römer, "Learning of deep neural network regression estimates using gradient descent
   with pruning", arXiv:2608.25743 (v1), https://arxiv.org/abs/2608.25743. Original paper
   copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_25743.Defs
public import Mathlib.Probability.Kernel.Disintegration.Integral

import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.Probability.Independence.Integration

/-!
# Truncated Regression Risk Decomposition and Sub-Gaussian Tail Bounds

This module formalizes the sub-Gaussian moment and tail estimates, the truncated conditional
regression function `mTrunc`, Bayes excess-risk identities, and the five-term `L²` risk
decomposition `T_{1,n}, ..., T_{5,n}` used in the convergence rate proofs of Kohler, Krzyżak,
and Molinero Römer (`arXiv:2608.25743v1`).

## Main declarations

- Sub-Gaussian moment and tail estimates: `integrable_sq_of_exp_sq`, `integrable_abs_of_exp_sq`,
  `integrable_of_exp_sq`, `integrable_pow_four_of_exp_sq`, `measureReal_sq_gt_le`,
  `integral_sq_mul_indicator_sq_gt_le`, `integral_abs_mul_indicator_abs_gt_le`, and
  identically-distributed transfer lemmas (`map_fst_eq_of_map_prod_eq`,
  `map_snd_eq_of_map_prod_eq`, `integral_comp_eq_of_map_prod_eq`,
  `integrable_comp_iff_of_map_prod_eq`, `integrable_sq_of_map_prod_eq`,
  `integral_sq_eq_of_map_prod_eq`, `measureReal_sq_gt_eq_of_map_prod_eq`,
  `integral_sq_mul_indicator_sq_gt_eq_of_map_prod_eq`).
- Truncated regression function: `mTrunc`, `stronglyMeasurable_mTrunc`, `measurable_mTrunc`,
  `abs_mTrunc_le`, `integral_mul_mTrunc_eq_of_integrable`, `integral_mul_mTrunc_eq`,
  `m_ae_eq_integral_condKernel`, `l2Error_sub_mTrunc_le`, `bayes_excess_eq_l2_sq_of_integrable_sq`,
  `bayes_excess_eq_l2_sq`, `bayes_excess_trunc_eq_l2_sq_of_integrable_sq`,
  `bayes_excess_trunc_eq_l2_sq`, `fst_map_prod_trunc`, and
  `integral_condKernel_trunc_ae_eq_mTrunc`.
- Five-term `L²` risk decomposition: `goodSampleEvent`, `indEn`, `riskTerm1`–`riskTerm5`,
  `l2Error_eq_sum_riskTerms`, `integrable_riskTerms`, `integral_l2Error_eq_sum_riskTerms`,
  and `integral_riskTerm1_le` (`integral_riskTerm3_le`, `integral_riskTerm5_le` in
  `RiskBounds`).

## Source correspondence (`neurogradprun6.tex`, `arXiv:2608.25743v1`)

- Section 5.4 (Proof of Theorem , Step 3, lines 4168–4269): `goodSampleEvent`,
  `mTrunc`, `riskTerm1`–`riskTerm5`, `l2Error_eq_sum_riskTerms`.
- Section 5.4 (Step 4 / Bauer and Kohler 2019, Lemma 1, lines 4271–4277): `integral_riskTerm1_le`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2608_25743

/-! ### Sub-Gaussian Moment, Tail, and Transfer Lemmas -/

section SubGaussianMoments

private lemma two_mul_le_exp (u : ℝ) : 2 * u ≤ Real.exp u := by
  have hexp1 : (2 : ℝ) ≤ Real.exp 1 := by
    have hs := Real.sum_le_exp_of_nonneg (zero_le_one : (0 : ℝ) ≤ 1) 3
    norm_num [Finset.sum_range_succ, Nat.factorial] at hs
    linarith
  have h1 : u ≤ Real.exp (u - 1) := by simpa using Real.add_one_le_exp (u - 1)
  have h2 : Real.exp (u - 1) = Real.exp u / Real.exp 1 := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_neg, div_eq_mul_inv]
  rw [h2] at h1
  have hdiv : Real.exp u / Real.exp 1 ≤ Real.exp u / 2 :=
    div_le_div_of_nonneg_left (Real.exp_pos u).le zero_lt_two hexp1
  linarith

private lemma sq_le_inv_mul_exp_half {c2 : ℝ} (hc2 : 0 < c2) (y : ℝ) :
    y ^ 2 ≤ c2⁻¹ * Real.exp (c2 * y ^ 2 / 2) := by
  have h := two_mul_le_exp (c2 * y ^ 2 / 2)
  have hmul : c2 * y ^ 2 ≤ Real.exp (c2 * y ^ 2 / 2) := by linarith
  calc y ^ 2 = c2⁻¹ * (c2 * y ^ 2) := by field_simp [hc2.ne']
    _ ≤ c2⁻¹ * Real.exp (c2 * y ^ 2 / 2) := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr hc2.le)

private lemma integrable_const_one_of_exp_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y0 : Ω → ℝ} {c2 : ℝ} (hc2 : 0 < c2)
    (hexp : Integrable (fun ω ↦ Real.exp (c2 * Y0 ω ^ 2)) μ) :
    Integrable (fun _ : Ω ↦ (1 : ℝ)) μ := by
  refine hexp.mono' aestronglyMeasurable_const (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg zero_le_one]
  exact Real.one_le_exp (mul_nonneg hc2.le (sq_nonneg _))

private lemma isFiniteMeasure_of_exp_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y0 : Ω → ℝ} {c2 : ℝ} (hc2 : 0 < c2)
    (hexp : Integrable (fun ω ↦ Real.exp (c2 * Y0 ω ^ 2)) μ) :
    IsFiniteMeasure μ := by
  have h1 := integrable_const_one_of_exp_sq hc2 hexp
  refine ⟨?_⟩
  have hfin := h1.hasFiniteIntegral
  simpa [HasFiniteIntegral] using hfin

/-- If `exp (c2 * Y0 ^ 2)` is integrable with `0 < c2`, then `Y0 ^ 2` is integrable. -/
theorem integrable_sq_of_exp_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y0 : Ω → ℝ} {c2 : ℝ} (hY0 : Measurable Y0) (hc2 : 0 < c2)
    (hexp : Integrable (fun ω ↦ Real.exp (c2 * Y0 ω ^ 2)) μ) :
    Integrable (fun ω ↦ Y0 ω ^ 2) μ := by
  refine (hexp.const_mul c2⁻¹).mono' (hY0.pow_const 2).aestronglyMeasurable ?_
  refine Eventually.of_forall fun ω ↦ ?_
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h1 : c2 * Y0 ω ^ 2 ≤ Real.exp (c2 * Y0 ω ^ 2) := by
    linarith [Real.add_one_le_exp (c2 * Y0 ω ^ 2)]
  calc Y0 ω ^ 2 = c2⁻¹ * (c2 * Y0 ω ^ 2) := by field_simp [hc2.ne']
    _ ≤ c2⁻¹ * Real.exp (c2 * Y0 ω ^ 2) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc2.le)

/-- If `exp (c2 * Y0 ^ 2)` is integrable with `0 < c2`, then `|Y0|` is integrable. -/
theorem integrable_abs_of_exp_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y0 : Ω → ℝ} {c2 : ℝ} (hY0 : Measurable Y0) (hc2 : 0 < c2)
    (hexp : Integrable (fun ω ↦ Real.exp (c2 * Y0 ω ^ 2)) μ) :
    Integrable (fun ω ↦ |Y0 ω|) μ := by
  have h1 := integrable_const_one_of_exp_sq hc2 hexp
  have hsq := integrable_sq_of_exp_sq hY0 hc2 hexp
  have hsum : Integrable (fun ω ↦ (1 : ℝ) + Y0 ω ^ 2) μ := h1.add hsq
  refine hsum.mono' (continuous_abs.measurable.comp hY0).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (abs_nonneg _)]
  nlinarith [sq_abs (Y0 ω), sq_nonneg (|Y0 ω| - 1)]

/-- If `exp (c2 * Y0 ^ 2)` is integrable with `0 < c2`, then `Y0` is integrable. -/
theorem integrable_of_exp_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y0 : Ω → ℝ} {c2 : ℝ} (hY0 : Measurable Y0) (hc2 : 0 < c2)
    (hexp : Integrable (fun ω ↦ Real.exp (c2 * Y0 ω ^ 2)) μ) :
    Integrable Y0 μ :=
  (integrable_norm_iff hY0.aestronglyMeasurable).mp (integrable_abs_of_exp_sq hY0 hc2 hexp)

/-- If `exp (c2 * Y0 ^ 2)` is integrable with `0 < c2`, then `Y0 ^ 4` is integrable. -/
theorem integrable_pow_four_of_exp_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y0 : Ω → ℝ} {c2 : ℝ} (hY0 : Measurable Y0) (hc2 : 0 < c2)
    (hexp : Integrable (fun ω ↦ Real.exp (c2 * Y0 ω ^ 2)) μ) :
    Integrable (fun ω ↦ Y0 ω ^ 4) μ := by
  refine (hexp.const_mul (2 / c2 ^ 2)).mono' (hY0.pow_const 4).aestronglyMeasurable ?_
  refine Eventually.of_forall fun ω ↦ ?_
  have hpow4 : Y0 ω ^ 4 = (Y0 ω ^ 2) ^ 2 := by ring
  rw [Real.norm_of_nonneg (by rw [hpow4]; exact sq_nonneg _)]
  have hs := Real.sum_le_exp_of_nonneg (mul_nonneg hc2.le (sq_nonneg (Y0 ω))) 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at hs
  have hquad : (c2 * Y0 ω ^ 2) ^ 2 / 2 ≤ Real.exp (c2 * Y0 ω ^ 2) := by
    have hnn : 0 ≤ c2 * Y0 ω ^ 2 := mul_nonneg hc2.le (sq_nonneg _)
    linarith
  calc Y0 ω ^ 4 = (2 / c2 ^ 2) * ((c2 * Y0 ω ^ 2) ^ 2 / 2) := by field_simp [hc2.ne']
    _ ≤ (2 / c2 ^ 2) * Real.exp (c2 * Y0 ω ^ 2) :=
        mul_le_mul_of_nonneg_left hquad (by positivity)

/-- Exponential Markov tail bound `μ.real {ω | β < Y0 ω ^ 2} ≤ exp (-c2 * β) * E[exp (c2 * Y0^2)]`
for any `β : ℝ`. -/
theorem measureReal_sq_gt_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y0 : Ω → ℝ} {c2 : ℝ} (hc2 : 0 < c2)
    (hexp : Integrable (fun ω ↦ Real.exp (c2 * Y0 ω ^ 2)) μ) (β : ℝ) :
    μ.real {ω | β < Y0 ω ^ 2} ≤ Real.exp (-c2 * β) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ := by
  have hfin : IsFiniteMeasure μ := isFiniteMeasure_of_exp_sq hc2 hexp
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun ω ↦ (Real.exp_pos _).le) hexp (Real.exp (c2 * β))
  have hsub : {ω | β < Y0 ω ^ 2} ⊆ {ω | Real.exp (c2 * β) ≤ Real.exp (c2 * Y0 ω ^ 2)} :=
    fun ω hω ↦ Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (le_of_lt hω) hc2.le)
  have hm := mul_le_mul_of_nonneg_left
    (measureReal_mono hsub (measure_ne_top μ _)) (Real.exp_pos (c2 * β)).le
  have hle : Real.exp (c2 * β) * μ.real {ω | β < Y0 ω ^ 2} ≤
      ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ := hm.trans hmarkov
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-c2 * β)).le
  rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul] at hmul
  simpa [neg_mul] using hmul

private lemma integrable_mul_ind_sq_gt {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {g : Ω → ℝ} (hg : Integrable g μ) {Y0 : Ω → ℝ} (hY0 : Measurable Y0) (β : ℝ) :
    Integrable (fun ω ↦ g ω * ({ω | β < Y0 ω ^ 2}.indicator (fun _ ↦ (1 : ℝ)) ω)) μ := by
  have hE : MeasurableSet {ω | β < Y0 ω ^ 2} := measurableSet_lt measurable_const (hY0.pow_const 2)
  refine hg.mul_bdd (c := (1 : ℝ)) (measurable_one.indicator hE).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  by_cases hω : ω ∈ {ω | β < Y0 ω ^ 2} <;> simp [hω]

private lemma integral_two_mul_sq_mul_indicator_sq_gt_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {Y0 : Ω → ℝ} {c2 : ℝ} (hY0 : Measurable Y0) (hc2 : 0 < c2)
    (hexp : Integrable (fun ω ↦ Real.exp (c2 * Y0 ω ^ 2)) μ) (β : ℝ) :
    ∫ ω, (2 * Y0 ω ^ 2) * ({ω | β < Y0 ω ^ 2}.indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ ≤
      (2 / c2) * Real.exp (-c2 * β / 2) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ := by
  have hsq := (integrable_sq_of_exp_sq hY0 hc2 hexp).const_mul 2
  have hlhs_int := integrable_mul_ind_sq_gt hsq hY0 β
  have hrhs_int : Integrable
      (fun ω ↦ (2 / c2) * Real.exp (-c2 * β / 2) * Real.exp (c2 * Y0 ω ^ 2)) μ :=
    hexp.const_mul ((2 / c2) * Real.exp (-c2 * β / 2))
  have hmono : ∫ ω, (2 * Y0 ω ^ 2) * ({ω | β < Y0 ω ^ 2}.indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ ≤
      ∫ ω, (2 / c2) * Real.exp (-c2 * β / 2) * Real.exp (c2 * Y0 ω ^ 2) ∂μ := by
    refine integral_mono hlhs_int hrhs_int fun ω ↦ ?_
    by_cases hω : β < Y0 ω ^ 2
    · have hmem : ω ∈ {ω | β < Y0 ω ^ 2} := hω
      simp only [hmem, indicator_of_mem, mul_one]
      have hy : 2 * Y0 ω ^ 2 ≤ (2 / c2) * Real.exp (c2 * Y0 ω ^ 2 / 2) := by
        have h := sq_le_inv_mul_exp_half hc2 (Y0 ω)
        linarith [show (2 / c2) * Real.exp (c2 * Y0 ω ^ 2 / 2) =
            2 * (c2⁻¹ * Real.exp (c2 * Y0 ω ^ 2 / 2)) by ring]
      have hexp_ge : 1 ≤ Real.exp (-c2 * β / 2) * Real.exp (c2 * Y0 ω ^ 2 / 2) := by
        rw [← Real.exp_add]
        refine Real.one_le_exp ?_
        have hle : c2 * β ≤ c2 * Y0 ω ^ 2 := mul_le_mul_of_nonneg_left hω.le hc2.le
        linarith
      have hnonneg : 0 ≤ (2 / c2) * Real.exp (c2 * Y0 ω ^ 2 / 2) :=
        mul_nonneg (div_nonneg zero_le_two hc2.le) (Real.exp_pos _).le
      calc 2 * Y0 ω ^ 2
          ≤ (2 / c2) * Real.exp (c2 * Y0 ω ^ 2 / 2) := hy
        _ ≤ (2 / c2) * Real.exp (c2 * Y0 ω ^ 2 / 2) *
              (Real.exp (-c2 * β / 2) * Real.exp (c2 * Y0 ω ^ 2 / 2)) :=
            le_mul_of_one_le_right hnonneg hexp_ge
        _ = (2 / c2) * Real.exp (-c2 * β / 2) *
              (Real.exp (c2 * Y0 ω ^ 2 / 2) * Real.exp (c2 * Y0 ω ^ 2 / 2)) := by ring
        _ = (2 / c2) * Real.exp (-c2 * β / 2) * Real.exp (c2 * Y0 ω ^ 2) := by
            rw [← Real.exp_add, add_halves]
    · simp only [hω, Set.mem_ofPred_eq, not_false_eq_true, indicator_of_notMem, mul_zero]
      exact mul_nonneg (mul_nonneg (div_nonneg zero_le_two hc2.le) (Real.exp_pos _).le)
        (Real.exp_pos _).le
  simpa only [integral_const_mul, mul_assoc] using hmono

/-- Tail second-moment bound `E[Y0^2 * 1_{Y0^2 > β}] ≤ (2 / c2) * exp (-c2 * β / 2) *
E[exp (c2 * Y0^2)]`. -/
theorem integral_sq_mul_indicator_sq_gt_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y0 : Ω → ℝ} {c2 : ℝ} (hY0 : Measurable Y0) (hc2 : 0 < c2)
    (hexp : Integrable (fun ω ↦ Real.exp (c2 * Y0 ω ^ 2)) μ) (β : ℝ) :
    ∫ ω, (Y0 ω ^ 2) * ({ω | β < Y0 ω ^ 2}.indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ ≤
      (2 / c2) * Real.exp (-c2 * β / 2) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ := by
  have hsq := integrable_sq_of_exp_sq hY0 hc2 hexp
  have hlhs_int := integrable_mul_ind_sq_gt hsq hY0 β
  have hrhs_int := integrable_mul_ind_sq_gt (hsq.const_mul 2) hY0 β
  have hle : ∫ ω, (Y0 ω ^ 2) * ({ω | β < Y0 ω ^ 2}.indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ ≤
      ∫ ω, (2 * Y0 ω ^ 2) * ({ω | β < Y0 ω ^ 2}.indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ := by
    refine integral_mono hlhs_int hrhs_int fun ω ↦ ?_
    have hind_nn : 0 ≤ {ω | β < Y0 ω ^ 2}.indicator (fun _ ↦ (1 : ℝ)) ω :=
      indicator_nonneg (fun _ _ ↦ zero_le_one) _
    exact mul_le_mul_of_nonneg_right (by linarith [sq_nonneg (Y0 ω)]) hind_nn
  exact hle.trans (integral_two_mul_sq_mul_indicator_sq_gt_le hY0 hc2 hexp β)

/-- Tail first-moment bound `E[|Y0| * 1_{|Y0| > β}] ≤ (1 + 2 / c2) * exp (-c2 * β^2 / 2) *
E[exp (c2 * Y0^2)]` for `0 ≤ β`. -/
theorem integral_abs_mul_indicator_abs_gt_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y0 : Ω → ℝ} {c2 : ℝ} (hY0 : Measurable Y0) (hc2 : 0 < c2)
    (hexp : Integrable (fun ω ↦ Real.exp (c2 * Y0 ω ^ 2)) μ) {β : ℝ} (hβ : 0 ≤ β) :
    ∫ ω, |Y0 ω| * ({ω | β < |Y0 ω|}.indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ ≤
      (1 + 2 / c2) * Real.exp (-c2 * β ^ 2 / 2) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ := by
  have hset : {ω | β < |Y0 ω|} = {ω | β ^ 2 < Y0 ω ^ 2} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    rw [← sq_abs (Y0 ω), sq_lt_sq, abs_of_nonneg hβ, abs_abs]
  rw [hset]
  set E : Set Ω := {ω | β ^ 2 < Y0 ω ^ 2}
  have hE : MeasurableSet E := measurableSet_lt measurable_const (hY0.pow_const 2)
  have h1 := integrable_const_one_of_exp_sq hc2 hexp
  have habs := integrable_abs_of_exp_sq hY0 hc2 hexp
  have hsq := integrable_sq_of_exp_sq hY0 hc2 hexp
  have hint_lhs := integrable_mul_ind_sq_gt habs hY0 (β ^ 2)
  have hint_ind : Integrable (fun ω ↦ E.indicator (fun _ ↦ (1 : ℝ)) ω) μ := h1.indicator hE
  have hint_sq_ind := integrable_mul_ind_sq_gt hsq hY0 (β ^ 2)
  have hmono : ∫ ω, |Y0 ω| * E.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ ≤
      ∫ ω, (E.indicator (fun _ ↦ (1 : ℝ)) ω +
        Y0 ω ^ 2 * E.indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ := by
    refine integral_mono hint_lhs (hint_ind.add hint_sq_ind) fun ω ↦ ?_
    have hind_nn : 0 ≤ E.indicator (fun _ ↦ (1 : ℝ)) ω :=
      indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hy : |Y0 ω| ≤ 1 + Y0 ω ^ 2 := by
      nlinarith [sq_abs (Y0 ω), sq_nonneg (|Y0 ω| - 1)]
    calc |Y0 ω| * E.indicator (fun _ ↦ (1 : ℝ)) ω
        ≤ (1 + Y0 ω ^ 2) * E.indicator (fun _ ↦ (1 : ℝ)) ω :=
          mul_le_mul_of_nonneg_right hy hind_nn
      _ = E.indicator (fun _ ↦ (1 : ℝ)) ω + Y0 ω ^ 2 * E.indicator (fun _ ↦ (1 : ℝ)) ω := by
          ring
  have hind1 : ∫ ω, E.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ = μ.real E := by
    rw [MeasureTheory.integral_indicator hE, setIntegral_const, smul_eq_mul, mul_one]
  rw [integral_add hint_ind hint_sq_ind, hind1] at hmono
  have htail1 : μ.real E ≤ Real.exp (-c2 * β ^ 2 / 2) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ := by
    have ht := measureReal_sq_gt_le hc2 hexp (β ^ 2)
    have hexp_le : Real.exp (-c2 * β ^ 2) ≤ Real.exp (-c2 * β ^ 2 / 2) := by
      refine Real.exp_le_exp.mpr ?_
      have hnn : 0 ≤ c2 * β ^ 2 := mul_nonneg hc2.le (sq_nonneg β)
      linarith
    have hint_nn : 0 ≤ ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ :=
      integral_nonneg fun ω ↦ (Real.exp_pos _).le
    exact ht.trans (mul_le_mul_of_nonneg_right hexp_le hint_nn)
  have htail2 := integral_sq_mul_indicator_sq_gt_le hY0 hc2 hexp (β ^ 2)
  calc ∫ ω, |Y0 ω| * E.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ
      ≤ μ.real E + ∫ ω, Y0 ω ^ 2 * E.indicator (fun _ ↦ (1 : ℝ)) ω ∂μ := hmono
    _ ≤ Real.exp (-c2 * β ^ 2 / 2) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ +
          (2 / c2) * Real.exp (-c2 * β ^ 2 / 2) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ :=
        add_le_add htail1 htail2
    _ = (1 + 2 / c2) * Real.exp (-c2 * β ^ 2 / 2) * ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ := by
        ring

/-- Marginal equality on the first coordinate from joint equality in law. -/
theorem map_fst_eq_of_map_prod_eq {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure Ω} {X0 X1 : Ω → α} {Y0 Y1 : Ω → β}
    (hX0 : Measurable X0) (hY0 : Measurable Y0) (hX1 : Measurable X1) (hY1 : Measurable Y1)
    (hmap : μ.map (fun ω ↦ (X1 ω, Y1 ω)) = μ.map (fun ω ↦ (X0 ω, Y0 ω))) :
    μ.map X1 = μ.map X0 := by
  have h1 : μ.map X1 = (μ.map (fun ω ↦ (X1 ω, Y1 ω))).map Prod.fst := by
    rw [Measure.map_map measurable_fst (hX1.prodMk hY1)]
    rfl
  have h0 : μ.map X0 = (μ.map (fun ω ↦ (X0 ω, Y0 ω))).map Prod.fst := by
    rw [Measure.map_map measurable_fst (hX0.prodMk hY0)]
    rfl
  rw [h1, hmap, ← h0]

/-- Marginal equality on the second coordinate from joint equality in law. -/
theorem map_snd_eq_of_map_prod_eq {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure Ω} {X0 X1 : Ω → α} {Y0 Y1 : Ω → β}
    (hX0 : Measurable X0) (hY0 : Measurable Y0) (hX1 : Measurable X1) (hY1 : Measurable Y1)
    (hmap : μ.map (fun ω ↦ (X1 ω, Y1 ω)) = μ.map (fun ω ↦ (X0 ω, Y0 ω))) :
    μ.map Y1 = μ.map Y0 := by
  have h1 : μ.map Y1 = (μ.map (fun ω ↦ (X1 ω, Y1 ω))).map Prod.snd := by
    rw [Measure.map_map measurable_snd (hX1.prodMk hY1)]
    rfl
  have h0 : μ.map Y0 = (μ.map (fun ω ↦ (X0 ω, Y0 ω))).map Prod.snd := by
    rw [Measure.map_map measurable_snd (hX0.prodMk hY0)]
    rfl
  rw [h1, hmap, ← h0]

/-- Equality of expectations for measurable functions of identically distributed pairs. -/
theorem integral_comp_eq_of_map_prod_eq {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure Ω} {X0 X1 : Ω → α} {Y0 Y1 : Ω → β}
    (hX0 : Measurable X0) (hY0 : Measurable Y0) (hX1 : Measurable X1) (hY1 : Measurable Y1)
    (hmap : μ.map (fun ω ↦ (X1 ω, Y1 ω)) = μ.map (fun ω ↦ (X0 ω, Y0 ω)))
    {φ : α × β → ℝ} (hφ : Measurable φ) :
    ∫ ω, φ (X1 ω, Y1 ω) ∂μ = ∫ ω, φ (X0 ω, Y0 ω) ∂μ := by
  have h1 := integral_map (hX1.prodMk hY1).aemeasurable hφ.aestronglyMeasurable (μ := μ)
  have h0 := integral_map (hX0.prodMk hY0).aemeasurable hφ.aestronglyMeasurable (μ := μ)
  calc ∫ ω, φ (X1 ω, Y1 ω) ∂μ
      = ∫ p, φ p ∂(μ.map (fun ω ↦ (X1 ω, Y1 ω))) := h1.symm
    _ = ∫ p, φ p ∂(μ.map (fun ω ↦ (X0 ω, Y0 ω))) := by rw [hmap]
    _ = ∫ ω, φ (X0 ω, Y0 ω) ∂μ := h0

/-- Equivalence of integrability for measurable functions of identically distributed pairs. -/
theorem integrable_comp_iff_of_map_prod_eq {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    [MeasurableSpace β] {μ : Measure Ω} {X0 X1 : Ω → α} {Y0 Y1 : Ω → β}
    (hX0 : Measurable X0) (hY0 : Measurable Y0) (hX1 : Measurable X1) (hY1 : Measurable Y1)
    (hmap : μ.map (fun ω ↦ (X1 ω, Y1 ω)) = μ.map (fun ω ↦ (X0 ω, Y0 ω)))
    {φ : α × β → ℝ} (hφ : Measurable φ) :
    Integrable (fun ω ↦ φ (X1 ω, Y1 ω)) μ ↔ Integrable (fun ω ↦ φ (X0 ω, Y0 ω)) μ := by
  have h1 : Integrable (fun ω ↦ φ (X1 ω, Y1 ω)) μ ↔
      Integrable φ (μ.map (fun ω ↦ (X1 ω, Y1 ω))) :=
    (integrable_map_measure hφ.aestronglyMeasurable (hX1.prodMk hY1).aemeasurable).symm
  have h0 : Integrable (fun ω ↦ φ (X0 ω, Y0 ω)) μ ↔
      Integrable φ (μ.map (fun ω ↦ (X0 ω, Y0 ω))) :=
    (integrable_map_measure hφ.aestronglyMeasurable (hX0.prodMk hY0).aemeasurable).symm
  rw [h1, hmap, ← h0]

/-- Transfer of square integrability from `Y0` to `Y1` when `(X1, Y1)` and `(X0, Y0)` share law. -/
theorem integrable_sq_of_map_prod_eq {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} {X0 X1 : Ω → α} {Y0 Y1 : Ω → ℝ}
    (hX0 : Measurable X0) (hY0 : Measurable Y0) (hX1 : Measurable X1) (hY1 : Measurable Y1)
    (hmap : μ.map (fun ω ↦ (X1 ω, Y1 ω)) = μ.map (fun ω ↦ (X0 ω, Y0 ω)))
    (hsq : Integrable (fun ω ↦ Y0 ω ^ 2) μ) :
    Integrable (fun ω ↦ Y1 ω ^ 2) μ := by
  have hφ : Measurable (fun p : α × ℝ ↦ p.2 ^ 2) := measurable_snd.pow_const 2
  exact (integrable_comp_iff_of_map_prod_eq hX0 hY0 hX1 hY1 hmap hφ).mpr hsq

/-- Transfer of second moment from `Y0` to `Y1` when `(X1, Y1)` and `(X0, Y0)` share law. -/
theorem integral_sq_eq_of_map_prod_eq {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} {X0 X1 : Ω → α} {Y0 Y1 : Ω → ℝ}
    (hX0 : Measurable X0) (hY0 : Measurable Y0) (hX1 : Measurable X1) (hY1 : Measurable Y1)
    (hmap : μ.map (fun ω ↦ (X1 ω, Y1 ω)) = μ.map (fun ω ↦ (X0 ω, Y0 ω))) :
    ∫ ω, Y1 ω ^ 2 ∂μ = ∫ ω, Y0 ω ^ 2 ∂μ :=
  integral_comp_eq_of_map_prod_eq hX0 hY0 hX1 hY1 hmap (measurable_snd.pow_const 2)

/-- Transfer of tail probability `μ.real {ω | β < Y1 ω ^ 2}` to `Y0`. -/
theorem measureReal_sq_gt_eq_of_map_prod_eq {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {μ : Measure Ω} {X0 X1 : Ω → α} {Y0 Y1 : Ω → ℝ}
    (hX0 : Measurable X0) (hY0 : Measurable Y0) (hX1 : Measurable X1) (hY1 : Measurable Y1)
    (hmap : μ.map (fun ω ↦ (X1 ω, Y1 ω)) = μ.map (fun ω ↦ (X0 ω, Y0 ω))) (β : ℝ) :
    μ.real {ω | β < Y1 ω ^ 2} = μ.real {ω | β < Y0 ω ^ 2} := by
  have hs : MeasurableSet {y : ℝ | β < y ^ 2} :=
    measurableSet_lt measurable_const (measurable_id.pow_const 2)
  have hm := map_snd_eq_of_map_prod_eq hX0 hY0 hX1 hY1 hmap
  have h1 : μ.real {ω | β < Y1 ω ^ 2} = (μ.map Y1).real {y : ℝ | β < y ^ 2} := by
    rw [Measure.real_def, Measure.real_def, Measure.map_apply hY1 hs]
    rfl
  have h0 : μ.real {ω | β < Y0 ω ^ 2} = (μ.map Y0).real {y : ℝ | β < y ^ 2} := by
    rw [Measure.real_def, Measure.real_def, Measure.map_apply hY0 hs]
    rfl
  rw [h1, hm, ← h0]

/-- Transfer of truncated second-moment tail integral to `Y0`. -/
theorem integral_sq_mul_indicator_sq_gt_eq_of_map_prod_eq {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {μ : Measure Ω} {X0 X1 : Ω → α} {Y0 Y1 : Ω → ℝ}
    (hX0 : Measurable X0) (hY0 : Measurable Y0) (hX1 : Measurable X1) (hY1 : Measurable Y1)
    (hmap : μ.map (fun ω ↦ (X1 ω, Y1 ω)) = μ.map (fun ω ↦ (X0 ω, Y0 ω))) (β : ℝ) :
    ∫ ω, (Y1 ω ^ 2) * ({ω | β < Y1 ω ^ 2}.indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ =
      ∫ ω, (Y0 ω ^ 2) * ({ω | β < Y0 ω ^ 2}.indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ := by
  have hs : MeasurableSet {y : ℝ | β < y ^ 2} :=
    measurableSet_lt measurable_const (measurable_id.pow_const 2)
  have hφ : Measurable (fun p : α × ℝ ↦
      p.2 ^ 2 * {y : ℝ | β < y ^ 2}.indicator (fun _ ↦ (1 : ℝ)) p.2) :=
    (measurable_snd.pow_const 2).mul ((measurable_one.indicator hs).comp measurable_snd)
  exact integral_comp_eq_of_map_prod_eq hX0 hY0 hX1 hY1 hmap hφ

end SubGaussianMoments

/-! ### Truncated Regression Function `mTrunc` and Bayes Identities -/

section TruncatedRegression

/-- Truncated regression function `m_β(x) = E{T_β(Y) | X = x}` via conditional kernel. -/
noncomputable def mTrunc {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {d : ℕ} (X0 : Ω → EuclideanSpace ℝ (Fin d)) (Y0 : Ω → ℝ) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y, trunc β y ∂((μ.map (fun ω ↦ (X0 ω, Y0 ω))).condKernel x)

lemma mTrunc_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {d : ℕ} (X0 : Ω → EuclideanSpace ℝ (Fin d)) (Y0 : Ω → ℝ) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    mTrunc μ X0 Y0 β x =
      ∫ y, trunc β y ∂((μ.map (fun ω ↦ (X0 ω, Y0 ω))).condKernel x) := rfl

/-- Strong measurability of `mTrunc μ X0 Y0 β`. -/
theorem stronglyMeasurable_mTrunc {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {d : ℕ} (X0 : Ω → EuclideanSpace ℝ (Fin d)) (Y0 : Ω → ℝ) (β : ℝ) :
    StronglyMeasurable (mTrunc μ X0 Y0 β) :=
  (continuous_trunc β).stronglyMeasurable.integral_kernel

/-- Measurability of `mTrunc μ X0 Y0 β`. -/
@[fun_prop]
theorem measurable_mTrunc {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {d : ℕ} (X0 : Ω → EuclideanSpace ℝ (Fin d)) (Y0 : Ω → ℝ) (β : ℝ) :
    Measurable (mTrunc μ X0 Y0 β) :=
  (stronglyMeasurable_mTrunc μ X0 Y0 β).measurable

private lemma abs_trunc_le_abs (β z : ℝ) : |trunc β z| ≤ |β| := by
  by_cases hβ : 0 ≤ β
  · exact (abs_trunc_le hβ z).trans (le_abs_self β)
  · have hlt : β < 0 := lt_of_not_ge hβ
    rw [trunc_def]
    have hmin : min β z ≤ β := min_le_left _ _
    have hle : min β z ≤ -β := hmin.trans (by linarith)
    rw [max_eq_left hle, abs_neg]

private lemma abs_mTrunc_le_abs {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {d : ℕ} (X0 : Ω → EuclideanSpace ℝ (Fin d)) (Y0 : Ω → ℝ) (β : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    |mTrunc μ X0 Y0 β x| ≤ |β| := by
  rw [mTrunc_def]
  set ν := (μ.map (fun ω ↦ (X0 ω, Y0 ω))).condKernel x
  have hprob : IsProbabilityMeasure ν := IsMarkovKernel.isProbabilityMeasure x
  have hint : Integrable (trunc β) ν :=
    Integrable.of_bound (continuous_trunc β).aestronglyMeasurable |β|
      (Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using abs_trunc_le_abs β y)
  have hnorm : |∫ y, trunc β y ∂ν| ≤ ∫ y, |trunc β y| ∂ν := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (trunc β) (μ := ν)
  have hmono : ∫ y, |trunc β y| ∂ν ≤ ∫ _ : ℝ, |β| ∂ν :=
    integral_mono hint.abs (integrable_const _) fun y ↦ abs_trunc_le_abs β y
  have hconst : ∫ _ : ℝ, |β| ∂ν = |β| := by simp
  exact hnorm.trans (hmono.trans_eq hconst)

/-- Uniform pointwise bound `|mTrunc μ X0 Y0 β x| ≤ β` whenever `0 ≤ β`. -/
theorem abs_mTrunc_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {d : ℕ} (X0 : Ω → EuclideanSpace ℝ (Fin d)) (Y0 : Ω → ℝ) {β : ℝ} (hβ : 0 ≤ β)
    (x : EuclideanSpace ℝ (Fin d)) :
    |mTrunc μ X0 Y0 β x| ≤ β :=
  (abs_mTrunc_le_abs μ X0 Y0 β x).trans_eq (abs_of_nonneg hβ)

/-- Tower property for `mTrunc` against any `L¹(μ.map X0)` measurable test function `φ`. -/
theorem integral_mul_mTrunc_eq_of_integrable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {d : ℕ} {X0 : Ω → EuclideanSpace ℝ (Fin d)} {Y0 : Ω → ℝ}
    (hX0 : Measurable X0) (hY0 : Measurable Y0) (β : ℝ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφm : Measurable φ)
    (hφ_int : Integrable φ (μ.map X0)) :
    ∫ ω, φ (X0 ω) * trunc β (Y0 ω) ∂μ =
      ∫ ω, φ (X0 ω) * mTrunc μ X0 Y0 β (X0 ω) ∂μ := by
  set ρ := μ.map (fun ω ↦ (X0 ω, Y0 ω))
  have hXY : Measurable (fun ω ↦ (X0 ω, Y0 ω)) := hX0.prodMk hY0
  have hfst : ρ.fst = μ.map X0 := Measure.fst_map_prodMk hX0 hY0
  have hfst' : ρ.map Prod.fst = μ.map X0 := hfst
  have hφ_fst : Integrable φ (ρ.map Prod.fst) := by rw [hfst']; exact hφ_int
  have hφ_prod : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ φ p.1) ρ :=
    (integrable_map_measure hφm.aestronglyMeasurable measurable_fst.aemeasurable).mp hφ_fst
  have hf_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ φ p.1 * trunc β p.2) ρ := by
    refine hφ_prod.mul_bdd (c := |β|)
      ((measurable_trunc β).comp measurable_snd).aestronglyMeasurable ?_
    refine Eventually.of_forall fun p ↦ ?_
    simpa [Real.norm_eq_abs] using abs_trunc_le_abs β p.2
  have hkern := Measure.integral_condKernel hf_int
  have hleft : ∫ x, (∫ y, φ x * trunc β y ∂(ρ.condKernel x)) ∂ρ.fst =
      ∫ ω, φ (X0 ω) * mTrunc μ X0 Y0 β (X0 ω) ∂μ := by
    have hin : (fun x ↦ ∫ y, φ x * trunc β y ∂(ρ.condKernel x)) =
        fun x ↦ φ x * mTrunc μ X0 Y0 β x := by
      ext x
      rw [integral_const_mul, mTrunc_def]
    rw [hin, hfst]
    exact integral_map hX0.aemeasurable (hφm.mul (measurable_mTrunc μ X0 Y0 β)).aestronglyMeasurable
  have hright : ∫ p, φ p.1 * trunc β p.2 ∂ρ = ∫ ω, φ (X0 ω) * trunc β (Y0 ω) ∂μ := by
    refine integral_map hXY.aemeasurable ?_
    exact ((hφm.comp measurable_fst).mul ((measurable_trunc β).comp measurable_snd))
      |>.aestronglyMeasurable
  exact hright.symm.trans (hkern.symm.trans hleft)

/-- Tower property for `mTrunc` against any bounded measurable test function `φ`. -/
theorem integral_mul_mTrunc_eq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {d : ℕ} {X0 : Ω → EuclideanSpace ℝ (Fin d)} {Y0 : Ω → ℝ}
    (hX0 : Measurable X0) (hY0 : Measurable Y0) (β : ℝ)
    {φ : EuclideanSpace ℝ (Fin d) → ℝ} (hφm : Measurable φ) (hφb : ∃ C : ℝ, ∀ x, |φ x| ≤ C) :
    ∫ ω, φ (X0 ω) * trunc β (Y0 ω) ∂μ =
      ∫ ω, φ (X0 ω) * mTrunc μ X0 Y0 β (X0 ω) ∂μ := by
  obtain ⟨C, hC⟩ := hφb
  have hφ_int : Integrable φ (μ.map X0) :=
    Integrable.of_bound hφm.aestronglyMeasurable C
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hC x)
  exact integral_mul_mTrunc_eq_of_integrable hX0 hY0 β hφm hφ_int

/-- Conditional expectation `m(X) = E[Y | X]` agrees `μ.map X0`-a.e. with the conditional
kernel integral `x ↦ ∫ y, y ∂((μ.map (X0, Y0)).condKernel x)`. -/
theorem m_ae_eq_integral_condKernel {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {d : ℕ} {X0 : Ω → EuclideanSpace ℝ (Fin d)} {Y0 : Ω → ℝ}
    (hX0 : Measurable X0) (hY0 : Measurable Y0) (hY0_int : Integrable Y0 μ)
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm : Measurable m)
    (hm_cond : ∀ᵐ ω ∂μ, μ[Y0 | MeasurableSpace.comap X0 inferInstance] ω = m (X0 ω)) :
    ∀ᵐ x ∂(μ.map X0), m x = ∫ y, y ∂((μ.map (fun ω ↦ (X0 ω, Y0 ω))).condKernel x) := by
  set ρ := μ.map (fun ω ↦ (X0 ω, Y0 ω))
  have hXY : Measurable (fun ω ↦ (X0 ω, Y0 ω)) := hX0.prodMk hY0
  have hfst : ρ.fst = μ.map X0 := Measure.fst_map_prodMk hX0 hY0
  have hprod_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.2) ρ :=
    (integrable_map_measure measurable_snd.aestronglyMeasurable hXY.aemeasurable).mpr hY0_int
  have hm_comp_int : Integrable (fun ω ↦ m (X0 ω)) μ := integrable_condExp.congr hm_cond
  have hm_int : Integrable m (μ.map X0) :=
    (integrable_map_measure hm.aestronglyMeasurable hX0.aemeasurable).mpr hm_comp_int
  have hg_int : Integrable (fun x ↦ ∫ y, y ∂(ρ.condKernel x)) (μ.map X0) := by
    rw [← hfst]
    exact hprod_int.integral_condKernel
  refine hm_int.ae_eq_of_forall_setIntegral_eq _ _ hg_int fun s hs _ ↦ ?_
  have hs_comap : MeasurableSet[MeasurableSpace.comap X0 inferInstance] (X0 ⁻¹' s) := ⟨s, hs, rfl⟩
  have h_ce : ∫ ω in X0 ⁻¹' s, μ[Y0 | MeasurableSpace.comap X0 inferInstance] ω ∂μ =
      ∫ ω in X0 ⁻¹' s, Y0 ω ∂μ := setIntegral_condExp hX0.comap_le hY0_int hs_comap
  have hm_s : ∫ x in s, m x ∂(μ.map X0) = ∫ ω in X0 ⁻¹' s, m (X0 ω) ∂μ :=
    setIntegral_map hs hm.aestronglyMeasurable hX0.aemeasurable
  have h_ae_s : ∫ ω in X0 ⁻¹' s, m (X0 ω) ∂μ =
      ∫ ω in X0 ⁻¹' s, μ[Y0 | MeasurableSpace.comap X0 inferInstance] ω ∂μ :=
    setIntegral_congr_ae (hX0 hs) (hm_cond.mono fun ω hω _ ↦ hω.symm)
  have h_prod_s : ∫ ω in X0 ⁻¹' s, Y0 ω ∂μ = ∫ p in s ×ˢ Set.univ, p.2 ∂ρ := by
    have hpre : (fun ω ↦ (X0 ω, Y0 ω)) ⁻¹' (s ×ˢ Set.univ) = X0 ⁻¹' s := by ext ω; simp
    rw [← hpre]
    exact (setIntegral_map (hs.prod MeasurableSet.univ) measurable_snd.aestronglyMeasurable
      hXY.aemeasurable).symm
  have h_kern_s : ∫ p in s ×ˢ Set.univ, p.2 ∂ρ =
      ∫ x in s, ∫ y, y ∂(ρ.condKernel x) ∂ρ.fst :=
    (Measure.setIntegral_condKernel_univ_right hs hprod_int.integrableOn).symm
  rw [hm_s, h_ae_s, h_ce, h_prod_s, h_kern_s, hfst]

private lemma sq_integral_le_integral_sq {ν : Measure ℝ} [IsProbabilityMeasure ν]
    (hsq : Integrable (fun y : ℝ ↦ y ^ 2) ν) :
    (∫ y, y ∂ν) ^ 2 ≤ ∫ y, y ^ 2 ∂ν := by
  have hy_int : Integrable (fun y : ℝ ↦ y) ν := by
    have hsum : Integrable (fun y : ℝ ↦ (1 : ℝ) + y ^ 2) ν := (integrable_const (1 : ℝ)).add hsq
    refine hsum.mono' measurable_id.aestronglyMeasurable ?_
    refine Eventually.of_forall fun y ↦ ?_
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs y, sq_nonneg (|y| - 1)]
  set c := ∫ y, y ∂ν
  have hnn : 0 ≤ ∫ y, (y - c) ^ 2 ∂ν := integral_nonneg fun y ↦ sq_nonneg _
  have hexp : ∫ y, (y - c) ^ 2 ∂ν = (∫ y, y ^ 2 ∂ν) - c ^ 2 := by
    have heq : (fun y : ℝ ↦ (y - c) ^ 2) =
        fun y ↦ (y ^ 2 + (-2 * c) * y) + c ^ 2 := by ext y; ring
    have h12 : Integrable (fun y : ℝ ↦ y ^ 2 + (-2 * c) * y) ν :=
      hsq.add (hy_int.const_mul (-2 * c))
    rw [heq, integral_add h12 (integrable_const _),
      integral_add hsq (hy_int.const_mul (-2 * c)), integral_const_mul, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul, c]
    ring
  linarith

private lemma integrable_sq_of_condExp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {d : ℕ} {X0 : Ω → EuclideanSpace ℝ (Fin d)} {Y0 : Ω → ℝ}
    (hX0 : Measurable X0) (hY0 : Measurable Y0) (hY0_sq : Integrable (fun ω ↦ Y0 ω ^ 2) μ)
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm : Measurable m)
    (hm_cond : ∀ᵐ ω ∂μ, μ[Y0 | MeasurableSpace.comap X0 inferInstance] ω = m (X0 ω)) :
    Integrable (fun x ↦ m x ^ 2) (μ.map X0) := by
  have hY0_int : Integrable Y0 μ := by
    have hsum : Integrable (fun ω ↦ (1 : ℝ) + Y0 ω ^ 2) μ := (integrable_const (1 : ℝ)).add hY0_sq
    refine hsum.mono' hY0.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (Y0 ω), sq_nonneg (|Y0 ω| - 1)]
  set ρ := μ.map (fun ω ↦ (X0 ω, Y0 ω))
  have hXY : Measurable (fun ω ↦ (X0 ω, Y0 ω)) := hX0.prodMk hY0
  have hfst : ρ.fst = μ.map X0 := Measure.fst_map_prodMk hX0 hY0
  have hprod_sq : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.2 ^ 2) ρ :=
    (integrable_map_measure (measurable_snd.pow_const 2).aestronglyMeasurable
      hXY.aemeasurable).mpr hY0_sq
  have hkern_int : Integrable (fun x ↦ ∫ y, y ^ 2 ∂(ρ.condKernel x)) (μ.map X0) := by
    rw [← hfst]
    exact hprod_sq.integral_condKernel
  have hkern_ae : ∀ᵐ x ∂(μ.map X0), Integrable (fun y : ℝ ↦ y ^ 2) (ρ.condKernel x) := by
    rw [← hfst]
    exact hprod_sq.condKernel_ae
  have hm_ae := m_ae_eq_integral_condKernel hX0 hY0 hY0_int hm hm_cond
  refine hkern_int.mono' (hm.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hkern_ae, hm_ae] with x hx_int hx_eq
  have hprob : IsProbabilityMeasure (ρ.condKernel x) := IsMarkovKernel.isProbabilityMeasure x
  rw [Real.norm_of_nonneg (sq_nonneg _), hx_eq]
  exact sq_integral_le_integral_sq hx_int

/-- `L¹` distance between `m` and `mTrunc μ X0 Y0 β` is bounded by the tail integral of `|Y0|`. -/
theorem l2Error_sub_mTrunc_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {d : ℕ} {X0 : Ω → EuclideanSpace ℝ (Fin d)} {Y0 : Ω → ℝ}
    (hX0 : Measurable X0) (hY0 : Measurable Y0) (hY0_int : Integrable Y0 μ)
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm : Measurable m)
    (hm_cond : ∀ᵐ ω ∂μ, μ[Y0 | MeasurableSpace.comap X0 inferInstance] ω = m (X0 ω))
    {β : ℝ} (hβ : 0 ≤ β) :
    ∫ x, |m x - mTrunc μ X0 Y0 β x| ∂(μ.map X0) ≤
      ∫ ω, |Y0 ω| * ({ω | β < |Y0 ω|}.indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ := by
  set ρ := μ.map (fun ω ↦ (X0 ω, Y0 ω))
  have hXY : Measurable (fun ω ↦ (X0 ω, Y0 ω)) := hX0.prodMk hY0
  have hfst : ρ.fst = μ.map X0 := Measure.fst_map_prodMk hX0 hY0
  have hprod_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.2) ρ :=
    (integrable_map_measure measurable_snd.aestronglyMeasurable hXY.aemeasurable).mpr hY0_int
  have hkern_ae : ∀ᵐ x ∂(μ.map X0), Integrable (fun y : ℝ ↦ y) (ρ.condKernel x) := by
    rw [← hfst]
    exact hprod_int.condKernel_ae
  have hm_ae := m_ae_eq_integral_condKernel hX0 hY0 hY0_int hm hm_cond
  have hm_comp_int : Integrable (fun ω ↦ m (X0 ω)) μ := integrable_condExp.congr hm_cond
  have hm_int : Integrable m (μ.map X0) :=
    (integrable_map_measure hm.aestronglyMeasurable hX0.aemeasurable).mpr hm_comp_int
  have hmT_int : Integrable (mTrunc μ X0 Y0 β) (μ.map X0) :=
    Integrable.of_bound (measurable_mTrunc μ X0 Y0 β).aestronglyMeasurable β
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using abs_mTrunc_le μ X0 Y0 hβ x)
  have hlhs_int : Integrable (fun x ↦ |m x - mTrunc μ X0 Y0 β x|) (μ.map X0) :=
    (hm_int.sub hmT_int).abs
  let tail : ℝ → ℝ := fun y ↦ |y| * ({z : ℝ | β < |z|}.indicator (fun _ ↦ (1 : ℝ)) y)
  have htail_set : MeasurableSet {z : ℝ | β < |z|} :=
    measurableSet_lt measurable_const continuous_abs.measurable
  have htail_meas : Measurable tail :=
    continuous_abs.measurable.mul (measurable_one.indicator htail_set)
  have hprod_tail_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ tail p.2) ρ := by
    refine hprod_int.abs.mono' (htail_meas.comp measurable_snd).aestronglyMeasurable ?_
    refine Eventually.of_forall fun p ↦ ?_
    have hnn : 0 ≤ tail p.2 :=
      mul_nonneg (abs_nonneg _) (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
    rw [Real.norm_of_nonneg hnn]
    by_cases hp : β < |p.2|
    · have hmem : p.2 ∈ {z : ℝ | β < |z|} := hp
      simp [tail, hmem]
    · have hmem : p.2 ∉ {z : ℝ | β < |z|} := hp
      simp [tail, hmem, abs_nonneg]
  have hrhs_int : Integrable (fun x ↦ ∫ y, tail y ∂(ρ.condKernel x)) (μ.map X0) := by
    rw [← hfst]
    exact hprod_tail_int.integral_condKernel
  have hae_le : ∀ᵐ x ∂(μ.map X0),
      |m x - mTrunc μ X0 Y0 β x| ≤ ∫ y, tail y ∂(ρ.condKernel x) := by
    filter_upwards [hkern_ae, hm_ae] with x hx_int hx_eq
    have hprob : IsProbabilityMeasure (ρ.condKernel x) := IsMarkovKernel.isProbabilityMeasure x
    have htr_int : Integrable (trunc β) (ρ.condKernel x) :=
      Integrable.of_bound (continuous_trunc β).aestronglyMeasurable β
        (Eventually.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using abs_trunc_le hβ y)
    have htail_x_int : Integrable tail (ρ.condKernel x) := by
      refine hx_int.abs.mono' htail_meas.aestronglyMeasurable (Eventually.of_forall fun y ↦ ?_)
      have hnn : 0 ≤ tail y :=
        mul_nonneg (abs_nonneg _) (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
      rw [Real.norm_of_nonneg hnn]
      by_cases hy : β < |y|
      · have hmem : y ∈ {z : ℝ | β < |z|} := hy
        simp [tail, hmem]
      · have hmem : y ∉ {z : ℝ | β < |z|} := hy
        simp [tail, hmem, abs_nonneg]
    rw [hx_eq, mTrunc_def, ← integral_sub hx_int htr_int]
    have hnorm : |∫ y, (y - trunc β y) ∂(ρ.condKernel x)| ≤
        ∫ y, |y - trunc β y| ∂(ρ.condKernel x) := by
      simpa [Real.norm_eq_abs] using
        norm_integral_le_integral_norm (fun y ↦ y - trunc β y) (μ := ρ.condKernel x)
    refine hnorm.trans (integral_mono (hx_int.sub htr_int).abs htail_x_int fun y ↦ ?_)
    by_cases hy : β < |y|
    · have hmem : y ∈ {z : ℝ | β < |z|} := hy
      simp only [tail, hmem, indicator_of_mem, mul_one]
      rw [trunc_def]
      rcases lt_or_ge y 0 with hy_neg | hy_nn
      · rw [abs_of_neg hy_neg] at hy ⊢
        rw [min_eq_right (by linarith), max_eq_left (by linarith)]
        rw [abs_of_nonpos (by linarith)]
        linarith
      · rw [abs_of_nonneg hy_nn] at hy ⊢
        rw [min_eq_left (by linarith), max_eq_right (by linarith)]
        rw [abs_of_nonneg (by linarith)]
        linarith
    · have hmem : y ∉ {z : ℝ | β < |z|} := hy
      rw [show tail y = 0 by simp [tail, hmem]]
      rw [trunc_eq_self (not_lt.mp hy), sub_self, abs_zero]
  have h1 : ∫ x, |m x - mTrunc μ X0 Y0 β x| ∂(μ.map X0) ≤
      ∫ x, ∫ y, tail y ∂(ρ.condKernel x) ∂(μ.map X0) :=
    integral_mono_ae hlhs_int hrhs_int hae_le
  have h2 : ∫ x, ∫ y, tail y ∂(ρ.condKernel x) ∂(μ.map X0) =
      ∫ ω, |Y0 ω| * ({ω | β < |Y0 ω|}.indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ := by
    rw [← hfst, Measure.integral_condKernel hprod_tail_int]
    exact integral_map hXY.aemeasurable (htail_meas.comp measurable_snd).aestronglyMeasurable
  exact h1.trans_eq h2

/-- Bayes excess-risk identity for `m(x) = E[Y | X = x]` and any `L²(μ.map X0)` measurable
function `f`. -/
theorem bayes_excess_eq_l2_sq_of_integrable_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {d : ℕ} {X0 : Ω → EuclideanSpace ℝ (Fin d)} {Y0 : Ω → ℝ}
    (hX0 : Measurable X0) (hY0 : Measurable Y0) (hY0_sq : Integrable (fun ω ↦ Y0 ω ^ 2) μ)
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm : Measurable m)
    (hm_cond : ∀ᵐ ω ∂μ, μ[Y0 | MeasurableSpace.comap X0 inferInstance] ω = m (X0 ω))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf_sq : Integrable (fun x ↦ f x ^ 2) (μ.map X0)) :
    ∫ ω, ((f (X0 ω) - Y0 ω) ^ 2 - (m (X0 ω) - Y0 ω) ^ 2) ∂μ =
      ∫ x, (f x - m x) ^ 2 ∂(μ.map X0) := by
  have hm_sq : Integrable (fun x ↦ m x ^ 2) (μ.map X0) :=
    integrable_sq_of_condExp hX0 hY0 hY0_sq hm hm_cond
  have hY0_int : Integrable Y0 μ := by
    have hsum : Integrable (fun ω ↦ (1 : ℝ) + Y0 ω ^ 2) μ := (integrable_const (1 : ℝ)).add hY0_sq
    refine hsum.mono' hY0.aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (Y0 ω), sq_nonneg (|Y0 ω| - 1)]
  have hdiff_sq_map : Integrable (fun x ↦ (f x - m x) ^ 2) (μ.map X0) := by
    have hsum : Integrable (fun x ↦ 2 * f x ^ 2 + 2 * m x ^ 2) (μ.map X0) :=
      (hf_sq.const_mul 2).add (hm_sq.const_mul 2)
    refine hsum.mono' ((hf_meas.sub hm).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (f x + m x)]
  have hdiff_sq : Integrable (fun ω ↦ (f (X0 ω) - m (X0 ω)) ^ 2) μ :=
    (integrable_map_measure ((hf_meas.sub hm).pow_const 2).aestronglyMeasurable
      hX0.aemeasurable).mp hdiff_sq_map
  set ρ := μ.map (fun ω ↦ (X0 ω, Y0 ω))
  have hXY : Measurable (fun ω ↦ (X0 ω, Y0 ω)) := hX0.prodMk hY0
  have hfst : ρ.fst = μ.map X0 := Measure.fst_map_prodMk hX0 hY0
  have hfst' : ρ.map Prod.fst = μ.map X0 := hfst
  have hcross_prod_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      (f p.1 - m p.1) * (m p.1 - p.2)) ρ := by
    have hprod_meas : Measurable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        (f p.1 - m p.1) * (m p.1 - p.2)) :=
      ((hf_meas.sub hm).comp measurable_fst).mul ((hm.comp measurable_fst).sub measurable_snd)
    have hbound : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
        (f p.1 - m p.1) ^ 2 + (m p.1 ^ 2 + p.2 ^ 2)) ρ := by
      have h1 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ (f p.1 - m p.1) ^ 2) ρ :=
        (integrable_map_measure ((hf_meas.sub hm).pow_const 2).aestronglyMeasurable
          measurable_fst.aemeasurable).mp (hfst' ▸ hdiff_sq_map)
      have h2 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ m p.1 ^ 2) ρ :=
        (integrable_map_measure (hm.pow_const 2).aestronglyMeasurable
          measurable_fst.aemeasurable).mp (hfst' ▸ hm_sq)
      have h3 : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.2 ^ 2) ρ :=
        (integrable_map_measure (measurable_snd.pow_const 2).aestronglyMeasurable
          hXY.aemeasurable).mpr hY0_sq
      exact h1.add (h2.add h3)
    refine hbound.mono' hprod_meas.aestronglyMeasurable (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (f p.1 - m p.1), sq_abs (m p.1 - p.2),
      sq_nonneg (|f p.1 - m p.1| - |m p.1 - p.2|), sq_nonneg (m p.1 + p.2),
      abs_mul (f p.1 - m p.1) (m p.1 - p.2)]
  have hcross_int : Integrable (fun ω ↦ (f (X0 ω) - m (X0 ω)) * (m (X0 ω) - Y0 ω)) μ :=
    (integrable_map_measure
      (((hf_meas.sub hm).comp measurable_fst).mul
        ((hm.comp measurable_fst).sub measurable_snd)).aestronglyMeasurable
      hXY.aemeasurable).mp hcross_prod_int
  have hcross_zero : ∫ ω, (f (X0 ω) - m (X0 ω)) * (m (X0 ω) - Y0 ω) ∂μ = 0 := by
    have hmap_int : ∫ ω, (f (X0 ω) - m (X0 ω)) * (m (X0 ω) - Y0 ω) ∂μ =
        ∫ p, (f p.1 - m p.1) * (m p.1 - p.2) ∂ρ :=
      (integral_map hXY.aemeasurable (((hf_meas.sub hm).comp measurable_fst).mul
        ((hm.comp measurable_fst).sub measurable_snd)).aestronglyMeasurable).symm
    rw [hmap_int, ← Measure.integral_condKernel hcross_prod_int, hfst]
    have hprod_y : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.2) ρ :=
      (integrable_map_measure measurable_snd.aestronglyMeasurable hXY.aemeasurable).mpr hY0_int
    have hkern_ae : ∀ᵐ x ∂(μ.map X0), Integrable (fun y : ℝ ↦ y) (ρ.condKernel x) := by
      rw [← hfst]
      exact hprod_y.condKernel_ae
    have hm_ae := m_ae_eq_integral_condKernel hX0 hY0 hY0_int hm hm_cond
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hkern_ae, hm_ae] with x hx_int hx_eq
    have hprob : IsProbabilityMeasure (ρ.condKernel x) := IsMarkovKernel.isProbabilityMeasure x
    dsimp only [ρ] at hx_eq ⊢
    rw [integral_const_mul, integral_sub (integrable_const _) hx_int, integral_const]
    simp only [probReal_univ, smul_eq_mul, one_mul]
    rw [← hx_eq, sub_self, mul_zero]
    rfl
  have hid : (fun ω ↦ (f (X0 ω) - Y0 ω) ^ 2 - (m (X0 ω) - Y0 ω) ^ 2) =
      fun ω ↦ (f (X0 ω) - m (X0 ω)) ^ 2 + 2 * ((f (X0 ω) - m (X0 ω)) * (m (X0 ω) - Y0 ω)) := by
    ext ω; ring
  rw [hid, integral_add hdiff_sq (hcross_int.const_mul 2), integral_const_mul, hcross_zero,
    mul_zero, add_zero]
  exact (integral_map hX0.aemeasurable ((hf_meas.sub hm).pow_const 2).aestronglyMeasurable).symm

/-- Bayes excess-risk identity for `m(x) = E[Y | X = x]` and any bounded measurable `f`. -/
theorem bayes_excess_eq_l2_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {d : ℕ} {X0 : Ω → EuclideanSpace ℝ (Fin d)} {Y0 : Ω → ℝ}
    (hX0 : Measurable X0) (hY0 : Measurable Y0) (hY0_sq : Integrable (fun ω ↦ Y0 ω ^ 2) μ)
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm : Measurable m)
    (hm_cond : ∀ᵐ ω ∂μ, μ[Y0 | MeasurableSpace.comap X0 inferInstance] ω = m (X0 ω))
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf_bd : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    ∫ ω, ((f (X0 ω) - Y0 ω) ^ 2 - (m (X0 ω) - Y0 ω) ^ 2) ∂μ =
      ∫ x, (f x - m x) ^ 2 ∂(μ.map X0) := by
  obtain ⟨C, hC⟩ := hf_bd
  have hf_sq : Integrable (fun x ↦ f x ^ 2) (μ.map X0) := by
    refine Integrable.of_bound (hf_meas.pow_const 2).aestronglyMeasurable (C ^ 2) ?_
    refine Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (f x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2
  exact bayes_excess_eq_l2_sq_of_integrable_sq hX0 hY0 hY0_sq hm hm_cond hf_meas hf_sq

/-- Bayes excess-risk identity for `mTrunc μ X0 Y0 β` and any `L²(μ.map X0)` measurable `f`. -/
theorem bayes_excess_trunc_eq_l2_sq_of_integrable_sq {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {d : ℕ} {X0 : Ω → EuclideanSpace ℝ (Fin d)}
    {Y0 : Ω → ℝ} (hX0 : Measurable X0) (hY0 : Measurable Y0) (β : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf_sq : Integrable (fun x ↦ f x ^ 2) (μ.map X0)) :
    ∫ ω, ((f (X0 ω) - trunc β (Y0 ω)) ^ 2 -
        (mTrunc μ X0 Y0 β (X0 ω) - trunc β (Y0 ω)) ^ 2) ∂μ =
      ∫ x, (f x - mTrunc μ X0 Y0 β x) ^ 2 ∂(μ.map X0) := by
  let mT := mTrunc μ X0 Y0 β
  have hmT_meas : Measurable mT := measurable_mTrunc μ X0 Y0 β
  have hmT_bd : ∀ x, |mT x| ≤ |β| := fun x ↦ abs_mTrunc_le_abs μ X0 Y0 β x
  have hmT_sq : Integrable (fun x ↦ mT x ^ 2) (μ.map X0) :=
    Integrable.of_bound (hmT_meas.pow_const 2).aestronglyMeasurable (|β| ^ 2)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (mT x)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hmT_bd x) 2)
  have hdiff_sq_map : Integrable (fun x ↦ (f x - mT x) ^ 2) (μ.map X0) := by
    have hsum : Integrable (fun x ↦ 2 * f x ^ 2 + 2 * mT x ^ 2) (μ.map X0) :=
      (hf_sq.const_mul 2).add (hmT_sq.const_mul 2)
    refine hsum.mono' ((hf_meas.sub hmT_meas).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (f x + mT x)]
  have hdiff_sq : Integrable (fun ω ↦ (f (X0 ω) - mT (X0 ω)) ^ 2) μ :=
    (integrable_map_measure ((hf_meas.sub hmT_meas).pow_const 2).aestronglyMeasurable
      hX0.aemeasurable).mp hdiff_sq_map
  have hf_int_map : Integrable f (μ.map X0) := by
    have hsum : Integrable (fun x ↦ (1 : ℝ) + f x ^ 2) (μ.map X0) :=
      (integrable_const (1 : ℝ)).add hf_sq
    refine hsum.mono' hf_meas.aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs]
    nlinarith [sq_abs (f x), sq_nonneg (|f x| - 1)]
  have hmT_int_map : Integrable mT (μ.map X0) :=
    Integrable.of_bound hmT_meas.aestronglyMeasurable |β|
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using hmT_bd x)
  have hφ_int_map : Integrable (fun x ↦ f x - mT x) (μ.map X0) := hf_int_map.sub hmT_int_map
  have hφ_int : Integrable (fun ω ↦ f (X0 ω) - mT (X0 ω)) μ :=
    (integrable_map_measure (hf_meas.sub hmT_meas).aestronglyMeasurable hX0.aemeasurable).mp
      hφ_int_map
  have hcross1 : Integrable (fun ω ↦ (f (X0 ω) - mT (X0 ω)) * mT (X0 ω)) μ :=
    hφ_int.mul_bdd (hmT_meas.comp hX0).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hmT_bd (X0 ω))
  have hcross2 : Integrable (fun ω ↦ (f (X0 ω) - mT (X0 ω)) * trunc β (Y0 ω)) μ :=
    hφ_int.mul_bdd ((measurable_trunc β).comp hY0).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ by
        simpa [Real.norm_eq_abs] using abs_trunc_le_abs β (Y0 ω))
  have hcross_int :
      Integrable (fun ω ↦ (f (X0 ω) - mT (X0 ω)) * (mT (X0 ω) - trunc β (Y0 ω))) μ := by
    have heq : (fun ω ↦ (f (X0 ω) - mT (X0 ω)) * (mT (X0 ω) - trunc β (Y0 ω))) =
        fun ω ↦ (f (X0 ω) - mT (X0 ω)) * mT (X0 ω) -
          (f (X0 ω) - mT (X0 ω)) * trunc β (Y0 ω) := by ext ω; ring
    rw [heq]
    exact hcross1.sub hcross2
  have hcross_zero :
      ∫ ω, (f (X0 ω) - mT (X0 ω)) * (mT (X0 ω) - trunc β (Y0 ω)) ∂μ = 0 := by
    have heq : (fun ω ↦ (f (X0 ω) - mT (X0 ω)) * (mT (X0 ω) - trunc β (Y0 ω))) =
        fun ω ↦ (f (X0 ω) - mT (X0 ω)) * mT (X0 ω) -
          (f (X0 ω) - mT (X0 ω)) * trunc β (Y0 ω) := by ext ω; ring
    rw [heq, integral_sub hcross1 hcross2]
    have ht := integral_mul_mTrunc_eq_of_integrable hX0 hY0 β (hf_meas.sub hmT_meas) hφ_int_map
    dsimp only [mT] at ht ⊢
    simp only [Pi.sub_apply] at ht
    rw [ht, sub_self]
  have hid : (fun ω ↦ (f (X0 ω) - trunc β (Y0 ω)) ^ 2 - (mT (X0 ω) - trunc β (Y0 ω)) ^ 2) =
      fun ω ↦ (f (X0 ω) - mT (X0 ω)) ^ 2 +
        2 * ((f (X0 ω) - mT (X0 ω)) * (mT (X0 ω) - trunc β (Y0 ω))) := by ext ω; ring
  rw [hid, integral_add hdiff_sq (hcross_int.const_mul 2), integral_const_mul, hcross_zero,
    mul_zero, add_zero]
  exact (integral_map hX0.aemeasurable
    ((hf_meas.sub hmT_meas).pow_const 2).aestronglyMeasurable).symm

/-- Bayes excess-risk identity for `mTrunc μ X0 Y0 β` and any bounded measurable `f`. -/
theorem bayes_excess_trunc_eq_l2_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {d : ℕ} {X0 : Ω → EuclideanSpace ℝ (Fin d)} {Y0 : Ω → ℝ}
    (hX0 : Measurable X0) (hY0 : Measurable Y0) (β : ℝ)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf_meas : Measurable f)
    (hf_bd : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    ∫ ω, ((f (X0 ω) - trunc β (Y0 ω)) ^ 2 -
        (mTrunc μ X0 Y0 β (X0 ω) - trunc β (Y0 ω)) ^ 2) ∂μ =
      ∫ x, (f x - mTrunc μ X0 Y0 β x) ^ 2 ∂(μ.map X0) := by
  obtain ⟨C, hC⟩ := hf_bd
  have hf_sq : Integrable (fun x ↦ f x ^ 2) (μ.map X0) := by
    refine Integrable.of_bound (hf_meas.pow_const 2).aestronglyMeasurable (C ^ 2) ?_
    refine Eventually.of_forall fun x ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (f x)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hC x) 2
  exact bayes_excess_trunc_eq_l2_sq_of_integrable_sq hX0 hY0 β hf_meas hf_sq

/-- First marginal of the truncated joint law `μ.map (fun ω ↦ (X0 ω, trunc β (Y0 ω)))` is
`μ.map X0`. -/
theorem fst_map_prod_trunc {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d : ℕ} {X0 : Ω → EuclideanSpace ℝ (Fin d)} {Y0 : Ω → ℝ}
    (hX0 : Measurable X0) (hY0 : Measurable Y0) (β : ℝ) :
    (μ.map (fun ω ↦ (X0 ω, trunc β (Y0 ω)))).fst = μ.map X0 :=
  Measure.fst_map_prodMk hX0 ((measurable_trunc β).comp hY0)

/-- The conditional expectation of the truncated response given `X0` under the truncated joint
measure agrees a.e. with `mTrunc μ X0 Y0 β`. -/
theorem integral_condKernel_trunc_ae_eq_mTrunc {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {d : ℕ} {X0 : Ω → EuclideanSpace ℝ (Fin d)} {Y0 : Ω → ℝ}
    (hX0 : Measurable X0) (hY0 : Measurable Y0) (β : ℝ) :
    ∀ᵐ x ∂(μ.map (fun ω ↦ (X0 ω, trunc β (Y0 ω)))).fst,
      ∫ z, z ∂((μ.map (fun ω ↦ (X0 ω, trunc β (Y0 ω)))).condKernel x) =
        mTrunc μ X0 Y0 β x := by
  set ρT := μ.map (fun ω ↦ (X0 ω, trunc β (Y0 ω)))
  set ρ := μ.map (fun ω ↦ (X0 ω, Y0 ω))
  have hXYT : Measurable (fun ω ↦ (X0 ω, trunc β (Y0 ω))) :=
    hX0.prodMk ((measurable_trunc β).comp hY0)
  have hfstT : ρT.fst = μ.map X0 := fst_map_prod_trunc μ hX0 hY0 β
  have hfst : ρ.fst = μ.map X0 := Measure.fst_map_prodMk hX0 hY0
  have hρT_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ p.2) ρT := by
    refine Integrable.of_bound measurable_snd.aestronglyMeasurable |β| ?_
    rw [ae_map_iff hXYT.aemeasurable (measurableSet_le measurable_snd.norm measurable_const)]
    exact Eventually.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using abs_trunc_le_abs β (Y0 ω)
  have hρ_int : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦ trunc β p.2) ρ :=
    Integrable.of_bound ((measurable_trunc β).comp measurable_snd).aestronglyMeasurable |β|
      (Eventually.of_forall fun p ↦ by simpa [Real.norm_eq_abs] using abs_trunc_le_abs β p.2)
  have hg1_int : Integrable (fun x ↦ ∫ z, z ∂(ρT.condKernel x)) ρT.fst :=
    hρT_int.integral_condKernel
  have hg2_int : Integrable (mTrunc μ X0 Y0 β) ρT.fst :=
    Integrable.of_bound (measurable_mTrunc μ X0 Y0 β).aestronglyMeasurable |β|
      (Eventually.of_forall fun x ↦ by
        simpa [Real.norm_eq_abs] using abs_mTrunc_le_abs μ X0 Y0 β x)
  refine hg1_int.ae_eq_of_forall_setIntegral_eq _ _ hg2_int fun s hs _ ↦ ?_
  have h1 : ∫ x in s, ∫ z, z ∂(ρT.condKernel x) ∂ρT.fst = ∫ p in s ×ˢ Set.univ, p.2 ∂ρT :=
    Measure.setIntegral_condKernel_univ_right hs hρT_int.integrableOn
  have h2 : ∫ p in s ×ˢ Set.univ, p.2 ∂ρT = ∫ ω in X0 ⁻¹' s, trunc β (Y0 ω) ∂μ := by
    have hpre : (fun ω ↦ (X0 ω, trunc β (Y0 ω))) ⁻¹' (s ×ˢ Set.univ) = X0 ⁻¹' s := by
      ext ω; simp
    rw [← hpre]
    exact setIntegral_map (hs.prod MeasurableSet.univ) measurable_snd.aestronglyMeasurable
      hXYT.aemeasurable
  have h3 : ∫ x in s, mTrunc μ X0 Y0 β x ∂ρT.fst = ∫ p in s ×ˢ Set.univ, trunc β p.2 ∂ρ := by
    have heq : (fun x ↦ mTrunc μ X0 Y0 β x) = fun x ↦ ∫ y, trunc β y ∂(ρ.condKernel x) := rfl
    rw [heq, hfstT, ← hfst]
    exact Measure.setIntegral_condKernel_univ_right hs hρ_int.integrableOn
  have h4 : ∫ p in s ×ˢ Set.univ, trunc β p.2 ∂ρ = ∫ ω in X0 ⁻¹' s, trunc β (Y0 ω) ∂μ := by
    have hpre : (fun ω ↦ (X0 ω, Y0 ω)) ⁻¹' (s ×ˢ Set.univ) = X0 ⁻¹' s := by
      ext ω; simp
    rw [← hpre]
    exact setIntegral_map (hs.prod MeasurableSet.univ)
      ((measurable_trunc β).comp measurable_snd).aestronglyMeasurable
      (hX0.prodMk hY0).aemeasurable
  rw [h1, h2, h3, h4]

end TruncatedRegression

/-! ### Five-Term `L²` Risk Decomposition and Termwise Bounds -/

section RiskDecomposition

/-- Good sample event `E_n = {ω | ∀ i, Y_i(ω)^2 ≤ β}`. -/
def goodSampleEvent {Ω : Type*} {n : ℕ} (Y : Fin n → Ω → ℝ) (β : ℝ) : Set Ω :=
  {ω | ∀ i : Fin n, Y i ω ^ 2 ≤ β}

lemma goodSampleEvent_def {Ω : Type*} {n : ℕ} (Y : Fin n → Ω → ℝ) (β : ℝ) :
    goodSampleEvent Y β = {ω | ∀ i : Fin n, Y i ω ^ 2 ≤ β} := rfl

@[simp]
lemma mem_goodSampleEvent_iff {Ω : Type*} {n : ℕ} {Y : Fin n → Ω → ℝ} {β : ℝ} {ω : Ω} :
    ω ∈ goodSampleEvent Y β ↔ ∀ i : Fin n, Y i ω ^ 2 ≤ β := Iff.rfl

theorem measurableSet_goodSampleEvent {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {Y : Fin n → Ω → ℝ} (hY : ∀ i : Fin n, Measurable (Y i)) (β : ℝ) :
    MeasurableSet (goodSampleEvent Y β) := by
  have heq : goodSampleEvent Y β = ⋂ i : Fin n, {ω | Y i ω ^ 2 ≤ β} := by
    ext ω; simp [goodSampleEvent_def]
  rw [heq]
  exact MeasurableSet.iInter fun i ↦ measurableSet_le ((hY i).pow_const 2) measurable_const

/-- Real-valued `{0, 1}` indicator `1_E(ω)` of an event `E : Set Ω`. -/
noncomputable def indEn {Ω : Type*} (E : Set Ω) (ω : Ω) : ℝ := E.indicator (fun _ ↦ 1) ω

lemma indEn_def {Ω : Type*} (E : Set Ω) (ω : Ω) :
    indEn E ω = E.indicator (fun _ ↦ 1) ω := rfl

@[simp]
lemma indEn_apply {Ω : Type*} (E : Set Ω) (ω : Ω) :
    indEn E ω = E.indicator (fun _ ↦ 1) ω := rfl

@[fun_prop]
theorem measurable_indEn {Ω : Type*} [MeasurableSpace Ω] {E : Set Ω} (hE : MeasurableSet E) :
    Measurable (indEn E) :=
  measurable_one.indicator hE

lemma indEn_add_compl {Ω : Type*} (E : Set Ω) (ω : Ω) : indEn E ω + indEn Eᶜ ω = 1 := by
  by_cases h : ω ∈ E <;> simp [h]

/-- First decomposition term `T_{1,n}`: truncation error in population `L²` risk on `E_n`. -/
noncomputable def riskTerm1 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {d n : ℕ} (X0 : Ω → EuclideanSpace ℝ (Fin d)) (Y0 : Ω → ℝ) (Y : Fin n → Ω → ℝ)
    (m : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (mn : Ω → EuclideanSpace ℝ (Fin d) → ℝ) (ω : Ω) : ℝ :=
  ((∫ x, (mn ω x - m x) ^ 2 ∂(μ.map X0)) -
    (∫ x, (mn ω x - mTrunc μ X0 Y0 β x) ^ 2 ∂(μ.map X0))) *
    (goodSampleEvent Y β).indicator (fun _ ↦ 1) ω

lemma riskTerm1_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {d n : ℕ} (X0 : Ω → EuclideanSpace ℝ (Fin d)) (Y0 : Ω → ℝ) (Y : Fin n → Ω → ℝ)
    (m : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (mn : Ω → EuclideanSpace ℝ (Fin d) → ℝ) (ω : Ω) :
    riskTerm1 μ X0 Y0 Y m β mn ω =
      ((∫ x, (mn ω x - m x) ^ 2 ∂(μ.map X0)) -
        (∫ x, (mn ω x - mTrunc μ X0 Y0 β x) ^ 2 ∂(μ.map X0))) *
        (goodSampleEvent Y β).indicator (fun _ ↦ 1) ω := rfl

/-- Second decomposition term `T_{2,n}`: relative empirical deviation of truncated excess risk on
`E_n`. -/
noncomputable def riskTerm2 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {d n : ℕ} (X0 : Ω → EuclideanSpace ℝ (Fin d)) (Y0 : Ω → ℝ)
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (Y : Fin n → Ω → ℝ) (β : ℝ)
    (mn : Ω → EuclideanSpace ℝ (Fin d) → ℝ) (ω : Ω) : ℝ :=
  ((∫ x, (mn ω x - mTrunc μ X0 Y0 β x) ^ 2 ∂(μ.map X0)) -
    2 * (n : ℝ)⁻¹ * ∑ i : Fin n,
      ((mn ω (X i ω) - trunc β (Y i ω)) ^ 2 -
        (mTrunc μ X0 Y0 β (X i ω) - trunc β (Y i ω)) ^ 2)) *
    (goodSampleEvent Y β).indicator (fun _ ↦ 1) ω

lemma riskTerm2_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {d n : ℕ} (X0 : Ω → EuclideanSpace ℝ (Fin d)) (Y0 : Ω → ℝ)
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (Y : Fin n → Ω → ℝ) (β : ℝ)
    (mn : Ω → EuclideanSpace ℝ (Fin d) → ℝ) (ω : Ω) :
    riskTerm2 μ X0 Y0 X Y β mn ω =
      ((∫ x, (mn ω x - mTrunc μ X0 Y0 β x) ^ 2 ∂(μ.map X0)) -
        2 * (n : ℝ)⁻¹ * ∑ i : Fin n,
          ((mn ω (X i ω) - trunc β (Y i ω)) ^ 2 -
            (mTrunc μ X0 Y0 β (X i ω) - trunc β (Y i ω)) ^ 2)) *
        (goodSampleEvent Y β).indicator (fun _ ↦ 1) ω := rfl

/-- Third decomposition term `T_{3,n}`: empirical risk truncation difference on `E_n`. -/
noncomputable def riskTerm3 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {d n : ℕ} (X0 : Ω → EuclideanSpace ℝ (Fin d)) (Y0 : Ω → ℝ)
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (Y : Fin n → Ω → ℝ)
    (m : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (mn : Ω → EuclideanSpace ℝ (Fin d) → ℝ) (ω : Ω) : ℝ :=
  (2 * (n : ℝ)⁻¹ * ∑ i : Fin n,
      ((mn ω (X i ω) - trunc β (Y i ω)) ^ 2 -
        (mTrunc μ X0 Y0 β (X i ω) - trunc β (Y i ω)) ^ 2) -
    2 * (n : ℝ)⁻¹ * ∑ i : Fin n,
      ((mn ω (X i ω) - Y i ω) ^ 2 - (m (X i ω) - Y i ω) ^ 2)) *
    (goodSampleEvent Y β).indicator (fun _ ↦ 1) ω

lemma riskTerm3_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    {d n : ℕ} (X0 : Ω → EuclideanSpace ℝ (Fin d)) (Y0 : Ω → ℝ)
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (Y : Fin n → Ω → ℝ)
    (m : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (mn : Ω → EuclideanSpace ℝ (Fin d) → ℝ) (ω : Ω) :
    riskTerm3 μ X0 Y0 X Y m β mn ω =
      (2 * (n : ℝ)⁻¹ * ∑ i : Fin n,
          ((mn ω (X i ω) - trunc β (Y i ω)) ^ 2 -
            (mTrunc μ X0 Y0 β (X i ω) - trunc β (Y i ω)) ^ 2) -
        2 * (n : ℝ)⁻¹ * ∑ i : Fin n,
          ((mn ω (X i ω) - Y i ω) ^ 2 - (m (X i ω) - Y i ω) ^ 2)) *
        (goodSampleEvent Y β).indicator (fun _ ↦ 1) ω := rfl

/-- Fourth decomposition term `T_{4,n}`: scaled empirical excess risk on `E_n`. -/
noncomputable def riskTerm4 {Ω : Type*} {d n : ℕ} (Y : Fin n → Ω → ℝ)
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (m : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (mn : Ω → EuclideanSpace ℝ (Fin d) → ℝ) (ω : Ω) : ℝ :=
  (2 * (n : ℝ)⁻¹ * ∑ i : Fin n, ((mn ω (X i ω) - Y i ω) ^ 2 - (m (X i ω) - Y i ω) ^ 2)) *
    (goodSampleEvent Y β).indicator (fun _ ↦ 1) ω

lemma riskTerm4_def {Ω : Type*} {d n : ℕ} (Y : Fin n → Ω → ℝ)
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (m : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (mn : Ω → EuclideanSpace ℝ (Fin d) → ℝ) (ω : Ω) :
    riskTerm4 Y X m β mn ω =
      (2 * (n : ℝ)⁻¹ * ∑ i : Fin n, ((mn ω (X i ω) - Y i ω) ^ 2 - (m (X i ω) - Y i ω) ^ 2)) *
        (goodSampleEvent Y β).indicator (fun _ ↦ 1) ω := rfl

/-- Fifth decomposition term `T_{5,n}`: population `L²` risk restricted to the bad sample event
`E_n^c`. -/
noncomputable def riskTerm5 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {d n : ℕ}
    (X0 : Ω → EuclideanSpace ℝ (Fin d)) (Y : Fin n → Ω → ℝ)
    (m : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (mn : Ω → EuclideanSpace ℝ (Fin d) → ℝ) (ω : Ω) : ℝ :=
  (∫ x, (mn ω x - m x) ^ 2 ∂(μ.map X0)) *
    (goodSampleEvent Y β)ᶜ.indicator (fun _ ↦ 1) ω

lemma riskTerm5_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) {d n : ℕ}
    (X0 : Ω → EuclideanSpace ℝ (Fin d)) (Y : Fin n → Ω → ℝ)
    (m : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (mn : Ω → EuclideanSpace ℝ (Fin d) → ℝ) (ω : Ω) :
    riskTerm5 μ X0 Y m β mn ω =
      (∫ x, (mn ω x - m x) ^ 2 ∂(μ.map X0)) *
        (goodSampleEvent Y β)ᶜ.indicator (fun _ ↦ 1) ω := rfl

/-- Exact pointwise five-term decomposition of the `L²` estimation error. -/
theorem l2Error_eq_sum_riskTerms {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {d n : ℕ} (X0 : Ω → EuclideanSpace ℝ (Fin d)) (Y0 : Ω → ℝ)
    (X : Fin n → Ω → EuclideanSpace ℝ (Fin d)) (Y : Fin n → Ω → ℝ)
    (m : EuclideanSpace ℝ (Fin d) → ℝ) (β : ℝ)
    (mn : Ω → EuclideanSpace ℝ (Fin d) → ℝ) (ω : Ω) :
    ∫ x, (mn ω x - m x) ^ 2 ∂(μ.map X0) =
      riskTerm1 μ X0 Y0 Y m β mn ω + riskTerm2 μ X0 Y0 X Y β mn ω +
        riskTerm3 μ X0 Y0 X Y m β mn ω + riskTerm4 Y X m β mn ω +
        riskTerm5 μ X0 Y m β mn ω := by
  simp only [riskTerm1_def, riskTerm2_def, riskTerm3_def, riskTerm4_def, riskTerm5_def]
  by_cases hω : ω ∈ goodSampleEvent Y β
  · simp [hω]
  · simp [hω]

theorem ae_mem_closedCube_of_map_eq_one {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {d : ℕ} {X0 : Ω → EuclideanSpace ℝ (Fin d)} {α : ℝ}
    (hcube : μ.map X0 (closedCube d α) = 1) :
    ∀ᵐ x ∂(μ.map X0), x ∈ closedCube d α := by
  rw [ae_iff]
  change (μ.map X0) (closedCube d α)ᶜ = 0
  exact (prob_compl_eq_zero_iff (measurableSet_closedCube d α)).mpr hcube

private lemma stronglyMeasurable_l2Error {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {d : ℕ} (X0 : Ω → EuclideanSpace ℝ (Fin d))
    (g : EuclideanSpace ℝ (Fin d) → ℝ) (hg : Measurable g)
    (mn : Ω → EuclideanSpace ℝ (Fin d) → ℝ)
    (hmn_meas : Measurable (fun p : Ω × EuclideanSpace ℝ (Fin d) ↦ mn p.1 p.2)) :
    StronglyMeasurable (fun ω ↦ ∫ x, (mn ω x - g x) ^ 2 ∂(μ.map X0)) := by
  let κ : Kernel Ω (EuclideanSpace ℝ (Fin d)) := Kernel.const Ω (μ.map X0)
  have hf : StronglyMeasurable (Function.uncurry fun ω x ↦ (mn ω x - g x) ^ 2) :=
    ((hmn_meas.sub (hg.comp measurable_snd)).pow_const 2).stronglyMeasurable
  simpa [κ] using hf.integral_kernel_prod_right (κ := κ)

private lemma integrable_l2Error_of_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (hprob : IsProbabilityMeasure μ) {d : ℕ}
    {X0 : Ω → EuclideanSpace ℝ (Fin d)} (hX0 : Measurable X0)
    {g : EuclideanSpace ℝ (Fin d) → ℝ} (hg : Measurable g) {B : ℝ}
    (hg_ae : ∀ᵐ x ∂(μ.map X0), |g x| ≤ B) {β : ℝ}
    {mn : Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hmn_meas : Measurable (fun p : Ω × EuclideanSpace ℝ (Fin d) ↦ mn p.1 p.2))
    (hmn_bd : ∀ ω x, |mn ω x| ≤ β) :
    Integrable (fun ω ↦ ∫ x, (mn ω x - g x) ^ 2 ∂(μ.map X0)) μ := by
  have hsm := stronglyMeasurable_l2Error μ X0 g hg mn hmn_meas
  refine Integrable.of_bound hsm.aestronglyMeasurable (2 * β ^ 2 + 2 * B ^ 2) ?_
  refine Eventually.of_forall fun ω ↦ ?_
  have hnn : 0 ≤ ∫ x, (mn ω x - g x) ^ 2 ∂(μ.map X0) := integral_nonneg fun x ↦ sq_nonneg _
  rw [Real.norm_of_nonneg hnn]
  have hmn_x : Measurable (mn ω) := hmn_meas.comp (measurable_const.prodMk measurable_id)
  have hint : Integrable (fun x ↦ (mn ω x - g x) ^ 2) (μ.map X0) := by
    refine (integrable_const (2 * β ^ 2 + 2 * B ^ 2)).mono'
      ((hmn_x.sub hg).pow_const 2).aestronglyMeasurable ?_
    filter_upwards [hg_ae] with x hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have h1 : mn ω x ^ 2 ≤ β ^ 2 := by
      rw [← sq_abs (mn ω x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hmn_bd ω x) 2
    have h2 : g x ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs (g x)]
      exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    nlinarith [sq_nonneg (mn ω x + g x)]
  have hmono : ∫ x, (mn ω x - g x) ^ 2 ∂(μ.map X0) ≤
      ∫ _ : EuclideanSpace ℝ (Fin d), (2 * β ^ 2 + 2 * B ^ 2) ∂(μ.map X0) := by
    refine integral_mono_ae hint (integrable_const _) ?_
    filter_upwards [hg_ae] with x hx
    have h1 : mn ω x ^ 2 ≤ β ^ 2 := by
      rw [← sq_abs (mn ω x)]
      exact pow_le_pow_left₀ (abs_nonneg _) (hmn_bd ω x) 2
    have h2 : g x ^ 2 ≤ B ^ 2 := by
      rw [← sq_abs (g x)]
      exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    nlinarith [sq_nonneg (mn ω x + g x)]
  have hconst : ∫ _ : EuclideanSpace ℝ (Fin d), (2 * β ^ 2 + 2 * B ^ 2) ∂(μ.map X0) =
      2 * β ^ 2 + 2 * B ^ 2 := by
    rw [integral_const, smul_eq_mul, Measure.real_def,
      Measure.map_apply hX0 MeasurableSet.univ, Set.preimage_univ, hprob.measure_univ]
    norm_num
  exact hmono.trans_eq hconst

private lemma integrable_mul_ind {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : Integrable f μ) {E : Set Ω} (hE : MeasurableSet E) :
    Integrable (fun ω ↦ f ω * E.indicator (fun _ ↦ (1 : ℝ)) ω) μ := by
  refine hf.mul_bdd (c := (1 : ℝ)) (measurable_one.indicator hE).aestronglyMeasurable
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  by_cases hω : ω ∈ E <;> simp [hω]

private lemma integrable_empTruncDiff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {d n : ℕ} {X0 : Ω → EuclideanSpace ℝ (Fin d)} {Y0 : Ω → ℝ}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ i, Measurable (X i))
    {Y : Fin n → Ω → ℝ} (hY : ∀ i, Measurable (Y i)) {β : ℝ} (hβ : 0 ≤ β)
    {mn : Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hmn_meas : Measurable (fun p : Ω × EuclideanSpace ℝ (Fin d) ↦ mn p.1 p.2))
    (hmn_bd : ∀ ω x, |mn ω x| ≤ β) :
    Integrable (fun ω ↦ 2 * (n : ℝ)⁻¹ * ∑ i : Fin n,
      ((mn ω (X i ω) - trunc β (Y i ω)) ^ 2 -
        (mTrunc μ X0 Y0 β (X i ω) - trunc β (Y i ω)) ^ 2)) μ := by
  refine (integrable_finsetSum Finset.univ fun i _ ↦ ?_).const_mul (2 * (n : ℝ)⁻¹)
  have h1 : Measurable (fun ω ↦ mn ω (X i ω)) :=
    hmn_meas.comp (measurable_id.prodMk (hX i))
  have h2 : Measurable (fun ω ↦ trunc β (Y i ω)) := (measurable_trunc β).comp (hY i)
  have h3 : Measurable (fun ω ↦ mTrunc μ X0 Y0 β (X i ω)) :=
    (measurable_mTrunc μ X0 Y0 β).comp (hX i)
  have hint1 : Integrable (fun ω ↦ (mn ω (X i ω) - trunc β (Y i ω)) ^ 2) μ := by
    refine Integrable.of_bound ((h1.sub h2).pow_const 2).aestronglyMeasurable (4 * β ^ 2) ?_
    refine Eventually.of_forall fun ω ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have ha : |mn ω (X i ω)| ≤ β := hmn_bd ω (X i ω)
    have hb : |trunc β (Y i ω)| ≤ β := abs_trunc_le hβ (Y i ω)
    have hab : |mn ω (X i ω) - trunc β (Y i ω)| ≤ 2 * β := by
      calc |mn ω (X i ω) - trunc β (Y i ω)|
          ≤ |mn ω (X i ω)| + |trunc β (Y i ω)| := abs_sub _ _
        _ ≤ β + β := add_le_add ha hb
        _ = 2 * β := by ring
    rw [← sq_abs (mn ω (X i ω) - trunc β (Y i ω))]
    calc |mn ω (X i ω) - trunc β (Y i ω)| ^ 2
        ≤ (2 * β) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hab 2
      _ = 4 * β ^ 2 := by ring
  have hint2 : Integrable (fun ω ↦ (mTrunc μ X0 Y0 β (X i ω) - trunc β (Y i ω)) ^ 2) μ := by
    refine Integrable.of_bound ((h3.sub h2).pow_const 2).aestronglyMeasurable (4 * β ^ 2) ?_
    refine Eventually.of_forall fun ω ↦ ?_
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have ha : |mTrunc μ X0 Y0 β (X i ω)| ≤ β := abs_mTrunc_le μ X0 Y0 hβ (X i ω)
    have hb : |trunc β (Y i ω)| ≤ β := abs_trunc_le hβ (Y i ω)
    have hab : |mTrunc μ X0 Y0 β (X i ω) - trunc β (Y i ω)| ≤ 2 * β := by
      calc |mTrunc μ X0 Y0 β (X i ω) - trunc β (Y i ω)|
          ≤ |mTrunc μ X0 Y0 β (X i ω)| + |trunc β (Y i ω)| := abs_sub _ _
        _ ≤ β + β := add_le_add ha hb
        _ = 2 * β := by ring
    rw [← sq_abs (mTrunc μ X0 Y0 β (X i ω) - trunc β (Y i ω))]
    calc |mTrunc μ X0 Y0 β (X i ω) - trunc β (Y i ω)| ^ 2
        ≤ (2 * β) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hab 2
      _ = 4 * β ^ 2 := by ring
  exact hint1.sub hint2

private lemma integrable_m_sub_sq_emp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (hprob : IsProbabilityMeasure μ) {d : ℕ}
    {X0 : Ω → EuclideanSpace ℝ (Fin d)} {Y0 : Ω → ℝ}
    (hX0 : Measurable X0) (hY0 : Measurable Y0) {Xi : Ω → EuclideanSpace ℝ (Fin d)}
    (hXi : Measurable Xi) {Yi : Ω → ℝ} (hYi : Measurable Yi)
    (hmap : μ.map (fun ω ↦ (Xi ω, Yi ω)) = μ.map (fun ω ↦ (X0 ω, Y0 ω)))
    {α c2 M_m : ℝ} (hcube : μ.map X0 (closedCube d α) = 1) (hc2 : 0 < c2)
    (hexp : Integrable (fun ω ↦ Real.exp (c2 * Y0 ω ^ 2)) μ)
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm : Measurable m)
    (hm_bd : ∀ x ∈ closedCube d α, |m x| ≤ M_m) :
    Integrable (fun ω ↦ (m (Xi ω) - Yi ω) ^ 2) μ := by
  have hY0_sq := integrable_sq_of_exp_sq hY0 hc2 hexp
  have hYi_sq := integrable_sq_of_map_prod_eq hX0 hY0 hXi hYi hmap hY0_sq
  have hmap_X := map_fst_eq_of_map_prod_eq hX0 hY0 hXi hYi hmap
  have hcube_i : μ.map Xi (closedCube d α) = 1 := by rw [hmap_X, hcube]
  have hae_X : ∀ᵐ ω ∂μ, Xi ω ∈ closedCube d α :=
    ae_of_ae_map hXi.aemeasurable (@ae_mem_closedCube_of_map_eq_one _ _ μ hprob _ _ _ hcube_i)
  have hsum : Integrable (fun ω ↦ 2 * M_m ^ 2 + 2 * Yi ω ^ 2) μ :=
    (integrable_const (2 * M_m ^ 2)).add (hYi_sq.const_mul 2)
  refine hsum.mono' (((hm.comp hXi).sub hYi).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hae_X] with ω hω
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hm_sq : m (Xi ω) ^ 2 ≤ M_m ^ 2 := by
    rw [← sq_abs (m (Xi ω))]
    exact pow_le_pow_left₀ (abs_nonneg _) (hm_bd (Xi ω) hω) 2
  nlinarith [sq_nonneg (m (Xi ω) + Yi ω)]

private lemma integrable_empDiff {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] (hprob : IsProbabilityMeasure μ) {d n : ℕ}
    {X0 : Ω → EuclideanSpace ℝ (Fin d)} {Y0 : Ω → ℝ}
    (hX0 : Measurable X0) (hY0 : Measurable Y0)
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} (hX : ∀ i, Measurable (X i))
    {Y : Fin n → Ω → ℝ} (hY : ∀ i, Measurable (Y i))
    (hmap : ∀ i, μ.map (fun ω ↦ (X i ω, Y i ω)) = μ.map (fun ω ↦ (X0 ω, Y0 ω)))
    {α c2 M_m β : ℝ} (hcube : μ.map X0 (closedCube d α) = 1) (hc2 : 0 < c2)
    (hexp : Integrable (fun ω ↦ Real.exp (c2 * Y0 ω ^ 2)) μ)
    {m : EuclideanSpace ℝ (Fin d) → ℝ} (hm : Measurable m)
    (hm_bd : ∀ x ∈ closedCube d α, |m x| ≤ M_m)
    {mn : Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hmn_meas : Measurable (fun p : Ω × EuclideanSpace ℝ (Fin d) ↦ mn p.1 p.2))
    (hmn_bd : ∀ ω x, |mn ω x| ≤ β) :
    Integrable (fun ω ↦ 2 * (n : ℝ)⁻¹ * ∑ i : Fin n,
      ((mn ω (X i ω) - Y i ω) ^ 2 - (m (X i ω) - Y i ω) ^ 2)) μ := by
  have hY0_sq := integrable_sq_of_exp_sq hY0 hc2 hexp
  refine (integrable_finsetSum Finset.univ fun i _ ↦ ?_).const_mul (2 * (n : ℝ)⁻¹)
  have hYi_sq := integrable_sq_of_map_prod_eq hX0 hY0 (hX i) (hY i) (hmap i) hY0_sq
  have h1 : Measurable (fun ω ↦ mn ω (X i ω)) := hmn_meas.comp (measurable_id.prodMk (hX i))
  have hint1 : Integrable (fun ω ↦ (mn ω (X i ω) - Y i ω) ^ 2) μ := by
    have hsum : Integrable (fun ω ↦ 2 * β ^ 2 + 2 * Y i ω ^ 2) μ :=
      (integrable_const (2 * β ^ 2)).add (hYi_sq.const_mul 2)
    refine hsum.mono' ((h1.sub (hY i)).pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hmn_sq : mn ω (X i ω) ^ 2 ≤ β ^ 2 := by
      rw [← sq_abs (mn ω (X i ω))]
      exact pow_le_pow_left₀ (abs_nonneg _) (hmn_bd ω (X i ω)) 2
    nlinarith [sq_nonneg (mn ω (X i ω) + Y i ω)]
  have hint2 :=
    integrable_m_sub_sq_emp hprob hX0 hY0 (hX i) (hY i) (hmap i) hcube hc2 hexp hm hm_bd
  exact hint1.sub hint2

/-- Under `IsRegressionSetting` and joint measurability/boundedness of `mn`, the population `L²`
risk and all five decomposition terms `riskTerm1`–`riskTerm5` are integrable. -/
theorem integrable_riskTerms {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {d L r_n n : ℕ} {p C c2 α A_n B : ℝ} {r : ℕ}
    {X0 : Ω → EuclideanSpace ℝ (Fin d)} {Y0 : Ω → ℝ}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Y : Fin n → Ω → ℝ}
    {w0 : Ω → WeightVec d L r_n} {mask : Ω → PruneMask L r_n}
    {m : EuclideanSpace ℝ (Fin d) → ℝ}
    (hreg : IsRegressionSetting μ p C c2 α A_n B r X0 Y0 X Y w0 mask m)
    (hc2 : 0 < c2) {β : ℝ} (hβ : 0 ≤ β)
    {mn : Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hmn_meas : Measurable (fun p : Ω × EuclideanSpace ℝ (Fin d) ↦ mn p.1 p.2))
    (hmn_bd : ∀ ω x, |mn ω x| ≤ β) :
    Integrable (fun ω ↦ ∫ x, (mn ω x - m x) ^ 2 ∂(μ.map X0)) μ ∧
      Integrable (riskTerm1 μ X0 Y0 Y m β mn) μ ∧
      Integrable (riskTerm2 μ X0 Y0 X Y β mn) μ ∧
      Integrable (riskTerm3 μ X0 Y0 X Y m β mn) μ ∧
      Integrable (riskTerm4 Y X m β mn) μ ∧
      Integrable (riskTerm5 μ X0 Y m β mn) μ := by
  rcases hreg with ⟨hprob, hX0, hY0, hX, hY, _, hmap, hcube, hexp, hm_smooth, _⟩
  obtain ⟨M_m, _, hm_bd⟩ := hm_smooth.exists_bound_on_closedCube α
  have hm_meas : Measurable m := hm_smooth.measurable
  have hE : MeasurableSet (goodSampleEvent Y β) := measurableSet_goodSampleEvent hY β
  have hcube_ae := @ae_mem_closedCube_of_map_eq_one _ _ μ hprob _ _ _ hcube
  have hlhs := integrable_l2Error_of_bound hprob hX0 hm_meas
    (hcube_ae.mono fun x hx ↦ hm_bd x hx) hmn_meas hmn_bd
  have hmT := integrable_l2Error_of_bound hprob hX0 (measurable_mTrunc μ X0 Y0 β)
    (Eventually.of_forall fun x ↦ abs_mTrunc_le μ X0 Y0 hβ x) hmn_meas hmn_bd
  have hempT := integrable_empTruncDiff hX hY hβ hmn_meas hmn_bd (μ := μ) (X0 := X0) (Y0 := Y0)
  have hemp := integrable_empDiff hprob hX0 hY0 hX hY hmap hcube hc2 hexp hm_meas hm_bd
    hmn_meas hmn_bd
  refine ⟨hlhs, ?_, ?_, ?_, ?_, ?_⟩
  · have hsub : Integrable (fun ω ↦ (∫ x, (mn ω x - m x) ^ 2 ∂(μ.map X0)) -
        (∫ x, (mn ω x - mTrunc μ X0 Y0 β x) ^ 2 ∂(μ.map X0))) μ := hlhs.sub hmT
    exact integrable_mul_ind hsub hE
  · have hsub : Integrable (fun ω ↦ (∫ x, (mn ω x - mTrunc μ X0 Y0 β x) ^ 2 ∂(μ.map X0)) -
        2 * (n : ℝ)⁻¹ * ∑ i : Fin n, ((mn ω (X i ω) - trunc β (Y i ω)) ^ 2 -
          (mTrunc μ X0 Y0 β (X i ω) - trunc β (Y i ω)) ^ 2)) μ := hmT.sub hempT
    exact integrable_mul_ind hsub hE
  · have hsub : Integrable (fun ω ↦ 2 * (n : ℝ)⁻¹ * ∑ i : Fin n,
        ((mn ω (X i ω) - trunc β (Y i ω)) ^ 2 -
          (mTrunc μ X0 Y0 β (X i ω) - trunc β (Y i ω)) ^ 2) -
        2 * (n : ℝ)⁻¹ * ∑ i : Fin n,
          ((mn ω (X i ω) - Y i ω) ^ 2 - (m (X i ω) - Y i ω) ^ 2)) μ := hempT.sub hemp
    exact integrable_mul_ind hsub hE
  · exact integrable_mul_ind hemp hE
  · exact integrable_mul_ind hlhs hE.compl

/-- Expectation of the `L²` estimation error equals the sum of expectations of the five
decomposition terms. -/
theorem integral_l2Error_eq_sum_riskTerms {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {d L r_n n : ℕ} {p C c2 α A_n B : ℝ} {r : ℕ}
    {X0 : Ω → EuclideanSpace ℝ (Fin d)} {Y0 : Ω → ℝ}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Y : Fin n → Ω → ℝ}
    {w0 : Ω → WeightVec d L r_n} {mask : Ω → PruneMask L r_n}
    {m : EuclideanSpace ℝ (Fin d) → ℝ}
    (hreg : IsRegressionSetting μ p C c2 α A_n B r X0 Y0 X Y w0 mask m)
    (hc2 : 0 < c2) {β : ℝ} (hβ : 0 ≤ β)
    {mn : Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hmn_meas : Measurable (fun p : Ω × EuclideanSpace ℝ (Fin d) ↦ mn p.1 p.2))
    (hmn_bd : ∀ ω x, |mn ω x| ≤ β) :
    ∫ ω, (∫ x, (mn ω x - m x) ^ 2 ∂(μ.map X0)) ∂μ =
      (∫ ω, riskTerm1 μ X0 Y0 Y m β mn ω ∂μ) +
        (∫ ω, riskTerm2 μ X0 Y0 X Y β mn ω ∂μ) +
        (∫ ω, riskTerm3 μ X0 Y0 X Y m β mn ω ∂μ) +
        (∫ ω, riskTerm4 Y X m β mn ω ∂μ) +
        (∫ ω, riskTerm5 μ X0 Y m β mn ω ∂μ) := by
  obtain ⟨_, h1, h2, h3, h4, h5⟩ := integrable_riskTerms hreg hc2 hβ hmn_meas hmn_bd
  have h12 : Integrable (fun ω ↦ riskTerm1 μ X0 Y0 Y m β mn ω +
      riskTerm2 μ X0 Y0 X Y β mn ω) μ := h1.add h2
  have h123 : Integrable (fun ω ↦ (riskTerm1 μ X0 Y0 Y m β mn ω +
      riskTerm2 μ X0 Y0 X Y β mn ω) + riskTerm3 μ X0 Y0 X Y m β mn ω) μ := h12.add h3
  have h1234 : Integrable (fun ω ↦ ((riskTerm1 μ X0 Y0 Y m β mn ω +
      riskTerm2 μ X0 Y0 X Y β mn ω) + riskTerm3 μ X0 Y0 X Y m β mn ω) +
      riskTerm4 Y X m β mn ω) μ := h123.add h4
  have heq : (fun ω ↦ ∫ x, (mn ω x - m x) ^ 2 ∂(μ.map X0)) = fun ω ↦
      riskTerm1 μ X0 Y0 Y m β mn ω + riskTerm2 μ X0 Y0 X Y β mn ω +
        riskTerm3 μ X0 Y0 X Y m β mn ω + riskTerm4 Y X m β mn ω +
        riskTerm5 μ X0 Y m β mn ω :=
    funext (l2Error_eq_sum_riskTerms μ X0 Y0 X Y m β mn)
  rw [heq, integral_add h1234 h5, integral_add h123 h4, integral_add h12 h3, integral_add h1 h2]

/-- Bound on `E[T_{1,n}]`: the population `L²` risk truncation difference is bounded by
`(3 * β + M_m) * (1 + 2 / c2) * E[exp(c2 * Y0^2)] * exp(-c2 * β^2 / 2)`. -/
theorem integral_riskTerm1_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {d L r_n n : ℕ} {p C c2 α A_n B : ℝ} {r : ℕ}
    {X0 : Ω → EuclideanSpace ℝ (Fin d)} {Y0 : Ω → ℝ}
    {X : Fin n → Ω → EuclideanSpace ℝ (Fin d)} {Y : Fin n → Ω → ℝ}
    {w0 : Ω → WeightVec d L r_n} {mask : Ω → PruneMask L r_n}
    {m : EuclideanSpace ℝ (Fin d) → ℝ}
    (hreg : IsRegressionSetting μ p C c2 α A_n B r X0 Y0 X Y w0 mask m)
    (hc2 : 0 < c2) {β M_m : ℝ} (hβ : 0 ≤ β) (hM_nn : 0 ≤ M_m)
    (hm_bd : ∀ x ∈ closedCube d α, |m x| ≤ M_m)
    {mn : Ω → EuclideanSpace ℝ (Fin d) → ℝ}
    (hmn_meas : Measurable (fun p : Ω × EuclideanSpace ℝ (Fin d) ↦ mn p.1 p.2))
    (hmn_bd : ∀ ω x, |mn ω x| ≤ β) :
    ∫ ω, riskTerm1 μ X0 Y0 Y m β mn ω ∂μ ≤
      (3 * β + M_m) * (1 + 2 / c2) *
        (∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ) * Real.exp (-c2 * β ^ 2 / 2) := by
  have ⟨hprob, hX0, hY0, _, _, _, _, hcube, hexp, hm_smooth, hm_cond, _⟩ := hreg
  have hm_meas : Measurable m := hm_smooth.measurable
  have hY0_int := integrable_of_exp_sq hY0 hc2 hexp
  have hcube_ae := @ae_mem_closedCube_of_map_eq_one _ _ μ hprob _ _ _ hcube
  have hm_comp_int : Integrable (fun ω ↦ m (X0 ω)) μ := integrable_condExp.congr hm_cond
  have hm_int_map : Integrable m (μ.map X0) :=
    (integrable_map_measure hm_meas.aestronglyMeasurable hX0.aemeasurable).mpr hm_comp_int
  have hmT_int_map : Integrable (mTrunc μ X0 Y0 β) (μ.map X0) :=
    Integrable.of_bound (measurable_mTrunc μ X0 Y0 β).aestronglyMeasurable β
      (Eventually.of_forall fun x ↦ by simpa [Real.norm_eq_abs] using abs_mTrunc_le μ X0 Y0 hβ x)
  have hdiff_int : Integrable (fun x ↦ |m x - mTrunc μ X0 Y0 β x|) (μ.map X0) :=
    (hm_int_map.sub hmT_int_map).abs
  have hsub_tail := (l2Error_sub_mTrunc_le hX0 hY0 hY0_int hm_meas hm_cond hβ).trans
    (integral_abs_mul_indicator_abs_gt_le hY0 hc2 hexp hβ)
  let K : ℝ := (3 * β + M_m) * (1 + 2 / c2) *
    (∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ) * Real.exp (-c2 * β ^ 2 / 2)
  have hexp_nn : 0 ≤ ∫ ω, Real.exp (c2 * Y0 ω ^ 2) ∂μ :=
    integral_nonneg fun ω ↦ (Real.exp_pos _).le
  have hK_nn : 0 ≤ K := by
    refine mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by positivity)) hexp_nn)
      (Real.exp_pos _).le
  have hpt : ∀ ω, riskTerm1 μ X0 Y0 Y m β mn ω ≤ K := fun ω ↦ by
    rw [riskTerm1_def]
    have hmn_x : Measurable (mn ω) := hmn_meas.comp (measurable_const.prodMk measurable_id)
    have hsq1 : Integrable (fun x ↦ (mn ω x - m x) ^ 2) (μ.map X0) := by
      refine (integrable_const (2 * β ^ 2 + 2 * M_m ^ 2)).mono'
        ((hmn_x.sub hm_meas).pow_const 2).aestronglyMeasurable ?_
      filter_upwards [hcube_ae] with x hx
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : mn ω x ^ 2 ≤ β ^ 2 := by
        rw [← sq_abs (mn ω x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hmn_bd ω x) 2
      have h2 : m x ^ 2 ≤ M_m ^ 2 := by
        rw [← sq_abs (m x)]; exact pow_le_pow_left₀ (abs_nonneg _) (hm_bd x hx) 2
      nlinarith [sq_nonneg (mn ω x + m x)]
    have hsq2 : Integrable (fun x ↦ (mn ω x - mTrunc μ X0 Y0 β x) ^ 2) (μ.map X0) := by
      refine Integrable.of_bound
        ((hmn_x.sub (measurable_mTrunc μ X0 Y0 β)).pow_const 2).aestronglyMeasurable
        (4 * β ^ 2) (Eventually.of_forall fun x ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have hab : |mn ω x - mTrunc μ X0 Y0 β x| ≤ 2 * β := by
        calc |mn ω x - mTrunc μ X0 Y0 β x|
            ≤ |mn ω x| + |mTrunc μ X0 Y0 β x| := abs_sub _ _
          _ ≤ β + β := add_le_add (hmn_bd ω x) (abs_mTrunc_le μ X0 Y0 hβ x)
          _ = 2 * β := by ring
      rw [← sq_abs (mn ω x - mTrunc μ X0 Y0 β x)]
      calc |mn ω x - mTrunc μ X0 Y0 β x| ^ 2
          ≤ (2 * β) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hab 2
        _ = 4 * β ^ 2 := by ring
    have hdiff_le : (∫ x, (mn ω x - m x) ^ 2 ∂(μ.map X0)) -
        (∫ x, (mn ω x - mTrunc μ X0 Y0 β x) ^ 2 ∂(μ.map X0)) ≤ K := by
      rw [← integral_sub hsq1 hsq2]
      have hint_mono : ∫ x, ((mn ω x - m x) ^ 2 - (mn ω x - mTrunc μ X0 Y0 β x) ^ 2)
            ∂(μ.map X0) ≤
          ∫ x, (3 * β + M_m) * |m x - mTrunc μ X0 Y0 β x| ∂(μ.map X0) := by
        refine integral_mono_ae (hsq1.sub hsq2) (hdiff_int.const_mul (3 * β + M_m)) ?_
        filter_upwards [hcube_ae] with x hx
        have hfac : (mn ω x - m x) ^ 2 - (mn ω x - mTrunc μ X0 Y0 β x) ^ 2 =
            (mTrunc μ X0 Y0 β x - m x) * (2 * mn ω x - m x - mTrunc μ X0 Y0 β x) := by ring
        rw [hfac]
        have hbd1 : |mTrunc μ X0 Y0 β x - m x| = |m x - mTrunc μ X0 Y0 β x| := abs_sub_comm _ _
        have hbd2 : |2 * mn ω x - m x - mTrunc μ X0 Y0 β x| ≤ 3 * β + M_m := by
          calc |2 * mn ω x - m x - mTrunc μ X0 Y0 β x|
              ≤ |2 * mn ω x - m x| + |mTrunc μ X0 Y0 β x| := abs_sub _ _
            _ ≤ |2 * mn ω x| + |m x| + |mTrunc μ X0 Y0 β x| := by
                linarith [abs_sub (2 * mn ω x) (m x)]
            _ = 2 * |mn ω x| + |m x| + |mTrunc μ X0 Y0 β x| := by
                rw [abs_mul, abs_of_pos two_pos]
            _ ≤ 2 * β + M_m + β :=
                add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hmn_bd ω x) two_pos.le)
                  (hm_bd x hx)) (abs_mTrunc_le μ X0 Y0 hβ x)
            _ = 3 * β + M_m := by ring
        calc (mTrunc μ X0 Y0 β x - m x) * (2 * mn ω x - m x - mTrunc μ X0 Y0 β x)
            ≤ |(mTrunc μ X0 Y0 β x - m x) * (2 * mn ω x - m x - mTrunc μ X0 Y0 β x)| :=
              le_abs_self _
          _ = |m x - mTrunc μ X0 Y0 β x| * |2 * mn ω x - m x - mTrunc μ X0 Y0 β x| := by
              rw [abs_mul, hbd1]
          _ ≤ |m x - mTrunc μ X0 Y0 β x| * (3 * β + M_m) :=
              mul_le_mul_of_nonneg_left hbd2 (abs_nonneg _)
          _ = (3 * β + M_m) * |m x - mTrunc μ X0 Y0 β x| := mul_comm _ _
      rw [integral_const_mul] at hint_mono
      refine hint_mono.trans ?_
      calc (3 * β + M_m) * ∫ x, |m x - mTrunc μ X0 Y0 β x| ∂(μ.map X0)
          ≤ (3 * β + M_m) * ((1 + 2 / c2) * Real.exp (-c2 * β ^ 2 / 2) *
              ∫ ω', Real.exp (c2 * Y0 ω' ^ 2) ∂μ) :=
            mul_le_mul_of_nonneg_left hsub_tail (by linarith)
        _ = K := by ring
    have hind_nn : 0 ≤ (goodSampleEvent Y β).indicator (fun _ ↦ (1 : ℝ)) ω :=
      indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have hind_le : (goodSampleEvent Y β).indicator (fun _ ↦ (1 : ℝ)) ω ≤ 1 := by
      by_cases hω : ω ∈ goodSampleEvent Y β <;> simp [hω]
    calc ((∫ x, (mn ω x - m x) ^ 2 ∂(μ.map X0)) -
            (∫ x, (mn ω x - mTrunc μ X0 Y0 β x) ^ 2 ∂(μ.map X0))) *
            (goodSampleEvent Y β).indicator (fun _ ↦ (1 : ℝ)) ω
        ≤ K * (goodSampleEvent Y β).indicator (fun _ ↦ (1 : ℝ)) ω :=
          mul_le_mul_of_nonneg_right hdiff_le hind_nn
      _ ≤ K * 1 := mul_le_mul_of_nonneg_left hind_le hK_nn
      _ = K := mul_one K
  have h1 := (integrable_riskTerms hreg hc2 hβ hmn_meas hmn_bd).2.1
  have hint_K : ∫ _ : Ω, K ∂μ = K := by
    simp [integral_const, Measure.real_def, hprob.measure_univ]
  exact (integral_mono h1 (integrable_const K) hpt).trans_eq hint_K

end RiskDecomposition

end Papers.arxiv_2608_25743
