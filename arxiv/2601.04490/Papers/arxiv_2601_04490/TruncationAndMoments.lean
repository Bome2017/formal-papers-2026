module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Armen Petrosyan, "A Weighted Kolmogorov
   Metric under Sub-Cubic Moments: Admissible Parameters and an Obstruction", arXiv:2601.04490
   (v2), https://arxiv.org/abs/2601.04490. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_04490.Defs

import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Moments.Variance

/-!
# Exhaustion Witnesses, Moment Bounds, and Core-Variance Bounds

This module formalizes standard exhaustion witnesses, sub-cubic integrability helpers, and
retained core-variance and truncated third-moment analyses supporting
`esson_born.tex` (`arXiv:2601.04490v2`) and its Appendix A
(`arXiv:2601.04490v1` retractions) inside `namespace Papers.arxiv_2601_04490`.

## Main declarations

* `Papers.arxiv_2601_04490.isRegularExhaustion_abs_zero`,
  `Papers.arxiv_2601_04490.isLocallyBoundedExhaustion_abs`.
* `Papers.arxiv_2601_04490.integrable_centered_sq_of_subCubic`,
  `Papers.arxiv_2601_04490.integrable_centered_of_subCubic`,
  `Papers.arxiv_2601_04490.integrable_of_subCubic`,
  `Papers.arxiv_2601_04490.integrable_sq_of_subCubic`,
  `Papers.arxiv_2601_04490.rpow_three_eq_mul`,
  `Papers.arxiv_2601_04490.integrable_truncThirdMoment_of_rpow`,
  `Papers.arxiv_2601_04490.variance_sub_truncCoreVar_le`.
* `Papers.arxiv_2601_04490.not_truncThirdMoment_le_const_indep_of_dist`,
  `Papers.arxiv_2601_04490.truncThirdMoment_le`.
* `Papers.arxiv_2601_04490.one_le_eight_mul_tailRemainder_div_of_truncCoreVar_eq_zero`,
  `Papers.arxiv_2601_04490.exists_truncCoreVar_gt_half_var`,
  `Papers.arxiv_2601_04490.truncCoreVar_gt_half_var_of_isLocallyBounded`,
  `Papers.arxiv_2601_04490.truncThirdMoment_div_truncCoreVar_le_of_half_var_lt`,
  `Papers.arxiv_2601_04490.exists_truncThirdMoment_div_truncCoreVar_le`,
  `Papers.arxiv_2601_04490.not_coreThirdMoment_div_truncCoreVar_le_indep_of_dist`.

## Source correspondence

Staged source: `esson_born.tex` (`arXiv:2601.04490v2`).
* Section 1.2 (`\label{ass:moment}`, `esson_born.tex:142-150`):
  `isRegularExhaustion_abs_zero`, `isLocallyBoundedExhaustion_abs`, and sub-cubic integrability
  helpers.
* Section 2 (`\label{sec:empty}`, `esson_born.tex:174-185`) and Appendix A Item 3
  (`esson_born.tex:584-588`, retracting `arXiv:2601.04490v1` Proposition 3.11 / Remark 3.6 /
  Lemma 4.1): `variance_sub_truncCoreVar_le`, `not_truncThirdMoment_le_const_indep_of_dist`,
  `truncThirdMoment_le`, `one_le_eight_mul_tailRemainder_div_of_truncCoreVar_eq_zero`,
  `exists_truncCoreVar_gt_half_var`, `truncCoreVar_gt_half_var_of_isLocallyBounded`,
  `truncThirdMoment_div_truncCoreVar_le_of_half_var_lt`,
  `exists_truncThirdMoment_div_truncCoreVar_le`, and
  `not_coreThirdMoment_div_truncCoreVar_le_indep_of_dist`.

## Formalization notes

The retained counterexamples (`not_truncThirdMoment_le_const_indep_of_dist`,
`not_coreThirdMoment_div_truncCoreVar_le_indep_of_dist`) and sharp prefactor repairs
(`truncThirdMoment_le`) verify the distribution-dependence obstructions in the retracted
`arXiv:2601.04490v1` core/tail truncation scheme noted in `v2` Appendix A Item 3
(`esson_born.tex:584-588`).
-/

public section

noncomputable section

namespace Papers.arxiv_2601_04490

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology ENNReal

/-! ### 1. Exhaustion Witnesses, Moment Bounds, and Core-Variance Calculus -/

/-- The standard absolute-value exhaustion `abs : ℝ → ℝ` satisfies `IsRegularExhaustion` with
comparability constants `c₁ = 1`, `c₂ = 1`, `t₀ = 0`. -/
theorem isRegularExhaustion_abs_zero : IsRegularExhaustion abs 1 1 0 := by
  refine isRegularExhaustion_iff.mpr
    ⟨continuous_abs.measurable, abs_nonneg, ?_, one_pos, one_pos, le_rfl, fun t _ ↦ ?_⟩
  · rw [show (abs : ℝ → ℝ) = norm from funext fun x ↦ (Real.norm_eq_abs x).symm]
    exact tendsto_norm_cocompact_atTop
  · simp only [one_mul, le_refl, and_self]

/-- The standard absolute-value exhaustion `abs : ℝ → ℝ` is locally bounded on every compact
symmetric interval `[-R, R]`. -/
theorem isLocallyBoundedExhaustion_abs : IsLocallyBoundedExhaustion abs :=
  isLocallyBoundedExhaustion_of_continuous continuous_abs

/-- Under `HasSubCubicMoment X P δ`, the centered square `(X - E[X]) ^ 2` is integrable. -/
lemma integrable_centered_sq_of_subCubic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {δ : ℝ} (hsub : HasSubCubicMoment X P δ) :
    Integrable (fun ω ↦ (X ω - P[X]) ^ 2) P := by
  obtain ⟨hδ0, _, hX, hint, _⟩ := hasSubCubicMoment_iff.mp hsub
  refine ((integrable_const (1 : ℝ)).add hint).mono'
    ((hX.sub_const _).pow_const 2).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs, abs_pow]
  have ha : 0 ≤ |X ω - P[X]| := abs_nonneg _
  rcases le_or_gt |X ω - P[X]| 1 with hle | hgt
  · have h2 : |X ω - P[X]| ^ 2 ≤ 1 := pow_le_one₀ ha hle (n := 2)
    have hδ_nn : 0 ≤ |X ω - P[X]| ^ (2 + δ) := Real.rpow_nonneg ha _
    linarith
  · have h2 : |X ω - P[X]| ^ 2 ≤ |X ω - P[X]| ^ (2 + δ) := by
      rw [← Real.rpow_natCast |X ω - P[X]| 2, Nat.cast_ofNat]
      exact Real.rpow_le_rpow_of_exponent_le hgt.le (by linarith)
    linarith

/-- Under `HasSubCubicMoment X P δ`, the centered variable `X - E[X]` is integrable. -/
lemma integrable_centered_of_subCubic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {δ : ℝ} (hsub : HasSubCubicMoment X P δ) :
    Integrable (fun ω ↦ X ω - P[X]) P := by
  obtain ⟨_, _, hX, _, _⟩ := hasSubCubicMoment_iff.mp hsub
  have hsq := integrable_centered_sq_of_subCubic hsub
  refine ((integrable_const (1 : ℝ)).add hsq).mono'
    (hX.sub_const _).aestronglyMeasurable (ae_of_all _ fun ω ↦ ?_)
  simp only [Pi.add_apply, Real.norm_eq_abs]
  nlinarith [sq_nonneg (|X ω - P[X]| - 1), sq_abs (X ω - P[X])]

/-- Under `HasSubCubicMoment X P δ`, the random variable `X` is integrable. -/
lemma integrable_of_subCubic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {δ : ℝ} (hsub : HasSubCubicMoment X P δ) :
    Integrable X P := by
  have h := (integrable_centered_of_subCubic hsub).add (integrable_const P[X])
  exact h.congr (ae_of_all _ fun ω ↦ sub_add_cancel (X ω) P[X])

/-- Under `HasSubCubicMoment X P δ`, the square `X ^ 2` is integrable. -/
lemma integrable_sq_of_subCubic {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {δ : ℝ} (hsub : HasSubCubicMoment X P δ) :
    Integrable (fun ω ↦ X ω ^ 2) P := by
  have hsq := integrable_centered_sq_of_subCubic hsub
  have hid : (fun ω ↦ X ω ^ 2) =
      fun ω ↦ (X ω - P[X]) ^ 2 + 2 * P[X] * (X ω - P[X]) + P[X] ^ 2 := by
    ext ω; ring
  rw [hid]
  exact (hsq.add ((integrable_centered_of_subCubic hsub).const_mul _)).add (integrable_const _)

private lemma sq_integral_le_integral_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} (hf_aem : AEStronglyMeasurable f P)
    (hf2 : Integrable (fun ω ↦ f ω ^ 2) P) :
    (∫ ω, f ω ∂P) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂P := by
  have hf1 : Integrable f P := by
    refine ((integrable_const (1 : ℝ)).add hf2).mono' hf_aem (ae_of_all _ fun ω ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    nlinarith [sq_nonneg (|f ω| - 1), sq_abs (f ω)]
  let c : ℝ := ∫ ω, f ω ∂P
  have hnn : 0 ≤ ∫ ω, (f ω - c) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hid : (fun ω ↦ (f ω - c) ^ 2) = fun ω ↦ (f ω ^ 2 - 2 * c * f ω) + c ^ 2 := by
    ext ω; ring
  have hsub_int : Integrable (fun ω ↦ f ω ^ 2 - 2 * c * f ω) P :=
    hf2.sub (hf1.const_mul (2 * c))
  rw [hid, integral_add hsub_int (integrable_const _),
    integral_sub hf2 (hf1.const_mul (2 * c)), integral_const_mul, integral_const,
    probReal_univ, one_smul] at hnn
  change 0 ≤ (∫ ω, f ω ^ 2 ∂P) - 2 * c * c + c ^ 2 at hnn
  change c ^ 2 ≤ _
  linarith

/-- Factorization `a ^ 3 = a ^ (1 - δ) * a ^ (2 + δ)` for nonnegative `a` and `0 < δ ≤ 1`. -/
lemma rpow_three_eq_mul {a δ : ℝ} (ha : 0 ≤ a) (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1) :
    a ^ 3 = a ^ (1 - δ) * a ^ (2 + δ) := by
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · have h2δ : (2 + δ : ℝ) ≠ 0 := by linarith
    simp [Real.zero_rpow h2δ]
  · rw [← Real.rpow_add ha_pos, show (1 - δ) + (2 + δ) = (3 : ℝ) by ring,
      show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private lemma indicator_abs_sub_pow_three_le {h : ℝ → ℝ} {c₁ c₂ t₀ δ R : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hh : IsRegularExhaustion h c₁ c₂ t₀) (hR : 0 ≤ R)
    (μ y : ℝ) :
    {y : ℝ | h y ≤ R}.indicator (fun z ↦ |z - μ| ^ 3) y ≤
      ((t₀ + c₁⁻¹ + |μ|) ^ (1 - δ) * (1 + R) ^ (1 - δ)) * |y - μ| ^ (2 + δ) := by
  obtain ⟨_, _, _, hc₁, _, ht₀, hh_bd⟩ := isRegularExhaustion_iff.mp hh
  let M : ℝ := (t₀ + c₁⁻¹ + |μ|) ^ (1 - δ) * (1 + R) ^ (1 - δ)
  by_cases hmem : h y ≤ R
  · rw [Set.indicator_of_mem hmem]
    have hy_bd : |y| ≤ t₀ + c₁⁻¹ * R := by
      rcases le_or_gt t₀ |y| with ht | ht
      · have hcX : c₁ * |y| ≤ R := (hh_bd y ht).1.trans hmem
        have hdiv : |y| ≤ c₁⁻¹ * R := by
          rw [inv_mul_eq_div]
          exact (le_div_iff₀' hc₁).mpr hcX
        linarith
      · have hcR : 0 ≤ c₁⁻¹ * R := mul_nonneg (inv_nonneg.mpr hc₁.le) hR
        linarith
    have hdiff_bd : |y - μ| ≤ (t₀ + c₁⁻¹ + |μ|) * (1 + R) := by
      have h1 : t₀ ≤ t₀ * (1 + R) := le_mul_of_one_le_right ht₀ (by linarith)
      have h2 : c₁⁻¹ * R ≤ c₁⁻¹ * (1 + R) :=
        mul_le_mul_of_nonneg_left (by linarith) (inv_nonneg.mpr hc₁.le)
      have h3 : |μ| ≤ |μ| * (1 + R) := le_mul_of_one_le_right (abs_nonneg _) (by linarith)
      calc |y - μ| ≤ |y| + |μ| := abs_sub _ _
        _ ≤ t₀ + c₁⁻¹ * R + |μ| := by linarith
        _ ≤ (t₀ + c₁⁻¹ + |μ|) * (1 + R) := by linarith
    have hbase_nn : 0 ≤ t₀ + c₁⁻¹ + |μ| := by positivity
    have hrpow_bd : |y - μ| ^ (1 - δ) ≤ M := by
      calc |y - μ| ^ (1 - δ)
          ≤ ((t₀ + c₁⁻¹ + |μ|) * (1 + R)) ^ (1 - δ) :=
            Real.rpow_le_rpow (abs_nonneg _) hdiff_bd (sub_nonneg.mpr hδ1)
        _ = M := Real.mul_rpow hbase_nn (by linarith)
    rw [rpow_three_eq_mul (abs_nonneg _) hδ0 hδ1]
    exact mul_le_mul_of_nonneg_right hrpow_bd (Real.rpow_nonneg (abs_nonneg _) _)
  · rw [Set.indicator_of_notMem hmem]
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg (by linarith) _)) (Real.rpow_nonneg (abs_nonneg _) _)

/-- Under a $(2+\delta)$-moment assumption and a regular exhaustion `h`, the truncated third-moment
integrand `|X - E[X]| ^ 3 * 1_{h(X) ≤ R}` is integrable for every `R ≥ 0`. -/
lemma integrable_truncThirdMoment_of_rpow {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} {h : ℝ → ℝ} {c₁ c₂ t₀ δ R : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hX : AEMeasurable X P) (hint : Integrable (fun ω ↦ |X ω - P[X]| ^ (2 + δ)) P)
    (hh : IsRegularExhaustion h c₁ c₂ t₀) (hR : 0 ≤ R) :
    Integrable (fun ω ↦ {y : ℝ | h y ≤ R}.indicator (fun y ↦ |y - P[X]| ^ 3) (X ω)) P := by
  obtain ⟨hh_meas, _, _, _, _, _, _⟩ := isRegularExhaustion_iff.mp hh
  let M : ℝ := (t₀ + c₁⁻¹ + |P[X]|) ^ (1 - δ) * (1 + R) ^ (1 - δ)
  have hmeas_ind : Measurable ({y : ℝ | h y ≤ R}.indicator (fun y : ℝ ↦ |y - P[X]| ^ 3)) :=
    ((continuous_abs.comp (continuous_id.sub continuous_const)).pow 3).measurable.indicator
      (measurableSet_le hh_meas measurable_const)
  refine (hint.const_mul M).mono' (hmeas_ind.comp_aemeasurable hX).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  have hind_nn : 0 ≤ {y : ℝ | h y ≤ R}.indicator (fun y : ℝ ↦ |y - P[X]| ^ 3) (X ω) :=
    Set.indicator_nonneg (fun _ _ ↦ pow_nonneg (abs_nonneg _) 3) _
  rw [Real.norm_of_nonneg hind_nn]
  exact indicator_abs_sub_pow_three_le hδ0 hδ1 hh hR P[X] (X ω)

private lemma integrable_indicator_sub_sq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → ℝ} (hX : AEMeasurable X P) (hY_sq : Integrable (fun ω ↦ (X ω - P[X]) ^ 2) P)
    {s : Set ℝ} (hs : MeasurableSet s) :
    Integrable (fun ω ↦ (s.indicator (fun y ↦ y - P[X]) (X ω)) ^ 2) P := by
  have hm : Measurable (s.indicator (fun y : ℝ ↦ y - P[X])) :=
    (measurable_id.sub_const _).indicator hs
  refine hY_sq.mono' ((hm.comp_aemeasurable hX).pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  by_cases hmem : X ω ∈ s <;> simp [hmem, sq_nonneg]

/-- Variance comparison between `X` and its truncated core `coreTruncRV h X P R`:
`truncCoreVar h X P R ≤ Var[X; P]` and the gap is bounded by twice the tail second moment. -/
lemma variance_sub_truncCoreVar_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {h : ℝ → ℝ} {δ : ℝ}
    (hsub : HasSubCubicMoment X P δ) (hh_meas : Measurable h) (R : ℝ) :
    truncCoreVar h X P R ≤ Var[X; P] ∧
      Var[X; P] - truncCoreVar h X P R ≤
        2 * ∫ ω, ({y : ℝ | R < h y}.indicator (fun y ↦ y - P[X]) (X ω)) ^ 2 ∂P := by
  obtain ⟨_, _, hX, _, _⟩ := hasSubCubicMoment_iff.mp hsub
  have hY_sq_int := integrable_centered_sq_of_subCubic hsub
  have hY_int1 := integrable_centered_of_subCubic hsub
  have hY_mean : ∫ ω, (X ω - P[X]) ∂P = 0 := by
    rw [integral_sub (integrable_of_subCubic hsub) (integrable_const _), integral_const,
      probReal_univ, one_smul, sub_self]
  have hY_sq_eq : ∫ ω, (X ω - P[X]) ^ 2 ∂P = Var[X; P] := (variance_eq_integral hX).symm
  let W : Ω → ℝ := fun ω ↦ {y : ℝ | h y ≤ R}.indicator (fun y ↦ y - P[X]) (X ω)
  let U : Ω → ℝ := fun ω ↦ {y : ℝ | R < h y}.indicator (fun y ↦ y - P[X]) (X ω)
  have hW_aem : AEMeasurable W P := ((measurable_id.sub_const _).indicator
    (measurableSet_le hh_meas measurable_const)).comp_aemeasurable hX
  have hU_aem : AEMeasurable U P := ((measurable_id.sub_const _).indicator
    (measurableSet_lt measurable_const hh_meas)).comp_aemeasurable hX
  have hW_int1 : Integrable W P := hY_int1.norm.mono' hW_aem.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, Real.norm_eq_abs]; by_cases hm : h (X ω) ≤ R <;>
      simp [W, hm])
  have hU_int1 : Integrable U P := hY_int1.norm.mono' hU_aem.aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by rw [Real.norm_eq_abs, Real.norm_eq_abs]; by_cases hm : R < h (X ω) <;>
      simp [U, hm])
  have hW_sq_int : Integrable (fun ω ↦ W ω ^ 2) P :=
    integrable_indicator_sub_sq hX hY_sq_int (measurableSet_le hh_meas measurable_const)
  have hU_sq_int : Integrable (fun ω ↦ U ω ^ 2) P :=
    integrable_indicator_sub_sq hX hY_sq_int (measurableSet_lt measurable_const hh_meas)
  have hWU_add (ω : Ω) : W ω + U ω = X ω - P[X] := by
    dsimp only [W, U]
    by_cases hm : h (X ω) ≤ R <;> simp [hm, not_lt.mpr, lt_of_not_ge]
  have hWU_sq (ω : Ω) : W ω ^ 2 + U ω ^ 2 = (X ω - P[X]) ^ 2 := by
    dsimp only [W, U]
    by_cases hm : h (X ω) ≤ R <;> simp [hm, not_lt.mpr, lt_of_not_ge]
  have hW_mean_eq : ∫ ω, W ω ∂P = -∫ ω, U ω ∂P := by
    apply eq_neg_of_add_eq_zero_left
    rw [← integral_add hW_int1 hU_int1, show (fun ω ↦ W ω + U ω) = fun ω ↦ X ω - P[X]
      from funext hWU_add, hY_mean]
  have hsq_sum : (∫ ω, W ω ^ 2 ∂P) + ∫ ω, U ω ^ 2 ∂P = Var[X; P] := by
    rw [← integral_add hW_sq_int hU_sq_int, show (fun ω ↦ W ω ^ 2 + U ω ^ 2) =
      fun ω ↦ (X ω - P[X]) ^ 2 from funext hWU_sq, hY_sq_eq]
  have hcore_eq : truncCoreVar h X P R = (∫ ω, W ω ^ 2 ∂P) - (∫ ω, W ω ∂P) ^ 2 := by
    rw [truncCoreVar_def, coreTruncRV_def]
    let mW : ℝ := ∫ ω, W ω ∂P
    rw [variance_eq_integral (hW_aem.sub_const mW)]
    have hmean0 : ∫ ω, (W ω - mW) ∂P = 0 := by
      rw [integral_sub hW_int1 (integrable_const _), integral_const, probReal_univ, one_smul,
        sub_self]
    have hsub_int : Integrable (fun ω ↦ W ω ^ 2 - 2 * mW * W ω) P :=
      hW_sq_int.sub (hW_int1.const_mul (2 * mW))
    rw [show (fun ω ↦ (W ω - mW - ∫ ω', (W ω' - mW) ∂P) ^ 2) =
        fun ω ↦ (W ω ^ 2 - 2 * mW * W ω) + mW ^ 2 from funext fun ω ↦ by rw [hmean0]; ring,
      integral_add hsub_int (integrable_const _),
      integral_sub hW_sq_int (hW_int1.const_mul (2 * mW)), integral_const_mul, integral_const,
      probReal_univ, one_smul]
    change (∫ ω, W ω ^ 2 ∂P) - 2 * mW * mW + mW ^ 2 = (∫ ω, W ω ^ 2 ∂P) - mW ^ 2
    ring
  have hU_nn : 0 ≤ ∫ ω, U ω ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hU_bd : (∫ ω, U ω ∂P) ^ 2 ≤ ∫ ω, U ω ^ 2 ∂P :=
    sq_integral_le_integral_sq hU_aem.aestronglyMeasurable hU_sq_int
  rw [hcore_eq, hW_mean_eq, neg_sq]
  refine ⟨by linarith [sq_nonneg (∫ ω, U ω ∂P)], by linarith⟩

/-! ### 2. Truncated Third-Moment Interpolation and Counterexample -/

private lemma integrable_smul_dirac {c : ℝ≥0∞} (hc : c ≠ ∞) (x : ℝ) (f : ℝ → ℝ) :
    Integrable f (c • Measure.dirac x) :=
  (integrable_dirac (by simp : ‖f x‖ₑ < ∞)).smul_measure hc

private def twoPointCounterMeasure (M : ℝ) : Measure ℝ :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac 0 + (1 / 2 : ℝ≥0∞) • Measure.dirac (2 * M)

private lemma isProbabilityMeasure_twoPointCounterMeasure (M : ℝ) :
    IsProbabilityMeasure (twoPointCounterMeasure M) := by
  refine ⟨?_⟩
  simp only [twoPointCounterMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ _),
    Pi.one_apply, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

private lemma integrable_twoPointCounterMeasure (M : ℝ) (f : ℝ → ℝ) :
    Integrable f (twoPointCounterMeasure M) :=
  (integrable_smul_dirac (by norm_num) 0 f).add_measure (integrable_smul_dirac (by norm_num) _ f)

private lemma integral_twoPointCounterMeasure (M : ℝ) (f : ℝ → ℝ) :
    ∫ x, f x ∂(twoPointCounterMeasure M) = (1 / 2 : ℝ) * f 0 + (1 / 2 : ℝ) * f (2 * M) := by
  rw [twoPointCounterMeasure, integral_add_measure (integrable_smul_dirac (by norm_num) 0 f)
    (integrable_smul_dirac (by norm_num) _ f), integral_smul_measure, integral_smul_measure,
    integral_dirac, integral_dirac]
  norm_num

/-- Counterexample showing that the constant in the truncated third-moment interpolation cannot be
chosen independent of the distribution of $X$ (in particular, independent of $|\mathbb{E}[X]|$):
even for `h := abs` (with `IsRegularExhaustion abs 1 1 0`), `δ = 1 / 2`, and `R = 1`, the two-point
family $P_M = \frac{1}{2}\delta_0 + \frac{1}{2}\delta_{2M}$ has `HasSubCubicMoment id P_M (1 / 2)`,
`M_3(1) = M ^ 3 / 2`, and $\mathbb{E}|X - M|^{5/2} = M^{5/2}$, refuting any uniform constant
$C > 0$. -/
theorem not_truncThirdMoment_le_const_indep_of_dist :
    ¬ ∃ C > 0, ∀ (P : Measure ℝ) [IsProbabilityMeasure P], HasSubCubicMoment id P (1 / 2) →
      truncThirdMoment abs id P 1 ≤
        C * (1 + 1 : ℝ) ^ (1 - 1 / 2 : ℝ) * ∫ x : ℝ, |x - P[id]| ^ (2 + 1 / 2 : ℝ) ∂P := by
  rintro ⟨C, hC, hbound⟩
  let s : ℝ := 5 * C + 1
  have hs_pos : 0 < s := by positivity
  let M : ℝ := s ^ 2
  have hM_gt : 1 < M := one_lt_pow₀ (by linarith) (by norm_num)
  have hM_pos : 0 < M := zero_lt_one.trans hM_gt
  let P : Measure ℝ := twoPointCounterMeasure M
  have _hprob : IsProbabilityMeasure P := isProbabilityMeasure_twoPointCounterMeasure M
  have hmean : P[id] = M := by rw [integral_twoPointCounterMeasure]; simp only [id_eq]; ring
  have hvar : Var[id; P] = M ^ 2 := by
    rw [variance_eq_integral aemeasurable_id, integral_twoPointCounterMeasure, hmean]
    simp only [id_eq]; ring
  have hsub : HasSubCubicMoment id P (1 / 2) := hasSubCubicMoment_iff.mpr
    ⟨by norm_num, by norm_num, aemeasurable_id, integrable_twoPointCounterMeasure M _,
      hvar ▸ sq_pos_of_pos hM_pos⟩
  have hbd := hbound P hsub
  have hm3 : truncThirdMoment abs id P 1 = M ^ 3 / 2 := by
    rw [truncThirdMoment_def, integral_twoPointCounterMeasure, hmean]
    have hind0 : {y : ℝ | |y| ≤ 1}.indicator (fun y ↦ |y - M| ^ 3) 0 = M ^ 3 := by
      rw [Set.indicator_of_mem (by norm_num : |0| ≤ (1 : ℝ))]; simp [abs_of_pos hM_pos]
    have h2M : ¬ |2 * M| ≤ (1 : ℝ) := by rw [abs_of_pos (by positivity)]; linarith
    have hind2M : {y : ℝ | |y| ≤ 1}.indicator (fun y ↦ |y - M| ^ 3) (2 * M) = 0 :=
      Set.indicator_of_notMem h2M _
    simp only [id_eq, hind0, hind2M]; ring
  have hmom : ∫ x : ℝ, |x - P[id]| ^ (2 + 1 / 2 : ℝ) ∂P = s ^ 5 := by
    rw [integral_twoPointCounterMeasure, hmean]
    have habs : |2 * M - M| = M := by rw [two_mul, add_sub_cancel_right, abs_of_pos hM_pos]
    have hm_rpow : M ^ (5 / 2 : ℝ) = s ^ 5 := by
      rw [show M = s ^ (2 : ℕ) from rfl, ← Real.rpow_natCast s 2, ← Real.rpow_mul hs_pos.le,
        show ((2 : ℕ) : ℝ) * (5 / 2 : ℝ) = ((5 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [show (2 + 1 / 2 : ℝ) = 5 / 2 by norm_num]
    simp only [zero_sub, abs_neg, abs_of_pos hM_pos, habs, hm_rpow]; ring
  have h2_le : (1 + 1 : ℝ) ^ (1 - 1 / 2 : ℝ) ≤ 2 := by
    rw [show (1 + 1 : ℝ) = 2 by norm_num, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
    have hle1 : (2 : ℝ) ^ (1 / 2 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    simpa only [Real.rpow_one] using hle1
  rw [hm3, hmom] at hbd
  have hM3_eq : M ^ 3 / 2 = (s / 2) * s ^ 5 := by dsimp only [M]; ring
  have h_rhs_le : C * (1 + 1 : ℝ) ^ (1 - 1 / 2 : ℝ) * s ^ 5 ≤ (2 * C) * s ^ 5 := by
    have hs5 : 0 ≤ s ^ 5 := pow_nonneg hs_pos.le 5
    nlinarith [mul_le_mul_of_nonneg_left h2_le hC.le]
  have hs_le : s / 2 ≤ 2 * C := le_of_mul_le_mul_right (by linarith) (pow_pos hs_pos 5)
  dsimp only [s] at hs_le; linarith

/-- Sharp repaired truncated third-moment interpolation: for `0 < δ ≤ 1`, `AEMeasurable X P`,
`Integrable (fun ω ↦ |X ω - P[X]| ^ (2 + δ)) P`, `IsRegularExhaustion h c₁ c₂ t₀`, and `0 ≤ R`,
`truncThirdMoment h X P R ≤ (t₀ + c₁⁻¹ + |P[X]|) ^ (1 - δ) * (1 + R) ^ (1 - δ) *
∫ ω, |X ω - P[X]| ^ (2 + δ) ∂P`. -/
theorem truncThirdMoment_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {h : ℝ → ℝ} {c₁ c₂ t₀ δ R : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hX : AEMeasurable X P)
    (hint : Integrable (fun ω ↦ |X ω - P[X]| ^ (2 + δ)) P)
    (hh : IsRegularExhaustion h c₁ c₂ t₀) (hR : 0 ≤ R) :
    truncThirdMoment h X P R ≤
      (t₀ + c₁⁻¹ + |P[X]|) ^ (1 - δ) * (1 + R) ^ (1 - δ) *
        ∫ ω, |X ω - P[X]| ^ (2 + δ) ∂P := by
  let M : ℝ := (t₀ + c₁⁻¹ + |P[X]|) ^ (1 - δ) * (1 + R) ^ (1 - δ)
  have hint_lhs : Integrable
      (fun ω ↦ {y : ℝ | h y ≤ R}.indicator (fun y ↦ |y - P[X]| ^ 3) (X ω)) P :=
    integrable_truncThirdMoment_of_rpow hδ0 hδ1 hX hint hh hR
  have hmono :
      ∫ ω, {y : ℝ | h y ≤ R}.indicator (fun y ↦ |y - P[X]| ^ 3) (X ω) ∂P ≤
        ∫ ω, M * |X ω - P[X]| ^ (2 + δ) ∂P :=
    integral_mono hint_lhs (hint.const_mul M) fun ω ↦
      indicator_abs_sub_pow_three_le hδ0 hδ1 hh hR P[X] (X ω)
  rw [truncThirdMoment_def]
  calc ∫ ω, {y : ℝ | h y ≤ R}.indicator (fun y ↦ |y - P[X]| ^ 3) (X ω) ∂P
      ≤ ∫ ω, M * |X ω - P[X]| ^ (2 + δ) ∂P := hmono
    _ = M * ∫ ω, |X ω - P[X]| ^ (2 + δ) ∂P := integral_const_mul M _

/-! ### 3. Core-Variance Bounds and Distribution-Dependence Obstruction -/

/-- Degenerate core-variance tail domination: whenever `truncCoreVar h X P R = 0` under
`HasSubCubicMoment X P δ` and `IsRegularExhaustion h c₁ c₂ t₀`, the $(2+\delta)$-tail remainder
satisfies `1 ≤ 8 * tailRemainder h X P δ R / √Var[X; P] ^ (2 + δ)`. -/
theorem one_le_eight_mul_tailRemainder_div_of_truncCoreVar_eq_zero {Ω : Type*}
    [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {h : ℝ → ℝ}
    {c₁ c₂ t₀ δ R : ℝ} (hsub : HasSubCubicMoment X P δ) (hh : IsRegularExhaustion h c₁ c₂ t₀)
    (hzero : truncCoreVar h X P R = 0) :
    1 ≤ 8 * tailRemainder h X P δ R / √Var[X; P] ^ (2 + δ) := by
  obtain ⟨hδ0, hδ1, hX, hint, hvar⟩ := hasSubCubicMoment_iff.mp hsub
  obtain ⟨hh_meas, _, _, _, _, _, _⟩ := isRegularExhaustion_iff.mp hh
  have hY_sq : Integrable (fun ω ↦ (X ω - P[X]) ^ 2) P :=
    integrable_centered_sq_of_subCubic hsub
  let σ : ℝ := √Var[X; P]
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar
  have hσ_sq : σ ^ 2 = Var[X; P] := Real.sq_sqrt hvar.le
  let U : Ω → ℝ := fun ω ↦ {y : ℝ | R < h y}.indicator (fun y ↦ y - P[X]) (X ω)
  have hU_meas : Measurable ({y : ℝ | R < h y}.indicator (fun y : ℝ ↦ y - P[X])) :=
    (measurable_id.sub_const _).indicator (measurableSet_lt measurable_const hh_meas)
  have hU_aem : AEMeasurable U P := hU_meas.comp_aemeasurable hX
  have hU_sq_int : Integrable (fun ω ↦ U ω ^ 2) P :=
    integrable_indicator_sub_sq hX hY_sq (measurableSet_lt measurable_const hh_meas)
  have hvar_diff := (variance_sub_truncCoreVar_le hsub hh_meas R).2
  rw [hzero, sub_zero] at hvar_diff
  have hU_sq_ge : σ ^ 2 / 2 ≤ ∫ ω, U ω ^ 2 ∂P := by linarith
  let U_hi : Ω → ℝ := fun ω ↦ if σ / 2 < |U ω| then U ω ^ 2 else 0
  let U_lo : Ω → ℝ := fun ω ↦ if |U ω| ≤ σ / 2 then U ω ^ 2 else 0
  have hU_hi_int : Integrable U_hi P := by
    have hg : Measurable (fun u : ℝ ↦ if σ / 2 < |u| then u ^ 2 else 0) :=
      (measurable_id.pow_const 2).ite (measurableSet_lt measurable_const continuous_abs.measurable)
        measurable_const
    refine hU_sq_int.mono' (hg.comp_aemeasurable hU_aem).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by dsimp only [U_hi]; split_ifs <;> positivity)]
    dsimp only [U_hi]; split_ifs <;> [exact le_rfl; exact sq_nonneg _]
  have hU_lo_int : Integrable U_lo P := by
    have hg : Measurable (fun u : ℝ ↦ if |u| ≤ σ / 2 then u ^ 2 else 0) :=
      (measurable_id.pow_const 2).ite (measurableSet_le continuous_abs.measurable measurable_const)
        measurable_const
    refine hU_sq_int.mono' (hg.comp_aemeasurable hU_aem).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (by dsimp only [U_lo]; split_ifs <;> positivity)]
    dsimp only [U_lo]; split_ifs <;> [exact le_rfl; exact sq_nonneg _]
  have hU_split (ω : Ω) : U ω ^ 2 = U_lo ω + U_hi ω := by
    dsimp only [U_lo, U_hi]
    by_cases hm : |U ω| ≤ σ / 2 <;> simp [hm, not_lt.mpr, lt_of_not_ge]
  have hU_lo_bd : ∫ ω, U_lo ω ∂P ≤ σ ^ 2 / 4 := by
    have hpt : ∀ ω, U_lo ω ≤ σ ^ 2 / 4 := fun ω ↦ by
      dsimp only [U_lo]
      split_ifs with hm
      · rw [← sq_abs (U ω)]
        calc |U ω| ^ 2 ≤ (σ / 2) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hm 2
          _ = σ ^ 2 / 4 := by ring
      · positivity
    calc ∫ ω, U_lo ω ∂P ≤ ∫ _ : Ω, σ ^ 2 / 4 ∂P := integral_mono hU_lo_int (integrable_const _) hpt
      _ = σ ^ 2 / 4 := by simp [integral_const, probReal_univ]
  have hU_hi_ge : σ ^ 2 / 4 ≤ ∫ ω, U_hi ω ∂P := by
    rw [show (fun ω ↦ U ω ^ 2) = fun ω ↦ U_lo ω + U_hi ω from funext hU_split,
      integral_add hU_lo_int hU_hi_int] at hU_sq_ge
    linarith
  have htail_int : Integrable
      (fun ω ↦ {y : ℝ | R < h y}.indicator (fun y ↦ |y - P[X]| ^ (2 + δ)) (X ω)) P := by
    have hmeas_ind :
        Measurable ({y : ℝ | R < h y}.indicator (fun y : ℝ ↦ |y - P[X]| ^ (2 + δ))) :=
      ((continuous_abs.comp (continuous_id.sub continuous_const)).rpow_const
        fun _ ↦ Or.inr (by linarith)).measurable.indicator
        (measurableSet_lt measurable_const hh_meas)
    refine hint.mono' (hmeas_ind.comp_aemeasurable hX).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_of_nonneg (Set.indicator_nonneg
      (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)]
    by_cases hm : R < h (X ω) <;> simp [hm, Real.rpow_nonneg (abs_nonneg _)]
  have hU_hi_le : ∫ ω, U_hi ω ∂P ≤ (2 * σ ^ (-δ)) * tailRemainder h X P δ R := by
    rw [tailRemainder_def, ← integral_const_mul]
    refine integral_mono hU_hi_int (htail_int.const_mul _) fun ω ↦ ?_
    dsimp only [U_hi]
    split_ifs with hgt
    · have hU_pos : 0 < |U ω| := lt_of_lt_of_le (half_pos hσ_pos) hgt.le
      have hm_R : R < h (X ω) := by
        by_contra hnot
        have hU0 : U ω = 0 := Set.indicator_of_notMem hnot _
        rw [hU0, abs_zero] at hU_pos
        exact hU_pos.false
      have hU_eq : U ω = X ω - P[X] := Set.indicator_of_mem hm_R _
      have h2δ : (σ / 2) ^ (-δ) ≤ 2 * σ ^ (-δ) := by
        rw [div_eq_mul_inv, Real.mul_rpow hσ_pos.le (by norm_num),
          show (2 : ℝ)⁻¹ ^ (-δ) = (2 : ℝ) ^ δ by
            rw [← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_mul (by norm_num)]; norm_num]
        have h2pow : (2 : ℝ) ^ δ ≤ 2 :=
          (Real.rpow_le_rpow_of_exponent_le one_le_two hδ1).trans_eq (Real.rpow_one 2)
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right h2pow (Real.rpow_nonneg hσ_pos.le _)
      have hinv_le : |U ω| ^ (-δ) ≤ (σ / 2) ^ (-δ) := by
        rw [Real.rpow_neg (abs_nonneg _), Real.rpow_neg (half_pos hσ_pos).le]
        exact (inv_le_inv₀ (Real.rpow_pos_of_pos hU_pos δ)
          (Real.rpow_pos_of_pos (half_pos hσ_pos) δ)).mpr
          (Real.rpow_le_rpow (half_pos hσ_pos).le hgt.le hδ0.le)
      have hsq_eq : U ω ^ 2 = |U ω| ^ (-δ) * |U ω| ^ (2 + δ) := by
        rw [← Real.rpow_add hU_pos, show -δ + (2 + δ) = ((2 : ℕ) : ℝ) by ring,
          Real.rpow_natCast, sq_abs]
      have hind : {y : ℝ | R < h y}.indicator (fun y ↦ |y - P[X]| ^ (2 + δ)) (X ω) =
          |X ω - P[X]| ^ (2 + δ) := Set.indicator_of_mem hm_R _
      rw [hind, ← hU_eq, hsq_eq]
      exact mul_le_mul_of_nonneg_right (hinv_le.trans h2δ) (Real.rpow_nonneg (abs_nonneg _) _)
    · exact mul_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hσ_pos.le _))
        (Set.indicator_nonneg (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
  have hσ2_le : σ ^ 2 ≤ 8 * σ ^ (-δ) * tailRemainder h X P δ R := by linarith
  have hσ2_pos : 0 < σ ^ 2 := sq_pos_of_pos hσ_pos
  have hσ2δ_eq : σ ^ (2 + δ) = σ ^ 2 * (σ ^ (-δ))⁻¹ := by
    have hσ2_rpow : σ ^ 2 = σ ^ (2 : ℝ) := by norm_cast
    rw [Real.rpow_neg hσ_pos.le, inv_inv, hσ2_rpow, ← Real.rpow_add hσ_pos]
  rw [one_le_div (Real.rpow_pos_of_pos hσ_pos _), hσ2δ_eq]
  calc σ ^ 2 * (σ ^ (-δ))⁻¹
      ≤ (8 * σ ^ (-δ) * tailRemainder h X P δ R) * (σ ^ (-δ))⁻¹ :=
        mul_le_mul_of_nonneg_right hσ2_le (inv_nonneg.mpr (Real.rpow_nonneg hσ_pos.le _))
    _ = 8 * tailRemainder h X P δ R := by
        have hne : σ ^ (-δ) ≠ 0 := (Real.rpow_pos_of_pos hσ_pos _).ne'
        field_simp [hne]

/-- Asymptotic core-variance positivity: under `HasSubCubicMoment X P δ` and
`IsRegularExhaustion h c₁ c₂ t₀`, there exists `R₀ > 0` such that
`Var[X; P] / 2 < truncCoreVar h X P R` for all `R ≥ R₀`. -/
theorem exists_truncCoreVar_gt_half_var {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {h : ℝ → ℝ} {c₁ c₂ t₀ δ : ℝ}
    (hsub : HasSubCubicMoment X P δ) (hh : IsRegularExhaustion h c₁ c₂ t₀) :
    ∃ R₀ > 0, ∀ R ≥ R₀, Var[X; P] / 2 < truncCoreVar h X P R := by
  obtain ⟨_, _, hX, _, hvar⟩ := hasSubCubicMoment_iff.mp hsub
  obtain ⟨hh_meas, _, _, _, _, _, _⟩ := isRegularExhaustion_iff.mp hh
  have hY_sq := integrable_centered_sq_of_subCubic hsub
  let F : ℝ → Ω → ℝ := fun R ω ↦
    ({y : ℝ | R < h y}.indicator (fun y ↦ y - P[X]) (X ω)) ^ 2
  have hF_meas (R : ℝ) : AEStronglyMeasurable (F R) P :=
    (((measurable_id.sub_const _).indicator
      (measurableSet_lt measurable_const hh_meas)).comp_aemeasurable hX |>.pow_const 2
      ).aestronglyMeasurable
  have hF_bd (R : ℝ) : ∀ᵐ ω ∂P, ‖F R ω‖ ≤ (X ω - P[X]) ^ 2 := ae_of_all _ fun ω ↦ by
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    by_cases hm : R < h (X ω) <;> simp [hm, sq_nonneg]
  have hF_lim : ∀ᵐ ω ∂P, Tendsto (fun R : ℝ ↦ F R ω) atTop (𝓝 0) := ae_of_all _ fun ω ↦
    tendsto_const_nhds.congr' ((eventually_ge_atTop (h (X ω))).mono fun R hR ↦ by
      simp [F, not_lt.mpr hR])
  have hdct : Tendsto (fun R : ℝ ↦ ∫ ω, F R ω ∂P) atTop (𝓝 (∫ _ : Ω, (0 : ℝ) ∂P)) :=
    tendsto_integral_filter_of_dominated_convergence (fun ω ↦ (X ω - P[X]) ^ 2)
      (Filter.Eventually.of_forall hF_meas) (Filter.Eventually.of_forall hF_bd) hY_sq hF_lim
  rw [integral_zero] at hdct
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp
    (hdct.eventually (gt_mem_nhds (by linarith : 0 < Var[X; P] / 4)))
  refine ⟨max 1 R₁, by positivity, fun R hR ↦ ?_⟩
  have hF_small : ∫ ω, F R ω ∂P < Var[X; P] / 4 := hR₁ R ((le_max_right 1 R₁).trans hR)
  have hdiff := (variance_sub_truncCoreVar_le hsub hh_meas R).2
  change Var[X; P] - truncCoreVar h X P R ≤ 2 * ∫ ω, F R ω ∂P at hdiff
  linarith

/-- Explicit core-variance positivity threshold under `IsLocallyBoundedExhaustion h`. -/
theorem truncCoreVar_gt_half_var_of_isLocallyBounded {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} {h : ℝ → ℝ} {c₁ c₂ t₀ δ R : ℝ}
    (hsub : HasSubCubicMoment X P δ) (hh : IsRegularExhaustion h c₁ c₂ t₀)
    (hlb : IsLocallyBoundedExhaustion h)
    (hR : max 1 (max (sSup (h '' Set.Icc (-t₀) t₀) + 1) (max (2 * c₂ * |P[X]|)
      ((4 * (2 * c₂) ^ δ * (∫ ω, |X ω - P[X]| ^ (2 + δ) ∂P) / Var[X; P] + 1) ^ δ⁻¹))) ≤ R) :
    Var[X; P] / 2 < truncCoreVar h X P R := by
  obtain ⟨hδ0, _, hX, hint, hvar⟩ := hasSubCubicMoment_iff.mp hsub
  obtain ⟨hh_meas, _, _, _, hc₂, ht₀, hh_bd⟩ := isRegularExhaustion_iff.mp hh
  have hlb' := isLocallyBoundedExhaustion_iff.mp hlb
  have hY_sq := integrable_centered_sq_of_subCubic hsub
  let B : ℝ := sSup (h '' Set.Icc (-t₀) t₀)
  have hR_pos : 0 < R := zero_lt_one.trans_le ((le_max_left _ _).trans hR)
  have hR_B : B + 1 ≤ R := ((le_max_left _ _).trans (le_max_right _ _)).trans hR
  have hR_μ : 2 * c₂ * |P[X]| ≤ R :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hR
  have hR_pow : (4 * (2 * c₂) ^ δ * (∫ ω, |X ω - P[X]| ^ (2 + δ) ∂P) / Var[X; P] + 1) ^ δ⁻¹ ≤
      R :=
    ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hR
  let U : Ω → ℝ := fun ω ↦ {y : ℝ | R < h y}.indicator (fun y ↦ y - P[X]) (X ω)
  have hU_sq_int : Integrable (fun ω ↦ U ω ^ 2) P :=
    integrable_indicator_sub_sq hX hY_sq (measurableSet_lt measurable_const hh_meas)
  have hRδ_gt : 4 * (2 * c₂) ^ δ * (∫ ω, |X ω - P[X]| ^ (2 + δ) ∂P) / Var[X; P] < R ^ δ := by
    have hbase_pos :
        0 < 4 * (2 * c₂) ^ δ * (∫ ω, |X ω - P[X]| ^ (2 + δ) ∂P) / Var[X; P] + 1 := by
      have hm_nn : 0 ≤ ∫ ω, |X ω - P[X]| ^ (2 + δ) ∂P :=
        integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      positivity
    have hle := Real.rpow_le_rpow (Real.rpow_nonneg hbase_pos.le _) hR_pow hδ0.le
    rw [← Real.rpow_mul hbase_pos.le, inv_mul_cancel₀ hδ0.ne', Real.rpow_one] at hle
    linarith
  have hU_le : ∀ ω : Ω, U ω ^ 2 ≤ (R / (2 * c₂)) ^ (-δ) * |X ω - P[X]| ^ (2 + δ) := fun ω ↦ by
    by_cases hm : R < h (X ω)
    · have ht_gt : t₀ < |X ω| := by
        by_contra! hle
        have hle_B : h (X ω) ≤ B := le_csSup (hlb' t₀ ht₀) ⟨X ω, abs_le.mp hle, rfl⟩
        linarith
      have hX_gt : R / c₂ < |X ω| := (div_lt_iff₀' hc₂).mpr (hm.trans_le (hh_bd (X ω) ht_gt.le).2)
      have hY_gt : R / (2 * c₂) < |X ω - P[X]| := by
        have htri : |X ω| ≤ |X ω - P[X]| + |P[X]| := by
          simpa only [sub_add_cancel] using abs_add_le (X ω - P[X]) P[X]
        have hμ_le : |P[X]| ≤ R / (2 * c₂) := (le_div_iff₀' (by positivity)).mpr hR_μ
        linarith [show R / c₂ - R / (2 * c₂) = R / (2 * c₂) by field_simp [hc₂.ne']; ring]
      have hY_pos : 0 < |X ω - P[X]| := lt_of_le_of_lt (by positivity) hY_gt
      have hinv_le : |X ω - P[X]| ^ (-δ) ≤ (R / (2 * c₂)) ^ (-δ) := by
        rw [Real.rpow_neg (abs_nonneg _), Real.rpow_neg (by positivity)]
        exact (inv_le_inv₀ (Real.rpow_pos_of_pos hY_pos δ)
          (Real.rpow_pos_of_pos (by positivity) δ)).mpr
          (Real.rpow_le_rpow (by positivity) hY_gt.le hδ0.le)
      have hsq_eq : (X ω - P[X]) ^ 2 = |X ω - P[X]| ^ (-δ) * |X ω - P[X]| ^ (2 + δ) := by
        rw [← Real.rpow_add hY_pos, show -δ + (2 + δ) = ((2 : ℕ) : ℝ) by ring,
          Real.rpow_natCast, sq_abs]
      have hU_eq : U ω = X ω - P[X] := Set.indicator_of_mem hm _
      rw [hU_eq, hsq_eq]
      exact mul_le_mul_of_nonneg_right hinv_le (Real.rpow_nonneg (abs_nonneg _) _)
    · have hU_eq : U ω = 0 := Set.indicator_of_notMem hm _
      rw [hU_eq]; norm_num
      exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (abs_nonneg _) _)
  have hint_U : ∫ ω, U ω ^ 2 ∂P ≤
      (R / (2 * c₂)) ^ (-δ) * ∫ ω, |X ω - P[X]| ^ (2 + δ) ∂P := by
    rw [← integral_const_mul]
    exact integral_mono hU_sq_int (hint.const_mul _) hU_le
  have h2U_lt : 2 * ∫ ω, U ω ^ 2 ∂P < Var[X; P] / 2 := by
    have hpow_eq : (R / (2 * c₂)) ^ (-δ) = (2 * c₂) ^ δ / R ^ δ := by
      rw [Real.rpow_neg (by positivity), Real.div_rpow hR_pos.le (by positivity), inv_div]
    have hRδ_pos : 0 < R ^ δ := Real.rpow_pos_of_pos hR_pos δ
    have hmul_lt : 4 * (2 * c₂) ^ δ * (∫ ω, |X ω - P[X]| ^ (2 + δ) ∂P) < R ^ δ * Var[X; P] :=
      (div_lt_iff₀ hvar).mp hRδ_gt
    have h2_lt : 2 * ((R / (2 * c₂)) ^ (-δ) * ∫ ω, |X ω - P[X]| ^ (2 + δ) ∂P) < Var[X; P] / 2 := by
      rw [hpow_eq, lt_div_iff₀ (by norm_num : (0 : ℝ) < 2),
        show (2 * ((2 * c₂) ^ δ / R ^ δ * ∫ ω, |X ω - P[X]| ^ (2 + δ) ∂P)) * 2 =
          (4 * (2 * c₂) ^ δ * ∫ ω, |X ω - P[X]| ^ (2 + δ) ∂P) / R ^ δ by ring,
        div_lt_iff₀ hRδ_pos]
      linarith
    linarith
  have hdiff := (variance_sub_truncCoreVar_le hsub hh_meas R).2
  change Var[X; P] - truncCoreVar h X P R ≤ 2 * ∫ ω, U ω ^ 2 ∂P at hdiff
  linarith

/-- Explicit bound on $M_3(R) / \tau_R^3$ whenever $\mathrm{Var}(X)/2 < \tau_R^2$:
$M_3(R) / \tau_R^3 \le A \,(1 + R)^{1 - \delta}$ with explicit constant
$A = 3 (t_0 + c_1^{-1} + |\mathbb{E}[X]|)^{1 - \delta} \mathbb{E}|X - \mathbb{E}[X]|^{2+\delta}
/ \sigma^3$. -/
theorem truncThirdMoment_div_truncCoreVar_le_of_half_var_lt {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {h : ℝ → ℝ} {c₁ c₂ t₀ δ R : ℝ}
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) (hX : AEMeasurable X P)
    (hint : Integrable (fun ω ↦ |X ω - P[X]| ^ (2 + δ)) P)
    (hvar : 0 < Var[X; P]) (hh : IsRegularExhaustion h c₁ c₂ t₀) (hR : 0 ≤ R)
    (hcore : Var[X; P] / 2 < truncCoreVar h X P R) :
    truncThirdMoment h X P R / √(truncCoreVar h X P R) ^ 3 ≤
      (3 * (t₀ + c₁⁻¹ + |P[X]|) ^ (1 - δ) * (∫ ω, |X ω - P[X]| ^ (2 + δ) ∂P) /
        √Var[X; P] ^ 3) * (1 + R) ^ (1 - δ) := by
  let σ : ℝ := √Var[X; P]
  let τ : ℝ := √(truncCoreVar h X P R)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar
  have hτ_pos : 0 < τ := Real.sqrt_pos.mpr (by linarith)
  have hτ_sq : τ ^ 2 = truncCoreVar h X P R := Real.sq_sqrt (by linarith)
  have hσ_sq : σ ^ 2 = Var[X; P] := Real.sq_sqrt hvar.le
  have hτ3_ge : σ ^ 3 / 3 ≤ τ ^ 3 := by
    have hsq6 : (σ ^ 3 / 3) ^ 2 ≤ (τ ^ 3) ^ 2 := by
      have hτ6 : (τ ^ 3) ^ 2 = (τ ^ 2) ^ 3 := by ring
      have hσ6 : (σ ^ 3 / 3) ^ 2 = (σ ^ 2) ^ 3 / 9 := by ring
      rw [hτ6, hσ6, hτ_sq, hσ_sq]
      have h3 : (Var[X; P] / 2) ^ 3 ≤ truncCoreVar h X P R ^ 3 :=
        pow_le_pow_left₀ (by positivity) hcore.le 3
      have h89 : Var[X; P] ^ 3 / 9 ≤ (Var[X; P] / 2) ^ 3 := by
        rw [div_pow, show (2 : ℝ) ^ 3 = 8 by norm_num]
        exact div_le_div_of_nonneg_left (pow_nonneg hvar.le 3) (by norm_num) (by norm_num)
      linarith
    exact le_of_sq_le_sq hsq6 (by positivity)
  have hm3 := truncThirdMoment_le hδ0 hδ1 hX hint hh hR
  have hdiv1 : truncThirdMoment h X P R / τ ^ 3 ≤ truncThirdMoment h X P R / (σ ^ 3 / 3) :=
    div_le_div_of_nonneg_left (truncThirdMoment_nonneg _ _ _ _) (by positivity) hτ3_ge
  have hdiv2 : truncThirdMoment h X P R / (σ ^ 3 / 3) ≤
      ((t₀ + c₁⁻¹ + |P[X]|) ^ (1 - δ) * (1 + R) ^ (1 - δ) *
        ∫ ω, |X ω - P[X]| ^ (2 + δ) ∂P) / (σ ^ 3 / 3) :=
    div_le_div_of_nonneg_right hm3 (by positivity)
  refine (hdiv1.trans hdiv2).trans_eq ?_
  ring

/-- Existence of a distribution-dependent constant `A > 0` and threshold `R₀ > 0` such that
`0 < truncCoreVar h X P R` and `truncThirdMoment h X P R / √(truncCoreVar h X P R) ^ 3 ≤
A * (1 + R) ^ (1 - δ)` for all `R ≥ R₀`. -/
theorem exists_truncThirdMoment_div_truncCoreVar_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} {h : ℝ → ℝ} {c₁ c₂ t₀ δ : ℝ}
    (hsub : HasSubCubicMoment X P δ) (hh : IsRegularExhaustion h c₁ c₂ t₀) :
    ∃ A > 0, ∃ R₀ > 0, ∀ R ≥ R₀,
      0 < truncCoreVar h X P R ∧
        truncThirdMoment h X P R / √(truncCoreVar h X P R) ^ 3 ≤ A * (1 + R) ^ (1 - δ) := by
  obtain ⟨hδ0, hδ1, hX, hint, hvar⟩ := hasSubCubicMoment_iff.mp hsub
  obtain ⟨_, _, _, hc₁, _, ht₀, _⟩ := isRegularExhaustion_iff.mp hh
  obtain ⟨R₀, hR₀_pos, hR₀⟩ := exists_truncCoreVar_gt_half_var hsub hh
  have hσ_pos : 0 < √Var[X; P] := Real.sqrt_pos.mpr hvar
  have hm_nn : 0 ≤ ∫ ω, |X ω - P[X]| ^ (2 + δ) ∂P :=
    integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  let A₀ : ℝ := 3 * (t₀ + c₁⁻¹ + |P[X]|) ^ (1 - δ) * (∫ ω, |X ω - P[X]| ^ (2 + δ) ∂P) /
    √Var[X; P] ^ 3
  let A : ℝ := A₀ + 1
  have hA_pos : 0 < A := by
    have hA₀_nn : 0 ≤ A₀ := by positivity
    linarith
  refine ⟨A, hA_pos, R₀, hR₀_pos, fun R hR ↦ ?_⟩
  have hcore := hR₀ R hR
  refine ⟨by linarith, ?_⟩
  have hle := truncThirdMoment_div_truncCoreVar_le_of_half_var_lt hδ0 hδ1 hX hint hvar hh
    (hR₀_pos.le.trans hR) hcore
  have h1R_nn : 0 ≤ (1 + R) ^ (1 - δ) := Real.rpow_nonneg (by linarith [hR₀_pos.le.trans hR]) _
  exact hle.trans (mul_le_mul_of_nonneg_right (by linarith : A₀ ≤ A) h1R_nn)

private def threePointSymmMeasure (p : ℝ) : Measure ℝ :=
  ENNReal.ofReal (p / 2) • Measure.dirac (-1) +
    ENNReal.ofReal (p / 2) • Measure.dirac 1 +
    ENNReal.ofReal (1 - p) • Measure.dirac 0

private lemma isProbabilityMeasure_threePointSymmMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsProbabilityMeasure (threePointSymmMeasure p) := by
  refine ⟨?_⟩
  simp only [threePointSymmMeasure, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ _),
    Pi.one_apply, mul_one]
  rw [← ENNReal.ofReal_add (by linarith) (by linarith),
    ← ENNReal.ofReal_add (by linarith) (by linarith)]
  rw [show p / 2 + p / 2 + (1 - p) = 1 by ring, ENNReal.ofReal_one]

private lemma integrable_threePointSymmMeasure (p : ℝ) (f : ℝ → ℝ) :
    Integrable f (threePointSymmMeasure p) :=
  ((integrable_smul_dirac ENNReal.ofReal_ne_top _ f).add_measure
    (integrable_smul_dirac ENNReal.ofReal_ne_top _ f)).add_measure
    (integrable_smul_dirac ENNReal.ofReal_ne_top _ f)

private lemma integral_threePointSymmMeasure {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : ℝ → ℝ) :
    ∫ x, f x ∂(threePointSymmMeasure p) =
      (p / 2) * f (-1) + (p / 2) * f 1 + (1 - p) * f 0 := by
  rw [threePointSymmMeasure, integral_add_measure
    ((integrable_smul_dirac ENNReal.ofReal_ne_top _ f).add_measure
      (integrable_smul_dirac ENNReal.ofReal_ne_top _ f))
    (integrable_smul_dirac ENNReal.ofReal_ne_top _ f),
    integral_add_measure (integrable_smul_dirac ENNReal.ofReal_ne_top _ f)
      (integrable_smul_dirac ENNReal.ofReal_ne_top _ f),
    integral_smul_measure, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac, integral_dirac, ENNReal.toReal_ofReal (by linarith),
    ENNReal.toReal_ofReal (by linarith)]
  simp only [smul_eq_mul]

/-- Counterexample refuting distribution-independence of $A_\delta$: with `h := abs`, `δ = 1 / 2`,
and `R = 2`, the symmetric three-point law $P_p = \frac{p}{2}\delta_{-1} + \frac{p}{2}\delta_1 +
(1 - p)\delta_0$ ($0 < p < 1$) satisfies `HasSubCubicMoment id P_p (1 / 2)`, `truncCoreVar abs id
P_p 2 = p > 0`, and `truncThirdMoment abs id P_p 2 = p`, so
`M_3(2) / (√(truncCoreVar abs id P_p 2)) ^ 3 = 1 / √p → ∞` as `p → 0+`. -/
theorem not_coreThirdMoment_div_truncCoreVar_le_indep_of_dist :
    ¬ ∃ A > 0, ∀ (P : Measure ℝ) [IsProbabilityMeasure P], HasSubCubicMoment id P (1 / 2) →
      0 < truncCoreVar abs id P 2 →
        truncThirdMoment abs id P 2 / √(truncCoreVar abs id P 2) ^ 3 ≤
          A * (1 + 2 : ℝ) ^ (1 - 1 / 2 : ℝ) := by
  rintro ⟨A, hA, hbound⟩
  let q : ℝ := 4 * A + 2
  have hq_gt : 2 < q := by linarith
  have hq_pos : 0 < q := by positivity
  let p : ℝ := q⁻¹ ^ 2
  have hp_pos : 0 < p := by positivity
  have hp_lt : p < 1 := pow_lt_one₀ (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))
    (by norm_num)
  let P : Measure ℝ := threePointSymmMeasure p
  have _hprob : IsProbabilityMeasure P :=
    isProbabilityMeasure_threePointSymmMeasure hp_pos.le hp_lt.le
  have hmean : P[id] = 0 := by
    rw [integral_threePointSymmMeasure hp_pos.le hp_lt.le]; simp only [id_eq]; ring
  have hvar : Var[id; P] = p := by
    rw [variance_eq_integral aemeasurable_id, integral_threePointSymmMeasure hp_pos.le hp_lt.le,
      hmean]
    simp only [id_eq]; ring
  have hsub : HasSubCubicMoment id P (1 / 2) := hasSubCubicMoment_iff.mpr
    ⟨by norm_num, by norm_num, aemeasurable_id, integrable_threePointSymmMeasure p _, hvar ▸ hp_pos⟩
  have htrunc_eq (x : ℝ) (hx : |x| ≤ 2) :
      {y : ℝ | |y| ≤ 2}.indicator (fun y : ℝ ↦ y) x = x := Set.indicator_of_mem hx _
  have hmean_W : ∫ x, {y : ℝ | |y| ≤ 2}.indicator (fun y : ℝ ↦ y) x ∂P = 0 := by
    rw [integral_threePointSymmMeasure hp_pos.le hp_lt.le,
      htrunc_eq (-1) (by norm_num), htrunc_eq 1 (by norm_num), htrunc_eq 0 (by norm_num)]
    ring
  have hcore_var : truncCoreVar abs id P 2 = p := by
    rw [truncCoreVar_def, coreTruncRV_def]
    have hcore_eq :
        (fun ω ↦ {y : ℝ | |y| ≤ 2}.indicator (fun y ↦ y - P[id]) (id ω) -
          ∫ ω', {y : ℝ | |y| ≤ 2}.indicator (fun y ↦ y - P[id]) (id ω') ∂P) =
          fun x ↦ {y : ℝ | |y| ≤ 2}.indicator (fun y : ℝ ↦ y) x -
            ∫ y, {y : ℝ | |y| ≤ 2}.indicator (fun y : ℝ ↦ y) y ∂P := by
      rw [hmean]; simp only [id_eq, sub_zero]
    rw [hcore_eq]
    have hcore_aem : AEMeasurable
        (fun x ↦ {y : ℝ | |y| ≤ 2}.indicator (fun y : ℝ ↦ y) x -
          ∫ y, {y : ℝ | |y| ≤ 2}.indicator (fun y : ℝ ↦ y) y ∂P) P :=
      ((measurable_id.indicator
        (measurableSet_le continuous_abs.measurable measurable_const)).sub_const _).aemeasurable
    rw [variance_eq_integral hcore_aem, integral_threePointSymmMeasure hp_pos.le hp_lt.le]
    have hmean2 : ∫ x, ({y : ℝ | |y| ≤ 2}.indicator (fun y : ℝ ↦ y) x -
        ∫ y, {y : ℝ | |y| ≤ 2}.indicator (fun y : ℝ ↦ y) y ∂P) ∂P = 0 := by
      rw [integral_sub (integrable_threePointSymmMeasure p _) (integrable_const _),
        integral_const, probReal_univ, one_smul, sub_self]
    rw [hmean2, hmean_W, htrunc_eq (-1) (by norm_num), htrunc_eq 1 (by norm_num),
      htrunc_eq 0 (by norm_num)]
    ring
  have hm3 : truncThirdMoment abs id P 2 = p := by
    rw [truncThirdMoment_def, integral_threePointSymmMeasure hp_pos.le hp_lt.le, hmean]
    have hneg1 : {y : ℝ | |y| ≤ 2}.indicator (fun y ↦ |y - 0| ^ 3) (-1) = 1 := by
      rw [Set.indicator_of_mem (by norm_num : |(-1 : ℝ)| ≤ 2)]; norm_num
    have hpos1 : {y : ℝ | |y| ≤ 2}.indicator (fun y ↦ |y - 0| ^ 3) 1 = 1 := by
      rw [Set.indicator_of_mem (by norm_num : |(1 : ℝ)| ≤ 2)]; norm_num
    have hzero : {y : ℝ | |y| ≤ 2}.indicator (fun y ↦ |y - 0| ^ 3) 0 = 0 := by
      rw [Set.indicator_of_mem (by norm_num : |(0 : ℝ)| ≤ 2)]; norm_num
    simp only [id_eq, hneg1, hpos1, hzero]; ring
  have hbd := hbound P hsub (by rw [hcore_var]; exact hp_pos)
  rw [hm3, hcore_var] at hbd
  have hsqrt_p : √p = q⁻¹ := Real.sqrt_sq (inv_nonneg.mpr hq_pos.le)
  have hlhs : p / √p ^ 3 = q := by rw [hsqrt_p]; dsimp only [p]; field_simp [hq_pos.ne']
  have hrhs : A * (1 + 2 : ℝ) ^ (1 - 1 / 2 : ℝ) ≤ 2 * A := by
    have h3_le : (1 + 2 : ℝ) ^ (1 - 1 / 2 : ℝ) ≤ 2 := by
      rw [show (1 + 2 : ℝ) = 3 by norm_num, show (1 - 1 / 2 : ℝ) = 1 / 2 by norm_num]
      calc (3 : ℝ) ^ (1 / 2 : ℝ) ≤ (4 : ℝ) ^ (1 / 2 : ℝ) :=
            Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
        _ = ((2 : ℝ) ^ (2 : ℕ)) ^ (1 / 2 : ℝ) := by norm_num
        _ = 2 := by rw [← Real.rpow_natCast (2 : ℝ) 2, ← Real.rpow_mul (by norm_num)]; norm_num
    exact (mul_le_mul_of_nonneg_left h3_le hA.le).trans_eq (mul_comm A 2)
  rw [hlhs] at hbd; dsimp only [q] at hbd; linarith

end Papers.arxiv_2601_04490
