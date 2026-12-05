module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Fang, James Demmel, Javad Lavaei,
   "Why is Normalization Preferred? A Worst-Case Complexity Theory for Stochastically
   Preconditioned SGD under Heavy-Tailed Noise", arXiv:2602.13413 (v1),
   https://arxiv.org/abs/2602.13413. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_13413.Preconditioner

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Clipping-Then-Preconditioning Analysis for Stochastically Preconditioned SGD

This module formalizes the theoretical analysis of Clipping-Then-Preconditioning under heavy-tailed
gradient noise and uniformly spectrally bounded stochastic preconditioners for `arXiv:2602.13413v1`
(*Why is Normalization Preferred? A Worst-Case Complexity Theory for Stochastically Preconditioned
SGD under Heavy-Tailed Noise*, Yuchen Fang, James Demmel, and Javad Lavaei), proved under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2602_13413.clipThenPrecond_bias_and_variance_le`: clipping bias norm, squared
  bias norm, and variance bounds in the small-gradient regime `‖∇f(x)‖ < τ / 2`.
* `Papers.arxiv_2602_13413.clipThenPrecond_small_grad_step_bound`,
  `Papers.arxiv_2602_13413.clip_precond_covariance_eq`,
  `Papers.arxiv_2602_13413.clip_precond_covariance_young_le`,
  `Papers.arxiv_2602_13413.clipThenPrecond_small_grad_intermediate_bound`,
  `Papers.arxiv_2602_13413.clipThenPrecond_small_grad_worst_case_bound`,
  `Papers.arxiv_2602_13413.tendsto_clip_error_atTop`: one-step expected objective upper bounds,
  preconditioner-noise covariance representation and rescaled Young bound, worst-case error bound
  in the small-gradient regime, and divergence of `τ^(2 - p) σ^p` for polynomial thresholds
  `τ = c T^a` when `p < 2`.
* `Papers.arxiv_2602_13413.clipThenPrecond_large_grad_descent_of_threshold_le`,
  `Papers.arxiv_2602_13413.clipThenPrecond_large_grad_descent`,
  `Papers.arxiv_2602_13413.clipThenPrecond_large_grad_descent_lt`: expected one-step descent in
  the large-gradient regime `‖∇f(x)‖ ≥ τ / 2`.

## Source correspondence

* `sec/4_analysis.tex` (`arXiv:2602.13413v1`): `\label{subsec:clipping1}`,
  `\label{eq:additional_error}`.
* `sec/appendix_C.tex` (`arXiv:2602.13413v1`): `\label{append_D}` (lines 3–259).

## Formalization Notes

See `README.md#formalization-notes` for explicit stepsize conditions `0 ≤ η ≤ 1 / (L * M_D)`
in the small-gradient step bounds and `0 ≤ η ≤ m_D / (24 * L * M_D ^ 2)` in the large-gradient
expected descent bound.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_13413

open Filter Finset Function Matrix MeasureTheory ProbabilityTheory Set
open scoped ENNReal InnerProductSpace Matrix MatrixOrder RealInnerProductSpace

/-! ### Internal measurability, integrability, and variance-decomposition helpers -/

section InternalHelpers

private lemma aestronglyMeasurable_clipThenPrecondGrad {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] {μ : Measure Ω} {τ : ℝ} (hτ : 0 ≤ τ) {gBar : Ω → EuclideanSpace ℝ ι}
    (hg : AEStronglyMeasurable gBar μ) :
    AEStronglyMeasurable (fun ω ↦ clipThenPrecondGrad τ (gBar ω)) μ := by
  have hcont : Continuous (TauCeti.projClosedBall (0 : EuclideanSpace ℝ ι) τ) :=
    TauCeti.continuous_projClosedBall 0 hτ
  refine (hcont.comp_aestronglyMeasurable hg).congr (.of_forall fun ω ↦ ?_)
  exact (clipThenPrecondGrad_eq_projClosedBall hτ (gBar ω)).symm

private lemma integrable_clipThenPrecondGrad {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] {μ : Measure Ω} [IsFiniteMeasure μ] {τ : ℝ} (hτ : 0 ≤ τ)
    {gBar : Ω → EuclideanSpace ℝ ι} (hg : AEStronglyMeasurable gBar μ) :
    Integrable (fun ω ↦ clipThenPrecondGrad τ (gBar ω)) μ := by
  refine Integrable.of_bound (aestronglyMeasurable_clipThenPrecondGrad hτ hg) τ
    (.of_forall fun ω ↦ norm_clipThenPrecondGrad_le hτ (gBar ω))

private lemma integrable_norm_clipThenPrecondGrad_sub_sq {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] {μ : Measure Ω} [IsFiniteMeasure μ] {τ : ℝ} (hτ : 0 ≤ τ)
    {gBar : Ω → EuclideanSpace ℝ ι} (hg : AEStronglyMeasurable gBar μ)
    (v : EuclideanSpace ℝ ι) :
    Integrable (fun ω ↦ ‖clipThenPrecondGrad τ (gBar ω) - v‖ ^ 2) μ := by
  have hmeas : AEStronglyMeasurable
      (fun ω ↦ ‖clipThenPrecondGrad τ (gBar ω) - v‖ ^ 2) μ :=
    (((aestronglyMeasurable_clipThenPrecondGrad hτ hg).sub
      aestronglyMeasurable_const).norm.pow 2)
  refine Integrable.of_bound hmeas ((τ + ‖v‖) ^ 2) (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hle : ‖clipThenPrecondGrad τ (gBar ω) - v‖ ≤ τ + ‖v‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_clipThenPrecondGrad_le hτ (gBar ω)) le_rfl)
  exact pow_le_pow_left₀ (norm_nonneg _) hle 2

private lemma integral_norm_clipUnbiasedErr_add_sq {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ] {τ : ℝ} (hτ : 0 ≤ τ)
    {gBar : Ω → EuclideanSpace ℝ ι} (hg : AEStronglyMeasurable gBar μ)
    (v : EuclideanSpace ℝ ι) :
    ∫ ω, ‖clipUnbiasedErr μ (fun ω' ↦ clipThenPrecondGrad τ (gBar ω')) ω + v‖ ^ 2 ∂μ =
      (∫ ω, ‖clipUnbiasedErr μ (fun ω' ↦ clipThenPrecondGrad τ (gBar ω')) ω‖ ^ 2 ∂μ) +
        ‖v‖ ^ 2 := by
  set gHat : Ω → EuclideanSpace ℝ ι := fun ω ↦ clipThenPrecondGrad τ (gBar ω)
  set m : EuclideanSpace ℝ ι := ∫ ω', gHat ω' ∂μ
  have hgHat_int : Integrable gHat μ := integrable_clipThenPrecondGrad hτ hg
  have hu_int : Integrable (fun ω ↦ gHat ω - m) μ := hgHat_int.sub (integrable_const m)
  have hu_sq : Integrable (fun ω ↦ ‖gHat ω - m‖ ^ 2) μ :=
    integrable_norm_clipThenPrecondGrad_sub_sq hτ hg m
  have hcross_int : Integrable (fun ω ↦ 2 * ⟪gHat ω - m, v⟫_ℝ) μ := by
    have h1 : Integrable (fun ω ↦ ⟪v, gHat ω - m⟫_ℝ) μ :=
      (innerSL ℝ v).integrable_comp hu_int
    refine (h1.const_mul 2).congr (.of_forall fun ω ↦ ?_)
    simp [real_inner_comm]
  have hzero : ∫ ω, (gHat ω - m) ∂μ = 0 := by
    rw [integral_sub hgHat_int (integrable_const m), integral_const, probReal_univ, one_smul,
      sub_self]
  have hcross_zero : ∫ ω, (2 * ⟪gHat ω - m, v⟫_ℝ) ∂μ = 0 := by
    have heq : (fun ω ↦ 2 * ⟪gHat ω - m, v⟫_ℝ) = fun ω ↦ 2 * ⟪v, gHat ω - m⟫_ℝ :=
      funext fun ω ↦ by rw [real_inner_comm]
    rw [heq, integral_const_mul, integral_inner hu_int v, hzero, inner_zero_right, mul_zero]
  have hexp : (fun ω ↦ ‖clipUnbiasedErr μ gHat ω + v‖ ^ 2) =
      fun ω ↦ (‖gHat ω - m‖ ^ 2 + 2 * ⟪gHat ω - m, v⟫_ℝ) + ‖v‖ ^ 2 := by
    ext ω
    rw [clipUnbiasedErr_def, norm_add_sq_real]
  have hsum_int : Integrable (fun ω ↦ ‖gHat ω - m‖ ^ 2 + 2 * ⟪gHat ω - m, v⟫_ℝ) μ :=
    hu_sq.add hcross_int
  rw [hexp, integral_add hsum_int (integrable_const _),
    integral_add hu_sq hcross_int, hcross_zero, add_zero, integral_const, probReal_univ,
    one_smul]
  simp only [clipUnbiasedErr_def, m]

private lemma integrable_toEuclideanLin_of_uniformPrecond {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {μ : Measure Ω} {D : Ω → Matrix ι ι ℝ}
    {m_D M_D : ℝ} (hD : IsStepUniformPrecond μ D m_D M_D)
    {v : Ω → EuclideanSpace ℝ ι} (hv : Integrable v μ) :
    Integrable (fun ω ↦ (D ω).toEuclideanLin (v ω)) μ := by
  rw [isStepUniformPrecond_iff] at hD
  obtain ⟨hm, _, hD_meas, hD_bds⟩ := hD
  have hmeas : AEStronglyMeasurable (fun ω ↦ (D ω).toEuclideanLin (v ω)) μ := by
    have h1 := continuous_uncurry_toEuclideanCLM (𝕜 := ℝ).comp_aestronglyMeasurable
      (hD_meas.prodMk hv.aestronglyMeasurable)
    simpa only [Function.comp_def, toEuclideanCLM_apply] using h1
  refine (hv.norm.const_mul M_D).mono' hmeas (.of_forall fun ω ↦ ?_)
  exact (loewner_sqrt_and_norm_bounds hm (hD_bds ω).1 (hD_bds ω).2 (v ω)).2.2.2.2.2.2.2

open scoped Matrix.Norms.L2Operator in
private lemma integrable_matrix_of_uniformPrecond {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {μ : Measure Ω} [IsFiniteMeasure μ]
    {D : Ω → Matrix ι ι ℝ} {m_D M_D : ℝ} (hD : IsStepUniformPrecond μ D m_D M_D) :
    Integrable D μ := by
  rw [isStepUniformPrecond_iff] at hD
  obtain ⟨hm, hM, hD_meas, hD_bds⟩ := hD
  refine Integrable.of_bound hD_meas M_D (.of_forall fun ω ↦ ?_)
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ hM.le fun v ↦ ?_
  simpa only [Matrix.toEuclideanCLM_apply] using
    (loewner_sqrt_and_norm_bounds hm (hD_bds ω).1 (hD_bds ω).2 v).2.2.2.2.2.2.2

private lemma integrable_step_obj_of_uniformPrecond {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {μ : Measure Ω} [IsFiniteMeasure μ]
    {f : EuclideanSpace ℝ ι → ℝ} {L η τ m_D M_D : ℝ} (hτ : 0 ≤ τ)
    (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    {D : Ω → Matrix ι ι ℝ} (hD : IsStepUniformPrecond μ D m_D M_D)
    {gBar : Ω → EuclideanSpace ℝ ι}
    (hgBar : AEStronglyMeasurable gBar μ) (x : EuclideanSpace ℝ ι) :
    Integrable (fun ω ↦ f (clipThenPrecondStep η τ x (D ω) (gBar ω))) μ := by
  have hD_iff := isStepUniformPrecond_iff.mp hD
  obtain ⟨hm, hM, hD_meas, hD_bds⟩ := hD_iff
  have hgHat_meas := aestronglyMeasurable_clipThenPrecondGrad hτ hgBar
  have hDg_meas : AEStronglyMeasurable
      (fun ω ↦ (D ω).toEuclideanLin (clipThenPrecondGrad τ (gBar ω))) μ := by
    have h1 := continuous_uncurry_toEuclideanCLM (𝕜 := ℝ).comp_aestronglyMeasurable
      (hD_meas.prodMk hgHat_meas)
    simpa only [Function.comp_def, toEuclideanCLM_apply] using h1
  have hstep_meas : AEStronglyMeasurable
      (fun ω ↦ clipThenPrecondStep η τ x (D ω) (gBar ω)) μ := by
    have heq : (fun ω ↦ clipThenPrecondStep η τ x (D ω) (gBar ω)) =
        fun ω ↦ x - η • (D ω).toEuclideanLin (clipThenPrecondGrad τ (gBar ω)) :=
      funext fun ω ↦ clipThenPrecondStep_def η τ x (D ω) (gBar ω)
    rw [heq]
    exact aestronglyMeasurable_const.sub (hDg_meas.const_smul η)
  have hf_meas : AEStronglyMeasurable
      (fun ω ↦ f (clipThenPrecondStep η τ x (D ω) (gBar ω))) μ :=
    hsmooth.continuous.comp_aestronglyMeasurable hstep_meas
  set R : ℝ := |η| * (M_D * τ)
  refine Integrable.of_bound hf_meas (|f x| + ‖gradient f x‖ * R + L / 2 * R ^ 2)
    (.of_forall fun ω ↦ ?_)
  set y : EuclideanSpace ℝ ι := clipThenPrecondStep η τ x (D ω) (gBar ω)
  have hyx : ‖y - x‖ ≤ R := by
    rw [show y = x - η • (D ω).toEuclideanLin (clipThenPrecondGrad τ (gBar ω)) from
      clipThenPrecondStep_def η τ x (D ω) (gBar ω), sub_sub_cancel_left, norm_neg,
      norm_smul, Real.norm_eq_abs]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg η)
    calc
      ‖(D ω).toEuclideanLin (clipThenPrecondGrad τ (gBar ω))‖
        ≤ M_D * ‖clipThenPrecondGrad τ (gBar ω)‖ :=
          (loewner_sqrt_and_norm_bounds hm (hD_bds ω).1 (hD_bds ω).2 _).2.2.2.2.2.2.2
      _ ≤ M_D * τ := mul_le_mul_of_nonneg_left (norm_clipThenPrecondGrad_le hτ _) hM.le
  have habs := hsmooth.abs_sub_sub_inner_le x y
  have hcs : |⟪gradient f x, y - x⟫_ℝ| ≤ ‖gradient f x‖ * R :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hyx (norm_nonneg _))
  have hquad : L / 2 * ‖y - x‖ ^ 2 ≤ L / 2 * R ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hyx 2)
      (div_nonneg hsmooth.nonneg zero_le_two)
  rw [Real.norm_eq_abs]
  have htri : |f y| ≤ |f y - f x - ⟪gradient f x, y - x⟫_ℝ| + |f x| +
      |⟪gradient f x, y - x⟫_ℝ| := by
    have hsplit : f y = (f y - f x - ⟪gradient f x, y - x⟫_ℝ) + f x +
        ⟪gradient f x, y - x⟫_ℝ := by ring
    conv_lhs => rw [hsplit]
    exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
  linarith

private lemma integrable_norm_sqrt_const_sq_of_uniformPrecond {Ω ι : Type*}
    {mΩ : MeasurableSpace Ω} [Fintype ι] [DecidableEq ι] [Nonempty ι] {μ : Measure Ω}
    [IsFiniteMeasure μ] {D : Ω → Matrix ι ι ℝ} {m_D M_D : ℝ}
    (hD : IsStepUniformPrecond μ D m_D M_D) (v : EuclideanSpace ℝ ι) :
    Integrable (fun ω ↦ ‖(CFC.sqrt (D ω)).toEuclideanLin v‖ ^ 2) μ := by
  rw [isStepUniformPrecond_iff] at hD
  obtain ⟨hm, _, hD_meas, hD_bds⟩ := hD
  have hpsd : ∀ ω, (D ω).PosSemidef := fun ω ↦
    (posDef_and_eigenvalue_bounds_of_loewner hm (hD_bds ω).1 (hD_bds ω).2).1.posSemidef
  have hmeas := (aestronglyMeasurable_norm_sqrt_toEuclideanLin hpsd hD_meas
    (aestronglyMeasurable_const (b := v))).pow 2
  refine Integrable.of_bound hmeas (M_D * ‖v‖ ^ 2) (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact (loewner_sqrt_and_norm_bounds hm (hD_bds ω).1 (hD_bds ω).2 v).2.1

end InternalHelpers

/-! ### Bias and variance bounds in the small-gradient regime -/

section SmallGradBiasVariance

/-- In the small-gradient regime `‖∇f(x)‖ < τ / 2` under the `p`-BCM noise condition, the clipped
gradient `gHat = clipThenPrecondGrad τ ∘ gBar` satisfies the bias norm bound
`‖ε^b‖ ≤ 2 σ^p τ^(1 - p)`, squared bias bound `‖ε^b‖^2 ≤ 4 σ^(2p) τ^(-2p + 2)`, and variance
bound `𝔼[‖ε^u‖^2] ≤ 10 τ^(2 - p) σ^p`. -/
theorem clipThenPrecond_bias_and_variance_le {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    {gBar : Ω → EuclideanSpace ℝ ι} {p σ τ : ℝ}
    (hPBCM : IsStepPBCM μ f x gBar p σ)
    (hgrad : ‖gradient f x‖ < τ / 2) :
    ‖clipBiasErr μ f x (fun ω ↦ clipThenPrecondGrad τ (gBar ω))‖ ≤
        2 * σ ^ p * τ ^ (1 - p) ∧
      ‖clipBiasErr μ f x (fun ω ↦ clipThenPrecondGrad τ (gBar ω))‖ ^ 2 ≤
        4 * σ ^ (2 * p) * τ ^ (-2 * p + 2) ∧
      ∫ ω, ‖clipUnbiasedErr μ (fun ω' ↦ clipThenPrecondGrad τ (gBar ω')) ω‖ ^ 2 ∂μ ≤
        10 * τ ^ (2 - p) * σ ^ p := by
  rw [isStepPBCM_iff] at hPBCM
  obtain ⟨hp₁, hp₂, hσ, hgBar_int, hmom_int, hgBar_mean, hmom_le⟩ := hPBCM
  have hτ_pos : 0 < τ := by
    have hnn : 0 ≤ ‖gradient f x‖ := norm_nonneg _
    linarith
  set g : EuclideanSpace ℝ ι := gradient f x
  set gHat : Ω → EuclideanSpace ℝ ι := fun ω ↦ clipThenPrecondGrad τ (gBar ω)
  have hgHat_int : Integrable gHat μ :=
    integrable_clipThenPrecondGrad hτ_pos.le hgBar_int.aestronglyMeasurable
  -- 1. Bias bound
  have hbias_pt : ∀ ω, ‖gHat ω - gBar ω‖ ≤ 2 * τ ^ (1 - p) * ‖gBar ω - g‖ ^ p := by
    intro ω
    have hnonneg : 0 ≤ 2 * τ ^ (1 - p) * ‖gBar ω - g‖ ^ p := by positivity
    by_cases hle : ‖gBar ω‖ ≤ τ
    · have heq : gHat ω = gBar ω := by
        change clipThenPrecondGrad τ (gBar ω) = gBar ω
        rw [clipThenPrecondGrad_eq_projClosedBall hτ_pos.le]
        exact TauCeti.projClosedBall_of_norm_sub_le (by simpa only [sub_zero] using hle)
      simpa only [heq, sub_self, norm_zero] using hnonneg
    · push Not at hle
      have hgBar_pos : 0 < ‖gBar ω‖ := hτ_pos.trans hle
      have heq : gHat ω = (τ / ‖gBar ω‖) • gBar ω := by
        change clipThenPrecondGrad τ (gBar ω) = (τ / ‖gBar ω‖) • gBar ω
        rw [clipThenPrecondGrad_eq_projClosedBall hτ_pos.le,
          TauCeti.projClosedBall_of_lt_norm_sub (by simpa only [sub_zero] using hle),
          sub_zero, zero_add]
      have hdiff_norm : ‖gHat ω - gBar ω‖ = ‖gBar ω‖ - τ := by
        have hsub : gHat ω - gBar ω = (τ / ‖gBar ω‖ - 1) • gBar ω := by
          rw [heq, sub_smul, one_smul]
        have hlt1 : τ / ‖gBar ω‖ < 1 := (div_lt_one hgBar_pos).mpr hle
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hlt1), neg_sub,
          sub_mul, one_mul, div_mul_cancel₀ _ hgBar_pos.ne']
      set d : ℝ := ‖gBar ω - g‖
      have htri : ‖gBar ω‖ ≤ d + ‖g‖ := by
        simpa only [sub_add_cancel] using norm_add_le (gBar ω - g) g
      have hd_gt : τ / 2 < d := by linarith
      have hd_pos : 0 < d := (half_pos hτ_pos).trans hd_gt
      have hdiff_le_d : ‖gBar ω‖ - τ ≤ d := by linarith
      have hd_split : d = d ^ (1 - p) * d ^ p := by
        rw [← Real.rpow_add hd_pos, sub_add_cancel, Real.rpow_one]
      have hd_rpow_le : d ^ (1 - p) ≤ 2 * τ ^ (1 - p) := by
        have hinv_le : d⁻¹ ≤ 2 * τ⁻¹ := by
          have h1 : d⁻¹ ≤ (τ / 2)⁻¹ := inv_anti₀ (half_pos hτ_pos) hd_gt.le
          rwa [inv_div, div_eq_mul_inv] at h1
        have hp_sub : 0 ≤ p - 1 := sub_nonneg.mpr hp₁.le
        have hr1 : (d⁻¹) ^ (p - 1) ≤ (2 * τ⁻¹) ^ (p - 1) :=
          Real.rpow_le_rpow (inv_nonneg.mpr hd_pos.le) hinv_le hp_sub
        have hr2 : (d⁻¹) ^ (p - 1) = d ^ (1 - p) := by
          rw [Real.inv_rpow hd_pos.le, ← Real.rpow_neg hd_pos.le]
          congr 1
          ring
        have hr3 : (2 * τ⁻¹) ^ (p - 1) = (2 : ℝ) ^ (p - 1) * τ ^ (1 - p) := by
          rw [Real.mul_rpow zero_le_two (inv_nonneg.mpr hτ_pos.le),
            Real.inv_rpow hτ_pos.le, ← Real.rpow_neg hτ_pos.le]
          congr 2
          ring
        have h2_le : (2 : ℝ) ^ (p - 1) ≤ 2 := by
          calc
            (2 : ℝ) ^ (p - 1) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
            _ = 2 := Real.rpow_one 2
        rw [hr2, hr3] at hr1
        exact hr1.trans (mul_le_mul_of_nonneg_right h2_le (Real.rpow_nonneg hτ_pos.le _))
      calc
        ‖gHat ω - gBar ω‖ = ‖gBar ω‖ - τ := hdiff_norm
        _ ≤ d := hdiff_le_d
        _ = d ^ (1 - p) * d ^ p := hd_split
        _ ≤ (2 * τ ^ (1 - p)) * d ^ p :=
          mul_le_mul_of_nonneg_right hd_rpow_le (Real.rpow_nonneg hd_pos.le p)
        _ = 2 * τ ^ (1 - p) * d ^ p := by ring
  have hbias : ‖clipBiasErr μ f x gHat‖ ≤ 2 * σ ^ p * τ ^ (1 - p) := by
    rw [clipBiasErr_def]
    change ‖(∫ ω', gHat ω' ∂μ) - g‖ ≤ 2 * σ ^ p * τ ^ (1 - p)
    rw [← hgBar_mean, ← integral_sub hgHat_int hgBar_int]
    calc
      ‖∫ ω, (gHat ω - gBar ω) ∂μ‖
        ≤ ∫ ω, ‖gHat ω - gBar ω‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ ω, (2 * τ ^ (1 - p) * ‖gBar ω - g‖ ^ p) ∂μ :=
          integral_mono (hgHat_int.sub hgBar_int).norm
            (hmom_int.const_mul (2 * τ ^ (1 - p))) hbias_pt
      _ = 2 * τ ^ (1 - p) * ∫ ω, ‖gBar ω - g‖ ^ p ∂μ := integral_const_mul _ _
      _ ≤ 2 * τ ^ (1 - p) * σ ^ p :=
          mul_le_mul_of_nonneg_left hmom_le (by positivity)
      _ = 2 * σ ^ p * τ ^ (1 - p) := by ring
  -- 2. Squared bias bound
  have hbias_sq : ‖clipBiasErr μ f x gHat‖ ^ 2 ≤ 4 * σ ^ (2 * p) * τ ^ (-2 * p + 2) := by
    have hpow := pow_le_pow_left₀ (norm_nonneg _) hbias 2
    have hσ_sq : (σ ^ p) ^ (2 : ℕ) = σ ^ (2 * p) := by
      rw [← Real.rpow_natCast (σ ^ p) 2, ← Real.rpow_mul hσ]
      congr 1
      ring
    have hτ_sq : (τ ^ (1 - p)) ^ (2 : ℕ) = τ ^ (-2 * p + 2) := by
      rw [← Real.rpow_natCast (τ ^ (1 - p)) 2, ← Real.rpow_mul hτ_pos.le]
      congr 1
      ring
    calc
      ‖clipBiasErr μ f x gHat‖ ^ 2 ≤ (2 * σ ^ p * τ ^ (1 - p)) ^ 2 := hpow
      _ = 4 * (σ ^ p) ^ (2 : ℕ) * (τ ^ (1 - p)) ^ (2 : ℕ) := by ring
      _ = 4 * σ ^ (2 * p) * τ ^ (-2 * p + 2) := by rw [hσ_sq, hτ_sq]
  -- 3. Variance bound
  have hvar_decomp :
      ∫ ω, ‖clipUnbiasedErr μ gHat ω‖ ^ 2 ∂μ ≤ ∫ ω, ‖gHat ω - g‖ ^ 2 ∂μ := by
    have hid := integral_norm_clipUnbiasedErr_add_sq hτ_pos.le
      hgBar_int.aestronglyMeasurable (clipBiasErr μ f x gHat)
    have hsum : ∀ ω, clipUnbiasedErr μ gHat ω + clipBiasErr μ f x gHat = gHat ω - g := fun ω ↦ by
      rw [clipUnbiasedErr_def, clipBiasErr_def, sub_add_sub_cancel]
    have hcongr : ∫ ω, ‖gHat ω - g‖ ^ 2 ∂μ =
        ∫ ω, ‖clipUnbiasedErr μ gHat ω + clipBiasErr μ f x gHat‖ ^ 2 ∂μ :=
      integral_congr_ae (.of_forall fun ω ↦ congrArg (‖·‖ ^ 2) (hsum ω).symm)
    have hhid : ∫ ω, ‖gHat ω - g‖ ^ 2 ∂μ =
        (∫ ω, ‖clipUnbiasedErr μ gHat ω‖ ^ 2 ∂μ) + ‖clipBiasErr μ f x gHat‖ ^ 2 :=
      hcongr.trans hid
    have hnn : 0 ≤ ‖clipBiasErr μ f x gHat‖ ^ 2 := sq_nonneg _
    linarith
  have hg_mem : g ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) τ := by
    rw [Metric.mem_closedBall, dist_zero_right]
    linarith
  have hvar_pt : ∀ ω, ‖gHat ω - g‖ ^ 2 ≤ 10 * τ ^ (2 - p) * ‖gBar ω - g‖ ^ p := by
    intro ω
    set q : ℝ := ‖gHat ω - g‖
    set d : ℝ := ‖gBar ω - g‖
    by_cases hq0 : q = 0
    · rw [hq0, sq, zero_mul]
      positivity
    · have hq_pos : 0 < q := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hq0)
      have hq_le_d : q ≤ d := by
        change ‖clipThenPrecondGrad τ (gBar ω) - g‖ ≤ ‖gBar ω - g‖
        rw [clipThenPrecondGrad_eq_projClosedBall hτ_pos.le]
        exact TauCeti.norm_projClosedBall_sub_le_norm_sub 0 τ (gBar ω) hg_mem
      have hq_le_tau : q ≤ 3 / 2 * τ := by
        have htri : q ≤ ‖gHat ω‖ + ‖g‖ := norm_sub_le _ _
        have hn : ‖gHat ω‖ ≤ τ := norm_clipThenPrecondGrad_le hτ_pos.le (gBar ω)
        linarith
      have hq_split : q ^ 2 = q ^ (2 - p) * q ^ p := by
        rw [← Real.rpow_add hq_pos, sub_add_cancel, Real.rpow_two]
      have h2p : 0 ≤ 2 - p := sub_nonneg.mpr hp₂
      have hq_2p : q ^ (2 - p) ≤ 10 * τ ^ (2 - p) := by
        have hr1 : q ^ (2 - p) ≤ (3 / 2 * τ) ^ (2 - p) :=
          Real.rpow_le_rpow hq_pos.le hq_le_tau h2p
        rw [Real.mul_rpow (by positivity) hτ_pos.le] at hr1
        have h32 : (3 / 2 : ℝ) ^ (2 - p) ≤ 10 := by
          calc
            (3 / 2 : ℝ) ^ (2 - p) ≤ (3 / 2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
            _ = 3 / 2 := Real.rpow_one _
            _ ≤ 10 := by norm_num
        exact hr1.trans (mul_le_mul_of_nonneg_right h32 (Real.rpow_nonneg hτ_pos.le _))
      have hq_p : q ^ p ≤ d ^ p :=
        Real.rpow_le_rpow hq_pos.le hq_le_d (by positivity)
      calc
        q ^ 2 = q ^ (2 - p) * q ^ p := hq_split
        _ ≤ (10 * τ ^ (2 - p)) * d ^ p :=
          mul_le_mul hq_2p hq_p (Real.rpow_nonneg hq_pos.le p) (by positivity)
        _ = 10 * τ ^ (2 - p) * d ^ p := by ring
  have hvar : ∫ ω, ‖clipUnbiasedErr μ gHat ω‖ ^ 2 ∂μ ≤ 10 * τ ^ (2 - p) * σ ^ p := by
    calc
      ∫ ω, ‖clipUnbiasedErr μ gHat ω‖ ^ 2 ∂μ
        ≤ ∫ ω, ‖gHat ω - g‖ ^ 2 ∂μ := hvar_decomp
      _ ≤ ∫ ω, (10 * τ ^ (2 - p) * ‖gBar ω - g‖ ^ p) ∂μ :=
          integral_mono (integrable_norm_clipThenPrecondGrad_sub_sq hτ_pos.le
            hgBar_int.aestronglyMeasurable g) (hmom_int.const_mul _) hvar_pt
      _ = 10 * τ ^ (2 - p) * ∫ ω, ‖gBar ω - g‖ ^ p ∂μ := integral_const_mul _ _
      _ ≤ 10 * τ ^ (2 - p) * σ ^ p :=
          mul_le_mul_of_nonneg_left hmom_le (by positivity)
  exact ⟨hbias, hbias_sq, hvar⟩

end SmallGradBiasVariance

/-! ### Small-gradient step bound, preconditioner-noise covariance, and worst-case bound -/

section SmallGradStepAnalysis

/-- One-step expected objective upper bound for Clipping-Then-Preconditioning in the
small-gradient regime `‖∇f(x)‖ < τ / 2` with stepsize `0 ≤ η ≤ 1 / (L * M_D)`, isolating the
preconditioner-noise covariance inner product `⟪∇f(x), 𝔼[D ε^u]⟫`. -/
theorem clipThenPrecond_small_grad_step_bound {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    {gBar : Ω → EuclideanSpace ℝ ι} {D : Ω → Matrix ι ι ℝ}
    {L p σ m_D M_D τ η : ℝ}
    (hL : 0 < L) (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hPBCM : IsStepPBCM μ f x gBar p σ)
    (hD : IsStepUniformPrecond μ D m_D M_D)
    (hgrad : ‖gradient f x‖ < τ / 2)
    (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1 / (L * M_D)) :
    ∫ ω, f (clipThenPrecondStep η τ x (D ω) (gBar ω)) ∂μ ≤
      f x -
        1 / 2 * η * (∫ ω, ‖(CFC.sqrt (D ω)).toEuclideanLin (gradient f x)‖ ^ 2 ∂μ) -
        (η - L * η ^ 2 * M_D) *
          ⟪gradient f x,
            ∫ ω, (D ω).toEuclideanLin
              (clipUnbiasedErr μ (fun ω' ↦ clipThenPrecondGrad τ (gBar ω')) ω) ∂μ⟫_ℝ +
        1 / 2 * η * M_D *
          ‖clipBiasErr μ f x (fun ω' ↦ clipThenPrecondGrad τ (gBar ω'))‖ ^ 2 +
        (η ^ 2 * L / 2) * M_D ^ 2 *
          ∫ ω, ‖clipUnbiasedErr μ (fun ω' ↦ clipThenPrecondGrad τ (gBar ω')) ω‖ ^ 2 ∂μ := by
  have hPBCM_iff := isStepPBCM_iff.mp hPBCM
  have hgBar_int : Integrable gBar μ := hPBCM_iff.2.2.2.1
  have hD_iff := isStepUniformPrecond_iff.mp hD
  obtain ⟨hm, hM, _, hD_bds⟩ := hD_iff
  have hτ_pos : 0 < τ := by
    have hnn : 0 ≤ ‖gradient f x‖ := norm_nonneg _
    linarith
  have hc_nonneg : 0 ≤ η - L * η ^ 2 * M_D := by
    have hLM : 0 < L * M_D := mul_pos hL hM
    have hmul : L * M_D * η ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left hη₁ hLM.le
      rwa [mul_one_div_cancel hLM.ne'] at h
    have hfac : η - L * η ^ 2 * M_D = η * (1 - L * M_D * η) := by ring
    rw [hfac]
    exact mul_nonneg hη₀ (sub_nonneg.mpr hmul)
  set g : EuclideanSpace ℝ ι := gradient f x
  set gHat : Ω → EuclideanSpace ℝ ι := fun ω ↦ clipThenPrecondGrad τ (gBar ω)
  set u : Ω → EuclideanSpace ℝ ι := clipUnbiasedErr μ gHat
  set b : EuclideanSpace ℝ ι := clipBiasErr μ f x gHat
  -- Pointwise upper bound on f (clipThenPrecondStep ...)
  have hpt : ∀ ω, f (clipThenPrecondStep η τ x (D ω) (gBar ω)) ≤
      f x - 1 / 2 * η * ‖(CFC.sqrt (D ω)).toEuclideanLin g‖ ^ 2 -
        (η - L * η ^ 2 * M_D) * ⟪g, (D ω).toEuclideanLin (u ω)⟫_ℝ +
        1 / 2 * (η - L * η ^ 2 * M_D) * M_D * ‖b‖ ^ 2 +
        (η ^ 2 * L / 2) * M_D ^ 2 * ‖u ω + b‖ ^ 2 := by
    intro ω
    obtain ⟨hPD, _, _⟩ := posDef_and_eigenvalue_bounds_of_loewner hm (hD_bds ω).1 (hD_bds ω).2
    have hloew := loewner_sqrt_and_norm_bounds hm (hD_bds ω).1 (hD_bds ω).2
    set S := (CFC.sqrt (D ω)).toEuclideanLin
    set e : EuclideanSpace ℝ ι := u ω + b
    have hgHat_eq : gHat ω = g + e := by
      simp only [e, u, b, clipUnbiasedErr_def, clipBiasErr_def]
      abel
    -- Smoothness quadratic upper bound
    have hsm := hsmooth.apply_le_add_inner_add_div_norm_sq x
      (clipThenPrecondStep η τ x (D ω) (gBar ω))
    have hstep_diff : clipThenPrecondStep η τ x (D ω) (gBar ω) - x =
        -(η • (D ω).toEuclideanLin (g + e)) := by
      rw [clipThenPrecondStep_def, sub_sub_cancel_left]
      change -(η • (D ω).toEuclideanLin (gHat ω)) = _
      rw [hgHat_eq]
    rw [hstep_diff, inner_neg_right, inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs] at hsm
    change f (clipThenPrecondStep η τ x (D ω) (gBar ω)) ≤
      f x + -(η * ⟪g, (D ω).toEuclideanLin (g + e)⟫_ℝ) +
        L / 2 * (η ^ 2 * ‖(D ω).toEuclideanLin (g + e)‖ ^ 2) at hsm
    -- Bound ‖D ω (g + e)‖ ^ 2 ≤ M_D * ‖S g‖ ^ 2 + 2 * M_D * ⟪g, D ω e⟫ + M_D ^ 2 * ‖e‖ ^ 2
    have he_inner : ⟪g, (D ω).toEuclideanLin e⟫_ℝ =
        ⟪g, (D ω).toEuclideanLin (u ω)⟫_ℝ + ⟪g, (D ω).toEuclideanLin b⟫_ℝ := by
      have he_eq : (D ω).toEuclideanLin e =
          (D ω).toEuclideanLin (u ω) + (D ω).toEuclideanLin b := map_add _ _ _
      rw [he_eq, inner_add_right]
    have hD_ge_sq : ‖(D ω).toEuclideanLin (g + e)‖ ^ 2 ≤
        M_D * ‖S g‖ ^ 2 +
          2 * M_D * (⟪g, (D ω).toEuclideanLin (u ω)⟫_ℝ + ⟪g, (D ω).toEuclideanLin b⟫_ℝ) +
          M_D ^ 2 * ‖e‖ ^ 2 := by
      have h1 : ‖(D ω).toEuclideanLin (g + e)‖ ≤ Real.sqrt M_D * ‖S (g + e)‖ :=
        (hloew (g + e)).2.2.2.2.1
      have h1_sq : ‖(D ω).toEuclideanLin (g + e)‖ ^ 2 ≤ M_D * ‖S (g + e)‖ ^ 2 := by
        calc
          ‖(D ω).toEuclideanLin (g + e)‖ ^ 2 ≤ (Real.sqrt M_D * ‖S (g + e)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
          _ = Real.sqrt M_D ^ 2 * ‖S (g + e)‖ ^ 2 := mul_pow _ _ 2
          _ = M_D * ‖S (g + e)‖ ^ 2 := by rw [Real.sq_sqrt hM.le]
      have hexp : ‖S (g + e)‖ ^ 2 =
          ‖S g‖ ^ 2 + 2 * ⟪g, (D ω).toEuclideanLin e⟫_ℝ + ‖S e‖ ^ 2 := by
        rw [map_add, norm_add_sq_real, inner_toEuclideanLin_eq_inner_sqrt hPD.posSemidef g e]
      have hSe : ‖S e‖ ^ 2 ≤ M_D * ‖e‖ ^ 2 := (hloew e).2.1
      rw [hexp, he_inner] at h1_sq
      nlinarith
    -- Decompose ⟪g, D ω (g + e)⟫ = ‖S g‖ ^ 2 + ⟪g, D ω (u ω)⟫ + ⟪g, D ω b⟫
    have hinner_ge : ⟪g, (D ω).toEuclideanLin (g + e)⟫_ℝ =
        ‖S g‖ ^ 2 + ⟪g, (D ω).toEuclideanLin (u ω)⟫_ℝ + ⟪g, (D ω).toEuclideanLin b⟫_ℝ := by
      rw [map_add, inner_add_right, inner_toEuclideanLin_eq_norm_sqrt_sq hPD.posSemidef g,
        he_inner]
      ring
    -- Young's inequality on -⟪g, D ω b⟫
    have hyoung_b : -⟪g, (D ω).toEuclideanLin b⟫_ℝ ≤
        1 / 2 * ‖S g‖ ^ 2 + 1 / 2 * M_D * ‖b‖ ^ 2 := by
      rw [inner_toEuclideanLin_eq_inner_sqrt hPD.posSemidef g b]
      have hcs : -⟪S g, S b⟫_ℝ ≤ ‖S g‖ * ‖S b‖ :=
        (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
      have hsq_nonneg : 0 ≤ (‖S g‖ - ‖S b‖) ^ 2 := sq_nonneg _
      have hSb : ‖S b‖ ^ 2 ≤ M_D * ‖b‖ ^ 2 := (hloew b).2.1
      nlinarith
    have hη2L : 0 ≤ L / 2 * η ^ 2 := by positivity
    have hq := mul_le_mul_of_nonneg_left hD_ge_sq hη2L
    have hyb := mul_le_mul_of_nonneg_left hyoung_b hc_nonneg
    rw [hinner_ge] at hsm
    have hcomb_eq :
        (f x + -(η * (‖S g‖ ^ 2 + ⟪g, (D ω).toEuclideanLin (u ω)⟫_ℝ +
            ⟪g, (D ω).toEuclideanLin b⟫_ℝ)) +
          L / 2 * η ^ 2 * (M_D * ‖S g‖ ^ 2 +
            2 * M_D * (⟪g, (D ω).toEuclideanLin (u ω)⟫_ℝ + ⟪g, (D ω).toEuclideanLin b⟫_ℝ) +
            M_D ^ 2 * ‖e‖ ^ 2)) +
          (η - L * η ^ 2 * M_D) * (1 / 2 * ‖S g‖ ^ 2 + 1 / 2 * M_D * ‖b‖ ^ 2) -
          (η - L * η ^ 2 * M_D) * (-⟪g, (D ω).toEuclideanLin b⟫_ℝ) =
        f x - 1 / 2 * η * ‖S g‖ ^ 2 -
          (η - L * η ^ 2 * M_D) * ⟪g, (D ω).toEuclideanLin (u ω)⟫_ℝ +
          1 / 2 * (η - L * η ^ 2 * M_D) * M_D * ‖b‖ ^ 2 +
          (η ^ 2 * L / 2) * M_D ^ 2 * ‖e‖ ^ 2 := by ring
    linarith
  -- Integrate the pointwise inequality
  have hf_int := integrable_step_obj_of_uniformPrecond (η := η) hτ_pos.le hsmooth hD
    hgBar_int.aestronglyMeasurable x
  have hSg_int := integrable_norm_sqrt_const_sq_of_uniformPrecond hD g
  have hgHat_int : Integrable gHat μ :=
    integrable_clipThenPrecondGrad hτ_pos.le hgBar_int.aestronglyMeasurable
  have hu_int : Integrable u μ := by
    have heq : u = fun ω ↦ gHat ω - ∫ ω', gHat ω' ∂μ :=
      funext fun ω ↦ clipUnbiasedErr_def μ gHat ω
    rw [heq]
    exact hgHat_int.sub (integrable_const _)
  have hDu_int : Integrable (fun ω ↦ (D ω).toEuclideanLin (u ω)) μ :=
    integrable_toEuclideanLin_of_uniformPrecond hD hu_int
  have hinner_u_int : Integrable (fun ω ↦ ⟪g, (D ω).toEuclideanLin (u ω)⟫_ℝ) μ :=
    (innerSL ℝ g).integrable_comp hDu_int
  have hub_sq_int : Integrable (fun ω ↦ ‖u ω + b‖ ^ 2) μ := by
    have heq : (fun ω ↦ ‖u ω + b‖ ^ 2) = fun ω ↦ ‖gHat ω - g‖ ^ 2 := by
      ext ω
      simp only [u, b, g, clipUnbiasedErr_def, clipBiasErr_def, sub_add_sub_cancel]
    rw [heq]
    exact integrable_norm_clipThenPrecondGrad_sub_sq hτ_pos.le hgBar_int.aestronglyMeasurable g
  have hi1 : Integrable (fun ω ↦ f x - 1 / 2 * η * ‖(CFC.sqrt (D ω)).toEuclideanLin g‖ ^ 2) μ :=
    (integrable_const (f x)).sub (hSg_int.const_mul _)
  have hi2 : Integrable
      (fun ω ↦ (η - L * η ^ 2 * M_D) * ⟪g, (D ω).toEuclideanLin (u ω)⟫_ℝ) μ :=
    hinner_u_int.const_mul _
  have hi3 : Integrable (fun _ : Ω ↦ 1 / 2 * (η - L * η ^ 2 * M_D) * M_D * ‖b‖ ^ 2) μ :=
    integrable_const _
  have hi4 : Integrable (fun ω ↦ (η ^ 2 * L / 2) * M_D ^ 2 * ‖u ω + b‖ ^ 2) μ :=
    hub_sq_int.const_mul _
  have hi12 : Integrable
      (fun ω ↦ (f x - 1 / 2 * η * ‖(CFC.sqrt (D ω)).toEuclideanLin g‖ ^ 2) -
        (η - L * η ^ 2 * M_D) * ⟪g, (D ω).toEuclideanLin (u ω)⟫_ℝ) μ := hi1.sub hi2
  have hi123 : Integrable
      (fun ω ↦ ((f x - 1 / 2 * η * ‖(CFC.sqrt (D ω)).toEuclideanLin g‖ ^ 2) -
        (η - L * η ^ 2 * M_D) * ⟪g, (D ω).toEuclideanLin (u ω)⟫_ℝ) +
        1 / 2 * (η - L * η ^ 2 * M_D) * M_D * ‖b‖ ^ 2) μ := hi12.add hi3
  have hint_le :
      ∫ ω, f (clipThenPrecondStep η τ x (D ω) (gBar ω)) ∂μ ≤
        ∫ ω, (((f x - 1 / 2 * η * ‖(CFC.sqrt (D ω)).toEuclideanLin g‖ ^ 2) -
          (η - L * η ^ 2 * M_D) * ⟪g, (D ω).toEuclideanLin (u ω)⟫_ℝ) +
          1 / 2 * (η - L * η ^ 2 * M_D) * M_D * ‖b‖ ^ 2) +
          (η ^ 2 * L / 2) * M_D ^ 2 * ‖u ω + b‖ ^ 2 ∂μ :=
    integral_mono hf_int (hi123.add hi4) hpt
  rw [integral_add hi123 hi4, integral_add hi12 hi3,
    integral_sub hi1 hi2, integral_sub (integrable_const _) (hSg_int.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_inner hDu_int g, integral_const, probReal_univ, one_smul,
    integral_const_mul] at hint_le
  have hvar_id := integral_norm_clipUnbiasedErr_add_sq hτ_pos.le
    hgBar_int.aestronglyMeasurable b
  change ∫ ω, ‖u ω + b‖ ^ 2 ∂μ = (∫ ω, ‖u ω‖ ^ 2 ∂μ) + ‖b‖ ^ 2 at hvar_id
  rw [hvar_id] at hint_le
  have hdrop : 0 ≤ 1 / 2 * L * η ^ 2 * M_D ^ 2 * ‖b‖ ^ 2 := by positivity
  linarith

open scoped Matrix.Norms.L2Operator in
/-- Covariance identity `𝔼[D ε^u] = 𝔼[D gHat] - 𝔼[D] 𝔼[gHat]` between a uniformly bounded
stochastic preconditioner `D` and the zero-mean clipped-gradient fluctuation
`ε^u = clipUnbiasedErr μ gHat`. -/
theorem clip_precond_covariance_eq {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : Ω → Matrix ι ι ℝ} {gHat : Ω → EuclideanSpace ℝ ι} {m_D M_D : ℝ}
    (hD : IsStepUniformPrecond μ D m_D M_D) (hgHat : Integrable gHat μ) :
    ∫ ω, (D ω).toEuclideanLin (clipUnbiasedErr μ gHat ω) ∂μ =
      (∫ ω, (D ω).toEuclideanLin (gHat ω) ∂μ) -
        (∫ ω, D ω ∂μ).toEuclideanLin (∫ ω, gHat ω ∂μ) := by
  set m : EuclideanSpace ℝ ι := ∫ ω, gHat ω ∂μ
  have hDgHat_int : Integrable (fun ω ↦ (D ω).toEuclideanLin (gHat ω)) μ :=
    integrable_toEuclideanLin_of_uniformPrecond hD hgHat
  have hDm_int : Integrable (fun ω ↦ (D ω).toEuclideanLin m) μ :=
    integrable_toEuclideanLin_of_uniformPrecond hD (integrable_const m)
  have hD_int : Integrable D μ := integrable_matrix_of_uniformPrecond hD
  let evalAtM : Matrix ι ι ℝ →ₗ[ℝ] EuclideanSpace ℝ ι :=
    { toFun := fun A ↦ A.toEuclideanLin m
      map_add' := fun A B ↦ by simp [Matrix.toEuclideanLin]
      map_smul' := fun c A ↦ by simp [Matrix.toEuclideanLin] }
  have heval_comm : ∫ ω, (D ω).toEuclideanLin m ∂μ = (∫ ω, D ω ∂μ).toEuclideanLin m :=
    (evalAtM.toContinuousLinearMap).integral_comp_comm hD_int
  have hsub : (fun ω ↦ (D ω).toEuclideanLin (clipUnbiasedErr μ gHat ω)) =
      fun ω ↦ (D ω).toEuclideanLin (gHat ω) - (D ω).toEuclideanLin m := by
    ext ω
    rw [clipUnbiasedErr_def, map_sub]
  rw [hsub, integral_sub hDgHat_int hDm_int, heval_comm]

/-- Rescaled Young's inequality bound on the preconditioner-noise covariance error term
`-(η - L η^2 M_D) ⟪∇f(x), 𝔼[D u]⟫` for stepsizes `0 ≤ η ≤ 1 / (L * M_D)`. -/
theorem clip_precond_covariance_young_le {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    {D : Ω → Matrix ι ι ℝ} {u : Ω → EuclideanSpace ℝ ι} {L m_D M_D η : ℝ}
    (hL : 0 < L) (hD : IsStepUniformPrecond μ D m_D M_D)
    (hu_meas : AEStronglyMeasurable u μ) (hu_sq : Integrable (fun ω ↦ ‖u ω‖ ^ 2) μ)
    (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1 / (L * M_D)) :
    -(η - L * η ^ 2 * M_D) * ⟪gradient f x, ∫ ω, (D ω).toEuclideanLin (u ω) ∂μ⟫_ℝ ≤
      1 / 4 * (η - L * η ^ 2 * M_D) *
        (∫ ω, ‖(CFC.sqrt (D ω)).toEuclideanLin (gradient f x)‖ ^ 2 ∂μ) +
      (η - L * η ^ 2 * M_D) * M_D * ∫ ω, ‖u ω‖ ^ 2 ∂μ := by
  have hD_iff := isStepUniformPrecond_iff.mp hD
  obtain ⟨hm, hM, _, hD_bds⟩ := hD_iff
  have hc_nonneg : 0 ≤ η - L * η ^ 2 * M_D := by
    have hLM : 0 < L * M_D := mul_pos hL hM
    have hmul : L * M_D * η ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left hη₁ hLM.le
      rwa [mul_one_div_cancel hLM.ne'] at h
    have hfac : η - L * η ^ 2 * M_D = η * (1 - L * M_D * η) := by ring
    rw [hfac]
    exact mul_nonneg hη₀ (sub_nonneg.mpr hmul)
  have hu_int : Integrable u μ := by
    refine (hu_sq.add (integrable_const (1 : ℝ))).mono' hu_meas (.of_forall fun ω ↦ ?_)
    dsimp only [Pi.add_apply]
    have hsq : 0 ≤ (‖u ω‖ - 1) ^ 2 := sq_nonneg _
    nlinarith [norm_nonneg (u ω)]
  have hDu_int : Integrable (fun ω ↦ (D ω).toEuclideanLin (u ω)) μ :=
    integrable_toEuclideanLin_of_uniformPrecond hD hu_int
  set g : EuclideanSpace ℝ ι := gradient f x
  have hinner_int : Integrable (fun ω ↦ -⟪g, (D ω).toEuclideanLin (u ω)⟫_ℝ) μ :=
    ((innerSL ℝ g).integrable_comp hDu_int).neg
  have hSg_int := integrable_norm_sqrt_const_sq_of_uniformPrecond hD g
  have hpt : ∀ ω, -⟪g, (D ω).toEuclideanLin (u ω)⟫_ℝ ≤
      1 / 4 * ‖(CFC.sqrt (D ω)).toEuclideanLin g‖ ^ 2 + M_D * ‖u ω‖ ^ 2 := by
    intro ω
    obtain ⟨hPD, _, _⟩ := posDef_and_eigenvalue_bounds_of_loewner hm (hD_bds ω).1 (hD_bds ω).2
    have hloew := loewner_sqrt_and_norm_bounds hm (hD_bds ω).1 (hD_bds ω).2 (u ω)
    rw [inner_toEuclideanLin_eq_inner_sqrt hPD.posSemidef g (u ω)]
    have hcs : -⟪(CFC.sqrt (D ω)).toEuclideanLin g, (CFC.sqrt (D ω)).toEuclideanLin (u ω)⟫_ℝ ≤
        ‖(CFC.sqrt (D ω)).toEuclideanLin g‖ * ‖(CFC.sqrt (D ω)).toEuclideanLin (u ω)‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have hsq : 0 ≤ (1 / 2 * ‖(CFC.sqrt (D ω)).toEuclideanLin g‖ -
        ‖(CFC.sqrt (D ω)).toEuclideanLin (u ω)‖) ^ 2 := sq_nonneg _
    nlinarith [hloew.2.1]
  have hS_int : Integrable (fun ω ↦ 1 / 4 * ‖(CFC.sqrt (D ω)).toEuclideanLin g‖ ^ 2) μ :=
    hSg_int.const_mul (1 / 4)
  have huM_int : Integrable (fun ω ↦ M_D * ‖u ω‖ ^ 2) μ := hu_sq.const_mul M_D
  have hrhs_int : Integrable
      (fun ω ↦ 1 / 4 * ‖(CFC.sqrt (D ω)).toEuclideanLin g‖ ^ 2 + M_D * ‖u ω‖ ^ 2) μ :=
    hS_int.add huM_int
  have hint_le := integral_mono hinner_int hrhs_int hpt
  rw [integral_neg, integral_inner hDu_int g, integral_add hS_int huM_int,
    integral_const_mul, integral_const_mul] at hint_le
  have hmul := mul_le_mul_of_nonneg_left hint_le hc_nonneg
  calc
    -(η - L * η ^ 2 * M_D) * ⟪g, ∫ ω, (D ω).toEuclideanLin (u ω) ∂μ⟫_ℝ
      = (η - L * η ^ 2 * M_D) * -⟪g, ∫ ω, (D ω).toEuclideanLin (u ω) ∂μ⟫_ℝ := by ring
    _ ≤ (η - L * η ^ 2 * M_D) *
          (1 / 4 * ∫ ω, ‖(CFC.sqrt (D ω)).toEuclideanLin g‖ ^ 2 ∂μ +
            M_D * ∫ ω, ‖u ω‖ ^ 2 ∂μ) := hmul
    _ = 1 / 4 * (η - L * η ^ 2 * M_D) *
          (∫ ω, ‖(CFC.sqrt (D ω)).toEuclideanLin g‖ ^ 2 ∂μ) +
          (η - L * η ^ 2 * M_D) * M_D * ∫ ω, ‖u ω‖ ^ 2 ∂μ := by ring

/-- Intermediate small-gradient expected step bound after eliminating the covariance cross term
via rescaled Young's inequality, exhibiting the `η M_D 𝔼[‖ε^u‖^2]` variance penalty. -/
theorem clipThenPrecond_small_grad_intermediate_bound {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    {gBar : Ω → EuclideanSpace ℝ ι} {D : Ω → Matrix ι ι ℝ}
    {L p σ m_D M_D τ η : ℝ}
    (hL : 0 < L) (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hPBCM : IsStepPBCM μ f x gBar p σ)
    (hD : IsStepUniformPrecond μ D m_D M_D)
    (hgrad : ‖gradient f x‖ < τ / 2)
    (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1 / (L * M_D)) :
    ∫ ω, f (clipThenPrecondStep η τ x (D ω) (gBar ω)) ∂μ ≤
      f x -
        1 / 4 * η * (∫ ω, ‖(CFC.sqrt (D ω)).toEuclideanLin (gradient f x)‖ ^ 2 ∂μ) +
        η * M_D *
          (∫ ω, ‖clipUnbiasedErr μ (fun ω' ↦ clipThenPrecondGrad τ (gBar ω')) ω‖ ^ 2 ∂μ) +
        1 / 2 * η * M_D *
          ‖clipBiasErr μ f x (fun ω' ↦ clipThenPrecondGrad τ (gBar ω'))‖ ^ 2 := by
  have hstep := clipThenPrecond_small_grad_step_bound hL hsmooth hPBCM hD hgrad hη₀ hη₁
  have hgBar_int : Integrable gBar μ := (isStepPBCM_iff.mp hPBCM).2.2.2.1
  have hM : 0 < M_D := (isStepUniformPrecond_iff.mp hD).2.1
  have hτ_pos : 0 < τ := by
    have hnn : 0 ≤ ‖gradient f x‖ := norm_nonneg _
    linarith
  set gHat : Ω → EuclideanSpace ℝ ι := fun ω ↦ clipThenPrecondGrad τ (gBar ω)
  have hgHat_meas := aestronglyMeasurable_clipThenPrecondGrad hτ_pos.le
    hgBar_int.aestronglyMeasurable
  have hu_meas : AEStronglyMeasurable (clipUnbiasedErr μ gHat) μ := by
    have heq : clipUnbiasedErr μ gHat = fun ω ↦ gHat ω - ∫ ω', gHat ω' ∂μ :=
      funext fun ω ↦ clipUnbiasedErr_def μ gHat ω
    rw [heq]
    exact hgHat_meas.sub aestronglyMeasurable_const
  have hu_sq : Integrable (fun ω ↦ ‖clipUnbiasedErr μ gHat ω‖ ^ 2) μ := by
    have heq : (fun ω ↦ ‖clipUnbiasedErr μ gHat ω‖ ^ 2) =
        fun ω ↦ ‖gHat ω - ∫ ω', gHat ω' ∂μ‖ ^ 2 :=
      funext fun ω ↦ by rw [clipUnbiasedErr_def]
    rw [heq]
    exact integrable_norm_clipThenPrecondGrad_sub_sq hτ_pos.le hgBar_int.aestronglyMeasurable _
  have hyoung := clip_precond_covariance_young_le (f := f) (x := x) hL hD hu_meas hu_sq hη₀ hη₁
  have hA_nonneg : 0 ≤ ∫ ω, ‖(CFC.sqrt (D ω)).toEuclideanLin (gradient f x)‖ ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hV_nonneg : 0 ≤ ∫ ω, ‖clipUnbiasedErr μ gHat ω‖ ^ 2 ∂μ :=
    integral_nonneg fun _ ↦ sq_nonneg _
  have hdrop1 : 0 ≤ 1 / 4 * L * η ^ 2 * M_D *
      ∫ ω, ‖(CFC.sqrt (D ω)).toEuclideanLin (gradient f x)‖ ^ 2 ∂μ := by positivity
  have hdrop2 : 0 ≤ 1 / 2 * L * η ^ 2 * M_D ^ 2 *
      ∫ ω, ‖clipUnbiasedErr μ gHat ω‖ ^ 2 ∂μ := by positivity
  linarith

/-- Worst-case one-step expected objective upper bound for Clipping-Then-Preconditioning in the
small-gradient regime `‖∇f(x)‖ < τ / 2` with `0 ≤ η ≤ 1 / (L * M_D)`. -/
theorem clipThenPrecond_small_grad_worst_case_bound {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    {gBar : Ω → EuclideanSpace ℝ ι} {D : Ω → Matrix ι ι ℝ}
    {L p σ m_D M_D τ η : ℝ}
    (hL : 0 < L) (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hPBCM : IsStepPBCM μ f x gBar p σ)
    (hD : IsStepUniformPrecond μ D m_D M_D)
    (hgrad : ‖gradient f x‖ < τ / 2)
    (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1 / (L * M_D)) :
    ∫ ω, f (clipThenPrecondStep η τ x (D ω) (gBar ω)) ∂μ ≤
      f x - 1 / 4 * η * m_D * ‖gradient f x‖ ^ 2 +
        10 * η * M_D * τ ^ (2 - p) * σ ^ p +
        2 * η * M_D * σ ^ (2 * p) * τ ^ (-2 * p + 2) := by
  have hinter := clipThenPrecond_small_grad_intermediate_bound hL hsmooth hPBCM hD hgrad hη₀ hη₁
  obtain ⟨_, hbias_sq, hvar⟩ := clipThenPrecond_bias_and_variance_le hPBCM hgrad
  have hD_iff := isStepUniformPrecond_iff.mp hD
  obtain ⟨hm, hM, _, hD_bds⟩ := hD_iff
  have hSg_int := integrable_norm_sqrt_const_sq_of_uniformPrecond hD (gradient f x)
  have hlo : m_D * ‖gradient f x‖ ^ 2 ≤
      ∫ ω, ‖(CFC.sqrt (D ω)).toEuclideanLin (gradient f x)‖ ^ 2 ∂μ := by
    have hpt : ∀ ω, m_D * ‖gradient f x‖ ^ 2 ≤
        ‖(CFC.sqrt (D ω)).toEuclideanLin (gradient f x)‖ ^ 2 := fun ω ↦
      (loewner_sqrt_and_norm_bounds hm (hD_bds ω).1 (hD_bds ω).2 (gradient f x)).1
    have hint := integral_mono (integrable_const _) hSg_int hpt
    rwa [integral_const, probReal_univ, one_smul] at hint
  have h1 : 1 / 4 * η * (m_D * ‖gradient f x‖ ^ 2) ≤
      1 / 4 * η * ∫ ω, ‖(CFC.sqrt (D ω)).toEuclideanLin (gradient f x)‖ ^ 2 ∂μ :=
    mul_le_mul_of_nonneg_left hlo (by positivity)
  have h2 : η * M_D *
      (∫ ω, ‖clipUnbiasedErr μ (fun ω' ↦ clipThenPrecondGrad τ (gBar ω')) ω‖ ^ 2 ∂μ) ≤
      η * M_D * (10 * τ ^ (2 - p) * σ ^ p) :=
    mul_le_mul_of_nonneg_left hvar (by positivity)
  have h3 : 1 / 2 * η * M_D *
      ‖clipBiasErr μ f x (fun ω' ↦ clipThenPrecondGrad τ (gBar ω'))‖ ^ 2 ≤
      1 / 2 * η * M_D * (4 * σ ^ (2 * p) * τ ^ (-2 * p + 2)) :=
    mul_le_mul_of_nonneg_left hbias_sq (by positivity)
  linarith

/-- For heavy-tailed exponent `p < 2`, positive noise scale `0 < σ`, and polynomial clipping
threshold `τ_T = c * T^a` (`0 < c`, `0 < a`), the variance error factor `τ_T^(2 - p) * σ^p`
diverges to `+∞` as `T → ∞`. -/
theorem tendsto_clip_error_atTop {p σ c a : ℝ}
    (hp : p < 2) (hσ : 0 < σ) (hc : 0 < c) (ha : 0 < a) :
    Tendsto (fun T : ℕ ↦ (c * (T : ℝ) ^ a) ^ (2 - p) * σ ^ p) atTop atTop := by
  have h1 : Tendsto (fun T : ℕ ↦ (T : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  have h2 : Tendsto (fun T : ℕ ↦ c * (T : ℝ) ^ a) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc h1
  have h3 : Tendsto (fun T : ℕ ↦ (c * (T : ℝ) ^ a) ^ (2 - p)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hp)).comp h2
  exact Filter.Tendsto.atTop_mul_const (Real.rpow_pos_of_pos hσ p) h3

end SmallGradStepAnalysis

/-! ### Large-gradient expected descent -/

section LargeGradDescent

private lemma l1_norm_err_le_of_stepPBCM {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    {gBar : Ω → EuclideanSpace ℝ ι} {p σ : ℝ}
    (hPBCM : IsStepPBCM μ f x gBar p σ) :
    ∫ ω, ‖gBar ω - gradient f x‖ ∂μ ≤ σ := by
  rw [isStepPBCM_iff] at hPBCM
  obtain ⟨hp₁, _, hσ, hgBar_int, hmom_int, _, hmom_le⟩ := hPBCM
  have hp_pos : 0 < p := zero_lt_one.trans hp₁
  have hnorm_int : Integrable (fun ω ↦ ‖gBar ω - gradient f x‖) μ :=
    (hgBar_int.sub (integrable_const _)).norm
  have hcont : ContinuousOn (fun u : ℝ ↦ u ^ p) (Set.Ici 0) :=
    continuousOn_id.rpow_const fun _ _ ↦ Or.inr hp_pos.le
  have hjensen := (convexOn_rpow hp₁.le).map_integral_le hcont isClosed_Ici
    (.of_forall fun ω ↦ norm_nonneg _) hnorm_int hmom_int
  have hle_p : (∫ ω, ‖gBar ω - gradient f x‖ ∂μ) ^ p ≤ σ ^ p := hjensen.trans hmom_le
  have hint_nn : 0 ≤ ∫ ω, ‖gBar ω - gradient f x‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
  have hrpow := Real.rpow_le_rpow (Real.rpow_nonneg hint_nn p) hle_p (one_div_nonneg.mpr hp_pos.le)
  rwa [← Real.rpow_mul hint_nn, ← Real.rpow_mul hσ, mul_one_div_cancel hp_pos.ne',
    Real.rpow_one, Real.rpow_one] at hrpow

private lemma threshold_err1_le {m_D M_D p σ τ : ℝ}
    (hm : 0 < m_D) (hM : 0 < M_D) (hp₁ : 1 < p) (hσ : 0 ≤ σ) (hτ_pos : 0 < τ)
    (hτ1 : 4 * (3 : ℝ) ^ (1 / p) * σ * (M_D / m_D) ^ ((p + 1) / (2 * p)) ≤ τ) :
    Real.sqrt M_D * (Real.sqrt m_D * τ / 4) ^ (1 - p) * M_D ^ (p / 2) * σ ^ p ≤
      τ * m_D / 12 := by
  have hp_pos : 0 < p := zero_lt_one.trans hp₁
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · rw [Real.zero_rpow hp_pos.ne', mul_zero]
    positivity
  · set a : ℝ := Real.sqrt m_D * τ / 4
    have ha_pos : 0 < a := by positivity
    have hlhs_nn : 0 ≤ 4 * (3 : ℝ) ^ (1 / p) * σ * (M_D / m_D) ^ ((p + 1) / (2 * p)) := by
      positivity
    have hp_pow := Real.rpow_le_rpow hlhs_nn hτ1 hp_pos.le
    have h3p : ((3 : ℝ) ^ (1 / p)) ^ p = 3 := by
      rw [← Real.rpow_mul (by norm_num), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    have hratio_p : ((M_D / m_D) ^ ((p + 1) / (2 * p))) ^ p =
        M_D ^ ((p + 1) / 2) / m_D ^ ((p + 1) / 2) := by
      rw [← Real.rpow_mul (by positivity),
        show (p + 1) / (2 * p) * p = (p + 1) / 2 by field_simp [hp_pos.ne'],
        Real.div_rpow hM.le hm.le]
    have hexpand : (4 * (3 : ℝ) ^ (1 / p) * σ * (M_D / m_D) ^ ((p + 1) / (2 * p))) ^ p =
        3 * (4 : ℝ) ^ p * σ ^ p * (M_D ^ ((p + 1) / 2) / m_D ^ ((p + 1) / 2)) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        Real.mul_rpow (by positivity) hσ_pos.le,
        Real.mul_rpow (by positivity) (by positivity), h3p, hratio_p]
      ring
    rw [hexpand] at hp_pow
    have hmul_m : 3 * (4 : ℝ) ^ p * σ ^ p * M_D ^ ((p + 1) / 2) ≤
        τ ^ p * m_D ^ ((p + 1) / 2) := by
      have hm_pow_pos : 0 < m_D ^ ((p + 1) / 2) := Real.rpow_pos_of_pos hm _
      have h := mul_le_mul_of_nonneg_right hp_pow hm_pow_pos.le
      rwa [mul_assoc, div_mul_cancel₀ _ hm_pow_pos.ne'] at h
    have hM_comb : Real.sqrt M_D * M_D ^ (p / 2) = M_D ^ ((p + 1) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_add hM]
      congr 1
      ring
    have hrhs_eq : τ ^ p * m_D ^ ((p + 1) / 2) =
        (τ * m_D / 12) * (3 * (4 : ℝ) ^ p * a ^ (p - 1)) := by
      have ha_pow : a ^ (p - 1) =
          m_D ^ ((p - 1) / 2) * τ ^ (p - 1) / (4 : ℝ) ^ (p - 1) := by
        have hp_sub : 0 ≤ p - 1 := sub_nonneg.mpr hp₁.le
        simp only [a]
        rw [Real.div_rpow (by positivity) (by positivity),
          Real.mul_rpow (Real.sqrt_nonneg _) hτ_pos.le, Real.sqrt_eq_rpow,
          ← Real.rpow_mul hm.le, show 1 / 2 * (p - 1) = (p - 1) / 2 by ring]
      have h4_eq : (4 : ℝ) ^ p = 4 * (4 : ℝ) ^ (p - 1) := by
        conv_lhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add (by norm_num), Real.rpow_one]
      have hτ_eq : τ ^ p = τ * τ ^ (p - 1) := by
        conv_lhs => rw [show p = 1 + (p - 1) by ring, Real.rpow_add hτ_pos, Real.rpow_one]
      have hm_eq : m_D ^ ((p + 1) / 2) = m_D * m_D ^ ((p - 1) / 2) := by
        conv_lhs => rw [show (p + 1) / 2 = 1 + (p - 1) / 2 by ring, Real.rpow_add hm, Real.rpow_one]
      have h4_ne : (4 : ℝ) ^ (p - 1) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
      rw [ha_pow, h4_eq, hτ_eq, hm_eq]
      field_simp [h4_ne]
      ring
    rw [← hM_comb, hrhs_eq] at hmul_m
    have hfac_pos : 0 < 3 * (4 : ℝ) ^ p * a ^ (p - 1) := by positivity
    have ha_inv : a ^ (1 - p) = (a ^ (p - 1))⁻¹ := by
      rw [show 1 - p = -(p - 1) by ring, Real.rpow_neg ha_pos.le]
    have h34_pos : 0 < 3 * (4 : ℝ) ^ p := by positivity
    calc
      Real.sqrt M_D * a ^ (1 - p) * M_D ^ (p / 2) * σ ^ p
        = (3 * (4 : ℝ) ^ p * σ ^ p * (Real.sqrt M_D * M_D ^ (p / 2))) /
            (3 * (4 : ℝ) ^ p * a ^ (p - 1)) := by
          rw [ha_inv]
          field_simp [h34_pos.ne', (Real.rpow_pos_of_pos ha_pos (p - 1)).ne']
      _ ≤ τ * m_D / 12 := (div_le_iff₀ hfac_pos).mpr hmul_m

/-- Expected one-step objective descent for Clipping-Then-Preconditioning in the large-gradient
regime `‖∇f(x)‖ ≥ τ / 2` whenever `clipThenPrecondThreshold m_D M_D p σ ≤ τ` and
`0 ≤ η ≤ m_D / (24 * L * M_D ^ 2)`. -/
theorem clipThenPrecond_large_grad_descent_of_threshold_le {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    {gBar : Ω → EuclideanSpace ℝ ι} {D : Ω → Matrix ι ι ℝ}
    {L p σ m_D M_D τ η : ℝ}
    (hL : 0 < L) (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hPBCM : IsStepPBCM μ f x gBar p σ)
    (hD : IsStepUniformPrecond μ D m_D M_D)
    (hτ : clipThenPrecondThreshold m_D M_D p σ ≤ τ)
    (hgrad : τ / 2 ≤ ‖gradient f x‖)
    (hη₀ : 0 ≤ η) (hη₁ : η ≤ m_D / (24 * L * M_D ^ 2)) :
    ∫ ω, f (clipThenPrecondStep η τ x (D ω) (gBar ω)) ∂μ ≤
      f x - 1 / 12 * η * m_D * ‖gradient f x‖ := by
  have hPBCM_iff := isStepPBCM_iff.mp hPBCM
  obtain ⟨hp₁, _, hσ, hgBar_int, hmom_int, _, hmom_le⟩ := hPBCM_iff
  have hD_iff := isStepUniformPrecond_iff.mp hD
  obtain ⟨hm, hM, hD_meas, hD_bds⟩ := hD_iff
  rw [clipThenPrecondThreshold_def] at hτ
  have hτ_ge2 : 2 ≤ τ := le_trans (le_max_left _ _) hτ
  have hτ_pos : 0 < τ := by linarith
  have hτ1 : 4 * (3 : ℝ) ^ (1 / p) * σ * (M_D / m_D) ^ ((p + 1) / (2 * p)) ≤ τ :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hτ
  have hτ2 : 64 * σ * (M_D / m_D) ≤ τ :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hτ
  set g : EuclideanSpace ℝ ι := gradient f x
  have hg_pos : 0 < ‖g‖ := by linarith
  set a : ℝ := Real.sqrt m_D * τ / 4
  have ha_pos : 0 < a := by positivity
  have hΩ : Nonempty Ω := nonempty_of_isProbabilityMeasure μ
  obtain ⟨ω₀⟩ := hΩ
  obtain ⟨_, hmM, _⟩ := posDef_and_eigenvalue_bounds_of_loewner hm (hD_bds ω₀).1 (hD_bds ω₀).2
  -- Pointwise lower bound on ⟪g, (D ω).toEuclideanLin (clipThenPrecondGrad τ (gBar ω))⟫
  set c₁ : ℝ := Real.sqrt M_D * ‖g‖ * a ^ (1 - p) * M_D ^ (p / 2)
  set c₂ : ℝ := 2 * τ * (Real.sqrt m_D / 3 + Real.sqrt M_D) * Real.sqrt M_D
  have hinner_pt : ∀ ω,
      (τ * m_D / 4) * ‖g‖ - c₁ * ‖gBar ω - g‖ ^ p - c₂ * ‖gBar ω - g‖ ≤
        ⟪g, (D ω).toEuclideanLin (clipThenPrecondGrad τ (gBar ω))⟫_ℝ := by
    intro ω
    obtain ⟨hPD, _, _⟩ := posDef_and_eigenvalue_bounds_of_loewner hm (hD_bds ω).1 (hD_bds ω).2
    have hloew := loewner_sqrt_and_norm_bounds hm (hD_bds ω).1 (hD_bds ω).2
    set S := (CFC.sqrt (D ω)).toEuclideanLin
    set δ : EuclideanSpace ℝ ι := gBar ω - g
    have hE1_nn : 0 ≤ c₁ * ‖δ‖ ^ p := by positivity
    have hE2_nn : 0 ≤ c₂ * ‖δ‖ := by positivity
    have hSg_lo : Real.sqrt m_D * ‖g‖ ≤ ‖S g‖ := (hloew g).2.2.1
    have hSg_hi : ‖S g‖ ≤ Real.sqrt M_D * ‖g‖ := (hloew g).2.2.2.1
    have hSδ_hi : ‖S δ‖ ≤ Real.sqrt M_D * ‖δ‖ := (hloew δ).2.2.2.1
    have hSg_sq_lo : (τ * m_D / 2) * ‖g‖ ≤ ‖S g‖ ^ 2 := by
      have h1 : m_D * ‖g‖ ^ 2 ≤ ‖S g‖ ^ 2 := (hloew g).1
      have h2 : (τ * m_D / 2) * ‖g‖ ≤ m_D * ‖g‖ ^ 2 := by
        have h := mul_le_mul_of_nonneg_right hgrad (mul_nonneg hm.le (norm_nonneg g))
        linarith
      exact h2.trans h1
    have h2a_le_Sg : 2 * a ≤ ‖S g‖ := by
      have h : Real.sqrt m_D * (τ / 2) ≤ Real.sqrt m_D * ‖g‖ :=
        mul_le_mul_of_nonneg_left hgrad (Real.sqrt_nonneg _)
      calc
        2 * a = Real.sqrt m_D * (τ / 2) := by simp only [a]; ring
        _ ≤ Real.sqrt m_D * ‖g‖ := h
        _ ≤ ‖S g‖ := hSg_lo
    by_cases hle : ‖gBar ω‖ ≤ τ
    · -- Unclipped branch: clipThenPrecondGrad τ (gBar ω) = gBar ω
      have hclip_eq : clipThenPrecondGrad τ (gBar ω) = gBar ω := by
        rw [clipThenPrecondGrad_eq_projClosedBall hτ_pos.le]
        exact TauCeti.projClosedBall_of_norm_sub_le (by simpa only [sub_zero] using hle)
      rw [hclip_eq]
      have hinner_decomp : ⟪g, (D ω).toEuclideanLin (gBar ω)⟫_ℝ ≥ ‖S g‖ ^ 2 - ‖S g‖ * ‖S δ‖ := by
        have hgBar_split : gBar ω = g + δ := by simp only [δ, add_sub_cancel]
        rw [hgBar_split, map_add, inner_add_right,
          inner_toEuclideanLin_eq_norm_sqrt_sq hPD.posSemidef g,
          inner_toEuclideanLin_eq_inner_sqrt hPD.posSemidef g δ]
        have hcs : -‖S g‖ * ‖S δ‖ ≤ ⟪S g, S δ⟫_ℝ := by
          have h := abs_real_inner_le_norm (S g) (S δ)
          linarith [neg_abs_le ⟪S g, S δ⟫_ℝ]
        linarith
      by_cases hSδ_le : ‖S δ‖ ≤ a
      · have hprod : ‖S g‖ * ‖S δ‖ ≤ 1 / 2 * ‖S g‖ ^ 2 := by
          have hhalf : ‖S δ‖ ≤ 1 / 2 * ‖S g‖ := by linarith
          have hm1 := mul_le_mul_of_nonneg_left hhalf (norm_nonneg (S g))
          linarith
        linarith
      · push Not at hSδ_le
        have hSδ_pos : 0 < ‖S δ‖ := ha_pos.trans hSδ_le
        have hp_pos : 0 < p := zero_lt_one.trans hp₁
        have hSδ_bound : Real.sqrt M_D * ‖g‖ * ‖S δ‖ ≤ c₁ * ‖δ‖ ^ p := by
          have hsplit : ‖S δ‖ = ‖S δ‖ ^ (1 - p) * ‖S δ‖ ^ p := by
            rw [← Real.rpow_add hSδ_pos, sub_add_cancel, Real.rpow_one]
          have hr1 : ‖S δ‖ ^ (1 - p) ≤ a ^ (1 - p) := by
            have hp_sub : 0 ≤ p - 1 := sub_nonneg.mpr hp₁.le
            have hpow := Real.rpow_le_rpow ha_pos.le hSδ_le.le hp_sub
            have hinv := inv_anti₀ (Real.rpow_pos_of_pos ha_pos (p - 1)) hpow
            rwa [← Real.rpow_neg hSδ_pos.le, ← Real.rpow_neg ha_pos.le,
              show -(p - 1) = 1 - p by ring] at hinv
          have hr2 : ‖S δ‖ ^ p ≤ M_D ^ (p / 2) * ‖δ‖ ^ p := by
            have hpow := Real.rpow_le_rpow (norm_nonneg _) hSδ_hi hp_pos.le
            rw [Real.mul_rpow (Real.sqrt_nonneg _) (norm_nonneg _), Real.sqrt_eq_rpow,
              ← Real.rpow_mul hM.le, show 1 / 2 * p = p / 2 by ring] at hpow
            exact hpow
          have hcomb : ‖S δ‖ ≤ a ^ (1 - p) * (M_D ^ (p / 2) * ‖δ‖ ^ p) := by
            rw [hsplit]
            exact mul_le_mul hr1 hr2 (Real.rpow_nonneg hSδ_pos.le p) (by positivity)
          have hmul := mul_le_mul_of_nonneg_left hcomb
            (mul_nonneg (Real.sqrt_nonneg M_D) (norm_nonneg g))
          calc
            Real.sqrt M_D * ‖g‖ * ‖S δ‖
              ≤ Real.sqrt M_D * ‖g‖ * (a ^ (1 - p) * (M_D ^ (p / 2) * ‖δ‖ ^ p)) := hmul
            _ = c₁ * ‖δ‖ ^ p := by simp only [c₁]; ring
        have hSg_Sδ : ‖S g‖ * ‖S δ‖ ≤ Real.sqrt M_D * ‖g‖ * ‖S δ‖ :=
          mul_le_mul_of_nonneg_right hSg_hi (norm_nonneg _)
        have hhalf_sq : (τ * m_D / 4) * ‖g‖ ≤ ‖S g‖ ^ 2 := by
          have hnn : 0 ≤ (τ * m_D / 4) * ‖g‖ := by positivity
          linarith
        linarith
    · -- Clipped branch: τ < ‖gBar ω‖
      push Not at hle
      have hgBar_pos : 0 < ‖gBar ω‖ := hτ_pos.trans hle
      have hclip_eq : clipThenPrecondGrad τ (gBar ω) = (τ / ‖gBar ω‖) • gBar ω := by
        rw [clipThenPrecondGrad_eq_projClosedBall hτ_pos.le,
          TauCeti.projClosedBall_of_lt_norm_sub (by simpa only [sub_zero] using hle),
          sub_zero, zero_add]
      rw [hclip_eq, map_smul, inner_smul_right]
      by_cases h2Sδ : 2 * ‖S δ‖ ≤ ‖S g‖
      · have hinner_ge : 1 / 2 * ‖S g‖ ^ 2 ≤ ⟪g, (D ω).toEuclideanLin (gBar ω)⟫_ℝ := by
          have hgBar_split : gBar ω = g + δ := by simp only [δ, add_sub_cancel]
          rw [hgBar_split, map_add, inner_add_right,
            inner_toEuclideanLin_eq_norm_sqrt_sq hPD.posSemidef g,
            inner_toEuclideanLin_eq_inner_sqrt hPD.posSemidef g δ]
          have hcs : -‖S g‖ * ‖S δ‖ ≤ ⟪S g, S δ⟫_ℝ := by
            have h := abs_real_inner_le_norm (S g) (S δ)
            linarith [neg_abs_le ⟪S g, S δ⟫_ℝ]
          have hprod : ‖S g‖ * ‖S δ‖ ≤ 1 / 2 * ‖S g‖ ^ 2 := by
            have hhalf : ‖S δ‖ ≤ 1 / 2 * ‖S g‖ := by linarith
            have hm1 := mul_le_mul_of_nonneg_left hhalf (norm_nonneg (S g))
            linarith
          linarith
        have hgBar_ub : Real.sqrt m_D * ‖gBar ω‖ ≤ 3 / 2 * ‖S g‖ := by
          have h1 : Real.sqrt m_D * ‖gBar ω‖ ≤ ‖S (gBar ω)‖ := (hloew (gBar ω)).2.2.1
          have hgBar_split : gBar ω = g + δ := by simp only [δ, add_sub_cancel]
          have h2 : ‖S (gBar ω)‖ ≤ ‖S g‖ + ‖S δ‖ := by
            rw [hgBar_split, map_add]
            exact norm_add_le _ _
          linarith
        have hprod_le : m_D * ‖g‖ * ‖gBar ω‖ ≤ 3 / 2 * ‖S g‖ ^ 2 := by
          have hm_mul := mul_le_mul hSg_lo hgBar_ub
            (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _)
          have hlhs : (Real.sqrt m_D * ‖g‖) * (Real.sqrt m_D * ‖gBar ω‖) =
              m_D * ‖g‖ * ‖gBar ω‖ := by
            calc
              (Real.sqrt m_D * ‖g‖) * (Real.sqrt m_D * ‖gBar ω‖)
                = (Real.sqrt m_D * Real.sqrt m_D) * ‖g‖ * ‖gBar ω‖ := by ring
              _ = m_D * ‖g‖ * ‖gBar ω‖ := by rw [Real.mul_self_sqrt hm.le]
          rw [hlhs] at hm_mul
          nlinarith
        have hmain :
            (τ * m_D / 4) * ‖g‖ ≤ τ / ‖gBar ω‖ * ⟪g, (D ω).toEuclideanLin (gBar ω)⟫_ℝ := by
          rw [div_mul_eq_mul_div τ ‖gBar ω‖, le_div_iff₀ hgBar_pos]
          have hq : 0 ≤ τ / 4 := div_nonneg hτ_pos.le (by norm_num)
          have h1 : (τ * m_D / 4) * ‖g‖ * ‖gBar ω‖ ≤ τ / 4 * (3 / 2 * ‖S g‖ ^ 2) := by
            have hm1 := mul_le_mul_of_nonneg_left hprod_le hq
            linarith
          have h2 : τ / 4 * (3 / 2 * ‖S g‖ ^ 2) ≤ τ * (1 / 2 * ‖S g‖ ^ 2) := by
            have hsq_nn : 0 ≤ τ * ‖S g‖ ^ 2 := mul_nonneg hτ_pos.le (sq_nonneg _)
            linarith
          have h3 : τ * (1 / 2 * ‖S g‖ ^ 2) ≤ τ * ⟪g, (D ω).toEuclideanLin (gBar ω)⟫_ℝ :=
            mul_le_mul_of_nonneg_left hinner_ge hτ_pos.le
          exact h1.trans (h2.trans h3)
        linarith
      · push Not at h2Sδ
        have hinner_lo : -‖S g‖ * (Real.sqrt M_D * ‖gBar ω‖) ≤
            ⟪g, (D ω).toEuclideanLin (gBar ω)⟫_ℝ := by
          rw [inner_toEuclideanLin_eq_inner_sqrt hPD.posSemidef g (gBar ω)]
          have hcs : -‖S g‖ * ‖S (gBar ω)‖ ≤ ⟪S g, S (gBar ω)⟫_ℝ := by
            have h := abs_real_inner_le_norm (S g) (S (gBar ω))
            linarith [neg_abs_le ⟪S g, S (gBar ω)⟫_ℝ]
          have hSb : ‖S (gBar ω)‖ ≤ Real.sqrt M_D * ‖gBar ω‖ := (hloew (gBar ω)).2.2.2.1
          have hm1 : ‖S g‖ * ‖S (gBar ω)‖ ≤ ‖S g‖ * (Real.sqrt M_D * ‖gBar ω‖) :=
            mul_le_mul_of_nonneg_left hSb (norm_nonneg _)
          linarith
        have hscaled_lo : -τ * Real.sqrt M_D * ‖S g‖ ≤
            τ / ‖gBar ω‖ * ⟪g, (D ω).toEuclideanLin (gBar ω)⟫_ℝ := by
          have hm1 := mul_le_mul_of_nonneg_left hinner_lo
            (div_nonneg hτ_pos.le hgBar_pos.le)
          have hlhs : τ / ‖gBar ω‖ * (-‖S g‖ * (Real.sqrt M_D * ‖gBar ω‖)) =
              -τ * Real.sqrt M_D * ‖S g‖ := by
            field_simp [hgBar_pos.ne']
          rwa [hlhs] at hm1
        have hid : -τ * Real.sqrt M_D * ‖S g‖ =
            τ * (Real.sqrt m_D / 3) * ‖S g‖ -
              τ * (Real.sqrt m_D / 3 + Real.sqrt M_D) * ‖S g‖ := by ring
        have hpos_part : (τ * m_D / 4) * ‖g‖ ≤ τ * (Real.sqrt m_D / 3) * ‖S g‖ := by
          have hm1 := mul_le_mul_of_nonneg_left hSg_lo
            (show 0 ≤ τ * (Real.sqrt m_D / 3) by positivity)
          have hrhs : τ * (Real.sqrt m_D / 3) * (Real.sqrt m_D * ‖g‖) =
              (τ * m_D / 3) * ‖g‖ := by
            calc
              τ * (Real.sqrt m_D / 3) * (Real.sqrt m_D * ‖g‖)
                = τ / 3 * (Real.sqrt m_D * Real.sqrt m_D) * ‖g‖ := by ring
              _ = (τ * m_D / 3) * ‖g‖ := by rw [Real.mul_self_sqrt hm.le]; ring
          rw [hrhs] at hm1
          have hnn : 0 ≤ τ * m_D * ‖g‖ := by positivity
          linarith
        have hneg_part : τ * (Real.sqrt m_D / 3 + Real.sqrt M_D) * ‖S g‖ ≤ c₂ * ‖δ‖ := by
          have hSg_lt : ‖S g‖ ≤ 2 * (Real.sqrt M_D * ‖δ‖) := by linarith
          have hm1 := mul_le_mul_of_nonneg_left hSg_lt
            (show 0 ≤ τ * (Real.sqrt m_D / 3 + Real.sqrt M_D) by positivity)
          calc
            τ * (Real.sqrt m_D / 3 + Real.sqrt M_D) * ‖S g‖
              ≤ τ * (Real.sqrt m_D / 3 + Real.sqrt M_D) * (2 * (Real.sqrt M_D * ‖δ‖)) := hm1
            _ = c₂ * ‖δ‖ := by simp only [c₂]; ring
        linarith
  -- Integrate the inner product lower bound
  have hgHat_int : Integrable (fun ω ↦ clipThenPrecondGrad τ (gBar ω)) μ :=
    integrable_clipThenPrecondGrad hτ_pos.le hgBar_int.aestronglyMeasurable
  have hDgHat_int : Integrable
      (fun ω ↦ (D ω).toEuclideanLin (clipThenPrecondGrad τ (gBar ω))) μ :=
    integrable_toEuclideanLin_of_uniformPrecond hD hgHat_int
  have hinner_int : Integrable
      (fun ω ↦ ⟪g, (D ω).toEuclideanLin (clipThenPrecondGrad τ (gBar ω))⟫_ℝ) μ :=
    (innerSL ℝ g).integrable_comp hDgHat_int
  have hδ_int : Integrable (fun ω ↦ ‖gBar ω - g‖) μ :=
    (hgBar_int.sub (integrable_const g)).norm
  have h1_int : Integrable
      (fun ω ↦ (τ * m_D / 4) * ‖g‖ - c₁ * ‖gBar ω - g‖ ^ p) μ :=
    (integrable_const _).sub (hmom_int.const_mul c₁)
  have hlhs_int : Integrable
      (fun ω ↦ (τ * m_D / 4) * ‖g‖ - c₁ * ‖gBar ω - g‖ ^ p - c₂ * ‖gBar ω - g‖) μ :=
    h1_int.sub (hδ_int.const_mul c₂)
  have hint_inner := integral_mono hlhs_int hinner_int hinner_pt
  rw [integral_sub h1_int (hδ_int.const_mul c₂),
    integral_sub (integrable_const _) (hmom_int.const_mul c₁),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul] at hint_inner
  -- Bound the two error expectations using the threshold conditions
  have herr1 : c₁ * ∫ ω, ‖gBar ω - g‖ ^ p ∂μ ≤ (τ * m_D / 12) * ‖g‖ := by
    have ht1 := threshold_err1_le hm hM hp₁ hσ hτ_pos hτ1
    calc
      c₁ * ∫ ω, ‖gBar ω - g‖ ^ p ∂μ
        ≤ c₁ * σ ^ p := mul_le_mul_of_nonneg_left hmom_le (by positivity)
      _ = (Real.sqrt M_D * a ^ (1 - p) * M_D ^ (p / 2) * σ ^ p) * ‖g‖ := by
          simp only [c₁, a]; ring
      _ ≤ (τ * m_D / 12) * ‖g‖ := mul_le_mul_of_nonneg_right ht1 (norm_nonneg g)
  have herr2 : c₂ * ∫ ω, ‖gBar ω - g‖ ∂μ ≤ (τ * m_D / 12) * ‖g‖ := by
    have hl1 : ∫ ω, ‖gBar ω - g‖ ∂μ ≤ σ := l1_norm_err_le_of_stepPBCM hPBCM
    have hsqrt_le : Real.sqrt m_D ≤ Real.sqrt M_D := Real.sqrt_le_sqrt hmM
    have hc2_le : c₂ ≤ 8 / 3 * τ * M_D := by
      have hsum : Real.sqrt m_D / 3 + Real.sqrt M_D ≤ 4 / 3 * Real.sqrt M_D := by linarith
      have hm1 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 * τ)) (Real.sqrt_nonneg M_D)
      calc
        c₂ = 2 * τ * (Real.sqrt m_D / 3 + Real.sqrt M_D) * Real.sqrt M_D := rfl
        _ ≤ 2 * τ * (4 / 3 * Real.sqrt M_D) * Real.sqrt M_D := hm1
        _ = 8 / 3 * τ * (Real.sqrt M_D * Real.sqrt M_D) := by ring
        _ = 8 / 3 * τ * M_D := by rw [Real.mul_self_sqrt hM.le]
    have h64 : 64 * σ * M_D ≤ τ * m_D := by
      have hm1 := mul_le_mul_of_nonneg_right hτ2 hm.le
      rwa [mul_assoc (64 * σ), div_mul_cancel₀ _ hm.ne'] at hm1
    calc
      c₂ * ∫ ω, ‖gBar ω - g‖ ∂μ
        ≤ c₂ * σ := mul_le_mul_of_nonneg_left hl1 (by positivity)
      _ ≤ (8 / 3 * τ * M_D) * σ := mul_le_mul_of_nonneg_right hc2_le hσ
      _ ≤ τ ^ 2 * m_D / 24 := by nlinarith
      _ ≤ (τ * m_D / 12) * ‖g‖ := by
          have h := mul_le_mul_of_nonneg_left hgrad (show 0 ≤ τ * m_D / 12 by positivity)
          linarith
  have hinner_exp_lo : (τ * m_D / 12) * ‖g‖ ≤
      ∫ ω, ⟪g, (D ω).toEuclideanLin (clipThenPrecondGrad τ (gBar ω))⟫_ℝ ∂μ := by
    linarith
  -- Smoothness upper bound on f (clipThenPrecondStep ...)
  have hf_pt : ∀ ω, f (clipThenPrecondStep η τ x (D ω) (gBar ω)) ≤
      f x - η * ⟪g, (D ω).toEuclideanLin (clipThenPrecondGrad τ (gBar ω))⟫_ℝ +
        (η ^ 2 * L / 2) * M_D ^ 2 * τ ^ 2 := by
    intro ω
    have hsm := hsmooth.apply_le_add_inner_add_div_norm_sq x
      (clipThenPrecondStep η τ x (D ω) (gBar ω))
    have hstep_diff : clipThenPrecondStep η τ x (D ω) (gBar ω) - x =
        -(η • (D ω).toEuclideanLin (clipThenPrecondGrad τ (gBar ω))) := by
      rw [clipThenPrecondStep_def, sub_sub_cancel_left]
    rw [hstep_diff, inner_neg_right, inner_smul_right, norm_neg, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs] at hsm
    change f (clipThenPrecondStep η τ x (D ω) (gBar ω)) ≤
      f x + -(η * ⟪g, (D ω).toEuclideanLin (clipThenPrecondGrad τ (gBar ω))⟫_ℝ) +
        L / 2 * (η ^ 2 * ‖(D ω).toEuclideanLin (clipThenPrecondGrad τ (gBar ω))‖ ^ 2) at hsm
    have hD_norm : ‖(D ω).toEuclideanLin (clipThenPrecondGrad τ (gBar ω))‖ ≤ M_D * τ := by
      calc
        ‖(D ω).toEuclideanLin (clipThenPrecondGrad τ (gBar ω))‖
          ≤ M_D * ‖clipThenPrecondGrad τ (gBar ω)‖ :=
            (loewner_sqrt_and_norm_bounds hm (hD_bds ω).1 (hD_bds ω).2 _).2.2.2.2.2.2.2
        _ ≤ M_D * τ := mul_le_mul_of_nonneg_left (norm_clipThenPrecondGrad_le hτ_pos.le _) hM.le
    have hsq_le : ‖(D ω).toEuclideanLin (clipThenPrecondGrad τ (gBar ω))‖ ^ 2 ≤
        M_D ^ 2 * τ ^ 2 := by
      calc
        ‖(D ω).toEuclideanLin (clipThenPrecondGrad τ (gBar ω))‖ ^ 2 ≤ (M_D * τ) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hD_norm 2
        _ = M_D ^ 2 * τ ^ 2 := mul_pow _ _ 2
    have hη2L : 0 ≤ L / 2 * η ^ 2 := by positivity
    nlinarith
  have hf_int := integrable_step_obj_of_uniformPrecond (η := η) hτ_pos.le hsmooth hD
    hgBar_int.aestronglyMeasurable x
  have hf_lin_int : Integrable
      (fun ω ↦ f x - η * ⟪g, (D ω).toEuclideanLin (clipThenPrecondGrad τ (gBar ω))⟫_ℝ) μ :=
    (integrable_const (f x)).sub (hinner_int.const_mul η)
  have hf_rhs_int : Integrable
      (fun ω ↦ f x - η * ⟪g, (D ω).toEuclideanLin (clipThenPrecondGrad τ (gBar ω))⟫_ℝ +
        (η ^ 2 * L / 2) * M_D ^ 2 * τ ^ 2) μ :=
    hf_lin_int.add (integrable_const _)
  have hf_exp := integral_mono hf_int hf_rhs_int hf_pt
  rw [integral_add hf_lin_int (integrable_const _),
    integral_sub (integrable_const (f x)) (hinner_int.const_mul η),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    integral_const, probReal_univ, one_smul] at hf_exp
  -- Combine linear descent and quadratic smoothness terms using stepsize bound
  have hη_mul : 24 * L * M_D ^ 2 * η ≤ m_D := by
    have hpos_den : 0 < 24 * L * M_D ^ 2 := by positivity
    have h := mul_le_mul_of_nonneg_left hη₁ hpos_den.le
    rwa [mul_div_cancel₀ _ hpos_den.ne'] at h
  have hquad_le1 : (η ^ 2 * L / 2) * M_D ^ 2 * τ ^ 2 ≤ η ^ 2 * L * M_D ^ 2 * τ * ‖g‖ := by
    have h := mul_le_mul_of_nonneg_left hgrad (show 0 ≤ η ^ 2 * L * M_D ^ 2 * τ by positivity)
    linarith
  have hquad_le2 : η ^ 2 * L * M_D ^ 2 * τ * ‖g‖ ≤ (η * τ * m_D / 24) * ‖g‖ := by
    have h := mul_le_mul_of_nonneg_right hη_mul (show 0 ≤ η * τ * ‖g‖ / 24 by positivity)
    linarith
  have hlin_ge : η * ((τ * m_D / 12) * ‖g‖) ≤
      η * ∫ ω, ⟪g, (D ω).toEuclideanLin (clipThenPrecondGrad τ (gBar ω))⟫_ℝ ∂μ :=
    mul_le_mul_of_nonneg_left hinner_exp_lo hη₀
  have hτ_ge2_mul : 1 / 12 * η * m_D * ‖g‖ ≤ (η * τ * m_D / 24) * ‖g‖ := by
    have h := mul_le_mul_of_nonneg_right hτ_ge2 (show 0 ≤ η * m_D * ‖g‖ / 24 by positivity)
    linarith
  linarith

/-- Expected one-step objective descent for Clipping-Then-Preconditioning in the large-gradient
regime `‖∇f(x)‖ ≥ τ / 2` at threshold `τ = clipThenPrecondThreshold m_D M_D p σ` with stepsize
`0 ≤ η ≤ m_D / (24 * L * M_D ^ 2)`. -/
theorem clipThenPrecond_large_grad_descent {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    {gBar : Ω → EuclideanSpace ℝ ι} {D : Ω → Matrix ι ι ℝ}
    {L p σ m_D M_D τ η : ℝ}
    (hL : 0 < L) (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hPBCM : IsStepPBCM μ f x gBar p σ)
    (hD : IsStepUniformPrecond μ D m_D M_D)
    (hτ : τ = clipThenPrecondThreshold m_D M_D p σ)
    (hgrad : τ / 2 ≤ ‖gradient f x‖)
    (hη₀ : 0 ≤ η) (hη₁ : η ≤ m_D / (24 * L * M_D ^ 2)) :
    ∫ ω, f (clipThenPrecondStep η τ x (D ω) (gBar ω)) ∂μ ≤
      f x - 1 / 12 * η * m_D * ‖gradient f x‖ :=
  clipThenPrecond_large_grad_descent_of_threshold_le hL hsmooth hPBCM hD hτ.symm.le hgrad hη₀ hη₁

/-- Strict-stepsize corollary for expected one-step descent of Clipping-Then-Preconditioning in
the large-gradient regime `‖∇f(x)‖ ≥ τ / 2` when `0 < η < m_D / (24 * L * M_D ^ 2)`. -/
theorem clipThenPrecond_large_grad_descent_lt {Ω ι : Type*} {mΩ : MeasurableSpace Ω}
    [Fintype ι] [DecidableEq ι] [Nonempty ι] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {f : EuclideanSpace ℝ ι → ℝ} {x : EuclideanSpace ℝ ι}
    {gBar : Ω → EuclideanSpace ℝ ι} {D : Ω → Matrix ι ι ℝ}
    {L p σ m_D M_D τ η : ℝ}
    (hL : 0 < L) (hsmooth : TauCeti.HasLipschitzGrad L f (gradient f))
    (hPBCM : IsStepPBCM μ f x gBar p σ)
    (hD : IsStepUniformPrecond μ D m_D M_D)
    (hτ : τ = clipThenPrecondThreshold m_D M_D p σ)
    (hgrad : τ / 2 ≤ ‖gradient f x‖)
    (hη₀ : 0 < η) (hη₁ : η < m_D / (24 * L * M_D ^ 2)) :
    ∫ ω, f (clipThenPrecondStep η τ x (D ω) (gBar ω)) ∂μ ≤
      f x - 1 / 12 * η * m_D * ‖gradient f x‖ :=
  clipThenPrecond_large_grad_descent hL hsmooth hPBCM hD hτ hgrad hη₀.le hη₁.le

end LargeGradDescent

end Papers.arxiv_2602_13413

end
