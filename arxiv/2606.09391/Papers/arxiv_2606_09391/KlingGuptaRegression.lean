module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hristos Tyralis, Georgia Papacharalampous,
   "Kling-Gupta linear regression", arXiv:2606.09391, https://arxiv.org/abs/2606.09391. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2606_09391.KlingGuptaLoss
public import Papers.arxiv_2606_09391.LinearModelOLS

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Kling--Gupta Linear Regression

Closed-form parameter estimation, global optimality, origin discontinuity analysis, and training-set
prediction statistics for multiple- and single-predictor Kling--Gupta linear regression on finite
real design matrices `Matrix ι κ ℝ` and response vectors `ι → ℝ`, formalized under standard Lean
axioms.

## Main declarations

- `kgInterceptFor`, `kgSlopeLoss`, `kgSlopeVec`, `kgInterceptVal`, `kgTrainPred`, `kgTestPred`,
  `IsKgMinimizer`: mean-aligning intercept, slope loss $L(a)$, multiple-predictor Kling--Gupta
  slope and intercept estimators, training/test predictions, and minimizer predicate.
- `exists_rayleigh_lower_bound`, `sum_sq_div_sqrt_quadForm_le`, `tendsto_kgSlopeLoss_atTop`:
  strictly positive Rayleigh-quotient lower bound for positive-definite matrices, boundedness of
  covariance-normalized slope vectors, and coercivity $L(a) \to \infty$ as $\|a\|_2 \to \infty$.
- `dotProduct_sampleCovMatrix_mulVec_le`, `dotProduct_sampleCovMatrix_mulVec_eq_iff`,
  `empiricalCorrelation_linearPred_le_olsCorr`, `isMinOn_klingGuptaLoss_linearPred_iff_eq_kg`,
  `one_le_liminf_kgSlopeLoss_of_tendsto_zero`: non-zero cross-covariance ($s \neq 0$)
  Cauchy--Schwarz bound, uniqueness and optimality of `(kgSlopeVec X y, kgInterceptVal X y)`,
  variance inflation `1 ≤ sampleStdDev y / olsStdDev X y`, and $\liminf_{a \to 0} L(a) \ge 1$.
- `isMinOn_klingGuptaLoss_linearPred_iff_ellipsoid`, `exists_kg_ellipsoid_minimizer`,
  `tendsto_kgSlopeLoss_two_of_sampleCrossCovVec_eq_zero`: zero cross-covariance ($s = 0$) ellipsoid
  characterization $a^{\mathsf{T}} S a = \sigma^2(y)$, existence of minimizers, and origin limit
  $L(a) \to 2$.
- `sampleMean_of_isKgMinimizer`, `sampleStdDev_of_isKgMinimizer`,
  `empiricalCorrelation_of_isKgMinimizer`: unified training-set prediction moments and correlation
  for every Kling--Gupta minimizer across both $s \neq 0$ and $s = 0$.
- `kgSlope`, `kgIntercept`, `kgPredict`, `kgFitted`, `kgSlopeVec_fin_one`,
  `isMinOn_klingGuptaLoss_affine_iff_eq_kg`, `isMinOn_klingGuptaLoss_affine_iff_pm`,
  `abs_olsSlope_sub_kgSlope`, `olsSlope_eq_kgSlope_of_abs_corr_eq_one`: single-predictor
  Kling--Gupta regression, `Fin 1` bridge, global optimality for both $\rho \neq 0$ and $\rho = 0$,
  and convergence of OLS and Kling--Gupta parameters as $|\rho(x, y)| \to 1$.

## Source correspondence

From `main.tex` (`arXiv:2606.09391`):

- Section 3.1.1:
  `eq:kg_estimator_multi_def` (`IsKgMinimizer`), `eq:kg_slope_multi` (`kgSlopeVec`),
  `eq:kg_ellipsoid_condition` (`isMinOn_klingGuptaLoss_linearPred_iff_ellipsoid`),
  `eq:kg_intercept_multi` (`kgInterceptVal`), `eq:kg_predictions_multi` (`kgTrainPred`),
  `eq:kg_test_predictions_multi` (`kgTestPred`), `eq:KG_mu_predictions`
  (`sampleMean_of_isKgMinimizer`), `eq:KG_sigma_predictions` (`sampleStdDev_of_isKgMinimizer`),
  `eq:KG_rho_predictions` (`empiricalCorrelation_of_isKgMinimizer`).
- Section 3.1.2:
  `eq:kg_slope_single` (`kgSlope`, `kgSlope_eq_scale_mul_olsSlope`), `eq:kg_intercept_single`
  (`kgIntercept`), `eq:kg_predictions_single` (`kgFitted`), `eq:kg_test_predictions_single`
  (`kgPredict`), `eq:rho_single_ols_predictions`
  (`empiricalCorrelation_of_isMinOn_klingGuptaLoss_affine`), and zero-correlation minimizers
  (`isMinOn_klingGuptaLoss_affine_iff_pm`).
- Proof B.2: `eq:KG_initial_intercept_estimate` (`kgInterceptFor`),
  `eq:L_ap_function` (`kgSlopeLoss`), `eq:limit_infinity_L_ap` (`tendsto_kgSlopeLoss_atTop`),
  `eq:correlation_for_proof_B2` (`empiricalCorrelation_linearPred_eq_ols`),
  `eq:CS_inequality_proof_KG_estimates` (`dotProduct_sampleCovMatrix_olsSlopeVec_le`),
  `eq:KG_ellipsoid` (`isKgMinimizer_iff_ellipsoid`), origin bounds
  (`one_le_liminf_kgSlopeLoss_of_tendsto_zero`,
  `tendsto_kgSlopeLoss_two_of_sampleCrossCovVec_eq_zero`), and Rayleigh bound
  (`exists_rayleigh_lower_bound`, `sum_sq_div_sqrt_quadForm_le`).
- Section 5.1(i): `abs_olsSlope_sub_kgSlope`,
  `abs_olsIntercept_sub_kgIntercept`, `olsSlope_eq_kgSlope_of_abs_corr_eq_one`, and
  `olsIntercept_eq_kgIntercept_of_abs_corr_eq_one`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_09391

open ProbabilityTheory
open scoped Matrix Topology

/-! ### Multiple-Predictor Kling--Gupta Definitions and Intercept Reduction -/

section MultipleDefinitions

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Mean-aligning intercept $\hat{b}_{p,\mathrm{KG}}(a) = \mu(y) - \bar{X}^{\mathsf{T}} a$ for a
given slope vector `a : κ → ℝ`. -/
noncomputable def kgInterceptFor (X : Matrix ι κ ℝ) (y : ι → ℝ) (a : κ → ℝ) : ℝ :=
  sampleMean y - colSampleMean X ⬝ᵥ a

lemma kgInterceptFor_def (X : Matrix ι κ ℝ) (y : ι → ℝ) (a : κ → ℝ) :
    kgInterceptFor X y a = sampleMean y - colSampleMean X ⬝ᵥ a := by rfl

/-- Mean alignment of `linearPred X a (kgInterceptFor X y a)` on any finite sample. -/
theorem sampleMean_linearPred_kgInterceptFor (X : Matrix ι κ ℝ) (y : ι → ℝ) (a : κ → ℝ) :
    sampleMean (linearPred X a (kgInterceptFor X y a)) = sampleMean y := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · rw [sampleMean_linearPred, kgInterceptFor_def]
    ring

/-- Reduced Kling--Gupta slope loss
$L(a) = (1 - \sigma(z)/\sigma(y))^2 + (1 - \rho(z, y))^2$ evaluated at the mean-aligning intercept
`kgInterceptFor X y a`. -/
noncomputable def kgSlopeLoss (X : Matrix ι κ ℝ) (y : ι → ℝ) (a : κ → ℝ) : ℝ :=
  (1 - sampleStdDev (linearPred X a (kgInterceptFor X y a)) / sampleStdDev y) ^ 2 +
    (1 - empiricalCorrelation (linearPred X a (kgInterceptFor X y a)) y) ^ 2

lemma kgSlopeLoss_def (X : Matrix ι κ ℝ) (y : ι → ℝ) (a : κ → ℝ) :
    kgSlopeLoss X y a =
      (1 - sampleStdDev (linearPred X a (kgInterceptFor X y a)) / sampleStdDev y) ^ 2 +
        (1 - empiricalCorrelation (linearPred X a (kgInterceptFor X y a)) y) ^ 2 := by rfl

/-- Nonnegativity of `kgSlopeLoss`. -/
theorem kgSlopeLoss_nonneg (X : Matrix ι κ ℝ) (y : ι → ℝ) (a : κ → ℝ) :
    0 ≤ kgSlopeLoss X y a := by
  rw [kgSlopeLoss_def]
  positivity

/-- Quadratic-form representation of `kgSlopeLoss` in terms of `sampleCovMatrix X` and
`sampleCrossCovVec X y`. -/
theorem kgSlopeLoss_eq_quadForm (X : Matrix ι κ ℝ) (y : ι → ℝ) (a : κ → ℝ) :
    kgSlopeLoss X y a =
      (1 - √(a ⬝ᵥ (sampleCovMatrix X *ᵥ a)) / sampleStdDev y) ^ 2 +
        (1 - (a ⬝ᵥ sampleCrossCovVec X y) /
          (√(a ⬝ᵥ (sampleCovMatrix X *ᵥ a)) * sampleStdDev y)) ^ 2 := by
  rw [kgSlopeLoss_def, sampleStdDev_linearPred, empiricalCorrelation_linearPred]

/-- Separation of intercept and slope in `klingGuptaLoss (linearPred X a b) y`: the intercept `b`
appears exclusively in the squared bias term `kgeBiasComp (linearPred X a b) y ^ 2`. -/
theorem klingGuptaLoss_linearPred_eq_bias_add_kgSlopeLoss (X : Matrix ι κ ℝ) (y : ι → ℝ)
    (a : κ → ℝ) (b : ℝ) :
    klingGuptaLoss (linearPred X a b) y =
      kgeBiasComp (linearPred X a b) y ^ 2 + kgSlopeLoss X y a := by
  rw [klingGuptaLoss_def, kgeVarComp_apply, kgeCorrComp_apply, sampleStdDev_linearPred,
    empiricalCorrelation_linearPred, kgSlopeLoss_eq_quadForm, add_assoc]

/-- The reduced slope loss lower-bounds the full Kling--Gupta loss for every intercept `b`. -/
theorem kgSlopeLoss_le_klingGuptaLoss_linearPred (X : Matrix ι κ ℝ) (y : ι → ℝ)
    (a : κ → ℝ) (b : ℝ) :
    kgSlopeLoss X y a ≤ klingGuptaLoss (linearPred X a b) y := by
  rw [klingGuptaLoss_linearPred_eq_bias_add_kgSlopeLoss]
  linarith [sq_nonneg (kgeBiasComp (linearPred X a b) y)]

/-- At the mean-aligning intercept `kgInterceptFor X y a`, the bias term vanishes and
`klingGuptaLoss` coincides with `kgSlopeLoss` whenever `sampleMean y ≠ 0`. -/
theorem klingGuptaLoss_linearPred_kgInterceptFor {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hy_mean : sampleMean y ≠ 0) (a : κ → ℝ) :
    klingGuptaLoss (linearPred X a (kgInterceptFor X y a)) y = kgSlopeLoss X y a := by
  rw [klingGuptaLoss_linearPred_eq_bias_add_kgSlopeLoss, kgeBiasComp_apply,
    sampleMean_linearPred_kgInterceptFor, div_self hy_mean, sub_self, zero_pow two_ne_zero,
    zero_add]

/-- On a nonempty sample with `sampleMean y ≠ 0`, `klingGuptaLoss (linearPred X a b) y` equals
`kgSlopeLoss X y a` if and only if `b = kgInterceptFor X y a`. -/
theorem klingGuptaLoss_linearPred_eq_kgSlopeLoss_iff [Nonempty ι] {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hy_mean : sampleMean y ≠ 0) (a : κ → ℝ) (b : ℝ) :
    klingGuptaLoss (linearPred X a b) y = kgSlopeLoss X y a ↔ b = kgInterceptFor X y a := by
  rw [klingGuptaLoss_linearPred_eq_bias_add_kgSlopeLoss, add_eq_right, sq_eq_zero_iff,
    kgeBiasComp_apply, sub_eq_zero, eq_comm, div_eq_one_iff_eq hy_mean, sampleMean_linearPred,
    kgInterceptFor_def]
  constructor <;> intro h <;> linarith

/-- Predicate characterizing an admissible Kling--Gupta linear regression minimizer
`θ = (a, b)` on `{θ' | θ'.1 ≠ 0}` (corresponding to nonconstant predictions). -/
def IsKgMinimizer (X : Matrix ι κ ℝ) (y : ι → ℝ) (θ : (κ → ℝ) × ℝ) : Prop :=
  θ.1 ≠ 0 ∧
    IsMinOn (fun θ' : (κ → ℝ) × ℝ ↦ klingGuptaLoss (linearPred X θ'.1 θ'.2) y)
      {θ' | θ'.1 ≠ 0} θ

lemma isKgMinimizer_def (X : Matrix ι κ ℝ) (y : ι → ℝ) (θ : (κ → ℝ) × ℝ) :
    IsKgMinimizer X y θ ↔
      θ.1 ≠ 0 ∧
        IsMinOn (fun θ' : (κ → ℝ) × ℝ ↦ klingGuptaLoss (linearPred X θ'.1 θ'.2) y)
          {θ' | θ'.1 ≠ 0} θ := Iff.rfl

@[simp, grind =]
lemma isKgMinimizer_iff {X : Matrix ι κ ℝ} {y : ι → ℝ} {θ : (κ → ℝ) × ℝ} :
    IsKgMinimizer X y θ ↔
      θ.1 ≠ 0 ∧
        IsMinOn (fun θ' : (κ → ℝ) × ℝ ↦ klingGuptaLoss (linearPred X θ'.1 θ'.2) y)
          {θ' | θ'.1 ≠ 0} θ := Iff.rfl

/-- Equivalence between `IsKgMinimizer X y θ` and maximizing `klingGuptaEfficiency` over
`{θ' | θ'.1 ≠ 0}`. -/
theorem isKgMinimizer_iff_isMaxOn_klingGuptaEfficiency (X : Matrix ι κ ℝ) (y : ι → ℝ)
    (θ : (κ → ℝ) × ℝ) :
    IsKgMinimizer X y θ ↔
      θ.1 ≠ 0 ∧
        IsMaxOn (fun θ' : (κ → ℝ) × ℝ ↦ klingGuptaEfficiency (linearPred X θ'.1 θ'.2) y)
          {θ' | θ'.1 ≠ 0} θ := by
  rw [isKgMinimizer_iff]
  exact and_congr_right'
    (isMinOn_klingGuptaLoss_iff_isMaxOn_klingGuptaEfficiency
      (M := fun θ' : (κ → ℝ) × ℝ ↦ linearPred X θ'.1 θ'.2))

/-- Under full column rank of `X` and `(fun _ ↦ 1) ∉ Set.range X.mulVec`, `IsKgMinimizer X y θ`
coincides with minimizing `klingGuptaLoss` over the positive-variance prediction domain
`{θ' | 0 < sampleVariance (linearPred X θ'.1 θ'.2)}`. -/
theorem isKgMinimizer_iff_sampleVariance_pos {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec) (y : ι → ℝ) (θ : (κ → ℝ) × ℝ) :
    IsKgMinimizer X y θ ↔
      0 < sampleVariance (linearPred X θ.1 θ.2) ∧
        IsMinOn (fun θ' : (κ → ℝ) × ℝ ↦ klingGuptaLoss (linearPred X θ'.1 θ'.2) y)
          {θ' | 0 < sampleVariance (linearPred X θ'.1 θ'.2)} θ := by
  have hset : {θ' : (κ → ℝ) × ℝ | 0 < sampleVariance (linearPred X θ'.1 θ'.2)} =
      {θ' | θ'.1 ≠ 0} := by
    ext θ'
    exact sampleVariance_linearPred_pos_iff hX h1 θ'.1 θ'.2
  rw [isKgMinimizer_iff, hset, sampleVariance_linearPred_pos_iff hX h1]

section MultipleEstimators

variable [DecidableEq κ]

/-- Multiple-predictor Kling--Gupta slope estimator
$\hat{a}_{p,\mathrm{KG}} = (\sigma(y) / \sigma_{\mathrm{OLS}}) \hat{a}_{p,\mathrm{OLS}}$ for the
non-zero cross-covariance regime $s \neq 0$. -/
noncomputable def kgSlopeVec (X : Matrix ι κ ℝ) (y : ι → ℝ) : κ → ℝ :=
  (sampleStdDev y / olsStdDev X y) • olsSlopeVec X y

lemma kgSlopeVec_def (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    kgSlopeVec X y = (sampleStdDev y / olsStdDev X y) • olsSlopeVec X y := by rfl

@[simp, grind =]
lemma kgSlopeVec_apply (X : Matrix ι κ ℝ) (y : ι → ℝ) (j : κ) :
    kgSlopeVec X y j = (sampleStdDev y / olsStdDev X y) * olsSlopeVec X y j := by rfl

/-- Multiple-predictor Kling--Gupta intercept estimator
$\hat{b}_{p,\mathrm{KG}} = \mu(y) - \bar{X}^{\mathsf{T}} \hat{a}_{p,\mathrm{KG}}$. -/
noncomputable def kgInterceptVal (X : Matrix ι κ ℝ) (y : ι → ℝ) : ℝ :=
  kgInterceptFor X y (kgSlopeVec X y)

lemma kgInterceptVal_def (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    kgInterceptVal X y = kgInterceptFor X y (kgSlopeVec X y) := by rfl

/-- Multiple-predictor Kling--Gupta training prediction vector
$z_{n,\mathrm{KG}} = X \hat{a}_{p,\mathrm{KG}} + \hat{b}_{p,\mathrm{KG}} \mathbf{1}$. -/
noncomputable def kgTrainPred (X : Matrix ι κ ℝ) (y : ι → ℝ) : ι → ℝ :=
  linearPred X (kgSlopeVec X y) (kgInterceptVal X y)

lemma kgTrainPred_def (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    kgTrainPred X y = linearPred X (kgSlopeVec X y) (kgInterceptVal X y) := by rfl

@[simp, grind =]
lemma kgTrainPred_apply (X : Matrix ι κ ℝ) (y : ι → ℝ) (i : ι) :
    kgTrainPred X y i = linearPred X (kgSlopeVec X y) (kgInterceptVal X y) i := by rfl

/-- Out-of-sample test prediction vector
$z_{\mathrm{KG,test}} = X_{\mathrm{test}} \hat{a}_{p,\mathrm{KG}} + \hat{b}_{p,\mathrm{KG}}
\mathbf{1}$ on a test design matrix `Xtest`. -/
noncomputable def kgTestPred {ι' : Type*} (Xtest : Matrix ι' κ ℝ) (X : Matrix ι κ ℝ)
    (y : ι → ℝ) : ι' → ℝ :=
  linearPred Xtest (kgSlopeVec X y) (kgInterceptVal X y)

lemma kgTestPred_def {ι' : Type*} (Xtest : Matrix ι' κ ℝ) (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    kgTestPred Xtest X y = linearPred Xtest (kgSlopeVec X y) (kgInterceptVal X y) := by rfl

@[simp, grind =]
lemma kgTestPred_apply {ι' : Type*} (Xtest : Matrix ι' κ ℝ) (X : Matrix ι κ ℝ) (y : ι → ℝ)
    (i : ι') :
    kgTestPred Xtest X y i = linearPred Xtest (kgSlopeVec X y) (kgInterceptVal X y) i := by rfl

end MultipleEstimators

end MultipleDefinitions

/-! ### Rayleigh Quotient Lower Bound, Coercivity, and Origin Behavior -/

section RayleighAndLimits

variable {ι κ : Type*} [Fintype κ]

/-- Positive Rayleigh-quotient lower bound for any real positive-definite matrix `S`: there exists
`cmin > 0` such that `cmin * ∑ j, a j ^ 2 ≤ a ⬝ᵥ (S *ᵥ a)` for all `a : κ → ℝ`. -/
theorem exists_rayleigh_lower_bound {S : Matrix κ κ ℝ} (hS : S.PosDef) :
    ∃ cmin : ℝ, 0 < cmin ∧ ∀ a : κ → ℝ, cmin * ∑ j : κ, a j ^ 2 ≤ a ⬝ᵥ (S *ᵥ a) := by
  classical
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · refine ⟨1, zero_lt_one, fun a ↦ ?_⟩
    simp [dotProduct]
  · obtain ⟨j₀⟩ := hκ
    let q : EuclideanSpace ℝ κ → ℝ := fun u ↦ (WithLp.ofLp u) ⬝ᵥ (S *ᵥ WithLp.ofLp u)
    have hq_cont : Continuous q := by
      have hform : q = fun u : EuclideanSpace ℝ κ ↦
          ∑ j : κ, WithLp.ofLp u j * ∑ l : κ, S j l * WithLp.ofLp u l := by
        ext u; rfl
      rw [hform]
      fun_prop
    have hne : (Metric.sphere (0 : EuclideanSpace ℝ κ) 1).Nonempty := by
      refine ⟨EuclideanSpace.single j₀ (1 : ℝ), ?_⟩
      simp
    obtain ⟨v, hv_mem, hv_min⟩ :=
      (isCompact_sphere (0 : EuclideanSpace ℝ κ) 1).exists_isMinOn hne hq_cont.continuousOn
    have hv_norm : ‖v‖ = 1 := by simpa [Metric.mem_sphere] using hv_mem
    have hv_ne : WithLp.ofLp v ≠ 0 := by
      intro h0
      have hv0 : v = 0 := WithLp.ofLp_injective 2 h0
      rw [hv0, norm_zero] at hv_norm
      exact zero_ne_one hv_norm
    have hqv : 0 < q v := by
      simpa [q] using hS.dotProduct_mulVec_pos hv_ne
    refine ⟨q v, hqv, fun a ↦ ?_⟩
    rcases eq_or_ne a 0 with rfl | ha
    · simp
    · let w : EuclideanSpace ℝ κ := WithLp.toLp 2 a
      have hw_norm_sq : ‖w‖ ^ 2 = ∑ j : κ, a j ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        simp [w, Real.norm_eq_abs, sq_abs]
      have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr fun h0 ↦ ha (WithLp.toLp_injective 2 h0)
      let u : EuclideanSpace ℝ κ := (‖w‖)⁻¹ • w
      have hu_mem : u ∈ Metric.sphere (0 : EuclideanSpace ℝ κ) 1 := by
        simp [u, norm_smul, inv_mul_cancel₀ hw_pos.ne']
      have hle : q v ≤ q u := hv_min hu_mem
      have hqu : q u = (a ⬝ᵥ (S *ᵥ a)) / ‖w‖ ^ 2 := by
        have hof : WithLp.ofLp u = (‖w‖)⁻¹ • a := rfl
        rw [show q u = (WithLp.ofLp u) ⬝ᵥ (S *ᵥ WithLp.ofLp u) from rfl, hof, Matrix.mulVec_smul,
          smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        field_simp [hw_pos.ne']
      rw [hqu, le_div_iff₀ (sq_pos_of_pos hw_pos), hw_norm_sq] at hle
      exact hle

/-- Boundedness of covariance-normalized slope vectors: if `cmin * ∑ j, a j ^ 2 ≤ a ⬝ᵥ (S *ᵥ a)`
with `0 < cmin`, then `∑ j, (a j / √(a ⬝ᵥ (S *ᵥ a))) ^ 2 ≤ cmin⁻¹` for every `a ≠ 0`. -/
theorem sum_sq_div_sqrt_quadForm_le {S : Matrix κ κ ℝ} {cmin : ℝ} (hc : 0 < cmin)
    (hbound : ∀ a : κ → ℝ, cmin * ∑ j : κ, a j ^ 2 ≤ a ⬝ᵥ (S *ᵥ a)) {a : κ → ℝ} (ha : a ≠ 0) :
    (∑ j : κ, (a j / √(a ⬝ᵥ (S *ᵥ a))) ^ 2) ≤ cmin⁻¹ := by
  have hsum_pos : 0 < ∑ j : κ, a j ^ 2 := by
    have ⟨j, hj⟩ : ∃ j, a j ≠ 0 := Function.ne_iff.mp ha
    exact Finset.sum_pos' (fun l _ ↦ sq_nonneg (a l)) ⟨j, Finset.mem_univ j, sq_pos_of_ne_zero hj⟩
  have hq_pos : 0 < a ⬝ᵥ (S *ᵥ a) := lt_of_lt_of_le (mul_pos hc hsum_pos) (hbound a)
  have hrew : (∑ j : κ, (a j / √(a ⬝ᵥ (S *ᵥ a))) ^ 2) =
      (∑ j : κ, a j ^ 2) / (a ⬝ᵥ (S *ᵥ a)) := by
    simp_rw [div_pow, Real.sq_sqrt hq_pos.le, ← Finset.sum_div]
  rw [hrew, div_le_iff₀ hq_pos, ← mul_le_mul_iff_right₀ hc]
  have hcancel : cmin * (cmin⁻¹ * (a ⬝ᵥ (S *ᵥ a))) = a ⬝ᵥ (S *ᵥ a) := by
    rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  rw [hcancel]
  exact hbound a

/-- Coercivity of `kgSlopeLoss` (`eq:limit_infinity_L_ap`): under full column rank of `X`,
`(fun _ ↦ 1) ∉ Set.range X.mulVec`, and `0 < sampleVariance y`, `kgSlopeLoss X y (a k) → ∞`
whenever `∑ j, (a k j) ^ 2 → ∞`. -/
theorem tendsto_kgSlopeLoss_atTop [Fintype ι] {α : Type*} {l : Filter α} {X : Matrix ι κ ℝ}
    {y : ι → ℝ} (hX : Function.Injective X.mulVec)
    (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec) (hy_var : 0 < sampleVariance y)
    {a : α → κ → ℝ} (ha : Filter.Tendsto (fun k ↦ ∑ j : κ, a k j ^ 2) l Filter.atTop) :
    Filter.Tendsto (fun k ↦ kgSlopeLoss X y (a k)) l Filter.atTop := by
  obtain ⟨cmin, hc, hbound⟩ := exists_rayleigh_lower_bound (posDef_sampleCovMatrix hX h1)
  have hσy : 0 < sampleStdDev y := (sampleStdDev_pos_iff_sampleVariance_pos y).mpr hy_var
  have hq : Filter.Tendsto (fun k ↦ a k ⬝ᵥ (sampleCovMatrix X *ᵥ a k)) l Filter.atTop :=
    Filter.tendsto_atTop_mono (fun k ↦ hbound (a k)) (ha.const_mul_atTop hc)
  have hsqrt : Filter.Tendsto (fun k ↦ √(a k ⬝ᵥ (sampleCovMatrix X *ᵥ a k))) l Filter.atTop := by
    rw [Filter.tendsto_atTop] at hq ⊢
    intro M
    filter_upwards [hq ((max M 0) ^ 2)] with k hk
    calc M ≤ max M 0 := le_max_left M 0
      _ = √((max M 0) ^ 2) := (Real.sqrt_sq (le_max_right M 0)).symm
      _ ≤ √(a k ⬝ᵥ (sampleCovMatrix X *ᵥ a k)) := Real.sqrt_le_sqrt hk
  have hratio : Filter.Tendsto
      (fun k ↦ √(a k ⬝ᵥ (sampleCovMatrix X *ᵥ a k)) / sampleStdDev y) l Filter.atTop :=
    hsqrt.atTop_div_const hσy
  rw [Filter.tendsto_atTop] at hratio ⊢
  intro M
  filter_upwards [hratio (max M 1 + 1)] with k hk
  have h1le : 1 ≤ √(a k ⬝ᵥ (sampleCovMatrix X *ᵥ a k)) / sampleStdDev y - 1 := by
    linarith [le_max_right M 1]
  have hMle : M ≤ √(a k ⬝ᵥ (sampleCovMatrix X *ᵥ a k)) / sampleStdDev y - 1 := by
    linarith [le_max_left M 1]
  have hsq : √(a k ⬝ᵥ (sampleCovMatrix X *ᵥ a k)) / sampleStdDev y - 1 ≤
      (1 - √(a k ⬝ᵥ (sampleCovMatrix X *ᵥ a k)) / sampleStdDev y) ^ 2 := by
    nlinarith
  have hloss : (1 - √(a k ⬝ᵥ (sampleCovMatrix X *ᵥ a k)) / sampleStdDev y) ^ 2 ≤
      kgSlopeLoss X y (a k) := by
    rw [kgSlopeLoss_eq_quadForm]
    linarith [sq_nonneg (1 - (a k ⬝ᵥ sampleCrossCovVec X y) /
      (√(a k ⬝ᵥ (sampleCovMatrix X *ᵥ a k)) * sampleStdDev y))]
  linarith

private lemma tendsto_quadForm_zero {α : Type*} {l : Filter α} (S : Matrix κ κ ℝ)
    {a : α → κ → ℝ} (ha : Filter.Tendsto a l (nhds 0)) :
    Filter.Tendsto (fun k ↦ a k ⬝ᵥ (S *ᵥ a k)) l (nhds 0) := by
  have hcont : Continuous (fun v : κ → ℝ ↦ v ⬝ᵥ (S *ᵥ v)) := by
    have hform : (fun v : κ → ℝ ↦ v ⬝ᵥ (S *ᵥ v)) =
        fun v ↦ ∑ j : κ, v j * ∑ m : κ, S j m * v m := by
      ext v; rfl
    rw [hform]
    fun_prop
  have h0 : ((0 : κ → ℝ) ⬝ᵥ (S *ᵥ (0 : κ → ℝ))) = 0 := by simp
  simpa only [Function.comp_def, h0] using (hcont.tendsto 0).comp ha

private lemma tendsto_varTerm_one_of_tendsto_zero [Fintype ι] {α : Type*} {l : Filter α}
    (X : Matrix ι κ ℝ) (y : ι → ℝ) {a : α → κ → ℝ} (ha : Filter.Tendsto a l (nhds 0)) :
    Filter.Tendsto (fun k ↦ (1 - √(a k ⬝ᵥ (sampleCovMatrix X *ᵥ a k)) / sampleStdDev y) ^ 2)
      l (nhds 1) := by
  have hq : Filter.Tendsto (fun k ↦ a k ⬝ᵥ (sampleCovMatrix X *ᵥ a k)) l (nhds 0) :=
    tendsto_quadForm_zero (sampleCovMatrix X) ha
  have hsqrt : Filter.Tendsto (fun k ↦ √(a k ⬝ᵥ (sampleCovMatrix X *ᵥ a k))) l (nhds 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hq
  have hdiv : Filter.Tendsto
      (fun k ↦ √(a k ⬝ᵥ (sampleCovMatrix X *ᵥ a k)) / sampleStdDev y) l (nhds 0) := by
    simpa only [zero_div] using hsqrt.div_const (sampleStdDev y)
  have hsub : Filter.Tendsto
      (fun k ↦ 1 - √(a k ⬝ᵥ (sampleCovMatrix X *ᵥ a k)) / sampleStdDev y) l (nhds 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hdiv
  simpa only [one_pow] using hsub.pow 2

/-- Near-origin lower bound on `kgSlopeLoss`: along any sequence `a k → 0`, for every `ε > 0`,
eventually `1 - ε ≤ kgSlopeLoss X y (a k)`. -/
theorem eventually_le_kgSlopeLoss_of_tendsto_zero [Fintype ι] {α : Type*} {l : Filter α}
    (X : Matrix ι κ ℝ) (y : ι → ℝ) {a : α → κ → ℝ} (ha : Filter.Tendsto a l (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in l, 1 - ε ≤ kgSlopeLoss X y (a k) := by
  have hvar := tendsto_varTerm_one_of_tendsto_zero X y ha
  have hev : ∀ᶠ k in l,
      1 - ε < (1 - √(a k ⬝ᵥ (sampleCovMatrix X *ᵥ a k)) / sampleStdDev y) ^ 2 :=
    hvar.eventually (Ioi_mem_nhds (by linarith))
  filter_upwards [hev] with k hk
  rw [kgSlopeLoss_eq_quadForm]
  linarith [sq_nonneg (1 - (a k ⬝ᵥ sampleCrossCovVec X y) /
    (√(a k ⬝ᵥ (sampleCovMatrix X *ᵥ a k)) * sampleStdDev y))]

/-- Origin limit-inferior lower bound (`proof:b2` Case #1): along any filter `l` with `l.NeBot`
and `a → 0`, `1 ≤ Filter.liminf (fun k ↦ kgSlopeLoss X y (a k)) l`. -/
theorem one_le_liminf_kgSlopeLoss_of_tendsto_zero [Fintype ι] {α : Type*} {l : Filter α}
    [l.NeBot] (X : Matrix ι κ ℝ) (y : ι → ℝ) {a : α → κ → ℝ}
    (ha : Filter.Tendsto a l (nhds 0)) :
    1 ≤ Filter.liminf (fun k ↦ kgSlopeLoss X y (a k)) l := by
  have hcob : Filter.IsCoboundedUnder (· ≥ ·) l (fun k ↦ kgSlopeLoss X y (a k)) := by
    have hvar := tendsto_varTerm_one_of_tendsto_zero X y ha
    have hev : ∀ᶠ k in l, kgSlopeLoss X y (a k) ≤ 6 := by
      filter_upwards [hvar.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))] with k hk
      have hρ : |empiricalCorrelation (linearPred X (a k) (kgInterceptFor X y (a k))) y| ≤ 1 :=
        abs_empiricalCorrelation_le_one _ _
      have hρ_le : (1 - empiricalCorrelation (linearPred X (a k) (kgInterceptFor X y (a k))) y) ^
          2 ≤ 4 := by
        have habs := abs_le.mp hρ
        nlinarith
      rw [kgSlopeLoss_def, sampleStdDev_linearPred]
      linarith
    exact (Filter.isBoundedUnder_of_eventually_le hev).isCoboundedUnder_flip
  by_contra hlt
  push Not at hlt
  set L := Filter.liminf (fun k ↦ kgSlopeLoss X y (a k)) l
  have hε : 0 < (1 - L) / 2 := by linarith
  have hle : ∀ᶠ k in l, (1 + L) / 2 ≤ kgSlopeLoss X y (a k) := by
    filter_upwards [eventually_le_kgSlopeLoss_of_tendsto_zero X y ha hε] with k hk
    linarith
  have hge : (1 + L) / 2 ≤ L := Filter.le_liminf_of_le hcob hle
  linarith

end RayleighAndLimits

/-! ### Covariance Inner-Product Cauchy--Schwarz and Case #1 Global Optimality ($s \neq 0$) -/

section NonzeroCrossCov

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Covariance bilinear form identity:
$a^{\mathsf{T}} S b = |\iota|^{-1} (X_{\mathrm{c}} a) \cdot (X_{\mathrm{c}} b)$. -/
theorem dotProduct_sampleCovMatrix_mulVec_eq (X : Matrix ι κ ℝ) (a b : κ → ℝ) :
    a ⬝ᵥ (sampleCovMatrix X *ᵥ b) =
      ((Fintype.card ι : ℝ))⁻¹ * ((centerCols X *ᵥ a) ⬝ᵥ (centerCols X *ᵥ b)) := by
  rw [sampleCovMatrix_def, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, ← Matrix.mulVec_mulVec,
    Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Covariance-weighted Cauchy--Schwarz inequality
$a^{\mathsf{T}} S b \le \sqrt{a^{\mathsf{T}} S a}\,\sqrt{b^{\mathsf{T}} S b}$. -/
theorem dotProduct_sampleCovMatrix_mulVec_le (X : Matrix ι κ ℝ) (a b : κ → ℝ) :
    a ⬝ᵥ (sampleCovMatrix X *ᵥ b) ≤
      √(a ⬝ᵥ (sampleCovMatrix X *ᵥ a)) * √(b ⬝ᵥ (sampleCovMatrix X *ᵥ b)) := by
  have hn_nn : 0 ≤ ((Fintype.card ι : ℝ))⁻¹ := inv_nonneg.mpr (Nat.cast_nonneg _)
  rw [dotProduct_sampleCovMatrix_mulVec_eq X a b, dotProduct_sampleCovMatrix_mulVec_eq X a a,
    dotProduct_sampleCovMatrix_mulVec_eq X b b, Real.sqrt_mul hn_nn, Real.sqrt_mul hn_nn]
  have hmul :
      (√((Fintype.card ι : ℝ))⁻¹ * √((centerCols X *ᵥ a) ⬝ᵥ (centerCols X *ᵥ a))) *
        (√((Fintype.card ι : ℝ))⁻¹ * √((centerCols X *ᵥ b) ⬝ᵥ (centerCols X *ᵥ b))) =
      ((Fintype.card ι : ℝ))⁻¹ *
        (√(∑ i : ι, (centerCols X *ᵥ a) i ^ 2) * √(∑ i : ι, (centerCols X *ᵥ b) i ^ 2)) := by
    have hsq : √((Fintype.card ι : ℝ))⁻¹ * √((Fintype.card ι : ℝ))⁻¹ =
        ((Fintype.card ι : ℝ))⁻¹ := Real.mul_self_sqrt hn_nn
    have hda : (centerCols X *ᵥ a) ⬝ᵥ (centerCols X *ᵥ a) =
        ∑ i : ι, (centerCols X *ᵥ a) i ^ 2 := by
      simp [dotProduct, sq]
    have hdb : (centerCols X *ᵥ b) ⬝ᵥ (centerCols X *ᵥ b) =
        ∑ i : ι, (centerCols X *ᵥ b) i ^ 2 := by
      simp [dotProduct, sq]
    rw [hda, hdb]
    calc
      (√((Fintype.card ι : ℝ))⁻¹ * √(∑ i : ι, (centerCols X *ᵥ a) i ^ 2)) *
          (√((Fintype.card ι : ℝ))⁻¹ * √(∑ i : ι, (centerCols X *ᵥ b) i ^ 2))
        = (√((Fintype.card ι : ℝ))⁻¹ * √((Fintype.card ι : ℝ))⁻¹) *
            (√(∑ i : ι, (centerCols X *ᵥ a) i ^ 2) * √(∑ i : ι, (centerCols X *ᵥ b) i ^ 2)) := by
          ring
      _ = ((Fintype.card ι : ℝ))⁻¹ *
            (√(∑ i : ι, (centerCols X *ᵥ a) i ^ 2) * √(∑ i : ι, (centerCols X *ᵥ b) i ^ 2)) := by
          rw [hsq]
  rw [hmul]
  refine mul_le_mul_of_nonneg_left ?_ hn_nn
  exact (le_abs_self _).trans
    (abs_sum_mul_le_sqrt_sum_sq_mul (centerCols X *ᵥ a) (centerCols X *ᵥ b))

/-- Positive-scalar equality characterization in the covariance-weighted Cauchy--Schwarz inequality:
under full column rank of `X` and `(fun _ ↦ 1) ∉ Set.range X.mulVec`, for nonzero `a, b : κ → ℝ`,
$a^{\mathsf{T}} S b = \sqrt{a^{\mathsf{T}} S a}\,\sqrt{b^{\mathsf{T}} S b}$ holds if and only if
`a = c • b` for some `c > 0`. -/
theorem dotProduct_sampleCovMatrix_mulVec_eq_iff {X : Matrix ι κ ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    {a b : κ → ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ⬝ᵥ (sampleCovMatrix X *ᵥ b) =
        √(a ⬝ᵥ (sampleCovMatrix X *ᵥ a)) * √(b ⬝ᵥ (sampleCovMatrix X *ᵥ b)) ↔
      ∃ c : ℝ, 0 < c ∧ a = c • b := by
  have : Nonempty ι := nonempty_of_ones_not_mem_range h1
  have hn_pos : (0 : ℝ) < ((Fintype.card ι : ℝ))⁻¹ :=
    inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)
  have hinj := injective_centerCols hX h1
  have hca : centerCols X *ᵥ a ≠ 0 := fun h0 ↦ ha (hinj (h0.trans (Matrix.mulVec_zero _).symm))
  have hcb : centerCols X *ᵥ b ≠ 0 := fun h0 ↦ hb (hinj (h0.trans (Matrix.mulVec_zero _).symm))
  rw [dotProduct_sampleCovMatrix_mulVec_eq X a b, dotProduct_sampleCovMatrix_mulVec_eq X a a,
    dotProduct_sampleCovMatrix_mulVec_eq X b b, Real.sqrt_mul hn_pos.le, Real.sqrt_mul hn_pos.le]
  have hda : (centerCols X *ᵥ a) ⬝ᵥ (centerCols X *ᵥ a) =
      ∑ i : ι, (centerCols X *ᵥ a) i ^ 2 := by
    simp [dotProduct, sq]
  have hdb : (centerCols X *ᵥ b) ⬝ᵥ (centerCols X *ᵥ b) =
      ∑ i : ι, (centerCols X *ᵥ b) i ^ 2 := by
    simp [dotProduct, sq]
  have hsq : √((Fintype.card ι : ℝ))⁻¹ * √((Fintype.card ι : ℝ))⁻¹ =
      ((Fintype.card ι : ℝ))⁻¹ := Real.mul_self_sqrt hn_pos.le
  have hrhs :
      (√((Fintype.card ι : ℝ))⁻¹ * √((centerCols X *ᵥ a) ⬝ᵥ (centerCols X *ᵥ a))) *
        (√((Fintype.card ι : ℝ))⁻¹ * √((centerCols X *ᵥ b) ⬝ᵥ (centerCols X *ᵥ b))) =
      ((Fintype.card ι : ℝ))⁻¹ *
        (√(∑ i : ι, (centerCols X *ᵥ a) i ^ 2) * √(∑ i : ι, (centerCols X *ᵥ b) i ^ 2)) := by
    rw [hda, hdb]
    calc
      (√((Fintype.card ι : ℝ))⁻¹ * √(∑ i : ι, (centerCols X *ᵥ a) i ^ 2)) *
          (√((Fintype.card ι : ℝ))⁻¹ * √(∑ i : ι, (centerCols X *ᵥ b) i ^ 2))
        = (√((Fintype.card ι : ℝ))⁻¹ * √((Fintype.card ι : ℝ))⁻¹) *
            (√(∑ i : ι, (centerCols X *ᵥ a) i ^ 2) * √(∑ i : ι, (centerCols X *ᵥ b) i ^ 2)) := by
          ring
      _ = ((Fintype.card ι : ℝ))⁻¹ *
            (√(∑ i : ι, (centerCols X *ᵥ a) i ^ 2) * √(∑ i : ι, (centerCols X *ᵥ b) i ^ 2)) := by
          rw [hsq]
  rw [hrhs, mul_right_inj' hn_pos.ne']
  change (∑ i : ι, (centerCols X *ᵥ a) i * (centerCols X *ᵥ b) i) =
      √(∑ i : ι, (centerCols X *ᵥ a) i ^ 2) * √(∑ i : ι, (centerCols X *ᵥ b) i ^ 2) ↔ _
  rw [dotProduct_eq_sqrt_sum_sq_mul_iff]
  simp only [hca, hcb, false_or]
  refine exists_congr fun c ↦ and_congr_right fun _ ↦ ?_
  rw [← Matrix.mulVec_smul]
  exact ⟨fun h ↦ hinj h, fun h ↦ by rw [h]⟩

variable [DecidableEq κ]

/-- Variance-inflation factor lower bound `1 ≤ sampleStdDev y / olsStdDev X y` whenever
`sampleCrossCovVec X y ≠ 0`. -/
theorem one_le_sampleStdDev_div_olsStdDev {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (hs : sampleCrossCovVec X y ≠ 0) :
    1 ≤ sampleStdDev y / olsStdDev X y :=
  (one_le_div ((olsStdDev_pos_iff hX h1 y).mpr hs)).mpr (olsStdDev_le_sampleStdDev hX h1 y)

/-- Nonvanishing of `kgSlopeVec X y` whenever `sampleCrossCovVec X y ≠ 0`. -/
theorem kgSlopeVec_ne_zero {X : Matrix ι κ ℝ} {y : ι → ℝ} (hX : Function.Injective X.mulVec)
    (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec) (hs : sampleCrossCovVec X y ≠ 0) :
    kgSlopeVec X y ≠ 0 := by
  have hσ_ols : 0 < olsStdDev X y := (olsStdDev_pos_iff hX h1 y).mpr hs
  have hσ_y : 0 < sampleStdDev y :=
    (sampleStdDev_pos_iff_sampleVariance_pos y).mpr
      (sampleVariance_pos_of_sampleCrossCovVec_ne_zero hs)
  have ha_ols : olsSlopeVec X y ≠ 0 := by
    rwa [ne_eq, olsSlopeVec_eq_zero_iff hX h1]
  rw [kgSlopeVec_def]
  exact smul_ne_zero (div_pos hσ_y hσ_ols).ne' ha_ols

/-- OLS normal-equation form of the linear-model correlation (`eq:correlation_for_proof_B2`):
$\rho(X a + b \mathbf{1}, y) = (a^{\mathsf{T}} S \hat{a}_{\mathrm{OLS}}) /
(\sqrt{a^{\mathsf{T}} S a}\,\sigma(y))$. -/
theorem empiricalCorrelation_linearPred_eq_ols {X : Matrix ι κ ℝ} (hX : Function.Injective X.mulVec)
    (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec) (y : ι → ℝ) (a : κ → ℝ) (b : ℝ) :
    empiricalCorrelation (linearPred X a b) y =
      (a ⬝ᵥ (sampleCovMatrix X *ᵥ olsSlopeVec X y)) /
        (√(a ⬝ᵥ (sampleCovMatrix X *ᵥ a)) * sampleStdDev y) := by
  rw [empiricalCorrelation_linearPred,
    sampleCrossCovVec_eq_sampleCovMatrix_mulVec_olsSlopeVec hX h1]

/-- Cauchy--Schwarz bound against the OLS slope vector (`eq:CS_inequality_proof_KG_estimates`):
$a^{\mathsf{T}} S \hat{a}_{\mathrm{OLS}} \le \sqrt{a^{\mathsf{T}} S a}\,\sigma_{\mathrm{OLS}}$. -/
theorem dotProduct_sampleCovMatrix_olsSlopeVec_le (X : Matrix ι κ ℝ) (y : ι → ℝ) (a : κ → ℝ) :
    a ⬝ᵥ (sampleCovMatrix X *ᵥ olsSlopeVec X y) ≤
      √(a ⬝ᵥ (sampleCovMatrix X *ᵥ a)) * olsStdDev X y := by
  rw [olsStdDev_eq_sqrt_quadForm]
  exact dotProduct_sampleCovMatrix_mulVec_le X a (olsSlopeVec X y)

/-- Equality characterization in `dotProduct_sampleCovMatrix_olsSlopeVec_le`: for `a ≠ 0` and
`sampleCrossCovVec X y ≠ 0`, equality holds if and only if `a = c • olsSlopeVec X y` with `c > 0`.
-/
theorem dotProduct_sampleCovMatrix_olsSlopeVec_eq_iff {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (hs : sampleCrossCovVec X y ≠ 0) {a : κ → ℝ} (ha : a ≠ 0) :
    a ⬝ᵥ (sampleCovMatrix X *ᵥ olsSlopeVec X y) =
        √(a ⬝ᵥ (sampleCovMatrix X *ᵥ a)) * olsStdDev X y ↔
      ∃ c : ℝ, 0 < c ∧ a = c • olsSlopeVec X y := by
  rw [olsStdDev_eq_sqrt_quadForm]
  have ha_ols : olsSlopeVec X y ≠ 0 := by rwa [ne_eq, olsSlopeVec_eq_zero_iff hX h1]
  exact dotProduct_sampleCovMatrix_mulVec_eq_iff hX h1 ha ha_ols

/-- For every nonzero slope vector `a ≠ 0`, the linear-model correlation with `y` is bounded above
by `olsCorr X y`. -/
theorem empiricalCorrelation_linearPred_le_olsCorr {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (hs : sampleCrossCovVec X y ≠ 0) {a : κ → ℝ} (ha : a ≠ 0) (b : ℝ) :
    empiricalCorrelation (linearPred X a b) y ≤ olsCorr X y := by
  have hσa : 0 < √(a ⬝ᵥ (sampleCovMatrix X *ᵥ a)) := by
    rw [← sampleStdDev_linearPred X a b]
    exact (sampleStdDev_linearPred_pos_iff hX h1 a b).mpr ha
  have hσy : 0 < sampleStdDev y :=
    (sampleStdDev_pos_iff_sampleVariance_pos y).mpr
      (sampleVariance_pos_of_sampleCrossCovVec_ne_zero hs)
  rw [empiricalCorrelation_linearPred_eq_ols hX h1, olsCorr_eq_div hX h1 hs,
    div_le_div_iff₀ (mul_pos hσa hσy) hσy]
  have hcs := dotProduct_sampleCovMatrix_olsSlopeVec_le X y a
  nlinarith

/-- For `a ≠ 0` and `sampleCrossCovVec X y ≠ 0`, `empiricalCorrelation (linearPred X a b) y` attains
the upper bound `olsCorr X y` if and only if `a = c • olsSlopeVec X y` for some `c > 0`. -/
theorem empiricalCorrelation_linearPred_eq_olsCorr_iff {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (hs : sampleCrossCovVec X y ≠ 0) {a : κ → ℝ} (ha : a ≠ 0) (b : ℝ) :
    empiricalCorrelation (linearPred X a b) y = olsCorr X y ↔
      ∃ c : ℝ, 0 < c ∧ a = c • olsSlopeVec X y := by
  have hσa : 0 < √(a ⬝ᵥ (sampleCovMatrix X *ᵥ a)) := by
    rw [← sampleStdDev_linearPred X a b]
    exact (sampleStdDev_linearPred_pos_iff hX h1 a b).mpr ha
  have hσy : 0 < sampleStdDev y :=
    (sampleStdDev_pos_iff_sampleVariance_pos y).mpr
      (sampleVariance_pos_of_sampleCrossCovVec_ne_zero hs)
  rw [empiricalCorrelation_linearPred_eq_ols hX h1, olsCorr_eq_div hX h1 hs,
    div_eq_div_iff (mul_pos hσa hσy).ne' hσy.ne', ← dotProduct_sampleCovMatrix_olsSlopeVec_eq_iff
      hX h1 hs ha]
  constructor <;> intro h
  · exact mul_right_cancel₀ hσy.ne' (by linarith)
  · rw [h]; ring

/-- Lower bound `(1 - olsCorr X y) ^ 2 ≤ kgSlopeLoss X y a` for every nonzero slope vector `a ≠ 0`.
-/
theorem one_sub_olsCorr_sq_le_kgSlopeLoss {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (hs : sampleCrossCovVec X y ≠ 0) {a : κ → ℝ} (ha : a ≠ 0) :
    (1 - olsCorr X y) ^ 2 ≤ kgSlopeLoss X y a := by
  have hρ_le := empiricalCorrelation_linearPred_le_olsCorr hX h1 hs ha (kgInterceptFor X y a)
  have hols_le : olsCorr X y ≤ 1 := olsCorr_le_one X y
  have hcorr_sq : (1 - olsCorr X y) ^ 2 ≤
      (1 - empiricalCorrelation (linearPred X a (kgInterceptFor X y a)) y) ^ 2 := by
    nlinarith
  rw [kgSlopeLoss_def]
  linarith [sq_nonneg (1 - sampleStdDev (linearPred X a (kgInterceptFor X y a)) / sampleStdDev y)]

/-- Lower bound `(1 - olsCorr X y) ^ 2 ≤ klingGuptaLoss (linearPred X a b) y` for every nonzero
slope vector `a ≠ 0` and any intercept `b`. -/
theorem one_sub_olsCorr_sq_le_klingGuptaLoss {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (hs : sampleCrossCovVec X y ≠ 0) {a : κ → ℝ} (ha : a ≠ 0) (b : ℝ) :
    (1 - olsCorr X y) ^ 2 ≤ klingGuptaLoss (linearPred X a b) y :=
  (one_sub_olsCorr_sq_le_kgSlopeLoss hX h1 hs ha).trans
    (kgSlopeLoss_le_klingGuptaLoss_linearPred X y a b)

/-- Mean alignment of multiple-predictor Kling--Gupta training predictions:
`sampleMean (kgTrainPred X y) = sampleMean y`. -/
theorem sampleMean_kgTrainPred (X : Matrix ι κ ℝ) (y : ι → ℝ) :
    sampleMean (kgTrainPred X y) = sampleMean y :=
  sampleMean_linearPred_kgInterceptFor X y (kgSlopeVec X y)

/-- Standard-deviation replication of `kgTrainPred X y` when `sampleCrossCovVec X y ≠ 0`:
`sampleStdDev (kgTrainPred X y) = sampleStdDev y`. -/
theorem sampleStdDev_kgTrainPred {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (hs : sampleCrossCovVec X y ≠ 0) :
    sampleStdDev (kgTrainPred X y) = sampleStdDev y := by
  have hσ_ols : 0 < olsStdDev X y := (olsStdDev_pos_iff hX h1 y).mpr hs
  have hσ_y : 0 ≤ sampleStdDev y := sampleStdDev_nonneg y
  have hc_nn : 0 ≤ sampleStdDev y / olsStdDev X y := div_nonneg hσ_y hσ_ols.le
  rw [kgTrainPred_def, sampleStdDev_linearPred, kgSlopeVec_def, Matrix.mulVec_smul,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq,
    ← olsStdDev_sq, ← mul_pow, Real.sqrt_sq (mul_nonneg hc_nn hσ_ols.le),
    div_mul_cancel₀ _ hσ_ols.ne']

/-- Correlation preservation of `kgTrainPred X y` when `sampleCrossCovVec X y ≠ 0`:
`empiricalCorrelation (kgTrainPred X y) y = olsCorr X y`. -/
theorem empiricalCorrelation_kgTrainPred {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (hs : sampleCrossCovVec X y ≠ 0) :
    empiricalCorrelation (kgTrainPred X y) y = olsCorr X y := by
  have hσ_ols : 0 < olsStdDev X y := (olsStdDev_pos_iff hX h1 y).mpr hs
  have hσ_y : 0 < sampleStdDev y :=
    (sampleStdDev_pos_iff_sampleVariance_pos y).mpr
      (sampleVariance_pos_of_sampleCrossCovVec_ne_zero hs)
  rw [kgTrainPred_def, empiricalCorrelation_linearPred_eq_olsCorr_iff hX h1 hs
    (kgSlopeVec_ne_zero hX h1 hs)]
  exact ⟨sampleStdDev y / olsStdDev X y, div_pos hσ_y hσ_ols, rfl⟩

/-- Exact value `klingGuptaLoss (kgTrainPred X y) y = (1 - olsCorr X y) ^ 2` when
`sampleMean y ≠ 0` and `sampleCrossCovVec X y ≠ 0`. -/
theorem klingGuptaLoss_kgTrainPred {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (hy_mean : sampleMean y ≠ 0) (hs : sampleCrossCovVec X y ≠ 0) :
    klingGuptaLoss (kgTrainPred X y) y = (1 - olsCorr X y) ^ 2 := by
  have hσ_y : 0 < sampleStdDev y :=
    (sampleStdDev_pos_iff_sampleVariance_pos y).mpr
      (sampleVariance_pos_of_sampleCrossCovVec_ne_zero hs)
  rw [klingGuptaLoss_eq_sum_sq, sampleMean_kgTrainPred, div_self hy_mean,
    sampleStdDev_kgTrainPred hX h1 hs, div_self hσ_y.ne',
    empiricalCorrelation_kgTrainPred hX h1 hs]
  ring

/-- Strict separation from the origin limit inferior: when `sampleMean y ≠ 0` and
`sampleCrossCovVec X y ≠ 0`, `klingGuptaLoss (kgTrainPred X y) y < 1`. -/
theorem klingGuptaLoss_kgTrainPred_lt_one {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (hy_mean : sampleMean y ≠ 0) (hs : sampleCrossCovVec X y ≠ 0) :
    klingGuptaLoss (kgTrainPred X y) y < 1 := by
  rw [klingGuptaLoss_kgTrainPred hX h1 hy_mean hs]
  have hpos := olsCorr_pos hX h1 hs
  have hle := olsCorr_le_one X y
  nlinarith

/-- Global optimality and uniqueness for Case #1 (`sampleCrossCovVec X y ≠ 0`, Proof B.2 (i)):
for `θ : (κ → ℝ) × ℝ` with `θ.1 ≠ 0`, `θ` minimizes `klingGuptaLoss` on `{θ' | θ'.1 ≠ 0}` if and
only if `θ = (kgSlopeVec X y, kgInterceptVal X y)`. -/
theorem isMinOn_klingGuptaLoss_linearPred_iff_eq_kg {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (hy_mean : sampleMean y ≠ 0) (hs : sampleCrossCovVec X y ≠ 0)
    {θ : (κ → ℝ) × ℝ} (hθ : θ.1 ≠ 0) :
    IsMinOn (fun θ' : (κ → ℝ) × ℝ ↦ klingGuptaLoss (linearPred X θ'.1 θ'.2) y)
      {θ' | θ'.1 ≠ 0} θ ↔
      θ = (kgSlopeVec X y, kgInterceptVal X y) := by
  have : Nonempty ι := nonempty_of_ones_not_mem_range h1
  have hσ_ols : 0 < olsStdDev X y := (olsStdDev_pos_iff hX h1 y).mpr hs
  have hσ_y : 0 < sampleStdDev y :=
    (sampleStdDev_pos_iff_sampleVariance_pos y).mpr
      (sampleVariance_pos_of_sampleCrossCovVec_ne_zero hs)
  have hkg_mem : (kgSlopeVec X y, kgInterceptVal X y) ∈ {θ' : (κ → ℝ) × ℝ | θ'.1 ≠ 0} :=
    kgSlopeVec_ne_zero hX h1 hs
  constructor
  · intro hmin
    have hle : klingGuptaLoss (linearPred X θ.1 θ.2) y ≤ (1 - olsCorr X y) ^ 2 := by
      have hcmp := hmin hkg_mem
      change klingGuptaLoss (linearPred X θ.1 θ.2) y ≤ klingGuptaLoss (kgTrainPred X y) y at hcmp
      rwa [klingGuptaLoss_kgTrainPred hX h1 hy_mean hs] at hcmp
    have hge := one_sub_olsCorr_sq_le_klingGuptaLoss hX h1 hs hθ θ.2
    have heq : klingGuptaLoss (linearPred X θ.1 θ.2) y = (1 - olsCorr X y) ^ 2 :=
      le_antisymm hle hge
    have hρ_le := empiricalCorrelation_linearPred_le_olsCorr hX h1 hs hθ θ.2
    have hols_le : olsCorr X y ≤ 1 := olsCorr_le_one X y
    have hcorr_sq_ge : (1 - olsCorr X y) ^ 2 ≤
        (1 - empiricalCorrelation (linearPred X θ.1 θ.2) y) ^ 2 := by
      nlinarith
    have hloss_exp : klingGuptaLoss (linearPred X θ.1 θ.2) y =
        (1 - sampleMean (linearPred X θ.1 θ.2) / sampleMean y) ^ 2 +
          (1 - sampleStdDev (linearPred X θ.1 θ.2) / sampleStdDev y) ^ 2 +
          (1 - empiricalCorrelation (linearPred X θ.1 θ.2) y) ^ 2 :=
      klingGuptaLoss_eq_sum_sq _ _
    have hbias0 : (1 - sampleMean (linearPred X θ.1 θ.2) / sampleMean y) ^ 2 = 0 := by
      nlinarith [sq_nonneg (1 - sampleMean (linearPred X θ.1 θ.2) / sampleMean y),
        sq_nonneg (1 - sampleStdDev (linearPred X θ.1 θ.2) / sampleStdDev y)]
    have hvar0 : (1 - sampleStdDev (linearPred X θ.1 θ.2) / sampleStdDev y) ^ 2 = 0 := by
      nlinarith [sq_nonneg (1 - sampleMean (linearPred X θ.1 θ.2) / sampleMean y),
        sq_nonneg (1 - sampleStdDev (linearPred X θ.1 θ.2) / sampleStdDev y)]
    have hcorr_sq_eq : (1 - empiricalCorrelation (linearPred X θ.1 θ.2) y) ^ 2 =
        (1 - olsCorr X y) ^ 2 := by
      nlinarith [sq_nonneg (1 - sampleMean (linearPred X θ.1 θ.2) / sampleMean y),
        sq_nonneg (1 - sampleStdDev (linearPred X θ.1 θ.2) / sampleStdDev y)]
    have hρ_eq : empiricalCorrelation (linearPred X θ.1 θ.2) y = olsCorr X y := by
      nlinarith
    obtain ⟨c, hc_pos, hθ1_eq⟩ :=
      (empiricalCorrelation_linearPred_eq_olsCorr_iff hX h1 hs hθ θ.2).mp hρ_eq
    have hstd_eq : sampleStdDev (linearPred X θ.1 θ.2) = sampleStdDev y := by
      have hv : 1 - sampleStdDev (linearPred X θ.1 θ.2) / sampleStdDev y = 0 :=
        sq_eq_zero_iff.mp hvar0
      exact (div_eq_one_iff_eq hσ_y.ne').mp (sub_eq_zero.mp hv).symm
    have hstd_scale : sampleStdDev (linearPred X θ.1 θ.2) = c * olsStdDev X y := by
      rw [sampleStdDev_linearPred, hθ1_eq, Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, ← mul_assoc, ← sq, ← olsStdDev_sq, ← mul_pow,
        Real.sqrt_sq (mul_nonneg hc_pos.le hσ_ols.le)]
    have hc_eq : c = sampleStdDev y / olsStdDev X y :=
      (eq_div_iff hσ_ols.ne').mpr (hstd_scale.symm.trans hstd_eq)
    have hθ1 : θ.1 = kgSlopeVec X y := by
      rw [hθ1_eq, hc_eq, kgSlopeVec_def]
    have hmean_eq : sampleMean (linearPred X θ.1 θ.2) = sampleMean y := by
      have hb : 1 - sampleMean (linearPred X θ.1 θ.2) / sampleMean y = 0 :=
        sq_eq_zero_iff.mp hbias0
      exact (div_eq_one_iff_eq hy_mean).mp (sub_eq_zero.mp hb).symm
    rw [sampleMean_linearPred, hθ1] at hmean_eq
    have hθ2 : θ.2 = kgInterceptVal X y := by
      rw [kgInterceptVal_def, kgInterceptFor_def]
      linarith
    exact Prod.ext hθ1 hθ2
  · rintro rfl θ' hθ'
    change klingGuptaLoss (kgTrainPred X y) y ≤ klingGuptaLoss (linearPred X θ'.1 θ'.2) y
    rw [klingGuptaLoss_kgTrainPred hX h1 hy_mean hs]
    exact one_sub_olsCorr_sq_le_klingGuptaLoss hX h1 hs hθ' θ'.2

/-- Equivalence for maximizing `klingGuptaEfficiency` in Case #1 (`sampleCrossCovVec X y ≠ 0`). -/
theorem isMaxOn_klingGuptaEfficiency_linearPred_iff_eq_kg {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (hy_mean : sampleMean y ≠ 0) (hs : sampleCrossCovVec X y ≠ 0)
    {θ : (κ → ℝ) × ℝ} (hθ : θ.1 ≠ 0) :
    IsMaxOn (fun θ' : (κ → ℝ) × ℝ ↦ klingGuptaEfficiency (linearPred X θ'.1 θ'.2) y)
      {θ' | θ'.1 ≠ 0} θ ↔
      θ = (kgSlopeVec X y, kgInterceptVal X y) :=
  (isMinOn_klingGuptaLoss_iff_isMaxOn_klingGuptaEfficiency
      (M := fun θ' : (κ → ℝ) × ℝ ↦ linearPred X θ'.1 θ'.2)).symm.trans
    (isMinOn_klingGuptaLoss_linearPred_iff_eq_kg hX h1 hy_mean hs hθ)

/-- Characterization of `IsKgMinimizer X y θ` when `sampleCrossCovVec X y ≠ 0`. -/
theorem isKgMinimizer_iff_eq_kg {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (hy_mean : sampleMean y ≠ 0) (hs : sampleCrossCovVec X y ≠ 0) (θ : (κ → ℝ) × ℝ) :
    IsKgMinimizer X y θ ↔ θ = (kgSlopeVec X y, kgInterceptVal X y) := by
  rw [isKgMinimizer_iff]
  constructor
  · rintro ⟨hθ, hmin⟩
    exact (isMinOn_klingGuptaLoss_linearPred_iff_eq_kg hX h1 hy_mean hs hθ).mp hmin
  · rintro rfl
    exact ⟨kgSlopeVec_ne_zero hX h1 hs,
      (isMinOn_klingGuptaLoss_linearPred_iff_eq_kg hX h1 hy_mean hs
        (kgSlopeVec_ne_zero hX h1 hs)).mpr rfl⟩

end NonzeroCrossCov

/-! ### Case #2: Zero Cross-Covariance Ellipsoid and Origin Limit ($s = 0$) -/

section ZeroCrossCov

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- When `sampleCrossCovVec X y = 0`, every linear model prediction has zero empirical correlation
with `y`. -/
theorem empiricalCorrelation_linearPred_of_sampleCrossCovVec_eq_zero {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hs : sampleCrossCovVec X y = 0) (a : κ → ℝ) (b : ℝ) :
    empiricalCorrelation (linearPred X a b) y = 0 := by
  rw [empiricalCorrelation_linearPred, hs, dotProduct_zero, zero_div]

/-- When `sampleCrossCovVec X y = 0`, `kgSlopeLoss X y a` simplifies to
`(1 - sampleStdDev (linearPred X a b) / sampleStdDev y) ^ 2 + 1` for every intercept `b`. -/
theorem kgSlopeLoss_of_sampleCrossCovVec_eq_zero {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hs : sampleCrossCovVec X y = 0) (a : κ → ℝ) (b : ℝ) :
    kgSlopeLoss X y a = (1 - sampleStdDev (linearPred X a b) / sampleStdDev y) ^ 2 + 1 := by
  rw [kgSlopeLoss_def, empiricalCorrelation_linearPred_of_sampleCrossCovVec_eq_zero hs,
    sampleStdDev_linearPred, sampleStdDev_linearPred]
  ring

/-- Global lower bound `1 ≤ klingGuptaLoss (linearPred X a b) y` when
`sampleCrossCovVec X y = 0`. -/
theorem one_le_klingGuptaLoss_linearPred_of_sampleCrossCovVec_eq_zero {X : Matrix ι κ ℝ}
    {y : ι → ℝ} (hs : sampleCrossCovVec X y = 0) (a : κ → ℝ) (b : ℝ) :
    1 ≤ klingGuptaLoss (linearPred X a b) y := by
  have hle := kgSlopeLoss_le_klingGuptaLoss_linearPred X y a b
  rw [kgSlopeLoss_of_sampleCrossCovVec_eq_zero hs a b] at hle
  linarith [sq_nonneg (1 - sampleStdDev (linearPred X a b) / sampleStdDev y)]

/-- Existence of a slope vector on the covariance ellipsoid
$a^{\mathsf{T}} S a = \sigma^2(y)$ whenever `κ` is nonempty, `X` has full column rank with
`(fun _ ↦ 1) ∉ Set.range X.mulVec`, and `0 < sampleVariance y`. -/
theorem exists_kg_ellipsoid_minimizer [Nonempty κ] {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (hy_var : 0 < sampleVariance y) :
    ∃ a : κ → ℝ, a ≠ 0 ∧ a ⬝ᵥ (sampleCovMatrix X *ᵥ a) = sampleVariance y := by
  classical
  let j₀ : κ := Classical.arbitrary κ
  let e : κ → ℝ := Pi.single j₀ 1
  have he_ne : e ≠ 0 := by
    intro h0
    have := congrFun h0 j₀
    simp [e] at this
  have hq_pos : 0 < e ⬝ᵥ (sampleCovMatrix X *ᵥ e) := by
    simpa using (posDef_sampleCovMatrix hX h1).dotProduct_mulVec_pos he_ne
  let c : ℝ := √(sampleVariance y) / √(e ⬝ᵥ (sampleCovMatrix X *ᵥ e))
  have hc_pos : 0 < c := div_pos (Real.sqrt_pos.mpr hy_var) (Real.sqrt_pos.mpr hq_pos)
  refine ⟨c • e, smul_ne_zero hc_pos.ne' he_ne, ?_⟩
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc,
    ← sq]
  simp only [c, div_pow, Real.sq_sqrt hy_var.le, Real.sq_sqrt hq_pos.le]
  exact div_mul_cancel₀ _ hq_pos.ne'

/-- Any point on the covariance ellipsoid with mean-aligning intercept achieves
`klingGuptaLoss = 1` when `sampleCrossCovVec X y = 0`, `sampleMean y ≠ 0`, and
`0 < sampleVariance y`. -/
theorem klingGuptaLoss_linearPred_eq_one_of_ellipsoid {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hy_mean : sampleMean y ≠ 0) (hy_var : 0 < sampleVariance y)
    (hs : sampleCrossCovVec X y = 0) {a : κ → ℝ}
    (hell : a ⬝ᵥ (sampleCovMatrix X *ᵥ a) = sampleVariance y) :
    klingGuptaLoss (linearPred X a (kgInterceptFor X y a)) y = 1 := by
  have hσy : 0 < sampleStdDev y := (sampleStdDev_pos_iff_sampleVariance_pos y).mpr hy_var
  rw [klingGuptaLoss_linearPred_kgInterceptFor hy_mean,
    kgSlopeLoss_of_sampleCrossCovVec_eq_zero hs a (kgInterceptFor X y a), sampleStdDev_linearPred,
    hell, ← sampleStdDev_def, div_self hσy.ne']
  norm_num

/-- Ellipsoid characterization of Case #2 (`sampleCrossCovVec X y = 0`, Proof B.2 (ii),
`eq:kg_ellipsoid_condition` and `eq:KG_ellipsoid`): for `θ : (κ → ℝ) × ℝ` with `θ.1 ≠ 0`, `θ`
minimizes `klingGuptaLoss` on `{θ' | θ'.1 ≠ 0}` if and only if
`θ.1 ⬝ᵥ (sampleCovMatrix X *ᵥ θ.1) = sampleVariance y` and `θ.2 = kgInterceptFor X y θ.1`. -/
theorem isMinOn_klingGuptaLoss_linearPred_iff_ellipsoid {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (hy_mean : sampleMean y ≠ 0) (hy_var : 0 < sampleVariance y)
    (hs : sampleCrossCovVec X y = 0) {θ : (κ → ℝ) × ℝ} (hθ : θ.1 ≠ 0) :
    IsMinOn (fun θ' : (κ → ℝ) × ℝ ↦ klingGuptaLoss (linearPred X θ'.1 θ'.2) y)
      {θ' | θ'.1 ≠ 0} θ ↔
      θ.1 ⬝ᵥ (sampleCovMatrix X *ᵥ θ.1) = sampleVariance y ∧ θ.2 = kgInterceptFor X y θ.1 := by
  have : Nonempty ι := nonempty_of_ones_not_mem_range h1
  have : Nonempty κ := by
    obtain ⟨j, _⟩ := Function.ne_iff.mp hθ
    exact ⟨j⟩
  have hσy : 0 < sampleStdDev y := (sampleStdDev_pos_iff_sampleVariance_pos y).mpr hy_var
  constructor
  · intro hmin
    obtain ⟨a₀, ha₀_ne, ha₀_ell⟩ := exists_kg_ellipsoid_minimizer hX h1 hy_var
    have hle : klingGuptaLoss (linearPred X θ.1 θ.2) y ≤ 1 := by
      have hcmp := hmin (a := (a₀, kgInterceptFor X y a₀)) ha₀_ne
      change klingGuptaLoss (linearPred X θ.1 θ.2) y ≤
        klingGuptaLoss (linearPred X a₀ (kgInterceptFor X y a₀)) y at hcmp
      rwa [klingGuptaLoss_linearPred_eq_one_of_ellipsoid hy_mean hy_var hs ha₀_ell] at hcmp
    have hge := one_le_klingGuptaLoss_linearPred_of_sampleCrossCovVec_eq_zero hs θ.1 θ.2
    have heq : klingGuptaLoss (linearPred X θ.1 θ.2) y = 1 := le_antisymm hle hge
    rw [klingGuptaLoss_linearPred_eq_bias_add_kgSlopeLoss, kgeBiasComp_apply,
      kgSlopeLoss_of_sampleCrossCovVec_eq_zero hs θ.1 θ.2] at heq
    have hbias0 : (1 - sampleMean (linearPred X θ.1 θ.2) / sampleMean y) ^ 2 = 0 := by
      nlinarith [sq_nonneg (1 - sampleMean (linearPred X θ.1 θ.2) / sampleMean y),
        sq_nonneg (1 - sampleStdDev (linearPred X θ.1 θ.2) / sampleStdDev y)]
    have hvar0 : (1 - sampleStdDev (linearPred X θ.1 θ.2) / sampleStdDev y) ^ 2 = 0 := by
      nlinarith [sq_nonneg (1 - sampleMean (linearPred X θ.1 θ.2) / sampleMean y),
        sq_nonneg (1 - sampleStdDev (linearPred X θ.1 θ.2) / sampleStdDev y)]
    have hstd_eq : sampleStdDev (linearPred X θ.1 θ.2) = sampleStdDev y := by
      have hv : 1 - sampleStdDev (linearPred X θ.1 θ.2) / sampleStdDev y = 0 :=
        sq_eq_zero_iff.mp hvar0
      exact (div_eq_one_iff_eq hσy.ne').mp (sub_eq_zero.mp hv).symm
    have hell : θ.1 ⬝ᵥ (sampleCovMatrix X *ᵥ θ.1) = sampleVariance y := by
      rw [← sampleVariance_linearPred X θ.1 θ.2, ← sampleStdDev_sq, hstd_eq, sampleStdDev_sq]
    have hmean_eq : sampleMean (linearPred X θ.1 θ.2) = sampleMean y := by
      have hb : 1 - sampleMean (linearPred X θ.1 θ.2) / sampleMean y = 0 :=
        sq_eq_zero_iff.mp hbias0
      exact (div_eq_one_iff_eq hy_mean).mp (sub_eq_zero.mp hb).symm
    rw [sampleMean_linearPred] at hmean_eq
    have hθ2 : θ.2 = kgInterceptFor X y θ.1 := by
      rw [kgInterceptFor_def]
      linarith
    exact ⟨hell, hθ2⟩
  · rintro ⟨hell, hθ2⟩ θ' _
    change klingGuptaLoss (linearPred X θ.1 θ.2) y ≤ klingGuptaLoss (linearPred X θ'.1 θ'.2) y
    rw [hθ2, klingGuptaLoss_linearPred_eq_one_of_ellipsoid hy_mean hy_var hs hell]
    exact one_le_klingGuptaLoss_linearPred_of_sampleCrossCovVec_eq_zero hs θ'.1 θ'.2

/-- Ellipsoid characterization for maximizing `klingGuptaEfficiency` in Case #2
(`sampleCrossCovVec X y = 0`). -/
theorem isMaxOn_klingGuptaEfficiency_linearPred_iff_ellipsoid {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (hy_mean : sampleMean y ≠ 0) (hy_var : 0 < sampleVariance y)
    (hs : sampleCrossCovVec X y = 0) {θ : (κ → ℝ) × ℝ} (hθ : θ.1 ≠ 0) :
    IsMaxOn (fun θ' : (κ → ℝ) × ℝ ↦ klingGuptaEfficiency (linearPred X θ'.1 θ'.2) y)
      {θ' | θ'.1 ≠ 0} θ ↔
      θ.1 ⬝ᵥ (sampleCovMatrix X *ᵥ θ.1) = sampleVariance y ∧ θ.2 = kgInterceptFor X y θ.1 :=
  (isMinOn_klingGuptaLoss_iff_isMaxOn_klingGuptaEfficiency
      (M := fun θ' : (κ → ℝ) × ℝ ↦ linearPred X θ'.1 θ'.2)).symm.trans
    (isMinOn_klingGuptaLoss_linearPred_iff_ellipsoid hX h1 hy_mean hy_var hs hθ)

/-- Unconditional ellipsoid characterization of `IsKgMinimizer X y θ` in Case #2
(`sampleCrossCovVec X y = 0`). -/
theorem isKgMinimizer_iff_ellipsoid {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (hy_mean : sampleMean y ≠ 0) (hy_var : 0 < sampleVariance y)
    (hs : sampleCrossCovVec X y = 0) (θ : (κ → ℝ) × ℝ) :
    IsKgMinimizer X y θ ↔
      θ.1 ⬝ᵥ (sampleCovMatrix X *ᵥ θ.1) = sampleVariance y ∧ θ.2 = kgInterceptFor X y θ.1 := by
  rw [isKgMinimizer_iff]
  constructor
  · rintro ⟨hθ, hmin⟩
    exact (isMinOn_klingGuptaLoss_linearPred_iff_ellipsoid hX h1 hy_mean hy_var hs hθ).mp hmin
  · rintro ⟨hell, hθ2⟩
    have hθ : θ.1 ≠ 0 := by
      intro h0
      rw [h0, Matrix.mulVec_zero, dotProduct_zero] at hell
      exact hy_var.ne hell
    exact ⟨hθ,
      (isMinOn_klingGuptaLoss_linearPred_iff_ellipsoid hX h1 hy_mean hy_var hs hθ).mpr
        ⟨hell, hθ2⟩⟩

/-- Origin limit `= 2` in Case #2 (`proof:b2` (ii.1)--(ii.2)): when `sampleCrossCovVec X y = 0`,
`kgSlopeLoss X y (a k) → 2` along any filter with `a → 0`. -/
theorem tendsto_kgSlopeLoss_two_of_sampleCrossCovVec_eq_zero {α : Type*} {l : Filter α}
    {X : Matrix ι κ ℝ} {y : ι → ℝ} (hs : sampleCrossCovVec X y = 0) {a : α → κ → ℝ}
    (ha : Filter.Tendsto a l (nhds 0)) :
    Filter.Tendsto (fun k ↦ kgSlopeLoss X y (a k)) l (nhds 2) := by
  have hfun : (fun k ↦ kgSlopeLoss X y (a k)) =
      fun k ↦ (1 - √(a k ⬝ᵥ (sampleCovMatrix X *ᵥ a k)) / sampleStdDev y) ^ 2 + 1 := by
    ext k
    rw [kgSlopeLoss_of_sampleCrossCovVec_eq_zero hs (a k) (kgInterceptFor X y (a k)),
      sampleStdDev_linearPred]
  rw [hfun, show (2 : ℝ) = 1 + 1 by norm_num]
  exact (tendsto_varTerm_one_of_tendsto_zero X y ha).add tendsto_const_nhds

/-- Origin limit `= 2` for `klingGuptaLoss` at the mean-aligning intercept when
`sampleCrossCovVec X y = 0` and `sampleMean y ≠ 0`. -/
theorem tendsto_klingGuptaLoss_two_of_sampleCrossCovVec_eq_zero {α : Type*} {l : Filter α}
    {X : Matrix ι κ ℝ} {y : ι → ℝ} (hy_mean : sampleMean y ≠ 0)
    (hs : sampleCrossCovVec X y = 0) {a : α → κ → ℝ} (ha : Filter.Tendsto a l (nhds 0)) :
    Filter.Tendsto (fun k ↦ klingGuptaLoss (linearPred X (a k) (kgInterceptFor X y (a k))) y)
      l (nhds 2) := by
  have hfun : (fun k ↦ klingGuptaLoss (linearPred X (a k) (kgInterceptFor X y (a k))) y) =
      fun k ↦ kgSlopeLoss X y (a k) := by
    ext k
    exact klingGuptaLoss_linearPred_kgInterceptFor hy_mean (a k)
  rw [hfun]
  exact tendsto_kgSlopeLoss_two_of_sampleCrossCovVec_eq_zero hs ha

/-- Origin limit inferior equals `2` in Case #2 (`sampleCrossCovVec X y = 0`) along any nontrivial
filter `l` with `a → 0`. -/
theorem liminf_kgSlopeLoss_eq_two_of_sampleCrossCovVec_eq_zero {α : Type*} {l : Filter α}
    [l.NeBot] {X : Matrix ι κ ℝ} {y : ι → ℝ} (hs : sampleCrossCovVec X y = 0) {a : α → κ → ℝ}
    (ha : Filter.Tendsto a l (nhds 0)) :
    Filter.liminf (fun k ↦ kgSlopeLoss X y (a k)) l = 2 :=
  (tendsto_kgSlopeLoss_two_of_sampleCrossCovVec_eq_zero hs ha).liminf_eq

end ZeroCrossCov

/-! ### Unified Training-Set Prediction Properties for Any Kling--Gupta Minimizer -/

section UnifiedMinimizerProperties

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Unified mean alignment (`eq:KG_mu_predictions`): every Kling--Gupta minimizer `θ` produces
training predictions with `sampleMean (linearPred X θ.1 θ.2) = sampleMean y`. -/
theorem sampleMean_of_isKgMinimizer {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (hy_mean : sampleMean y ≠ 0) (hy_var : 0 < sampleVariance y)
    {θ : (κ → ℝ) × ℝ} (hθ : IsKgMinimizer X y θ) :
    sampleMean (linearPred X θ.1 θ.2) = sampleMean y := by
  classical
  by_cases hs : sampleCrossCovVec X y = 0
  · obtain ⟨_, hθ2⟩ := (isKgMinimizer_iff_ellipsoid hX h1 hy_mean hy_var hs θ).mp hθ
    rw [hθ2]
    exact sampleMean_linearPred_kgInterceptFor X y θ.1
  · have hθ_eq := (isKgMinimizer_iff_eq_kg hX h1 hy_mean hs θ).mp hθ
    rw [hθ_eq]
    exact sampleMean_kgTrainPred X y

/-- Unified variance replication: every Kling--Gupta minimizer `θ` produces training predictions
with `sampleVariance (linearPred X θ.1 θ.2) = sampleVariance y`. -/
theorem sampleVariance_of_isKgMinimizer {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (hy_mean : sampleMean y ≠ 0) (hy_var : 0 < sampleVariance y)
    {θ : (κ → ℝ) × ℝ} (hθ : IsKgMinimizer X y θ) :
    sampleVariance (linearPred X θ.1 θ.2) = sampleVariance y := by
  classical
  by_cases hs : sampleCrossCovVec X y = 0
  · obtain ⟨hell, _⟩ := (isKgMinimizer_iff_ellipsoid hX h1 hy_mean hy_var hs θ).mp hθ
    rw [sampleVariance_linearPred, hell]
  · have hθ_eq := (isKgMinimizer_iff_eq_kg hX h1 hy_mean hs θ).mp hθ
    rw [hθ_eq, ← kgTrainPred_def, ← sampleStdDev_sq, sampleStdDev_kgTrainPred hX h1 hs,
      sampleStdDev_sq]

/-- Unified standard-deviation replication (`eq:KG_sigma_predictions`): every Kling--Gupta minimizer
`θ` produces training predictions with `sampleStdDev (linearPred X θ.1 θ.2) = sampleStdDev y`. -/
theorem sampleStdDev_of_isKgMinimizer {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (hy_mean : sampleMean y ≠ 0) (hy_var : 0 < sampleVariance y)
    {θ : (κ → ℝ) × ℝ} (hθ : IsKgMinimizer X y θ) :
    sampleStdDev (linearPred X θ.1 θ.2) = sampleStdDev y := by
  rw [sampleStdDev_def, sampleVariance_of_isKgMinimizer hX h1 hy_mean hy_var hθ, sampleStdDev_def]

/-- Unified correlation preservation (`eq:KG_rho_predictions`): every Kling--Gupta minimizer `θ`
produces training predictions with `empiricalCorrelation (linearPred X θ.1 θ.2) y = olsCorrZero X y`
across both `sampleCrossCovVec X y ≠ 0` and `sampleCrossCovVec X y = 0`. -/
theorem empiricalCorrelation_of_isKgMinimizer [DecidableEq κ] {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hX : Function.Injective X.mulVec) (h1 : (fun _ : ι ↦ (1 : ℝ)) ∉ Set.range X.mulVec)
    (hy_mean : sampleMean y ≠ 0) {θ : (κ → ℝ) × ℝ} (hθ : IsKgMinimizer X y θ) :
    empiricalCorrelation (linearPred X θ.1 θ.2) y = olsCorrZero X y := by
  rw [olsCorrZero_def]
  by_cases hs : sampleCrossCovVec X y ≠ 0
  · have hθ_eq := (isKgMinimizer_iff_eq_kg hX h1 hy_mean hs θ).mp hθ
    rw [ite_eq_left_iff.mpr (fun h ↦ absurd hs h), hθ_eq]
    exact empiricalCorrelation_kgTrainPred hX h1 hs
  · push Not at hs
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd hs h)]
    exact empiricalCorrelation_linearPred_of_sampleCrossCovVec_eq_zero hs θ.1 θ.2

end UnifiedMinimizerProperties

/-! ### Single-Predictor Kling--Gupta Linear Regression and High-Correlation Convergence -/

section SinglePredictorKG

variable {ι : Type*} [Fintype ι]

/-- Single-predictor Kling--Gupta slope estimator
$\hat{a}_{\mathrm{KG}} = \mathrm{sign}(\rho(x, y))\,\sigma(y)/\sigma(x)$ (`eq:kg_slope_single`).
-/
noncomputable def kgSlope (x y : ι → ℝ) : ℝ :=
  Real.sign (empiricalCorrelation x y) * (sampleStdDev y / sampleStdDev x)

lemma kgSlope_def (x y : ι → ℝ) :
    kgSlope x y = Real.sign (empiricalCorrelation x y) * (sampleStdDev y / sampleStdDev x) := by rfl

/-- Single-predictor Kling--Gupta intercept estimator
$\hat{b}_{\mathrm{KG}} = \mu(y) - \mu(x)\hat{a}_{\mathrm{KG}}$ (`eq:kg_intercept_single`). -/
noncomputable def kgIntercept (x y : ι → ℝ) : ℝ :=
  sampleMean y - sampleMean x * kgSlope x y

lemma kgIntercept_def (x y : ι → ℝ) :
    kgIntercept x y = sampleMean y - sampleMean x * kgSlope x y := by rfl

/-- Single-predictor Kling--Gupta prediction map $t \mapsto \hat{a}_{\mathrm{KG}} t +
\hat{b}_{\mathrm{KG}}$ (`eq:kg_test_predictions_single`). -/
noncomputable def kgPredict (x y : ι → ℝ) (t : ℝ) : ℝ :=
  kgSlope x y * t + kgIntercept x y

lemma kgPredict_def (x y : ι → ℝ) (t : ℝ) :
    kgPredict x y t = kgSlope x y * t + kgIntercept x y := by rfl

@[simp, grind =]
lemma kgPredict_apply (x y : ι → ℝ) (t : ℝ) :
    kgPredict x y t = kgSlope x y * t + kgIntercept x y := by rfl

/-- Single-predictor Kling--Gupta training predictions $z_{n,\mathrm{KG}} = \hat{a}_{\mathrm{KG}} x
+ \hat{b}_{\mathrm{KG}} \mathbf{1}$ (`eq:kg_predictions_single`). -/
noncomputable def kgFitted (x y : ι → ℝ) : ι → ℝ :=
  fun i ↦ kgPredict x y (x i)

lemma kgFitted_def (x y : ι → ℝ) :
    kgFitted x y = fun i ↦ kgPredict x y (x i) := by rfl

@[simp, grind =]
lemma kgFitted_apply (x y : ι → ℝ) (i : ι) :
    kgFitted x y i = kgPredict x y (x i) := by rfl

private lemma sampleVariance_pos_of_empiricalCorrelation_ne_zero {x y : ι → ℝ}
    (hρ : empiricalCorrelation x y ≠ 0) : 0 < sampleVariance y := by
  refine lt_of_le_of_ne (sampleVariance_nonneg y) fun h0 ↦ hρ ?_
  have hsdy : sampleStdDev y = 0 := by rw [sampleStdDev_def, ← h0, Real.sqrt_zero]
  rw [empiricalCorrelation_def, hsdy, mul_zero, div_zero]

private lemma sign_mul_abs_eq (r : ℝ) : Real.sign r * |r| = r := by
  rcases lt_trichotomy r 0 with hn | rfl | hp
  · rw [Real.sign_of_neg hn, abs_of_neg hn]; ring
  · simp
  · rw [Real.sign_of_pos hp, abs_of_pos hp]; ring

private lemma sign_mul_self_eq_abs (r : ℝ) : Real.sign r * r = |r| := by
  rcases lt_trichotomy r 0 with hn | rfl | hp
  · rw [Real.sign_of_neg hn, abs_of_neg hn]; ring
  · simp
  · rw [Real.sign_of_pos hp, abs_of_pos hp]; ring

/-- Scaling representation of `kgSlope` (`eq:kg_slope_single`): when `0 < sampleVariance x` and
`empiricalCorrelation x y ≠ 0`,
`kgSlope x y = (sampleStdDev y / sampleStdDev (olsFitted x y)) * olsSlope x y`. -/
theorem kgSlope_eq_scale_mul_olsSlope {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hρ : empiricalCorrelation x y ≠ 0) :
    kgSlope x y = (sampleStdDev y / sampleStdDev (olsFitted x y)) * olsSlope x y := by
  have hy_var : 0 < sampleVariance y := sampleVariance_pos_of_empiricalCorrelation_ne_zero hρ
  have hσy : 0 < sampleStdDev y := (sampleStdDev_pos_iff_sampleVariance_pos y).mpr hy_var
  have hσx : 0 < sampleStdDev x := (sampleStdDev_pos_iff_sampleVariance_pos x).mpr hx
  have habs_ne : |empiricalCorrelation x y| ≠ 0 := abs_ne_zero.mpr hρ
  rw [kgSlope_def, sampleStdDev_olsFitted hx, olsSlope_eq_corr_mul_div hx]
  have hsign : Real.sign (empiricalCorrelation x y) =
      empiricalCorrelation x y / |empiricalCorrelation x y| := by
    rw [eq_div_iff habs_ne]
    exact sign_mul_abs_eq (empiricalCorrelation x y)
  rw [hsign]
  field_simp [hσy.ne', hσx.ne', habs_ne]

/-- Coordinate `0` of `kgSlopeVec` on a `Fin 1` design matrix equals `kgSlope x y` when
`0 < sampleVariance x` and `empiricalCorrelation x y ≠ 0`. -/
theorem kgSlopeVec_fin_one {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hρ : empiricalCorrelation x y ≠ 0) :
    kgSlopeVec (Matrix.of fun i (_ : Fin 1) ↦ x i) y 0 = kgSlope x y := by
  rw [kgSlopeVec_apply, olsStdDev_def, olsTrainPred_fin_one, olsSlopeVec_fin_one,
    ← kgSlope_eq_scale_mul_olsSlope hx hρ]

/-- `kgInterceptVal` on a `Fin 1` design matrix equals `kgIntercept x y` when
`0 < sampleVariance x` and `empiricalCorrelation x y ≠ 0`. -/
theorem kgInterceptVal_fin_one {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hρ : empiricalCorrelation x y ≠ 0) :
    kgInterceptVal (Matrix.of fun i (_ : Fin 1) ↦ x i) y = kgIntercept x y := by
  rw [kgInterceptVal_def, kgInterceptFor_def, dotProduct, Fin.sum_univ_one, colSampleMean_apply,
    kgSlopeVec_fin_one hx hρ, kgIntercept_def]
  simp only [Matrix.of_apply]

/-- `kgTrainPred` on a `Fin 1` design matrix coincides with `kgFitted x y` when
`0 < sampleVariance x` and `empiricalCorrelation x y ≠ 0`. -/
theorem kgTrainPred_fin_one {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hρ : empiricalCorrelation x y ≠ 0) :
    kgTrainPred (Matrix.of fun i (_ : Fin 1) ↦ x i) y = kgFitted x y := by
  ext i
  rw [kgTrainPred_apply, linearPred_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    Matrix.of_apply, kgSlopeVec_fin_one hx hρ, kgInterceptVal_fin_one hx hρ, kgFitted_apply,
    kgPredict_apply]
  ring

/-- `kgTestPred` on `Fin 1` training and test design matrices coincides with `kgPredict x y` when
`0 < sampleVariance x` and `empiricalCorrelation x y ≠ 0`. -/
theorem kgTestPred_fin_one {ι' : Type*} (xtest : ι' → ℝ) {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hρ : empiricalCorrelation x y ≠ 0) :
    kgTestPred (Matrix.of fun i (_ : Fin 1) ↦ xtest i)
      (Matrix.of fun i (_ : Fin 1) ↦ x i) y = fun i ↦ kgPredict x y (xtest i) := by
  ext i
  rw [kgTestPred_apply, linearPred_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one,
    Matrix.of_apply, kgSlopeVec_fin_one hx hρ, kgInterceptVal_fin_one hx hρ, kgPredict_apply]
  ring

omit [Fintype ι] in
private lemma linearPred_fin_one_eq_affine (x : ι → ℝ) (a : Fin 1 → ℝ) (b : ℝ) :
    linearPred (Matrix.of fun i (_ : Fin 1) ↦ x i) a b = fun i ↦ a 0 * x i + b := by
  ext i
  rw [linearPred_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply, mul_comm]

private lemma sampleCrossCovVec_fin_one_eq_zero_iff {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hy_var : 0 < sampleVariance y) :
    sampleCrossCovVec (Matrix.of fun i (_ : Fin 1) ↦ x i) y = 0 ↔
      empiricalCorrelation x y = 0 := by
  have hσx : 0 < sampleStdDev x := (sampleStdDev_pos_iff_sampleVariance_pos x).mpr hx
  have hσy : 0 < sampleStdDev y := (sampleStdDev_pos_iff_sampleVariance_pos y).mpr hy_var
  rw [empiricalCorrelation_def, div_eq_zero_iff]
  simp only [(mul_pos hσx hσy).ne', or_false]
  constructor
  · intro h
    have h0 := congrFun h 0
    rwa [sampleCrossCovVec_apply_eq_sampleCovariance] at h0
  · intro h
    ext j
    fin_cases j
    rwa [sampleCrossCovVec_apply_eq_sampleCovariance]

private lemma isMinOn_affine_iff_isMinOn_fin_one (x y : ι → ℝ) (θ : ℝ × ℝ) :
    IsMinOn (fun θ' : ℝ × ℝ ↦ klingGuptaLoss (fun i ↦ θ'.1 * x i + θ'.2) y) {θ' | θ'.1 ≠ 0} θ ↔
      IsMinOn (fun θ' : (Fin 1 → ℝ) × ℝ ↦
          klingGuptaLoss (linearPred (Matrix.of fun i (_ : Fin 1) ↦ x i) θ'.1 θ'.2) y)
        {θ' | θ'.1 ≠ 0} (fun _ ↦ θ.1, θ.2) := by
  simp only [isMinOn_iff, Set.mem_ofPred_eq, linearPred_fin_one_eq_affine]
  constructor
  · intro hmin θ' hθ'
    exact hmin (θ'.1 0, θ'.2) fun h0 ↦ hθ' (by ext j; fin_cases j; exact h0)
  · intro hmin θ' hθ'
    exact hmin (fun _ ↦ θ'.1, θ'.2) fun h0 ↦ hθ' (congrFun h0 0)

/-- Single-predictor global optimality and uniqueness when `empiricalCorrelation x y ≠ 0`:
for `θ : ℝ × ℝ` with `θ.1 ≠ 0`, `θ` minimizes `klingGuptaLoss (fun i ↦ θ'.1 * x i + θ'.2) y` on
`{θ' | θ'.1 ≠ 0}` if and only if `θ = (kgSlope x y, kgIntercept x y)`. -/
theorem isMinOn_klingGuptaLoss_affine_iff_eq_kg {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hy_mean : sampleMean y ≠ 0) (hρ : empiricalCorrelation x y ≠ 0)
    {θ : ℝ × ℝ} (hθ : θ.1 ≠ 0) :
    IsMinOn (fun θ' : ℝ × ℝ ↦ klingGuptaLoss (fun i ↦ θ'.1 * x i + θ'.2) y)
      {θ' | θ'.1 ≠ 0} θ ↔
      θ = (kgSlope x y, kgIntercept x y) := by
  have hy_var : 0 < sampleVariance y := sampleVariance_pos_of_empiricalCorrelation_ne_zero hρ
  obtain ⟨hX, h1⟩ := (injective_fin_one_and_ones_not_mem_range_iff x).mpr hx
  have hs : sampleCrossCovVec (Matrix.of fun i (_ : Fin 1) ↦ x i) y ≠ 0 :=
    mt (sampleCrossCovVec_fin_one_eq_zero_iff hx hy_var).mp hρ
  have hθf : (fun _ : Fin 1 ↦ θ.1) ≠ 0 := fun h0 ↦ hθ (congrFun h0 0)
  rw [isMinOn_affine_iff_isMinOn_fin_one,
    isMinOn_klingGuptaLoss_linearPred_iff_eq_kg hX h1 hy_mean hs hθf]
  constructor
  · intro h
    have h1eq : θ.1 = kgSlopeVec (Matrix.of fun i (_ : Fin 1) ↦ x i) y 0 :=
      congrFun (congrArg Prod.fst h) 0
    have h2eq : θ.2 = kgInterceptVal (Matrix.of fun i (_ : Fin 1) ↦ x i) y :=
      congrArg Prod.snd h
    rw [kgSlopeVec_fin_one hx hρ] at h1eq
    rw [kgInterceptVal_fin_one hx hρ] at h2eq
    exact Prod.ext h1eq h2eq
  · rintro rfl
    refine Prod.ext ?_ (kgInterceptVal_fin_one hx hρ).symm
    ext j
    fin_cases j
    exact (kgSlopeVec_fin_one hx hρ).symm

/-- Single-predictor global optimality when `empiricalCorrelation x y = 0`: the minimizers on
`{θ' | θ'.1 ≠ 0}` are the two symmetric slopes `± (sampleStdDev y / sampleStdDev x)` with
mean-aligning intercept `sampleMean y - sampleMean x * θ.1`. -/
theorem isMinOn_klingGuptaLoss_affine_iff_pm {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hy_mean : sampleMean y ≠ 0) (hy_var : 0 < sampleVariance y)
    (hρ : empiricalCorrelation x y = 0) {θ : ℝ × ℝ} (hθ : θ.1 ≠ 0) :
    IsMinOn (fun θ' : ℝ × ℝ ↦ klingGuptaLoss (fun i ↦ θ'.1 * x i + θ'.2) y)
      {θ' | θ'.1 ≠ 0} θ ↔
      (θ.1 = sampleStdDev y / sampleStdDev x ∨ θ.1 = -(sampleStdDev y / sampleStdDev x)) ∧
        θ.2 = sampleMean y - sampleMean x * θ.1 := by
  obtain ⟨hX, h1⟩ := (injective_fin_one_and_ones_not_mem_range_iff x).mpr hx
  have hs : sampleCrossCovVec (Matrix.of fun i (_ : Fin 1) ↦ x i) y = 0 :=
    (sampleCrossCovVec_fin_one_eq_zero_iff hx hy_var).mpr hρ
  have hθf : (fun _ : Fin 1 ↦ θ.1) ≠ 0 := fun h0 ↦ hθ (congrFun h0 0)
  have hσx : 0 < sampleStdDev x := (sampleStdDev_pos_iff_sampleVariance_pos x).mpr hx
  have hS00 : sampleCovMatrix (Matrix.of fun i (_ : Fin 1) ↦ x i) 0 0 = sampleVariance x := by
    rw [sampleCovMatrix_apply_eq_sampleCovariance]
    exact sampleCovariance_self x
  rw [isMinOn_affine_iff_isMinOn_fin_one,
    isMinOn_klingGuptaLoss_linearPred_iff_ellipsoid hX h1 hy_mean hy_var hs hθf]
  have hquad :
      ((fun _ : Fin 1 ↦ θ.1) ⬝ᵥ
          (sampleCovMatrix (Matrix.of fun i (_ : Fin 1) ↦ x i) *ᵥ (fun _ : Fin 1 ↦ θ.1))) =
        θ.1 ^ 2 * sampleVariance x := by
    rw [dotProduct, Fin.sum_univ_one, Matrix.mulVec, dotProduct, Fin.sum_univ_one, hS00]
    ring
  have hint :
      kgInterceptFor (Matrix.of fun i (_ : Fin 1) ↦ x i) y (fun _ : Fin 1 ↦ θ.1) =
        sampleMean y - sampleMean x * θ.1 := by
    rw [kgInterceptFor_def, dotProduct, Fin.sum_univ_one, colSampleMean_apply]
    simp only [Matrix.of_apply]
  rw [hquad, hint]
  refine and_congr_left' ?_
  rw [← sampleStdDev_sq x, ← sampleStdDev_sq y, ← eq_div_iff (pow_ne_zero 2 hσx.ne'),
    ← div_pow, sq_eq_sq_iff_eq_or_eq_neg]

/-- Mean alignment of single-predictor Kling--Gupta training predictions:
`sampleMean (kgFitted x y) = sampleMean y`. -/
theorem sampleMean_kgFitted (x y : ι → ℝ) :
    sampleMean (kgFitted x y) = sampleMean y := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · rw [kgFitted_def]
    have hfun : (fun i ↦ kgPredict x y (x i)) = fun i ↦ kgSlope x y * x i + kgIntercept x y := rfl
    rw [hfun, sampleMean_affine_pred, kgIntercept_def]
    ring

/-- Standard-deviation replication of single-predictor `kgFitted x y` when `0 < sampleVariance x`
and `empiricalCorrelation x y ≠ 0`. -/
theorem sampleStdDev_kgFitted {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hρ : empiricalCorrelation x y ≠ 0) :
    sampleStdDev (kgFitted x y) = sampleStdDev y := by
  have hσx : 0 < sampleStdDev x := (sampleStdDev_pos_iff_sampleVariance_pos x).mpr hx
  have hfun : kgFitted x y = fun i ↦ kgSlope x y * x i + kgIntercept x y := rfl
  have habs_sign : |Real.sign (empiricalCorrelation x y)| = 1 := by
    rcases lt_or_gt_of_ne hρ with hn | hp
    · rw [Real.sign_of_neg hn]; norm_num
    · rw [Real.sign_of_pos hp]; norm_num
  rw [hfun, sampleStdDev_affine_pred, kgSlope_def, abs_mul, habs_sign, one_mul, abs_div,
    abs_of_nonneg (sampleStdDev_nonneg y), abs_of_pos hσx, div_mul_cancel₀ _ hσx.ne']

/-- Correlation identity `empiricalCorrelation (kgFitted x y) y = |empiricalCorrelation x y|`
(`eq:rho_single_ols_predictions`) when `0 < sampleVariance x` and `empiricalCorrelation x y ≠ 0`.
-/
theorem empiricalCorrelation_kgFitted {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hρ : empiricalCorrelation x y ≠ 0) :
    empiricalCorrelation (kgFitted x y) y = |empiricalCorrelation x y| := by
  have hy_var : 0 < sampleVariance y := sampleVariance_pos_of_empiricalCorrelation_ne_zero hρ
  have hσx : 0 < sampleStdDev x := (sampleStdDev_pos_iff_sampleVariance_pos x).mpr hx
  have hσy : 0 < sampleStdDev y := (sampleStdDev_pos_iff_sampleVariance_pos y).mpr hy_var
  have hratio : 0 < sampleStdDev y / sampleStdDev x := div_pos hσy hσx
  have hsign_ne : Real.sign (empiricalCorrelation x y) ≠ 0 := by
    rcases lt_or_gt_of_ne hρ with hn | hp
    · rw [Real.sign_of_neg hn]; norm_num
    · rw [Real.sign_of_pos hp]; norm_num
  have hslope_ne : kgSlope x y ≠ 0 := by
    rw [kgSlope_def]
    exact mul_ne_zero hsign_ne hratio.ne'
  have hsign_eq : Real.sign (kgSlope x y) = Real.sign (empiricalCorrelation x y) := by
    rw [kgSlope_def]
    rcases lt_or_gt_of_ne hρ with hn | hp
    · rw [Real.sign_of_neg hn, Real.sign_of_neg (by linarith)]
    · rw [Real.sign_of_pos hp, Real.sign_of_pos (by linarith)]
  have hfun : kgFitted x y = fun i ↦ kgSlope x y * x i + kgIntercept x y := rfl
  rw [hfun, empiricalCorrelation_affine_pred hslope_ne, hsign_eq, sign_mul_self_eq_abs]

/-- Unified mean alignment for any single-predictor Kling--Gupta minimizer (covering both
`empiricalCorrelation x y ≠ 0` and `empiricalCorrelation x y = 0`). -/
theorem sampleMean_of_isMinOn_klingGuptaLoss_affine {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hy_mean : sampleMean y ≠ 0) (hy_var : 0 < sampleVariance y) {θ : ℝ × ℝ} (hθ : θ.1 ≠ 0)
    (hmin : IsMinOn (fun θ' : ℝ × ℝ ↦ klingGuptaLoss (fun i ↦ θ'.1 * x i + θ'.2) y)
      {θ' | θ'.1 ≠ 0} θ) :
    sampleMean (fun i ↦ θ.1 * x i + θ.2) = sampleMean y := by
  obtain ⟨hX, h1⟩ := (injective_fin_one_and_ones_not_mem_range_iff x).mpr hx
  have hmin_f : IsKgMinimizer (Matrix.of fun i (_ : Fin 1) ↦ x i) y (fun _ ↦ θ.1, θ.2) :=
    ⟨fun h0 ↦ hθ (congrFun h0 0), (isMinOn_affine_iff_isMinOn_fin_one x y θ).mp hmin⟩
  simpa only [linearPred_fin_one_eq_affine] using
    sampleMean_of_isKgMinimizer hX h1 hy_mean hy_var hmin_f

/-- Unified standard-deviation replication for any single-predictor Kling--Gupta minimizer. -/
theorem sampleStdDev_of_isMinOn_klingGuptaLoss_affine {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hy_mean : sampleMean y ≠ 0) (hy_var : 0 < sampleVariance y) {θ : ℝ × ℝ} (hθ : θ.1 ≠ 0)
    (hmin : IsMinOn (fun θ' : ℝ × ℝ ↦ klingGuptaLoss (fun i ↦ θ'.1 * x i + θ'.2) y)
      {θ' | θ'.1 ≠ 0} θ) :
    sampleStdDev (fun i ↦ θ.1 * x i + θ.2) = sampleStdDev y := by
  obtain ⟨hX, h1⟩ := (injective_fin_one_and_ones_not_mem_range_iff x).mpr hx
  have hmin_f : IsKgMinimizer (Matrix.of fun i (_ : Fin 1) ↦ x i) y (fun _ ↦ θ.1, θ.2) :=
    ⟨fun h0 ↦ hθ (congrFun h0 0), (isMinOn_affine_iff_isMinOn_fin_one x y θ).mp hmin⟩
  simpa only [linearPred_fin_one_eq_affine] using
    sampleStdDev_of_isKgMinimizer hX h1 hy_mean hy_var hmin_f

/-- Unified correlation identity `empiricalCorrelation (fun i ↦ θ.1 * x i + θ.2) y =
|empiricalCorrelation x y|` (`eq:rho_single_ols_predictions`) for any single-predictor
Kling--Gupta minimizer. -/
theorem empiricalCorrelation_of_isMinOn_klingGuptaLoss_affine {x y : ι → ℝ}
    (hx : 0 < sampleVariance x) (hy_mean : sampleMean y ≠ 0) {θ : ℝ × ℝ} (hθ : θ.1 ≠ 0)
    (hmin : IsMinOn (fun θ' : ℝ × ℝ ↦ klingGuptaLoss (fun i ↦ θ'.1 * x i + θ'.2) y)
      {θ' | θ'.1 ≠ 0} θ) :
    empiricalCorrelation (fun i ↦ θ.1 * x i + θ.2) y = |empiricalCorrelation x y| := by
  obtain ⟨hX, h1⟩ := (injective_fin_one_and_ones_not_mem_range_iff x).mpr hx
  have hmin_f : IsKgMinimizer (Matrix.of fun i (_ : Fin 1) ↦ x i) y (fun _ ↦ θ.1, θ.2) :=
    ⟨fun h0 ↦ hθ (congrFun h0 0), (isMinOn_affine_iff_isMinOn_fin_one x y θ).mp hmin⟩
  simpa only [linearPred_fin_one_eq_affine, olsCorrZero_fin_one hx] using
    empiricalCorrelation_of_isKgMinimizer hX h1 hy_mean hmin_f

/-- Exact slope discrepancy between single-predictor OLS and Kling--Gupta regression: for
`0 < sampleVariance x` and `empiricalCorrelation x y ≠ 0`,
`|olsSlope x y - kgSlope x y| = (1 - |ρ(x, y)|) * (σ(y) / σ(x))`. -/
theorem abs_olsSlope_sub_kgSlope {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hρ : empiricalCorrelation x y ≠ 0) :
    |olsSlope x y - kgSlope x y| =
      (1 - |empiricalCorrelation x y|) * (sampleStdDev y / sampleStdDev x) := by
  have hσx : 0 < sampleStdDev x := (sampleStdDev_pos_iff_sampleVariance_pos x).mpr hx
  have hratio_nn : 0 ≤ sampleStdDev y / sampleStdDev x :=
    div_nonneg (sampleStdDev_nonneg y) hσx.le
  have habs_le : |empiricalCorrelation x y| ≤ 1 := abs_empiricalCorrelation_le_one x y
  have habs_sign : |Real.sign (empiricalCorrelation x y)| = 1 := by
    rcases lt_or_gt_of_ne hρ with hn | hp
    · rw [Real.sign_of_neg hn]; norm_num
    · rw [Real.sign_of_pos hp]; norm_num
  rw [olsSlope_eq_corr_mul_div hx, kgSlope_def]
  have hfac :
      empiricalCorrelation x y * (sampleStdDev y / sampleStdDev x) -
        Real.sign (empiricalCorrelation x y) * (sampleStdDev y / sampleStdDev x) =
      -(Real.sign (empiricalCorrelation x y) * (1 - |empiricalCorrelation x y|) *
        (sampleStdDev y / sampleStdDev x)) := by
    have hρ_eq : empiricalCorrelation x y =
        Real.sign (empiricalCorrelation x y) * |empiricalCorrelation x y| :=
      (sign_mul_abs_eq _).symm
    nth_rw 1 [hρ_eq]
    ring
  rw [hfac, abs_neg, abs_mul, abs_mul, habs_sign, one_mul, abs_of_nonneg (sub_nonneg.mpr habs_le),
    abs_of_nonneg hratio_nn]

/-- Exact intercept discrepancy between single-predictor OLS and Kling--Gupta regression for
`0 < sampleVariance x` and `empiricalCorrelation x y ≠ 0`. -/
theorem abs_olsIntercept_sub_kgIntercept {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (hρ : empiricalCorrelation x y ≠ 0) :
    |olsIntercept x y - kgIntercept x y| =
      |sampleMean x| * (1 - |empiricalCorrelation x y|) * (sampleStdDev y / sampleStdDev x) := by
  have hdiff : olsIntercept x y - kgIntercept x y =
      sampleMean x * (kgSlope x y - olsSlope x y) := by
    rw [olsIntercept_def, kgIntercept_def]
    ring
  rw [hdiff, abs_mul, abs_sub_comm, abs_olsSlope_sub_kgSlope hx hρ, mul_assoc]

/-- Coincidence of single-predictor OLS and Kling--Gupta slopes when `|ρ(x, y)| = 1`. -/
theorem olsSlope_eq_kgSlope_of_abs_corr_eq_one {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (habs : |empiricalCorrelation x y| = 1) :
    olsSlope x y = kgSlope x y := by
  have hρ : empiricalCorrelation x y ≠ 0 := by
    intro h0
    rw [h0, abs_zero] at habs
    exact zero_ne_one habs
  have h0 : |olsSlope x y - kgSlope x y| = 0 := by
    rw [abs_olsSlope_sub_kgSlope hx hρ, habs, sub_self, zero_mul]
  exact sub_eq_zero.mp (abs_eq_zero.mp h0)

/-- Coincidence of single-predictor OLS and Kling--Gupta intercepts when `|ρ(x, y)| = 1`. -/
theorem olsIntercept_eq_kgIntercept_of_abs_corr_eq_one {x y : ι → ℝ} (hx : 0 < sampleVariance x)
    (habs : |empiricalCorrelation x y| = 1) :
    olsIntercept x y = kgIntercept x y := by
  rw [olsIntercept_def, kgIntercept_def, olsSlope_eq_kgSlope_of_abs_corr_eq_one hx habs, mul_comm]

end SinglePredictorKG

end Papers.arxiv_2606_09391
