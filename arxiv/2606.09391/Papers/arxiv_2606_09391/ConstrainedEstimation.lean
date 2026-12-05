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

public import Papers.arxiv_2606_09391.KlingGuptaLoss
public import Papers.arxiv_2606_09391.LinearModelOLS

/-!
# Constrained Kling--Gupta Linear Regression: Fixed Slopes and Fixed Intercept

Constrained estimation theory for Kling--Gupta linear regression versus ordinary least squares
(OLS) under two a priori parameter constraints:

1. **Fixed regression coefficients (intercept estimation)**: when the slope vector `a : κ → ℝ`
   of a multiple-predictor linear model $z = X a + b \mathbf{1}$ is fixed, `b` enters
   `klingGuptaLoss` exclusively through the bias term while leaving variability and correlation
   invariant. Minimizing `klingGuptaLoss` (equivalently maximizing `klingGuptaEfficiency`) and
   minimizing `sampleMSEVec` (equivalently maximizing `nashSutcliffeEfficiency`) both yield the
   exact same unique intercept `fixedSlopeIntercept X y a = sampleMean y - colSampleMean X ⬝ᵥ a`,
   enforcing mean alignment `sampleMean z = sampleMean y`.
2. **Fixed intercept (single-predictor slope estimation)**: when the intercept `b : ℝ` of a
   single-predictor affine model $z = a x + b \mathbf{1}$ is fixed, `klingGuptaLoss` reduces on
   `{a : ℝ | a ≠ 0}` to `fixedIntLoss u v w ρ a = (w - a * u) ^ 2 + (1 - |a| * v) ^ 2 +
   (1 - Real.sign a * ρ) ^ 2` with one-sided limits `(1 ∓ ρ) ^ 2 + w ^ 2 + 1` at `0±` (a jump
   discontinuity whenever `ρ ≠ 0`) and limits `+∞` as `a → ±∞`. Completing the square on `a > 0`
   and `a < 0` yields candidate slopes `fixedIntSlopePos u v w` and `fixedIntSlopeNeg u v w` and
   the complete four-branch global-minimum characterization (unique positive minimizer, unique
   negative minimizer, two distinct global minimizers, or nonexistence of a global minimum), in
   sharp contrast to `fixedIntOlsSlope x y b`, which is always the unique global MSE minimizer.
3. **Concrete numerical witnesses**: `Fin 2 → ℝ` realizations of the two fixed-intercept regimes
   (`μ(x) = 2, μ(y) = 1, σ(x) = 1, σ(y) = 1, ρ(x, y) = -1` at `b₀ = -4 / 5` and `b₀ = 1 / 2`)
   together with a `Fin 4 → ℝ` witness exhibiting two symmetric global minimizers `±(1 / 2)`.

## Main declarations

- `fixedSlopeIntercept`, `sampleMean_linearPred_fixedSlopeIntercept`,
  `klingGuptaLoss_linearPred_intercept_eq`, `isMinOn_klingGuptaLoss_fixedSlope_iff`,
  `isMinOn_klingGuptaLoss_fixedSlope_admissible_iff`,
  `isMaxOn_klingGuptaEfficiency_fixedSlope_iff`, `isMinOn_sampleMSEVec_fixedSlope_iff`,
  `isMaxOn_nashSutcliffeEfficiency_fixedSlope_iff`: fixed-slope intercept estimation equivalence.
- `fixedIntParamU`, `fixedIntParamV`, `fixedIntParamW`, `fixedIntSlopePos`, `fixedIntSlopeNeg`,
  `fixedIntLoss`, `klingGuptaLoss_affine_eq_fixedIntLoss`: reduced fixed-intercept loss and exact
  algebraic bridge.
- `tendsto_fixedIntLoss_nhdsGT_zero`, `tendsto_fixedIntLoss_nhdsLT_zero`,
  `not_continuousAt_fixedIntLoss_zero`, `tendsto_fixedIntLoss_atTop`,
  `tendsto_fixedIntLoss_atBot`, `tendsto_klingGuptaLoss_affine_nhdsGT_zero`,
  `tendsto_klingGuptaLoss_affine_nhdsLT_zero`, `tendsto_klingGuptaLoss_affine_atTop`,
  `tendsto_klingGuptaLoss_affine_atBot`: boundary limits and discontinuity at `a = 0`.
- `fixedIntLoss_completed_sq`, `fixedIntLoss_pos_eq`, `fixedIntLoss_neg_eq`,
  `sq_sub_div_le_sq_add_one`, `sq_add_div_le_sq_add_one`, `fixedIntLoss_slopePos_sub_limitNeg`,
  `fixedIntLoss_slopePos_sub_slopeNeg`, `fixedIntLoss_slopeNeg_sub_limitPos`,
  `isMinOn_fixedIntLoss_iff`, `isMinOn_fixedIntLoss_branch1_iff`,
  `isMinOn_fixedIntLoss_branch2_iff`, `isMinOn_fixedIntLoss_branch3_iff`,
  `not_isMinOn_fixedIntLoss_branch4`, `isMinOn_klingGuptaLoss_fixedIntercept_iff`,
  `isMaxOn_klingGuptaEfficiency_fixedIntercept_iff`: complete four-branch fixed-intercept
  characterization.
- `fixedIntOlsSlope`, `isMinOn_sampleMSEVec_fixedIntercept_iff`,
  `isMaxOn_nashSutcliffeEfficiency_fixedIntercept_iff`: fixed-intercept OLS uniqueness.
- `figure4_panelA_global_min`, `figure4_panelB_no_global_min`,
  `fixedIntercept_two_global_mins_witness`: concrete finite-sample benchmark witnesses.

## Source correspondence

From `main.tex` (`arXiv:2606.09391`):

- Section  and :
  `eq:intercept_estimate_fixed_a_KG` and `eq:intercept_estimate_fixed_a_OLS`
  (`fixedSlopeIntercept`, `klingGuptaLoss_linearPred_intercept_eq`,
  `isMinOn_klingGuptaLoss_fixedSlope_iff`, `isMinOn_sampleMSEVec_fixedSlope_iff`,
  `sampleMean_linearPred_fixedSlopeIntercept`).
- Section  and :
  `eq:u_v_w_r_parameters` (`fixedIntParamU`, `fixedIntParamV`, `fixedIntParamW`),
  `eq:KG_with_b_fixed` (`fixedIntLoss`, `klingGuptaLoss_affine_eq_fixedIntLoss`),
  `eq:L_ap_completed_squares` (`fixedIntLoss_completed_sq`, `fixedIntLoss_pos_eq`,
  `fixedIntLoss_neg_eq`), `eq:u_w_v_inequality_1` (`sq_sub_div_le_sq_add_one`,
  `sq_sub_div_eq_sq_add_one_iff`), `eq:u_w_v_inequality_2` (`sq_add_div_le_sq_add_one`,
  `sq_add_div_eq_sq_add_one_iff`), `eq:a_positive_candidate_slope` (`fixedIntSlopePos`,
  `fixedIntSlopeNeg`), `eq:slope_estimate_fixed_b_KG` (`isMinOn_fixedIntLoss_iff`,
  `isMinOn_fixedIntLoss_branch1_iff`, `isMinOn_fixedIntLoss_branch2_iff`,
  `isMinOn_fixedIntLoss_branch3_iff`, `not_isMinOn_fixedIntLoss_branch4`,
  `isMinOn_klingGuptaLoss_fixedIntercept_iff`), and fixed-intercept OLS (`fixedIntOlsSlope`,
  `isMinOn_sampleMSEVec_fixedIntercept_iff`).
- Section  Numerical illustration /
  : `figure4_panelA_global_min`, `figure4_panelB_no_global_min`, and
  `fixedIntercept_two_global_mins_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_09391

open ProbabilityTheory Filter
open scoped Topology Matrix

/-! ### Part 1: Fixed Regression Coefficients — Intercept Estimation -/

section FixedSlopeIntercept

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Optimal intercept estimator $\hat{b} = \mu(y) - \bar{X}^{\mathsf{T}} a$ for a
multiple-predictor linear model with fixed regression coefficient vector `a : κ → ℝ`, shared
identically by Kling--Gupta and OLS estimation. -/
noncomputable def fixedSlopeIntercept (X : Matrix ι κ ℝ) (y : ι → ℝ) (a : κ → ℝ) : ℝ :=
  sampleMean y - colSampleMean X ⬝ᵥ a

lemma fixedSlopeIntercept_def (X : Matrix ι κ ℝ) (y : ι → ℝ) (a : κ → ℝ) :
    fixedSlopeIntercept X y a = sampleMean y - colSampleMean X ⬝ᵥ a := by rfl

/-- Mean alignment under `fixedSlopeIntercept`: the sample mean of the fixed-slope predictions
equals `sampleMean y`. -/
theorem sampleMean_linearPred_fixedSlopeIntercept (X : Matrix ι κ ℝ) (y : ι → ℝ) (a : κ → ℝ) :
    sampleMean (linearPred X a (fixedSlopeIntercept X y a)) = sampleMean y := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  · rw [sampleMean_linearPred, fixedSlopeIntercept_def]
    ring

/-- The sample variance of `linearPred X a b` is independent of the intercept `b`. -/
theorem sampleVariance_linearPred_eq_zero_intercept (X : Matrix ι κ ℝ) (a : κ → ℝ) (b : ℝ) :
    sampleVariance (linearPred X a b) = sampleVariance (linearPred X a 0) := by
  rw [sampleVariance_linearPred, sampleVariance_linearPred]

/-- Intercept decomposition of `klingGuptaLoss` for a multiple-predictor linear model with fixed
slope vector `a`: the intercept `b` enters exclusively through the bias term, while variability
and correlation coincide with the zero-intercept prediction `linearPred X a 0`. -/
theorem klingGuptaLoss_linearPred_intercept_eq [Nonempty ι] (X : Matrix ι κ ℝ) (y : ι → ℝ)
    (a : κ → ℝ) (b : ℝ) :
    klingGuptaLoss (linearPred X a b) y =
      (1 - (colSampleMean X ⬝ᵥ a + b) / sampleMean y) ^ 2 +
        (1 - sampleStdDev (linearPred X a 0) / sampleStdDev y) ^ 2 +
        (1 - empiricalCorrelation (linearPred X a 0) y) ^ 2 := by
  rw [klingGuptaLoss_eq_sum_sq, sampleMean_linearPred, sampleStdDev_linearPred,
    ← sampleStdDev_linearPred X a 0, empiricalCorrelation_linearPred,
    ← empiricalCorrelation_linearPred X a 0 y]

/-- At `b = fixedSlopeIntercept X y a` on a target with `sampleMean y ≠ 0`, the bias term of
`klingGuptaLoss` vanishes identically. -/
theorem klingGuptaLoss_linearPred_fixedSlopeIntercept [Nonempty ι] {X : Matrix ι κ ℝ} {y : ι → ℝ}
    (hy_mean : sampleMean y ≠ 0) (a : κ → ℝ) :
    klingGuptaLoss (linearPred X a (fixedSlopeIntercept X y a)) y =
      (1 - sampleStdDev (linearPred X a 0) / sampleStdDev y) ^ 2 +
        (1 - empiricalCorrelation (linearPred X a 0) y) ^ 2 := by
  rw [klingGuptaLoss_linearPred_intercept_eq, fixedSlopeIntercept_def]
  have hmean : colSampleMean X ⬝ᵥ a + (sampleMean y - colSampleMean X ⬝ᵥ a) = sampleMean y := by
    ring
  rw [hmean, div_self hy_mean]
  ring

/-- Kling--Gupta optimality for fixed regression coefficients: on a nonempty sample with
`sampleMean y ≠ 0`, an intercept `b₀` globally minimizes `b ↦ klingGuptaLoss (linearPred X a b) y`
over `Set.univ` if and only if `b₀ = fixedSlopeIntercept X y a`. -/
theorem isMinOn_klingGuptaLoss_fixedSlope_iff [Nonempty ι] {X : Matrix ι κ ℝ} {y : ι → ℝ}
    {a : κ → ℝ} (hy_mean : sampleMean y ≠ 0) (b₀ : ℝ) :
    IsMinOn (fun b : ℝ ↦ klingGuptaLoss (linearPred X a b) y) Set.univ b₀ ↔
      b₀ = fixedSlopeIntercept X y a := by
  rw [isMinOn_univ_iff]
  constructor
  · intro hmin
    have hle := hmin (fixedSlopeIntercept X y a)
    rw [klingGuptaLoss_linearPred_intercept_eq,
      klingGuptaLoss_linearPred_fixedSlopeIntercept hy_mean] at hle
    have hsq0 : (1 - (colSampleMean X ⬝ᵥ a + b₀) / sampleMean y) ^ 2 = 0 :=
      le_antisymm (by linarith) (sq_nonneg _)
    have h1 : (colSampleMean X ⬝ᵥ a + b₀) / sampleMean y = 1 := by
      linarith [sq_eq_zero_iff.mp hsq0]
    have hsum : colSampleMean X ⬝ᵥ a + b₀ = sampleMean y :=
      (div_eq_one_iff_eq hy_mean).mp h1
    rw [fixedSlopeIntercept_def]
    linarith
  · rintro rfl b
    rw [klingGuptaLoss_linearPred_fixedSlopeIntercept hy_mean,
      klingGuptaLoss_linearPred_intercept_eq]
    linarith [sq_nonneg (1 - (colSampleMean X ⬝ᵥ a + b) / sampleMean y)]

/-- Admissible-domain Kling--Gupta optimality for fixed regression coefficients: when
`sampleMean y ≠ 0` and `0 < sampleVariance (linearPred X a 0)`, every intercept `b` yields a
nonconstant prediction vector and `b₀` minimizes `klingGuptaLoss` on the admissible intercept set
`{b | 0 < sampleVariance (linearPred X a b)}` if and only if `b₀ = fixedSlopeIntercept X y a`. -/
theorem isMinOn_klingGuptaLoss_fixedSlope_admissible_iff {X : Matrix ι κ ℝ} {y : ι → ℝ}
    {a : κ → ℝ} (hy_mean : sampleMean y ≠ 0) (ha_var : 0 < sampleVariance (linearPred X a 0))
    (b₀ : ℝ) :
    IsMinOn (fun b : ℝ ↦ klingGuptaLoss (linearPred X a b) y)
        {b : ℝ | 0 < sampleVariance (linearPred X a b)} b₀ ↔
      b₀ = fixedSlopeIntercept X y a := by
  have : Nonempty ι := nonempty_of_sampleVariance_pos ha_var
  have hdom : {b : ℝ | 0 < sampleVariance (linearPred X a b)} = Set.univ := by
    ext b
    simp [sampleVariance_linearPred_eq_zero_intercept, ha_var]
  rw [hdom]
  exact isMinOn_klingGuptaLoss_fixedSlope_iff hy_mean b₀

/-- Kling--Gupta efficiency maximization for fixed regression coefficients: on a nonempty sample
with `sampleMean y ≠ 0`, `b₀` globally maximizes `b ↦ klingGuptaEfficiency (linearPred X a b) y`
over `Set.univ` if and only if `b₀ = fixedSlopeIntercept X y a`. -/
theorem isMaxOn_klingGuptaEfficiency_fixedSlope_iff [Nonempty ι] {X : Matrix ι κ ℝ} {y : ι → ℝ}
    {a : κ → ℝ} (hy_mean : sampleMean y ≠ 0) (b₀ : ℝ) :
    IsMaxOn (fun b : ℝ ↦ klingGuptaEfficiency (linearPred X a b) y) Set.univ b₀ ↔
      b₀ = fixedSlopeIntercept X y a :=
  (isMinOn_klingGuptaLoss_iff_isMaxOn_klingGuptaEfficiency
    (M := fun b : ℝ ↦ linearPred X a b)).symm.trans
    (isMinOn_klingGuptaLoss_fixedSlope_iff hy_mean b₀)

/-- Intercept decomposition of `sampleMSEVec` for a multiple-predictor linear model with fixed
slope vector `a`. -/
theorem sampleMSEVec_linearPred_intercept_eq [Nonempty ι] (X : Matrix ι κ ℝ) (y : ι → ℝ)
    (a : κ → ℝ) (b : ℝ) :
    sampleMSEVec (linearPred X a b) y =
      (b - fixedSlopeIntercept X y a) ^ 2 +
        sampleVariance (linearPred X a 0) + sampleVariance y -
        2 * sampleCovariance (linearPred X a 0) y := by
  rw [sampleMSEVec_eq_bias_sq_add_var_sub_cov, sampleMean_linearPred,
    sampleVariance_linearPred_eq_zero_intercept, sampleCovariance_linearPred,
    ← sampleCovariance_linearPred X a 0 y, fixedSlopeIntercept_def]
  ring

/-- Fixed-slope OLS/MSE optimality: on a nonempty sample, an intercept `b₀` globally minimizes
`b ↦ sampleMSEVec (linearPred X a b) y` over `Set.univ` if and only if
`b₀ = fixedSlopeIntercept X y a`. -/
theorem isMinOn_sampleMSEVec_fixedSlope_iff [Nonempty ι] {X : Matrix ι κ ℝ} {y : ι → ℝ}
    {a : κ → ℝ} (b₀ : ℝ) :
    IsMinOn (fun b : ℝ ↦ sampleMSEVec (linearPred X a b) y) Set.univ b₀ ↔
      b₀ = fixedSlopeIntercept X y a := by
  rw [isMinOn_univ_iff]
  constructor
  · intro hmin
    have hle := hmin (fixedSlopeIntercept X y a)
    rw [sampleMSEVec_linearPred_intercept_eq, sampleMSEVec_linearPred_intercept_eq, sub_self,
      zero_pow two_ne_zero] at hle
    have hsq0 : (b₀ - fixedSlopeIntercept X y a) ^ 2 = 0 :=
      le_antisymm (by linarith) (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · rintro rfl b
    rw [sampleMSEVec_linearPred_intercept_eq, sampleMSEVec_linearPred_intercept_eq, sub_self,
      zero_pow two_ne_zero]
    linarith [sq_nonneg (b - fixedSlopeIntercept X y a)]

/-- Fixed-slope Nash--Sutcliffe efficiency maximization: when `0 < sampleVariance y`, `b₀`
globally maximizes `b ↦ nashSutcliffeEfficiency (linearPred X a b) y` over `Set.univ` if and only
if `b₀ = fixedSlopeIntercept X y a`. -/
theorem isMaxOn_nashSutcliffeEfficiency_fixedSlope_iff {X : Matrix ι κ ℝ} {y : ι → ℝ}
    {a : κ → ℝ} (hy_var : 0 < sampleVariance y) (b₀ : ℝ) :
    IsMaxOn (fun b : ℝ ↦ nashSutcliffeEfficiency (linearPred X a b) y) Set.univ b₀ ↔
      b₀ = fixedSlopeIntercept X y a := by
  have : Nonempty ι := nonempty_of_sampleVariance_pos hy_var
  exact (isMaxOn_nashSutcliffeEfficiency_iff_isMinOn_sampleMSEVec
    (M := fun b : ℝ ↦ linearPred X a b) hy_var).trans
    (isMinOn_sampleMSEVec_fixedSlope_iff b₀)

/-- Equivalence of fixed-slope Kling--Gupta and OLS intercept estimation on a nonempty sample with
`sampleMean y ≠ 0`. -/
theorem isMinOn_klingGuptaLoss_fixedSlope_iff_isMinOn_sampleMSEVec [Nonempty ι] {X : Matrix ι κ ℝ}
    {y : ι → ℝ} {a : κ → ℝ} (hy_mean : sampleMean y ≠ 0) (b₀ : ℝ) :
    IsMinOn (fun b : ℝ ↦ klingGuptaLoss (linearPred X a b) y) Set.univ b₀ ↔
      IsMinOn (fun b : ℝ ↦ sampleMSEVec (linearPred X a b) y) Set.univ b₀ :=
  (isMinOn_klingGuptaLoss_fixedSlope_iff hy_mean b₀).trans
    (isMinOn_sampleMSEVec_fixedSlope_iff b₀).symm

end FixedSlopeIntercept

/-! ### Part 2: Fixed Intercept — Single-Predictor Slope Estimation -/

section FixedInterceptDefsAndBridge

variable {ι : Type*} [Fintype ι]

/-- Auxiliary mean ratio $u = \mu(x) / \mu(y)$ for fixed-intercept Kling--Gupta regression. -/
noncomputable def fixedIntParamU (x y : ι → ℝ) : ℝ :=
  sampleMean x / sampleMean y

lemma fixedIntParamU_def (x y : ι → ℝ) :
    fixedIntParamU x y = sampleMean x / sampleMean y := by rfl

/-- Auxiliary standard-deviation ratio $v = \sigma(x) / \sigma(y)$ for fixed-intercept
Kling--Gupta regression. -/
noncomputable def fixedIntParamV (x y : ι → ℝ) : ℝ :=
  sampleStdDev x / sampleStdDev y

lemma fixedIntParamV_def (x y : ι → ℝ) :
    fixedIntParamV x y = sampleStdDev x / sampleStdDev y := by rfl

/-- Strict positivity $0 < v$ whenever both predictor and response have positive sample
variance. -/
theorem fixedIntParamV_pos {x y : ι → ℝ} (hx_var : 0 < sampleVariance x)
    (hy_var : 0 < sampleVariance y) :
    0 < fixedIntParamV x y := by
  rw [fixedIntParamV_def]
  exact div_pos ((sampleStdDev_pos_iff_sampleVariance_pos x).mpr hx_var)
    ((sampleStdDev_pos_iff_sampleVariance_pos y).mpr hy_var)

/-- Auxiliary relative bias offset $w = 1 - b / \mu(y)$ for fixed-intercept Kling--Gupta
regression. -/
noncomputable def fixedIntParamW (y : ι → ℝ) (b : ℝ) : ℝ :=
  1 - b / sampleMean y

lemma fixedIntParamW_def (y : ι → ℝ) (b : ℝ) :
    fixedIntParamW y b = 1 - b / sampleMean y := by rfl

/-- Positive-branch candidate slope $a_+ = (w u + v) / (u^2 + v^2)$. -/
noncomputable def fixedIntSlopePos (u v w : ℝ) : ℝ :=
  (w * u + v) / (u ^ 2 + v ^ 2)

lemma fixedIntSlopePos_def (u v w : ℝ) :
    fixedIntSlopePos u v w = (w * u + v) / (u ^ 2 + v ^ 2) := by rfl

/-- Negative-branch candidate slope $a_- = (w u - v) / (u^2 + v^2)$. -/
noncomputable def fixedIntSlopeNeg (u v w : ℝ) : ℝ :=
  (w * u - v) / (u ^ 2 + v ^ 2)

lemma fixedIntSlopeNeg_def (u v w : ℝ) :
    fixedIntSlopeNeg u v w = (w * u - v) / (u ^ 2 + v ^ 2) := by rfl

/-- Reduced fixed-intercept Kling--Gupta loss
$L(a) = (w - a u)^2 + (1 - |a| v)^2 + (1 - \mathrm{sign}(a) \rho)^2$. -/
noncomputable def fixedIntLoss (u v w ρ a : ℝ) : ℝ :=
  (w - a * u) ^ 2 + (1 - |a| * v) ^ 2 + (1 - Real.sign a * ρ) ^ 2

lemma fixedIntLoss_def (u v w ρ a : ℝ) :
    fixedIntLoss u v w ρ a =
      (w - a * u) ^ 2 + (1 - |a| * v) ^ 2 + (1 - Real.sign a * ρ) ^ 2 := by rfl

/-- Exact algebraic bridge reducing `klingGuptaLoss (fun i ↦ a * x i + b) y` to `fixedIntLoss`
for every nonzero slope `a ≠ 0` on a nonempty finite sample. -/
theorem klingGuptaLoss_affine_eq_fixedIntLoss [Nonempty ι] (x y : ι → ℝ) (b : ℝ) {a : ℝ}
    (ha : a ≠ 0) :
    klingGuptaLoss (fun i ↦ a * x i + b) y =
      fixedIntLoss (fixedIntParamU x y) (fixedIntParamV x y) (fixedIntParamW y b)
        (empiricalCorrelation x y) a := by
  rw [klingGuptaLoss_eq_sum_sq, fixedIntLoss_def, fixedIntParamU_def, fixedIntParamV_def,
    fixedIntParamW_def, sampleMean_affine_pred, sampleStdDev_affine_pred,
    empiricalCorrelation_affine_pred ha]
  have h1 : 1 - (a * sampleMean x + b) / sampleMean y =
      (1 - b / sampleMean y) - a * (sampleMean x / sampleMean y) := by
    rw [add_div, mul_div_assoc]
    ring
  have h2 : |a| * sampleStdDev x / sampleStdDev y = |a| * (sampleStdDev x / sampleStdDev y) :=
    mul_div_assoc _ _ _
  rw [h1, h2]

/-- On a predictor with positive sample variance, the affine prediction `i ↦ a * x i + b` has
strictly positive sample variance if and only if `a ≠ 0`. -/
theorem sampleVariance_affine_pred_pos_iff {x : ι → ℝ} (hx_var : 0 < sampleVariance x)
    (b a : ℝ) :
    0 < sampleVariance (fun i ↦ a * x i + b) ↔ a ≠ 0 := by
  rw [sampleVariance_affine_pred]
  constructor
  · intro h ha
    subst ha
    simp at h
  · intro ha
    exact mul_pos (sq_pos_of_ne_zero ha) hx_var

end FixedInterceptDefsAndBridge

section FixedInterceptLimitsAndSquares

/-- Right-hand limit of `fixedIntLoss` as `a → 0⁺`: `(1 - ρ) ^ 2 + w ^ 2 + 1`. -/
theorem tendsto_fixedIntLoss_nhdsGT_zero (u v w ρ : ℝ) :
    Tendsto (fixedIntLoss u v w ρ) (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 - ρ) ^ 2 + w ^ 2 + 1)) := by
  have hev : (fun a : ℝ ↦ (w - a * u) ^ 2 + (1 - a * v) ^ 2 + (1 - ρ) ^ 2) =ᶠ[
      nhdsWithin 0 (Set.Ioi 0)] fixedIntLoss u v w ρ := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ha_pos : 0 < a := ha
    rw [fixedIntLoss_def, abs_of_pos ha_pos, Real.sign_of_pos ha_pos, one_mul]
  have hcont : Continuous (fun a : ℝ ↦ (w - a * u) ^ 2 + (1 - a * v) ^ 2 + (1 - ρ) ^ 2) := by
    fun_prop
  have ht : Tendsto (fun a : ℝ ↦ (w - a * u) ^ 2 + (1 - a * v) ^ 2 + (1 - ρ) ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((1 - ρ) ^ 2 + w ^ 2 + 1)) := by
    have h0 := hcont.tendsto 0
    have hval : (w - 0 * u) ^ 2 + (1 - 0 * v) ^ 2 + (1 - ρ) ^ 2 = (1 - ρ) ^ 2 + w ^ 2 + 1 := by
      ring
    rw [hval] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  exact ht.congr' hev

/-- Left-hand limit of `fixedIntLoss` as `a → 0⁻`: `(1 + ρ) ^ 2 + w ^ 2 + 1`. -/
theorem tendsto_fixedIntLoss_nhdsLT_zero (u v w ρ : ℝ) :
    Tendsto (fixedIntLoss u v w ρ) (nhdsWithin 0 (Set.Iio 0))
      (nhds ((1 + ρ) ^ 2 + w ^ 2 + 1)) := by
  have hev : (fun a : ℝ ↦ (w - a * u) ^ 2 + (1 + a * v) ^ 2 + (1 + ρ) ^ 2) =ᶠ[
      nhdsWithin 0 (Set.Iio 0)] fixedIntLoss u v w ρ := by
    filter_upwards [self_mem_nhdsWithin] with a ha
    have ha_neg : a < 0 := ha
    rw [fixedIntLoss_def, abs_of_neg ha_neg, Real.sign_of_neg ha_neg]
    ring
  have hcont : Continuous (fun a : ℝ ↦ (w - a * u) ^ 2 + (1 + a * v) ^ 2 + (1 + ρ) ^ 2) := by
    fun_prop
  have ht : Tendsto (fun a : ℝ ↦ (w - a * u) ^ 2 + (1 + a * v) ^ 2 + (1 + ρ) ^ 2)
      (nhdsWithin 0 (Set.Iio 0)) (nhds ((1 + ρ) ^ 2 + w ^ 2 + 1)) := by
    have h0 := hcont.tendsto 0
    have hval : (w - 0 * u) ^ 2 + (1 + 0 * v) ^ 2 + (1 + ρ) ^ 2 = (1 + ρ) ^ 2 + w ^ 2 + 1 := by
      ring
    rw [hval] at h0
    exact h0.mono_left nhdsWithin_le_nhds
  exact ht.congr' hev

/-- Jump discontinuity of `fixedIntLoss` at `a = 0` whenever `ρ ≠ 0`. -/
theorem not_continuousAt_fixedIntLoss_zero (u v w : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) :
    ¬ ContinuousAt (fixedIntLoss u v w ρ) 0 := by
  intro hcont
  have hpos : fixedIntLoss u v w ρ 0 = (1 - ρ) ^ 2 + w ^ 2 + 1 :=
    tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_fixedIntLoss_nhdsGT_zero u v w ρ)
  have hneg : fixedIntLoss u v w ρ 0 = (1 + ρ) ^ 2 + w ^ 2 + 1 :=
    tendsto_nhds_unique (hcont.tendsto.mono_left nhdsWithin_le_nhds)
      (tendsto_fixedIntLoss_nhdsLT_zero u v w ρ)
  have heq : (1 - ρ) ^ 2 + w ^ 2 + 1 = (1 + ρ) ^ 2 + w ^ 2 + 1 := hpos.symm.trans hneg
  exact hρ (by linarith)

/-- Divergence of `fixedIntLoss` to `+∞` as `a → +∞` whenever `0 < v`. -/
theorem tendsto_fixedIntLoss_atTop (u : ℝ) {v : ℝ} (hv : 0 < v) (w ρ : ℝ) :
    Tendsto (fixedIntLoss u v w ρ) atTop atTop := by
  have hlin : Tendsto (fun a : ℝ ↦ a * v - 1) atTop atTop :=
    (tendsto_id.atTop_mul_const hv).atTop_add tendsto_const_nhds
  have hsq : Tendsto (fun a : ℝ ↦ (a * v - 1) ^ 2) atTop atTop := by
    have hmul := hlin.atTop_mul_atTop₀ hlin
    simpa only [sq] using hmul
  refine tendsto_atTop_mono' atTop ?_ hsq
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  rw [fixedIntLoss_def, abs_of_pos ha]
  have h1 : (a * v - 1) ^ 2 = (1 - a * v) ^ 2 := by ring
  linarith [sq_nonneg (w - a * u), sq_nonneg (1 - Real.sign a * ρ)]

/-- Divergence of `fixedIntLoss` to `+∞` as `a → -∞` whenever `0 < v`. -/
theorem tendsto_fixedIntLoss_atBot (u : ℝ) {v : ℝ} (hv : 0 < v) (w ρ : ℝ) :
    Tendsto (fixedIntLoss u v w ρ) atBot atTop := by
  have hlin : Tendsto (fun a : ℝ ↦ (-a) * v - 1) atBot atTop :=
    (tendsto_neg_atBot_atTop.atTop_mul_const hv).atTop_add tendsto_const_nhds
  have hsq : Tendsto (fun a : ℝ ↦ ((-a) * v - 1) ^ 2) atBot atTop := by
    have hmul := hlin.atTop_mul_atTop₀ hlin
    simpa only [sq] using hmul
  refine tendsto_atTop_mono' atBot ?_ hsq
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with a ha
  rw [fixedIntLoss_def, abs_of_neg ha]
  have h1 : ((-a) * v - 1) ^ 2 = (1 - (-a) * v) ^ 2 := by ring
  linarith [sq_nonneg (w - a * u), sq_nonneg (1 - Real.sign a * ρ)]

/-- Right-hand limit of `a ↦ klingGuptaLoss (fun i ↦ a * x i + b) y` as `a → 0⁺`. -/
theorem tendsto_klingGuptaLoss_affine_nhdsGT_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    (x y : ι → ℝ) (b : ℝ) :
    Tendsto (fun a : ℝ ↦ klingGuptaLoss (fun i ↦ a * x i + b) y)
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds ((1 - empiricalCorrelation x y) ^ 2 + fixedIntParamW y b ^ 2 + 1)) := by
  refine (tendsto_fixedIntLoss_nhdsGT_zero (fixedIntParamU x y) (fixedIntParamV x y)
    (fixedIntParamW y b) (empiricalCorrelation x y)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (klingGuptaLoss_affine_eq_fixedIntLoss x y b (ne_of_gt ha)).symm

/-- Left-hand limit of `a ↦ klingGuptaLoss (fun i ↦ a * x i + b) y` as `a → 0⁻`. -/
theorem tendsto_klingGuptaLoss_affine_nhdsLT_zero {ι : Type*} [Fintype ι] [Nonempty ι]
    (x y : ι → ℝ) (b : ℝ) :
    Tendsto (fun a : ℝ ↦ klingGuptaLoss (fun i ↦ a * x i + b) y)
      (nhdsWithin 0 (Set.Iio 0))
      (nhds ((1 + empiricalCorrelation x y) ^ 2 + fixedIntParamW y b ^ 2 + 1)) := by
  refine (tendsto_fixedIntLoss_nhdsLT_zero (fixedIntParamU x y) (fixedIntParamV x y)
    (fixedIntParamW y b) (empiricalCorrelation x y)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a ha
  exact (klingGuptaLoss_affine_eq_fixedIntLoss x y b (ne_of_lt ha)).symm

/-- Divergence of `a ↦ klingGuptaLoss (fun i ↦ a * x i + b) y` to `+∞` as `a → +∞`. -/
theorem tendsto_klingGuptaLoss_affine_atTop {ι : Type*} [Fintype ι] {x y : ι → ℝ}
    (hx_var : 0 < sampleVariance x) (hy_var : 0 < sampleVariance y) (b : ℝ) :
    Tendsto (fun a : ℝ ↦ klingGuptaLoss (fun i ↦ a * x i + b) y) atTop atTop := by
  have : Nonempty ι := nonempty_of_sampleVariance_pos hx_var
  refine (tendsto_fixedIntLoss_atTop (fixedIntParamU x y) (fixedIntParamV_pos hx_var hy_var)
    (fixedIntParamW y b) (empiricalCorrelation x y)).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with a ha
  exact (klingGuptaLoss_affine_eq_fixedIntLoss x y b (ne_of_gt ha)).symm

/-- Divergence of `a ↦ klingGuptaLoss (fun i ↦ a * x i + b) y` to `+∞` as `a → -∞`. -/
theorem tendsto_klingGuptaLoss_affine_atBot {ι : Type*} [Fintype ι] {x y : ι → ℝ}
    (hx_var : 0 < sampleVariance x) (hy_var : 0 < sampleVariance y) (b : ℝ) :
    Tendsto (fun a : ℝ ↦ klingGuptaLoss (fun i ↦ a * x i + b) y) atBot atTop := by
  have : Nonempty ι := nonempty_of_sampleVariance_pos hx_var
  refine (tendsto_fixedIntLoss_atBot (fixedIntParamU x y) (fixedIntParamV_pos hx_var hy_var)
    (fixedIntParamW y b) (empiricalCorrelation x y)).congr' ?_
  filter_upwards [eventually_lt_atBot (0 : ℝ)] with a ha
  exact (klingGuptaLoss_affine_eq_fixedIntLoss x y b (ne_of_lt ha)).symm

/-- Completed-square representation of `fixedIntLoss` on `a > 0`. -/
theorem fixedIntLoss_pos_eq (u : ℝ) {v : ℝ} (hv : 0 < v) (w ρ : ℝ) {a : ℝ} (ha : 0 < a) :
    fixedIntLoss u v w ρ a =
      (u ^ 2 + v ^ 2) * (a - fixedIntSlopePos u v w) ^ 2 +
        (1 - ρ) ^ 2 + (u - w * v) ^ 2 / (u ^ 2 + v ^ 2) := by
  have hden : u ^ 2 + v ^ 2 ≠ 0 := by positivity
  rw [fixedIntLoss_def, fixedIntSlopePos_def, abs_of_pos ha, Real.sign_of_pos ha, one_mul]
  field_simp [hden]
  ring

/-- Completed-square representation of `fixedIntLoss` on `a < 0`. -/
theorem fixedIntLoss_neg_eq (u : ℝ) {v : ℝ} (hv : 0 < v) (w ρ : ℝ) {a : ℝ} (ha : a < 0) :
    fixedIntLoss u v w ρ a =
      (u ^ 2 + v ^ 2) * (a - fixedIntSlopeNeg u v w) ^ 2 +
        (1 + ρ) ^ 2 + (u + w * v) ^ 2 / (u ^ 2 + v ^ 2) := by
  have hden : u ^ 2 + v ^ 2 ≠ 0 := by positivity
  rw [fixedIntLoss_def, fixedIntSlopeNeg_def, abs_of_neg ha, Real.sign_of_neg ha]
  field_simp [hden]
  ring

/-- Unified completed-square representation of `fixedIntLoss` for every nonzero slope `a ≠ 0`. -/
theorem fixedIntLoss_completed_sq (u : ℝ) {v : ℝ} (hv : 0 < v) (w ρ : ℝ) {a : ℝ} (ha : a ≠ 0) :
    fixedIntLoss u v w ρ a =
      (u ^ 2 + v ^ 2) * (a - (w * u + Real.sign a * v) / (u ^ 2 + v ^ 2)) ^ 2 +
        (1 - Real.sign a * ρ) ^ 2 + (u - Real.sign a * w * v) ^ 2 / (u ^ 2 + v ^ 2) := by
  rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
  · rw [fixedIntLoss_neg_eq u hv w ρ ha_neg, fixedIntSlopeNeg_def, Real.sign_of_neg ha_neg]
    ring
  · rw [fixedIntLoss_pos_eq u hv w ρ ha_pos, fixedIntSlopePos_def, Real.sign_of_pos ha_pos]
    ring

/-- Evaluation of `fixedIntLoss` at the positive candidate slope `fixedIntSlopePos u v w` when
`0 < w * u + v`. -/
theorem fixedIntLoss_slopePos (u : ℝ) {v : ℝ} (hv : 0 < v) (w ρ : ℝ) (h : 0 < w * u + v) :
    fixedIntLoss u v w ρ (fixedIntSlopePos u v w) =
      (1 - ρ) ^ 2 + (u - w * v) ^ 2 / (u ^ 2 + v ^ 2) := by
  have hden : 0 < u ^ 2 + v ^ 2 := by positivity
  have ha : 0 < fixedIntSlopePos u v w := by
    rw [fixedIntSlopePos_def]
    exact div_pos h hden
  rw [fixedIntLoss_pos_eq u hv w ρ ha, sub_self, zero_pow two_ne_zero, mul_zero, zero_add]

/-- Evaluation of `fixedIntLoss` at the negative candidate slope `fixedIntSlopeNeg u v w` when
`w * u < v`. -/
theorem fixedIntLoss_slopeNeg (u : ℝ) {v : ℝ} (hv : 0 < v) (w ρ : ℝ) (h : w * u < v) :
    fixedIntLoss u v w ρ (fixedIntSlopeNeg u v w) =
      (1 + ρ) ^ 2 + (u + w * v) ^ 2 / (u ^ 2 + v ^ 2) := by
  have hden : 0 < u ^ 2 + v ^ 2 := by positivity
  have ha : fixedIntSlopeNeg u v w < 0 := by
    rw [fixedIntSlopeNeg_def]
    exact div_neg_of_neg_of_pos (by linarith) hden
  rw [fixedIntLoss_neg_eq u hv w ρ ha, sub_self, zero_pow two_ne_zero, mul_zero, zero_add]

/-- Lagrange inequality `(u - w * v) ^ 2 / (u ^ 2 + v ^ 2) ≤ w ^ 2 + 1` for `0 < v`. -/
theorem sq_sub_div_le_sq_add_one (u : ℝ) {v : ℝ} (hv : 0 < v) (w : ℝ) :
    (u - w * v) ^ 2 / (u ^ 2 + v ^ 2) ≤ w ^ 2 + 1 := by
  have hden : 0 < u ^ 2 + v ^ 2 := by positivity
  rw [div_le_iff₀ hden]
  nlinarith [sq_nonneg (w * u + v)]

/-- Equality in `(u - w * v) ^ 2 / (u ^ 2 + v ^ 2) = w ^ 2 + 1` holds if and only if
`w * u = -v`. -/
theorem sq_sub_div_eq_sq_add_one_iff (u : ℝ) {v : ℝ} (hv : 0 < v) (w : ℝ) :
    (u - w * v) ^ 2 / (u ^ 2 + v ^ 2) = w ^ 2 + 1 ↔ w * u = -v := by
  have hden : 0 < u ^ 2 + v ^ 2 := by positivity
  rw [div_eq_iff hden.ne']
  have hid : (w ^ 2 + 1) * (u ^ 2 + v ^ 2) - (u - w * v) ^ 2 = (w * u + v) ^ 2 := by ring
  constructor
  · intro h
    have hsq : (w * u + v) ^ 2 = 0 := by linarith
    linarith [sq_eq_zero_iff.mp hsq]
  · intro h
    have hsq : (w * u + v) ^ 2 = 0 := by rw [h]; ring
    linarith

/-- Lagrange inequality `(u + w * v) ^ 2 / (u ^ 2 + v ^ 2) ≤ w ^ 2 + 1` for `0 < v`. -/
theorem sq_add_div_le_sq_add_one (u : ℝ) {v : ℝ} (hv : 0 < v) (w : ℝ) :
    (u + w * v) ^ 2 / (u ^ 2 + v ^ 2) ≤ w ^ 2 + 1 := by
  have hden : 0 < u ^ 2 + v ^ 2 := by positivity
  rw [div_le_iff₀ hden]
  nlinarith [sq_nonneg (w * u - v)]

/-- Equality in `(u + w * v) ^ 2 / (u ^ 2 + v ^ 2) = w ^ 2 + 1` holds if and only if
`w * u = v`. -/
theorem sq_add_div_eq_sq_add_one_iff (u : ℝ) {v : ℝ} (hv : 0 < v) (w : ℝ) :
    (u + w * v) ^ 2 / (u ^ 2 + v ^ 2) = w ^ 2 + 1 ↔ w * u = v := by
  have hden : 0 < u ^ 2 + v ^ 2 := by positivity
  rw [div_eq_iff hden.ne']
  have hid : (w ^ 2 + 1) * (u ^ 2 + v ^ 2) - (u + w * v) ^ 2 = (w * u - v) ^ 2 := by ring
  constructor
  · intro h
    have hsq : (w * u - v) ^ 2 = 0 := by linarith
    linarith [sq_eq_zero_iff.mp hsq]
  · intro h
    have hsq : (w * u - v) ^ 2 = 0 := by rw [h]; ring
    linarith

/-- Loss difference between `fixedIntSlopePos u v w` and the left-hand limit at `0⁻`. -/
theorem fixedIntLoss_slopePos_sub_limitNeg (u : ℝ) {v : ℝ} (hv : 0 < v) (w ρ : ℝ)
    (h : 0 < w * u + v) :
    fixedIntLoss u v w ρ (fixedIntSlopePos u v w) - ((1 + ρ) ^ 2 + w ^ 2 + 1) =
      (u - w * v) ^ 2 / (u ^ 2 + v ^ 2) - (w ^ 2 + 1) - 4 * ρ := by
  rw [fixedIntLoss_slopePos u hv w ρ h]
  ring

/-- Loss difference between the two candidate slopes `fixedIntSlopePos u v w` and
`fixedIntSlopeNeg u v w` in the intermediate regime `-v < w * u < v`. -/
theorem fixedIntLoss_slopePos_sub_slopeNeg (u : ℝ) {v : ℝ} (hv : 0 < v) (w ρ : ℝ)
    (hlo : -v < w * u) (hhi : w * u < v) :
    fixedIntLoss u v w ρ (fixedIntSlopePos u v w) -
        fixedIntLoss u v w ρ (fixedIntSlopeNeg u v w) =
      -4 * (w * u * v / (u ^ 2 + v ^ 2) + ρ) := by
  have hden : u ^ 2 + v ^ 2 ≠ 0 := by positivity
  rw [fixedIntLoss_slopePos u hv w ρ (by linarith), fixedIntLoss_slopeNeg u hv w ρ hhi]
  field_simp [hden]
  ring

/-- Loss difference between `fixedIntSlopeNeg u v w` and the right-hand limit at `0⁺`. -/
theorem fixedIntLoss_slopeNeg_sub_limitPos (u : ℝ) {v : ℝ} (hv : 0 < v) (w ρ : ℝ)
    (h : w * u < v) :
    fixedIntLoss u v w ρ (fixedIntSlopeNeg u v w) - ((1 - ρ) ^ 2 + w ^ 2 + 1) =
      (u + w * v) ^ 2 / (u ^ 2 + v ^ 2) - (w ^ 2 + 1) + 4 * ρ := by
  rw [fixedIntLoss_slopeNeg u hv w ρ h]
  ring

/-- When `v ≤ w * u`, `fixedIntLoss` is strictly decreasing on `(-∞, 0)`. -/
theorem strictAntiOn_fixedIntLoss_Iio (u : ℝ) {v : ℝ} (hv : 0 < v) (w ρ : ℝ) (h : v ≤ w * u) :
    StrictAntiOn (fixedIntLoss u v w ρ) (Set.Iio 0) := by
  intro a₁ ha₁ a₂ ha₂ hlt
  have ha₁' : a₁ < 0 := ha₁
  have ha₂' : a₂ < 0 := ha₂
  have hden : 0 < u ^ 2 + v ^ 2 := by positivity
  have hneg_nonneg : 0 ≤ fixedIntSlopeNeg u v w := by
    rw [fixedIntSlopeNeg_def]
    exact div_nonneg (by linarith) hden.le
  have hsq : (a₂ - fixedIntSlopeNeg u v w) ^ 2 < (a₁ - fixedIntSlopeNeg u v w) ^ 2 := by nlinarith
  rw [fixedIntLoss_neg_eq u hv w ρ ha₁', fixedIntLoss_neg_eq u hv w ρ ha₂']
  nlinarith

/-- When `w * u ≤ -v`, `fixedIntLoss` is strictly increasing on `(0, ∞)`. -/
theorem strictMonoOn_fixedIntLoss_Ioi (u : ℝ) {v : ℝ} (hv : 0 < v) (w ρ : ℝ) (h : w * u ≤ -v) :
    StrictMonoOn (fixedIntLoss u v w ρ) (Set.Ioi 0) := by
  intro a₁ ha₁ a₂ ha₂ hlt
  have ha₁' : 0 < a₁ := ha₁
  have ha₂' : 0 < a₂ := ha₂
  have hden : 0 < u ^ 2 + v ^ 2 := by positivity
  have hpos_nonpos : fixedIntSlopePos u v w ≤ 0 := by
    rw [fixedIntSlopePos_def]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
  have hsq : (a₁ - fixedIntSlopePos u v w) ^ 2 < (a₂ - fixedIntSlopePos u v w) ^ 2 := by nlinarith
  rw [fixedIntLoss_pos_eq u hv w ρ ha₁', fixedIntLoss_pos_eq u hv w ρ ha₂']
  nlinarith

end FixedInterceptLimitsAndSquares

section FixedInterceptCharacterization

private lemma fixedIntLoss_pos_gt_limitPos {u v w ρ : ℝ} (hv : 0 < v) (h : w * u + v ≤ 0)
    {a : ℝ} (ha : 0 < a) :
    (1 - ρ) ^ 2 + w ^ 2 + 1 < fixedIntLoss u v w ρ a := by
  have hden : 0 < u ^ 2 + v ^ 2 := by positivity
  rw [fixedIntLoss_def, abs_of_pos ha, Real.sign_of_pos ha, one_mul]
  nlinarith [sq_pos_of_pos ha]

private lemma fixedIntLoss_neg_gt_limitNeg {u v w ρ : ℝ} (hv : 0 < v) (h : v ≤ w * u)
    {a : ℝ} (ha : a < 0) :
    (1 + ρ) ^ 2 + w ^ 2 + 1 < fixedIntLoss u v w ρ a := by
  have hden : 0 < u ^ 2 + v ^ 2 := by positivity
  rw [fixedIntLoss_def, abs_of_neg ha, Real.sign_of_neg ha]
  nlinarith [sq_pos_of_neg ha]

private lemma le_limitPos_of_forall_pos {u v w ρ c : ℝ}
    (h : ∀ t : ℝ, 0 < t → c ≤ fixedIntLoss u v w ρ t) :
    c ≤ (1 - ρ) ^ 2 + w ^ 2 + 1 := by
  refine ge_of_tendsto (tendsto_fixedIntLoss_nhdsGT_zero u v w ρ) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact h t ht

private lemma le_limitNeg_of_forall_neg {u v w ρ c : ℝ}
    (h : ∀ t : ℝ, t < 0 → c ≤ fixedIntLoss u v w ρ t) :
    c ≤ (1 + ρ) ^ 2 + w ^ 2 + 1 := by
  refine ge_of_tendsto (tendsto_fixedIntLoss_nhdsLT_zero u v w ρ) ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact h t ht

private lemma fixedIntLoss_pos_min_iff {u v w ρ : ℝ} (hv : 0 < v) {a : ℝ} (ha : 0 < a) :
    (∀ t : ℝ, 0 < t → fixedIntLoss u v w ρ a ≤ fixedIntLoss u v w ρ t) ↔
      0 < w * u + v ∧ a = fixedIntSlopePos u v w := by
  have hden : 0 < u ^ 2 + v ^ 2 := by positivity
  constructor
  · intro hmin
    have hwu : 0 < w * u + v := by
      by_contra hle
      push Not at hle
      have hlt : fixedIntLoss u v w ρ (a / 2) < fixedIntLoss u v w ρ a :=
        strictMonoOn_fixedIntLoss_Ioi u hv w ρ (by linarith)
          (Set.mem_Ioi.mpr (half_pos ha)) (Set.mem_Ioi.mpr ha) (half_lt_self ha)
      exact not_lt_of_ge (hmin (a / 2) (half_pos ha)) hlt
    have hap : 0 < fixedIntSlopePos u v w := by
      rw [fixedIntSlopePos_def]
      exact div_pos hwu hden
    have hle := hmin (fixedIntSlopePos u v w) hap
    rw [fixedIntLoss_pos_eq u hv w ρ ha, fixedIntLoss_slopePos u hv w ρ hwu] at hle
    have hsq0 : (a - fixedIntSlopePos u v w) ^ 2 = 0 := by
      nlinarith [sq_nonneg (a - fixedIntSlopePos u v w)]
    exact ⟨hwu, sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)⟩
  · rintro ⟨hwu, rfl⟩ t ht
    rw [fixedIntLoss_slopePos u hv w ρ hwu, fixedIntLoss_pos_eq u hv w ρ ht]
    nlinarith [sq_nonneg (t - fixedIntSlopePos u v w)]

private lemma fixedIntLoss_neg_min_iff {u v w ρ : ℝ} (hv : 0 < v) {a : ℝ} (ha : a < 0) :
    (∀ t : ℝ, t < 0 → fixedIntLoss u v w ρ a ≤ fixedIntLoss u v w ρ t) ↔
      w * u < v ∧ a = fixedIntSlopeNeg u v w := by
  have hden : 0 < u ^ 2 + v ^ 2 := by positivity
  constructor
  · intro hmin
    have hwu : w * u < v := by
      by_contra hge
      push Not at hge
      have hhalf_neg : a / 2 < 0 := by linarith
      have hlt : fixedIntLoss u v w ρ (a / 2) < fixedIntLoss u v w ρ a :=
        strictAntiOn_fixedIntLoss_Iio u hv w ρ hge
          (Set.mem_Iio.mpr ha) (Set.mem_Iio.mpr hhalf_neg) (by linarith)
      exact not_lt_of_ge (hmin (a / 2) hhalf_neg) hlt
    have han : fixedIntSlopeNeg u v w < 0 := by
      rw [fixedIntSlopeNeg_def]
      exact div_neg_of_neg_of_pos (by linarith) hden
    have hle := hmin (fixedIntSlopeNeg u v w) han
    rw [fixedIntLoss_neg_eq u hv w ρ ha, fixedIntLoss_slopeNeg u hv w ρ hwu] at hle
    have hsq0 : (a - fixedIntSlopeNeg u v w) ^ 2 = 0 := by
      nlinarith [sq_nonneg (a - fixedIntSlopeNeg u v w)]
    exact ⟨hwu, sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)⟩
  · rintro ⟨hwu, rfl⟩ t ht
    rw [fixedIntLoss_slopeNeg u hv w ρ hwu, fixedIntLoss_neg_eq u hv w ρ ht]
    nlinarith [sq_nonneg (t - fixedIntSlopeNeg u v w)]

/-- Complete global-minimum characterization of `fixedIntLoss u v w ρ` on `{t : ℝ | t ≠ 0}` for
every `0 < v`: a nonzero slope `a` globally minimizes `fixedIntLoss u v w ρ` over `{t | t ≠ 0}` if
and only if it satisfies the positive-branch or negative-branch optimality conditions. -/
theorem isMinOn_fixedIntLoss_iff (u : ℝ) {v : ℝ} (hv : 0 < v) (w ρ a : ℝ) :
    (a ≠ 0 ∧ IsMinOn (fixedIntLoss u v w ρ) {t : ℝ | t ≠ 0} a) ↔
      (a = fixedIntSlopePos u v w ∧
        ((v ≤ w * u ∧ (u - w * v) ^ 2 / (u ^ 2 + v ^ 2) ≤ 4 * ρ + w ^ 2 + 1) ∨
          (-v < w * u ∧ w * u < v ∧ -(w * u * v) / (u ^ 2 + v ^ 2) ≤ ρ))) ∨
      (a = fixedIntSlopeNeg u v w ∧
        ((w * u ≤ -v ∧ (u + w * v) ^ 2 / (u ^ 2 + v ^ 2) ≤ -4 * ρ + w ^ 2 + 1) ∨
          (-v < w * u ∧ w * u < v ∧ ρ ≤ -(w * u * v) / (u ^ 2 + v ^ 2)))) := by
  have hden : 0 < u ^ 2 + v ^ 2 := by positivity
  have hsplit : ∀ b : ℝ, IsMinOn (fixedIntLoss u v w ρ) {t : ℝ | t ≠ 0} b ↔
      (∀ t : ℝ, 0 < t → fixedIntLoss u v w ρ b ≤ fixedIntLoss u v w ρ t) ∧
      (∀ t : ℝ, t < 0 → fixedIntLoss u v w ρ b ≤ fixedIntLoss u v w ρ t) := fun b ↦ by
    rw [isMinOn_iff]
    refine ⟨fun h ↦ ⟨fun t ht ↦ h t (ne_of_gt ht), fun t ht ↦ h t (ne_of_lt ht)⟩,
      fun ⟨hp, hn⟩ t ht ↦ ?_⟩
    rcases lt_or_gt_of_ne ht with htn | htp
    · exact hn t htn
    · exact hp t htp
  constructor
  · rintro ⟨ha, hmin⟩
    obtain ⟨hmin_pos, hmin_neg⟩ := (hsplit a).mp hmin
    rcases lt_or_gt_of_ne ha with ha_neg | ha_pos
    · obtain ⟨hwu_lt, rfl⟩ := (fixedIntLoss_neg_min_iff hv ha_neg).mp hmin_neg
      right
      refine ⟨rfl, ?_⟩
      rcases le_or_gt (w * u) (-v) with hle | hgt
      · left
        refine ⟨hle, ?_⟩
        have hlim := le_limitPos_of_forall_pos hmin_pos
        have hdiff := fixedIntLoss_slopeNeg_sub_limitPos u hv w ρ hwu_lt
        linarith
      · right
        refine ⟨hgt, hwu_lt, ?_⟩
        have hap : 0 < fixedIntSlopePos u v w := by
          rw [fixedIntSlopePos_def]
          exact div_pos (by linarith) hden
        have hcmp := hmin_pos (fixedIntSlopePos u v w) hap
        have hdiff := fixedIntLoss_slopePos_sub_slopeNeg u hv w ρ hgt hwu_lt
        linarith [show -(w * u * v) / (u ^ 2 + v ^ 2) = -(w * u * v / (u ^ 2 + v ^ 2)) by ring]
    · obtain ⟨hwu_pos, rfl⟩ := (fixedIntLoss_pos_min_iff hv ha_pos).mp hmin_pos
      left
      refine ⟨rfl, ?_⟩
      rcases le_or_gt v (w * u) with hge | hlt
      · left
        refine ⟨hge, ?_⟩
        have hlim := le_limitNeg_of_forall_neg hmin_neg
        have hdiff := fixedIntLoss_slopePos_sub_limitNeg u hv w ρ hwu_pos
        linarith
      · right
        refine ⟨by linarith, hlt, ?_⟩
        have han : fixedIntSlopeNeg u v w < 0 := by
          rw [fixedIntSlopeNeg_def]
          exact div_neg_of_neg_of_pos (by linarith) hden
        have hcmp := hmin_neg (fixedIntSlopeNeg u v w) han
        have hdiff := fixedIntLoss_slopePos_sub_slopeNeg u hv w ρ (by linarith) hlt
        linarith [show -(w * u * v) / (u ^ 2 + v ^ 2) = -(w * u * v / (u ^ 2 + v ^ 2)) by ring]
  · rintro (⟨rfl, ⟨hge, hthr⟩ | ⟨hlo, hhi, hρ⟩⟩ | ⟨rfl, ⟨hle, hthr⟩ | ⟨hlo, hhi, hρ⟩⟩)
    · have hwu : 0 < w * u + v := by linarith
      have hap : 0 < fixedIntSlopePos u v w := by
        rw [fixedIntSlopePos_def]
        exact div_pos hwu hden
      refine ⟨hap.ne', (hsplit _).mpr ⟨(fixedIntLoss_pos_min_iff hv hap).mpr ⟨hwu, rfl⟩,
        fun t ht ↦ ?_⟩⟩
      have hgt := fixedIntLoss_neg_gt_limitNeg (u := u) (w := w) (ρ := ρ) hv hge ht
      have hdiff := fixedIntLoss_slopePos_sub_limitNeg u hv w ρ hwu
      linarith
    · have hwu : 0 < w * u + v := by linarith
      have hap : 0 < fixedIntSlopePos u v w := by
        rw [fixedIntSlopePos_def]
        exact div_pos hwu hden
      have han : fixedIntSlopeNeg u v w < 0 := by
        rw [fixedIntSlopeNeg_def]
        exact div_neg_of_neg_of_pos (by linarith) hden
      refine ⟨hap.ne', (hsplit _).mpr ⟨(fixedIntLoss_pos_min_iff hv hap).mpr ⟨hwu, rfl⟩,
        fun t ht ↦ ?_⟩⟩
      have hneg_le := (fixedIntLoss_neg_min_iff (ρ := ρ) hv han).mpr ⟨hhi, rfl⟩ t ht
      have hdiff := fixedIntLoss_slopePos_sub_slopeNeg u hv w ρ hlo hhi
      linarith [show -(w * u * v) / (u ^ 2 + v ^ 2) = -(w * u * v / (u ^ 2 + v ^ 2)) by ring]
    · have hwu : w * u < v := by linarith
      have han : fixedIntSlopeNeg u v w < 0 := by
        rw [fixedIntSlopeNeg_def]
        exact div_neg_of_neg_of_pos (by linarith) hden
      refine ⟨han.ne, (hsplit _).mpr ⟨fun t ht ↦ ?_,
        (fixedIntLoss_neg_min_iff hv han).mpr ⟨hwu, rfl⟩⟩⟩
      have hgt := fixedIntLoss_pos_gt_limitPos (u := u) (w := w) (ρ := ρ) hv (by linarith) ht
      have hdiff := fixedIntLoss_slopeNeg_sub_limitPos u hv w ρ hwu
      linarith
    · have han : fixedIntSlopeNeg u v w < 0 := by
        rw [fixedIntSlopeNeg_def]
        exact div_neg_of_neg_of_pos (by linarith) hden
      have hap : 0 < fixedIntSlopePos u v w := by
        rw [fixedIntSlopePos_def]
        exact div_pos (by linarith) hden
      refine ⟨han.ne, (hsplit _).mpr ⟨fun t ht ↦ ?_,
        (fixedIntLoss_neg_min_iff hv han).mpr ⟨hhi, rfl⟩⟩⟩
      have hpos_le := (fixedIntLoss_pos_min_iff (ρ := ρ) hv hap).mpr ⟨by linarith, rfl⟩ t ht
      have hdiff := fixedIntLoss_slopePos_sub_slopeNeg u hv w ρ hlo hhi
      linarith [show -(w * u * v) / (u ^ 2 + v ^ 2) = -(w * u * v / (u ^ 2 + v ^ 2)) by ring]

/-- Branch 1 of the fixed-intercept classification: unique global minimizer at
`fixedIntSlopePos u v w`. -/
theorem isMinOn_fixedIntLoss_branch1_iff (u : ℝ) {v : ℝ} (hv : 0 < v) (w ρ : ℝ)
    (h : (v ≤ w * u ∧ (u - w * v) ^ 2 / (u ^ 2 + v ^ 2) ≤ 4 * ρ + w ^ 2 + 1) ∨
      (-v < w * u ∧ w * u < v ∧ -(w * u * v) / (u ^ 2 + v ^ 2) < ρ)) (a : ℝ) :
    (a ≠ 0 ∧ IsMinOn (fixedIntLoss u v w ρ) {t : ℝ | t ≠ 0} a) ↔
      a = fixedIntSlopePos u v w := by
  rw [isMinOn_fixedIntLoss_iff u hv w ρ a]
  rcases h with ⟨hge, hthr⟩ | ⟨hlo, hhi, hρ⟩
  · constructor
    · rintro (⟨rfl, _⟩ | ⟨_, ⟨hle, _⟩ | ⟨_, hlt, _⟩⟩)
      · rfl
      · linarith
      · linarith
    · rintro rfl
      exact Or.inl ⟨rfl, Or.inl ⟨hge, hthr⟩⟩
  · constructor
    · rintro (⟨rfl, _⟩ | ⟨_, ⟨hle, _⟩ | ⟨_, _, hρle⟩⟩)
      · rfl
      · linarith
      · linarith
    · rintro rfl
      exact Or.inl ⟨rfl, Or.inr ⟨hlo, hhi, hρ.le⟩⟩

/-- Branch 2 of the fixed-intercept classification: unique global minimizer at
`fixedIntSlopeNeg u v w`. -/
theorem isMinOn_fixedIntLoss_branch2_iff (u : ℝ) {v : ℝ} (hv : 0 < v) (w ρ : ℝ)
    (h : (w * u ≤ -v ∧ (u + w * v) ^ 2 / (u ^ 2 + v ^ 2) ≤ -4 * ρ + w ^ 2 + 1) ∨
      (-v < w * u ∧ w * u < v ∧ ρ < -(w * u * v) / (u ^ 2 + v ^ 2))) (a : ℝ) :
    (a ≠ 0 ∧ IsMinOn (fixedIntLoss u v w ρ) {t : ℝ | t ≠ 0} a) ↔
      a = fixedIntSlopeNeg u v w := by
  rw [isMinOn_fixedIntLoss_iff u hv w ρ a]
  rcases h with ⟨hle, hthr⟩ | ⟨hlo, hhi, hρ⟩
  · constructor
    · rintro (⟨_, ⟨hge, _⟩ | ⟨hgt, _, _⟩⟩ | ⟨rfl, _⟩)
      · linarith
      · linarith
      · rfl
    · rintro rfl
      exact Or.inr ⟨rfl, Or.inl ⟨hle, hthr⟩⟩
  · constructor
    · rintro (⟨_, ⟨hge, _⟩ | ⟨_, _, hρge⟩⟩ | ⟨rfl, _⟩)
      · linarith
      · linarith
      · rfl
    · rintro rfl
      exact Or.inr ⟨rfl, Or.inr ⟨hlo, hhi, hρ.le⟩⟩

/-- Branch 3 of the fixed-intercept classification: exact pair of distinct global minimizers
`fixedIntSlopePos u v w` and `fixedIntSlopeNeg u v w`. -/
theorem isMinOn_fixedIntLoss_branch3_iff (u : ℝ) {v : ℝ} (hv : 0 < v) (w ρ : ℝ)
    (hlo : -v < w * u) (hhi : w * u < v) (hρ : ρ = -(w * u * v) / (u ^ 2 + v ^ 2)) (a : ℝ) :
    (a ≠ 0 ∧ IsMinOn (fixedIntLoss u v w ρ) {t : ℝ | t ≠ 0} a) ↔
      a = fixedIntSlopePos u v w ∨ a = fixedIntSlopeNeg u v w := by
  rw [isMinOn_fixedIntLoss_iff u hv w ρ a]
  constructor
  · rintro (⟨rfl, _⟩ | ⟨rfl, _⟩)
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact Or.inl ⟨rfl, Or.inr ⟨hlo, hhi, hρ.ge⟩⟩
    · exact Or.inr ⟨rfl, Or.inr ⟨hlo, hhi, hρ.le⟩⟩

/-- Distinctness of the two candidate slopes `fixedIntSlopeNeg u v w < fixedIntSlopePos u v w`
whenever `0 < v`. -/
theorem fixedIntSlopeNeg_lt_fixedIntSlopePos (u : ℝ) {v : ℝ} (hv : 0 < v) (w : ℝ) :
    fixedIntSlopeNeg u v w < fixedIntSlopePos u v w := by
  have hden : 0 < u ^ 2 + v ^ 2 := by positivity
  rw [fixedIntSlopeNeg_def, fixedIntSlopePos_def, div_lt_div_iff_of_pos_right hden]
  linarith

/-- Branch 4 of the fixed-intercept classification: nonexistence of any global minimizer of
`fixedIntLoss u v w ρ` on `{t : ℝ | t ≠ 0}`. -/
theorem not_isMinOn_fixedIntLoss_branch4 (u : ℝ) {v : ℝ} (hv : 0 < v) (w ρ : ℝ)
    (h : (v ≤ w * u ∧ 4 * ρ + w ^ 2 + 1 < (u - w * v) ^ 2 / (u ^ 2 + v ^ 2)) ∨
      (w * u ≤ -v ∧ -4 * ρ + w ^ 2 + 1 < (u + w * v) ^ 2 / (u ^ 2 + v ^ 2))) :
    ∀ a : ℝ, a ≠ 0 → ¬ IsMinOn (fixedIntLoss u v w ρ) {t : ℝ | t ≠ 0} a := by
  intro a ha hmin
  have hiff := (isMinOn_fixedIntLoss_iff u hv w ρ a).mp ⟨ha, hmin⟩
  rcases h with ⟨hge, hlt⟩ | ⟨hle, hlt⟩
  · rcases hiff with ⟨_, ⟨_, hle'⟩ | ⟨_, hlt', _⟩⟩ | ⟨_, ⟨hle', _⟩ | ⟨_, hlt', _⟩⟩ <;> linarith
  · rcases hiff with ⟨_, ⟨hge', _⟩ | ⟨hgt', _, _⟩⟩ | ⟨_, ⟨_, hle'⟩ | ⟨hgt', _, _⟩⟩ <;> linarith

/-- Automatic Case 1 optimality for nonnegative correlation: whenever `v ≤ w * u` and `0 ≤ ρ`,
`fixedIntSlopePos u v w` is the unique global minimizer of `fixedIntLoss u v w ρ` on
`{t | t ≠ 0}`. -/
theorem isMinOn_fixedIntLoss_case1_of_nonneg (u : ℝ) {v : ℝ} (hv : 0 < v) (w ρ : ℝ)
    (hge : v ≤ w * u) (hρ : 0 ≤ ρ) (a : ℝ) :
    (a ≠ 0 ∧ IsMinOn (fixedIntLoss u v w ρ) {t : ℝ | t ≠ 0} a) ↔
      a = fixedIntSlopePos u v w :=
  isMinOn_fixedIntLoss_branch1_iff u hv w ρ
    (Or.inl ⟨hge, by linarith [sq_sub_div_le_sq_add_one u hv w]⟩) a

/-- Automatic Case 3 optimality for nonpositive correlation: whenever `w * u ≤ -v` and `ρ ≤ 0`,
`fixedIntSlopeNeg u v w` is the unique global minimizer of `fixedIntLoss u v w ρ` on
`{t | t ≠ 0}`. -/
theorem isMinOn_fixedIntLoss_case3_of_nonpos (u : ℝ) {v : ℝ} (hv : 0 < v) (w ρ : ℝ)
    (hle : w * u ≤ -v) (hρ : ρ ≤ 0) (a : ℝ) :
    (a ≠ 0 ∧ IsMinOn (fixedIntLoss u v w ρ) {t : ℝ | t ≠ 0} a) ↔
      a = fixedIntSlopeNeg u v w :=
  isMinOn_fixedIntLoss_branch2_iff u hv w ρ
    (Or.inl ⟨hle, by linarith [sq_add_div_le_sq_add_one u hv w]⟩) a

section LiftedToKlingGuptaLoss

variable {ι : Type*} [Fintype ι]

/-- Lifted global-minimum characterization of `a ↦ klingGuptaLoss (fun i ↦ a * x i + b) y` on the
admissible slope domain `{t : ℝ | t ≠ 0}` for nonconstant predictor `x` and target `y`. -/
theorem isMinOn_klingGuptaLoss_fixedIntercept_iff {x y : ι → ℝ} (hx_var : 0 < sampleVariance x)
    (hy_var : 0 < sampleVariance y) (b a : ℝ) :
    (a ≠ 0 ∧ IsMinOn (fun t : ℝ ↦ klingGuptaLoss (fun i ↦ t * x i + b) y) {t : ℝ | t ≠ 0} a) ↔
      let u := fixedIntParamU x y
      let v := fixedIntParamV x y
      let w := fixedIntParamW y b
      let ρ := empiricalCorrelation x y
      (a = fixedIntSlopePos u v w ∧
        ((v ≤ w * u ∧ (u - w * v) ^ 2 / (u ^ 2 + v ^ 2) ≤ 4 * ρ + w ^ 2 + 1) ∨
          (-v < w * u ∧ w * u < v ∧ -(w * u * v) / (u ^ 2 + v ^ 2) ≤ ρ))) ∨
      (a = fixedIntSlopeNeg u v w ∧
        ((w * u ≤ -v ∧ (u + w * v) ^ 2 / (u ^ 2 + v ^ 2) ≤ -4 * ρ + w ^ 2 + 1) ∨
          (-v < w * u ∧ w * u < v ∧ ρ ≤ -(w * u * v) / (u ^ 2 + v ^ 2)))) := by
  have : Nonempty ι := nonempty_of_sampleVariance_pos hx_var
  have hv : 0 < fixedIntParamV x y := fixedIntParamV_pos hx_var hy_var
  have heq : (a ≠ 0 ∧
      IsMinOn (fun t : ℝ ↦ klingGuptaLoss (fun i ↦ t * x i + b) y) {t : ℝ | t ≠ 0} a) ↔
      (a ≠ 0 ∧ IsMinOn (fixedIntLoss (fixedIntParamU x y) (fixedIntParamV x y)
        (fixedIntParamW y b) (empiricalCorrelation x y)) {t : ℝ | t ≠ 0} a) := by
    refine and_congr_right fun ha ↦ ?_
    simp only [isMinOn_iff, Set.mem_ofPred_eq]
    refine forall₂_congr fun t ht ↦ ?_
    rw [klingGuptaLoss_affine_eq_fixedIntLoss x y b ha,
      klingGuptaLoss_affine_eq_fixedIntLoss x y b ht]
  exact heq.trans (isMinOn_fixedIntLoss_iff (fixedIntParamU x y) hv (fixedIntParamW y b)
    (empiricalCorrelation x y) a)

/-- Lifted global-maximum characterization of `a ↦ klingGuptaEfficiency (fun i ↦ a * x i + b) y`
on `{t : ℝ | t ≠ 0}`. -/
theorem isMaxOn_klingGuptaEfficiency_fixedIntercept_iff {x y : ι → ℝ}
    (hx_var : 0 < sampleVariance x) (hy_var : 0 < sampleVariance y) (b a : ℝ) :
    (a ≠ 0 ∧
      IsMaxOn (fun t : ℝ ↦ klingGuptaEfficiency (fun i ↦ t * x i + b) y) {t : ℝ | t ≠ 0} a) ↔
      let u := fixedIntParamU x y
      let v := fixedIntParamV x y
      let w := fixedIntParamW y b
      let ρ := empiricalCorrelation x y
      (a = fixedIntSlopePos u v w ∧
        ((v ≤ w * u ∧ (u - w * v) ^ 2 / (u ^ 2 + v ^ 2) ≤ 4 * ρ + w ^ 2 + 1) ∨
          (-v < w * u ∧ w * u < v ∧ -(w * u * v) / (u ^ 2 + v ^ 2) ≤ ρ))) ∨
      (a = fixedIntSlopeNeg u v w ∧
        ((w * u ≤ -v ∧ (u + w * v) ^ 2 / (u ^ 2 + v ^ 2) ≤ -4 * ρ + w ^ 2 + 1) ∨
          (-v < w * u ∧ w * u < v ∧ ρ ≤ -(w * u * v) / (u ^ 2 + v ^ 2)))) :=
  (and_congr_right' (isMinOn_klingGuptaLoss_iff_isMaxOn_klingGuptaEfficiency
    (M := fun t : ℝ ↦ fun i ↦ t * x i + b)).symm).trans
    (isMinOn_klingGuptaLoss_fixedIntercept_iff hx_var hy_var b a)

end LiftedToKlingGuptaLoss

end FixedInterceptCharacterization

section FixedInterceptOLS

variable {ι : Type*} [Fintype ι]

/-- Fixed-intercept OLS slope estimator
$\hat{a}_{\mathrm{OLS}} = (\rho(x, y) \sigma(x) \sigma(y) + \mu(x)(\mu(y) - b)) /
(\mu(x)^2 + \sigma^2(x))$. -/
noncomputable def fixedIntOlsSlope (x y : ι → ℝ) (b : ℝ) : ℝ :=
  (empiricalCorrelation x y * sampleStdDev x * sampleStdDev y +
    sampleMean x * (sampleMean y - b)) / (sampleMean x ^ 2 + sampleVariance x)

lemma fixedIntOlsSlope_def (x y : ι → ℝ) (b : ℝ) :
    fixedIntOlsSlope x y b =
      (empiricalCorrelation x y * sampleStdDev x * sampleStdDev y +
        sampleMean x * (sampleMean y - b)) / (sampleMean x ^ 2 + sampleVariance x) := by rfl

/-- Unconditional covariance-correlation identity
$\rho(x, y)\,\sigma(x)\,\sigma(y) = \mathrm{Cov}_n(x, y)$ holding even on degenerate constant
vectors. -/
theorem empiricalCorrelation_mul_sampleStdDev_eq_sampleCovariance (x y : ι → ℝ) :
    empiricalCorrelation x y * sampleStdDev x * sampleStdDev y = sampleCovariance x y := by
  rcases eq_or_ne (sampleStdDev x) 0 with hx0 | hxne
  · have hcov : sampleCovariance x y = 0 := by
      have hle := abs_sampleCovariance_le x y
      rw [hx0, zero_mul] at hle
      exact abs_nonpos_iff.mp hle
    rw [hx0, mul_zero, zero_mul, hcov]
  · rcases eq_or_ne (sampleStdDev y) 0 with hy0 | hyne
    · have hcov : sampleCovariance x y = 0 := by
        have hle := abs_sampleCovariance_le x y
        rw [hy0, mul_zero] at hle
        exact abs_nonpos_iff.mp hle
      rw [hy0, mul_zero, hcov]
    · rw [empiricalCorrelation_def]
      field_simp [hxne, hyne]

/-- Completed-square decomposition of `sampleMSEVec (fun i ↦ a * x i + b) y` with respect to the
slope `a` around `fixedIntOlsSlope x y b`. -/
theorem sampleMSEVec_affine_pred_eq {x : ι → ℝ} (hx_var : 0 < sampleVariance x) (y : ι → ℝ)
    (b a : ℝ) :
    sampleMSEVec (fun i ↦ a * x i + b) y =
      (sampleMean x ^ 2 + sampleVariance x) * (a - fixedIntOlsSlope x y b) ^ 2 +
        ((sampleMean y - b) ^ 2 + sampleVariance y -
          (sampleCovariance x y + sampleMean x * (sampleMean y - b)) ^ 2 /
            (sampleMean x ^ 2 + sampleVariance x)) := by
  have : Nonempty ι := nonempty_of_sampleVariance_pos hx_var
  have hden : sampleMean x ^ 2 + sampleVariance x ≠ 0 := by positivity
  have hcov : sampleCovariance (fun i ↦ a * x i + b) y = a * sampleCovariance x y := by
    rw [sampleCovariance_add_const_left, sampleCovariance_const_mul_left]
  rw [sampleMSEVec_eq_bias_sq_add_var_sub_cov, sampleMean_affine_pred, sampleVariance_affine_pred,
    hcov, fixedIntOlsSlope_def, empiricalCorrelation_mul_sampleStdDev_eq_sampleCovariance]
  field_simp [hden]
  ring

/-- Fixed-intercept OLS optimality: whenever `0 < sampleVariance x`, `fixedIntOlsSlope x y b`
always exists and is the unique global minimizer of `a ↦ sampleMSEVec (fun i ↦ a * x i + b) y`
over `Set.univ`. -/
theorem isMinOn_sampleMSEVec_fixedIntercept_iff {x : ι → ℝ} (hx_var : 0 < sampleVariance x)
    (y : ι → ℝ) (b a₀ : ℝ) :
    IsMinOn (fun a : ℝ ↦ sampleMSEVec (fun i ↦ a * x i + b) y) Set.univ a₀ ↔
      a₀ = fixedIntOlsSlope x y b := by
  have hden : 0 < sampleMean x ^ 2 + sampleVariance x := by positivity
  rw [isMinOn_univ_iff]
  constructor
  · intro hmin
    have hle := hmin (fixedIntOlsSlope x y b)
    rw [sampleMSEVec_affine_pred_eq hx_var, sampleMSEVec_affine_pred_eq hx_var, sub_self,
      zero_pow two_ne_zero, mul_zero] at hle
    have hsq0 : (a₀ - fixedIntOlsSlope x y b) ^ 2 = 0 := by
      nlinarith [sq_nonneg (a₀ - fixedIntOlsSlope x y b)]
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · rintro rfl a
    rw [sampleMSEVec_affine_pred_eq hx_var, sampleMSEVec_affine_pred_eq hx_var, sub_self,
      zero_pow two_ne_zero, mul_zero]
    nlinarith [sq_nonneg (a - fixedIntOlsSlope x y b)]

/-- Fixed-intercept Nash--Sutcliffe efficiency maximization: whenever `0 < sampleVariance x` and
`0 < sampleVariance y`, `fixedIntOlsSlope x y b` is the unique global maximizer of
`a ↦ nashSutcliffeEfficiency (fun i ↦ a * x i + b) y` over `Set.univ`. -/
theorem isMaxOn_nashSutcliffeEfficiency_fixedIntercept_iff {x y : ι → ℝ}
    (hx_var : 0 < sampleVariance x) (hy_var : 0 < sampleVariance y) (b a₀ : ℝ) :
    IsMaxOn (fun a : ℝ ↦ nashSutcliffeEfficiency (fun i ↦ a * x i + b) y) Set.univ a₀ ↔
      a₀ = fixedIntOlsSlope x y b :=
  (isMaxOn_nashSutcliffeEfficiency_iff_isMinOn_sampleMSEVec
    (M := fun a : ℝ ↦ fun i ↦ a * x i + b) hy_var).trans
    (isMinOn_sampleMSEVec_fixedIntercept_iff hx_var y b a₀)

end FixedInterceptOLS

/-! ### Part 3: Concrete Fixed-Intercept Numerical Witnesses -/

section ConcreteWitnesses

private lemma figure4_sample_stats :
    let x : Fin 2 → ℝ := ![1, 3]
    let y : Fin 2 → ℝ := ![2, 0]
    sampleMean x = 2 ∧ sampleMean y = 1 ∧
      sampleVariance x = 1 ∧ sampleVariance y = 1 ∧
      sampleStdDev x = 1 ∧ sampleStdDev y = 1 ∧
      empiricalCorrelation x y = -1 := by
  intro x y
  have hxm : sampleMean x = 2 := by
    rw [sampleMean_apply, Fin.sum_univ_two, Fintype.card_fin]
    norm_num [x]
  have hym : sampleMean y = 1 := by
    rw [sampleMean_apply, Fin.sum_univ_two, Fintype.card_fin]
    norm_num [y]
  have hxv : sampleVariance x = 1 := by
    rw [sampleVariance_def, sampleCentralMoment_def, hxm, Fin.sum_univ_two, Fintype.card_fin]
    norm_num [x]
  have hyv : sampleVariance y = 1 := by
    rw [sampleVariance_def, sampleCentralMoment_def, hym, Fin.sum_univ_two, Fintype.card_fin]
    norm_num [y]
  have hxs : sampleStdDev x = 1 := by rw [sampleStdDev_def, hxv, Real.sqrt_one]
  have hys : sampleStdDev y = 1 := by rw [sampleStdDev_def, hyv, Real.sqrt_one]
  have hcov : sampleCovariance x y = -1 := by
    rw [sampleCovariance_def, hxm, hym, Fin.sum_univ_two, Fintype.card_fin]
    norm_num [x, y]
  have hcorr : empiricalCorrelation x y = -1 := by
    rw [empiricalCorrelation_def, hcov, hxs, hys]
    norm_num
  exact ⟨hxm, hym, hxv, hyv, hxs, hys, hcorr⟩

/-- Panel (a) benchmark on `Fin 2 → ℝ` (`x = ![1, 3]`, `y = ![2, 0]`, `μ(x) = 2`, `μ(y) = 1`,
`σ(x) = 1`, `σ(y) = 1`, `ρ(x, y) = -1`, `b₀ = -4 / 5`): `a_+ = 23 / 25` is the unique global
minimizer of `a ↦ klingGuptaLoss (fun i ↦ a * x i + b₀) y` on `{a | a ≠ 0}`, strictly beating both
one-sided limits at `0⁺` (`206 / 25`) and `0⁻` (`106 / 25`). -/
theorem figure4_panelA_global_min :
    let x : Fin 2 → ℝ := ![1, 3]
    let y : Fin 2 → ℝ := ![2, 0]
    let b₀ : ℝ := -(4 / 5)
    (∀ a : ℝ, (a ≠ 0 ∧
        IsMinOn (fun t : ℝ ↦ klingGuptaLoss (fun i ↦ t * x i + b₀) y) {t : ℝ | t ≠ 0} a) ↔
        a = 23 / 25) ∧
      klingGuptaLoss (fun i ↦ (23 / 25 : ℝ) * x i + b₀) y = 501 / 125 ∧
      klingGuptaLoss (fun i ↦ (23 / 25 : ℝ) * x i + b₀) y <
        (1 - empiricalCorrelation x y) ^ 2 + fixedIntParamW y b₀ ^ 2 + 1 ∧
      klingGuptaLoss (fun i ↦ (23 / 25 : ℝ) * x i + b₀) y <
        (1 + empiricalCorrelation x y) ^ 2 + fixedIntParamW y b₀ ^ 2 + 1 := by
  intro x y b₀
  obtain ⟨hxm, hym, hxv, hyv, hxs, hys, hcorr⟩ := figure4_sample_stats
  have hx_var : 0 < sampleVariance x := by rw [hxv]; norm_num
  have hy_var : 0 < sampleVariance y := by rw [hyv]; norm_num
  have hu : fixedIntParamU x y = 2 := by rw [fixedIntParamU_def, hxm, hym]; norm_num
  have hv : fixedIntParamV x y = 1 := by rw [fixedIntParamV_def, hxs, hys]; norm_num
  have hw : fixedIntParamW y b₀ = 9 / 5 := by rw [fixedIntParamW_def, hym]; norm_num [b₀]
  have hap : fixedIntSlopePos 2 1 (9 / 5) = 23 / 25 := by rw [fixedIntSlopePos_def]; norm_num
  have hloss : klingGuptaLoss (fun i ↦ (23 / 25 : ℝ) * x i + b₀) y = 501 / 125 := by
    rw [klingGuptaLoss_affine_eq_fixedIntLoss x y b₀ (by norm_num), hu, hv, hw, hcorr, ← hap,
      fixedIntLoss_slopePos 2 (by norm_num) (9 / 5) (-1) (by norm_num)]
    norm_num
  refine ⟨fun a ↦ ?_, hloss, ?_, ?_⟩
  · rw [isMinOn_klingGuptaLoss_fixedIntercept_iff hx_var hy_var b₀ a]
    dsimp only
    rw [hu, hv, hw, hcorr, hap]
    have hbr := isMinOn_fixedIntLoss_branch1_iff 2 (by norm_num : (0 : ℝ) < 1) (9 / 5) (-1)
      (Or.inl ⟨by norm_num, by norm_num⟩) a
    rw [isMinOn_fixedIntLoss_iff 2 (by norm_num : (0 : ℝ) < 1) (9 / 5) (-1) a, hap] at hbr
    exact hbr
  · rw [hloss, hcorr, hw]; norm_num
  · rw [hloss, hcorr, hw]; norm_num

/-- Panel (b) benchmark on `Fin 2 → ℝ` (`x = ![1, 3]`, `y = ![2, 0]`, `b₀ = 1 / 2`): no global
minimum of `a ↦ klingGuptaLoss (fun i ↦ a * x i + b₀) y` exists on `{a | a ≠ 0}`, the loss is
strictly decreasing on `(-∞, 0)`, and yet `fixedIntOlsSlope x y (1 / 2) = 0` is the unique global
minimizer of `a ↦ sampleMSEVec (fun i ↦ a * x i + b₀) y` over `Set.univ`. -/
theorem figure4_panelB_no_global_min :
    let x : Fin 2 → ℝ := ![1, 3]
    let y : Fin 2 → ℝ := ![2, 0]
    let b₀ : ℝ := 1 / 2
    (∀ a : ℝ, a ≠ 0 →
        ¬ IsMinOn (fun t : ℝ ↦ klingGuptaLoss (fun i ↦ t * x i + b₀) y) {t : ℝ | t ≠ 0} a) ∧
      StrictAntiOn (fun t : ℝ ↦ klingGuptaLoss (fun i ↦ t * x i + b₀) y) (Set.Iio 0) ∧
      fixedIntOlsSlope x y b₀ = 0 ∧
      (∀ a : ℝ, IsMinOn (fun t : ℝ ↦ sampleMSEVec (fun i ↦ t * x i + b₀) y) Set.univ a ↔
        a = 0) := by
  intro x y b₀
  obtain ⟨hxm, hym, hxv, hyv, hxs, hys, hcorr⟩ := figure4_sample_stats
  have hx_var : 0 < sampleVariance x := by rw [hxv]; norm_num
  have hy_var : 0 < sampleVariance y := by rw [hyv]; norm_num
  have hu : fixedIntParamU x y = 2 := by rw [fixedIntParamU_def, hxm, hym]; norm_num
  have hv : fixedIntParamV x y = 1 := by rw [fixedIntParamV_def, hxs, hys]; norm_num
  have hw : fixedIntParamW y b₀ = 1 / 2 := by rw [fixedIntParamW_def, hym]; norm_num [b₀]
  have hols : fixedIntOlsSlope x y b₀ = 0 := by
    rw [fixedIntOlsSlope_def, hcorr, hxs, hys, hxm, hym, hxv]
    norm_num [b₀]
  refine ⟨fun a ha hmin ↦ ?_, ?_, hols, fun a ↦ ?_⟩
  · have hiff := (isMinOn_klingGuptaLoss_fixedIntercept_iff hx_var hy_var b₀ a).mp ⟨ha, hmin⟩
    dsimp only at hiff
    rw [hu, hv, hw, hcorr] at hiff
    have hneg := not_isMinOn_fixedIntLoss_branch4 2 (by norm_num : (0 : ℝ) < 1) (1 / 2) (-1)
      (Or.inl ⟨by norm_num, by norm_num⟩) a
    have hcontra :=
      (isMinOn_fixedIntLoss_iff 2 (by norm_num : (0 : ℝ) < 1) (1 / 2) (-1) a).mpr hiff
    exact hneg hcontra.1 hcontra.2
  · intro a₁ ha₁ a₂ ha₂ hlt
    dsimp only
    rw [klingGuptaLoss_affine_eq_fixedIntLoss x y b₀ (ne_of_lt ha₁),
      klingGuptaLoss_affine_eq_fixedIntLoss x y b₀ (ne_of_lt ha₂), hu, hv, hw, hcorr]
    exact strictAntiOn_fixedIntLoss_Iio 2 (by norm_num) (1 / 2) (-1) (by norm_num) ha₁ ha₂ hlt
  · rw [isMinOn_sampleMSEVec_fixedIntercept_iff hx_var y b₀ a, hols]

/-- Branch 3 witness on `Fin 4 → ℝ` (`x = ![0, 2, 0, 2]`, `y = ![0, 0, 2, 2]`, `b₀ = 1`, where
`u = 1`, `v = 1`, `w = 0`, `ρ = 0`; note that Branch 3 strictly requires `|ρ| < 1` and therefore
cannot occur on `Fin 2 → ℝ`): the Kling--Gupta loss attains its global minimum on `{a | a ≠ 0}` at
precisely two distinct symmetric slopes `a = 1 / 2` and `a = -(1 / 2)`. -/
theorem fixedIntercept_two_global_mins_witness :
    let x : Fin 4 → ℝ := ![0, 2, 0, 2]
    let y : Fin 4 → ℝ := ![0, 0, 2, 2]
    let b₀ : ℝ := 1
    ∀ a : ℝ,
      (a ≠ 0 ∧
        IsMinOn (fun t : ℝ ↦ klingGuptaLoss (fun i ↦ t * x i + b₀) y) {t : ℝ | t ≠ 0} a) ↔
      a = 1 / 2 ∨ a = -(1 / 2) := by
  intro x y b₀ a
  have hxm : sampleMean x = 1 := by
    rw [sampleMean_apply, Fin.sum_univ_four, Fintype.card_fin]
    norm_num [x]
  have hym : sampleMean y = 1 := by
    rw [sampleMean_apply, Fin.sum_univ_four, Fintype.card_fin]
    norm_num [y]
  have hxv : sampleVariance x = 1 := by
    rw [sampleVariance_def, sampleCentralMoment_def, hxm, Fin.sum_univ_four, Fintype.card_fin]
    norm_num [x]
  have hyv : sampleVariance y = 1 := by
    rw [sampleVariance_def, sampleCentralMoment_def, hym, Fin.sum_univ_four, Fintype.card_fin]
    norm_num [y]
  have hx_var : 0 < sampleVariance x := by rw [hxv]; norm_num
  have hy_var : 0 < sampleVariance y := by rw [hyv]; norm_num
  have hxs : sampleStdDev x = 1 := by rw [sampleStdDev_def, hxv, Real.sqrt_one]
  have hys : sampleStdDev y = 1 := by rw [sampleStdDev_def, hyv, Real.sqrt_one]
  have hcov : sampleCovariance x y = 0 := by
    rw [sampleCovariance_def, hxm, hym, Fin.sum_univ_four, Fintype.card_fin]
    norm_num [x, y]
  have hcorr : empiricalCorrelation x y = 0 := by
    rw [empiricalCorrelation_def, hcov, zero_div]
  have hu : fixedIntParamU x y = 1 := by rw [fixedIntParamU_def, hxm, hym]; norm_num
  have hv : fixedIntParamV x y = 1 := by rw [fixedIntParamV_def, hxs, hys]; norm_num
  have hw : fixedIntParamW y b₀ = 0 := by rw [fixedIntParamW_def, hym]; norm_num [b₀]
  have hap : fixedIntSlopePos 1 1 0 = 1 / 2 := by rw [fixedIntSlopePos_def]; norm_num
  have han : fixedIntSlopeNeg 1 1 0 = -(1 / 2) := by rw [fixedIntSlopeNeg_def]; norm_num
  rw [isMinOn_klingGuptaLoss_fixedIntercept_iff hx_var hy_var b₀ a]
  dsimp only
  rw [hu, hv, hw, hcorr, hap, han]
  have hbr := isMinOn_fixedIntLoss_branch3_iff 1 (by norm_num : (0 : ℝ) < 1) 0 0
    (by norm_num) (by norm_num) (by norm_num) a
  rw [isMinOn_fixedIntLoss_iff 1 (by norm_num : (0 : ℝ) < 1) 0 0 a, hap, han] at hbr
  exact hbr

end ConcreteWitnesses

end Papers.arxiv_2606_09391
