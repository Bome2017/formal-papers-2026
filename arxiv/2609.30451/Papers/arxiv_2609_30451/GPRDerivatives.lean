module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oren Bassik, Alexander Demin, Alexey
   Ovchinnikov, "Practical Algebraic Parameter Estimation for Noisy Data via Gaussian Process
   Regression", arXiv:2609.30451 (v1), https://arxiv.org/abs/2609.30451. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import PaperLib.Statistics.Bayesian.UniversalKriging
public import PaperLib.Statistics.GaussianProcess.Calibration
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Data.Matrix.Block
public import TauCeti.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Moments.Covariance

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Gaussian Process Regression Derivative Estimators and Fixed-Design Error Law

This module formalizes the single-output Gaussian Process Regression (GPR) posterior predictive
mean and variance, higher-order time derivatives of the posterior mean, and the multi-output
fixed-design affine decomposition and multivariate Gaussian error law for stacked GPR derivative
estimates from `arXiv:2609.30451v1`:

1. **Single-output GPR posterior prediction**: `gprGramMatrix`, `gprCrossVec`, `gprDerivCrossVec`,
   `gprMeanVec`, `gprPosteriorMean`, and `gprPosteriorVar`, with bridges to
   `ProbabilityTheory.simpleKrigingPredMean` and `ProbabilityTheory.simpleKrigingPredCov`,
   Schur-complement nonnegativity, prior-variance bound, and `ContDiff` preservation.
2. **Differentiated posterior mean and weight row**: `gprDerivWeightVec`, symmetry identity
   `gprDerivWeightVec_eq_inv_mulVec`, and closed-form `j`-th derivative formulas
   `iteratedDeriv_gprPosteriorMean` and `iteratedDeriv_gprPosteriorMean_eq_weightVec`.
3. **Multi-output stacked derivative error and Gaussian law**: `ObsIdx`, `noiseFreeObs`,
   `indepObsCov`, `exactDerivVec`, `gprStackedDerivEst`, `gprStackedWeightMatrix`, affine identity
   `gprStackedDerivEst_affine`, reconstruction bias `gprReconstructionBias`, propagated covariance
   `gprDerivCov`, error decomposition `gprStackedDerivEst_error_decomp`, and multivariate Gaussian
   law, expectation, and covariance matrix under centered Gaussian observation noise.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Source correspondence

* `\label{ssec:gpr_for_derivatives}`, `\label{eq:gp_mean}`, `\label{eq:gp_var}` in
  `main.tex`: `gprGramMatrix`, `gprCrossVec`, `gprDerivCrossVec`,
  `gprMeanVec`, `gprPosteriorMean`, `gprPosteriorVar`, `gprPosteriorVar_nonneg`,
  `gprPosteriorVar_le_diag`, `contDiff_gprPosteriorMean`.
* `\label{eq:fixed-design-weight-row}` in `main.tex`:
  `gprDerivWeightVec`, `gprDerivWeightVec_eq_inv_mulVec`, `iteratedDeriv_gprPosteriorMean`,
  `iteratedDeriv_gprPosteriorMean_eq_weightVec`.
* `\label{eq:fixed-design-observations}`, `\label{eq:fixed-design-bias-coordinate}`,
  `\label{eq:fixed-design-derivative-error}` in `main.tex`:
  `ObsIdx`, `noiseFreeObs`, `indepObsCov`, `exactDerivVec`, `gprStackedDerivEst`,
  `gprStackedWeightMatrix`, `gprStackedDerivEst_affine`, `gprReconstructionBias`,
  `gprReconstructionBias_apply`, `gprDerivCov`, `gprStackedDerivEst_error_decomp`,
  `hasLaw_affine_gprDerivError`, `integral_affine_gprDerivError`, `covMatrix_affine_gprDerivError`,
  `hasLaw_gprStackedDerivEst_error`, `integral_gprStackedDerivEst_error`,
  `covMatrix_gprStackedDerivEst_error`.
-/

public section

namespace Papers.arxiv_2609_30451

open MeasureTheory ProbabilityTheory
open scoped Matrix

section
open scoped ContDiff

/-! ### 1. Single-output GPR posterior predictive mean and variance -/

/-- Training covariance (Gram) matrix $K \in \mathbb{R}^{n \times n}$ with entries
$K_{r, s} = k(t_r, t_s)$ at observation times `ts : Fin n → ℝ`. -/
def gprGramMatrix {n : ℕ} (k : ℝ → ℝ → ℝ) (ts : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r s ↦ k (ts r) (ts s)

/-- Unfolding equation for `gprGramMatrix`. -/
theorem gprGramMatrix_def {n : ℕ} (k : ℝ → ℝ → ℝ) (ts : Fin n → ℝ) :
    gprGramMatrix k ts = Matrix.of fun r s ↦ k (ts r) (ts s) := by rfl

/-- Entrywise evaluation of `gprGramMatrix`. -/
@[simp, grind =]
theorem gprGramMatrix_apply {n : ℕ} (k : ℝ → ℝ → ℝ) (ts : Fin n → ℝ) (r s : Fin n) :
    gprGramMatrix k ts r s = k (ts r) (ts s) := by rfl

/-- When the kernel `k` is symmetric, the training Gram matrix `gprGramMatrix k ts` is symmetric. -/
theorem isSymm_gprGramMatrix {n : ℕ} {k : ℝ → ℝ → ℝ} (hk : ∀ s t, k s t = k t s)
    (ts : Fin n → ℝ) : (gprGramMatrix k ts).IsSymm := by
  ext r s
  simp [hk]

/-- For any positive-semidefinite covariance kernel `k`, the training Gram matrix
`gprGramMatrix k ts` is positive semidefinite. -/
theorem posSemidef_gprGramMatrix {n : ℕ} {k : ℝ → ℝ → ℝ}
    (hk : IsCovarianceKernel k) (ts : Fin n → ℝ) :
    (gprGramMatrix k ts).PosSemidef := by
  classical
  let I : Finset ℝ := Finset.univ.image ts
  let tsI : Fin n → I := fun r ↦ ⟨ts r, Finset.mem_image_of_mem ts (Finset.mem_univ r)⟩
  have hI : (Matrix.of fun i j : I ↦ k i j).PosSemidef := isCovarianceKernel_iff.mp hk I
  exact hI.submatrix tsI

/-- For a covariance kernel `k` and nonzero nugget standard deviation `σGP ≠ 0`, the
nugget-regularized Gram matrix $K + \sigma_{\mathrm{GP}}^2 I$ is positive definite. -/
theorem posDef_nugget_gprGramMatrix {n : ℕ} {k : ℝ → ℝ → ℝ}
    (hk : IsCovarianceKernel k) (ts : Fin n → ℝ) {σGP : ℝ} (hσ : σGP ≠ 0) :
    (nuggetMatrix (gprGramMatrix k ts) (σGP ^ 2)).PosDef :=
  posDef_nuggetMatrix_of_posSemidef (posSemidef_gprGramMatrix hk ts) (sq_pos_of_ne_zero hσ)

/-- For a covariance kernel `k` and `σGP ≠ 0`, the nugget-regularized Gram matrix
$K + \sigma_{\mathrm{GP}}^2 I$ is invertible (`IsUnit`). -/
theorem isUnit_nugget_gprGramMatrix {n : ℕ} {k : ℝ → ℝ → ℝ}
    (hk : IsCovarianceKernel k) (ts : Fin n → ℝ) {σGP : ℝ} (hσ : σGP ≠ 0) :
    IsUnit (nuggetMatrix (gprGramMatrix k ts) (σGP ^ 2)) :=
  (posDef_nugget_gprGramMatrix hk ts hσ).isUnit

/-- Cross-covariance vector $\mathbf{k}_* = (k(t_1, t_*), \dots, k(t_n, t_*))^\top \in \mathbb{R}^n$
between training times `ts` and test point `tStar`. -/
def gprCrossVec {n : ℕ} (k : ℝ → ℝ → ℝ) (ts : Fin n → ℝ) (tStar : ℝ) : Fin n → ℝ :=
  fun r ↦ k (ts r) tStar

/-- Unfolding equation for `gprCrossVec`. -/
theorem gprCrossVec_def {n : ℕ} (k : ℝ → ℝ → ℝ) (ts : Fin n → ℝ) (tStar : ℝ) :
    gprCrossVec k ts tStar = fun r ↦ k (ts r) tStar := by rfl

/-- Coordinatewise evaluation of `gprCrossVec`. -/
@[simp, grind =]
theorem gprCrossVec_apply {n : ℕ} (k : ℝ → ℝ → ℝ) (ts : Fin n → ℝ) (tStar : ℝ) (r : Fin n) :
    gprCrossVec k ts tStar r = k (ts r) tStar := by rfl

/-- Differentiated cross-covariance vector $\partial_t^j \mathbf{k}_t \in \mathbb{R}^n$ whose
$r$-th entry is the $j$-th derivative of $t \mapsto k(t_r, t)$ evaluated at $t$. -/
noncomputable def gprDerivCrossVec {n : ℕ} (k : ℝ → ℝ → ℝ) (ts : Fin n → ℝ)
    (j : ℕ) (t : ℝ) : Fin n → ℝ :=
  fun r ↦ deriv^[j] (k (ts r)) t

/-- Unfolding equation for `gprDerivCrossVec`. -/
theorem gprDerivCrossVec_def {n : ℕ} (k : ℝ → ℝ → ℝ) (ts : Fin n → ℝ) (j : ℕ) (t : ℝ) :
    gprDerivCrossVec k ts j t = fun r ↦ deriv^[j] (k (ts r)) t := by rfl

/-- Coordinatewise evaluation of `gprDerivCrossVec`. -/
@[simp, grind =]
theorem gprDerivCrossVec_apply {n : ℕ} (k : ℝ → ℝ → ℝ) (ts : Fin n → ℝ)
    (j : ℕ) (t : ℝ) (r : Fin n) :
    gprDerivCrossVec k ts j t r = deriv^[j] (k (ts r)) t := by rfl

/-- At derivative order $j = 0$, `gprDerivCrossVec` reduces to `gprCrossVec`. -/
@[simp, grind =]
theorem gprDerivCrossVec_zero {n : ℕ} (k : ℝ → ℝ → ℝ) (ts : Fin n → ℝ) (t : ℝ) :
    gprDerivCrossVec k ts 0 t = gprCrossVec k ts t := by rfl

/-- Prior mean vector $\mathbf{m} = (m(t_1), \dots, m(t_n))^\top \in \mathbb{R}^n$ evaluated at
training times `ts`. -/
def gprMeanVec {n : ℕ} (m : ℝ → ℝ) (ts : Fin n → ℝ) : Fin n → ℝ :=
  fun r ↦ m (ts r)

/-- Unfolding equation for `gprMeanVec`. -/
theorem gprMeanVec_def {n : ℕ} (m : ℝ → ℝ) (ts : Fin n → ℝ) :
    gprMeanVec m ts = fun r ↦ m (ts r) := by rfl

/-- Coordinatewise evaluation of `gprMeanVec`. -/
@[simp, grind =]
theorem gprMeanVec_apply {n : ℕ} (m : ℝ → ℝ) (ts : Fin n → ℝ) (r : Fin n) :
    gprMeanVec m ts r = m (ts r) := by rfl

/-- Single-output GPR posterior predictive mean
$\hat{f}(t_*) = m(t_*) + \mathbf{k}_*^\top (K + \sigma_{\mathrm{GP}}^2 I)^{-1} (Y - \mathbf{m})$. -/
noncomputable def gprPosteriorMean {n : ℕ} (m : ℝ → ℝ) (k : ℝ → ℝ → ℝ)
    (ts : Fin n → ℝ) (σGP : ℝ) (Y : Fin n → ℝ) (tStar : ℝ) : ℝ :=
  m tStar + dotProduct (gprCrossVec k ts tStar)
    ((nuggetMatrix (gprGramMatrix k ts) (σGP ^ 2))⁻¹ *ᵥ (Y - gprMeanVec m ts))

/-- Unapplied unfolding equation for `gprPosteriorMean`. -/
theorem gprPosteriorMean_def {n : ℕ} (m : ℝ → ℝ) (k : ℝ → ℝ → ℝ)
    (ts : Fin n → ℝ) (σGP : ℝ) (Y : Fin n → ℝ) :
    gprPosteriorMean m k ts σGP Y = fun tStar ↦
      m tStar + dotProduct (gprCrossVec k ts tStar)
        ((nuggetMatrix (gprGramMatrix k ts) (σGP ^ 2))⁻¹ *ᵥ (Y - gprMeanVec m ts)) := by rfl

/-- Pointwise evaluation of `gprPosteriorMean`. -/
@[simp, grind =]
theorem gprPosteriorMean_apply {n : ℕ} (m : ℝ → ℝ) (k : ℝ → ℝ → ℝ)
    (ts : Fin n → ℝ) (σGP : ℝ) (Y : Fin n → ℝ) (tStar : ℝ) :
    gprPosteriorMean m k ts σGP Y tStar =
      m tStar + dotProduct (gprCrossVec k ts tStar)
        ((nuggetMatrix (gprGramMatrix k ts) (σGP ^ 2))⁻¹ *ᵥ (Y - gprMeanVec m ts)) := by rfl

/-- Single-output GPR posterior predictive variance
$\mathrm{Var}[f(t_*)] = k(t_*, t_*) - \mathbf{k}_*^\top (K + \sigma_{\mathrm{GP}}^2 I)^{-1}
\mathbf{k}_*$. -/
noncomputable def gprPosteriorVar {n : ℕ} (k : ℝ → ℝ → ℝ)
    (ts : Fin n → ℝ) (σGP : ℝ) (tStar : ℝ) : ℝ :=
  k tStar tStar - dotProduct (gprCrossVec k ts tStar)
    ((nuggetMatrix (gprGramMatrix k ts) (σGP ^ 2))⁻¹ *ᵥ gprCrossVec k ts tStar)

/-- Unapplied unfolding equation for `gprPosteriorVar`. -/
theorem gprPosteriorVar_def {n : ℕ} (k : ℝ → ℝ → ℝ) (ts : Fin n → ℝ) (σGP : ℝ) :
    gprPosteriorVar k ts σGP = fun tStar ↦
      k tStar tStar - dotProduct (gprCrossVec k ts tStar)
        ((nuggetMatrix (gprGramMatrix k ts) (σGP ^ 2))⁻¹ *ᵥ gprCrossVec k ts tStar) := by rfl

/-- Pointwise evaluation of `gprPosteriorVar`. -/
@[simp, grind =]
theorem gprPosteriorVar_apply {n : ℕ} (k : ℝ → ℝ → ℝ)
    (ts : Fin n → ℝ) (σGP : ℝ) (tStar : ℝ) :
    gprPosteriorVar k ts σGP tStar =
      k tStar tStar - dotProduct (gprCrossVec k ts tStar)
        ((nuggetMatrix (gprGramMatrix k ts) (σGP ^ 2))⁻¹ *ᵥ gprCrossVec k ts tStar) := by rfl

/-- Exact bridge from `gprPosteriorMean` to singleton `ProbabilityTheory.simpleKrigingPredMean`. -/
theorem gprPosteriorMean_eq_simpleKrigingPredMean {n : ℕ} (m : ℝ → ℝ) (k : ℝ → ℝ → ℝ)
    (ts : Fin n → ℝ) (σGP : ℝ) (Y : Fin n → ℝ) (tStar : ℝ) :
    gprPosteriorMean m k ts σGP Y tStar =
      simpleKrigingPredMean (nuggetMatrix (gprGramMatrix k ts) (σGP ^ 2))
        (Matrix.replicateRow (Fin 1) (gprCrossVec k ts tStar)) Y
        (gprMeanVec m ts) (fun _ ↦ m tStar) 0 := by
  simp [gprPosteriorMean_apply, gprCrossVec_def, simpleKrigingPredMean_apply, Matrix.mulVec]

/-- Exact bridge from `gprPosteriorVar` to singleton `ProbabilityTheory.simpleKrigingPredCov`. -/
theorem gprPosteriorVar_eq_simpleKrigingPredCov {n : ℕ} (k : ℝ → ℝ → ℝ)
    (ts : Fin n → ℝ) (σGP : ℝ) (tStar : ℝ) :
    gprPosteriorVar k ts σGP tStar =
      simpleKrigingPredCov (k tStar tStar • (1 : Matrix (Fin 1) (Fin 1) ℝ))
        (Matrix.replicateRow (Fin 1) (gprCrossVec k ts tStar))
        (nuggetMatrix (gprGramMatrix k ts) (σGP ^ 2)) 0 0 := by
  rw [gprPosteriorVar_apply, simpleKrigingPredCov_apply]
  simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  congr 1
  simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.replicateRow_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Joint augmented Gram-plus-nugget block matrix positivity helper for single-point prediction. -/
private theorem posSemidef_fromBlocks_gpr {n : ℕ} {k : ℝ → ℝ → ℝ}
    (hk : IsCovarianceKernel k) (ts : Fin n → ℝ) (σGP tStar : ℝ) :
    (Matrix.fromBlocks (nuggetMatrix (gprGramMatrix k ts) (σGP ^ 2))
      (Matrix.replicateRow (Fin 1) (gprCrossVec k ts tStar))ᵀ
      (Matrix.replicateRow (Fin 1) (gprCrossVec k ts tStar))
      (k tStar tStar • (1 : Matrix (Fin 1) (Fin 1) ℝ))).PosSemidef := by
  classical
  let tsExt : Fin n ⊕ Fin 1 → ℝ := Sum.elim ts (fun _ ↦ tStar)
  let I : Finset ℝ := Finset.univ.image tsExt
  let tsExtI : Fin n ⊕ Fin 1 → I :=
    fun a ↦ ⟨tsExt a, Finset.mem_image_of_mem tsExt (Finset.mem_univ a)⟩
  have hKernelBlock : (Matrix.of fun a b : Fin n ⊕ Fin 1 ↦ k (tsExt a) (tsExt b)).PosSemidef :=
    (isCovarianceKernel_iff.mp hk I).submatrix tsExtI
  have hNuggetBlock :
      (Matrix.diagonal (Sum.elim (fun _ : Fin n ↦ σGP ^ 2) (fun _ : Fin 1 ↦ (0 : ℝ)))).PosSemidef :=
    .diagonal fun a ↦ by cases a <;> simp [sq_nonneg]
  have hEq :
      Matrix.fromBlocks (nuggetMatrix (gprGramMatrix k ts) (σGP ^ 2))
        (Matrix.replicateRow (Fin 1) (gprCrossVec k ts tStar))ᵀ
        (Matrix.replicateRow (Fin 1) (gprCrossVec k ts tStar))
        (k tStar tStar • (1 : Matrix (Fin 1) (Fin 1) ℝ)) =
      (Matrix.of fun a b : Fin n ⊕ Fin 1 ↦ k (tsExt a) (tsExt b)) +
        Matrix.diagonal (Sum.elim (fun _ : Fin n ↦ σGP ^ 2) (fun _ : Fin 1 ↦ (0 : ℝ))) := by
    ext (r | i) (s | j)
    · by_cases hrs : r = s <;> simp [tsExt, nuggetMatrix_apply, hrs]
    · simp [tsExt]
    · simp [tsExt, hk.symm tStar (ts s)]
    · fin_cases i
      fin_cases j
      simp [tsExt]
  rw [hEq]
  exact hKernelBlock.add hNuggetBlock

/-- For any covariance kernel `k` and nonzero nugget scale `σGP ≠ 0`, the GPR posterior predictive
variance is nonnegative. -/
theorem gprPosteriorVar_nonneg {n : ℕ} {k : ℝ → ℝ → ℝ}
    (hk : IsCovarianceKernel k) (ts : Fin n → ℝ) {σGP : ℝ} (hσ : σGP ≠ 0) (tStar : ℝ) :
    0 ≤ gprPosteriorVar k ts σGP tStar := by
  rw [gprPosteriorVar_eq_simpleKrigingPredCov]
  have hpsd := posSemidef_simpleKrigingPredCov (posDef_nugget_gprGramMatrix hk ts hσ)
    (posSemidef_fromBlocks_gpr hk ts σGP tStar)
  simpa using hpsd.diag_nonneg (i := 0)

/-- Conditioning on noisy observations does not increase variance: for any covariance kernel `k` and
`σGP ≠ 0`, `gprPosteriorVar k ts σGP tStar ≤ k tStar tStar`. -/
theorem gprPosteriorVar_le_diag {n : ℕ} {k : ℝ → ℝ → ℝ}
    (hk : IsCovarianceKernel k) (ts : Fin n → ℝ) {σGP : ℝ} (hσ : σGP ≠ 0) (tStar : ℝ) :
    gprPosteriorVar k ts σGP tStar ≤ k tStar tStar := by
  rw [gprPosteriorVar_apply]
  have hinv : (nuggetMatrix (gprGramMatrix k ts) (σGP ^ 2))⁻¹.PosSemidef :=
    (posDef_nugget_gprGramMatrix hk ts hσ).inv.posSemidef
  have hquad : 0 ≤ dotProduct (gprCrossVec k ts tStar)
      ((nuggetMatrix (gprGramMatrix k ts) (σGP ^ 2))⁻¹ *ᵥ gprCrossVec k ts tStar) := by
    simpa using hinv.dotProduct_mulVec_nonneg (gprCrossVec k ts tStar)
  linarith

/-- Regularity preservation for `gprPosteriorMean` at arbitrary `ContDiff` order `s : ℕ∞ω`: if `m`
and each training section `k (ts r)` are `C^s`, then `gprPosteriorMean m k ts σGP Y` is `C^s`. -/
theorem ContDiff.gprPosteriorMean {n : ℕ} {s : ℕ∞ω} {m : ℝ → ℝ} {k : ℝ → ℝ → ℝ}
    {ts : Fin n → ℝ} (σGP : ℝ) (Y : Fin n → ℝ)
    (hm : ContDiff ℝ s m) (hk : ∀ r, ContDiff ℝ s (k (ts r))) :
    ContDiff ℝ s (gprPosteriorMean m k ts σGP Y) := by
  rw [gprPosteriorMean_def]
  refine hm.add ?_
  simp only [dotProduct, gprCrossVec_apply]
  exact ContDiff.sum fun r _ ↦ (hk r).mul contDiff_const

/-- Smoothness (`C^∞`) of the GPR posterior predictive mean: if the prior mean `m` and every
training kernel section `k (ts r)` are smooth (`ContDiff ℝ (⊤ : ℕ∞)`), then
`gprPosteriorMean m k ts σGP Y` is smooth. -/
theorem contDiff_gprPosteriorMean {n : ℕ} {m : ℝ → ℝ} {k : ℝ → ℝ → ℝ}
    {ts : Fin n → ℝ} (σGP : ℝ) (Y : Fin n → ℝ)
    (hm : ContDiff ℝ (⊤ : ℕ∞) m) (hk : ∀ r, ContDiff ℝ (⊤ : ℕ∞) (k (ts r))) :
    ContDiff ℝ (⊤ : ℕ∞) (gprPosteriorMean m k ts σGP Y) :=
  ContDiff.gprPosteriorMean σGP Y hm hk

/-! ### 2. Differentiated posterior mean and fixed-design weight row -/

/-- Fixed-design GPR derivative weight vector
$\boldsymbol{w}_{j, t}^\top = (\partial_t^j \mathbf{k}_t)^\top (K + \sigma_{\mathrm{GP}}^2 I)^{-1}
\in \mathbb{R}^n$. -/
noncomputable def gprDerivWeightVec {n : ℕ} (k : ℝ → ℝ → ℝ) (ts : Fin n → ℝ)
    (σGP : ℝ) (j : ℕ) (t : ℝ) : Fin n → ℝ :=
  Matrix.vecMul (gprDerivCrossVec k ts j t) (nuggetMatrix (gprGramMatrix k ts) (σGP ^ 2))⁻¹

/-- Unfolding equation for `gprDerivWeightVec`. -/
theorem gprDerivWeightVec_def {n : ℕ} (k : ℝ → ℝ → ℝ) (ts : Fin n → ℝ)
    (σGP : ℝ) (j : ℕ) (t : ℝ) :
    gprDerivWeightVec k ts σGP j t =
      Matrix.vecMul (gprDerivCrossVec k ts j t)
        (nuggetMatrix (gprGramMatrix k ts) (σGP ^ 2))⁻¹ := by rfl

/-- Coordinatewise evaluation of `gprDerivWeightVec`. -/
@[simp, grind =]
theorem gprDerivWeightVec_apply {n : ℕ} (k : ℝ → ℝ → ℝ) (ts : Fin n → ℝ)
    (σGP : ℝ) (j : ℕ) (t : ℝ) (r : Fin n) :
    gprDerivWeightVec k ts σGP j t r =
      Matrix.vecMul (gprDerivCrossVec k ts j t)
        (nuggetMatrix (gprGramMatrix k ts) (σGP ^ 2))⁻¹ r := by rfl

/-- When the kernel `k` is symmetric, the row-multiplied weight vector `gprDerivWeightVec` agrees
with `(K + σGP ^ 2 • 1)⁻¹ *ᵥ gprDerivCrossVec k ts j t`. -/
theorem gprDerivWeightVec_eq_inv_mulVec {n : ℕ} {k : ℝ → ℝ → ℝ}
    (hk : ∀ s t, k s t = k t s) (ts : Fin n → ℝ) (σGP : ℝ) (j : ℕ) (t : ℝ) :
    gprDerivWeightVec k ts σGP j t =
      (nuggetMatrix (gprGramMatrix k ts) (σGP ^ 2))⁻¹ *ᵥ gprDerivCrossVec k ts j t := by
  have hsymm : (nuggetMatrix (gprGramMatrix k ts) (σGP ^ 2))⁻¹.IsSymm :=
    (isSymm_nuggetMatrix (isSymm_gprGramMatrix hk ts) (σGP ^ 2)).inv
  rw [gprDerivWeightVec_def, ← Matrix.mulVec_transpose, hsymm.eq]

/-- Finite-sum linearity helper for `iteratedDeriv` of `C^j` functions on `ℝ`. -/
private theorem iteratedDeriv_finset_sum {ι : Type*} (s : Finset ι) (j : ℕ)
    (g : ι → ℝ → ℝ) (hg : ∀ r ∈ s, ContDiff ℝ (j : ℕ∞ω) (g r)) (t : ℝ) :
    iteratedDeriv j (fun x ↦ ∑ r ∈ s, g r x) t = ∑ r ∈ s, iteratedDeriv j (g r) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hga : ContDiff ℝ (j : ℕ∞ω) (g a) := hg a (Finset.mem_insert_self a s)
    have hgs : ∀ r ∈ s, ContDiff ℝ (j : ℕ∞ω) (g r) :=
      fun r hr ↦ hg r (Finset.mem_insert_of_mem hr)
    have hsum : ContDiff ℝ (j : ℕ∞ω) (fun x ↦ ∑ r ∈ s, g r x) :=
      ContDiff.sum fun r hr ↦ hgs r hr
    simp_rw [Finset.sum_insert ha]
    rw [iteratedDeriv_fun_add hga.contDiffAt hsum.contDiffAt, ih hgs]

/-- Closed-form $j$-th derivative of `gprPosteriorMean` when `m` and each training section
`k (ts r)` are `C^j`:
$\hat{f}^{(j)}(t) = m^{(j)}(t) + (\partial_t^j \mathbf{k}_t)^\top
(K + \sigma_{\mathrm{GP}}^2 I)^{-1} (Y - \mathbf{m})$. -/
theorem iteratedDeriv_gprPosteriorMean {n : ℕ} {m : ℝ → ℝ} {k : ℝ → ℝ → ℝ}
    {ts : Fin n → ℝ} (σGP : ℝ) (Y : Fin n → ℝ) (j : ℕ) (t : ℝ)
    (hm : ContDiff ℝ (j : ℕ∞ω) m) (hk : ∀ r, ContDiff ℝ (j : ℕ∞ω) (k (ts r))) :
    deriv^[j] (gprPosteriorMean m k ts σGP Y) t =
      deriv^[j] m t + dotProduct (gprDerivCrossVec k ts j t)
        ((nuggetMatrix (gprGramMatrix k ts) (σGP ^ 2))⁻¹ *ᵥ (Y - gprMeanVec m ts)) := by
  let α : Fin n → ℝ := (nuggetMatrix (gprGramMatrix k ts) (σGP ^ 2))⁻¹ *ᵥ (Y - gprMeanVec m ts)
  have hterm : ContDiff ℝ (j : ℕ∞ω) (fun x ↦ ∑ r : Fin n, k (ts r) x * α r) :=
    ContDiff.sum fun r _ ↦ (hk r).mul contDiff_const
  simp_rw [← iteratedDeriv_eq_iterate]
  have hpost : gprPosteriorMean m k ts σGP Y = fun x ↦ m x + ∑ r : Fin n, k (ts r) x * α r := by
    ext x
    simp [gprPosteriorMean_apply, dotProduct, α]
  rw [hpost, iteratedDeriv_fun_add hm.contDiffAt hterm.contDiffAt,
    iteratedDeriv_finset_sum Finset.univ j (fun r x ↦ k (ts r) x * α r)
      (fun r _ ↦ (hk r).mul contDiff_const) t]
  congr 1
  simp only [dotProduct, gprDerivCrossVec_apply, ← iteratedDeriv_eq_iterate, α]
  exact Finset.sum_congr rfl fun r _ ↦ iteratedDeriv_mul_const_field (k (ts r)) (α r)

/-- Closed-form $j$-th derivative of `gprPosteriorMean` expressed via the weight row vector
`gprDerivWeightVec`:
$\hat{f}^{(j)}(t) = m^{(j)}(t) + \boldsymbol{w}_{j, t}^\top (Y - \mathbf{m})$. -/
theorem iteratedDeriv_gprPosteriorMean_eq_weightVec {n : ℕ} {m : ℝ → ℝ} {k : ℝ → ℝ → ℝ}
    {ts : Fin n → ℝ} (σGP : ℝ) (Y : Fin n → ℝ) (j : ℕ) (t : ℝ)
    (hm : ContDiff ℝ (j : ℕ∞ω) m) (hk : ∀ r, ContDiff ℝ (j : ℕ∞ω) (k (ts r))) :
    deriv^[j] (gprPosteriorMean m k ts σGP Y) t =
      deriv^[j] m t + dotProduct (gprDerivWeightVec k ts σGP j t) (Y - gprMeanVec m ts) := by
  rw [iteratedDeriv_gprPosteriorMean σGP Y j t hm hk, Matrix.dotProduct_mulVec,
    gprDerivWeightVec_def]

/-- Smooth (`C^∞`) specialization of `iteratedDeriv_gprPosteriorMean`. -/
theorem iteratedDeriv_gprPosteriorMean_of_contDiff_infty {n : ℕ} {m : ℝ → ℝ} {k : ℝ → ℝ → ℝ}
    {ts : Fin n → ℝ} (σGP : ℝ) (Y : Fin n → ℝ) (j : ℕ) (t : ℝ)
    (hm : ContDiff ℝ (⊤ : ℕ∞) m) (hk : ∀ r, ContDiff ℝ (⊤ : ℕ∞) (k (ts r))) :
    deriv^[j] (gprPosteriorMean m k ts σGP Y) t =
      deriv^[j] m t + dotProduct (gprDerivCrossVec k ts j t)
        ((nuggetMatrix (gprGramMatrix k ts) (σGP ^ 2))⁻¹ *ᵥ (Y - gprMeanVec m ts)) :=
  iteratedDeriv_gprPosteriorMean σGP Y j t
    (hm.of_le (WithTop.coe_le_coe.mpr le_top))
    (fun r ↦ (hk r).of_le (WithTop.coe_le_coe.mpr le_top))

/-- Smooth (`C^∞`) specialization of `iteratedDeriv_gprPosteriorMean_eq_weightVec`. -/
theorem iteratedDeriv_gprPosteriorMean_eq_weightVec_of_contDiff_infty
    {n : ℕ} {m : ℝ → ℝ} {k : ℝ → ℝ → ℝ}
    {ts : Fin n → ℝ} (σGP : ℝ) (Y : Fin n → ℝ) (j : ℕ) (t : ℝ)
    (hm : ContDiff ℝ (⊤ : ℕ∞) m) (hk : ∀ r, ContDiff ℝ (⊤ : ℕ∞) (k (ts r))) :
    deriv^[j] (gprPosteriorMean m k ts σGP Y) t =
      deriv^[j] m t + dotProduct (gprDerivWeightVec k ts σGP j t) (Y - gprMeanVec m ts) :=
  iteratedDeriv_gprPosteriorMean_eq_weightVec σGP Y j t
    (hm.of_le (WithTop.coe_le_coe.mpr le_top))
    (fun r ↦ (hk r).of_le (WithTop.coe_le_coe.mpr le_top))

/-! ### 3. Multi-output fixed-design GPR derivative error and multivariate Gaussian law -/

/-- Stacked observation index across $m$ outputs with sample counts `n : Fin m → ℕ`. -/
abbrev ObsIdx {m : ℕ} (n : Fin m → ℕ) : Type := Σ i : Fin m, Fin (n i)

/-- Stacked noise-free observation vector $Y^\star \in \mathbb{R}^N$ collecting
$f_i(t_{i, r})$ across all outputs $i$ and sample indices $r$. -/
def noiseFreeObs {m : ℕ} {n : Fin m → ℕ}
    (f : Fin m → ℝ → ℝ) (ts : ∀ i, Fin (n i) → ℝ) : ObsIdx n → ℝ :=
  fun ⟨i, r⟩ ↦ f i (ts i r)

/-- Unfolding equation for `noiseFreeObs`. -/
theorem noiseFreeObs_def {m : ℕ} {n : Fin m → ℕ}
    (f : Fin m → ℝ → ℝ) (ts : ∀ i, Fin (n i) → ℝ) :
    noiseFreeObs f ts = fun ⟨i, r⟩ ↦ f i (ts i r) := by rfl

/-- Coordinatewise evaluation of `noiseFreeObs`. -/
@[simp, grind =]
theorem noiseFreeObs_apply {m : ℕ} {n : Fin m → ℕ}
    (f : Fin m → ℝ → ℝ) (ts : ∀ i, Fin (n i) → ℝ) (obs : ObsIdx n) :
    noiseFreeObs f ts obs = f obs.1 (ts obs.1 obs.2) := by rfl

/-- Block-diagonal observation-noise covariance matrix $\Sigma_\epsilon$ with $i$-th block
$\sigma_{\epsilon, i}^2 I_{n_i}$ for independent measurement errors across outputs and times. -/
def indepObsCov {m : ℕ} {n : Fin m → ℕ} (σε : Fin m → ℝ) : Matrix (ObsIdx n) (ObsIdx n) ℝ :=
  Matrix.blockDiagonal' fun i ↦ (σε i ^ 2) • (1 : Matrix (Fin (n i)) (Fin (n i)) ℝ)

/-- Unfolding equation for `indepObsCov`. -/
theorem indepObsCov_def {m : ℕ} {n : Fin m → ℕ} (σε : Fin m → ℝ) :
    indepObsCov (n := n) σε =
      Matrix.blockDiagonal' fun i ↦ (σε i ^ 2) • (1 : Matrix (Fin (n i)) (Fin (n i)) ℝ) := by rfl

/-- Entrywise evaluation of `indepObsCov`. -/
@[simp, grind =]
theorem indepObsCov_apply {m : ℕ} {n : Fin m → ℕ} (σε : Fin m → ℝ) (a b : ObsIdx n) :
    indepObsCov σε a b =
      Matrix.blockDiagonal'
        (fun i ↦ (σε i ^ 2) • (1 : Matrix (Fin (n i)) (Fin (n i)) ℝ)) a b := by rfl

/-- `indepObsCov` coincides with the diagonal matrix assigning $\sigma_{\epsilon, i}^2$ to
observation index $\langle i, r \rangle$. -/
theorem indepObsCov_eq_diagonal {m : ℕ} {n : Fin m → ℕ} (σε : Fin m → ℝ) :
    indepObsCov (n := n) σε = Matrix.diagonal (fun a : ObsIdx n ↦ σε a.1 ^ 2) := by
  ext ⟨i, r⟩ ⟨i', s⟩
  by_cases hi : i = i'
  · subst hi
    by_cases hr : r = s <;> simp [indepObsCov_apply, hr]
  · have hne : (⟨i, r⟩ : ObsIdx n) ≠ ⟨i', s⟩ := fun h ↦ hi (congrArg Sigma.fst h)
    rw [indepObsCov_apply, Matrix.blockDiagonal'_apply_ne _ _ _ hi,
      Matrix.diagonal_apply_ne _ hne]

/-- The independent block-diagonal observation covariance `indepObsCov σε` is positive
semidefinite for arbitrary noise scales `σε`. -/
theorem posSemidef_indepObsCov {m : ℕ} {n : Fin m → ℕ} (σε : Fin m → ℝ) :
    (indepObsCov (n := n) σε).PosSemidef := by
  rw [indepObsCov_eq_diagonal]
  exact .diagonal fun a ↦ sq_nonneg (σε a.1)

/-- When every output has nonzero noise standard deviation (`∀ i, σε i ≠ 0`), `indepObsCov σε` is
positive definite. -/
theorem posDef_indepObsCov {m : ℕ} {n : Fin m → ℕ} {σε : Fin m → ℝ}
    (hσ : ∀ i, σε i ≠ 0) :
    (indepObsCov (n := n) σε).PosDef := by
  rw [indepObsCov_eq_diagonal]
  exact .diagonal fun a ↦ sq_pos_of_ne_zero (hσ a.1)

/-- Stacked vector of exact output values and derivatives $\boldsymbol{d} \in \mathbb{R}^q$ for a
query list `queries : Fin q → Fin m × ℕ × ℝ`, where `queries idx = (i, j, t)` specifies output `i`,
derivative order `j`, and evaluation time `t`. -/
noncomputable def exactDerivVec {m q : ℕ} (f : Fin m → ℝ → ℝ)
    (queries : Fin q → Fin m × ℕ × ℝ) : Fin q → ℝ :=
  fun idx ↦ deriv^[(queries idx).2.1] (f (queries idx).1) (queries idx).2.2

/-- Unfolding equation for `exactDerivVec`. -/
theorem exactDerivVec_def {m q : ℕ} (f : Fin m → ℝ → ℝ)
    (queries : Fin q → Fin m × ℕ × ℝ) :
    exactDerivVec f queries =
      fun idx ↦ deriv^[(queries idx).2.1] (f (queries idx).1) (queries idx).2.2 := by rfl

/-- Coordinatewise evaluation of `exactDerivVec`. -/
@[simp, grind =]
theorem exactDerivVec_apply {m q : ℕ} (f : Fin m → ℝ → ℝ)
    (queries : Fin q → Fin m × ℕ × ℝ) (idx : Fin q) :
    exactDerivVec f queries idx =
      deriv^[(queries idx).2.1] (f (queries idx).1) (queries idx).2.2 := by rfl

/-- Stacked GPR derivative estimator $\widehat{\boldsymbol{d}}(Y) \in \mathbb{R}^q$ evaluating the
$(j)$-th derivative of the $i$-th output's GPR posterior mean at time $t$ for each query
`queries idx = (i, j, t)`. -/
noncomputable def gprStackedDerivEst {m q : ℕ} {n : Fin m → ℕ}
    (mPrior : Fin m → ℝ → ℝ) (k : Fin m → ℝ → ℝ → ℝ)
    (ts : ∀ i, Fin (n i) → ℝ) (σGP : Fin m → ℝ)
    (queries : Fin q → Fin m × ℕ × ℝ) (Y : ObsIdx n → ℝ) : Fin q → ℝ :=
  fun idx ↦
    deriv^[(queries idx).2.1]
      (gprPosteriorMean (mPrior (queries idx).1) (k (queries idx).1) (ts (queries idx).1)
        (σGP (queries idx).1) (fun r ↦ Y ⟨(queries idx).1, r⟩))
      (queries idx).2.2

/-- Unfolding equation for `gprStackedDerivEst`. -/
theorem gprStackedDerivEst_def {m q : ℕ} {n : Fin m → ℕ}
    (mPrior : Fin m → ℝ → ℝ) (k : Fin m → ℝ → ℝ → ℝ)
    (ts : ∀ i, Fin (n i) → ℝ) (σGP : Fin m → ℝ)
    (queries : Fin q → Fin m × ℕ × ℝ) (Y : ObsIdx n → ℝ) :
    gprStackedDerivEst mPrior k ts σGP queries Y =
      fun idx ↦
        deriv^[(queries idx).2.1]
          (gprPosteriorMean (mPrior (queries idx).1) (k (queries idx).1) (ts (queries idx).1)
            (σGP (queries idx).1) (fun r ↦ Y ⟨(queries idx).1, r⟩))
          (queries idx).2.2 := by rfl

/-- Coordinatewise evaluation of `gprStackedDerivEst`. -/
@[simp, grind =]
theorem gprStackedDerivEst_apply {m q : ℕ} {n : Fin m → ℕ}
    (mPrior : Fin m → ℝ → ℝ) (k : Fin m → ℝ → ℝ → ℝ)
    (ts : ∀ i, Fin (n i) → ℝ) (σGP : Fin m → ℝ)
    (queries : Fin q → Fin m × ℕ × ℝ) (Y : ObsIdx n → ℝ) (idx : Fin q) :
    gprStackedDerivEst mPrior k ts σGP queries Y idx =
      deriv^[(queries idx).2.1]
        (gprPosteriorMean (mPrior (queries idx).1) (k (queries idx).1) (ts (queries idx).1)
          (σGP (queries idx).1) (fun r ↦ Y ⟨(queries idx).1, r⟩))
        (queries idx).2.2 := by rfl

/-- Stacked fixed-design GPR derivative weight matrix
$W \in \mathbb{R}^{q \times N}$ (`Matrix (Fin q) (ObsIdx n) ℝ`) whose `idx`-th row acts on output
block `(queries idx).1` via `gprDerivWeightVec` and vanishes on all other output blocks. -/
noncomputable def gprStackedWeightMatrix {m q : ℕ} {n : Fin m → ℕ}
    (k : Fin m → ℝ → ℝ → ℝ) (ts : ∀ i, Fin (n i) → ℝ) (σGP : Fin m → ℝ)
    (queries : Fin q → Fin m × ℕ × ℝ) : Matrix (Fin q) (ObsIdx n) ℝ :=
  Matrix.of fun idx ⟨i', r⟩ ↦
    if h : (queries idx).1 = i' then
      gprDerivWeightVec (k (queries idx).1) (ts (queries idx).1) (σGP (queries idx).1)
        (queries idx).2.1 (queries idx).2.2 (h ▸ r)
    else 0

/-- Unfolding equation for `gprStackedWeightMatrix`. -/
theorem gprStackedWeightMatrix_def {m q : ℕ} {n : Fin m → ℕ}
    (k : Fin m → ℝ → ℝ → ℝ) (ts : ∀ i, Fin (n i) → ℝ) (σGP : Fin m → ℝ)
    (queries : Fin q → Fin m × ℕ × ℝ) :
    gprStackedWeightMatrix k ts σGP queries =
      Matrix.of fun idx ⟨i', r⟩ ↦
        if h : (queries idx).1 = i' then
          gprDerivWeightVec (k (queries idx).1) (ts (queries idx).1) (σGP (queries idx).1)
            (queries idx).2.1 (queries idx).2.2 (h ▸ r)
        else 0 := by rfl

/-- Entrywise evaluation of `gprStackedWeightMatrix`. -/
@[simp, grind =]
theorem gprStackedWeightMatrix_apply {m q : ℕ} {n : Fin m → ℕ}
    (k : Fin m → ℝ → ℝ → ℝ) (ts : ∀ i, Fin (n i) → ℝ) (σGP : Fin m → ℝ)
    (queries : Fin q → Fin m × ℕ × ℝ) (idx : Fin q) (obs : ObsIdx n) :
    gprStackedWeightMatrix k ts σGP queries idx obs =
      if h : (queries idx).1 = obs.1 then
        gprDerivWeightVec (k (queries idx).1) (ts (queries idx).1) (σGP (queries idx).1)
          (queries idx).2.1 (queries idx).2.2 (h ▸ obs.2)
      else 0 := by rfl

/-- Coordinatewise action of `gprStackedWeightMatrix` on a stacked observation vector `v`: row `idx`
computes the inner product of `gprDerivWeightVec` with the `(queries idx).1` block of `v`. -/
theorem gprStackedWeightMatrix_mulVec_apply {m q : ℕ} {n : Fin m → ℕ}
    (k : Fin m → ℝ → ℝ → ℝ) (ts : ∀ i, Fin (n i) → ℝ) (σGP : Fin m → ℝ)
    (queries : Fin q → Fin m × ℕ × ℝ) (v : ObsIdx n → ℝ) (idx : Fin q) :
    (gprStackedWeightMatrix k ts σGP queries *ᵥ v) idx =
      dotProduct
        (gprDerivWeightVec (k (queries idx).1) (ts (queries idx).1) (σGP (queries idx).1)
          (queries idx).2.1 (queries idx).2.2)
        (fun r ↦ v ⟨(queries idx).1, r⟩) := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma, gprStackedWeightMatrix_apply]
  rw [Finset.sum_eq_single (queries idx).1]
  · simp
  · intro i' _ hi'
    exact Finset.sum_eq_zero fun r _ ↦ by simp [Ne.symm hi']
  · intro hmem
    exact False.elim (hmem (Finset.mem_univ _))

/-- Linear difference identity for the stacked GPR derivative estimator: under smooth (`C^∞`) prior
means `mPrior i` and training kernel sections `k i (ts i r)`,
$\widehat{\boldsymbol{d}}(Y) - \widehat{\boldsymbol{d}}(Y^\star) = W (Y - Y^\star)$. -/
theorem gprStackedDerivEst_sub_eq_mulVec {m q : ℕ} {n : Fin m → ℕ}
    {mPrior : Fin m → ℝ → ℝ} {k : Fin m → ℝ → ℝ → ℝ}
    (ts : ∀ i, Fin (n i) → ℝ) (σGP : Fin m → ℝ)
    (queries : Fin q → Fin m × ℕ × ℝ) (Y YStar : ObsIdx n → ℝ)
    (hm : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (mPrior i))
    (hk : ∀ i r, ContDiff ℝ (⊤ : ℕ∞) (k i (ts i r))) :
    gprStackedDerivEst mPrior k ts σGP queries Y -
        gprStackedDerivEst mPrior k ts σGP queries YStar =
      gprStackedWeightMatrix k ts σGP queries *ᵥ (Y - YStar) := by
  ext idx
  simp only [Pi.sub_apply, gprStackedDerivEst_apply, gprStackedWeightMatrix_mulVec_apply]
  rw [iteratedDeriv_gprPosteriorMean_eq_weightVec_of_contDiff_infty _ _ _ _
      (hm (queries idx).1) (hk (queries idx).1),
    iteratedDeriv_gprPosteriorMean_eq_weightVec_of_contDiff_infty _ _ _ _
      (hm (queries idx).1) (hk (queries idx).1)]
  have hsub :
      ((fun r ↦ Y ⟨(queries idx).1, r⟩) -
          gprMeanVec (mPrior (queries idx).1) (ts (queries idx).1)) -
        ((fun r ↦ YStar ⟨(queries idx).1, r⟩) -
          gprMeanVec (mPrior (queries idx).1) (ts (queries idx).1)) =
      fun r ↦ (Y - YStar) ⟨(queries idx).1, r⟩ := by
    ext r
    simp [sub_sub_sub_cancel_right]
  rw [add_sub_add_left_eq_sub, ← dotProduct_sub, hsub]
  rfl

/-- Affine representation of the stacked GPR derivative estimator: under smooth (`C^∞`) prior means
`mPrior i` and training kernel sections `k i (ts i r)`,
$\widehat{\boldsymbol{d}}(Y) = \widehat{\boldsymbol{d}}(Y^\star) + W (Y - Y^\star)$. -/
theorem gprStackedDerivEst_affine {m q : ℕ} {n : Fin m → ℕ}
    {mPrior : Fin m → ℝ → ℝ} {k : Fin m → ℝ → ℝ → ℝ}
    (ts : ∀ i, Fin (n i) → ℝ) (σGP : Fin m → ℝ)
    (queries : Fin q → Fin m × ℕ × ℝ) (Y YStar : ObsIdx n → ℝ)
    (hm : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (mPrior i))
    (hk : ∀ i r, ContDiff ℝ (⊤ : ℕ∞) (k i (ts i r))) :
    gprStackedDerivEst mPrior k ts σGP queries Y =
      gprStackedDerivEst mPrior k ts σGP queries YStar +
        gprStackedWeightMatrix k ts σGP queries *ᵥ (Y - YStar) := by
  rw [← gprStackedDerivEst_sub_eq_mulVec ts σGP queries Y YStar hm hk, add_sub_cancel]

/-- Fixed-design GPR derivative reconstruction bias
$\boldsymbol{b} := \widehat{\boldsymbol{d}}(Y^\star) - \boldsymbol{d} \in \mathbb{R}^q$ evaluated on
noise-free observations $Y^\star = \mathrm{noiseFreeObs}\; f\; \mathrm{ts}$. -/
noncomputable def gprReconstructionBias {m q : ℕ} {n : Fin m → ℕ}
    (f mPrior : Fin m → ℝ → ℝ) (k : Fin m → ℝ → ℝ → ℝ)
    (ts : ∀ i, Fin (n i) → ℝ) (σGP : Fin m → ℝ)
    (queries : Fin q → Fin m × ℕ × ℝ) : Fin q → ℝ :=
  gprStackedDerivEst mPrior k ts σGP queries (noiseFreeObs f ts) - exactDerivVec f queries

/-- Unfolding equation for `gprReconstructionBias`. -/
theorem gprReconstructionBias_def {m q : ℕ} {n : Fin m → ℕ}
    (f mPrior : Fin m → ℝ → ℝ) (k : Fin m → ℝ → ℝ → ℝ)
    (ts : ∀ i, Fin (n i) → ℝ) (σGP : Fin m → ℝ)
    (queries : Fin q → Fin m × ℕ × ℝ) :
    gprReconstructionBias f mPrior k ts σGP queries =
      gprStackedDerivEst mPrior k ts σGP queries (noiseFreeObs f ts) -
        exactDerivVec f queries := by rfl

/-- Coordinatewise evaluation of `gprReconstructionBias` in terms of `gprStackedDerivEst` and
`exactDerivVec`. -/
@[simp, grind =]
theorem gprReconstructionBias_eval {m q : ℕ} {n : Fin m → ℕ}
    (f mPrior : Fin m → ℝ → ℝ) (k : Fin m → ℝ → ℝ → ℝ)
    (ts : ∀ i, Fin (n i) → ℝ) (σGP : Fin m → ℝ)
    (queries : Fin q → Fin m × ℕ × ℝ) (idx : Fin q) :
    gprReconstructionBias f mPrior k ts σGP queries idx =
      gprStackedDerivEst mPrior k ts σGP queries (noiseFreeObs f ts) idx -
        exactDerivVec f queries idx := by rfl

/-- Coordinate formula for the fixed-design GPR reconstruction bias at `queries idx = (i, j, t)`:
$b_{i, j, t} = m_i^{(j)}(t) + \boldsymbol{w}_{j, t}^\top (Y_i^\star - \boldsymbol{m}_i) -
f_i^{(j)}(t)$. -/
theorem gprReconstructionBias_apply {m q : ℕ} {n : Fin m → ℕ}
    (f : Fin m → ℝ → ℝ) {mPrior : Fin m → ℝ → ℝ} {k : Fin m → ℝ → ℝ → ℝ}
    (ts : ∀ i, Fin (n i) → ℝ) (σGP : Fin m → ℝ)
    (queries : Fin q → Fin m × ℕ × ℝ) {idx : Fin q}
    {i : Fin m} {j : ℕ} {t : ℝ} (hidx : queries idx = (i, j, t))
    (hm : ContDiff ℝ (j : ℕ∞ω) (mPrior i))
    (hk : ∀ r, ContDiff ℝ (j : ℕ∞ω) (k i (ts i r))) :
    gprReconstructionBias f mPrior k ts σGP queries idx =
      deriv^[j] (mPrior i) t +
        dotProduct (gprDerivWeightVec (k i) (ts i) (σGP i) j t)
          ((fun r ↦ f i (ts i r)) - gprMeanVec (mPrior i) (ts i)) -
        deriv^[j] (f i) t := by
  rw [gprReconstructionBias_eval, gprStackedDerivEst_apply, exactDerivVec_apply, hidx]
  simp only [noiseFreeObs_apply]
  rw [iteratedDeriv_gprPosteriorMean_eq_weightVec (σGP i) (fun r ↦ f i (ts i r)) j t hm hk]

/-- Smooth (`C^∞`) specialization of `gprReconstructionBias_apply`. -/
theorem gprReconstructionBias_apply_of_contDiff_infty {m q : ℕ} {n : Fin m → ℕ}
    (f : Fin m → ℝ → ℝ) {mPrior : Fin m → ℝ → ℝ} {k : Fin m → ℝ → ℝ → ℝ}
    (ts : ∀ i, Fin (n i) → ℝ) (σGP : Fin m → ℝ)
    (queries : Fin q → Fin m × ℕ × ℝ) {idx : Fin q}
    {i : Fin m} {j : ℕ} {t : ℝ} (hidx : queries idx = (i, j, t))
    (hm : ∀ i', ContDiff ℝ (⊤ : ℕ∞) (mPrior i'))
    (hk : ∀ i' r, ContDiff ℝ (⊤ : ℕ∞) (k i' (ts i' r))) :
    gprReconstructionBias f mPrior k ts σGP queries idx =
      deriv^[j] (mPrior i) t +
        dotProduct (gprDerivWeightVec (k i) (ts i) (σGP i) j t)
          ((fun r ↦ f i (ts i r)) - gprMeanVec (mPrior i) (ts i)) -
        deriv^[j] (f i) t :=
  gprReconstructionBias_apply f ts σGP queries hidx
    ((hm i).of_le (WithTop.coe_le_coe.mpr le_top))
    (fun r ↦ (hk i r).of_le (WithTop.coe_le_coe.mpr le_top))

/-- Propagated derivative-estimation covariance matrix $\Sigma_d := W \Sigma_\epsilon W^\top \in
\mathbb{R}^{q \times q}$ induced by measurement noise covariance `Sε`. -/
def gprDerivCov {q : ℕ} {ι : Type*} [Fintype ι]
    (W : Matrix (Fin q) ι ℝ) (Sε : Matrix ι ι ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  W * Sε * Wᵀ

/-- Unfolding equation for `gprDerivCov`. -/
theorem gprDerivCov_def {q : ℕ} {ι : Type*} [Fintype ι]
    (W : Matrix (Fin q) ι ℝ) (Sε : Matrix ι ι ℝ) :
    gprDerivCov W Sε = W * Sε * Wᵀ := by rfl

/-- Entrywise evaluation of `gprDerivCov`. -/
@[simp, grind =]
theorem gprDerivCov_apply {q : ℕ} {ι : Type*} [Fintype ι]
    (W : Matrix (Fin q) ι ℝ) (Sε : Matrix ι ι ℝ) (r s : Fin q) :
    gprDerivCov W Sε r s = (W * Sε * Wᵀ) r s := by rfl

/-- When the observation covariance `Sε` is positive semidefinite, the propagated derivative
covariance `gprDerivCov W Sε = W * Sε * Wᵀ` is positive semidefinite. -/
theorem posSemidef_gprDerivCov {q : ℕ} {ι : Type*} [Fintype ι]
    (W : Matrix (Fin q) ι ℝ) {Sε : Matrix ι ι ℝ} (hSε : Sε.PosSemidef) :
    (gprDerivCov W Sε).PosSemidef := by
  rw [gprDerivCov_def]
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hSε.mul_mul_conjTranspose_same W

/-- Exact decomposition of the fixed-design stacked GPR derivative estimation error under additive
observation noise $Y = Y^\star + \epsilon$:
$\widehat{\boldsymbol{d}}(Y^\star + \epsilon) - \boldsymbol{d} = \boldsymbol{b} + W \epsilon$. -/
theorem gprStackedDerivEst_error_decomp {m q : ℕ} {n : Fin m → ℕ}
    (f : Fin m → ℝ → ℝ) {mPrior : Fin m → ℝ → ℝ} {k : Fin m → ℝ → ℝ → ℝ}
    (ts : ∀ i, Fin (n i) → ℝ) (σGP : Fin m → ℝ)
    (queries : Fin q → Fin m × ℕ × ℝ) (ε : ObsIdx n → ℝ)
    (hm : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (mPrior i))
    (hk : ∀ i r, ContDiff ℝ (⊤ : ℕ∞) (k i (ts i r))) :
    gprStackedDerivEst mPrior k ts σGP queries (noiseFreeObs f ts + ε) -
        exactDerivVec f queries =
      gprReconstructionBias f mPrior k ts σGP queries +
        gprStackedWeightMatrix k ts σGP queries *ᵥ ε := by
  rw [gprStackedDerivEst_affine ts σGP queries (noiseFreeObs f ts + ε) (noiseFreeObs f ts) hm hk,
    add_sub_cancel_left, add_sub_right_comm, gprReconstructionBias_def]

end

/-! ### 4. Mean, covariance, and multivariate Gaussian law of derivative error -/

/-- Multivariate Gaussian law of a general affine error vector $\boldsymbol{b} + W \epsilon$ when
$\epsilon \sim \mathcal{N}(0, \Sigma_\epsilon)$ with positive-semidefinite `Sε`. -/
theorem hasLaw_affine_gprDerivError {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι] {q : ℕ}
    (b : Fin q → ℝ) (W : Matrix (Fin q) ι ℝ) {Sε : Matrix ι ι ℝ}
    {ε : Ω → EuclideanSpace ℝ ι}
    (hε : HasLaw ε (multivariateGaussian 0 Sε) P) (hSε : Sε.PosSemidef) :
    HasLaw (fun ω ↦ WithLp.toLp 2 (b + W *ᵥ (ε ω).ofLp))
      (multivariateGaussian (WithLp.toLp 2 b) (gprDerivCov W Sε)) P := by
  let aff : EuclideanSpace ℝ ι → EuclideanSpace ℝ (Fin q) :=
    fun x ↦ W.toEuclideanLin x + WithLp.toLp 2 b
  have haff_meas : Measurable aff := by
    change Measurable (fun x ↦ W.toEuclideanLin.toContinuousLinearMap x + WithLp.toLp 2 b)
    fun_prop
  have hfun : (fun ω ↦ WithLp.toLp 2 (b + W *ᵥ (ε ω).ofLp)) = aff ∘ ε := by
    ext ω idx
    simp [aff, add_comm]
  rw [hfun]
  refine ⟨haff_meas.comp_aemeasurable hε.aemeasurable, ?_⟩
  rw [← AEMeasurable.map_map_of_aemeasurable haff_meas.aemeasurable hε.aemeasurable, hε.map_eq]
  simpa [aff, gprDerivCov_def] using
    TauCeti.Probability.map_affine_multivariateGaussian 0 hSε W (WithLp.toLp 2 b)

/-- Bochner expectation of the affine error vector $\boldsymbol{b} + W \epsilon$ under centered
multivariate Gaussian noise $\epsilon \sim \mathcal{N}(0, \Sigma_\epsilon)$. -/
theorem integral_affine_gprDerivError {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι] {q : ℕ}
    (b : Fin q → ℝ) (W : Matrix (Fin q) ι ℝ) {Sε : Matrix ι ι ℝ}
    {ε : Ω → EuclideanSpace ℝ ι}
    (hε : HasLaw ε (multivariateGaussian 0 Sε) P) (hSε : Sε.PosSemidef) :
    ∫ ω, WithLp.toLp 2 (b + W *ᵥ (ε ω).ofLp) ∂P = WithLp.toLp 2 b :=
  TauCeti.Probability.integral_of_hasLaw_multivariateGaussian
    (hasLaw_affine_gprDerivError b W hε hSε)

/-- Covariance matrix of the pushforward law of $\boldsymbol{b} + W \epsilon$ under centered
multivariate Gaussian noise $\epsilon \sim \mathcal{N}(0, \Sigma_\epsilon)$. -/
theorem covMatrix_affine_gprDerivError {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [Fintype ι] [DecidableEq ι] {q : ℕ}
    (b : Fin q → ℝ) (W : Matrix (Fin q) ι ℝ) {Sε : Matrix ι ι ℝ}
    {ε : Ω → EuclideanSpace ℝ ι}
    (hε : HasLaw ε (multivariateGaussian 0 Sε) P) (hSε : Sε.PosSemidef) :
    TauCeti.covMatrix (P.map (fun ω ↦ WithLp.toLp 2 (b + W *ᵥ (ε ω).ofLp))) =
      gprDerivCov W Sε := by
  rw [(hasLaw_affine_gprDerivError b W hε hSε).map_eq,
    TauCeti.Probability.covMatrix_multivariateGaussian _ (posSemidef_gprDerivCov W hSε)]

/-- Multivariate Gaussian law $\widehat{\boldsymbol{d}} - \boldsymbol{d} \sim
\mathcal{N}(\boldsymbol{b}, \Sigma_d)$ of the stacked GPR derivative estimation error under
centered Gaussian observation noise $\epsilon \sim \mathcal{N}(0, \Sigma_\epsilon)$. -/
theorem hasLaw_gprStackedDerivEst_error {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m q : ℕ} {n : Fin m → ℕ}
    (f : Fin m → ℝ → ℝ) {mPrior : Fin m → ℝ → ℝ} {k : Fin m → ℝ → ℝ → ℝ}
    (ts : ∀ i, Fin (n i) → ℝ) (σGP : Fin m → ℝ)
    (queries : Fin q → Fin m × ℕ × ℝ)
    {Sε : Matrix (ObsIdx n) (ObsIdx n) ℝ} {ε : Ω → EuclideanSpace ℝ (ObsIdx n)}
    (hm : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (mPrior i))
    (hk : ∀ i r, ContDiff ℝ (⊤ : ℕ∞) (k i (ts i r)))
    (hε : HasLaw ε (multivariateGaussian 0 Sε) P) (hSε : Sε.PosSemidef) :
    HasLaw
      (fun ω ↦ WithLp.toLp 2
        (gprStackedDerivEst mPrior k ts σGP queries
          (noiseFreeObs f ts + fun s ↦ (ε ω).ofLp s) - exactDerivVec f queries))
      (multivariateGaussian
        (WithLp.toLp 2 (gprReconstructionBias f mPrior k ts σGP queries))
        (gprDerivCov (gprStackedWeightMatrix k ts σGP queries) Sε))
      P := by
  have hfun :
      (fun ω ↦ WithLp.toLp 2
        (gprStackedDerivEst mPrior k ts σGP queries
          (noiseFreeObs f ts + fun s ↦ (ε ω).ofLp s) - exactDerivVec f queries)) =
      fun ω ↦ WithLp.toLp 2
        (gprReconstructionBias f mPrior k ts σGP queries +
          gprStackedWeightMatrix k ts σGP queries *ᵥ (ε ω).ofLp) := by
    funext ω
    congr 1
    exact gprStackedDerivEst_error_decomp f ts σGP queries (ε ω).ofLp hm hk
  rw [hfun]
  exact hasLaw_affine_gprDerivError (gprReconstructionBias f mPrior k ts σGP queries)
    (gprStackedWeightMatrix k ts σGP queries) hε hSε

/-- Bochner expectation $\mathbb{E}[\widehat{\boldsymbol{d}} - \boldsymbol{d}] = \boldsymbol{b}$ of
the stacked GPR derivative estimation error under centered Gaussian observation noise. -/
theorem integral_gprStackedDerivEst_error {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m q : ℕ} {n : Fin m → ℕ}
    (f : Fin m → ℝ → ℝ) {mPrior : Fin m → ℝ → ℝ} {k : Fin m → ℝ → ℝ → ℝ}
    (ts : ∀ i, Fin (n i) → ℝ) (σGP : Fin m → ℝ)
    (queries : Fin q → Fin m × ℕ × ℝ)
    {Sε : Matrix (ObsIdx n) (ObsIdx n) ℝ} {ε : Ω → EuclideanSpace ℝ (ObsIdx n)}
    (hm : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (mPrior i))
    (hk : ∀ i r, ContDiff ℝ (⊤ : ℕ∞) (k i (ts i r)))
    (hε : HasLaw ε (multivariateGaussian 0 Sε) P) (hSε : Sε.PosSemidef) :
    ∫ ω, WithLp.toLp 2
      (gprStackedDerivEst mPrior k ts σGP queries
        (noiseFreeObs f ts + fun s ↦ (ε ω).ofLp s) - exactDerivVec f queries) ∂P =
      WithLp.toLp 2 (gprReconstructionBias f mPrior k ts σGP queries) :=
  TauCeti.Probability.integral_of_hasLaw_multivariateGaussian
    (hasLaw_gprStackedDerivEst_error f ts σGP queries hm hk hε hSε)

/-- Covariance matrix $\mathrm{Cov}(\widehat{\boldsymbol{d}} - \boldsymbol{d}) = \Sigma_d =
W \Sigma_\epsilon W^\top$ of the stacked GPR derivative estimation error under centered Gaussian
observation noise. -/
theorem covMatrix_gprStackedDerivEst_error {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m q : ℕ} {n : Fin m → ℕ}
    (f : Fin m → ℝ → ℝ) {mPrior : Fin m → ℝ → ℝ} {k : Fin m → ℝ → ℝ → ℝ}
    (ts : ∀ i, Fin (n i) → ℝ) (σGP : Fin m → ℝ)
    (queries : Fin q → Fin m × ℕ × ℝ)
    {Sε : Matrix (ObsIdx n) (ObsIdx n) ℝ} {ε : Ω → EuclideanSpace ℝ (ObsIdx n)}
    (hm : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (mPrior i))
    (hk : ∀ i r, ContDiff ℝ (⊤ : ℕ∞) (k i (ts i r)))
    (hε : HasLaw ε (multivariateGaussian 0 Sε) P) (hSε : Sε.PosSemidef) :
    TauCeti.covMatrix
      (P.map (fun ω ↦ WithLp.toLp 2
        (gprStackedDerivEst mPrior k ts σGP queries
          (noiseFreeObs f ts + fun s ↦ (ε ω).ofLp s) - exactDerivVec f queries))) =
      gprDerivCov (gprStackedWeightMatrix k ts σGP queries) Sε := by
  rw [(hasLaw_gprStackedDerivEst_error f ts σGP queries hm hk hε hSε).map_eq,
    TauCeti.Probability.covMatrix_multivariateGaussian _
      (posSemidef_gprDerivCov (gprStackedWeightMatrix k ts σGP queries) hSε)]

/-- Specialization of `hasLaw_gprStackedDerivEst_error` to independent block-diagonal measurement
noise with covariance `indepObsCov σε`. -/
theorem hasLaw_gprStackedDerivEst_error_indep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m q : ℕ} {n : Fin m → ℕ}
    (f : Fin m → ℝ → ℝ) {mPrior : Fin m → ℝ → ℝ} {k : Fin m → ℝ → ℝ → ℝ}
    (ts : ∀ i, Fin (n i) → ℝ) (σGP σε : Fin m → ℝ)
    (queries : Fin q → Fin m × ℕ × ℝ)
    {ε : Ω → EuclideanSpace ℝ (ObsIdx n)}
    (hm : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (mPrior i))
    (hk : ∀ i r, ContDiff ℝ (⊤ : ℕ∞) (k i (ts i r)))
    (hε : HasLaw ε (multivariateGaussian 0 (indepObsCov σε)) P) :
    HasLaw
      (fun ω ↦ WithLp.toLp 2
        (gprStackedDerivEst mPrior k ts σGP queries
          (noiseFreeObs f ts + fun s ↦ (ε ω).ofLp s) - exactDerivVec f queries))
      (multivariateGaussian
        (WithLp.toLp 2 (gprReconstructionBias f mPrior k ts σGP queries))
        (gprDerivCov (gprStackedWeightMatrix k ts σGP queries) (indepObsCov σε)))
      P :=
  hasLaw_gprStackedDerivEst_error f ts σGP queries hm hk hε (posSemidef_indepObsCov σε)

end Papers.arxiv_2609_30451
