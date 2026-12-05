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

public import PaperLib.Statistics.Bayesian.UniversalKriging
public import PaperLib.Statistics.GaussianProcess.RationalQuadratic
public import PaperLib.Statistics.GaussianProcess.SquaredExponential
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Papers.arxiv_2609_30451.GPRDerivatives
public import Papers.arxiv_2609_30451.LocalErrorBound

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.RingTheory.Binomial

/-!
# Kernel Smoothness, Exact Noise Gain, Kernel Envelope, and Asymptotics (`arXiv:2609.30451v1`)

This module formalizes the kernel smoothness properties from Section 2.3 and the fixed-design
noise-gain and kernel-envelope analysis from Section 4.3 of Oren Bassik, Alexander Demin, and
Alexey Ovchinnikov, *Practical Algebraic Parameter Estimation for Noisy Data via Gaussian Process
Regression* (`arXiv:2609.30451v1`), under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

1. **Kernel Smoothness & Closed-Form Corollaries**: infinite differentiability (`C^∞`) of
   `squaredExpKernel` and `rationalQuadKernel` (`0 < α`), plus smoothness-free specializations of
   `iteratedDeriv_gprPosteriorMean`, `gprStackedDerivEst_affine`, and
   `hasLaw_gprStackedDerivEst_error`.
2. **Exact Noise Gain Identity**: under independent block-diagonal measurement noise
   `indepObsCov σε`, the diagonal variance $(\Sigma_d)_{kk}$ equals
   $\sigma_{\epsilon, i}^2 \|\boldsymbol{w}_{j,t}\|_2^2$.
3. **Augmented Derivative-Kernel PSD, Schur Complement & Kernel Envelope**: via iterated forward
   differences and `intervalIntegral` representations, any $C^{2j}$ covariance kernel yields a
   positive-semidefinite augmented block matrix with cross-derivative variance
   `kernelCrossDerivSq k j t`, Schur bound, and a priori envelope
   $\|\boldsymbol{w}_{j, t}\|_2 \le \kappa_j / \sigma_{\mathrm{GP}}$.
4. **Explicit SE and RQ Noise-Gain Constants, Limit & Stirling Asymptotics**: closed-form
   evaluation of `kernelCrossDerivSq` for `squaredExpKernel` (`seKernelNoiseConst`) and
   `rationalQuadKernel` (`rqKernelNoiseConst`), combination with `fixed_design_local_error_bound`,
   low-order identities, strict/nonstrict SE–RQ ordering, the $\alpha \to \infty$ limit, and
   Stirling asymptotics for `seKernelNoiseConst`.

## Source correspondence

* `\label{eq:ker-se}`, `\label{eq:ker-rq}` (Sec. 2.3): `contDiff_squaredExpKernel_uncurry`,
  `contDiff_squaredExpKernel_right`, `contDiff_rationalQuadKernel_uncurry`,
  `contDiff_rationalQuadKernel_right`.
* `\label{eq:fixed-design-noise-gain}` (Sec. 4.3): `gprDerivCov_indepObsCov_diag`,
  `gprDerivCov_indepObsCov_diag_eq_norm_sq`.
* `\label{eq:fixed-design-kernel-envelope}` (Sec. 4.3): `kernelCrossDerivSq`,
  `posSemidef_fromBlocks_derivKernel`, `posSemidef_fromBlocks_nugget_derivKernel`,
  `posSemidef_derivAugmentedBlock`, `kernelCrossDerivSq_nonneg`, `schur_derivCross_le`,
  `sq_mul_norm_gprDerivWeightVec_le_schur`, `norm_gprDerivWeightVec_le_kernel_envelope`.
* `\label{eq:fixed-design-kernel-constants}` (Sec. 4.3): `seKernelNoiseConst`,
  `rqKernelNoiseConst`, `kernelCrossDerivSq_squaredExpKernel`,
  `kernelCrossDerivSq_rationalQuadKernel`, `norm_gprDerivWeightVec_le_squaredExp`,
  `norm_gprDerivWeightVec_le_rationalQuad`, `fixed_design_local_error_bound_kernel_envelope`,
  `seKernelNoiseConst_le_rqKernelNoiseConst`, `seKernelNoiseConst_lt_rqKernelNoiseConst`,
  `tendsto_rqKernelNoiseConst_atTop`, `stirling_seKernelNoiseConst`.
-/

public section

open Filter Matrix MeasureTheory ProbabilityTheory PaperLib.ProbabilityTheory Topology
open scoped Asymptotics ContDiff Matrix.Norms.Operator

namespace Papers.arxiv_2609_30451

/-! ### Section 1: Kernel smoothness and posterior derivative corollaries -/

/-- The squared-exponential kernel `squaredExpKernel lam beta` on `ℝ × ℝ` is jointly smooth
(`C^∞`). -/
theorem contDiff_squaredExpKernel_uncurry (lam beta : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry (squaredExpKernel lam beta : ℝ → ℝ → ℝ)) := by
  have hsq : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ ↦ lam * Real.exp (-(p.1 - p.2) ^ 2 / (2 * beta ^ 2))) :=
    contDiff_const.mul ((((contDiff_fst.sub contDiff_snd).pow 2).neg).div_const _).exp
  rw [← contDiffOn_univ] at hsq ⊢
  exact hsq.congr fun p _ ↦ by
    rw [Function.uncurry_apply_pair, squaredExpKernel_apply, Real.norm_eq_abs, sq_abs]

/-- For every training point `t₀ : ℝ`, the section `t ↦ squaredExpKernel lam beta t₀ t` is
smooth (`C^∞`). -/
theorem contDiff_squaredExpKernel_right (lam beta t₀ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (squaredExpKernel lam beta t₀ : ℝ → ℝ) :=
  (contDiff_squaredExpKernel_uncurry lam beta).comp (contDiff_const.prodMk contDiff_id)

/-- For `0 < alpha`, the rational quadratic kernel `rationalQuadKernel lam alpha beta` on `ℝ × ℝ`
is jointly smooth (`C^∞`). -/
theorem contDiff_rationalQuadKernel_uncurry {lam alpha : ℝ} (halpha : 0 < alpha) (beta : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞)
      (Function.uncurry (rationalQuadKernel lam alpha beta : ℝ → ℝ → ℝ)) := by
  have hbase : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ ↦ 1 + (p.1 - p.2) ^ 2 / (2 * alpha * beta ^ 2)) :=
    contDiff_const.add (((contDiff_fst.sub contDiff_snd).pow 2).div_const (2 * alpha * beta ^ 2))
  have hne : ∀ p : ℝ × ℝ, 1 + (p.1 - p.2) ^ 2 / (2 * alpha * beta ^ 2) ≠ 0 := fun p ↦ by
    have : 0 ≤ (p.1 - p.2) ^ 2 / (2 * alpha * beta ^ 2) :=
      div_nonneg (sq_nonneg _) (by positivity)
    linarith
  have hrq : ContDiff ℝ (⊤ : ℕ∞)
      (fun p : ℝ × ℝ ↦ lam * (1 + (p.1 - p.2) ^ 2 / (2 * alpha * beta ^ 2)) ^ (-alpha)) :=
    contDiff_const.mul (hbase.rpow_const_of_ne hne)
  rw [← contDiffOn_univ] at hrq ⊢
  exact hrq.congr fun p _ ↦ by
    rw [Function.uncurry_apply_pair, rationalQuadKernel_apply, Real.norm_eq_abs, sq_abs]

/-- For `0 < alpha` and every training point `t₀ : ℝ`, the section
`t ↦ rationalQuadKernel lam alpha beta t₀ t` is smooth (`C^∞`). -/
theorem contDiff_rationalQuadKernel_right {lam alpha : ℝ} (halpha : 0 < alpha)
    (beta t₀ : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (rationalQuadKernel lam alpha beta t₀ : ℝ → ℝ) :=
  (contDiff_rationalQuadKernel_uncurry halpha beta).comp (contDiff_const.prodMk contDiff_id)

/-- Closed-form $j$-th derivative of `gprPosteriorMean` for the squared-exponential kernel. -/
theorem iteratedDeriv_gprPosteriorMean_squaredExpKernel {n : ℕ} {m : ℝ → ℝ}
    (lam beta : ℝ) {ts : Fin n → ℝ} (σGP : ℝ) (Y : Fin n → ℝ) (j : ℕ) (t : ℝ)
    (hm : ContDiff ℝ (j : ℕ∞ω) m) :
    deriv^[j] (gprPosteriorMean m (squaredExpKernel lam beta) ts σGP Y) t =
      deriv^[j] m t +
        dotProduct (gprDerivCrossVec (squaredExpKernel lam beta) ts j t)
          ((nuggetMatrix (gprGramMatrix (squaredExpKernel lam beta) ts) (σGP ^ 2))⁻¹ *ᵥ
            (Y - gprMeanVec m ts)) :=
  iteratedDeriv_gprPosteriorMean σGP Y j t hm fun r ↦
    (contDiff_squaredExpKernel_right lam beta (ts r)).of_le (WithTop.coe_le_coe.mpr le_top)

/-- Closed-form $j$-th derivative of `gprPosteriorMean` for the rational quadratic kernel
(`0 < alpha`). -/
theorem iteratedDeriv_gprPosteriorMean_rationalQuadKernel {n : ℕ} {m : ℝ → ℝ}
    (lam : ℝ) {alpha : ℝ} (halpha : 0 < alpha) (beta : ℝ)
    {ts : Fin n → ℝ} (σGP : ℝ) (Y : Fin n → ℝ) (j : ℕ) (t : ℝ)
    (hm : ContDiff ℝ (j : ℕ∞ω) m) :
    deriv^[j] (gprPosteriorMean m (rationalQuadKernel lam alpha beta) ts σGP Y) t =
      deriv^[j] m t +
        dotProduct (gprDerivCrossVec (rationalQuadKernel lam alpha beta) ts j t)
          ((nuggetMatrix (gprGramMatrix (rationalQuadKernel lam alpha beta) ts) (σGP ^ 2))⁻¹ *ᵥ
            (Y - gprMeanVec m ts)) :=
  iteratedDeriv_gprPosteriorMean σGP Y j t hm fun r ↦
    (contDiff_rationalQuadKernel_right halpha beta (ts r)).of_le (WithTop.coe_le_coe.mpr le_top)

/-- Affine decomposition of the stacked GPR derivative estimator for per-output
squared-exponential kernels, discharging kernel smoothness automatically. -/
theorem gprStackedDerivEst_affine_squaredExpKernel {m q : ℕ} {n : Fin m → ℕ}
    {mPrior : Fin m → ℝ → ℝ} (lam beta : Fin m → ℝ)
    (ts : ∀ i, Fin (n i) → ℝ) (σGP : Fin m → ℝ)
    (queries : Fin q → Fin m × ℕ × ℝ) (Y YStar : ObsIdx n → ℝ)
    (hm : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (mPrior i)) :
    gprStackedDerivEst mPrior (fun i ↦ squaredExpKernel (lam i) (beta i)) ts σGP queries Y =
      gprStackedDerivEst mPrior (fun i ↦ squaredExpKernel (lam i) (beta i)) ts σGP queries YStar +
        gprStackedWeightMatrix (fun i ↦ squaredExpKernel (lam i) (beta i)) ts σGP queries *ᵥ
          (Y - YStar) :=
  gprStackedDerivEst_affine ts σGP queries Y YStar hm fun i r ↦
    contDiff_squaredExpKernel_right (lam i) (beta i) (ts i r)

/-- Affine decomposition of the stacked GPR derivative estimator for per-output rational quadratic
kernels (`∀ i, 0 < alpha i`), discharging kernel smoothness automatically. -/
theorem gprStackedDerivEst_affine_rationalQuadKernel {m q : ℕ} {n : Fin m → ℕ}
    {mPrior : Fin m → ℝ → ℝ} (lam alpha beta : Fin m → ℝ)
    (halpha : ∀ i, 0 < alpha i)
    (ts : ∀ i, Fin (n i) → ℝ) (σGP : Fin m → ℝ)
    (queries : Fin q → Fin m × ℕ × ℝ) (Y YStar : ObsIdx n → ℝ)
    (hm : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (mPrior i)) :
    gprStackedDerivEst mPrior
        (fun i ↦ rationalQuadKernel (lam i) (alpha i) (beta i)) ts σGP queries Y =
      gprStackedDerivEst mPrior
          (fun i ↦ rationalQuadKernel (lam i) (alpha i) (beta i)) ts σGP queries YStar +
        gprStackedWeightMatrix
            (fun i ↦ rationalQuadKernel (lam i) (alpha i) (beta i)) ts σGP queries *ᵥ
          (Y - YStar) :=
  gprStackedDerivEst_affine ts σGP queries Y YStar hm fun i r ↦
    contDiff_rationalQuadKernel_right (halpha i) (beta i) (ts i r)

/-- Multivariate Gaussian law of the stacked GPR derivative estimation error for per-output
squared-exponential kernels. -/
theorem hasLaw_gprStackedDerivEst_error_squaredExpKernel
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m q : ℕ} {n : Fin m → ℕ}
    (f : Fin m → ℝ → ℝ) {mPrior : Fin m → ℝ → ℝ} (lam beta : Fin m → ℝ)
    (ts : ∀ i, Fin (n i) → ℝ) (σGP : Fin m → ℝ)
    (queries : Fin q → Fin m × ℕ × ℝ)
    {Sε : Matrix (ObsIdx n) (ObsIdx n) ℝ} {ε : Ω → EuclideanSpace ℝ (ObsIdx n)}
    (hm : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (mPrior i))
    (hε : HasLaw ε (multivariateGaussian 0 Sε) P) (hSε : Sε.PosSemidef) :
    HasLaw
      (fun om ↦ WithLp.toLp 2
        (gprStackedDerivEst mPrior (fun i ↦ squaredExpKernel (lam i) (beta i))
            ts σGP queries (noiseFreeObs f ts + fun s ↦ (ε om).ofLp s) -
          exactDerivVec f queries))
      (multivariateGaussian
        (WithLp.toLp 2
          (gprReconstructionBias f mPrior
            (fun i ↦ squaredExpKernel (lam i) (beta i)) ts σGP queries))
        (gprDerivCov
          (gprStackedWeightMatrix
            (fun i ↦ squaredExpKernel (lam i) (beta i)) ts σGP queries) Sε))
      P :=
  hasLaw_gprStackedDerivEst_error f ts σGP queries hm
    (fun i r ↦ contDiff_squaredExpKernel_right (lam i) (beta i) (ts i r)) hε hSε

/-- Multivariate Gaussian law of the stacked GPR derivative estimation error for per-output
rational quadratic kernels (`∀ i, 0 < alpha i`). -/
theorem hasLaw_gprStackedDerivEst_error_rationalQuadKernel
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m q : ℕ} {n : Fin m → ℕ}
    (f : Fin m → ℝ → ℝ) {mPrior : Fin m → ℝ → ℝ} (lam alpha beta : Fin m → ℝ)
    (halpha : ∀ i, 0 < alpha i)
    (ts : ∀ i, Fin (n i) → ℝ) (σGP : Fin m → ℝ)
    (queries : Fin q → Fin m × ℕ × ℝ)
    {Sε : Matrix (ObsIdx n) (ObsIdx n) ℝ} {ε : Ω → EuclideanSpace ℝ (ObsIdx n)}
    (hm : ∀ i, ContDiff ℝ (⊤ : ℕ∞) (mPrior i))
    (hε : HasLaw ε (multivariateGaussian 0 Sε) P) (hSε : Sε.PosSemidef) :
    HasLaw
      (fun om ↦ WithLp.toLp 2
        (gprStackedDerivEst mPrior (fun i ↦ rationalQuadKernel (lam i) (alpha i) (beta i))
            ts σGP queries (noiseFreeObs f ts + fun s ↦ (ε om).ofLp s) -
          exactDerivVec f queries))
      (multivariateGaussian
        (WithLp.toLp 2
          (gprReconstructionBias f mPrior
            (fun i ↦ rationalQuadKernel (lam i) (alpha i) (beta i)) ts σGP queries))
        (gprDerivCov
          (gprStackedWeightMatrix
            (fun i ↦ rationalQuadKernel (lam i) (alpha i) (beta i)) ts σGP queries) Sε))
      P :=
  hasLaw_gprStackedDerivEst_error f ts σGP queries hm
    (fun i r ↦ contDiff_rationalQuadKernel_right (halpha i) (beta i) (ts i r)) hε hSε

/-! ### Section 2: Exact noise gain identity (`\label{eq:fixed-design-noise-gain}`) -/

/-- Exact diagonal variance identity under independent block-diagonal measurement noise
`indepObsCov σε` (dot-product form): for `queries idx = (i, j, t)`,
$(\Sigma_d)_{\mathrm{idx}, \mathrm{idx}} = \sigma_{\epsilon, i}^2 (\boldsymbol{w}_{j, t} \cdot
\boldsymbol{w}_{j, t})$. -/
theorem gprDerivCov_indepObsCov_diag {m q : ℕ} {n : Fin m → ℕ}
    (k : Fin m → ℝ → ℝ → ℝ) (ts : ∀ i, Fin (n i) → ℝ) (σGP σε : Fin m → ℝ)
    (queries : Fin q → Fin m × ℕ × ℝ) {idx : Fin q}
    {i : Fin m} {j : ℕ} {t : ℝ} (hidx : queries idx = (i, j, t)) :
    gprDerivCov (gprStackedWeightMatrix k ts σGP queries) (indepObsCov σε) idx idx =
      σε i ^ 2 *
        dotProduct (gprDerivWeightVec (k i) (ts i) (σGP i) j t)
          (gprDerivWeightVec (k i) (ts i) (σGP i) j t) := by
  let W := gprStackedWeightMatrix k ts σGP queries
  rw [gprDerivCov_apply, indepObsCov_eq_diagonal]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply]
  have hsum :
      (∑ x : ObsIdx n, (∑ y : ObsIdx n, W idx y * if y = x then σε y.1 ^ 2 else 0) * W idx x) =
        ∑ x : ObsIdx n, (W idx x * σε x.1 ^ 2) * W idx x := by
    refine Finset.sum_congr rfl fun x _ ↦ congrArg (· * W idx x) ?_
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy; simp [hy]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  rw [hsum, Fintype.sum_sigma, Finset.sum_eq_single i]
  · have hrow : ∀ r : Fin (n i),
        W idx ⟨i, r⟩ = gprDerivWeightVec (k i) (ts i) (σGP i) j t r := by
      intro r
      have haux : ∀ q0 : Fin m × ℕ × ℝ, q0 = (i, j, t) →
          (if h : q0.1 = i then
            gprDerivWeightVec (k q0.1) (ts q0.1) (σGP q0.1) q0.2.1 q0.2.2 (h.symm ▸ r) else 0) =
            gprDerivWeightVec (k i) (ts i) (σGP i) j t r := by
        rintro _ rfl; simp
      simpa only [W, gprStackedWeightMatrix_apply] using haux (queries idx) hidx
    simp_rw [hrow, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  · intro i' _ hi'
    exact Finset.sum_eq_zero fun r _ ↦ by
      simp [W, gprStackedWeightMatrix_apply, hidx, Ne.symm hi']
  · intro hmem; exact False.elim (hmem (Finset.mem_univ _))

/-- Exact diagonal variance identity under independent block-diagonal measurement noise
`indepObsCov σε` (Euclidean norm-squared form):
$(\Sigma_d)_{\mathrm{idx}, \mathrm{idx}} =
\sigma_{\epsilon, i}^2 \|\boldsymbol{w}_{j, t}\|_2^2$. -/
theorem gprDerivCov_indepObsCov_diag_eq_norm_sq {m q : ℕ} {n : Fin m → ℕ}
    (k : Fin m → ℝ → ℝ → ℝ) (ts : ∀ i, Fin (n i) → ℝ) (σGP σε : Fin m → ℝ)
    (queries : Fin q → Fin m × ℕ × ℝ) {idx : Fin q}
    {i : Fin m} {j : ℕ} {t : ℝ} (hidx : queries idx = (i, j, t)) :
    gprDerivCov (gprStackedWeightMatrix k ts σGP queries) (indepObsCov σε) idx idx =
      σε i ^ 2 * ‖WithLp.toLp 2 (gprDerivWeightVec (k i) (ts i) (σGP i) j t)‖ ^ 2 := by
  rw [gprDerivCov_indepObsCov_diag k ts σGP σε queries hidx, EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs, dotProduct, ← sq]

/-! ### Section 3: Augmented derivative-kernel PSD, Schur bound, and kernel envelope -/

/-- Mixed partial derivative $\kappa_j(t)^2 = \partial_s^j \partial_{t'}^j k(s, t')|_{s=t, t'=t}$
representing the prior variance of the $j$-th derivative at time $t$. -/
noncomputable def kernelCrossDerivSq (k : ℝ → ℝ → ℝ) (j : ℕ) (t : ℝ) : ℝ :=
  iteratedDeriv j (fun s ↦ iteratedDeriv j (fun t' ↦ k s t') t) t

/-- Unfolding equation for `kernelCrossDerivSq`. -/
theorem kernelCrossDerivSq_def (k : ℝ → ℝ → ℝ) (j : ℕ) (t : ℝ) :
    kernelCrossDerivSq k j t =
      iteratedDeriv j (fun s ↦ iteratedDeriv j (fun t' ↦ k s t') t) t := by rfl

/-- Evaluation equation for `kernelCrossDerivSq`. -/
@[simp, grind =]
theorem kernelCrossDerivSq_apply (k : ℝ → ℝ → ℝ) (j : ℕ) (t : ℝ) :
    kernelCrossDerivSq k j t =
      iteratedDeriv j (fun s ↦ iteratedDeriv j (fun t' ↦ k s t') t) t := by rfl

/-- One-step forward difference $\Delta_h g(x) = g(x + h) - g(x)$. -/
private def fwdDiff (h : ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ := g (x + h) - g x

private def fwdDiffShift (j : ℕ) (h : ℝ) (σ : Fin j → Bool) : ℝ :=
  ∑ i : Fin j, if σ i then h else 0

private def fwdDiffCoeff (j : ℕ) (σ : Fin j → Bool) : ℝ :=
  ∏ i : Fin j, if σ i then (1 : ℝ) else -1

private theorem fwdDiff_iterate_eq_sum (j : ℕ) (h : ℝ) (g : ℝ → ℝ) (t : ℝ) :
    (fwdDiff h)^[j] g t =
      ∑ σ : Fin j → Bool, fwdDiffCoeff j σ * g (t + fwdDiffShift j h σ) := by
  induction j generalizing g t with
  | zero =>
    simp [fwdDiffShift, fwdDiffCoeff]
  | succ j ih =>
    rw [Function.iterate_succ_apply, ih (fwdDiff h g) t]
    let e : Bool × (Fin j → Bool) ≃ (Fin (j + 1) → Bool) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun σ ↦ (σ 0, fun i ↦ σ i.succ)
        left_inv := fun ⟨b, σ⟩ ↦ by ext k <;> simp
        right_inv := fun σ ↦ by ext k; cases k using Fin.cases <;> rfl }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type, Fintype.sum_bool]
    have hcoeff (b : Bool) (σ : Fin j → Bool) :
        fwdDiffCoeff (j + 1) (e (b, σ)) =
          (if b then (1 : ℝ) else -1) * fwdDiffCoeff j σ := by
      simp [e, fwdDiffCoeff, Fin.prod_univ_succ]
    have hshift (b : Bool) (σ : Fin j → Bool) :
        fwdDiffShift (j + 1) h (e (b, σ)) =
          (if b then h else 0) + fwdDiffShift j h σ := by
      simp [e, fwdDiffShift, Fin.sum_univ_succ]
    simp only [hcoeff, hshift, Bool.false_eq_true, ↓reduceIte, fwdDiff, mul_sub,
      Finset.sum_sub_distrib]
    have h1 : (∑ σ : Fin j → Bool, (1 : ℝ) * fwdDiffCoeff j σ *
        g (t + (h + fwdDiffShift j h σ))) =
        ∑ σ : Fin j → Bool, fwdDiffCoeff j σ * g (t + fwdDiffShift j h σ + h) :=
      Finset.sum_congr rfl fun σ _ ↦ by ring_nf
    have h2 : (∑ σ : Fin j → Bool, (-1 : ℝ) * fwdDiffCoeff j σ *
        g (t + (0 + fwdDiffShift j h σ))) =
        -(∑ σ : Fin j → Bool, fwdDiffCoeff j σ * g (t + fwdDiffShift j h σ)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun σ _ ↦ by ring_nf
    rw [h1, h2]
    ring

private theorem inv_mul_fwdDiff_eq_intervalIntegral {h : ℝ} (hh : h ≠ 0) {g : ℝ → ℝ}
    (hg : ContDiff ℝ (1 : ℕ∞ω) g) (x : ℝ) :
    h⁻¹ * fwdDiff h g x = ∫ u in (0 : ℝ)..1, deriv g (x + u * h) := by
  have hcontOn : ContinuousOn (fun u : ℝ ↦ deriv g (x + u * h)) (Set.Icc 0 1) :=
    ((hg.continuous_deriv le_rfl).comp
      (continuous_const.add (continuous_id.mul continuous_const))).continuousOn
  have hftc := intervalIntegral.integral_unitInterval_deriv_eq_sub hcontOn
    fun u _ ↦ ((hg.differentiable one_ne_zero) (x + u • h)).hasDerivAt
  simp only [smul_eq_mul] at hftc
  change h⁻¹ * (g (x + h) - g x) = _
  rw [← hftc, inv_mul_cancel_left₀ hh]

/-- Nested integral over the $j$-dimensional unit cube $[0, 1]^j$. -/
private noncomputable def unitIterIntegral : (j : ℕ) → ((Fin j → ℝ) → ℝ) → ℝ
  | 0, F => F 0
  | j + 1, F => ∫ u in (0 : ℝ)..1, unitIterIntegral j (fun v ↦ F (Fin.cons u v))

private theorem unitIterIntegral_const (j : ℕ) (c : ℝ) :
    unitIterIntegral j (fun _ ↦ c) = c := by
  induction j with
  | zero => rfl
  | succ j ih => simp [unitIterIntegral, ih]

private theorem continuous_finCons (j : ℕ) :
    Continuous (fun q : ℝ × (Fin j → ℝ) ↦ Fin.cons (α := fun _ ↦ ℝ) q.1 q.2) := by
  rw [continuous_pi_iff]
  intro k
  cases k using Fin.cases with
  | zero => exact continuous_fst
  | succ i => exact (continuous_apply i).comp continuous_snd

private theorem continuous_unitIterIntegral {P : Type*} [TopologicalSpace P]
    [LocallyCompactSpace P] [FirstCountableTopology P]
    (j : ℕ) {G : P × (Fin j → ℝ) → ℝ} (hG : Continuous G) :
    Continuous (fun p ↦ unitIterIntegral j (fun u ↦ G (p, u))) := by
  induction j generalizing P with
  | zero => exact hG.comp (continuous_id.prodMk continuous_const)
  | succ j ih =>
    let G' : (P × ℝ) × (Fin j → ℝ) → ℝ :=
      fun q ↦ G (q.1.1, Fin.cons (α := fun _ ↦ ℝ) q.1.2 q.2)
    have hG' : Continuous G' := hG.comp ((continuous_fst.comp continuous_fst).prodMk
      ((continuous_finCons j).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))
    have hΦ : Continuous (fun q : P × ℝ ↦ unitIterIntegral j (fun v ↦ G' (q, v))) := ih hG'
    rw [continuous_iff_continuousAt]
    intro p₀
    obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds p₀
    obtain ⟨B, hB⟩ := ((hK_comp.prod isCompact_Icc).image (continuous_norm.comp hΦ)).bddAbove
    have hbound' : ∀ᶠ p in 𝓝 p₀, ∀ᵐ u ∂volume, u ∈ Set.uIoc (0 : ℝ) 1 →
        ‖unitIterIntegral j (fun v ↦ G' ((p, u), v))‖ ≤ B := by
      filter_upwards [hK_nhds] with p hp
      refine Filter.Eventually.of_forall fun u hu ↦ ?_
      rw [Set.uIoc_of_le zero_le_one] at hu
      exact hB ⟨(p, u), ⟨hp, Set.Ioc_subset_Icc_self hu⟩, rfl⟩
    refine intervalIntegral.continuousAt_of_dominated_interval (bound := fun _ ↦ B)
      (Filter.Eventually.of_forall fun p ↦
        (hΦ.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
      hbound' intervalIntegrable_const
      (Filter.Eventually.of_forall fun u _ ↦
        (hΦ.comp (continuous_id.prodMk continuous_const)).continuousAt)

private theorem unitIterIntegral_sub (j : ℕ) {F G : (Fin j → ℝ) → ℝ}
    (hF : Continuous F) (hG : Continuous G) :
    unitIterIntegral j F - unitIterIntegral j G =
      unitIterIntegral j (fun u ↦ F u - G u) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    have hFc : IntervalIntegrable (fun u : ℝ ↦
        unitIterIntegral j (fun v ↦ F (Fin.cons (α := fun _ ↦ ℝ) u v))) volume 0 1 :=
      (continuous_unitIterIntegral j (hF.comp (continuous_finCons j))).intervalIntegrable 0 1
    have hGc : IntervalIntegrable (fun u : ℝ ↦
        unitIterIntegral j (fun v ↦ G (Fin.cons (α := fun _ ↦ ℝ) u v))) volume 0 1 :=
      (continuous_unitIterIntegral j (hG.comp (continuous_finCons j))).intervalIntegrable 0 1
    simp only [unitIterIntegral]
    rw [← intervalIntegral.integral_sub hFc hGc]
    exact intervalIntegral.integral_congr fun u _ ↦
      ih (hF.comp ((continuous_finCons j).comp (continuous_const.prodMk continuous_id)))
        (hG.comp ((continuous_finCons j).comp (continuous_const.prodMk continuous_id)))

private theorem intervalIntegral_finset_sum_zero_one {ι : Type*} (s : Finset ι)
    (f : ι → ℝ → ℝ) (hf : ∀ i ∈ s, IntervalIntegrable (f i) volume 0 1) :
    ∫ x in (0 : ℝ)..1, ∑ i ∈ s, f i x = ∑ i ∈ s, ∫ x in (0 : ℝ)..1, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    have hsum : IntervalIntegrable (fun x ↦ ∑ j ∈ s, f j x) volume 0 1 := by
      convert IntervalIntegrable.sum s fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      simp
    rw [intervalIntegral.integral_add (hf i (Finset.mem_insert_self i s)) hsum,
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

private theorem inv_pow_mul_fwdDiff_iterate_eq_unitIterIntegral (j : ℕ) {h : ℝ} (hh : h ≠ 0)
    {g : ℝ → ℝ} (hg : ContDiff ℝ (j : ℕ∞ω) g) (t : ℝ) :
    h⁻¹ ^ j * (fwdDiff h)^[j] g t =
      unitIterIntegral j (fun u ↦ deriv^[j] g (t + (∑ i : Fin j, u i) * h)) := by
  induction j generalizing g t with
  | zero =>
    simp [unitIterIntegral]
  | succ j ih =>
    have hg1 : ContDiff ℝ (1 : ℕ∞ω) g := hg.of_le (by norm_cast; omega)
    have hdg : ContDiff ℝ (j : ℕ∞ω) (deriv g) := hg.deriv'
    have hdg_cont : Continuous (deriv g) := hg1.continuous_deriv le_rfl
    have hstep : (fwdDiff h)^[j + 1] g t =
        ∑ σ : Fin j → Bool, fwdDiffCoeff j σ * fwdDiff h g (t + fwdDiffShift j h σ) := by
      rw [Function.iterate_succ_apply, fwdDiff_iterate_eq_sum j h (fwdDiff h g) t]
    have hrew : h⁻¹ ^ (j + 1) * (fwdDiff h)^[j + 1] g t = h⁻¹ ^ j * ∑ σ : Fin j → Bool,
        fwdDiffCoeff j σ * ∫ u in (0 : ℝ)..1, deriv g (t + fwdDiffShift j h σ + u * h) := by
      rw [hstep, pow_succ, mul_assoc]; congr 1; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [mul_left_comm, inv_mul_fwdDiff_eq_intervalIntegral hh hg1 (t + fwdDiffShift j h σ)]
    have hint : ∀ σ : Fin j → Bool,
        IntervalIntegrable (fun u : ℝ ↦ deriv g (t + fwdDiffShift j h σ + u * h)) volume 0 1 :=
      fun σ ↦ (hdg_cont.comp (continuous_const.add
        (continuous_id.mul continuous_const))).intervalIntegrable 0 1
    have hsum_int :
        (∑ σ : Fin j → Bool, fwdDiffCoeff j σ * ∫ u in (0 : ℝ)..1,
            deriv g (t + fwdDiffShift j h σ + u * h)) =
          ∫ u in (0 : ℝ)..1, ∑ σ : Fin j → Bool,
            fwdDiffCoeff j σ * deriv g (t + fwdDiffShift j h σ + u * h) := by
      simp_rw [← intervalIntegral.integral_const_mul]
      exact (intervalIntegral_finset_sum_zero_one Finset.univ _
        fun σ _ ↦ (hint σ).const_mul _).symm
    rw [hrew, hsum_int, ← intervalIntegral.integral_const_mul]
    have hinner :
        (∫ u in (0 : ℝ)..1, h⁻¹ ^ j * ∑ σ : Fin j → Bool,
            fwdDiffCoeff j σ * deriv g (t + fwdDiffShift j h σ + u * h)) =
          ∫ u in (0 : ℝ)..1,
            unitIterIntegral j (fun v ↦ deriv^[j] (deriv g)
              (t + u * h + (∑ i : Fin j, v i) * h)) := by
      refine intervalIntegral.integral_congr fun u _ ↦ ?_
      have hcomm :
          (∑ σ : Fin j → Bool, fwdDiffCoeff j σ * deriv g (t + fwdDiffShift j h σ + u * h)) =
            (fwdDiff h)^[j] (deriv g) (t + u * h) := by
        rw [fwdDiff_iterate_eq_sum]
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        ring_nf
      rw [hcomm, ih hdg (t + u * h)]
    rw [hinner]
    simp only [unitIterIntegral]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    congr 1
    ext v
    have harg : t + u * h + (∑ i : Fin j, v i) * h =
        t + (∑ i : Fin (j + 1), Fin.cons (α := fun _ ↦ ℝ) u v i) * h := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      ring
    rw [harg, ← Function.iterate_succ_apply deriv j g]

private theorem abs_unitIterIntegral_le (j : ℕ) {F : (Fin j → ℝ) → ℝ} (hF : Continuous F)
    {C : ℝ} (hbound : ∀ u : Fin j → ℝ, (∀ i, u i ∈ Set.Icc (0 : ℝ) 1) → |F u| ≤ C) :
    |unitIterIntegral j F| ≤ C := by
  induction j with
  | zero => exact hbound 0 fun i ↦ Fin.elim0 i
  | succ j ih =>
    have hle := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
      (f := fun u ↦ unitIterIntegral j (fun v ↦ F (Fin.cons (α := fun _ ↦ ℝ) u v))) (C := C) ?_
    · simpa [unitIterIntegral] using hle
    · intro u hu
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hu' : u ∈ Set.Icc (0 : ℝ) 1 := Set.Ioc_subset_Icc_self hu
      have hFu : Continuous (fun v ↦ F (Fin.cons (α := fun _ ↦ ℝ) u v)) :=
        hF.comp ((continuous_finCons j).comp (continuous_const.prodMk continuous_id))
      refine ih hFu fun v hv ↦ hbound (Fin.cons (α := fun _ ↦ ℝ) u v) fun k ↦ ?_
      cases k using Fin.cases with
      | zero => simpa using hu'
      | succ i => simpa using hv i

private theorem tendsto_unitIterIntegral_single (j : ℕ) {ϕ : ℝ → ℝ} (hϕ : Continuous ϕ)
    (t : ℝ) :
    Tendsto
      (fun h : ℝ ↦ unitIterIntegral j (fun u ↦ ϕ (t + (∑ i : Fin j, u i) * h)))
      (𝓝 0) (𝓝 (ϕ t)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousAt_iff.mp hϕ.continuousAt (ε / 2) (half_pos hε)
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ / ((j : ℝ) + 1), by positivity, fun h hh ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hh
  have hFu : Continuous (fun u : Fin j → ℝ ↦ ϕ (t + (∑ i : Fin j, u i) * h)) :=
    hϕ.comp (continuous_const.add ((continuous_finsetSum Finset.univ
      fun i _ ↦ continuous_apply i).mul continuous_const))
  have hdiff : unitIterIntegral j (fun u ↦ ϕ (t + (∑ i : Fin j, u i) * h)) - ϕ t =
      unitIterIntegral j (fun u ↦ ϕ (t + (∑ i : Fin j, u i) * h) - ϕ t) := by
    conv_lhs => rw [← unitIterIntegral_const j (ϕ t)]
    exact unitIterIntegral_sub j hFu continuous_const
  rw [Real.dist_eq, hdiff]
  refine (abs_unitIterIntegral_le j (hFu.sub continuous_const) fun u hu ↦ ?_).trans_lt
    (half_lt_self hε)
  have hsum_nonneg : 0 ≤ ∑ i : Fin j, u i := Finset.sum_nonneg fun i _ ↦ (hu i).1
  have hsum_le : ∑ i : Fin j, u i ≤ (j : ℝ) := by
    simpa using Finset.sum_le_card_nsmul Finset.univ u 1 fun i _ ↦ (hu i).2
  have hdist : dist (t + (∑ i : Fin j, u i) * h) t < δ := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg hsum_nonneg]
    calc
      (∑ i : Fin j, u i) * |h| ≤ (j : ℝ) * |h| := by gcongr
      _ ≤ (j : ℝ) * (δ / ((j : ℝ) + 1)) := by gcongr
      _ < ((j : ℝ) + 1) * (δ / ((j : ℝ) + 1)) :=
        mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
      _ = δ := by field_simp
  exact (hδ_cont hdist).le

private theorem tendsto_unitIterIntegral_double (j : ℕ) {Ψ : ℝ × ℝ → ℝ} (hΨ : Continuous Ψ)
    (t : ℝ) :
    Tendsto
      (fun h : ℝ ↦
        unitIterIntegral j (fun u ↦
          unitIterIntegral j (fun v ↦
            Ψ (t + (∑ i : Fin j, u i) * h, t + (∑ i : Fin j, v i) * h))))
      (𝓝 0) (𝓝 (Ψ (t, t))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousAt_iff.mp hΨ.continuousAt (ε / 2) (half_pos hε)
  rw [Metric.eventually_nhds_iff]
  refine ⟨δ / ((j : ℝ) + 1), by positivity, fun h hh ↦ ?_⟩
  rw [Real.dist_eq, sub_zero] at hh
  let F : (Fin j → ℝ) → (Fin j → ℝ) → ℝ :=
    fun u v ↦ Ψ (t + (∑ i : Fin j, u i) * h, t + (∑ i : Fin j, v i) * h)
  have hF_joint : Continuous (fun q : (Fin j → ℝ) × (Fin j → ℝ) ↦ F q.1 q.2) := by
    refine hΨ.comp (Continuous.prodMk ?_ ?_)
    · exact continuous_const.add
        ((continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).comp continuous_fst).mul
          continuous_const)
    · exact continuous_const.add
        ((continuous_finsetSum Finset.univ fun i _ ↦ (continuous_apply i).comp continuous_snd).mul
          continuous_const)
  have houter :
      unitIterIntegral j (fun u ↦ unitIterIntegral j (F u)) - Ψ (t, t) =
        unitIterIntegral j (fun u ↦ unitIterIntegral j (fun v ↦ F u v - Ψ (t, t))) := by
    conv_lhs => rw [← unitIterIntegral_const j (Ψ (t, t))]
    rw [unitIterIntegral_sub j (continuous_unitIterIntegral j hF_joint) continuous_const]
    congr 1; ext u
    conv_lhs => rw [← unitIterIntegral_const j (Ψ (t, t))]
    exact unitIterIntegral_sub j
      (hF_joint.comp (continuous_const.prodMk continuous_id)) continuous_const
  rw [Real.dist_eq, houter]
  refine (abs_unitIterIntegral_le j
    (continuous_unitIterIntegral j (hF_joint.sub continuous_const)) fun u hu ↦ ?_).trans_lt
    (half_lt_self hε)
  refine abs_unitIterIntegral_le j
    ((hF_joint.comp (continuous_const.prodMk continuous_id)).sub continuous_const) fun v hv ↦ ?_
  have hstep_bound (w : Fin j → ℝ) (hw : ∀ i, w i ∈ Set.Icc (0 : ℝ) 1) :
      |(∑ i : Fin j, w i) * h| < δ := by
    have hsum_nn : 0 ≤ ∑ i : Fin j, w i := Finset.sum_nonneg fun i _ ↦ (hw i).1
    have hsum_le : ∑ i : Fin j, w i ≤ (j : ℝ) := by
      simpa using Finset.sum_le_card_nsmul Finset.univ w 1 fun i _ ↦ (hw i).2
    rw [abs_mul, abs_of_nonneg hsum_nn]
    calc (∑ i : Fin j, w i) * |h| ≤ (j : ℝ) * |h| := by gcongr
      _ ≤ (j : ℝ) * (δ / ((j : ℝ) + 1)) := by gcongr
      _ < ((j : ℝ) + 1) * (δ / ((j : ℝ) + 1)) :=
        mul_lt_mul_of_pos_right (lt_add_one _) (by positivity)
      _ = δ := by field_simp
  have hdist : dist (t + (∑ i : Fin j, u i) * h, t + (∑ i : Fin j, v i) * h) (t, t) < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    exact ⟨by simpa [Real.dist_eq] using hstep_bound u hu,
      by simpa [Real.dist_eq] using hstep_bound v hv⟩
  exact (hδ_cont hdist).le

private noncomputable def evalMultilinearCLM (j : ℕ) (v : Fin j → ℝ × ℝ) :
    ContinuousMultilinearMap ℝ (fun _ : Fin j ↦ ℝ × ℝ) ℝ →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M v
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    (∏ i : Fin j, ‖v i‖)
    (fun M ↦ by simpa [mul_comm] using M.le_opNorm v)

private theorem iteratedDeriv_right_eq_iteratedFDeriv {k : ℝ → ℝ → ℝ} {j : ℕ}
    (hk : ContDiff ℝ (j : ℕ∞ω) (Function.uncurry k)) (s t : ℝ) :
    iteratedDeriv j (fun t' ↦ k s t') t =
      iteratedFDeriv ℝ j (Function.uncurry k) (s, t) (fun _ ↦ ((0 : ℝ), (1 : ℝ))) := by
  let L : ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.inr ℝ ℝ ℝ
  have hfun : (fun t' ↦ k s t') = (fun z ↦ Function.uncurry k ((s, 0) + z)) ∘ L := by
    ext t'; simp [L]
  have hk_add : ContDiff ℝ (j : ℕ∞ω) (fun z : ℝ × ℝ ↦ Function.uncurry k ((s, 0) + z)) :=
    hk.comp (contDiff_const.add contDiff_id)
  rw [iteratedDeriv_eq_iteratedFDeriv, hfun,
    ContinuousLinearMap.iteratedFDeriv_comp_right L hk_add t le_rfl]
  simp [L, iteratedFDeriv_comp_add_left]

private theorem contDiff_iteratedDeriv_right {k : ℝ → ℝ → ℝ} {j : ℕ}
    (hk : ContDiff ℝ ((2 * j : ℕ) : ℕ∞ω) (Function.uncurry k)) :
    ContDiff ℝ (j : ℕ∞ω) (fun p : ℝ × ℝ ↦ iteratedDeriv j (fun t' ↦ k p.1 t') p.2) := by
  let E := evalMultilinearCLM j (fun _ ↦ ((0 : ℝ), (1 : ℝ)))
  have hcomp : ContDiff ℝ (j : ℕ∞ω) (fun p : ℝ × ℝ ↦
      E (iteratedFDeriv ℝ j (Function.uncurry k) p)) :=
    E.contDiff.comp (hk.iteratedFDeriv_right (by norm_cast; omega))
  have hk_j : ContDiff ℝ (j : ℕ∞ω) (Function.uncurry k) := hk.of_le (by norm_cast; omega)
  rw [← contDiffOn_univ] at hcomp ⊢
  refine hcomp.congr fun p _ ↦ ?_
  change iteratedDeriv j (fun t' ↦ k p.1 t') p.2 =
    iteratedFDeriv ℝ j (Function.uncurry k) p (fun _ ↦ ((0 : ℝ), (1 : ℝ)))
  exact iteratedDeriv_right_eq_iteratedFDeriv hk_j p.1 p.2

private theorem continuous_iteratedDeriv_left_right {k : ℝ → ℝ → ℝ} {j : ℕ}
    (hk : ContDiff ℝ ((2 * j : ℕ) : ℕ∞ω) (Function.uncurry k)) :
    Continuous (fun p : ℝ × ℝ ↦
      iteratedDeriv j (fun s ↦ iteratedDeriv j (fun t' ↦ k s t') p.2) p.1) := by
  let G : ℝ × ℝ → ℝ := fun p ↦ iteratedDeriv j (fun t' ↦ k p.1 t') p.2
  have hG : ContDiff ℝ (j : ℕ∞ω) G := contDiff_iteratedDeriv_right hk
  let L : ℝ →L[ℝ] ℝ × ℝ := ContinuousLinearMap.inl ℝ ℝ ℝ
  let E := evalMultilinearCLM j (fun _ ↦ ((1 : ℝ), (0 : ℝ)))
  refine (E.continuous.comp (hG.continuous_iteratedFDeriv le_rfl)).congr fun p ↦ ?_
  have hfun : (fun s ↦ G (s, p.2)) = (fun z ↦ G ((0, p.2) + z)) ∘ L := by
    ext s; simp [L]
  have hG_add : ContDiff ℝ (j : ℕ∞ω) (fun z : ℝ × ℝ ↦ G ((0, p.2) + z)) :=
    hG.comp (contDiff_const.add contDiff_id)
  rw [show (fun s ↦ iteratedDeriv j (fun t' ↦ k s t') p.2) = fun s ↦ G (s, p.2) from rfl,
    iteratedDeriv_eq_iteratedFDeriv, hfun,
    ContinuousLinearMap.iteratedFDeriv_comp_right L hG_add p.1 le_rfl]
  simp [E, L, iteratedFDeriv_comp_add_left, evalMultilinearCLM]

private theorem unitIterIntegral_sum_linear {j m : ℕ} (F : (Fin j → Bool) → (Fin m → ℝ) → ℝ)
    (hF : ∀ σ, Continuous (F σ)) :
    unitIterIntegral m (fun v ↦ ∑ σ : Fin j → Bool, fwdDiffCoeff j σ * F σ v) =
      ∑ σ : Fin j → Bool, fwdDiffCoeff j σ * unitIterIntegral m (F σ) := by
  induction m with
  | zero => rfl
  | succ m ihm =>
    have hcont_m : ∀ σ, Continuous (fun x : ℝ ↦
        unitIterIntegral m (fun v ↦ F σ (Fin.cons (α := fun _ ↦ ℝ) x v))) :=
      fun σ ↦ continuous_unitIterIntegral m ((hF σ).comp (continuous_finCons m))
    simp only [unitIterIntegral]
    have hint_m : ∀ σ ∈ (Finset.univ : Finset (Fin j → Bool)),
        IntervalIntegrable (fun x : ℝ ↦ fwdDiffCoeff j σ *
          unitIterIntegral m (fun v ↦ F σ (Fin.cons (α := fun _ ↦ ℝ) x v))) volume 0 1 :=
      fun σ _ ↦ (continuous_const.mul (hcont_m σ)).intervalIntegrable 0 1
    rw [← show (∫ x in (0 : ℝ)..1, ∑ σ : Fin j → Bool, fwdDiffCoeff j σ *
          unitIterIntegral m (fun v ↦ F σ (Fin.cons (α := fun _ ↦ ℝ) x v))) =
        ∑ σ : Fin j → Bool, fwdDiffCoeff j σ * ∫ x in (0 : ℝ)..1,
          unitIterIntegral m (fun v ↦ F σ (Fin.cons (α := fun _ ↦ ℝ) x v)) by
      rw [intervalIntegral_finset_sum_zero_one Finset.univ _ hint_m]
      exact Finset.sum_congr rfl fun σ _ ↦ intervalIntegral.integral_const_mul _ _]
    exact intervalIntegral.integral_congr fun x _ ↦
      ihm (fun σ v ↦ F σ (Fin.cons (α := fun _ ↦ ℝ) x v))
        fun σ ↦ (hF σ).comp
          ((continuous_finCons m).comp (continuous_const.prodMk continuous_id))

private theorem unitIterIntegral_const_mul (c : ℝ) {m : ℕ} (F : (Fin m → ℝ) → ℝ)
    (hF : Continuous F) :
    c * unitIterIntegral m F = unitIterIntegral m (fun v ↦ c * F v) := by
  induction m with
  | zero => rfl
  | succ m ihm =>
    simp only [unitIterIntegral, ← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun x _ ↦
      ihm _ (hF.comp ((continuous_finCons m).comp (continuous_const.prodMk continuous_id)))

/-- Positive semidefiniteness of the $(n+1) \times (n+1)$ augmented derivative-kernel block matrix
for any covariance kernel `k` of class $C^{2j}$. -/
theorem posSemidef_fromBlocks_derivKernel {n : ℕ} {k : ℝ → ℝ → ℝ}
    (hk : IsCovarianceKernel k) (ts : Fin n → ℝ) (j : ℕ) (t : ℝ)
    (hk_smooth : ContDiff ℝ ((2 * j : ℕ) : ℕ∞ω) (Function.uncurry k)) :
    (Matrix.fromBlocks (gprGramMatrix k ts)
      (Matrix.replicateCol (Fin 1) (gprDerivCrossVec k ts j t))
      (Matrix.replicateRow (Fin 1) (gprDerivCrossVec k ts j t))
      (Matrix.of fun _ _ ↦ kernelCrossDerivSq k j t)).PosSemidef := by
  let M := Matrix.fromBlocks (gprGramMatrix k ts)
    (Matrix.replicateCol (Fin 1) (gprDerivCrossVec k ts j t))
    (Matrix.replicateRow (Fin 1) (gprDerivCrossVec k ts j t))
    (Matrix.of fun _ _ ↦ kernelCrossDerivSq k j t)
  have hHerm : M.IsHermitian := by
    ext (r | a) (s | b)
    · simpa [M] using hk.symm (ts s) (ts r)
    · simp [M]
    · simp [M]
    · fin_cases a; fin_cases b; simp [M]
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hHerm, fun z ↦ ?_⟩
  let c : Fin n → ℝ := fun r ↦ z (Sum.inl r)
  let α : ℝ := z (Sum.inr 0)
  have hz_eq : z = Sum.elim c (fun _ ↦ α) := by
    ext (r | a)
    · rfl
    · fin_cases a; rfl
  let Q : ℝ → ℝ := fun h ↦
    (∑ r : Fin n, ∑ s : Fin n, c r * c s * k (ts r) (ts s)) +
      2 * α * (∑ r : Fin n, c r * (h⁻¹ ^ j * (fwdDiff h)^[j] (k (ts r)) t)) +
      α ^ 2 * (h⁻¹ ^ j * (fwdDiff h)^[j] (fun s ↦ h⁻¹ ^ j * (fwdDiff h)^[j] (k s) t) t)
  have hQ_nonneg : ∀ h : ℝ, h ≠ 0 → 0 ≤ Q h := by
    intro h _
    classical
    let pts : Fin n ⊕ (Fin j → Bool) → ℝ := Sum.elim ts (fun σ ↦ t + fwdDiffShift j h σ)
    let w : Fin n ⊕ (Fin j → Bool) → ℝ :=
      Sum.elim c (fun σ ↦ α * (h⁻¹ ^ j * fwdDiffCoeff j σ))
    let I : Finset ℝ := Finset.univ.image pts
    let ptsI : Fin n ⊕ (Fin j → Bool) → I :=
      fun a ↦ ⟨pts a, Finset.mem_image_of_mem pts (Finset.mem_univ a)⟩
    have hGram : (Matrix.of fun a b : Fin n ⊕ (Fin j → Bool) ↦ k (pts a) (pts b)).PosSemidef :=
      (isCovarianceKernel_iff.mp hk I).submatrix ptsI
    have hquad := hGram.dotProduct_mulVec_nonneg w
    have hQ_eq : Q h = star w ⬝ᵥ
        ((Matrix.of fun a b : Fin n ⊕ (Fin j → Bool) ↦ k (pts a) (pts b)) *ᵥ w) := by
      simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.of_apply,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, w, pts]
      have h1 : (∑ r : Fin n, ∑ s : Fin n, c r * (k (ts r) (ts s) * c s)) =
          ∑ r : Fin n, ∑ s : Fin n, c r * c s * k (ts r) (ts s) :=
        Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
      have h2 : (∑ r : Fin n, ∑ σ : Fin j → Bool, c r * (k (ts r) (t + fwdDiffShift j h σ) *
          (α * (h⁻¹ ^ j * fwdDiffCoeff j σ)))) =
          α * (∑ r : Fin n, c r * (h⁻¹ ^ j * (fwdDiff h)^[j] (k (ts r)) t)) := by
        simp_rw [fwdDiff_iterate_eq_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun σ _ ↦ by ring
      have h3 : (∑ σ : Fin j → Bool, ∑ r : Fin n, α * (h⁻¹ ^ j * fwdDiffCoeff j σ) *
          (k (t + fwdDiffShift j h σ) (ts r) * c r)) =
          α * (∑ r : Fin n, c r * (h⁻¹ ^ j * (fwdDiff h)^[j] (k (ts r)) t)) := by
        rw [Finset.sum_comm, ← h2]
        exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun σ _ ↦ by
          rw [hk.symm]; ring
      have h4 : (∑ σ : Fin j → Bool, ∑ τ : Fin j → Bool, α * (h⁻¹ ^ j * fwdDiffCoeff j σ) *
          (k (t + fwdDiffShift j h σ) (t + fwdDiffShift j h τ) *
            (α * (h⁻¹ ^ j * fwdDiffCoeff j τ)))) =
          α ^ 2 * (h⁻¹ ^ j * (fwdDiff h)^[j] (fun s ↦ h⁻¹ ^ j * (fwdDiff h)^[j] (k s) t) t) := by
        rw [fwdDiff_iterate_eq_sum]; simp_rw [fwdDiff_iterate_eq_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ by ring
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      rw [h1, h2, h3, h4]; ring
    exact hQ_eq ▸ hquad
  have hQ_lim : Tendsto Q (𝓝[≠] 0) (𝓝 (star z ⬝ᵥ (M *ᵥ z))) := by
    have hM_eq : star z ⬝ᵥ (M *ᵥ z) =
        (∑ r : Fin n, ∑ s : Fin n, c r * c s * k (ts r) (ts s)) +
          2 * α * (∑ r : Fin n, c r * iteratedDeriv j (k (ts r)) t) +
          α ^ 2 * kernelCrossDerivSq k j t := by
      rw [hz_eq]
      simp only [M, star_trivial, dotProduct, Matrix.mulVec, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        gprGramMatrix_apply, gprDerivCrossVec_apply, Matrix.replicateCol_apply,
        Matrix.replicateRow_apply, Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl,
        Sum.elim_inr, Fin.sum_univ_one, Finset.mul_sum, ← iteratedDeriv_eq_iterate]
      have ha : (∑ r : Fin n, ∑ s : Fin n, c r * (k (ts r) (ts s) * c s)) =
          ∑ r : Fin n, ∑ s : Fin n, c r * c s * k (ts r) (ts s) :=
        Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun s _ ↦ by ring
      have hb : (∑ r : Fin n, c r * (iteratedDeriv j (k (ts r)) t * α)) =
          α * ∑ r : Fin n, c r * iteratedDeriv j (k (ts r)) t := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ ↦ by ring
      have hc : (∑ s : Fin n, α * (iteratedDeriv j (k (ts s)) t * c s)) =
          α * ∑ r : Fin n, c r * iteratedDeriv j (k (ts r)) t := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s _ ↦ by ring
      simp_rw [mul_add, Finset.sum_add_distrib]
      have hLHS1 : (∑ x : Fin n, c x * ∑ x_1 : Fin n, k (ts x) (ts x_1) * c x_1) =
          ∑ r : Fin n, ∑ s : Fin n, c r * c s * k (ts r) (ts s) := by
        simp_rw [Finset.mul_sum]; exact ha
      have hLHS2 : (α * ∑ x : Fin n, iteratedDeriv j (k (ts x)) t * c x) =
          α * ∑ r : Fin n, c r * iteratedDeriv j (k (ts r)) t := by
        rw [Finset.mul_sum]; exact hc
      rw [hLHS1, hb, hLHS2]
      simp_rw [← Finset.mul_sum]
      ring
    have hcross_lim : ∀ r : Fin n,
        Tendsto (fun h : ℝ ↦ h⁻¹ ^ j * (fwdDiff h)^[j] (k (ts r)) t)
          (𝓝[≠] 0) (𝓝 (iteratedDeriv j (k (ts r)) t)) := by
      intro r
      have hk_r : ContDiff ℝ (j : ℕ∞ω) (k (ts r)) :=
        (hk_smooth.of_le (by norm_cast; omega)).comp (contDiff_const.prodMk contDiff_id)
      have hcont_r : Continuous (deriv^[j] (k (ts r))) := by
        rw [← iteratedDeriv_eq_iterate]
        exact (contDiff_iteratedDeriv_right hk_smooth).continuous.comp
          (continuous_const.prodMk continuous_id (X := ℝ) (Y := ℝ))
      have hev : (fun h : ℝ ↦ h⁻¹ ^ j * (fwdDiff h)^[j] (k (ts r)) t) =ᶠ[𝓝[≠] 0]
          (fun h : ℝ ↦ unitIterIntegral j (fun u ↦ deriv^[j] (k (ts r)) (t + (∑ i, u i) * h))) :=
        eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun h hh ↦
          inv_pow_mul_fwdDiff_iterate_eq_unitIterIntegral j hh hk_r t)
      refine Tendsto.congr' hev.symm ?_
      have htend := (tendsto_unitIterIntegral_single j hcont_r t).mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
      simpa [iteratedDeriv_eq_iterate] using htend
    have hdiag_lim :
        Tendsto (fun h : ℝ ↦
            h⁻¹ ^ j * (fwdDiff h)^[j] (fun s ↦ h⁻¹ ^ j * (fwdDiff h)^[j] (k s) t) t)
          (𝓝[≠] 0) (𝓝 (kernelCrossDerivSq k j t)) := by
      let G : ℝ × ℝ → ℝ := fun p ↦ iteratedDeriv j (fun t' ↦ k p.1 t') p.2
      have hG : ContDiff ℝ (j : ℕ∞ω) G := contDiff_iteratedDeriv_right hk_smooth
      let H : ℝ × ℝ → ℝ := fun p ↦
        iteratedDeriv j (fun s ↦ iteratedDeriv j (fun t' ↦ k s t') p.2) p.1
      have hH_cont : Continuous H := continuous_iteratedDeriv_left_right hk_smooth
      have hev : (fun h : ℝ ↦
            h⁻¹ ^ j * (fwdDiff h)^[j] (fun s ↦ h⁻¹ ^ j * (fwdDiff h)^[j] (k s) t) t) =ᶠ[𝓝[≠] 0]
          (fun h : ℝ ↦ unitIterIntegral j (fun v ↦ unitIterIntegral j (fun u ↦
            H (t + (∑ i : Fin j, u i) * h, t + (∑ i : Fin j, v i) * h)))) := by
        refine eventually_nhdsWithin_iff.mpr (Filter.Eventually.of_forall fun h hh ↦ ?_)
        have hs : ∀ s : ℝ, h⁻¹ ^ j * (fwdDiff h)^[j] (k s) t =
            unitIterIntegral j (fun v ↦ G (s, t + (∑ i : Fin j, v i) * h)) := by
          intro s
          have hks : ContDiff ℝ (j : ℕ∞ω) (k s) :=
            (hk_smooth.of_le (by norm_cast; omega)).comp (contDiff_const.prodMk contDiff_id)
          rw [inv_pow_mul_fwdDiff_iterate_eq_unitIterIntegral j hh hks t]
          congr 1; ext v
          simp [G, iteratedDeriv_eq_iterate]
        have hstep1 :
            h⁻¹ ^ j * (fwdDiff h)^[j] (fun s ↦ h⁻¹ ^ j * (fwdDiff h)^[j] (k s) t) t =
              unitIterIntegral j (fun v ↦
                h⁻¹ ^ j * (fwdDiff h)^[j] (fun s ↦ G (s, t + (∑ i : Fin j, v i) * h)) t) := by
          simp_rw [hs]
          rw [fwdDiff_iterate_eq_sum]
          have hcont_σ : ∀ σ : Fin j → Bool, Continuous (fun v : Fin j → ℝ ↦
              G (t + fwdDiffShift j h σ, t + (∑ i : Fin j, v i) * h)) :=
            fun σ ↦ hG.continuous.comp (continuous_const.prodMk (continuous_const.add
              ((continuous_finsetSum Finset.univ fun i _ ↦ continuous_apply i).mul
                continuous_const)))
          rw [← unitIterIntegral_sum_linear _ hcont_σ,
            unitIterIntegral_const_mul (h⁻¹ ^ j)
              (fun v ↦ ∑ σ : Fin j → Bool,
                fwdDiffCoeff j σ * G (t + fwdDiffShift j h σ, t + (∑ i : Fin j, v i) * h))
              (continuous_finsetSum Finset.univ fun σ _ ↦ continuous_const.mul (hcont_σ σ))]
          congr 1
          ext v
          rw [fwdDiff_iterate_eq_sum, Finset.mul_sum]
        dsimp only
        rw [hstep1]
        congr 1
        ext v
        have hGv : ContDiff ℝ (j : ℕ∞ω) (fun s ↦ G (s, t + (∑ i : Fin j, v i) * h)) :=
          hG.comp (contDiff_id.prodMk contDiff_const)
        rw [inv_pow_mul_fwdDiff_iterate_eq_unitIterIntegral j hh hGv t]
        congr 1
        ext u
        simp [H, G, iteratedDeriv_eq_iterate]
      refine Tendsto.congr' hev.symm ?_
      have hΨ : Continuous (fun p : ℝ × ℝ ↦ H (p.2, p.1)) := hH_cont.comp continuous_swap
      have htend := (tendsto_unitIterIntegral_double j hΨ t).mono_left
        (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℝ)))
      simpa [H, kernelCrossDerivSq_apply] using htend
    rw [hM_eq]
    refine (tendsto_const_nhds.add (tendsto_const_nhds.mul
      (tendsto_finsetSum Finset.univ fun r _ ↦ tendsto_const_nhds.mul (hcross_lim r)))).add
      (tendsto_const_nhds.mul hdiag_lim)
  refine ge_of_tendsto hQ_lim ?_
  rw [eventually_nhdsWithin_iff]
  exact Filter.Eventually.of_forall fun h hh ↦ hQ_nonneg h hh

/-- Positive semidefiniteness of the augmented block matrix with the nugget-regularized Gram
matrix `nuggetMatrix (gprGramMatrix k ts) (σGP ^ 2)` in the top-left block. -/
theorem posSemidef_fromBlocks_nugget_derivKernel {n : ℕ} {k : ℝ → ℝ → ℝ}
    (hk : IsCovarianceKernel k) (ts : Fin n → ℝ) (σGP : ℝ) (j : ℕ) (t : ℝ)
    (hk_smooth : ContDiff ℝ ((2 * j : ℕ) : ℕ∞ω) (Function.uncurry k)) :
    (Matrix.fromBlocks (nuggetMatrix (gprGramMatrix k ts) (σGP ^ 2))
      (Matrix.replicateCol (Fin 1) (gprDerivCrossVec k ts j t))
      (Matrix.replicateRow (Fin 1) (gprDerivCrossVec k ts j t))
      (Matrix.of fun _ _ ↦ kernelCrossDerivSq k j t)).PosSemidef := by
  have hbase := posSemidef_fromBlocks_derivKernel hk ts j t hk_smooth
  have hdiag : (Matrix.diagonal
      (Sum.elim (fun _ : Fin n ↦ σGP ^ 2) (fun _ : Fin 1 ↦ (0 : ℝ)))).PosSemidef :=
    .diagonal fun a ↦ by cases a <;> simp [sq_nonneg]
  have heq :
      Matrix.fromBlocks (nuggetMatrix (gprGramMatrix k ts) (σGP ^ 2))
        (Matrix.replicateCol (Fin 1) (gprDerivCrossVec k ts j t))
        (Matrix.replicateRow (Fin 1) (gprDerivCrossVec k ts j t))
        (Matrix.of fun _ _ ↦ kernelCrossDerivSq k j t) =
      Matrix.fromBlocks (gprGramMatrix k ts)
        (Matrix.replicateCol (Fin 1) (gprDerivCrossVec k ts j t))
        (Matrix.replicateRow (Fin 1) (gprDerivCrossVec k ts j t))
        (Matrix.of fun _ _ ↦ kernelCrossDerivSq k j t) +
        Matrix.diagonal (Sum.elim (fun _ : Fin n ↦ σGP ^ 2) (fun _ : Fin 1 ↦ (0 : ℝ))) := by
    ext (r | a) (s | b)
    · by_cases hrs : r = s <;> simp [nuggetMatrix_apply, hrs]
    · simp
    · simp
    · fin_cases a; fin_cases b; simp
  rw [heq]
  exact hbase.add hdiag

/-- Swapped-block positive semidefiniteness matching the paper's presentation
$\begin{pmatrix} \kappa_j^2 & \boldsymbol{c}^\top \\ \boldsymbol{c} & A \end{pmatrix} \succeq 0$
with $A = K + \sigma_{\mathrm{GP}}^2 I$. -/
theorem posSemidef_derivAugmentedBlock {n : ℕ} {k : ℝ → ℝ → ℝ}
    (hk : IsCovarianceKernel k) (ts : Fin n → ℝ) (σGP : ℝ) (j : ℕ) (t : ℝ)
    (hk_smooth : ContDiff ℝ ((2 * j : ℕ) : ℕ∞ω) (Function.uncurry k)) :
    (Matrix.fromBlocks (Matrix.of fun _ _ ↦ kernelCrossDerivSq k j t)
      (Matrix.replicateRow (Fin 1) (gprDerivCrossVec k ts j t))
      (Matrix.replicateCol (Fin 1) (gprDerivCrossVec k ts j t))
      (nuggetMatrix (gprGramMatrix k ts) (σGP ^ 2))).PosSemidef := by
  have hsub := (posSemidef_fromBlocks_nugget_derivKernel hk ts σGP j t hk_smooth).submatrix
    (Equiv.sumComm (Fin 1) (Fin n))
  convert hsub using 1
  ext (a | r) (b | s) <;> simp

/-- Nonnegativity of `kernelCrossDerivSq k j t` for any $C^{2j}$ covariance kernel `k`. -/
theorem kernelCrossDerivSq_nonneg {k : ℝ → ℝ → ℝ}
    (hk : IsCovarianceKernel k) (j : ℕ) (t : ℝ)
    (hk_smooth : ContDiff ℝ ((2 * j : ℕ) : ℕ∞ω) (Function.uncurry k)) :
    0 ≤ kernelCrossDerivSq k j t := by
  have hpsd := posSemidef_fromBlocks_derivKernel hk (Fin.elim0 : Fin 0 → ℝ) j t hk_smooth
  simpa using hpsd.diag_nonneg (i := Sum.inr 0)

/-- Schur complement inequality
$\boldsymbol{c}^\top A^{-1} \boldsymbol{c} \le \kappa_j^2$
for $\boldsymbol{c} = \partial_t^j \boldsymbol{k}_t$ and $A = K + \sigma_{\mathrm{GP}}^2 I$. -/
theorem schur_derivCross_le {n : ℕ} {k : ℝ → ℝ → ℝ}
    (hk : IsCovarianceKernel k) (ts : Fin n → ℝ) {σGP : ℝ} (hσ : σGP ≠ 0)
    (j : ℕ) (t : ℝ)
    (hk_smooth : ContDiff ℝ ((2 * j : ℕ) : ℕ∞ω) (Function.uncurry k)) :
    dotProduct (gprDerivCrossVec k ts j t)
        ((nuggetMatrix (gprGramMatrix k ts) (σGP ^ 2))⁻¹ *ᵥ gprDerivCrossVec k ts j t) ≤
      kernelCrossDerivSq k j t := by
  have hpsd := posSemidef_fromBlocks_nugget_derivKernel hk ts σGP j t hk_smooth
  have heq :
      Matrix.fromBlocks (nuggetMatrix (gprGramMatrix k ts) (σGP ^ 2))
        (Matrix.of fun i (_ : Fin 1) ↦ gprDerivCrossVec k ts j t i)
        (Matrix.of fun (_ : Fin 1) s ↦ gprDerivCrossVec k ts j t s)
        (Matrix.of fun _ _ ↦ kernelCrossDerivSq k j t) =
      Matrix.fromBlocks (nuggetMatrix (gprGramMatrix k ts) (σGP ^ 2))
        (Matrix.replicateCol (Fin 1) (gprDerivCrossVec k ts j t))
        (Matrix.replicateRow (Fin 1) (gprDerivCrossVec k ts j t))
        (Matrix.of fun _ _ ↦ kernelCrossDerivSq k j t) := rfl
  rw [← heq] at hpsd
  have hschur := schurComplement_nonneg_of_fromBlocks_posSemidef
    (posDef_nugget_gprGramMatrix hk ts hσ) hpsd
  linarith

/-- Spectral comparison $\sigma_{\mathrm{GP}}^2 \|\boldsymbol{w}_{j, t}\|_2^2 \le
\boldsymbol{c}^\top A^{-1} \boldsymbol{c}$ via positive semidefiniteness of $K$. -/
theorem sq_mul_norm_gprDerivWeightVec_le_schur {n : ℕ} {k : ℝ → ℝ → ℝ}
    (hk : IsCovarianceKernel k) (ts : Fin n → ℝ) (σGP : ℝ) (hσ : σGP ≠ 0)
    (j : ℕ) (t : ℝ) :
    σGP ^ 2 * ‖WithLp.toLp 2 (gprDerivWeightVec k ts σGP j t)‖ ^ 2 ≤
      dotProduct (gprDerivCrossVec k ts j t)
        ((nuggetMatrix (gprGramMatrix k ts) (σGP ^ 2))⁻¹ *ᵥ gprDerivCrossVec k ts j t) := by
  let K := gprGramMatrix k ts
  let A := nuggetMatrix K (σGP ^ 2)
  let c := gprDerivCrossVec k ts j t
  let w := gprDerivWeightVec k ts σGP j t
  have hw : w = A⁻¹ *ᵥ c := gprDerivWeightVec_eq_inv_mulVec hk.symm ts σGP j t
  have hunit : IsUnit A.det :=
    (Matrix.isUnit_iff_isUnit_det A).mp (isUnit_nugget_gprGramMatrix hk ts hσ)
  have hAw : A *ᵥ w = c := by
    rw [hw, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  have hKpsd : K.PosSemidef := posSemidef_gprGramMatrix hk ts
  have hKw : 0 ≤ dotProduct w (K *ᵥ w) := by
    simpa only [star_trivial] using hKpsd.dotProduct_mulVec_nonneg w
  have hnorm : ‖WithLp.toLp 2 w‖ ^ 2 = dotProduct w w := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs, dotProduct, ← sq]
  have hid : dotProduct c (A⁻¹ *ᵥ c) = dotProduct w (K *ᵥ w) + σGP ^ 2 * dotProduct w w := by
    calc dotProduct c (A⁻¹ *ᵥ c) = dotProduct (A *ᵥ w) w := by rw [← hw, hAw]
      _ = dotProduct w (A *ᵥ w) := dotProduct_comm _ _
      _ = dotProduct w (K *ᵥ w + σGP ^ 2 • w) := by
        congr 1; ext r; simp [A, nuggetMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec]
      _ = dotProduct w (K *ᵥ w) + σGP ^ 2 * dotProduct w w := by
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  rw [hnorm, hid]
  linarith

/-- A priori kernel envelope (`\label{eq:fixed-design-kernel-envelope}`):
$\|\boldsymbol{w}_{j, t}\|_2 \le \kappa_j / \sigma_{\mathrm{GP}}$ for any $C^{2j}$ covariance
kernel `k` with `κ ^ 2 = kernelCrossDerivSq k j t` and `0 ≤ κ`, `0 < σGP`. -/
theorem norm_gprDerivWeightVec_le_kernel_envelope {n : ℕ} {k : ℝ → ℝ → ℝ}
    (hk : IsCovarianceKernel k) (ts : Fin n → ℝ) {σGP : ℝ} (hσ : 0 < σGP)
    (j : ℕ) (t : ℝ)
    (hk_smooth : ContDiff ℝ ((2 * j : ℕ) : ℕ∞ω) (Function.uncurry k))
    {κ : ℝ} (hκ_nn : 0 ≤ κ) (hκ_sq : κ ^ 2 = kernelCrossDerivSq k j t) :
    ‖WithLp.toLp 2 (gprDerivWeightVec k ts σGP j t)‖ ≤ κ / σGP := by
  have h1 := sq_mul_norm_gprDerivWeightVec_le_schur hk ts σGP hσ.ne' j t
  have h2 := schur_derivCross_le hk ts hσ.ne' j t hk_smooth
  have hsq : (σGP * ‖WithLp.toLp 2 (gprDerivWeightVec k ts σGP j t)‖) ^ 2 ≤ κ ^ 2 := by
    calc (σGP * ‖WithLp.toLp 2 (gprDerivWeightVec k ts σGP j t)‖) ^ 2
        = σGP ^ 2 * ‖WithLp.toLp 2 (gprDerivWeightVec k ts σGP j t)‖ ^ 2 := by ring
      _ ≤ κ ^ 2 := (h1.trans h2).trans_eq hκ_sq.symm
  exact (le_div_iff₀ hσ).mpr (by nlinarith [norm_nonneg (WithLp.toLp 2
    (gprDerivWeightVec k ts σGP j t))])

/-! ### Section 4: Explicit SE/RQ constants, local error bound, limit & Stirling asymptotics -/

/-- A priori squared-exponential kernel noise-gain constant
$\kappa_{j, \mathrm{SE}} = \sigma_f \ell^{-j} \sqrt{\frac{(2j)!}{2^j j!}}$. -/
noncomputable def seKernelNoiseConst (σf ℓ : ℝ) (j : ℕ) : ℝ :=
  σf * ℓ ^ (-(j : ℤ)) * Real.sqrt (((2 * j).factorial : ℝ) / ((2 : ℝ) ^ j * (j.factorial : ℝ)))

/-- Unfolding equation for `seKernelNoiseConst`. -/
theorem seKernelNoiseConst_def (σf ℓ : ℝ) (j : ℕ) :
    seKernelNoiseConst σf ℓ j =
      σf * ℓ ^ (-(j : ℤ)) *
        Real.sqrt (((2 * j).factorial : ℝ) / ((2 : ℝ) ^ j * (j.factorial : ℝ))) := by rfl

/-- Evaluation equation for `seKernelNoiseConst`. -/
@[simp, grind =]
theorem seKernelNoiseConst_apply (σf ℓ : ℝ) (j : ℕ) :
    seKernelNoiseConst σf ℓ j =
      σf * ℓ ^ (-(j : ℤ)) *
        Real.sqrt (((2 * j).factorial : ℝ) / ((2 : ℝ) ^ j * (j.factorial : ℝ))) := by rfl

/-- Nonnegativity of `seKernelNoiseConst σf ℓ j` when `0 ≤ σf` and `0 ≤ ℓ`. -/
theorem seKernelNoiseConst_nonneg {σf ℓ : ℝ} (hσ : 0 ≤ σf) (hℓ : 0 ≤ ℓ) (j : ℕ) :
    0 ≤ seKernelNoiseConst σf ℓ j := by
  rw [seKernelNoiseConst_apply]
  exact mul_nonneg (mul_nonneg hσ (zpow_nonneg hℓ _)) (Real.sqrt_nonneg _)

/-- A priori rational-quadratic kernel noise-gain constant
$\kappa_{j, \mathrm{RQ}} = \sigma_f \ell^{-j} \sqrt{\frac{(2j)! (\alpha)_j}{j! (2\alpha)^j}}$. -/
noncomputable def rqKernelNoiseConst (σf α ℓ : ℝ) (j : ℕ) : ℝ :=
  σf * ℓ ^ (-(j : ℤ)) *
    Real.sqrt (((2 * j).factorial : ℝ) * ((ascPochhammer ℝ j).eval α) /
      ((j.factorial : ℝ) * (2 * α) ^ j))

/-- Unfolding equation for `rqKernelNoiseConst`. -/
theorem rqKernelNoiseConst_def (σf α ℓ : ℝ) (j : ℕ) :
    rqKernelNoiseConst σf α ℓ j =
      σf * ℓ ^ (-(j : ℤ)) *
        Real.sqrt (((2 * j).factorial : ℝ) * ((ascPochhammer ℝ j).eval α) /
          ((j.factorial : ℝ) * (2 * α) ^ j)) := by rfl

/-- Evaluation equation for `rqKernelNoiseConst`. -/
@[simp, grind =]
theorem rqKernelNoiseConst_apply (σf α ℓ : ℝ) (j : ℕ) :
    rqKernelNoiseConst σf α ℓ j =
      σf * ℓ ^ (-(j : ℤ)) *
        Real.sqrt (((2 * j).factorial : ℝ) * ((ascPochhammer ℝ j).eval α) /
          ((j.factorial : ℝ) * (2 * α) ^ j)) := by rfl

/-- Nonnegativity of `rqKernelNoiseConst σf α ℓ j` when `0 ≤ σf` and `0 ≤ ℓ`. -/
theorem rqKernelNoiseConst_nonneg {σf ℓ : ℝ} (hσ : 0 ≤ σf) (α : ℝ) (hℓ : 0 ≤ ℓ) (j : ℕ) :
    0 ≤ rqKernelNoiseConst σf α ℓ j := by
  rw [rqKernelNoiseConst_apply]
  exact mul_nonneg (mul_nonneg hσ (zpow_nonneg hℓ _)) (Real.sqrt_nonneg _)

/-- Stationary kernels $k(s, t') = \phi(s - t')$ satisfy
`kernelCrossDerivSq k j t = (-1)^j * iteratedDeriv (2 * j) ϕ 0`. -/
private theorem kernelCrossDerivSq_stationary {k : ℝ → ℝ → ℝ} {ϕ : ℝ → ℝ}
    (hk : ∀ s t', k s t' = ϕ (s - t')) (j : ℕ) (t : ℝ) :
    kernelCrossDerivSq k j t = (-1 : ℝ) ^ j * iteratedDeriv (2 * j) ϕ 0 := by
  have houter : (fun s ↦ iteratedDeriv j (fun t' ↦ k s t') t) =
      fun s ↦ (-1 : ℝ) ^ j * iteratedDeriv j ϕ (s - t) := funext fun s ↦ by
    rw [show (fun t' ↦ k s t') = fun t' ↦ ϕ (s - t') from funext fun t' ↦ hk s t',
      iteratedDeriv_comp_const_sub]; simp
  rw [kernelCrossDerivSq_apply]
  rw [houter, iteratedDeriv_const_mul_field, iteratedDeriv_comp_sub_const]
  simp only [sub_self]
  rw [show iteratedDeriv j (iteratedDeriv j ϕ) 0 = iteratedDeriv (j + j) ϕ 0 by
    simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply], ← two_mul]

/-- Extracting `iteratedDeriv (2 * j) ϕ 0` when `ϕ u = σf ^ 2 * ψ (a * u ^ 2)` and `ψ` admits a
power series expansion `FormalMultilinearSeries.ofScalars ℝ b` at `0`. -/
private theorem iteratedDeriv_even_comp_sq_zero {ψ : ℝ → ℝ} {b : ℕ → ℝ}
    (hψ : HasFPowerSeriesAt ψ (FormalMultilinearSeries.ofScalars ℝ b) 0)
    (σf a : ℝ) (j : ℕ) :
    iteratedDeriv (2 * j) (fun u : ℝ ↦ σf ^ 2 * ψ (a * u ^ 2)) 0 =
      ((2 * j).factorial : ℝ) * (σf ^ 2 * a ^ j * b j) := by
  let c : ℕ → ℝ := fun n ↦ if Even n then σf ^ 2 * a ^ (n / 2) * b (n / 2) else 0
  have hpow : HasFPowerSeriesAt (fun u : ℝ ↦ σf ^ 2 * ψ (a * u ^ 2))
      (FormalMultilinearSeries.ofScalars ℝ c) 0 := by
    rw [hasFPowerSeriesAt_iff] at hψ ⊢
    have hcont : Tendsto (fun u : ℝ ↦ a * u ^ 2) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun u : ℝ ↦ a * u ^ 2) := continuous_const.mul (continuous_id.pow 2)
      simpa using hc.tendsto 0
    filter_upwards [hcont.eventually hψ] with u hu
    simp only [zero_add, smul_eq_mul, FormalMultilinearSeries.coeff_ofScalars] at hu ⊢
    have hmul := hu.const_smul (σf ^ 2)
    have hsum_even : HasSum (fun m : ℕ ↦ (u ^ (2 * m)) * c (2 * m))
        (σf ^ 2 * ψ (a * u ^ 2)) := by
      refine hmul.congr_fun fun m ↦ ?_
      have hev : Even (2 * m) := ⟨m, by ring⟩
      simp only [c, hev, ↓reduceIte, Nat.mul_div_right _ (by norm_num : 0 < 2), smul_eq_mul]
      rw [mul_pow, pow_mul]
      ring
    have hinj : Function.Injective (fun m : ℕ ↦ 2 * m) := fun m₁ m₂ hm ↦ by
      change 2 * m₁ = 2 * m₂ at hm
      omega
    refine (hinj.hasSum_iff ?_).mp hsum_even
    intro n hn
    have hodd : ¬ Even n := by
      rintro ⟨m, rfl⟩
      exact hn ⟨m, by ring⟩
    simp [c, hodd]
  have han : AnalyticAt ℝ (fun u : ℝ ↦ σf ^ 2 * ψ (a * u ^ 2)) 0 := ⟨_, hpow⟩
  have heq := han.hasFPowerSeriesAt.eq_formalMultilinearSeries hpow
  have hc_eq : iteratedDeriv (2 * j) (fun u : ℝ ↦ σf ^ 2 * ψ (a * u ^ 2)) 0 /
      ((2 * j).factorial : ℝ) = c (2 * j) :=
    congrFun ((FormalMultilinearSeries.ofScalars_series_eq_iff ℝ _ c).mp heq) (2 * j)
  have hfact_ne : ((2 * j).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hev : Even (2 * j) := ⟨j, by ring⟩
  rw [div_eq_iff hfact_ne] at hc_eq
  rw [hc_eq]
  simp only [c, hev, ↓reduceIte, Nat.mul_div_right _ (by norm_num : 0 < 2)]
  ring

/-- Exact closed-form evaluation of `kernelCrossDerivSq` for `squaredExpKernel`. -/
theorem kernelCrossDerivSq_squaredExpKernel (σf : ℝ) {ℓ : ℝ} (hℓ : ℓ ≠ 0) (j : ℕ) (t : ℝ) :
    kernelCrossDerivSq (squaredExpKernel (σf ^ 2) ℓ) j t =
      (seKernelNoiseConst σf ℓ j) ^ 2 := by
  let ϕ : ℝ → ℝ := fun u ↦ σf ^ 2 * Real.exp (-(2 * ℓ ^ 2)⁻¹ * u ^ 2)
  have hk_stat : ∀ s t', squaredExpKernel (σf ^ 2) ℓ s t' = ϕ (s - t') := by
    intro s t'
    simp only [ϕ, squaredExpKernel_apply, Real.norm_eq_abs, sq_abs]
    congr 2
    field_simp [hℓ]
  have hexp_fps : HasFPowerSeriesAt Real.exp
      (FormalMultilinearSeries.ofScalars ℝ fun m ↦ (m.factorial : ℝ)⁻¹) 0 := by
    have h := (NormedSpace.exp_hasFPowerSeriesAt_zero (𝕂 := ℝ) (𝔸 := ℝ))
    rw [NormedSpace.expSeries_eq_ofScalars] at h
    simpa only [Real.exp_eq_exp_ℝ] using h
  rw [kernelCrossDerivSq_stationary hk_stat j t,
    iteratedDeriv_even_comp_sq_zero hexp_fps σf (-(2 * ℓ ^ 2)⁻¹) j]
  have hneg : (-1 : ℝ) ^ j * ((-(2 * ℓ ^ 2)⁻¹) ^ j) = (2 * ℓ ^ 2)⁻¹ ^ j := by
    rw [← mul_pow]
    congr 1
    ring
  rw [seKernelNoiseConst_apply, mul_pow, mul_pow,
    Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) (by positivity))]
  have hpow_neg : (-1 : ℝ) ^ j * (-(2 * ℓ ^ 2)⁻¹) ^ j =
      (ℓ ^ (-(j : ℤ))) ^ 2 * ((2 : ℝ) ^ j)⁻¹ := by
    rw [hneg, _root_.zpow_neg, zpow_natCast, mul_inv, mul_pow, mul_comm ((2 : ℝ)⁻¹ ^ j)]
    simp only [inv_pow, ← pow_mul, mul_comm 2 j]
  calc
    (-1 : ℝ) ^ j * (((2 * j).factorial : ℝ) *
        (σf ^ 2 * (-(2 * ℓ ^ 2)⁻¹) ^ j * (j.factorial : ℝ)⁻¹))
        = σf ^ 2 * ((-1 : ℝ) ^ j * (-(2 * ℓ ^ 2)⁻¹) ^ j) *
            ((2 * j).factorial : ℝ) * (j.factorial : ℝ)⁻¹ := by ring
    _ = σf ^ 2 * ((ℓ ^ (-(j : ℤ))) ^ 2 * ((2 : ℝ) ^ j)⁻¹) *
            ((2 * j).factorial : ℝ) * (j.factorial : ℝ)⁻¹ := by rw [hpow_neg]
    _ = σf ^ 2 * (ℓ ^ (-(j : ℤ))) ^ 2 *
            (((2 * j).factorial : ℝ) / ((2 : ℝ) ^ j * (j.factorial : ℝ))) := by
      rw [div_eq_mul_inv, mul_inv]
      ring

/-- Exact closed-form evaluation of `kernelCrossDerivSq` for `rationalQuadKernel`. -/
theorem kernelCrossDerivSq_rationalQuadKernel (σf : ℝ) {α ℓ : ℝ} (hα : 0 < α) (hℓ : ℓ ≠ 0)
    (j : ℕ) (t : ℝ) :
    kernelCrossDerivSq (rationalQuadKernel (σf ^ 2) α ℓ) j t =
      (rqKernelNoiseConst σf α ℓ j) ^ 2 := by
  let ϕ : ℝ → ℝ := fun u ↦ σf ^ 2 * (1 + (2 * α * ℓ ^ 2)⁻¹ * u ^ 2) ^ (-α)
  have hk_stat : ∀ s t', rationalQuadKernel (σf ^ 2) α ℓ s t' = ϕ (s - t') := by
    intro s t'
    simp only [ϕ, rationalQuadKernel_apply, Real.norm_eq_abs, sq_abs]
    congr 2
    field_simp [hα.ne', hℓ]
  have hbin_fps : HasFPowerSeriesAt (fun x : ℝ ↦ (1 + x) ^ (-α))
      (FormalMultilinearSeries.ofScalars ℝ fun m ↦ Ring.choose (-α) m) 0 := by
    have h := (Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := -α)).hasFPowerSeriesAt
    have hser : binomialSeries ℝ (-α) =
        FormalMultilinearSeries.ofScalars ℝ fun m ↦ Ring.choose (-α) m := rfl
    rwa [hser] at h
  rw [kernelCrossDerivSq_stationary hk_stat j t,
    iteratedDeriv_even_comp_sq_zero hbin_fps σf (2 * α * ℓ ^ 2)⁻¹ j]
  have hchoose : Ring.choose (-α) j =
      (-1 : ℝ) ^ j * (j.factorial : ℝ)⁻¹ * (ascPochhammer ℝ j).eval α := by
    rw [Ring.choose_neg, Ring.choose_eq_smul, Polynomial.descPochhammer_smeval_eq_ascPochhammer,
      Polynomial.ascPochhammer_smeval_eq_eval]
    have harg : α + (j : ℝ) - 1 - (j : ℝ) + 1 = α := by ring
    rw [harg, Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow, zpow_natCast, smul_eq_mul]
    ring
  have hpoch_nn : 0 ≤ ((2 * j).factorial : ℝ) * ((ascPochhammer ℝ j).eval α) /
      ((j.factorial : ℝ) * (2 * α) ^ j) :=
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (ascPochhammer_pos j α hα).le) (by positivity)
  rw [rqKernelNoiseConst_apply, mul_pow, mul_pow, Real.sq_sqrt hpoch_nn, hchoose]
  have hpow : (ℓ ^ (-(j : ℤ))) ^ 2 = (ℓ ^ 2)⁻¹ ^ j := by
    rw [_root_.zpow_neg, zpow_natCast, inv_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm 2 j]
  have hneg : (-1 : ℝ) ^ j * (-1 : ℝ) ^ j = 1 := by rw [← mul_pow]; norm_num
  rw [hpow, show (-1 : ℝ) ^ j * (((2 * j).factorial : ℝ) * (σf ^ 2 * (2 * α * ℓ ^ 2)⁻¹ ^ j *
      ((-1 : ℝ) ^ j * (j.factorial : ℝ)⁻¹ * (ascPochhammer ℝ j).eval α))) =
      σf ^ 2 * ((-1 : ℝ) ^ j * (-1 : ℝ) ^ j) * (2 * α * ℓ ^ 2)⁻¹ ^ j *
      (((2 * j).factorial : ℝ) * (ascPochhammer ℝ j).eval α * (j.factorial : ℝ)⁻¹) by ring,
    hneg, mul_one, mul_inv, mul_pow, inv_pow, div_eq_mul_inv, mul_inv]
  ring

/-- Kernel-envelope bound specialized to `squaredExpKernel (σf ^ 2) ℓ`. -/
theorem norm_gprDerivWeightVec_le_squaredExp {n : ℕ} {σf ℓ σGP : ℝ}
    (hσf : 0 ≤ σf) (hℓ : 0 < ℓ) (hσGP : 0 < σGP)
    (ts : Fin n → ℝ) (j : ℕ) (t : ℝ) :
    ‖WithLp.toLp 2 (gprDerivWeightVec (squaredExpKernel (σf ^ 2) ℓ) ts σGP j t)‖ ≤
      seKernelNoiseConst σf ℓ j / σGP := by
  exact norm_gprDerivWeightVec_le_kernel_envelope
    (isCovarianceKernel_squaredExpKernel (sq_nonneg σf) hℓ.ne') ts hσGP j t
    ((contDiff_squaredExpKernel_uncurry (σf ^ 2) ℓ).of_le (WithTop.coe_le_coe.mpr le_top))
    (seKernelNoiseConst_nonneg hσf hℓ.le j)
    (kernelCrossDerivSq_squaredExpKernel σf hℓ.ne' j t).symm

/-- Kernel-envelope bound specialized to `rationalQuadKernel (σf ^ 2) α ℓ`. -/
theorem norm_gprDerivWeightVec_le_rationalQuad {n : ℕ} {σf α ℓ σGP : ℝ}
    (hσf : 0 ≤ σf) (hα : 0 < α) (hℓ : 0 < ℓ) (hσGP : 0 < σGP)
    (ts : Fin n → ℝ) (j : ℕ) (t : ℝ) :
    ‖WithLp.toLp 2 (gprDerivWeightVec (rationalQuadKernel (σf ^ 2) α ℓ) ts σGP j t)‖ ≤
      rqKernelNoiseConst σf α ℓ j / σGP := by
  exact norm_gprDerivWeightVec_le_kernel_envelope
    (isCovarianceKernel_rationalQuadKernel (sq_nonneg σf) hα hℓ.ne') ts hσGP j t
    ((contDiff_rationalQuadKernel_uncurry hα ℓ).of_le (WithTop.coe_le_coe.mpr le_top))
    (rqKernelNoiseConst_nonneg hσf α hℓ.le j)
    (kernelCrossDerivSq_rationalQuadKernel σf hα hℓ.ne' j t).symm

/-- Combined local error bound with a priori kernel-envelope confidence radius: replacing
the realized variances $(\Sigma_d)_{kk} = \sigma_{\epsilon, i}^2 \|\boldsymbol{w}_{j, t}\|_2^2$
by kernel-envelope bounds $(|\sigma_{\epsilon, i}| \kappa_k / \sigma_{\mathrm{GP}, i})^2$
yields an a priori radius `rEnv ≥ rδ` guaranteeing the local existence, uniqueness, and
perturbation bounds whenever `rEnv < ρ`. -/
theorem fixed_design_local_error_bound_kernel_envelope
    {nz q np m : ℕ} [NeZero q] {n : Fin m → ℕ}
    (F : (Fin nz → ℝ) × (Fin q → ℝ) → (Fin nz → ℝ))
    (zStar : Fin nz → ℝ) (d : Fin q → ℝ) (P : Matrix (Fin np) (Fin nz) ℝ)
    (hF : ContDiff ℝ (2 : ℕ∞ω) F) (hroot : F (zStar, d) = 0)
    (hJz : IsUnit (jacobianZ F zStar d)) :
    ∃ (V : Set (Fin nz → ℝ)) (ρ C : ℝ),
      IsOpen V ∧ zStar ∈ V ∧ 0 < ρ ∧ 0 < C ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
        (k : Fin m → ℝ → ℝ → ℝ) (ts : ∀ i, Fin (n i) → ℝ) (σGP σε : Fin m → ℝ)
        (queries : Fin q → Fin m × ℕ × ℝ) (b : Fin q → ℝ) (κ : Fin q → ℝ),
        (∀ i, IsCovarianceKernel (k i)) →
        (∀ i, 0 < σGP i) →
        (∀ idx, ContDiff ℝ ((2 * (queries idx).2.1 : ℕ) : ℕ∞ω)
          (Function.uncurry (k (queries idx).1))) →
        (∀ idx, 0 ≤ κ idx ∧
          κ idx ^ 2 =
            kernelCrossDerivSq (k (queries idx).1) (queries idx).2.1 (queries idx).2.2) →
        ∀ {ε : Ω → EuclideanSpace ℝ (ObsIdx n)},
        HasLaw ε (multivariateGaussian 0 (indepObsCov σε)) μ →
        ∀ {δ : ℝ}, 0 < δ → δ < 1 →
        let W := gprStackedWeightMatrix k ts σGP queries
        let dHat : Ω → Fin q → ℝ := fun om ↦ d + b + W *ᵥ (ε om).ofLp
        let rEnv : ℝ := Finset.univ.sup' Finset.univ_nonempty fun idx : Fin q ↦
          |b idx| + Real.sqrt (2 * (|σε (queries idx).1| *
            (κ idx / σGP (queries idx).1)) ^ 2 * Real.log (2 * (q : ℝ) / δ))
        rEnv < ρ →
        1 - δ ≤ μ.real {om |
          ‖dHat om - d‖ ≤ rEnv ∧
          (∃! zHat, zHat ∈ V ∧ F (zHat, dHat om) = 0) ∧
          ∀ zHat ∈ V, F (zHat, dHat om) = 0 →
            ‖P *ᵥ (zHat - zStar)‖ ≤
              ‖sensitivityMatrix F zStar d P‖ * rEnv + C * rEnv ^ 2} := by
  obtain ⟨V, ρ, C, hV, hzV, hρ, hC, hbound⟩ :=
    fixed_design_local_error_bound F zStar d P hF hroot hJz
  refine ⟨V, ρ, C, hV, hzV, hρ, hC, ?_⟩
  intro Ω _ μ k ts σGP σε queries b κ hk hσGP hksmooth hκ ε hε δ hδ0 hδ1 W dHat rEnv hrEnv
  have : IsProbabilityMeasure μ := hε.isProbabilityMeasure
  have hdiag_le : ∀ idx : Fin q,
      ((W * indepObsCov σε * Wᵀ : Matrix (Fin q) (Fin q) ℝ) idx idx) ≤
        (|σε (queries idx).1| * (κ idx / σGP (queries idx).1)) ^ 2 := by
    intro idx
    rcases hκ idx with ⟨hκ_nn, hκ_sq⟩
    have hdiag := gprDerivCov_indepObsCov_diag_eq_norm_sq k ts σGP σε queries (idx := idx)
      (i := (queries idx).1) (j := (queries idx).2.1) (t := (queries idx).2.2) rfl
    rw [gprDerivCov_apply] at hdiag
    have hw_le := norm_gprDerivWeightVec_le_kernel_envelope (hk (queries idx).1)
      (ts (queries idx).1) (hσGP (queries idx).1) (queries idx).2.1 (queries idx).2.2
      (hksmooth idx) hκ_nn hκ_sq
    rw [hdiag, ← sq_abs (σε (queries idx).1), ← mul_pow]
    gcongr
  have hlog_nn : 0 ≤ Real.log (2 * (q : ℝ) / δ) := Real.log_nonneg (by
    have hq_pos : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast NeZero.pos q
    rw [le_div_iff₀ hδ0]; linarith)
  have hrδ_le : fixedDesignRadius b (W * indepObsCov σε * Wᵀ) δ ≤ rEnv := by
    rw [fixedDesignRadius_def]
    refine Finset.sup'_le _ _ fun idx _ ↦
      le_trans (add_le_add le_rfl (Real.sqrt_le_sqrt
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hdiag_le idx) (by norm_num))
          hlog_nn))) (Finset.le_sup' (fun idx' : Fin q ↦ |b idx'| + Real.sqrt (2 *
            (|σε (queries idx').1| * (κ idx' / σGP (queries idx').1)) ^ 2 *
              Real.log (2 * (q : ℝ) / δ))) (Finset.mem_univ idx))
  refine (hbound μ b W (posSemidef_indepObsCov σε) hε hδ0 hδ1
      (hrδ_le.trans_lt hrEnv)).trans (measureReal_mono fun om ⟨h1, h2, h3⟩ ↦
    ⟨h1.trans hrδ_le, h2, fun zHat hzV hFz ↦ (h3 zHat hzV hFz).trans ?_⟩)
  have hrδ_nn := fixedDesignRadius_nonneg b (W * indepObsCov σε * Wᵀ) δ
  have hS_nn := norm_nonneg (sensitivityMatrix F zStar d P)
  gcongr

private theorem ascPochhammer_eval_div_pow_eq_prod {α : ℝ} (hα : α ≠ 0) (j : ℕ) :
    (ascPochhammer ℝ j).eval α / α ^ j = ∏ r ∈ Finset.range j, (1 + (r : ℝ) / α) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [ascPochhammer_succ_eval, Finset.prod_range_succ, pow_succ, mul_div_mul_comm, ih,
      add_div, div_self hα]

/-- Low-order identity `seKernelNoiseConst σf ℓ 0 = σf`. -/
theorem seKernelNoiseConst_zero (σf ℓ : ℝ) : seKernelNoiseConst σf ℓ 0 = σf := by
  simp [seKernelNoiseConst_apply]

/-- Low-order identity `seKernelNoiseConst σf ℓ 1 = σf * ℓ⁻¹`. -/
theorem seKernelNoiseConst_one (σf ℓ : ℝ) : seKernelNoiseConst σf ℓ 1 = σf * ℓ⁻¹ := by
  simp [seKernelNoiseConst_apply, Nat.factorial_two]

/-- Low-order identity `rqKernelNoiseConst σf α ℓ 0 = σf`. -/
theorem rqKernelNoiseConst_zero (σf α ℓ : ℝ) : rqKernelNoiseConst σf α ℓ 0 = σf := by
  simp [rqKernelNoiseConst_apply]

/-- Low-order identity `rqKernelNoiseConst σf α ℓ 1 = σf * ℓ⁻¹` for `α ≠ 0`. -/
theorem rqKernelNoiseConst_one (σf : ℝ) {α : ℝ} (hα : α ≠ 0) (ℓ : ℝ) :
    rqKernelNoiseConst σf α ℓ 1 = σf * ℓ⁻¹ := by
  have h : (2 : ℝ) * α / (2 * α) = 1 := by field_simp [hα]
  simp [rqKernelNoiseConst_apply, Nat.factorial_two, h]

/-- Comparison `seKernelNoiseConst ≤ rqKernelNoiseConst` for `0 ≤ σf`, `0 < α`, `0 < ℓ`. -/
theorem seKernelNoiseConst_le_rqKernelNoiseConst {σf α ℓ : ℝ}
    (hσ : 0 ≤ σf) (hα : 0 < α) (hℓ : 0 < ℓ) (j : ℕ) :
    seKernelNoiseConst σf ℓ j ≤ rqKernelNoiseConst σf α ℓ j := by
  rw [seKernelNoiseConst_apply, rqKernelNoiseConst_apply]
  refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (mul_nonneg hσ (zpow_nonneg hℓ.le _))
  have hprod_ge : 1 ≤ ∏ r ∈ Finset.range j, (1 + (r : ℝ) / α) :=
    Finset.one_le_prod₀ fun r _ ↦ le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg r) hα.le)
  rw [show ((2 * j).factorial : ℝ) * ((ascPochhammer ℝ j).eval α) /
      ((j.factorial : ℝ) * (2 * α) ^ j) =
      (((2 * j).factorial : ℝ) / ((2 : ℝ) ^ j * (j.factorial : ℝ))) *
        ((ascPochhammer ℝ j).eval α / α ^ j) by rw [mul_pow]; ring,
    ascPochhammer_eval_div_pow_eq_prod hα.ne' j]
  exact le_mul_of_one_le_right (div_nonneg (Nat.cast_nonneg _) (by positivity)) hprod_ge

/-- Strict comparison `seKernelNoiseConst < rqKernelNoiseConst` for derivative order `j ≥ 2`
when `0 < σf`, `0 < α`, and `0 < ℓ`. -/
theorem seKernelNoiseConst_lt_rqKernelNoiseConst {σf α ℓ : ℝ}
    (hσ : 0 < σf) (hα : 0 < α) (hℓ : 0 < ℓ) {j : ℕ} (hj : 2 ≤ j) :
    seKernelNoiseConst σf ℓ j < rqKernelNoiseConst σf α ℓ j := by
  rw [seKernelNoiseConst_apply, rqKernelNoiseConst_apply]
  have hpref : 0 < σf * ℓ ^ (-(j : ℤ)) := mul_pos hσ (zpow_pos hℓ _)
  refine mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt (div_nonneg (Nat.cast_nonneg _)
    (by positivity)) ?_) hpref
  have hprod_gt : 1 < ∏ r ∈ Finset.range j, (1 + (r : ℝ) / α) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_range.mpr (by omega : 1 < j))]
    simpa only [Nat.cast_one] using one_lt_mul_of_lt_of_le (by linarith [one_div_pos.mpr hα])
      (Finset.one_le_prod₀ (s := (Finset.range j).erase 1)
        fun r _ ↦ le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg r) hα.le))
  rw [show ((2 * j).factorial : ℝ) * ((ascPochhammer ℝ j).eval α) /
      ((j.factorial : ℝ) * (2 * α) ^ j) =
      (((2 * j).factorial : ℝ) / ((2 : ℝ) ^ j * (j.factorial : ℝ))) *
        ((ascPochhammer ℝ j).eval α / α ^ j) by rw [mul_pow]; ring,
    ascPochhammer_eval_div_pow_eq_prod hα.ne' j]
  exact lt_mul_of_one_lt_right (by positivity) hprod_gt

/-- Convergence of the rational-quadratic noise-gain constant to the squared-exponential
noise-gain constant as the shape parameter $\alpha \to \infty$. -/
theorem tendsto_rqKernelNoiseConst_atTop (σf ℓ : ℝ) (j : ℕ) :
    Tendsto (fun α : ℝ ↦ rqKernelNoiseConst σf α ℓ j) atTop
      (𝓝 (seKernelNoiseConst σf ℓ j)) := by
  have hev : (fun α : ℝ ↦ rqKernelNoiseConst σf α ℓ j) =ᶠ[atTop] fun α : ℝ ↦
      σf * ℓ ^ (-(j : ℤ)) * Real.sqrt ((((2 * j).factorial : ℝ) /
        ((2 : ℝ) ^ j * (j.factorial : ℝ))) * ∏ r ∈ Finset.range j, (1 + (r : ℝ) / α)) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    rw [rqKernelNoiseConst_apply]; congr 2
    rw [← ascPochhammer_eval_div_pow_eq_prod hα.ne' j, mul_pow]; ring
  refine Tendsto.congr' hev.symm ?_
  have hprod : Tendsto (fun α : ℝ ↦ ∏ r ∈ Finset.range j, (1 + (r : ℝ) / α)) atTop (𝓝 1) := by
    simpa using tendsto_finsetProd (Finset.range j) fun r _ ↦
      (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (r : ℝ))).div_atTop tendsto_id)
  have hrad := (tendsto_const_nhds (x := (((2 * j).factorial : ℝ) /
    ((2 : ℝ) ^ j * (j.factorial : ℝ)))).mul hprod).sqrt
  rw [seKernelNoiseConst_apply]
  simpa only [mul_one] using (tendsto_const_nhds (x := σf * ℓ ^ (-(j : ℤ)))).mul hrad

/-- Stirling asymptotic equivalence for the squared-exponential noise-gain constant
(`0 < σf`, `0 < ℓ`):
$\kappa_{j, \mathrm{SE}} \sim \sigma_f 2^{1/4} (2j / e)^{j/2} \ell^{-j}$ as $j \to \infty$. -/
theorem stirling_seKernelNoiseConst {σf ℓ : ℝ} (hσ : 0 < σf) (hℓ : 0 < ℓ) :
    (fun j : ℕ ↦ seKernelNoiseConst σf ℓ j) ~[atTop]
      fun j : ℕ ↦ σf * (2 : ℝ) ^ (1 / 4 : ℝ) *
        ((2 * (j : ℝ) / Real.exp 1) ^ ((j : ℝ) / 2) * ℓ ^ (-(j : ℤ))) := by
  let g : ℕ → ℝ := fun j ↦ Real.sqrt (2 * (j : ℝ) * Real.pi) * ((j : ℝ) / Real.exp 1) ^ j
  have hg_ne : ∀ᶠ j : ℕ in atTop, g j ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
    exact (mul_pos (Real.sqrt_pos.mpr (by positivity)) (pow_pos (by positivity) j)).ne'
  have hst1 : Tendsto (fun j : ℕ ↦ (j.factorial : ℝ) / g j) atTop (𝓝 1) :=
    (Asymptotics.isEquivalent_iff_tendsto_one hg_ne).mp Stirling.factorial_isEquivalent_stirling
  have hst2 : Tendsto (fun j : ℕ ↦ ((2 * j).factorial : ℝ) / g (2 * j)) atTop (𝓝 1) :=
    hst1.comp (Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun a ha ↦ by omega⟩)
  have hratio : Tendsto (fun j : ℕ ↦
      (((2 * j).factorial : ℝ) / ((2 : ℝ) ^ j * (j.factorial : ℝ))) /
        (Real.sqrt 2 * (2 * (j : ℝ) / Real.exp 1) ^ j)) atTop (𝓝 1) := by
    have hev : (fun j : ℕ ↦
        (((2 * j).factorial : ℝ) / ((2 : ℝ) ^ j * (j.factorial : ℝ))) /
          (Real.sqrt 2 * (2 * (j : ℝ) / Real.exp 1) ^ j)) =ᶠ[atTop]
        fun j : ℕ ↦ (((2 * j).factorial : ℝ) / g (2 * j)) / ((j.factorial : ℝ) / g j) := by
      filter_upwards [eventually_ge_atTop 1] with j hj
      have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
      have hexp_ne : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
      have hsq : Real.sqrt (2 * (2 * (j : ℝ)) * Real.pi) / Real.sqrt (2 * (j : ℝ) * Real.pi) =
          Real.sqrt 2 := by
        rw [← Real.sqrt_div (by positivity)]; congr 1; field_simp [hj_pos.ne']
      have hpow : ((2 * (j : ℝ) / Real.exp 1) ^ (2 * j)) /
          ((2 : ℝ) ^ j * ((j : ℝ) / Real.exp 1) ^ j) = (2 * (j : ℝ) / Real.exp 1) ^ j := by
        rw [Nat.two_mul j, pow_add, div_mul_eq_div_div, mul_div_right_comm]
        have h1 : (2 * (j : ℝ) / Real.exp 1) ^ j / (2 : ℝ) ^ j = ((j : ℝ) / Real.exp 1) ^ j := by
          rw [← div_pow]; congr 1; ring
        rw [h1, mul_div_cancel_left₀ _ (pow_pos (by positivity) j).ne']
      simp only [g, Nat.cast_mul, Nat.cast_ofNat]
      have hfact_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hne1 : Real.sqrt (2 * (j : ℝ) * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hne2 : ((j : ℝ) / Real.exp 1) ^ j ≠ 0 := (pow_pos (by positivity) j).ne'
      have hne3 : Real.sqrt (2 * (2 * (j : ℝ)) * Real.pi) ≠ 0 :=
        (Real.sqrt_pos.mpr (by positivity)).ne'
      have hne4 : (2 * (j : ℝ) / Real.exp 1) ^ (2 * j) ≠ 0 := (pow_pos (by positivity) _).ne'
      rw [← hpow, ← hsq]
      field_simp [hfact_ne, hne1, hne2, hne3, hne4, hexp_ne, hj_pos.ne']
    have hdiv : Tendsto (fun j : ℕ ↦ ((2 * j).factorial : ℝ) / g (2 * j) /
        ((j.factorial : ℝ) / g j)) atTop (𝓝 1) := by
      change Tendsto ((fun j : ℕ ↦ ((2 * j).factorial : ℝ) / g (2 * j)) /
        fun j : ℕ ↦ (j.factorial : ℝ) / g j) atTop (𝓝 1)
      simpa only [div_one] using hst2.div hst1 one_ne_zero
    exact Tendsto.congr' hev.symm hdiv
  have hsqrt : Tendsto (fun j : ℕ ↦
      Real.sqrt (((2 * j).factorial : ℝ) / ((2 : ℝ) ^ j * (j.factorial : ℝ))) /
        Real.sqrt (Real.sqrt 2 * (2 * (j : ℝ) / Real.exp 1) ^ j)) atTop (𝓝 1) := by
    refine Tendsto.congr' (EventuallyEq.symm ?_) (by simpa using hratio.sqrt)
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
    rw [← Real.sqrt_div (div_nonneg (Nat.cast_nonneg _) (by positivity))]
  have htarget_ne : ∀ᶠ j : ℕ in atTop,
      σf * (2 : ℝ) ^ (1 / 4 : ℝ) *
        ((2 * (j : ℝ) / Real.exp 1) ^ ((j : ℝ) / 2) * ℓ ^ (-(j : ℤ))) ≠ 0 := by
    filter_upwards [eventually_ge_atTop 1] with j hj
    have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
    exact (mul_pos (mul_pos hσ (Real.rpow_pos_of_pos zero_lt_two _))
      (mul_pos (Real.rpow_pos_of_pos (by positivity) _) (zpow_pos hℓ _))).ne'
  rw [Asymptotics.isEquivalent_iff_tendsto_one htarget_ne]
  refine Tendsto.congr' (EventuallyEq.symm ?_) hsqrt
  filter_upwards [eventually_ge_atTop 1] with j hj
  have hj_pos : (0 : ℝ) < j := Nat.cast_pos.mpr hj
  have hbase_pos : 0 < 2 * (j : ℝ) / Real.exp 1 := by positivity
  have hsqrt_id : Real.sqrt (Real.sqrt 2 * (2 * (j : ℝ) / Real.exp 1) ^ j) =
      (2 : ℝ) ^ (1 / 4 : ℝ) * (2 * (j : ℝ) / Real.exp 1) ^ ((j : ℝ) / 2) := by
    rw [Real.sqrt_mul (Real.sqrt_nonneg 2), Real.sqrt_eq_rpow, Real.sqrt_eq_rpow,
      Real.sqrt_eq_rpow, ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast_mul hbase_pos.le]
    norm_num [div_eq_mul_inv]
  simp only [Pi.div_apply, seKernelNoiseConst_apply, hsqrt_id]
  field_simp [hσ.ne', (zpow_pos hℓ _).ne']

end Papers.arxiv_2609_30451

end
