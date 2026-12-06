/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeongbin Jo, "Fourier-Diagonalized Natural
   Gradients and Sobolev Mirror Descent", arXiv:2607.01634, https://arxiv.org/abs/2607.01634.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_01634.SpectralNaturalGradient
public import Mathlib.Probability.Distributions.Gaussian.Fernique
public import Mathlib.Probability.Distributions.Gaussian.Multivariate

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Section 4: Shift-Invariant Quadratic Convolution & Gaussian Linear Convolution Model

Formalization of Section 4 ("Numerical Experiments") of Jeongbin Jo, *Fourier-Diagonalized Natural
Gradients and Sobolev Mirror Descent* (`arXiv:2607.01634`), on periodic $N$-point grids
$\mathbb{Z}/N\mathbb{Z}$:

1. **Shift-invariant 1D quadratic convolution objective**:
   $L(u) = \frac{1}{2} \| x * u - y \|_2^2$ on `EuclideanSpace ℝ (ZMod N)`, with exact Fréchet
   gradient $\nabla L(u) = C_x^\top (C_x u - y)$ and Hessian $\nabla^2 L(u) = C_x^\top C_x$, where
   $C_x = \mathrm{Matrix.circulant}\, x$ is diagonalized in the DFT basis with eigenvalues
   $|\widehat{x}_k|^2$.
2. **Gaussian linear convolution statistical model & exact Fisher Information Matrix**:
   for $Z \mid u \sim \mathcal{N}(x * u, \sigma^2 I_N)$ (`ProbabilityTheory.multivariateGaussian`)
   with noise scale $\sigma \neq 0$, `gaussianConvMeasure_eq_withDensity` and
   `log_rnDeriv_gaussianConvMeasure_ae` derive the closed-form log-likelihood `gaussianConvLogLik`
   directly from the Lebesgue Radon–Nikodym derivative of `gaussianConvMeasure x u σ`. Moreover,
   the negative log-likelihood equals $\sigma^{-2} L(u)$ up to an additive constant independent of
   $u$, the score function has zero expectation under $p(\cdot \mid u)$, and the exact Fisher
   Information Matrix
   $$F(u)_{j k} = \mathbb{E}_{Z \sim p(\cdot \mid u)}\!\left[
     \frac{\partial \ell(u; Z)}{\partial u_j} \frac{\partial \ell(u; Z)}{\partial u_k}
   \right] = \sigma^{-2} (C_x^\top C_x)_{j k} = \sigma^{-2} \nabla^2 L(u)_{j k}$$
   is a symmetric circulant matrix diagonalized by the DFT with eigenvalues $\sigma^{-2}
   |\widehat{x}_k|^2$.
3. **Exact NGD vs. SNG & Cooley–Tukey FFT trajectory equivalence ($N = 512$, $N = 2^m$)**:
   dense regularized natural gradient descent on both the Hessian and Fisher geometries agrees
   identically at every step $t \in \mathbb{N}$ with Algorithm 1 (`sngTrajectory`) and, for dyadic
   grids $N = 2^m$ (including $N = 512 = 2^9$), with the $\mathcal{O}(N \log N)$ Cooley–Tukey
   radix-2 FFT implementation `fftSngTrajectory`, together with a non-degenerate strictly positive
   definite circulant kernel witness.

## Main declarations

- `Papers.arxiv_2607_01634.convCLM`,
  `Papers.arxiv_2607_01634.quadraticConvLoss`,
  `Papers.arxiv_2607_01634.quadraticConvGrad`,
  `Papers.arxiv_2607_01634.quadraticConvHessian`,
  `Papers.arxiv_2607_01634.hasFDerivAt_quadraticConvLoss`,
  `Papers.arxiv_2607_01634.hasFDerivAt_quadraticConvGrad`,
  `Papers.arxiv_2607_01634.dft_quadraticConvHessian`:
  periodic convolution operator, quadratic loss, exact Fréchet derivative, Hessian, and DFT
  diagonalization.
- `Papers.arxiv_2607_01634.gaussianConvMeasure`,
  `Papers.arxiv_2607_01634.gaussianConvLogLik`,
  `Papers.arxiv_2607_01634.gaussianConvMeasure_eq_withDensity`,
  `Papers.arxiv_2607_01634.rnDeriv_gaussianConvMeasure`,
  `Papers.arxiv_2607_01634.log_rnDeriv_gaussianConvMeasure_ae`,
  `Papers.arxiv_2607_01634.neg_gaussianConvLogLik_eq`,
  `Papers.arxiv_2607_01634.gaussianConvScore`,
  `Papers.arxiv_2607_01634.hasFDerivAt_gaussianConvLogLik`,
  `Papers.arxiv_2607_01634.integral_gaussianConvScore_eq_zero`,
  `Papers.arxiv_2607_01634.gaussianConvFisher`,
  `Papers.arxiv_2607_01634.gaussianConvFisher_eq_inv_sq_mul_hessian`,
  `Papers.arxiv_2607_01634.dft_gaussianConvFisher`,
  `Papers.arxiv_2607_01634.posDef_gaussianConvFisher_add`:
  Gaussian linear convolution likelihood derived via Radon–Nikodym density, score zero-mean
  identity, exact Fisher Information Matrix $F(u) = \sigma^{-2} \nabla^2 L(u)$, circulant DFT
  eigenvalues, and positive definiteness.
- `Papers.arxiv_2607_01634.exactNGDStep`,
  `Papers.arxiv_2607_01634.exactNGDTrajectory`,
  `Papers.arxiv_2607_01634.exactNGDTrajectory_eq_sngTrajectory`,
  `Papers.arxiv_2607_01634.exactFisherNGDTrajectory_eq_sngTrajectory`,
  `Papers.arxiv_2607_01634.exactNGDTrajectory_eq_sngTrajectory_512`,
  `Papers.arxiv_2607_01634.exactNGDTrajectory_eq_sngTrajectory_two_pow`,
  `Papers.arxiv_2607_01634.exactNGDTrajectory_eq_fftSngTrajectory_two_pow`,
  `Papers.arxiv_2607_01634.exactNGDTrajectory_eq_fftSngTrajectory_512`,
  `Papers.arxiv_2607_01634.exactFisherNGDTrajectory_eq_fftSngTrajectory_two_pow`,
  `Papers.arxiv_2607_01634.quadraticConv_nondegenerate_witness`:
  exact step-by-step trajectory identity between dense NGD, `sngTrajectory`, and Cooley–Tukey
  radix-2 `fftSngTrajectory`, including $N = 512$ and a non-degenerate circulant kernel witness.
-/

public section

noncomputable section

open Complex Matrix MeasureTheory ProbabilityTheory Real WithLp ZMod
open scoped BigOperators ComplexOrder InnerProductSpace Matrix RealInnerProductSpace ZMod

namespace Papers.arxiv_2607_01634

section QuadraticObjective

variable {N : ℕ} [NeZero N]

/-- Periodic circular convolution as a continuous linear operator on `EuclideanSpace ℝ (ZMod N)`:
`u ↦ WithLp.toLp 2 ((Matrix.circulant x).mulVec u.ofLp)`. -/
@[expose, nolint defsWithUnderscore]
def convCLM (x : ZMod N → ℝ) :
    EuclideanSpace ℝ (ZMod N) →L[ℝ] EuclideanSpace ℝ (ZMod N) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ WithLp.toLp 2 ((Matrix.circulant x).mulVec u.ofLp)
      map_add' := fun u v ↦ by
        ext i
        simp [Matrix.mulVec_add]
      map_smul' := fun c u ↦ by
        ext i
        simp [Matrix.mulVec_smul] }

@[simp]
theorem convCLM_apply (x : ZMod N → ℝ) (u : EuclideanSpace ℝ (ZMod N)) :
    convCLM x u = WithLp.toLp 2 ((Matrix.circulant x).mulVec u.ofLp) :=
  rfl

/-- Adjoint inner-product identity for periodic convolution:
`⟪w, convCLM x u⟫_ℝ = ⟪WithLp.toLp 2 ((Matrix.circulant x)ᵀ.mulVec w.ofLp), u⟫_ℝ`. -/
theorem inner_convCLM_eq (x : ZMod N → ℝ) (w u : EuclideanSpace ℝ (ZMod N)) :
    ⟪w, convCLM x u⟫_ℝ =
      ⟪WithLp.toLp 2 ((Matrix.circulant x)ᵀ.mulVec w.ofLp), u⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, convCLM_apply, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Shift-invariant 1D quadratic convolution objective
`L(u) = (1 / 2) * ‖x * u - y‖₂²` on `EuclideanSpace ℝ (ZMod N)`. -/
@[expose, nolint defsWithUnderscore]
def quadraticConvLoss (x : ZMod N → ℝ) (y u : EuclideanSpace ℝ (ZMod N)) : ℝ :=
  (1 / 2 : ℝ) * ‖convCLM x u - y‖ ^ 2

/-- Definitional unfolding of `quadraticConvLoss`. -/
theorem quadraticConvLoss_def (x : ZMod N → ℝ) (y u : EuclideanSpace ℝ (ZMod N)) :
    quadraticConvLoss x y u = (1 / 2 : ℝ) * ‖convCLM x u - y‖ ^ 2 :=
  rfl

/-- Exact Euclidean gradient `∇L(u) = C_xᵀ (C_x u - y)` of `quadraticConvLoss x y`. -/
@[expose, nolint defsWithUnderscore]
def quadraticConvGrad (x y u : ZMod N → ℝ) : ZMod N → ℝ :=
  (Matrix.circulant x)ᵀ.mulVec ((Matrix.circulant x).mulVec u - y)

/-- Definitional unfolding of `quadraticConvGrad`. -/
theorem quadraticConvGrad_def (x y u : ZMod N → ℝ) :
    quadraticConvGrad x y u = (Matrix.circulant x)ᵀ.mulVec ((Matrix.circulant x).mulVec u - y) :=
  rfl

/-- Exact Hessian matrix `∇²L(u) = C_xᵀ C_x` of `quadraticConvLoss x y`. -/
@[expose, nolint defsWithUnderscore]
def quadraticConvHessian (x : ZMod N → ℝ) : Matrix (ZMod N) (ZMod N) ℝ :=
  (Matrix.circulant x)ᵀ * Matrix.circulant x

/-- Definitional unfolding of `quadraticConvHessian`. -/
theorem quadraticConvHessian_def (x : ZMod N → ℝ) :
    quadraticConvHessian x = (Matrix.circulant x)ᵀ * Matrix.circulant x :=
  rfl

/-- Fréchet derivative of `quadraticConvLoss x y` at `u`:
`DL(u)(v) = ⟪WithLp.toLp 2 (quadraticConvGrad x y.ofLp u.ofLp), v⟫_ℝ`. -/
theorem hasFDerivAt_quadraticConvLoss (x : ZMod N → ℝ) (y u : EuclideanSpace ℝ (ZMod N)) :
    HasFDerivAt (quadraticConvLoss x y)
      (innerSL ℝ (WithLp.toLp 2 (quadraticConvGrad x y.ofLp u.ofLp))) u := by
  have hdiff : HasFDerivAt (fun w : EuclideanSpace ℝ (ZMod N) ↦ convCLM x w - y)
      (convCLM x) u :=
    (convCLM x).hasFDerivAt.sub_const y
  have hnorm : (fun w : EuclideanSpace ℝ (ZMod N) ↦ (1 / 2 : ℝ) * ‖convCLM x w - y‖ ^ 2) =
      fun w : EuclideanSpace ℝ (ZMod N) ↦
        (1 / 2 : ℝ) * (innerSL ℝ (convCLM x w - y)) (convCLM x w - y) := by
    ext w
    rw [innerSL_apply_apply, real_inner_self_eq_norm_sq]
  have hbilin := ((innerSL ℝ (E := EuclideanSpace ℝ (ZMod N))).hasFDerivAt_of_bilinear
    hdiff hdiff).const_mul (1 / 2 : ℝ)
  rw [← hnorm] at hbilin
  refine hbilin.congr_fderiv ?_
  ext v
  change (1 / 2 : ℝ) * (⟪convCLM x u - y, convCLM x v⟫_ℝ + ⟪convCLM x v, convCLM x u - y⟫_ℝ) =
    ⟪WithLp.toLp 2 (quadraticConvGrad x y.ofLp u.ofLp), v⟫_ℝ
  have hcomm : ⟪convCLM x v, convCLM x u - y⟫_ℝ = ⟪convCLM x u - y, convCLM x v⟫_ℝ :=
    real_inner_comm _ _
  rw [hcomm, inner_convCLM_eq]
  have hsub : (convCLM x u - y).ofLp = (Matrix.circulant x).mulVec u.ofLp - y.ofLp := rfl
  rw [hsub, ← quadraticConvGrad_def]
  ring

/-- Constant Hessian continuous linear operator `u ↦ WithLp.toLp 2 ((C_xᵀ C_x) *ᵥ u)` on
`EuclideanSpace ℝ (ZMod N)`. -/
@[nolint defsWithUnderscore]
def hessianCLM (x : ZMod N → ℝ) :
    EuclideanSpace ℝ (ZMod N) →L[ℝ] EuclideanSpace ℝ (ZMod N) :=
  LinearMap.toContinuousLinearMap
    ({ toFun := fun v ↦ WithLp.toLp 2 ((quadraticConvHessian x).mulVec v.ofLp)
       map_add' := fun v₁ v₂ ↦ by
         ext i
         simp [Matrix.mulVec_add]
       map_smul' := fun c v ↦ by
         ext i
         simp [Matrix.mulVec_smul] } :
      EuclideanSpace ℝ (ZMod N) →ₗ[ℝ] EuclideanSpace ℝ (ZMod N))

/-- Fréchet derivative of the gradient field `u ↦ ∇L(u)`, showing that the constant Hessian is
`quadraticConvHessian x = C_xᵀ C_x`. -/
theorem hasFDerivAt_quadraticConvGrad (x y : ZMod N → ℝ) (u : EuclideanSpace ℝ (ZMod N)) :
    HasFDerivAt
      (fun w : EuclideanSpace ℝ (ZMod N) ↦ WithLp.toLp 2 (quadraticConvGrad x y w.ofLp))
      (hessianCLM x) u := by
  let b : EuclideanSpace ℝ (ZMod N) := WithLp.toLp 2 ((Matrix.circulant x)ᵀ.mulVec y)
  have hfun : (fun w : EuclideanSpace ℝ (ZMod N) ↦ WithLp.toLp 2 (quadraticConvGrad x y w.ofLp)) =
      fun w : EuclideanSpace ℝ (ZMod N) ↦ hessianCLM x w - b := by
    ext w i
    simp only [hessianCLM, b, quadraticConvGrad_def, quadraticConvHessian_def, PiLp.sub_apply,
      Matrix.mulVec_sub, Pi.sub_apply, Matrix.mulVec_mulVec]
    rfl
  rw [hfun]
  exact (hessianCLM x).hasFDerivAt.sub_const b

/-- Exact DFT diagonalization of the quadratic Hessian `quadraticConvHessian x = C_xᵀ C_x`:
`𝓕 ((∇²L(u)) v) k = ‖𝓕 x k‖² * 𝓕 v k`. -/
theorem dft_quadraticConvHessian (x u : ZMod N → ℝ) (k : ZMod N) :
    𝓕 (fun m : ZMod N ↦ ((quadraticConvHessian x).mulVec u m : ℂ)) k =
      ((‖𝓕 (fun m : ZMod N ↦ (x m : ℂ)) k‖ ^ 2 : ℝ) : ℂ) *
        𝓕 (fun m : ZMod N ↦ (u m : ℂ)) k := by
  set xC : ZMod N → ℂ := fun m ↦ (x m : ℂ)
  set uC : ZMod N → ℂ := fun m ↦ (u m : ℂ)
  have hcoe : (fun m : ZMod N ↦ ((quadraticConvHessian x).mulVec u m : ℂ)) =
      ((Matrix.circulant xC)ᴴ * Matrix.circulant xC).mulVec uC := by
    ext i
    simp only [quadraticConvHessian_def, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.conjTranspose_apply, Matrix.circulant_apply,
      Complex.ofReal_sum, Complex.ofReal_mul, ← starRingEnd_apply, Complex.conj_ofReal, xC, uC]
  rw [hcoe, conjTranspose_circulant_mul_circulant, dft_circulant_mulVec_apply,
    dft_cyclicConv_conjReflect_self]

end QuadraticObjective

section GaussianConvolutionModel

variable {N : ℕ} [NeZero N]

/-- Gaussian linear convolution model $Z \mid u \sim \mathcal{N}(x * u, \sigma^2 I_N)$ on
`EuclideanSpace ℝ (ZMod N)`. -/
@[nolint defsWithUnderscore]
def gaussianConvMeasure (x : ZMod N → ℝ) (u : EuclideanSpace ℝ (ZMod N)) (σ : ℝ) :
    Measure (EuclideanSpace ℝ (ZMod N)) :=
  ProbabilityTheory.multivariateGaussian (convCLM x u)
    ((σ ^ 2) • (1 : Matrix (ZMod N) (ZMod N) ℝ))

instance isGaussian_gaussianConvMeasure (x : ZMod N → ℝ) (u : EuclideanSpace ℝ (ZMod N)) (σ : ℝ) :
    ProbabilityTheory.IsGaussian (gaussianConvMeasure x u σ) :=
  ProbabilityTheory.isGaussian_multivariateGaussian

/-- Log-likelihood $\ell(u; z) = -\frac{N}{2} \log(2\pi\sigma^2) -
\frac{1}{2\sigma^2} \|x * u - z\|_2^2$ of the Gaussian linear convolution model. -/
@[nolint defsWithUnderscore]
def gaussianConvLogLik (x : ZMod N → ℝ) (σ : ℝ) (z u : EuclideanSpace ℝ (ZMod N)) : ℝ :=
  -((N : ℝ) / 2) * Real.log (2 * Real.pi * σ ^ 2) -
    (1 / (2 * σ ^ 2)) * ‖convCLM x u - z‖ ^ 2

/-- Negative log-likelihood equivalence: $-\ell(u; y) = \sigma^{-2} L(u) +
\frac{N}{2} \log(2\pi\sigma^2)$, showing that `quadraticConvLoss x y u` is the negative
log-likelihood up to the positive noise variance $\sigma^2$ and an additive constant independent of
`u`. -/
theorem neg_gaussianConvLogLik_eq (x : ZMod N → ℝ) (σ : ℝ)
    (y u : EuclideanSpace ℝ (ZMod N)) :
    -gaussianConvLogLik x σ y u =
      (σ ^ 2)⁻¹ * quadraticConvLoss x y u + ((N : ℝ) / 2) * Real.log (2 * Real.pi * σ ^ 2) := by
  rw [gaussianConvLogLik, quadraticConvLoss_def]
  ring

section GaussianDensity

open scoped ENNReal MatrixOrder

private lemma lintegral_pi_prod_gaussian :
    ∀ (n : ℕ) (g : Fin n → ℝ → ℝ≥0∞), (∀ i, Measurable (g i)) →
      ∫⁻ x : Fin n → ℝ, (∏ i : Fin n, g i (x i)) ∂volume =
        ∏ i : Fin n, ∫⁻ y : ℝ, g i y ∂volume
  | 0, _, _ => by rw [volume_pi]; simp
  | n + 1, g, hg => by
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
      have hmp := volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
      have hfun : (fun x : Fin (n + 1) → ℝ ↦ ∏ i : Fin (n + 1), g i (x i)) =
          fun x ↦ g 0 (e x).1 * ∏ j : Fin n, g j.succ ((e x).2 j) := by
        ext x
        rw [Fin.prod_univ_succ]
        rfl
      rw [hfun, hmp.lintegral_comp_emb e.measurableEmbedding
        (fun z : ℝ × (Fin n → ℝ) ↦ g 0 z.1 * ∏ j : Fin n, g j.succ (z.2 j))]
      have hm1 : AEMeasurable (g 0) volume := (hg 0).aemeasurable
      have hm2 : AEMeasurable (fun y : Fin n → ℝ ↦ ∏ j : Fin n, g j.succ (y j)) volume :=
        (Finset.measurable_prod Finset.univ fun j _ ↦
          (hg j.succ).comp (measurable_pi_apply j)).aemeasurable
      rw [Measure.volume_eq_prod, lintegral_prod_mul hm1 hm2,
        lintegral_pi_prod_gaussian n (fun j ↦ g j.succ) (fun j ↦ hg j.succ), Fin.prod_univ_succ]

private lemma pi_gaussianReal_eq_withDensity (d : ℕ) :
    (Measure.pi fun _ : Fin d ↦ ProbabilityTheory.gaussianReal 0 1) =
      (volume : Measure (Fin d → ℝ)).withDensity (fun x ↦
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ d *
          Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin d, x i ^ 2))) := by
  refine Measure.pi_eq fun s hs ↦ ?_
  have h1 : ProbabilityTheory.gaussianReal 0 1 =
      (volume : Measure ℝ).withDensity (gaussianPDF 0 1) :=
    gaussianReal_of_var_ne_zero 0 one_ne_zero
  simp_rw [h1]
  have hmeas_pdf : Measurable (gaussianPDF 0 1) := by
    change Measurable fun x : ℝ ↦ ENNReal.ofReal ((√(2 * π * ↑(1 : NNReal)))⁻¹ *
      Real.exp (-(x - 0) ^ 2 / (2 * ↑(1 : NNReal))))
    fun_prop
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hind : (Set.univ.pi s).indicator (fun x : Fin d → ℝ ↦
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ d *
          Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin d, x i ^ 2))) =
      fun x : Fin d → ℝ ↦ ∏ i : Fin d, (s i).indicator (gaussianPDF 0 1) (x i) := by
    ext x
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]
      have hxs : ∀ i : Fin d, x i ∈ s i := fun i ↦ hx i (Set.mem_univ i)
      have hprod : (∏ i : Fin d, (s i).indicator (gaussianPDF 0 1) (x i)) =
          ∏ i : Fin d, ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-x i ^ 2 / 2)) := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [Set.indicator_of_mem (hxs i), gaussianPDF_def, gaussianPDFReal_def]
        simp [NNReal.coe_one]
      rw [hprod]
      have hnn : ∀ i : Fin d, 0 ≤ (√(2 * π))⁻¹ * Real.exp (-x i ^ 2 / 2) := fun i ↦ by positivity
      rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hnn i, Finset.prod_mul_distrib,
        Finset.prod_const, Finset.card_fin, ← Real.exp_sum]
      have hexp : -(1 / 2 : ℝ) * ∑ i : Fin d, x i ^ 2 = ∑ i : Fin d, -x i ^ 2 / 2 := by
        rw [Finset.mul_sum]
        congr 1
        ext i
        ring
      rw [hexp]
    · rw [Set.indicator_of_notMem hx]
      simp only [Set.mem_univ_pi, not_forall] at hx
      obtain ⟨i₀, hi₀⟩ := hx
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)
  have hlhs : ∫⁻ x in Set.univ.pi s,
        ENNReal.ofReal ((Real.sqrt (2 * Real.pi))⁻¹ ^ d *
          Real.exp (-(1 / 2 : ℝ) * ∑ i : Fin d, x i ^ 2)) ∂volume =
      ∫⁻ x : Fin d → ℝ, ∏ i : Fin d, (s i).indicator (gaussianPDF 0 1) (x i) ∂volume := by
    rw [← lintegral_indicator (MeasurableSet.univ_pi hs), hind]
  rw [hlhs, lintegral_pi_prod_gaussian d _ fun i ↦ hmeas_pdf.indicator (hs i)]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i)]

private lemma stdGaussian_eq_withDensity_zmod :
    ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (ZMod N)) =
      (volume : Measure (EuclideanSpace ℝ (ZMod N))).withDensity (fun x ↦
        ENNReal.ofReal (Real.exp (-((N : ℝ) / 2) * Real.log (2 * Real.pi) -
          (1 / 2 : ℝ) * ‖x‖ ^ 2))) := by
  let E := EuclideanSpace ℝ (ZMod N)
  let b := stdOrthonormalBasis ℝ E
  let d := Module.finrank ℝ E
  have hd : d = N := by simp [d, E, finrank_euclideanSpace, ZMod.card]
  let e : (Fin d → ℝ) ≃ᵐ E :=
    (MeasurableEquiv.toLp 2 (Fin d → ℝ)).trans b.repr.symm.toHomeomorph.toMeasurableEquiv
  have he_fun : (fun x : Fin d → ℝ ↦ ∑ i : Fin d, x i • b i) = e := by
    funext x
    change _ = b.repr.symm (WithLp.toLp 2 x)
    apply b.repr.injective
    ext i
    simp [Pi.single_apply]
  have hmp_e : MeasurePreserving e volume volume :=
    (b.measurePreserving_repr_symm).comp (PiLp.volume_preserving_toLp (Fin d))
  have hnorm : ∀ x : Fin d → ℝ, ∑ i : Fin d, x i ^ 2 = ‖e x‖ ^ 2 := by
    intro x
    have hn : ‖e x‖ = ‖WithLp.toLp 2 x‖ := b.repr.symm.norm_map (WithLp.toLp 2 x)
    rw [hn, EuclideanSpace.norm_sq_eq]
    simp
  rw [stdGaussian, he_fun, pi_gaussianReal_eq_withDensity d]
  ext s hs
  rw [Measure.map_apply e.measurable hs, withDensity_apply _ (e.measurable hs),
    withDensity_apply _ hs]
  rw [← hmp_e.setLIntegral_comp_preimage_emb e.measurableEmbedding _ s]
  refine setLIntegral_congr_fun (e.measurable hs) (fun x _ ↦ ?_)
  have hpow : (Real.sqrt (2 * Real.pi))⁻¹ ^ d = (Real.sqrt (2 * Real.pi))⁻¹ ^ N := by rw [hd]
  rw [hnorm x, hpow]
  congr 1
  have hpos : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [← Real.exp_log (by positivity : 0 < (Real.sqrt (2 * Real.pi))⁻¹ ^ N), ← Real.exp_add]
  congr 1
  rw [Real.log_pow, Real.log_inv, Real.log_sqrt hpos.le]
  ring

/-- Lebesgue density theorem for `gaussianConvMeasure`: for every non-degenerate noise scale
`hσ : σ ≠ 0`, `gaussianConvMeasure x u σ` equals `volume.withDensity` with density
`z ↦ ENNReal.ofReal (Real.exp (gaussianConvLogLik x σ z u))`. -/
theorem gaussianConvMeasure_eq_withDensity (x : ZMod N → ℝ) (u : EuclideanSpace ℝ (ZMod N))
    {σ : ℝ} (hσ : σ ≠ 0) :
    gaussianConvMeasure x u σ =
      volume.withDensity (fun z : EuclideanSpace ℝ (ZMod N) ↦
        ENNReal.ofReal (Real.exp (gaussianConvLogLik x σ z u))) := by
  let E := EuclideanSpace ℝ (ZMod N)
  let μ := convCLM x u
  have hS_psd : ((|σ| : ℝ) • (1 : Matrix (ZMod N) (ZMod N) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (abs_nonneg σ)
  have hS_sq : ((|σ| : ℝ) • (1 : Matrix (ZMod N) (ZMod N) ℝ)) ^ 2 =
      (σ ^ 2) • (1 : Matrix (ZMod N) (ZMod N) ℝ) := by
    rw [pow_two, Matrix.smul_mul, Matrix.mul_smul, one_mul, smul_smul, ← sq, sq_abs]
  have hsqrt : CFC.sqrt ((σ ^ 2) • (1 : Matrix (ZMod N) (ZMod N) ℝ)) =
      |σ| • (1 : Matrix (ZMod N) (ZMod N) ℝ) := by
    rw [← hS_sq, CFC.sqrt_sq _ hS_psd.nonneg]
  let uσ : ℝˣ := Units.mk0 |σ| (abs_ne_zero.mpr hσ)
  let T : E ≃ᵐ E :=
    ((Homeomorph.smul uσ).trans (Homeomorph.addLeft μ)).toMeasurableEquiv
  have hT_fun : (fun w : E ↦
        μ + (@Matrix.toEuclideanCLM ℝ (ZMod N) _ _ _
          (CFC.sqrt ((σ ^ 2) • (1 : Matrix (ZMod N) (ZMod N) ℝ)))) w) = T := by
    funext w
    rw [hsqrt, _root_.map_smul, map_one]
    ext i
    rfl
  have hmp_T : Measure.map T volume = ENNReal.ofReal |(|σ| ^ N)⁻¹| • volume := by
    ext s hs
    have hT_comp : (T : E → E) = (fun w ↦ μ + w) ∘ (fun w ↦ |σ| • w) := rfl
    rw [Measure.map_apply T.measurable hs, hT_comp, Set.preimage_comp,
      Measure.addHaar_preimage_smul volume (abs_ne_zero.mpr hσ),
      (measurePreserving_add_left (volume : Measure E) μ).measure_preimage hs.nullMeasurableSet,
      smul_apply, smul_eq_mul]
    congr 3
    simp [E, finrank_euclideanSpace, ZMod.card]
  rw [gaussianConvMeasure, ProbabilityTheory.multivariateGaussian, hT_fun,
    stdGaussian_eq_withDensity_zmod]
  ext s hs
  rw [Measure.map_apply T.measurable hs, withDensity_apply _ (T.measurable hs),
    withDensity_apply _ hs]
  have hcomp : ∫⁻ w in T ⁻¹' s,
        ENNReal.ofReal (Real.exp (-((N : ℝ) / 2) * Real.log (2 * Real.pi) -
          (1 / 2 : ℝ) * ‖w‖ ^ 2)) ∂volume =
      ∫⁻ z in s,
        ENNReal.ofReal (Real.exp (-((N : ℝ) / 2) * Real.log (2 * Real.pi) -
          (1 / 2 : ℝ) * ‖T.symm z‖ ^ 2)) ∂(Measure.map T volume) := by
    rw [setLIntegral_map hs (by fun_prop) T.measurable]
    refine setLIntegral_congr_fun (T.measurable hs) (fun w _ ↦ ?_)
    rw [T.symm_apply_apply]
  rw [hcomp, hmp_T, setLIntegral_smul_measure, smul_eq_mul,
    ← lintegral_const_mul _ (by fun_prop)]
  refine setLIntegral_congr_fun hs (fun z _ ↦ ?_)
  have hTz : T.symm z = |σ|⁻¹ • (z - μ) := by
    change uσ⁻¹ • (-μ + z) = _
    rw [neg_add_eq_sub]
    rfl
  rw [hTz, norm_smul, Real.norm_eq_abs, mul_pow, norm_sub_rev,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ (|σ| ^ N)⁻¹),
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ |σ|⁻¹),
    inv_pow, sq_abs, ← ENNReal.ofReal_mul (by positivity), gaussianConvLogLik]
  congr 1
  rw [← Real.exp_log (by positivity : 0 < (|σ| ^ N)⁻¹), ← Real.exp_add]
  congr 1
  have hpi : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [Real.log_inv, Real.log_pow, Real.log_mul hpi.ne' (pow_ne_zero 2 hσ),
    show Real.log (σ ^ 2) = 2 * Real.log |σ| by rw [← sq_abs σ, Real.log_pow]; simp]
  field_simp [hσ]
  ring

/-- Almost-everywhere Radon–Nikodym derivative of `gaussianConvMeasure x u σ` with respect to
Lebesgue measure on `EuclideanSpace ℝ (ZMod N)`. -/
theorem rnDeriv_gaussianConvMeasure (x : ZMod N → ℝ) (u : EuclideanSpace ℝ (ZMod N))
    {σ : ℝ} (hσ : σ ≠ 0) :
    (gaussianConvMeasure x u σ).rnDeriv volume =ᵐ[volume]
      fun z : EuclideanSpace ℝ (ZMod N) ↦
        ENNReal.ofReal (Real.exp (gaussianConvLogLik x σ z u)) := by
  rw [gaussianConvMeasure_eq_withDensity x u hσ]
  refine Measure.rnDeriv_withDensity volume ?_
  change Measurable fun z : EuclideanSpace ℝ (ZMod N) ↦
    ENNReal.ofReal (Real.exp (-((N : ℝ) / 2) * Real.log (2 * Real.pi * σ ^ 2) -
      (1 / (2 * σ ^ 2)) * ‖convCLM x u - z‖ ^ 2))
  fun_prop

/-- Exact derivation of `gaussianConvLogLik` as the almost-everywhere logarithm of the Lebesgue
Radon–Nikodym density `∂(gaussianConvMeasure x u σ) / ∂volume`. -/
theorem log_rnDeriv_gaussianConvMeasure_ae (x : ZMod N → ℝ) (u : EuclideanSpace ℝ (ZMod N))
    {σ : ℝ} (hσ : σ ≠ 0) :
    (fun z : EuclideanSpace ℝ (ZMod N) ↦
        Real.log ((gaussianConvMeasure x u σ).rnDeriv volume z).toReal) =ᵐ[volume]
      fun z ↦ gaussianConvLogLik x σ z u := by
  filter_upwards [rnDeriv_gaussianConvMeasure x u hσ] with z hz
  rw [hz, ENNReal.toReal_ofReal (Real.exp_pos _).le, Real.log_exp]

end GaussianDensity

/-- Score vector $s(u; z) = \nabla_u \ell(u; z) = \sigma^{-2} C_x^\top (z - C_x u)$ of the Gaussian
linear convolution model. -/
@[nolint defsWithUnderscore]
def gaussianConvScore (x : ZMod N → ℝ) (u : EuclideanSpace ℝ (ZMod N)) (σ : ℝ)
    (z : EuclideanSpace ℝ (ZMod N)) : ZMod N → ℝ :=
  (σ ^ 2)⁻¹ • (Matrix.circulant x)ᵀ.mulVec (z.ofLp - (Matrix.circulant x).mulVec u.ofLp)

/-- Componentwise expansion of `gaussianConvScore`. -/
theorem gaussianConvScore_apply (x : ZMod N → ℝ) (u : EuclideanSpace ℝ (ZMod N)) (σ : ℝ)
    (z : EuclideanSpace ℝ (ZMod N)) (j : ZMod N) :
    gaussianConvScore x u σ z j =
      ∑ i : ZMod N, ((σ ^ 2)⁻¹ * Matrix.circulant x i j) *
        (z i - (Matrix.circulant x).mulVec u.ofLp i) := by
  simp only [gaussianConvScore, Pi.smul_apply, smul_eq_mul, Matrix.mulVec, dotProduct,
    Matrix.transpose_apply, Pi.sub_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

/-- Fréchet derivative of the log-likelihood `u' ↦ gaussianConvLogLik x σ z u'` at `u`, verifying
that `gaussianConvScore x u σ z` is the exact score $\nabla_u \ell(u; z)$. -/
theorem hasFDerivAt_gaussianConvLogLik (x : ZMod N → ℝ) (σ : ℝ)
    (z u : EuclideanSpace ℝ (ZMod N)) :
    HasFDerivAt (fun u' : EuclideanSpace ℝ (ZMod N) ↦ gaussianConvLogLik x σ z u')
      (innerSL ℝ (WithLp.toLp 2 (gaussianConvScore x u σ z))) u := by
  have hfn : (fun u' : EuclideanSpace ℝ (ZMod N) ↦ gaussianConvLogLik x σ z u') =
      fun u' : EuclideanSpace ℝ (ZMod N) ↦
        -((N : ℝ) / 2) * Real.log (2 * Real.pi * σ ^ 2) +
          (-(σ ^ 2)⁻¹) * quadraticConvLoss x z u' := by
    ext u'
    rw [gaussianConvLogLik, quadraticConvLoss_def]
    ring
  rw [hfn]
  have hderiv := ((hasFDerivAt_quadraticConvLoss x z u).const_mul (-(σ ^ 2)⁻¹)).const_add
    (-((N : ℝ) / 2) * Real.log (2 * Real.pi * σ ^ 2))
  refine hderiv.congr_fderiv ?_
  ext v
  have hscore : WithLp.toLp 2 (gaussianConvScore x u σ z) =
      (-(σ ^ 2)⁻¹) • WithLp.toLp 2 (quadraticConvGrad x z.ofLp u.ofLp) := by
    ext j
    simp only [gaussianConvScore, quadraticConvGrad_def, PiLp.smul_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.mulVec, dotProduct, Pi.sub_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hscore]
  simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, real_inner_smul_left,
    smul_eq_mul]

private lemma memLp_eval_gaussianConvMeasure (x : ZMod N → ℝ) (u : EuclideanSpace ℝ (ZMod N))
    (σ : ℝ) (i : ZMod N) :
    MemLp (fun z : EuclideanSpace ℝ (ZMod N) ↦ z i) 2 (gaussianConvMeasure x u σ) := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (ZMod N)) :=
    innerSL ℝ (EuclideanSpace.basisFun (ZMod N) ℝ i)
  have hL : (L : EuclideanSpace ℝ (ZMod N) → ℝ) = fun z ↦ z i := by
    ext z
    simp [L, PiLp.inner_apply]
  rw [← hL]
  exact ProbabilityTheory.IsGaussian.memLp_dual (gaussianConvMeasure x u σ) L 2 (by simp)

private lemma integral_eval_gaussianConvMeasure (x : ZMod N → ℝ) (u : EuclideanSpace ℝ (ZMod N))
    (σ : ℝ) (i : ZMod N) :
    ∫ z : EuclideanSpace ℝ (ZMod N), z i ∂(gaussianConvMeasure x u σ) =
      (Matrix.circulant x).mulVec u.ofLp i := by
  let L : StrongDual ℝ (EuclideanSpace ℝ (ZMod N)) :=
    innerSL ℝ (EuclideanSpace.basisFun (ZMod N) ℝ i)
  have h := ProbabilityTheory.IsGaussian.integral_dual (μ := gaussianConvMeasure x u σ) L
  have hL : ∀ z : EuclideanSpace ℝ (ZMod N), L z = z i := fun z ↦ by
    simp [L, PiLp.inner_apply]
  simp_rw [hL, gaussianConvMeasure, ProbabilityTheory.integral_id_multivariateGaussian,
    convCLM_apply] at h
  exact h

/-- Zero-expectation identity for the score function under $Z \sim p(\cdot \mid u)$:
$\mathbb{E}_{Z \sim p(\cdot \mid u)}[\nabla_u \ell(u; Z)_j] = 0$. -/
theorem integral_gaussianConvScore_eq_zero (x : ZMod N → ℝ) (u : EuclideanSpace ℝ (ZMod N))
    (σ : ℝ) (j : ZMod N) :
    ∫ z : EuclideanSpace ℝ (ZMod N), gaussianConvScore x u σ z j ∂(gaussianConvMeasure x u σ) =
      0 := by
  simp_rw [gaussianConvScore_apply]
  have hint : ∀ i ∈ (Finset.univ : Finset (ZMod N)),
      Integrable (fun z : EuclideanSpace ℝ (ZMod N) ↦
        ((σ ^ 2)⁻¹ * Matrix.circulant x i j) * (z i - (Matrix.circulant x).mulVec u.ofLp i))
        (gaussianConvMeasure x u σ) := fun i _ ↦
    ((memLp_eval_gaussianConvMeasure x u σ i).integrable one_le_two).sub
      (integrable_const _) |>.const_mul _
  rw [MeasureTheory.integral_finsetSum _ hint]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.integral_sub ((memLp_eval_gaussianConvMeasure x u σ i).integrable one_le_two)
      (integrable_const _),
    integral_eval_gaussianConvMeasure, MeasureTheory.integral_const, probReal_univ, smul_eq_mul,
    one_mul, sub_self, mul_zero]

/-- Exact **Fisher Information Matrix** $F(u)$ of the Gaussian linear convolution model:
$F(u)_{j k} = \mathbb{E}_{Z \sim p(\cdot \mid u)}[\partial_{u_j} \ell(u; Z) \,
\partial_{u_k} \ell(u; Z)]$. -/
@[nolint defsWithUnderscore]
def gaussianConvFisher (x : ZMod N → ℝ) (u : EuclideanSpace ℝ (ZMod N)) (σ : ℝ) :
    Matrix (ZMod N) (ZMod N) ℝ :=
  Matrix.of fun j k ↦
    ∫ z : EuclideanSpace ℝ (ZMod N),
      gaussianConvScore x u σ z j * gaussianConvScore x u σ z k ∂(gaussianConvMeasure x u σ)

/-- Exact identity between the Fisher Information Matrix and the scaled quadratic Hessian:
for `hσ : σ ≠ 0`, `gaussianConvFisher x u σ = (σ ^ 2)⁻¹ • quadraticConvHessian x`
($F(u) = \sigma^{-2} C_x^\top C_x = \sigma^{-2} \nabla^2 L(u)$). -/
theorem gaussianConvFisher_eq_inv_sq_mul_hessian (x : ZMod N → ℝ) (u : EuclideanSpace ℝ (ZMod N))
    {σ : ℝ} (hσ : σ ≠ 0) :
    gaussianConvFisher x u σ = (σ ^ 2)⁻¹ • quadraticConvHessian x := by
  let P := gaussianConvMeasure x u σ
  let μ₀ := (Matrix.circulant x).mulVec u.ofLp
  have hS : ((σ ^ 2) • (1 : Matrix (ZMod N) (ZMod N) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  ext j k
  change ∫ z : EuclideanSpace ℝ (ZMod N),
      gaussianConvScore x u σ z j * gaussianConvScore x u σ z k ∂P =
    ((σ ^ 2)⁻¹ • quadraticConvHessian x) j k
  have hcov_eq :
      ∫ z : EuclideanSpace ℝ (ZMod N),
          gaussianConvScore x u σ z j * gaussianConvScore x u σ z k ∂P =
        cov[fun z ↦ gaussianConvScore x u σ z j, fun z ↦ gaussianConvScore x u σ z k; P] := by
    dsimp only [P]
    simp only [ProbabilityTheory.covariance, integral_gaussianConvScore_eq_zero, sub_zero]
  rw [hcov_eq]
  simp_rw [gaussianConvScore_apply]
  let X : ZMod N → ZMod N → EuclideanSpace ℝ (ZMod N) → ℝ :=
    fun idx i z ↦ ((σ ^ 2)⁻¹ * Matrix.circulant x i idx) * (z i - μ₀ i)
  have hMem : ∀ idx i : ZMod N, MemLp (X idx i) 2 P := fun idx i ↦
    ((memLp_eval_gaussianConvMeasure x u σ i).sub (memLp_const (μ₀ i))).const_mul _
  rw [ProbabilityTheory.covariance_fun_sum_fun_sum (hMem j) (hMem k)]
  have hterm : ∀ a b : ZMod N,
      cov[X j a, X k b; P] =
        ((σ ^ 2)⁻¹ * Matrix.circulant x a j) * ((σ ^ 2)⁻¹ * Matrix.circulant x b k) *
          (((σ ^ 2) • (1 : Matrix (ZMod N) (ZMod N) ℝ)) a b) := by
    intro a b
    simp only [X, μ₀]
    rw [ProbabilityTheory.covariance_const_mul_left, ProbabilityTheory.covariance_const_mul_right,
      ProbabilityTheory.covariance_sub_const_left
        ((memLp_eval_gaussianConvMeasure x u σ a).integrable one_le_two),
      ProbabilityTheory.covariance_sub_const_right
        ((memLp_eval_gaussianConvMeasure x u σ b).integrable one_le_two)]
    dsimp only [P, gaussianConvMeasure]
    rw [ProbabilityTheory.covariance_eval_multivariateGaussian hS a b]
    ring
  simp_rw [hterm]
  have hdiag : ∀ a : ZMod N,
      (∑ b : ZMod N,
        ((σ ^ 2)⁻¹ * Matrix.circulant x a j) * ((σ ^ 2)⁻¹ * Matrix.circulant x b k) *
          (((σ ^ 2) • (1 : Matrix (ZMod N) (ZMod N) ℝ)) a b)) =
        (σ ^ 2)⁻¹ * (Matrix.circulant x a j * Matrix.circulant x a k) := by
    intro a
    rw [Finset.sum_eq_single a]
    · simp only [Matrix.smul_apply, Matrix.one_apply, ↓reduceIte, smul_eq_mul]
      field_simp [hσ]
    · intro b _ hba
      have hab : a ≠ b := hba.symm
      simp [hab]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  simp_rw [hdiag, ← Finset.mul_sum]
  simp [quadraticConvHessian_def, Matrix.mul_apply, Matrix.transpose_apply]

/-- Exact DFT diagonalization of the Fisher Information Matrix `gaussianConvFisher x u σ`:
`𝓕 (F(u) v) k = (σ⁻² * ‖𝓕 x k‖²) * 𝓕 v k`. -/
theorem dft_gaussianConvFisher (x : ZMod N → ℝ) (u : EuclideanSpace ℝ (ZMod N))
    {σ : ℝ} (hσ : σ ≠ 0) (v : ZMod N → ℝ) (k : ZMod N) :
    𝓕 (fun m : ZMod N ↦ ((gaussianConvFisher x u σ).mulVec v m : ℂ)) k =
      (((σ ^ 2)⁻¹ * ‖𝓕 (fun m : ZMod N ↦ (x m : ℂ)) k‖ ^ 2 : ℝ) : ℂ) *
        𝓕 (fun m : ZMod N ↦ (v m : ℂ)) k := by
  rw [gaussianConvFisher_eq_inv_sq_mul_hessian x u hσ]
  have hmul : (((σ ^ 2)⁻¹ • quadraticConvHessian x).mulVec v) =
      (σ ^ 2)⁻¹ • (quadraticConvHessian x).mulVec v := by
    ext i
    simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  have hcoe : (fun m : ZMod N ↦ (((σ ^ 2)⁻¹ • (quadraticConvHessian x).mulVec v) m : ℂ)) =
      (((σ ^ 2)⁻¹ : ℝ) : ℂ) •
        (fun m : ZMod N ↦ ((quadraticConvHessian x).mulVec v m : ℂ)) := by
    ext m
    simp [Pi.smul_apply, smul_eq_mul]
  rw [hmul, hcoe, LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul, dft_quadraticConvHessian]
  push_cast
  ring

/-- Strict positive definiteness of the regularized quadratic Hessian
`quadraticConvHessian x + ε • 1` whenever `0 < ε`. -/
theorem posDef_quadraticConvHessian_add (x : ZMod N → ℝ) {ε : ℝ} (hε : 0 < ε) :
    (quadraticConvHessian x + ε • (1 : Matrix (ZMod N) (ZMod N) ℝ)).PosDef :=
  posDef_transpose_circulant_mul_add x fun k ↦ by positivity

/-- Strict positive definiteness of the regularized Fisher Information Matrix
`gaussianConvFisher x u σ + ε • 1` whenever `σ ≠ 0` and `0 < ε`. -/
theorem posDef_gaussianConvFisher_add (x : ZMod N → ℝ) (u : EuclideanSpace ℝ (ZMod N))
    {σ ε : ℝ} (hσ : σ ≠ 0) (hε : 0 < ε) :
    (gaussianConvFisher x u σ + ε • (1 : Matrix (ZMod N) (ZMod N) ℝ)).PosDef := by
  rw [gaussianConvFisher_eq_inv_sq_mul_hessian x u hσ]
  have hσ2 : (0 : ℝ) < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hEq : (σ ^ 2)⁻¹ • quadraticConvHessian x + ε • (1 : Matrix (ZMod N) (ZMod N) ℝ) =
      (σ ^ 2)⁻¹ • (quadraticConvHessian x + (σ ^ 2 * ε) • (1 : Matrix (ZMod N) (ZMod N) ℝ)) := by
    ext i j
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.one_apply, ↓reduceIte, mul_one]
      field_simp [hσ]
    · simp [hij]
  rw [hEq]
  exact (posDef_quadraticConvHessian_add x (mul_pos hσ2 hε)).smul (inv_pos.mpr hσ2)

end GaussianConvolutionModel

section ExactNGDEquivalence

variable {N : ℕ} [NeZero N]

/-- Single iteration of exact dense natural-gradient / Gauss–Newton descent on the periodic
quadratic convolution objective:
`u_{t+1} = u_t - α (C_xᵀ C_x + ε I_N)⁻¹ ∇L(u_t)`. -/
@[expose, nolint defsWithUnderscore]
def exactNGDStep (x y : ZMod N → ℝ) (ε α : ℝ) (u : ZMod N → ℝ) : ZMod N → ℝ :=
  u - α • (quadraticConvHessian x + ε • (1 : Matrix (ZMod N) (ZMod N) ℝ))⁻¹.mulVec
    (quadraticConvGrad x y u)

/-- Full $t$-step dense NGD trajectory for the periodic quadratic convolution objective. -/
@[expose, nolint defsWithUnderscore]
def exactNGDTrajectory (x y : ZMod N → ℝ) (ε α : ℝ) (u₀ : ZMod N → ℝ) : ℕ → (ZMod N → ℝ)
  | 0 => u₀
  | t + 1 => exactNGDStep x y ε α (exactNGDTrajectory x y ε α u₀ t)

@[simp]
theorem exactNGDTrajectory_zero (x y : ZMod N → ℝ) (ε α : ℝ) (u₀ : ZMod N → ℝ) :
    exactNGDTrajectory x y ε α u₀ 0 = u₀ :=
  rfl

@[simp]
theorem exactNGDTrajectory_succ (x y : ZMod N → ℝ) (ε α : ℝ) (u₀ : ZMod N → ℝ) (t : ℕ) :
    exactNGDTrajectory x y ε α u₀ (t + 1) =
      exactNGDStep x y ε α (exactNGDTrajectory x y ε α u₀ t) :=
  rfl

/-- Exact trajectory equivalence between dense NGD (`exactNGDTrajectory`) and DFT-based SNG
(`sngTrajectory`) with circulant power spectrum `lam k = ‖𝓕 x̂ k‖²` across all iterations
`t : ℕ`. -/
theorem exactNGDTrajectory_eq_sngTrajectory (x y : ZMod N → ℝ) {ε : ℝ}
    (hε : ∀ k : ZMod N, (0 : ℝ) < ‖𝓕 (fun j : ZMod N ↦ (x j : ℂ)) k‖ ^ 2 + ε)
    (α : ℝ) (u₀ : ZMod N → ℝ) (t : ℕ) :
    (let lam : ZMod N → ℝ := fun k ↦ ‖𝓕 (fun j : ZMod N ↦ (x j : ℂ)) k‖ ^ 2
    exactNGDTrajectory x y ε α u₀ t =
      sngTrajectory lam ε α (quadraticConvGrad x y) u₀ t) := by
  intro lam
  induction t with
  | zero => rfl
  | succ t ih =>
      rw [exactNGDTrajectory_succ, ih, sngTrajectory_succ, exactNGDStep, quadraticConvHessian_def]
      exact (sngStep_normalCirculant_eq x hε α
        (sngTrajectory lam ε α (quadraticConvGrad x y) u₀ t)
        (quadraticConvGrad x y (sngTrajectory lam ε α (quadraticConvGrad x y) u₀ t))).symm

/-- Exact trajectory equivalence between dense Fisher Information natural gradient descent
(`F(u) = gaussianConvFisher x u σ`, negative log-likelihood gradient
`g(u) = (σ ^ 2)⁻¹ • quadraticConvGrad x y u`) and DFT-based SNG with Fisher spectrum
`lam_F k = σ⁻² * ‖𝓕 x̂ k‖²` across all iterations `t : ℕ`. -/
theorem exactFisherNGDTrajectory_eq_sngTrajectory (x y : ZMod N → ℝ)
    {σ ε : ℝ} (hσ : σ ≠ 0) (hε : 0 < ε) (α : ℝ) (u₀ : ZMod N → ℝ) :
    (let F : Matrix (ZMod N) (ZMod N) ℝ := gaussianConvFisher x (WithLp.toLp 2 u₀) σ
    let nllGrad : (ZMod N → ℝ) → (ZMod N → ℝ) := fun u ↦ (σ ^ 2)⁻¹ • quadraticConvGrad x y u
    let fisherNGD : ℕ → (ZMod N → ℝ) := Nat.rec u₀ fun _ uₜ ↦
      uₜ - α • (F + ε • (1 : Matrix (ZMod N) (ZMod N) ℝ))⁻¹.mulVec (nllGrad uₜ)
    let lamF : ZMod N → ℝ := fun k ↦ (σ ^ 2)⁻¹ * ‖𝓕 (fun j : ZMod N ↦ (x j : ℂ)) k‖ ^ 2
    ∀ t : ℕ, fisherNGD t = sngTrajectory lamF ε α nllGrad u₀ t) := by
  intro F nllGrad fisherNGD lamF t
  have hF : F = gaussianConvFisher x (WithLp.toLp 2 u₀) σ := rfl
  have hσ2 : (0 : ℝ) < σ ^ 2 := sq_pos_of_ne_zero hσ
  have hlam : lamF = fun k : ZMod N ↦ ‖𝓕 (fun j : ZMod N ↦ ((σ⁻¹ • x) j : ℂ)) k‖ ^ 2 := by
    ext k
    have hcoe : (fun j : ZMod N ↦ ((σ⁻¹ • x) j : ℂ)) =
        ((σ⁻¹ : ℝ) : ℂ) • (fun j : ZMod N ↦ (x j : ℂ)) := by
      ext j
      simp [Pi.smul_apply, smul_eq_mul]
    rw [hcoe, LinearEquiv.map_smul, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, mul_pow, sq_abs, inv_pow]
  have hmat : F = (Matrix.circulant (σ⁻¹ • x))ᵀ * Matrix.circulant (σ⁻¹ • x) := by
    rw [hF, gaussianConvFisher_eq_inv_sq_mul_hessian x (WithLp.toLp 2 u₀) hσ,
      quadraticConvHessian_def]
    ext i j
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.circulant_apply,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  have hε' : ∀ k : ZMod N, (0 : ℝ) < ‖𝓕 (fun j : ZMod N ↦ ((σ⁻¹ • x) j : ℂ)) k‖ ^ 2 + ε :=
    fun k ↦ by positivity
  rw [hlam]
  induction t with
  | zero => rfl
  | succ t ih =>
      change fisherNGD t - α • (F + ε • (1 : Matrix (ZMod N) (ZMod N) ℝ))⁻¹.mulVec
          (nllGrad (fisherNGD t)) =
        sngStep (fun k ↦ ‖𝓕 (fun j : ZMod N ↦ ((σ⁻¹ • x) j : ℂ)) k‖ ^ 2) ε α
          (sngTrajectory (fun k ↦ ‖𝓕 (fun j : ZMod N ↦ ((σ⁻¹ • x) j : ℂ)) k‖ ^ 2) ε α nllGrad
            u₀ t)
          (nllGrad (sngTrajectory
            (fun k ↦ ‖𝓕 (fun j : ZMod N ↦ ((σ⁻¹ • x) j : ℂ)) k‖ ^ 2) ε α nllGrad u₀ t))
      rw [ih, hmat]
      exact (sngStep_normalCirculant_eq (σ⁻¹ • x) hε' α _ _).symm

/-- Explicit $N = 512$ instantiation of the dense NGD vs. SNG trajectory identity from Section 4
(`Figure 1, left`). -/
theorem exactNGDTrajectory_eq_sngTrajectory_512 (x y : ZMod 512 → ℝ) {ε : ℝ}
    (hε : 0 < ε) (α : ℝ) (u₀ : ZMod 512 → ℝ) (t : ℕ) :
    (let lam : ZMod 512 → ℝ := fun k ↦ ‖𝓕 (fun j : ZMod 512 ↦ (x j : ℂ)) k‖ ^ 2
    exactNGDTrajectory x y ε α u₀ t =
      sngTrajectory lam ε α (quadraticConvGrad x y) u₀ t) :=
  exactNGDTrajectory_eq_sngTrajectory x y (fun k ↦ by positivity) α u₀ t

/-- Dyadic grid instantiation ($N = 2^m$, covering $128, 256, 512, \dots, 8192$ in Section 4) of
the exact dense NGD vs. SNG trajectory identity. -/
theorem exactNGDTrajectory_eq_sngTrajectory_two_pow (m : ℕ) (x y : ZMod (2 ^ m) → ℝ)
    {ε : ℝ} (hε : 0 < ε) (α : ℝ) (u₀ : ZMod (2 ^ m) → ℝ) (t : ℕ) :
    (let lam : ZMod (2 ^ m) → ℝ := fun k ↦ ‖𝓕 (fun j : ZMod (2 ^ m) ↦ (x j : ℂ)) k‖ ^ 2
    exactNGDTrajectory x y ε α u₀ t =
      sngTrajectory lam ε α (quadraticConvGrad x y) u₀ t) :=
  exactNGDTrajectory_eq_sngTrajectory x y (fun k ↦ by positivity) α u₀ t

/-- Exact trajectory equivalence between dense NGD and the $\mathcal{O}(N \log N)$ Cooley–Tukey
radix-2 FFT implementation `fftSngTrajectory` across dyadic grids $N = 2^m$. -/
theorem exactNGDTrajectory_eq_fftSngTrajectory_two_pow (m : ℕ) (x y : ZMod (2 ^ m) → ℝ)
    {ε : ℝ} (hε : 0 < ε) (α : ℝ) (u₀ : ZMod (2 ^ m) → ℝ) (t : ℕ) :
    (let lam : ZMod (2 ^ m) → ℝ := fun k ↦ ‖𝓕 (fun j : ZMod (2 ^ m) ↦ (x j : ℂ)) k‖ ^ 2
    exactNGDTrajectory x y ε α u₀ t =
      fftSngTrajectory m lam ε α (quadraticConvGrad x y) u₀ t) := by
  intro lam
  rw [exactNGDTrajectory_eq_sngTrajectory_two_pow m x y hε α u₀ t,
    fftSngTrajectory_eq_sngTrajectory]

/-- Explicit $N = 512 = 2^9$ instantiation connecting dense NGD (`exactNGDTrajectory`) to the
Cooley–Tukey radix-2 FFT trajectory (`fftSngTrajectory 9`). -/
theorem exactNGDTrajectory_eq_fftSngTrajectory_512 (x y : ZMod 512 → ℝ)
    {ε : ℝ} (hε : 0 < ε) (α : ℝ) (u₀ : ZMod 512 → ℝ) (t : ℕ) :
    (let lam : ZMod 512 → ℝ := fun k ↦ ‖𝓕 (fun j : ZMod 512 ↦ (x j : ℂ)) k‖ ^ 2
    exactNGDTrajectory x y ε α u₀ t =
      fftSngTrajectory 9 lam ε α (quadraticConvGrad x y) u₀ t) :=
  exactNGDTrajectory_eq_fftSngTrajectory_two_pow 9 x y hε α u₀ t

/-- Exact trajectory equivalence between dense Fisher Information NGD and the
$\mathcal{O}(N \log N)$ Cooley–Tukey radix-2 FFT implementation `fftSngTrajectory` across dyadic
grids $N = 2^m$. -/
theorem exactFisherNGDTrajectory_eq_fftSngTrajectory_two_pow (m : ℕ) (x y : ZMod (2 ^ m) → ℝ)
    {σ ε : ℝ} (hσ : σ ≠ 0) (hε : 0 < ε) (α : ℝ) (u₀ : ZMod (2 ^ m) → ℝ) :
    (let F : Matrix (ZMod (2 ^ m)) (ZMod (2 ^ m)) ℝ := gaussianConvFisher x (WithLp.toLp 2 u₀) σ
    let nllGrad : (ZMod (2 ^ m) → ℝ) → (ZMod (2 ^ m) → ℝ) :=
      fun u ↦ (σ ^ 2)⁻¹ • quadraticConvGrad x y u
    let fisherNGD : ℕ → (ZMod (2 ^ m) → ℝ) := Nat.rec u₀ fun _ uₜ ↦
      uₜ - α • (F + ε • (1 : Matrix (ZMod (2 ^ m)) (ZMod (2 ^ m)) ℝ))⁻¹.mulVec (nllGrad uₜ)
    let lamF : ZMod (2 ^ m) → ℝ :=
      fun k ↦ (σ ^ 2)⁻¹ * ‖𝓕 (fun j : ZMod (2 ^ m) ↦ (x j : ℂ)) k‖ ^ 2
    ∀ t : ℕ, fisherNGD t = fftSngTrajectory m lamF ε α nllGrad u₀ t) := by
  intro F nllGrad fisherNGD lamF t
  exact (exactFisherNGDTrajectory_eq_sngTrajectory x y hσ hε α u₀ t).trans
    (fftSngTrajectory_eq_sngTrajectory m lamF ε α nllGrad u₀ t).symm

/-- Non-degenerate intended-domain witness on `ZMod 512`: constructs a strictly non-diagonal
periodic convolution kernel `x` whose circulant power spectrum satisfies `9 / 4 ≤ ‖𝓕 x k‖²` for
all `k : ZMod 512`, proving that both the unregularized Hessian `C_xᵀ C_x` and Fisher Information
Matrix `F(u) = σ⁻² C_xᵀ C_x` are strictly `PosDef` even at `ε = 0`, and that unregularized exact
NGD and SNG coincide across every step `t : ℕ`. -/
theorem quadraticConv_nondegenerate_witness (y u₀ : ZMod 512 → ℝ) {σ : ℝ} (hσ : σ ≠ 0)
    (α : ℝ) :
    (let x : ZMod 512 → ℝ := fun j ↦ if j = 0 then (2 : ℝ) else if j = 1 then (1 / 2 : ℝ) else 0
    x ≠ 0 ∧ x 0 ≠ x 1 ∧
      (∀ k : ZMod 512, (9 / 4 : ℝ) ≤ ‖𝓕 (fun j : ZMod 512 ↦ (x j : ℂ)) k‖ ^ 2) ∧
      (quadraticConvHessian x).PosDef ∧
      (gaussianConvFisher x (WithLp.toLp 2 u₀) σ).PosDef ∧
      (∀ t : ℕ, exactNGDTrajectory x y 0 α u₀ t =
        sngTrajectory (fun k ↦ ‖𝓕 (fun j : ZMod 512 ↦ (x j : ℂ)) k‖ ^ 2) 0 α
          (quadraticConvGrad x y) u₀ t)) := by
  intro x
  have h01 : (0 : ZMod 512) ≠ 1 := by decide
  have hx0 : x 0 = 2 := by simp [x]
  have hx1 : x 1 = 1 / 2 := by simp [x, h01.symm]
  have hxne : x ≠ 0 := fun h ↦ by
    have h0 := congrFun h 0
    simp [hx0] at h0
  have hx01 : x 0 ≠ x 1 := by
    rw [hx0, hx1]
    norm_num
  have hspec : ∀ k : ZMod 512, (9 / 4 : ℝ) ≤ ‖𝓕 (fun j : ZMod 512 ↦ (x j : ℂ)) k‖ ^ 2 := by
    intro k
    have hdft : 𝓕 (fun j : ZMod 512 ↦ (x j : ℂ)) k =
        (2 : ℂ) + ((1 / 2 : ℝ) : ℂ) * (stdAddChar (-k) : ℂ) := by
      rw [dft_apply]
      have hterm : ∀ j : ZMod 512,
          (stdAddChar (-(j * k)) : ℂ) • (x j : ℂ) =
            (if j = 0 then (2 : ℂ) else 0) +
              (if j = 1 then ((1 / 2 : ℝ) : ℂ) * (stdAddChar (-k) : ℂ) else 0) := by
        intro j
        by_cases hj0 : j = 0
        · subst hj0
          simp [hx0, h01]
        · by_cases hj1 : j = 1
          · subst hj1
            simp [hx1, hj0, smul_eq_mul, mul_comm]
          · have hjx : x j = 0 := by simp [x, hj0, hj1]
            simp [hj0, hj1, hjx]
      simp_rw [hterm, Finset.sum_add_distrib]
      have hsum0 : (∑ j : ZMod 512, if j = 0 then (2 : ℂ) else 0) = 2 := by
        rw [Finset.sum_eq_single 0] <;> simp
      have hsum1 : (∑ j : ZMod 512,
          if j = 1 then ((1 / 2 : ℝ) : ℂ) * (stdAddChar (-k) : ℂ) else 0) =
          ((1 / 2 : ℝ) : ℂ) * (stdAddChar (-k) : ℂ) := by
        rw [Finset.sum_eq_single 1]
        · simp
        · intro b _ hb
          simp [hb]
        · simp
      rw [hsum0, hsum1]
    have hchar : ‖(stdAddChar (-k) : ℂ)‖ = 1 := by
      rw [← ZMod.natCast_zmod_val (-k), ← Int.cast_natCast, stdAddChar_coe]
      have hexp : (2 : ℂ) * Real.pi * Complex.I * ((((-k).val : ℤ)) : ℂ) / ((512 : ℕ) : ℂ) =
          ((2 * Real.pi * (((-k).val : ℤ)) / ((512 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [hexp]
      exact Complex.norm_exp_ofReal_mul_I _
    have hrev : (3 / 2 : ℝ) ≤ ‖(2 : ℂ) + ((1 / 2 : ℝ) : ℂ) * (stdAddChar (-k) : ℂ)‖ := by
      have htri := norm_sub_norm_le (2 : ℂ) (-(((1 / 2 : ℝ) : ℂ) * (stdAddChar (-k) : ℂ)))
      have h2 : ‖(2 : ℂ)‖ = 2 := by norm_num
      have hhalf : ‖-(((1 / 2 : ℝ) : ℂ) * (stdAddChar (-k) : ℂ))‖ = 1 / 2 := by
        rw [norm_neg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hchar,
          mul_one]
      rw [h2, hhalf, sub_neg_eq_add] at htri
      linarith
    rw [hdft]
    have h32 : (9 / 4 : ℝ) = (3 / 2 : ℝ) ^ 2 := by norm_num
    rw [h32]
    exact sq_le_sq' (by linarith) hrev
  have hpos : ∀ k : ZMod 512, (0 : ℝ) < ‖𝓕 (fun j : ZMod 512 ↦ (x j : ℂ)) k‖ ^ 2 + 0 :=
    fun k ↦ by linarith [hspec k]
  have hHess : (quadraticConvHessian x).PosDef := by
    have h := posDef_transpose_circulant_mul_add x hpos
    simpa [quadraticConvHessian_def] using h
  have hFish : (gaussianConvFisher x (WithLp.toLp 2 u₀) σ).PosDef := by
    rw [gaussianConvFisher_eq_inv_sq_mul_hessian x (WithLp.toLp 2 u₀) hσ]
    exact hHess.smul (inv_pos.mpr (sq_pos_of_ne_zero hσ))
  exact ⟨hxne, hx01, hspec, hHess, hFish,
    exactNGDTrajectory_eq_sngTrajectory x y hpos α u₀⟩

end ExactNGDEquivalence

end Papers.arxiv_2607_01634
