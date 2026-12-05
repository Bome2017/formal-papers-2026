module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Wenwen Zhou, Xiaodong Feng, Ling Guo, and Hao Wu, "Latent representation learning based model
correction and uncertainty quantification for PDEs", arXiv:2603.24948 (v1),
https://arxiv.org/abs/2603.24948v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2603_24948/README.md. -/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Integral Neural Operator Decoder and Activation Functions

This module formalizes the integral neural operator decoder architecture, its normalized Gaussian
integral kernel, the shared-latent dual decoder structure for the solution and model-correction
fields, and the smooth activation functions (`mish` and `Real.tanh`) used across the neural
architectures of Zhou, Feng, Guo, and Wu (`arXiv:2603.24948`).

## Main declarations

- **Activation functions**:
  - `Papers.arxiv_2603_24948.softplus`, `Papers.arxiv_2603_24948.mish`,
    `Papers.arxiv_2603_24948.softplus_pos`, `Papers.arxiv_2603_24948.contDiff_softplus`,
    `Papers.arxiv_2603_24948.contDiff_tanh`, `Papers.arxiv_2603_24948.continuous_tanh`,
    `Papers.arxiv_2603_24948.tanh_zero`, `Papers.arxiv_2603_24948.abs_tanh_lt_one`,
    `Papers.arxiv_2603_24948.contDiff_mish`, `Papers.arxiv_2603_24948.continuous_mish`,
    `Papers.arxiv_2603_24948.mish_zero`, `Papers.arxiv_2603_24948.mish_pos_of_pos`.
- **Normalized Gaussian kernel**:
  - `Papers.arxiv_2603_24948.unnormGaussianWeight`,
    `Papers.arxiv_2603_24948.gaussianKernelNormalizer`,
    `Papers.arxiv_2603_24948.normalizedGaussianWeight`,
    `Papers.arxiv_2603_24948.integralKernelMatrix`,
    `Papers.arxiv_2603_24948.unnormGaussianWeight_pos`,
    `Papers.arxiv_2603_24948.unnormGaussianWeight_le_one`,
    `Papers.arxiv_2603_24948.continuous_unnormGaussianWeight`,
    `Papers.arxiv_2603_24948.integrableOn_unnormGaussianWeight`,
    `Papers.arxiv_2603_24948.gaussianKernelNormalizer_pos`,
    `Papers.arxiv_2603_24948.normalizedGaussianWeight_pos`,
    `Papers.arxiv_2603_24948.integral_normalizedGaussianWeight_eq_one`,
    `Papers.arxiv_2603_24948.integral_kernel_const`,
    `Papers.arxiv_2603_24948.norm_integral_kernel_le`.
- **Integral neural operator decoder and dual architecture**:
  - `Papers.arxiv_2603_24948.IntegralOperatorLayer`,
    `Papers.arxiv_2603_24948.IntegralOperatorLayer.apply`,
    `Papers.arxiv_2603_24948.IntegralOperatorLayer.apply_eq_mlp_of_projMatrix_zero`,
    `Papers.arxiv_2603_24948.AffineOutputLayer`,
    `Papers.arxiv_2603_24948.AffineOutputLayer.apply`,
    `Papers.arxiv_2603_24948.IntegralHiddenStack`,
    `Papers.arxiv_2603_24948.IntegralHiddenStack.eval`,
    `Papers.arxiv_2603_24948.IntegralOperatorDecoder`,
    `Papers.arxiv_2603_24948.IntegralOperatorDecoder.eval`,
    `Papers.arxiv_2603_24948.DualOperatorDecoders`, `Papers.arxiv_2603_24948.IsPointwiseStack`,
    `Papers.arxiv_2603_24948.eval_eq_of_eq_at_of_isPointwiseStack`,
    `Papers.arxiv_2603_24948.unitInterval1D`, `Papers.arxiv_2603_24948.concrete1DDecoder`,
    `Papers.arxiv_2603_24948.gaussianKernelNormalizer_unitInterval1D_pos`,
    `Papers.arxiv_2603_24948.integral_normalizedGaussianWeight_unitInterval1D`,
    `Papers.arxiv_2603_24948.eval_concrete1DDecoder_const`.

## Source correspondence

- Solution neural operator decoder and normalized Gaussian kernel:
  `LVM_GP_CM_modified_version.tex`, Eq. `\label{eq:pred_u}`
  (lines 231–260).
- Shared-latent dual integral operator decoder for model correction:
  Remark 3.2, Eq. `\label{eq:IO_s}` (lines 312–328).
- Mish and Tanh activation functions across the ODE, reaction-diffusion, channel flow, and cavity
  flow benchmarks: lines 472, 682, 794, and 902.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory

namespace Papers.arxiv_2603_24948

/-! ### Activation functions -/

/-- The smooth softplus function $\mathrm{softplus}(t) = \log(1 + e^t)$. -/
noncomputable def softplus (t : ℝ) : ℝ :=
  Real.log (1 + Real.exp t)

/-- Unfolding lemma for `softplus`. -/
theorem softplus_def (t : ℝ) : softplus t = Real.log (1 + Real.exp t) := rfl

/-- The Mish activation function $\mathrm{mish}(t) = t \tanh(\mathrm{softplus}(t))$. -/
noncomputable def mish (t : ℝ) : ℝ :=
  t * Real.tanh (softplus t)

/-- Unfolding lemma for `mish`. -/
theorem mish_def (t : ℝ) : mish t = t * Real.tanh (softplus t) := rfl

/-- The softplus function is strictly positive for every real input. -/
theorem softplus_pos (t : ℝ) : 0 < softplus t := by
  rw [softplus_def]
  exact Real.log_pos (by linarith [Real.exp_pos t])

/-- Softplus is smooth (`C^n` for every smoothness order `n : WithTop ℕ∞`). -/
theorem contDiff_softplus {n : WithTop ℕ∞} : ContDiff ℝ n softplus := by
  have h_pos : ∀ t : ℝ, (1 + Real.exp t) ≠ 0 := fun t ↦ by linarith [Real.exp_pos t]
  exact (contDiff_const.add Real.contDiff_exp).log h_pos

/-- Hyperbolic tangent is smooth (`C^n` for every smoothness order `n : WithTop ℕ∞`). -/
theorem contDiff_tanh {n : WithTop ℕ∞} : ContDiff ℝ n Real.tanh := by
  have h_eq : Real.tanh = fun t ↦ Real.sinh t / Real.cosh t :=
    funext Real.tanh_eq_sinh_div_cosh
  rw [h_eq]
  exact Real.contDiff_sinh.div Real.contDiff_cosh fun t ↦ (Real.cosh_pos t).ne'

/-- Hyperbolic tangent is continuous on `ℝ`. -/
theorem continuous_tanh : Continuous Real.tanh :=
  (contDiff_tanh (n := (0 : WithTop ℕ∞))).continuous

/-- Hyperbolic tangent vanishes at zero. -/
theorem tanh_zero : Real.tanh 0 = 0 :=
  Real.tanh_zero

/-- Hyperbolic tangent is strictly bounded between `-1` and `1`. -/
theorem abs_tanh_lt_one (t : ℝ) : |Real.tanh t| < 1 :=
  Real.abs_tanh_lt_one t

/-- The Mish activation function is smooth (`C^n` for every `n : WithTop ℕ∞`). -/
theorem contDiff_mish {n : WithTop ℕ∞} : ContDiff ℝ n mish :=
  contDiff_id.mul (contDiff_tanh.comp contDiff_softplus)

/-- The Mish activation function is continuous on `ℝ`. -/
theorem continuous_mish : Continuous mish :=
  (contDiff_mish (n := (0 : WithTop ℕ∞))).continuous

/-- Mish vanishes at zero. -/
@[simp]
theorem mish_zero : mish 0 = 0 := by
  rw [mish_def, zero_mul]

/-- Mish is strictly positive on strictly positive inputs. -/
theorem mish_pos_of_pos {t : ℝ} (ht : 0 < t) : 0 < mish t := by
  rw [mish_def, Real.tanh_eq_sinh_div_cosh]
  have hsp : 0 < softplus t := softplus_pos t
  have hsinh : 0 < Real.sinh (softplus t) := Real.sinh_pos_iff.mpr hsp
  have hcosh : 0 < Real.cosh (softplus t) := Real.cosh_pos (softplus t)
  exact mul_pos ht (div_pos hsinh hcosh)

/-! ### Normalized Gaussian kernel -/

section GaussianKernel

variable {d mIn mOut : ℕ}

/-- Unnormalized isotropic Gaussian kernel weight $\exp(-\alpha \|x - x'\|^2)$. -/
noncomputable def unnormGaussianWeight (α : ℝ) (x x' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-α * ‖x - x'‖ ^ 2)

/-- Unfolding lemma for `unnormGaussianWeight`. -/
theorem unnormGaussianWeight_def (α : ℝ) (x x' : EuclideanSpace ℝ (Fin d)) :
    unnormGaussianWeight α x x' = Real.exp (-α * ‖x - x'‖ ^ 2) := rfl

/-- Domain normalization integral $\int_\Omega \exp(-\alpha \|x - y\|^2)\,\mathrm{d}y$. -/
noncomputable def gaussianKernelNormalizer (Ω : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ y in Ω, unnormGaussianWeight α x y

/-- Unfolding lemma for `gaussianKernelNormalizer`. -/
theorem gaussianKernelNormalizer_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianKernelNormalizer Ω α x = ∫ y in Ω, unnormGaussianWeight α x y := rfl

/-- Normalized Gaussian kernel weight
$\exp(-\alpha \|x - x'\|^2) / \int_\Omega \exp(-\alpha \|x - y\|^2)\,\mathrm{d}y$. -/
noncomputable def normalizedGaussianWeight (Ω : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) : ℝ :=
  unnormGaussianWeight α x x' / gaussianKernelNormalizer Ω α x

/-- Unfolding lemma for `normalizedGaussianWeight`. -/
theorem normalizedGaussianWeight_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    normalizedGaussianWeight Ω α x x' =
      unnormGaussianWeight α x x' / gaussianKernelNormalizer Ω α x := rfl

/-- Matrix-valued normalized Gaussian integral kernel $k(x, x') = w_\Omega(x, x') V$. -/
noncomputable def integralKernelMatrix (Ω : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    (V : Matrix (Fin mOut) (Fin mIn) ℝ) (x x' : EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin mOut) (Fin mIn) ℝ :=
  normalizedGaussianWeight Ω α x x' • V

/-- Unfolding lemma for `integralKernelMatrix`. -/
theorem integralKernelMatrix_def (Ω : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    (V : Matrix (Fin mOut) (Fin mIn) ℝ) (x x' : EuclideanSpace ℝ (Fin d)) :
    integralKernelMatrix Ω α V x x' = normalizedGaussianWeight Ω α x x' • V := rfl

@[simp]
theorem integralKernelMatrix_zero (Ω : Set (EuclideanSpace ℝ (Fin d))) (α : ℝ)
    (x x' : EuclideanSpace ℝ (Fin d)) :
    integralKernelMatrix Ω α (0 : Matrix (Fin mOut) (Fin mIn) ℝ) x x' = 0 := by
  rw [integralKernelMatrix_def, smul_zero]

/-- The unnormalized Gaussian kernel weight is everywhere strictly positive. -/
theorem unnormGaussianWeight_pos (α : ℝ) (x x' : EuclideanSpace ℝ (Fin d)) :
    0 < unnormGaussianWeight α x x' :=
  Real.exp_pos _

/-- For nonnegative inverse length-scale `α ≥ 0`, the unnormalized Gaussian weight is at most
`1`. -/
theorem unnormGaussianWeight_le_one {α : ℝ} (hα : 0 ≤ α) (x x' : EuclideanSpace ℝ (Fin d)) :
    unnormGaussianWeight α x x' ≤ 1 := by
  rw [unnormGaussianWeight_def]
  have h_nonpos : -α * ‖x - x'‖ ^ 2 ≤ 0 := by
    have hsq : 0 ≤ ‖x - x'‖ ^ 2 := sq_nonneg _
    nlinarith
  exact Real.exp_le_one_iff.mpr h_nonpos

/-- For fixed `α` and `x`, the unnormalized Gaussian weight is continuous in the integration
variable `y`. -/
theorem continuous_unnormGaussianWeight (α : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Continuous (fun y ↦ unnormGaussianWeight α x y) := by
  unfold unnormGaussianWeight
  fun_prop

/-- On any bounded subset `Ω`, the unnormalized Gaussian weight is integrable with respect to
Lebesgue measure when `0 ≤ α`. -/
theorem integrableOn_unnormGaussianWeight {Ω : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    (hα : 0 ≤ α) (hΩ_bdd : Bornology.IsBounded Ω) (x : EuclideanSpace ℝ (Fin d)) :
    IntegrableOn (fun y ↦ unnormGaussianWeight α x y) Ω volume := by
  refine Measure.integrableOn_of_bounded hΩ_bdd.measure_lt_top.ne
    (continuous_unnormGaussianWeight α x).aestronglyMeasurable (M := 1) ?_
  refine Filter.Eventually.of_forall fun y ↦ ?_
  rw [Real.norm_of_nonneg (unnormGaussianWeight_pos α x y).le]
  exact unnormGaussianWeight_le_one hα x y

/-- On a bounded measurable domain `Ω` of positive volume, the Gaussian kernel normalizer is
strictly positive. -/
theorem gaussianKernelNormalizer_pos {Ω : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    (hα : 0 ≤ α) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_meas : MeasurableSet Ω)
    (hΩ_pos : 0 < volume Ω) (x : EuclideanSpace ℝ (Fin d)) :
    0 < gaussianKernelNormalizer Ω α x := by
  rw [gaussianKernelNormalizer_def]
  have h_int : IntegrableOn (fun y ↦ unnormGaussianWeight α x y) Ω volume :=
    integrableOn_unnormGaussianWeight hα hΩ_bdd x
  have h_nonneg : 0 ≤ᵐ[volume.restrict Ω] (fun y ↦ unnormGaussianWeight α x y) :=
    Filter.Eventually.of_forall fun y ↦ (unnormGaussianWeight_pos α x y).le
  rw [integral_pos_iff_support_of_nonneg_ae h_nonneg h_int,
    Measure.restrict_apply' hΩ_meas]
  have h_supp : Function.support (fun y ↦ unnormGaussianWeight α x y) = Set.univ := by
    ext y
    simp only [Function.mem_support, Set.mem_univ, iff_true]
    exact (unnormGaussianWeight_pos α x y).ne'
  rw [h_supp, Set.univ_inter]
  exact hΩ_pos

/-- On a bounded measurable domain `Ω` of positive volume with `0 ≤ α`, the normalized Gaussian
weight is strictly positive everywhere. -/
theorem normalizedGaussianWeight_pos {Ω : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    (hα : 0 ≤ α) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_meas : MeasurableSet Ω)
    (hΩ_pos : 0 < volume Ω) (x x' : EuclideanSpace ℝ (Fin d)) :
    0 < normalizedGaussianWeight Ω α x x' :=
  div_pos (unnormGaussianWeight_pos α x x')
    (gaussianKernelNormalizer_pos hα hΩ_bdd hΩ_meas hΩ_pos x)

/-- The normalized Gaussian kernel integrates to `1` over `Ω` (Markov / partition-of-unity
property). -/
theorem integral_normalizedGaussianWeight_eq_one {Ω : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    (hα : 0 ≤ α) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_meas : MeasurableSet Ω)
    (hΩ_pos : 0 < volume Ω) (x : EuclideanSpace ℝ (Fin d)) :
    ∫ y in Ω, normalizedGaussianWeight Ω α x y = 1 := by
  simp_rw [normalizedGaussianWeight_def]
  rw [integral_div, ← gaussianKernelNormalizer_def]
  exact div_self (gaussianKernelNormalizer_pos hα hΩ_bdd hΩ_meas hΩ_pos x).ne'

/-- Constant-field reproduction: integrating the matrix-valued normalized Gaussian kernel against a
constant field `y ↦ c` recovers `V c` exactly. -/
theorem integral_kernel_const {Ω : Set (EuclideanSpace ℝ (Fin d))} {α : ℝ}
    (hα : 0 ≤ α) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_meas : MeasurableSet Ω)
    (hΩ_pos : 0 < volume Ω) (V : Matrix (Fin mOut) (Fin mIn) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (c : EuclideanSpace ℝ (Fin mIn)) :
    ∫ y in Ω, (integralKernelMatrix Ω α V x y).toEuclideanLin c = V.toEuclideanLin c := by
  have h_eq :
      (fun y ↦ (integralKernelMatrix Ω α V x y).toEuclideanLin c) =
        fun y ↦ normalizedGaussianWeight Ω α x y • V.toEuclideanLin c := by
    ext y j
    simp [integralKernelMatrix_def]
  rw [h_eq, integral_smul_const,
    integral_normalizedGaussianWeight_eq_one hα hΩ_bdd hΩ_meas hΩ_pos x, one_smul]

/-- Operator-norm / convex-averaging bound for the integral kernel operator: if a field `z` is
bounded in Euclidean norm on `Ω` by `B`, then the Euclidean norm of the integral operator output is
bounded by `‖V‖_op * B`. -/
theorem norm_integral_kernel_le {Ω : Set (EuclideanSpace ℝ (Fin d))} {α B : ℝ}
    (hα : 0 ≤ α) (hΩ_bdd : Bornology.IsBounded Ω) (hΩ_meas : MeasurableSet Ω)
    (hΩ_pos : 0 < volume Ω) (V : Matrix (Fin mOut) (Fin mIn) ℝ)
    (x : EuclideanSpace ℝ (Fin d))
    (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin mIn))
    (hz_bdd : ∀ y ∈ Ω, ‖z y‖ ≤ B) :
    ‖∫ y in Ω, (integralKernelMatrix Ω α V x y).toEuclideanLin (z y)‖ ≤
      ‖V.toEuclideanLin.toContinuousLinearMap‖ * B := by
  let T : EuclideanSpace ℝ (Fin mIn) →L[ℝ] EuclideanSpace ℝ (Fin mOut) :=
    V.toEuclideanLin.toContinuousLinearMap
  have h_w_int : IntegrableOn (fun y ↦ normalizedGaussianWeight Ω α x y) Ω volume :=
    (integrableOn_unnormGaussianWeight hα hΩ_bdd x).div_const (gaussianKernelNormalizer Ω α x)
  have h_rhs_int :
      IntegrableOn (fun y ↦ normalizedGaussianWeight Ω α x y * (‖T‖ * B)) Ω volume :=
    h_w_int.mul_const (‖T‖ * B)
  have h_bound_ae :
      ∀ᵐ y ∂(volume.restrict Ω),
        ‖(integralKernelMatrix Ω α V x y).toEuclideanLin (z y)‖ ≤
          normalizedGaussianWeight Ω α x y * (‖T‖ * B) := by
    filter_upwards [ae_restrict_mem hΩ_meas] with y hy
    have hw_pos : 0 < normalizedGaussianWeight Ω α x y :=
      normalizedGaussianWeight_pos hα hΩ_bdd hΩ_meas hΩ_pos x y
    have h_apply :
        (integralKernelMatrix Ω α V x y).toEuclideanLin (z y) =
          normalizedGaussianWeight Ω α x y • T (z y) := by
      simp [integralKernelMatrix_def, T]
    rw [h_apply, norm_smul, Real.norm_of_nonneg hw_pos.le]
    have hT : ‖T (z y)‖ ≤ ‖T‖ * B := by
      calc ‖T (z y)‖ ≤ ‖T‖ * ‖z y‖ := T.le_opNorm (z y)
        _ ≤ ‖T‖ * B := mul_le_mul_of_nonneg_left (hz_bdd y hy) (norm_nonneg T)
    exact mul_le_mul_of_nonneg_left hT hw_pos.le
  calc
    ‖∫ y in Ω, (integralKernelMatrix Ω α V x y).toEuclideanLin (z y)‖
      ≤ ∫ y in Ω, ‖(integralKernelMatrix Ω α V x y).toEuclideanLin (z y)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ y in Ω, normalizedGaussianWeight Ω α x y * (‖T‖ * B) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          h_rhs_int h_bound_ae
    _ = (∫ y in Ω, normalizedGaussianWeight Ω α x y) * (‖T‖ * B) :=
        integral_mul_const _ _
    _ = ‖T‖ * B := by
        rw [integral_normalizedGaussianWeight_eq_one hα hΩ_bdd hΩ_meas hΩ_pos x, one_mul]

end GaussianKernel

/-! ### Deep integral neural operator layers and decoders -/

/-- A single hidden layer of the integral neural operator decoder:
$$z_i(x) = \sigma\!\left(W_i z_{i-1}(x) + b_i + \int_\Omega k_i(x, x') z_{i-1}(x')
\,\mathrm{d}x'\right).$$ -/
@[ext]
structure IntegralOperatorLayer (d mIn mOut : ℕ) where
  /-- Positive inverse length-scale parameter $\alpha_i > 0$ of the Gaussian kernel. -/
  lengthScale : ℝ
  /-- Proof that the inverse length-scale parameter is strictly positive. -/
  lengthScale_pos : 0 < lengthScale
  /-- Learnable kernel projection matrix
  $V_i \in \mathbb{R}^{m_{\mathrm{out}} \times m_{\mathrm{in}}}$. -/
  projMatrix : Matrix (Fin mOut) (Fin mIn) ℝ
  /-- Learnable local linear weight matrix
  $W_i \in \mathbb{R}^{m_{\mathrm{out}} \times m_{\mathrm{in}}}$. -/
  weightMatrix : Matrix (Fin mOut) (Fin mIn) ℝ
  /-- Learnable bias vector $b_i \in \mathbb{R}^{m_{\mathrm{out}}}$. -/
  bias : EuclideanSpace ℝ (Fin mOut)
  /-- Elementwise nonlinear activation function $\sigma : \mathbb{R} \to \mathbb{R}$. -/
  activation : ℝ → ℝ

namespace IntegralOperatorLayer

variable {d mIn mOut : ℕ}

/-- Evaluate an `IntegralOperatorLayer` on a spatial domain `Ω` and input field `z` at point `x`. -/
noncomputable def apply (layer : IntegralOperatorLayer d mIn mOut)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin mIn))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin mOut) :=
  WithLp.toLp 2 fun j ↦
    layer.activation
      ((layer.weightMatrix.toEuclideanLin (z x) + layer.bias +
        ∫ y in Ω, (integralKernelMatrix Ω layer.lengthScale layer.projMatrix x y).toEuclideanLin
          (z y)) j)

/-- Unfolding lemma for `IntegralOperatorLayer.apply`. -/
theorem apply_def (layer : IntegralOperatorLayer d mIn mOut)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin mIn))
    (x : EuclideanSpace ℝ (Fin d)) :
    layer.apply Ω z x =
      WithLp.toLp 2 fun j ↦
        layer.activation
          ((layer.weightMatrix.toEuclideanLin (z x) + layer.bias +
            ∫ y in Ω,
              (integralKernelMatrix Ω layer.lengthScale layer.projMatrix x y).toEuclideanLin
                (z y)) j) := rfl

/-- Coordinatewise evaluation of `IntegralOperatorLayer.apply`. -/
@[simp]
theorem apply_coord (layer : IntegralOperatorLayer d mIn mOut)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin mIn))
    (x : EuclideanSpace ℝ (Fin d)) (j : Fin mOut) :
    layer.apply Ω z x j =
      layer.activation
        ((layer.weightMatrix.toEuclideanLin (z x) + layer.bias +
          ∫ y in Ω, (integralKernelMatrix Ω layer.lengthScale layer.projMatrix x y).toEuclideanLin
            (z y)) j) := rfl

/-- When the kernel projection matrix vanishes (`layer.projMatrix = 0`), the integral operator layer
reduces exactly to a standard pointwise MLP layer $\sigma(W z(x) + b)$. -/
theorem apply_eq_mlp_of_projMatrix_zero (layer : IntegralOperatorLayer d mIn mOut)
    (hV : layer.projMatrix = 0) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin mIn))
    (x : EuclideanSpace ℝ (Fin d)) :
    layer.apply Ω z x =
      WithLp.toLp 2 fun j ↦
        layer.activation ((layer.weightMatrix.toEuclideanLin (z x) + layer.bias) j) := by
  ext j
  rw [apply_coord, hV]
  simp

end IntegralOperatorLayer

/-- Final affine readout layer $z_L(x) = W_L z_{L-1}(x) + b_L$ of a neural operator decoder. -/
@[ext]
structure AffineOutputLayer (mIn mOut : ℕ) where
  /-- Output weight matrix $W_L \in \mathbb{R}^{m_{\mathrm{out}} \times m_{\mathrm{in}}}$. -/
  weightMatrix : Matrix (Fin mOut) (Fin mIn) ℝ
  /-- Output bias vector $b_L \in \mathbb{R}^{m_{\mathrm{out}}}$. -/
  bias : EuclideanSpace ℝ (Fin mOut)

namespace AffineOutputLayer

variable {mIn mOut : ℕ}

/-- Evaluate an `AffineOutputLayer` on a vector `v`. -/
noncomputable def apply (layer : AffineOutputLayer mIn mOut)
    (v : EuclideanSpace ℝ (Fin mIn)) : EuclideanSpace ℝ (Fin mOut) :=
  layer.weightMatrix.toEuclideanLin v + layer.bias

/-- Unfolding lemma for `AffineOutputLayer.apply`. -/
theorem apply_def (layer : AffineOutputLayer mIn mOut) (v : EuclideanSpace ℝ (Fin mIn)) :
    layer.apply v = layer.weightMatrix.toEuclideanLin v + layer.bias := rfl

@[simp]
theorem apply_coord (layer : AffineOutputLayer mIn mOut) (v : EuclideanSpace ℝ (Fin mIn))
    (j : Fin mOut) :
    layer.apply v j = (layer.weightMatrix.toEuclideanLin v + layer.bias) j := rfl

end AffineOutputLayer

/-- A heterogeneous stack of integral neural operator hidden layers mapping width `mIn` to
`mOut`. -/
inductive IntegralHiddenStack (d : ℕ) : ℕ → ℕ → Type
  /-- Empty stack acting as the identity on a field of width `m`. -/
  | nil {m : ℕ} : IntegralHiddenStack d m m
  /-- Prepend a hidden layer from `mIn` to `mMid` before a stack from `mMid` to `mOut`. -/
  | cons {mIn mMid mOut : ℕ} (layer : IntegralOperatorLayer d mIn mMid)
      (rest : IntegralHiddenStack d mMid mOut) : IntegralHiddenStack d mIn mOut

namespace IntegralHiddenStack

/-- Evaluate a stack of integral neural operator hidden layers sequentially on a field `z` over
spatial domain `Ω`. -/
noncomputable def eval {d mIn mOut : ℕ} :
    IntegralHiddenStack d mIn mOut →
      Set (EuclideanSpace ℝ (Fin d)) →
      (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin mIn)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin mOut)
  | .nil, _, z => z
  | .cons layer rest, Ω, z => rest.eval Ω (layer.apply Ω z)

@[simp]
theorem eval_nil {d m : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)) :
    (IntegralHiddenStack.nil : IntegralHiddenStack d m m).eval Ω z = z := rfl

@[simp]
theorem eval_cons {d mIn mMid mOut : ℕ} (layer : IntegralOperatorLayer d mIn mMid)
    (rest : IntegralHiddenStack d mMid mOut) (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin mIn)) :
    (IntegralHiddenStack.cons layer rest).eval Ω z = rest.eval Ω (layer.apply Ω z) := rfl

end IntegralHiddenStack

/-- Complete multi-layer integral neural operator decoder consisting of an `IntegralHiddenStack`
followed by a final `AffineOutputLayer`. -/
@[ext]
structure IntegralOperatorDecoder (d mIn mOut : ℕ) where
  /-- Width of the final hidden representation entering the affine readout layer. -/
  hiddenWidth : ℕ
  /-- Hidden integral neural operator layers. -/
  hidden : IntegralHiddenStack d mIn hiddenWidth
  /-- Final affine output layer. -/
  output : AffineOutputLayer hiddenWidth mOut

namespace IntegralOperatorDecoder

/-- Evaluate an `IntegralOperatorDecoder` on a domain `Ω` and latent field `z` at coordinate `x`. -/
noncomputable def eval {d mIn mOut : ℕ} (dec : IntegralOperatorDecoder d mIn mOut)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin mIn))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin mOut) :=
  dec.output.apply (dec.hidden.eval Ω z x)

/-- Unfolding lemma for `IntegralOperatorDecoder.eval`. -/
theorem eval_def {d mIn mOut : ℕ} (dec : IntegralOperatorDecoder d mIn mOut)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (z : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin mIn))
    (x : EuclideanSpace ℝ (Fin d)) :
    dec.eval Ω z x = dec.output.apply (dec.hidden.eval Ω z x) := rfl

end IntegralOperatorDecoder

/-- Dual integral neural operator decoders generating the solution mean $\mu_u$ and the
model-correction field $\mathcal{S}_\psi$ from the same $M$-dimensional shared latent field
$z_1$. -/
@[ext]
structure DualOperatorDecoders (d M : ℕ) where
  /-- Solution neural operator decoder producing $\mu_u(x, \omega_E) \in \mathbb{R}$. -/
  solDecoder : IntegralOperatorDecoder d M 1
  /-- Model-correction neural operator decoder producing
  $\mathcal{S}_\psi(x, \omega_E) \in \mathbb{R}$. -/
  corrDecoder : IntegralOperatorDecoder d M 1

/-- Predicate stating that every hidden layer in an `IntegralHiddenStack` has zero kernel
projection matrix (`projMatrix = 0`), reducing the stack to a purely pointwise MLP. -/
def IsPointwiseStack {d : ℕ} : ∀ {mIn mOut : ℕ}, IntegralHiddenStack d mIn mOut → Prop
  | _, _, .nil => True
  | _, _, .cons layer rest => layer.projMatrix = 0 ∧ IsPointwiseStack rest

@[simp]
theorem isPointwiseStack_nil {d m : ℕ} :
    IsPointwiseStack (IntegralHiddenStack.nil : IntegralHiddenStack d m m) :=
  trivial

@[simp]
theorem isPointwiseStack_cons {d mIn mMid mOut : ℕ} (layer : IntegralOperatorLayer d mIn mMid)
    (rest : IntegralHiddenStack d mMid mOut) :
    IsPointwiseStack (IntegralHiddenStack.cons layer rest) ↔
      layer.projMatrix = 0 ∧ IsPointwiseStack rest :=
  Iff.rfl

private theorem eval_stack_eq_of_eq_at_of_isPointwiseStack {d mIn mOut : ℕ}
    (stack : IntegralHiddenStack d mIn mOut) (hpw : IsPointwiseStack stack)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (z₁ z₁' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin mIn))
    (x : EuclideanSpace ℝ (Fin d)) (hx : z₁ x = z₁' x) :
    stack.eval Ω z₁ x = stack.eval Ω z₁' x := by
  induction stack with
  | nil => exact hx
  | cons layer rest ih =>
    rcases hpw with ⟨hV, hrest⟩
    refine ih hrest (layer.apply Ω z₁) (layer.apply Ω z₁') ?_
    rw [layer.apply_eq_mlp_of_projMatrix_zero hV Ω z₁ x,
      layer.apply_eq_mlp_of_projMatrix_zero hV Ω z₁' x, hx]

/-- A decoder whose hidden stack is pointwise (`IsPointwiseStack dec.hidden`) depends on the latent
field `z₁` solely through its value `z₁ x` at the evaluation point `x`. -/
theorem eval_eq_of_eq_at_of_isPointwiseStack {d mIn mOut : ℕ}
    (dec : IntegralOperatorDecoder d mIn mOut) (hpw : IsPointwiseStack dec.hidden)
    (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (z₁ z₁' : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin mIn))
    (x : EuclideanSpace ℝ (Fin d)) (hx : z₁ x = z₁' x) :
    dec.eval Ω z₁ x = dec.eval Ω z₁' x := by
  rw [IntegralOperatorDecoder.eval_def, IntegralOperatorDecoder.eval_def,
    eval_stack_eq_of_eq_at_of_isPointwiseStack dec.hidden hpw Ω z₁ z₁' x hx]

/-! ### Concrete non-degenerate instantiation on the 1D unit interval -/

/-- The closed unit interval $[0, 1]$ embedded in `EuclideanSpace ℝ (Fin 1)`. -/
def unitInterval1D : Set (EuclideanSpace ℝ (Fin 1)) :=
  {x | x 0 ∈ Set.Icc (0 : ℝ) 1}

/-- Unfolding lemma for membership in `unitInterval1D`. -/
@[simp]
theorem mem_unitInterval1D {x : EuclideanSpace ℝ (Fin 1)} :
    x ∈ unitInterval1D ↔ x 0 ∈ Set.Icc (0 : ℝ) 1 :=
  Iff.rfl

private theorem isBounded_unitInterval1D : Bornology.IsBounded unitInterval1D := by
  rw [Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin 1))]
  refine ⟨1, fun x hx ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have h0 : x 0 ∈ Set.Icc (0 : ℝ) 1 := hx
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_one, Real.norm_eq_abs,
    Real.sqrt_sq (abs_nonneg _)]
  rw [abs_of_nonneg h0.1]
  exact h0.2

private theorem measurableSet_unitInterval1D : MeasurableSet unitInterval1D :=
  measurableSet_Icc.preimage (EuclideanSpace.proj (0 : Fin 1)).continuous.measurable

private theorem volume_unitInterval1D : volume unitInterval1D = 1 := by
  let e : EuclideanSpace ℝ (Fin 1) ≃ᵐ (Fin 1 → ℝ) :=
    (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm
  have hmp : MeasurePreserving e volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1)
  have hpre : unitInterval1D = e ⁻¹' (Set.univ.pi fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1) := by
    ext x
    simp only [mem_unitInterval1D, Set.mem_preimage, Set.mem_univ_pi, Fin.forall_fin_one]
    rfl
  have hmeas_pi :
      NullMeasurableSet (Set.univ.pi fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1) volume :=
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc).nullMeasurableSet
  rw [hpre, hmp.measure_preimage hmeas_pi, MeasureTheory.volume_pi_pi, Fin.prod_univ_one,
    Real.volume_Icc, sub_zero, ENNReal.ofReal_one]

/-- Concrete 1-hidden-layer integral neural operator decoder on `ℝ¹` with inverse length scale
`α = 1`, non-zero identity projection and weight matrices, and `mish` activation. -/
noncomputable def concrete1DDecoder : IntegralOperatorDecoder 1 1 1 where
  hiddenWidth := 1
  hidden :=
    .cons
      { lengthScale := 1
        lengthScale_pos := zero_lt_one
        projMatrix := 1
        weightMatrix := 1
        bias := 0
        activation := mish }
      .nil
  output :=
    { weightMatrix := 1
      bias := 0 }

/-- The Gaussian kernel normalizer with `α = 1` on `unitInterval1D` is strictly positive for every
spatial query point `x ∈ ℝ¹`. -/
theorem gaussianKernelNormalizer_unitInterval1D_pos (x : EuclideanSpace ℝ (Fin 1)) :
    0 < gaussianKernelNormalizer unitInterval1D 1 x :=
  gaussianKernelNormalizer_pos zero_le_one isBounded_unitInterval1D
    measurableSet_unitInterval1D (by rw [volume_unitInterval1D]; exact zero_lt_one) x

/-- The normalized Gaussian kernel with `α = 1` on `unitInterval1D` integrates to `1` for every
spatial query point `x ∈ ℝ¹`. -/
theorem integral_normalizedGaussianWeight_unitInterval1D (x : EuclideanSpace ℝ (Fin 1)) :
    ∫ y in unitInterval1D, normalizedGaussianWeight unitInterval1D 1 x y = 1 :=
  integral_normalizedGaussianWeight_eq_one zero_le_one isBounded_unitInterval1D
    measurableSet_unitInterval1D (by rw [volume_unitInterval1D]; exact zero_lt_one) x

/-- Evaluating `concrete1DDecoder` on a constant latent field `y ↦ c` over `unitInterval1D` sums the
local linear term `c` and the normalized Gaussian integral term `c`, applying `mish` to `2 • c`. -/
theorem eval_concrete1DDecoder_const (c x : EuclideanSpace ℝ (Fin 1)) :
    concrete1DDecoder.eval unitInterval1D (fun _ ↦ c) x 0 = mish (2 * c 0) := by
  have h_one :
      (1 : Matrix (Fin 1) (Fin 1) ℝ).toEuclideanLin = LinearMap.id := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, Matrix.toLin_one]
  have h_int :
      (∫ y in unitInterval1D,
        (integralKernelMatrix unitInterval1D 1 (1 : Matrix (Fin 1) (Fin 1) ℝ) x y).toEuclideanLin
          c) = c := by
    rw [integral_kernel_const zero_le_one isBounded_unitInterval1D measurableSet_unitInterval1D
      (by rw [volume_unitInterval1D]; exact zero_lt_one), h_one, LinearMap.id_apply]
  simp only [concrete1DDecoder, IntegralOperatorDecoder.eval_def, IntegralHiddenStack.eval_cons,
    IntegralHiddenStack.eval_nil, AffineOutputLayer.apply_coord, h_one, LinearMap.id_apply,
    add_zero, IntegralOperatorLayer.apply_coord, h_int]
  congr 1
  change c 0 + c 0 = 2 * c 0
  ring

end Papers.arxiv_2603_24948
