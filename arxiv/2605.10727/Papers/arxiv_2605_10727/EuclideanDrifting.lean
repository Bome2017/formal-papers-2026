module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Esteban-Casadevall, Jorge
   Carrasco-Pollo, Max Welling, Jan-Willem van de Meent, Erik J. Bekkers, Floor Eijkelboom,
   "Kernel-Gradient Drifting Models", arXiv:2605.10727 (v2), https://arxiv.org/abs/2605.10727.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Analysis.PositiveDefinite.Kernel.MeanEmbedding
public import TauCeti.Geometry.Manifold.Riemannian.Gradient.NormedSpace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule

/-!
# Euclidean Drifting and Kernel-Gradient Drifting

This module formalizes the Euclidean theory of drifting and kernel-gradient drifting models from
*Kernel-Gradient Drifting Models* (`arXiv:2605.10727v2`):

* Original kernel-weighted displacement drifting field `V_{p,q}(x) = V_p^+(x) - V_q^-(x)`,
  transport map `x + η • V_{p,q}(x)`, and stop-gradient loss scaling `η ^ 2 * 𝔼 ‖V_{p,q}(x)‖ ^ 2`.
* Gaussian kernel gradient `∇_x k_τ(x, y) = τ⁻² k_τ(x, y) (y - x)` and the smoothed score
  identity for Gaussian drifting.
* Kernel-gradient drifting field `V^∇_{p,q}(x) = G_p^+(x) - G_q^-(x)`, antisymmetry, self-vanishing
  when `p = q`, agreement with TauCeti's Riemannian gradient on flat inner product spaces, and
  recovery of Gaussian drifting up to `τ ^ 2`.
* Smoothed score-ratio matching `V^∇_{p,q}(x) = ∇_x log p̂_k(x) - ∇_x log q̂_k(x)` via dominated
  convergence under the integral sign.
* Characteristic kernels (connected to `TauCeti.IsUniversalKernel` and
  `Matrix.PosSemidef.kernelMeanEmbedding_inj`), identifiability `V^∇_{p,q} = 0 → p = q`, and an
  explicit counterexample showing that imbalanced weights `2 G_p^+ - 1 G_q^- = 0` fail to
  identify `p = q`.

All results are proved under standard Lean axioms.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped InnerProductSpace Real NNReal Manifold

namespace Papers.arxiv_2605_10727

section DriftingField

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]

/-- The attraction drift field `V_p^+(x)` weighting Euclidean displacements `y - x` by `k(x, y)`
normalized by `∫ y, k(x, y) ∂μ`. -/
def euclideanPositiveDrift (k : E → E → ℝ) (μ : Measure E) (x : E) : E :=
  (∫ y, k x y ∂μ)⁻¹ • ∫ y, k x y • (y - x) ∂μ

theorem euclideanPositiveDrift_def (k : E → E → ℝ) (μ : Measure E) (x : E) :
    euclideanPositiveDrift k μ x = (∫ y, k x y ∂μ)⁻¹ • ∫ y, k x y • (y - x) ∂μ :=
  rfl

/-- The self-repulsion drift field `V_q^-(x)` weighting Euclidean displacements `x' - x` by
`k(x, x')` normalized by `∫ x', k(x, x') ∂ν`. -/
def euclideanNegativeDrift (k : E → E → ℝ) (ν : Measure E) (x : E) : E :=
  (∫ y, k x y ∂ν)⁻¹ • ∫ y, k x y • (y - x) ∂ν

theorem euclideanNegativeDrift_def (k : E → E → ℝ) (ν : Measure E) (x : E) :
    euclideanNegativeDrift k ν x = (∫ y, k x y ∂ν)⁻¹ • ∫ y, k x y • (y - x) ∂ν :=
  rfl

@[simp]
theorem euclideanNegativeDrift_eq_positiveDrift (k : E → E → ℝ) (ν : Measure E) (x : E) :
    euclideanNegativeDrift k ν x = euclideanPositiveDrift k ν x :=
  rfl

/-- The Euclidean drifting discrepancy field `V_{p, q}(x) = V_p^+(x) - V_q^-(x)`. -/
def euclideanDriftField (k : E → E → ℝ) (μ ν : Measure E) (x : E) : E :=
  euclideanPositiveDrift k μ x - euclideanNegativeDrift k ν x

theorem euclideanDriftField_def (k : E → E → ℝ) (μ ν : Measure E) (x : E) :
    euclideanDriftField k μ ν x = euclideanPositiveDrift k μ x - euclideanNegativeDrift k ν x :=
  rfl

/-- Antisymmetry of the Euclidean drifting field: `V_{p, q}(x) = -V_{q, p}(x)`. -/
theorem euclideanDriftField_antisymm (k : E → E → ℝ) (μ ν : Measure E) (x : E) :
    euclideanDriftField k μ ν x = -euclideanDriftField k ν μ x := by
  simp only [euclideanDriftField_def, euclideanNegativeDrift_eq_positiveDrift, neg_sub]

/-- When `μ = ν`, the Euclidean drifting field vanishes identically. -/
@[simp]
theorem euclideanDriftField_self (k : E → E → ℝ) {μ ν : Measure E} (h : μ = ν) (x : E) :
    euclideanDriftField k μ ν x = 0 := by
  subst h
  simp [euclideanDriftField_def]

/-- The drifted sample transport map `x ↦ x + η • V_{p, q}(x)`. -/
def euclideanTransportMap (k : E → E → ℝ) (μ ν : Measure E) (η : ℝ) (x : E) : E :=
  x + η • euclideanDriftField k μ ν x

theorem euclideanTransportMap_def (k : E → E → ℝ) (μ ν : Measure E) (η : ℝ) (x : E) :
    euclideanTransportMap k μ ν η x = x + η • euclideanDriftField k μ ν x :=
  rfl

/-- The stop-gradient drifting loss value `𝔼_{x ∼ ν} ‖x - (x + η • V_{p, q}(x))‖ ^ 2`. -/
def euclideanDriftLoss (k : E → E → ℝ) (μ ν : Measure E) (η : ℝ) : ℝ :=
  ∫ x, ‖x - euclideanTransportMap k μ ν η x‖ ^ 2 ∂ν

theorem euclideanDriftLoss_def (k : E → E → ℝ) (μ ν : Measure E) (η : ℝ) :
    euclideanDriftLoss k μ ν η = ∫ x, ‖x - euclideanTransportMap k μ ν η x‖ ^ 2 ∂ν :=
  rfl

/-- Squared-displacement identity `∫ ‖x - (x + η • V x)‖ ^ 2 ∂ν = η ^ 2 * ∫ ‖V x‖ ^ 2 ∂ν` for any
vector field `V` and step size `η`. -/
theorem euclideanDriftLoss_eq_eta_sq_mul (ν : Measure E) (V : E → E) (η : ℝ) :
    (∫ x, ‖x - (x + η • V x)‖ ^ 2 ∂ν) = η ^ 2 * ∫ x, ‖V x‖ ^ 2 ∂ν := by
  have hpoint : ∀ x : E, ‖x - (x + η • V x)‖ ^ 2 = η ^ 2 * ‖V x‖ ^ 2 := by
    intro x
    rw [sub_add_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  simp_rw [hpoint]
  exact integral_const_mul (η ^ 2) (fun x ↦ ‖V x‖ ^ 2)

/-- The stop-gradient Euclidean drifting loss simplifies to `η ^ 2 * ∫ ‖V_{p, q}(x)‖ ^ 2 ∂ν`. -/
@[simp]
theorem euclideanDriftLoss_eq_eta_sq_mul_driftField (k : E → E → ℝ) (μ ν : Measure E) (η : ℝ) :
    euclideanDriftLoss k μ ν η = η ^ 2 * ∫ x, ‖euclideanDriftField k μ ν x‖ ^ 2 ∂ν := by
  rw [euclideanDriftLoss_def]
  exact euclideanDriftLoss_eq_eta_sq_mul ν (euclideanDriftField k μ ν) η

/-- Pushforward generator form of the stop-gradient drifting loss: integrating against latent noise
`γ` under a measurable generator `f : Ω → E` equals `euclideanDriftLoss k μ (Measure.map f γ) η`.
-/
theorem euclideanDriftLoss_map_generator {Ω : Type*} [MeasurableSpace Ω] (k : E → E → ℝ)
    (μ : Measure E) (γ : Measure Ω) {f : Ω → E} (hf : Measurable f) (η : ℝ)
    (hV : AEStronglyMeasurable
      (fun x ↦ ‖x - euclideanTransportMap k μ (Measure.map f γ) η x‖ ^ 2) (Measure.map f γ)) :
    (∫ ω, ‖f ω - euclideanTransportMap k μ (Measure.map f γ) η (f ω)‖ ^ 2 ∂γ) =
      euclideanDriftLoss k μ (Measure.map f γ) η := by
  rw [euclideanDriftLoss_def, integral_map hf.aemeasurable hV]

end DriftingField

section GaussianKernel

section Basic

variable {E : Type*} [NormedAddCommGroup E]

/-- Normalized isotropic Gaussian kernel `k_τ(x, y) = (2 π τ²) ^ (-d/2) * exp (-‖x - y‖² / (2 τ²))`
with bandwidth parameter `τ` and dimension `d`. -/
def gaussianKernel (d : ℕ) (τ : ℝ) (x y : E) : ℝ :=
  (2 * Real.pi * τ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (2 * τ ^ 2))

theorem gaussianKernel_def (d : ℕ) (τ : ℝ) (x y : E) :
    gaussianKernel d τ x y =
      (2 * Real.pi * τ ^ 2) ^ (-(d : ℝ) / 2) * Real.exp (-‖x - y‖ ^ 2 / (2 * τ ^ 2)) :=
  rfl

/-- Strict positivity of the Gaussian kernel for `τ ≠ 0`. -/
theorem gaussianKernel_pos {d : ℕ} {τ : ℝ} (hτ : τ ≠ 0) (x y : E) :
    0 < gaussianKernel d τ x y := by
  rw [gaussianKernel_def]
  have hbase : 0 < 2 * Real.pi * τ ^ 2 := by positivity
  exact mul_pos (Real.rpow_pos_of_pos hbase _) (Real.exp_pos _)

/-- Symmetry of the Gaussian kernel: `k_τ(x, y) = k_τ(y, x)`. -/
theorem gaussianKernel_symm (d : ℕ) (τ : ℝ) (x y : E) :
    gaussianKernel d τ x y = gaussianKernel d τ y x := by
  simp only [gaussianKernel_def, norm_sub_rev]

/-- Upper bound `k_τ(x, y) ≤ (2 π τ²) ^ (-d/2)` for `τ ≠ 0`. -/
theorem gaussianKernel_le {d : ℕ} {τ : ℝ} (hτ : τ ≠ 0) (x y : E) :
    gaussianKernel d τ x y ≤ (2 * Real.pi * τ ^ 2) ^ (-(d : ℝ) / 2) := by
  rw [gaussianKernel_def]
  have hbase : 0 < 2 * Real.pi * τ ^ 2 := by positivity
  have hexp : Real.exp (-‖x - y‖ ^ 2 / (2 * τ ^ 2)) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  exact mul_le_of_le_one_right (Real.rpow_pos_of_pos hbase _).le hexp

/-- Continuity of the Gaussian kernel in its second argument. -/
theorem continuous_gaussianKernel_right (d : ℕ) (τ : ℝ) (x : E) :
    Continuous (fun y ↦ gaussianKernel d τ x y) := by
  unfold gaussianKernel
  fun_prop

/-- Continuity of the Gaussian kernel in its first argument. -/
theorem continuous_gaussianKernel_left (d : ℕ) (τ : ℝ) (y : E) :
    Continuous (fun x ↦ gaussianKernel d τ x y) := by
  unfold gaussianKernel
  fun_prop

end Basic

section Gradient

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- The Gaussian kernel has spatial gradient `∇_x k_τ(x, y) = τ⁻² k_τ(x, y) • (y - x)`. -/
theorem hasGradientAt_gaussianKernel {d : ℕ} {τ : ℝ} (hτ : τ ≠ 0) (x y : E) :
    HasGradientAt (fun z ↦ gaussianKernel d τ z y)
      (((1 / τ ^ 2) * gaussianKernel d τ x y) • (y - x)) x := by
  have hsub : HasFDerivAt (fun z : E ↦ z - y) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const y
  have hnorm : HasFDerivAt (fun z : E ↦ ‖z - y‖ ^ 2)
      ((fderivInnerCLM ℝ (x - y, x - y)).comp
        ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E))) x := by
    have hinner := hsub.inner ℝ hsub
    simpa only [real_inner_self_eq_norm_sq] using hinner
  have harg : HasFDerivAt (fun z : E ↦ -‖z - y‖ ^ 2 / (2 * τ ^ 2))
      (-(2 * τ ^ 2)⁻¹ • ((fderivInnerCLM ℝ (x - y, x - y)).comp
        ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E)))) x := by
    have heq : (fun z : E ↦ -‖z - y‖ ^ 2 / (2 * τ ^ 2)) =
        fun z : E ↦ -(2 * τ ^ 2)⁻¹ * ‖z - y‖ ^ 2 := by
      ext z
      ring
    rw [heq]
    exact hnorm.const_mul (-(2 * τ ^ 2)⁻¹)
  have hexp : HasFDerivAt (fun z : E ↦ Real.exp (-‖z - y‖ ^ 2 / (2 * τ ^ 2)))
      (Real.exp (-‖x - y‖ ^ 2 / (2 * τ ^ 2)) •
        (-(2 * τ ^ 2)⁻¹ • ((fderivInnerCLM ℝ (x - y, x - y)).comp
          ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E))))) x := by
    simpa only [Function.comp_def] using
      (Real.hasDerivAt_exp (-‖x - y‖ ^ 2 / (2 * τ ^ 2))).comp_hasFDerivAt x harg
  set c : ℝ := (2 * Real.pi * τ ^ 2) ^ (-(d : ℝ) / 2)
  have hker : HasFDerivAt (fun z : E ↦ gaussianKernel d τ z y)
      (c • (Real.exp (-‖x - y‖ ^ 2 / (2 * τ ^ 2)) •
        (-(2 * τ ^ 2)⁻¹ • ((fderivInnerCLM ℝ (x - y, x - y)).comp
          ((ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E)))))) x :=
    hexp.const_mul c
  refine hasGradientAt_iff_hasFDerivAt.mpr ?_
  convert hker using 1
  ext v
  simp only [InnerProductSpace.toDual_apply_apply, inner_smul_left, RCLike.conj_to_real,
    smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_eq_mul, gaussianKernel_def, c]
  have hcomm : inner ℝ v (x - y) = inner ℝ (x - y) v := real_inner_comm _ _
  have hneg : inner ℝ (y - x) v = -inner ℝ (x - y) v := by
    rw [← neg_sub x y, inner_neg_left]
  rw [hcomm, hneg]
  field_simp [hτ]
  ring

/-- Closed-form gradient of the Gaussian kernel:
`∇_x k_τ(x, y) = (1 / τ ^ 2) * k_τ(x, y) • (y - x)`. -/
theorem gradient_gaussianKernel {d : ℕ} {τ : ℝ} (hτ : τ ≠ 0) (x y : E) :
    gradient (fun z ↦ gaussianKernel d τ z y) x =
      ((1 / τ ^ 2) * gaussianKernel d τ x y) • (y - x) :=
  (hasGradientAt_gaussianKernel hτ x y).gradient

/-- Pointwise agreement of the kernel gradient with TauCeti's Riemannian manifold gradient on `E`
endowed with the standard Euclidean Riemannian metric. -/
theorem mgradient_kernel_eq_gradient (k : E → E → ℝ) (x y : E) :
    let _ : Bundle.RiemannianBundle (fun z : E ↦ TangentSpace 𝓘(ℝ, E) z) :=
      ⟨(riemannianMetricVectorSpace E).toRiemannianMetric⟩
    TauCeti.Manifold.mgradient 𝓘(ℝ, E) (fun z ↦ k z y) x = gradient (fun z ↦ k z y) x :=
  TauCeti.Manifold.mgradient_eq_gradient (fun z ↦ k z y) x

end Gradient

end GaussianKernel

section KernelGradientDrifting

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- The kernel-gradient attraction drift field
`G_p^+(x) = (∫ y, k(x, y) ∂μ)⁻¹ • ∫ y, ∇_x k(x, y) ∂μ`. -/
def euclideanGradPositiveDrift (k : E → E → ℝ) (μ : Measure E) (x : E) : E :=
  (∫ y, k x y ∂μ)⁻¹ • ∫ y, gradient (fun z ↦ k z y) x ∂μ

theorem euclideanGradPositiveDrift_def (k : E → E → ℝ) (μ : Measure E) (x : E) :
    euclideanGradPositiveDrift k μ x =
      (∫ y, k x y ∂μ)⁻¹ • ∫ y, gradient (fun z ↦ k z y) x ∂μ :=
  rfl

/-- The kernel-gradient repulsion drift field
`G_q^-(x) = (∫ x', k(x, x') ∂ν)⁻¹ • ∫ x', ∇_x k(x, x') ∂ν`. -/
def euclideanGradNegativeDrift (k : E → E → ℝ) (ν : Measure E) (x : E) : E :=
  (∫ y, k x y ∂ν)⁻¹ • ∫ y, gradient (fun z ↦ k z y) x ∂ν

theorem euclideanGradNegativeDrift_def (k : E → E → ℝ) (ν : Measure E) (x : E) :
    euclideanGradNegativeDrift k ν x =
      (∫ y, k x y ∂ν)⁻¹ • ∫ y, gradient (fun z ↦ k z y) x ∂ν :=
  rfl

@[simp]
theorem euclideanGradNegativeDrift_eq_positiveDrift (k : E → E → ℝ) (ν : Measure E) (x : E) :
    euclideanGradNegativeDrift k ν x = euclideanGradPositiveDrift k ν x :=
  rfl

/-- The Euclidean kernel-gradient drift field `V^∇_{p, q}(x) = G_p^+(x) - G_q^-(x)`. -/
def euclideanGradDriftField (k : E → E → ℝ) (μ ν : Measure E) (x : E) : E :=
  euclideanGradPositiveDrift k μ x - euclideanGradNegativeDrift k ν x

theorem euclideanGradDriftField_def (k : E → E → ℝ) (μ ν : Measure E) (x : E) :
    euclideanGradDriftField k μ ν x =
      euclideanGradPositiveDrift k μ x - euclideanGradNegativeDrift k ν x :=
  rfl

/-- Antisymmetry of the kernel-gradient drift field: `V^∇_{p, q}(x) = -V^∇_{q, p}(x)`. -/
theorem euclideanGradDriftField_antisymm (k : E → E → ℝ) (μ ν : Measure E) (x : E) :
    euclideanGradDriftField k μ ν x = -euclideanGradDriftField k ν μ x := by
  simp only [euclideanGradDriftField_def, euclideanGradNegativeDrift_eq_positiveDrift, neg_sub]

/-- When `μ = ν`, the kernel-gradient drift field vanishes identically (proved via
antisymmetry `V^∇_{p, p}(x) = -V^∇_{p, p}(x)`). -/
@[simp]
theorem euclideanGradDriftField_self (k : E → E → ℝ) {μ ν : Measure E} (h : μ = ν) (x : E) :
    euclideanGradDriftField k μ ν x = 0 := by
  subst h
  have hanti := euclideanGradDriftField_antisymm k μ μ x
  have hsum : euclideanGradDriftField k μ μ x + euclideanGradDriftField k μ μ x = 0 :=
    eq_neg_iff_add_eq_zero.mp hanti
  rw [← two_smul ℝ] at hsum
  exact (smul_eq_zero.mp hsum).resolve_left two_ne_zero

/-- Agreement of the Euclidean kernel-gradient drift field with TauCeti's Riemannian manifold
gradient on `E` endowed with the standard Euclidean Riemannian metric. -/
theorem euclideanGradDriftField_eq_mgradient (k : E → E → ℝ) (μ ν : Measure E) (x : E) :
    let _ : Bundle.RiemannianBundle (fun z : E ↦ TangentSpace 𝓘(ℝ, E) z) :=
      ⟨(riemannianMetricVectorSpace E).toRiemannianMetric⟩
    euclideanGradDriftField k μ ν x =
      (∫ y, k x y ∂μ)⁻¹ • ∫ y,
        NormedSpace.fromTangentSpace x
          (TauCeti.Manifold.mgradient 𝓘(ℝ, E) (fun z ↦ k z y) x) ∂μ -
        (∫ y, k x y ∂ν)⁻¹ • ∫ y,
          NormedSpace.fromTangentSpace x
            (TauCeti.Manifold.mgradient 𝓘(ℝ, E) (fun z ↦ k z y) x) ∂ν := by
  dsimp only
  have hpt : ∀ y : E,
      NormedSpace.fromTangentSpace x
        (TauCeti.Manifold.mgradient 𝓘(ℝ, E) (fun z ↦ k z y) x) =
      gradient (fun z ↦ k z y) x := fun y ↦ by
    have h := mgradient_kernel_eq_gradient k x y
    dsimp only at h
    rw [h]
    rfl
  rw [euclideanGradDriftField_def, euclideanGradNegativeDrift_eq_positiveDrift,
    euclideanGradPositiveDrift_def, euclideanGradPositiveDrift_def]
  congr 1
  · congr 1
    exact integral_congr_ae (ae_of_all _ fun y ↦ (hpt y).symm)
  · congr 1
    exact integral_congr_ae (ae_of_all _ fun y ↦ (hpt y).symm)

/-- For the Gaussian kernel `k_τ`, the kernel-gradient attraction drift equals `(1 / τ ^ 2)` times
the original attraction drift. -/
theorem euclideanGradPositiveDrift_gaussian {d : ℕ} {τ : ℝ} (hτ : τ ≠ 0) (μ : Measure E)
    (x : E) :
    euclideanGradPositiveDrift (gaussianKernel d τ) μ x =
      (1 / τ ^ 2) • euclideanPositiveDrift (gaussianKernel d τ) μ x := by
  rw [euclideanGradPositiveDrift_def, euclideanPositiveDrift_def]
  simp_rw [gradient_gaussianKernel hτ, mul_smul]
  rw [integral_smul, smul_comm]

/-- For the Gaussian kernel `k_τ`, the kernel-gradient drift field recovers the original drifting
field up to the inverse temperature factor `1 / τ ^ 2`. -/
theorem euclideanGradDriftField_gaussian {d : ℕ} {τ : ℝ} (hτ : τ ≠ 0) (μ ν : Measure E)
    (x : E) :
    euclideanGradDriftField (gaussianKernel d τ) μ ν x =
      (1 / τ ^ 2) • euclideanDriftField (gaussianKernel d τ) μ ν x := by
  simp only [euclideanGradDriftField_def, euclideanDriftField_def,
    euclideanGradNegativeDrift_eq_positiveDrift, euclideanNegativeDrift_eq_positiveDrift,
    euclideanGradPositiveDrift_gaussian hτ, smul_sub]

end KernelGradientDrifting

section SmoothedScoreMatching

section Density

variable {E : Type*} [MeasurableSpace E]

/-- The kernel-smoothed density `p̂_k(x) = ∫ y, k(x, y) ∂μ`. -/
def kernelSmoothedDensity (k : E → E → ℝ) (μ : Measure E) (x : E) : ℝ :=
  ∫ y, k x y ∂μ

theorem kernelSmoothedDensity_def (k : E → E → ℝ) (μ : Measure E) (x : E) :
    kernelSmoothedDensity k μ x = ∫ y, k x y ∂μ :=
  rfl

/-- For a probability measure `μ` and a strictly positive integrable section `k x`, the
kernel-smoothed density `p̂_k(x)` is strictly positive. -/
theorem kernelSmoothedDensity_pos {k : E → E → ℝ} {μ : Measure E}
    [IsProbabilityMeasure μ] {x : E} (hk_pos : ∀ y, 0 < k x y)
    (hk_int : Integrable (fun y ↦ k x y) μ) :
    0 < kernelSmoothedDensity k μ x := by
  rw [kernelSmoothedDensity_def, integral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun y ↦ (hk_pos y).le) hk_int]
  have hsupp : Function.support (fun y ↦ k x y) = Set.univ := by
    ext y
    simp [(hk_pos y).ne']
  rw [hsupp, measure_univ]
  exact zero_lt_one

end Density

section ScoreIdentity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E]

/-- Dominated-convergence regularity conditions allowing differentiation of `z ↦ ∫ y, k z y ∂μ`
under the integral sign at `x`. -/
def HasKernelIntegralDiffAt (k : E → E → ℝ) (μ : Measure E) (x : E) : Prop :=
  ∃ (s : Set E) (g : E → ℝ),
    s ∈ 𝓝 x ∧
    (∀ᶠ z in 𝓝 x, AEStronglyMeasurable (fun y ↦ k z y) μ) ∧
    Integrable (fun y ↦ k x y) μ ∧
    AEStronglyMeasurable (fun y ↦ gradient (fun w ↦ k w y) x) μ ∧
    Integrable g μ ∧
    ∀ᵐ y ∂μ, ∀ z ∈ s, DifferentiableAt ℝ (fun w ↦ k w y) z ∧
      ‖gradient (fun w ↦ k w y) z‖ ≤ g y

/-- Differentiation under the integral sign for the kernel-smoothed density:
`HasGradientAt (kernelSmoothedDensity k μ) (∫ y, gradient (fun z ↦ k z y) x ∂μ) x`. -/
theorem hasGradientAt_kernelSmoothedDensity {k : E → E → ℝ}
    {μ : Measure E} {x : E} (hdiff : HasKernelIntegralDiffAt k μ x) :
    HasGradientAt (kernelSmoothedDensity k μ) (∫ y, gradient (fun z ↦ k z y) x ∂μ) x := by
  rcases hdiff with ⟨s, g, hs, hF_meas, hF_int, hF'_meas, hg_int, hbound_diff⟩
  let F' : E → E → E →L[ℝ] ℝ := fun z y ↦ InnerProductSpace.toDual ℝ E (gradient (fun w ↦ k w y) z)
  have hF'_meas' : AEStronglyMeasurable (F' x) μ :=
    (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.continuous.comp_aestronglyMeasurable
      hF'_meas
  have h_bound : ∀ᵐ y ∂μ, ∀ z ∈ s, ‖F' z y‖ ≤ g y := by
    filter_upwards [hbound_diff] with y hy z hz
    simp only [F', LinearIsometryEquiv.norm_map]
    exact (hy z hz).2
  have h_diff : ∀ᵐ y ∂μ, ∀ z ∈ s, HasFDerivAt (fun w ↦ k w y) (F' z y) z := by
    filter_upwards [hbound_diff] with y hy z hz
    exact ((hy z hz).1.hasGradientAt).hasFDerivAt
  have hfderiv := hasFDerivAt_integral_of_dominated_of_fderiv_le
    hs hF_meas hF_int hF'_meas' h_bound hg_int h_diff
  have hcomm : (∫ y, F' x y ∂μ) =
      InnerProductSpace.toDual ℝ E (∫ y, gradient (fun w ↦ k w y) x ∂μ) :=
    ((InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.integral_comp_comm
      (fun y ↦ gradient (fun w ↦ k w y) x))
  rw [hcomm] at hfderiv
  have hres : HasGradientAt (fun x ↦ ∫ a, k x a ∂μ)
      (∫ y, gradient (fun w ↦ k w y) x ∂μ) x := by
    simpa only [LinearIsometryEquiv.symm_apply_apply] using hfderiv.hasGradientAt
  exact hres

/-- Gradient formula for the kernel-smoothed density:
`gradient (kernelSmoothedDensity k μ) x = ∫ y, gradient (fun z ↦ k z y) x ∂μ`. -/
theorem gradient_kernelSmoothedDensity {k : E → E → ℝ} {μ : Measure E}
    {x : E} (hdiff : HasKernelIntegralDiffAt k μ x) :
    gradient (kernelSmoothedDensity k μ) x = ∫ y, gradient (fun z ↦ k z y) x ∂μ :=
  (hasGradientAt_kernelSmoothedDensity hdiff).gradient

/-- Smoothed score identity for the kernel-gradient attraction drift:
`G_p^+(x) = ∇_x log p̂_k(x)`. -/
theorem euclideanGradPositiveDrift_eq_grad_log {k : E → E → ℝ}
    {μ : Measure E} [IsProbabilityMeasure μ] {x : E}
    (hk_pos : ∀ y, 0 < k x y) (hdiff : HasKernelIntegralDiffAt k μ x) :
    euclideanGradPositiveDrift k μ x =
      gradient (Real.log ∘ kernelSmoothedDensity k μ) x := by
  rcases hdiff with ⟨s, g, hs, hF_meas, hk_int, hF'_meas, hg_int, hbound_diff⟩
  have hdiff' : HasKernelIntegralDiffAt k μ x :=
    ⟨s, g, hs, hF_meas, hk_int, hF'_meas, hg_int, hbound_diff⟩
  have hp_pos : 0 < kernelSmoothedDensity k μ x := kernelSmoothedDensity_pos hk_pos hk_int
  have hgrad := hasGradientAt_kernelSmoothedDensity hdiff'
  have hlog : HasFDerivAt (Real.log ∘ kernelSmoothedDensity k μ)
      ((kernelSmoothedDensity k μ x)⁻¹ •
        InnerProductSpace.toDual ℝ E (∫ y, gradient (fun z ↦ k z y) x ∂μ)) x :=
    (Real.hasDerivAt_log hp_pos.ne').comp_hasFDerivAt x hgrad.hasFDerivAt
  have hlog_grad : HasGradientAt (Real.log ∘ kernelSmoothedDensity k μ)
      ((kernelSmoothedDensity k μ x)⁻¹ • ∫ y, gradient (fun z ↦ k z y) x ∂μ) x := by
    refine hasGradientAt_iff_hasFDerivAt.mpr ?_
    convert hlog using 1
    ext v
    simp
  rw [euclideanGradPositiveDrift_def, ← kernelSmoothedDensity_def, hlog_grad.gradient]

/-- **Smoothed score-ratio matching**: under differentiation under the integral sign,
`V^∇_{p, q}(x) = ∇_x log p̂_k(x) - ∇_x log q̂_k(x)`. -/
theorem euclideanGradDriftField_eq_grad_log_sub {k : E → E → ℝ}
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {x : E}
    (hk_pos : ∀ y, 0 < k x y) (hdiff_μ : HasKernelIntegralDiffAt k μ x)
    (hdiff_ν : HasKernelIntegralDiffAt k ν x) :
    euclideanGradDriftField k μ ν x =
      gradient (Real.log ∘ kernelSmoothedDensity k μ) x -
        gradient (Real.log ∘ kernelSmoothedDensity k ν) x := by
  rw [euclideanGradDriftField_def, euclideanGradNegativeDrift_eq_positiveDrift,
    euclideanGradPositiveDrift_eq_grad_log hk_pos hdiff_μ,
    euclideanGradPositiveDrift_eq_grad_log hk_pos hdiff_ν]

/-- **Smoothed score-matching loss equivalence**: the stop-gradient loss of the kernel-gradient
drift equals `η ^ 2 * 𝔼_{x ∼ ν} ‖∇_x log p̂_k(x) - ∇_x log q̂_k(x)‖ ^ 2`. -/
theorem euclideanGradDriftLoss_eq {k : E → E → ℝ}
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hk_pos : ∀ x y, 0 < k x y) (hdiff_μ : ∀ x, HasKernelIntegralDiffAt k μ x)
    (hdiff_ν : ∀ x, HasKernelIntegralDiffAt k ν x) (η : ℝ) :
    (∫ x, ‖x - (x + η • euclideanGradDriftField k μ ν x)‖ ^ 2 ∂ν) =
      η ^ 2 * ∫ x, ‖gradient (Real.log ∘ kernelSmoothedDensity k μ) x -
        gradient (Real.log ∘ kernelSmoothedDensity k ν) x‖ ^ 2 ∂ν := by
  rw [euclideanDriftLoss_eq_eta_sq_mul]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [euclideanGradDriftField_eq_grad_log_sub (hk_pos x) (hdiff_μ x) (hdiff_ν x)]

/-- Every Gaussian kernel `k_τ` (`τ ≠ 0`) satisfies dominated-convergence differentiation under
the integral sign against any probability measure `μ`. -/
theorem hasKernelIntegralDiffAt_gaussian [BorelSpace E]
    {d : ℕ} {τ : ℝ} (hτ : τ ≠ 0) (μ : Measure E) [IsProbabilityMeasure μ] (x : E) :
    HasKernelIntegralDiffAt (gaussianKernel d τ) μ x := by
  set c : ℝ := (2 * Real.pi * τ ^ 2) ^ (-(d : ℝ) / 2)
  have hc_pos : 0 < c := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨Set.univ, fun _ ↦ c * (1 / |τ|), Filter.univ_mem, ?_, ?_, ?_, integrable_const _, ?_⟩
  · refine Eventually.of_forall fun z ↦ ?_
    exact (continuous_gaussianKernel_right d τ z).aestronglyMeasurable
  · refine Integrable.mono' (integrable_const c)
      (continuous_gaussianKernel_right d τ x).aestronglyMeasurable
      (ae_of_all _ fun y ↦ ?_)
    rw [Real.norm_of_nonneg (gaussianKernel_pos hτ x y).le]
    exact gaussianKernel_le hτ x y
  · have hcont : Continuous (fun y : E ↦ gradient (fun w ↦ gaussianKernel d τ w y) x) := by
      have heq : (fun y : E ↦ gradient (fun w ↦ gaussianKernel d τ w y) x) =
          fun y : E ↦ ((1 / τ ^ 2) * gaussianKernel d τ x y) • (y - x) := by
        ext y
        exact gradient_gaussianKernel hτ x y
      rw [heq]
      exact (continuous_const.mul (continuous_gaussianKernel_right d τ x)).smul
        (continuous_id.sub continuous_const)
    exact hcont.aestronglyMeasurable
  · refine ae_of_all _ fun y z _ ↦ ⟨(hasGradientAt_gaussianKernel hτ z y).differentiableAt, ?_⟩
    rw [gradient_gaussianKernel hτ z y, norm_smul, Real.norm_of_nonneg
      (mul_nonneg (by positivity) (gaussianKernel_pos hτ z y).le),
      norm_sub_rev, gaussianKernel_def]
    set u : ℝ := ‖z - y‖ / |τ|
    have hu_nonneg : 0 ≤ u := div_nonneg (norm_nonneg _) (abs_nonneg _)
    have hu_sq : ‖z - y‖ ^ 2 / (2 * τ ^ 2) = u ^ 2 / 2 := by
      simp only [u, div_pow, sq_abs]
      ring
    have hexp_le : u * Real.exp (-u ^ 2 / 2) ≤ 1 := by
      have h1 : u ≤ 1 + u ^ 2 / 2 := by nlinarith [sq_nonneg (u - 1)]
      have h2 : 1 + u ^ 2 / 2 ≤ Real.exp (u ^ 2 / 2) := by
        linarith [Real.add_one_le_exp (u ^ 2 / 2)]
      calc
        u * Real.exp (-u ^ 2 / 2) ≤ Real.exp (u ^ 2 / 2) * Real.exp (-u ^ 2 / 2) :=
          mul_le_mul_of_nonneg_right (h1.trans h2) (Real.exp_pos _).le
        _ = Real.exp (u ^ 2 / 2 + -u ^ 2 / 2) := (Real.exp_add _ _).symm
        _ = 1 := by ring_nf; exact Real.exp_zero
    calc
      1 / τ ^ 2 * (c * Real.exp (-‖z - y‖ ^ 2 / (2 * τ ^ 2))) * ‖z - y‖
        = c * (1 / |τ|) * (u * Real.exp (-u ^ 2 / 2)) := by
          rw [neg_div, hu_sq]
          simp only [u, neg_div]
          have habs : |τ| ≠ 0 := abs_ne_zero.mpr hτ
          have hsq : |τ| ^ 2 = τ ^ 2 := sq_abs τ
          calc
            1 / τ ^ 2 * (c * Real.exp (-((‖z - y‖ / |τ|) ^ 2 / 2))) * ‖z - y‖
              = 1 / |τ| ^ 2 * (c * Real.exp (-((‖z - y‖ / |τ|) ^ 2 / 2))) * ‖z - y‖ := by
                  rw [hsq]
            _ = c * (1 / |τ|) *
                  (‖z - y‖ / |τ| * Real.exp (-((‖z - y‖ / |τ|) ^ 2 / 2))) := by
                  field_simp [habs]
      _ ≤ c * (1 / |τ|) * 1 :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ = c * (1 / |τ|) := mul_one _

/-- **Gaussian smoothed score identity**: for the isotropic Gaussian kernel `k_τ`, the original
drifting field equals `τ ^ 2` times the difference of smoothed log-density gradients:
`V_{p, q}(x) = τ ^ 2 • (∇_x log p̂_τ(x) - ∇_x log q̂_τ(x))`. -/
theorem gaussian_score_identity [BorelSpace E] {d : ℕ} {τ : ℝ} (hτ : τ ≠ 0)
    (μ ν : Measure E) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] (x : E) :
    euclideanDriftField (gaussianKernel d τ) μ ν x =
      τ ^ 2 • (gradient (Real.log ∘ kernelSmoothedDensity (gaussianKernel d τ) μ) x -
        gradient (Real.log ∘ kernelSmoothedDensity (gaussianKernel d τ) ν) x) := by
  have h1 : euclideanGradDriftField (gaussianKernel d τ) μ ν x =
      (1 / τ ^ 2) • euclideanDriftField (gaussianKernel d τ) μ ν x :=
    euclideanGradDriftField_gaussian hτ μ ν x
  have h2 := euclideanGradDriftField_eq_grad_log_sub (k := gaussianKernel d τ)
    (gaussianKernel_pos hτ x) (hasKernelIntegralDiffAt_gaussian hτ μ x)
    (hasKernelIntegralDiffAt_gaussian hτ ν x)
  rw [h2] at h1
  calc
    euclideanDriftField (gaussianKernel d τ) μ ν x
      = (τ ^ 2 * (1 / τ ^ 2)) • euclideanDriftField (gaussianKernel d τ) μ ν x := by
        have hmul : τ ^ 2 * (1 / τ ^ 2) = 1 := by field_simp [hτ]
        rw [hmul, one_smul]
    _ = τ ^ 2 • ((1 / τ ^ 2) • euclideanDriftField (gaussianKernel d τ) μ ν x) :=
        mul_smul _ _ _
    _ = τ ^ 2 • (gradient (Real.log ∘ kernelSmoothedDensity (gaussianKernel d τ) μ) x -
          gradient (Real.log ∘ kernelSmoothedDensity (gaussianKernel d τ) ν) x) := by
        rw [← h1]

end ScoreIdentity

end SmoothedScoreMatching

section Identifiability

/-- A kernel `k : X → X → ℝ` is *characteristic* on probability measures if the kernel-smoothing
map `μ ↦ (x ↦ ∫ y, k x y ∂μ)` is injective on probability measures. -/
def IsCharacteristicKernel {X : Type*} [MeasurableSpace X] (k : X → X → ℝ) : Prop :=
  ∀ (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
    (∀ x, ∫ y, k x y ∂μ = ∫ y, k x y ∂ν) → μ = ν

/-- On a compact metrizable space, every universal kernel in the sense of
`TauCeti.IsUniversalKernel` is characteristic. -/
theorem isCharacteristicKernel_of_isUniversalKernel {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {k : X → X → ℝ}
    (hk : TauCeti.IsUniversalKernel k) :
    IsCharacteristicKernel k := by
  intro μ ν _ _ h
  exact hk.ext_of_forall_integral_eq h

/-- On a compact metrizable space, if a jointly continuous positive-definite kernel has an
injective kernel mean embedding `Matrix.PosSemidef.kernelMeanEmbedding` on probability measures,
then it is characteristic. -/
theorem isCharacteristicKernel_of_kernelMeanEmbedding_inj {X : Type*} [PseudoMetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X] {k : X → X → ℝ}
    (hk : Matrix.PosSemidef k) (hkc : Continuous (Function.uncurry k))
    (hinj : ∀ (μ ν : Measure X) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν],
      hk.kernelMeanEmbedding μ = hk.kernelMeanEmbedding ν → μ = ν) :
    IsCharacteristicKernel k := by
  intro μ ν _ _ h
  refine hinj μ ν ?_
  apply ext_inner_left ℝ
  have hspan : Set.EqOn
      (fun u : hk.KolmogorovSpace ↦ ⟪u, hk.kernelMeanEmbedding μ⟫_ℝ)
      (fun u : hk.KolmogorovSpace ↦ ⟪u, hk.kernelMeanEmbedding ν⟫_ℝ)
      (Submodule.span ℝ (Set.range hk.kolmogorovFeature) :
        Set hk.KolmogorovSpace) := by
    intro u hu
    induction hu using Submodule.span_induction with
    | mem u hu =>
      rcases hu with ⟨x, rfl⟩
      dsimp only
      rw [hk.inner_kolmogorovFeature_kernelMeanEmbedding (hk.integrable_kolmogorovFeature hkc μ),
        hk.inner_kolmogorovFeature_kernelMeanEmbedding (hk.integrable_kolmogorovFeature hkc ν)]
      exact h x
    | zero => simp
    | add u v _ _ hu hv => simp [inner_add_left, hu, hv]
    | smul a u _ hu => simp [inner_smul_left, hu]
  have hcont_eq := Continuous.ext_on
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr hk.kolmogorovFeature_dense)
    (Continuous.inner continuous_id continuous_const)
    (Continuous.inner continuous_id continuous_const) hspan
  exact fun u ↦ congrFun hcont_eq u

/-- **Identifiability of kernel-gradient drifting**: for a strictly positive, normalized,
characteristic kernel on a finite-dimensional real inner product space satisfying differentiation
under the integral sign, vanishing kernel-gradient drift everywhere (`∀ x, V^∇_{μ, ν}(x) = 0`)
implies `μ = ν`. -/
theorem euclidean_identifiability {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {k : E → E → ℝ}
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hk_pos : ∀ x y, 0 < k x y)
    (hk_norm : ∀ y, ∫ x, k x y = 1)
    (hk_int_μ : Integrable (Function.uncurry k) (volume.prod μ))
    (hk_int_ν : Integrable (Function.uncurry k) (volume.prod ν))
    (hk_char : IsCharacteristicKernel k)
    (hdiff_μ : ∀ x, HasKernelIntegralDiffAt k μ x)
    (hdiff_ν : ∀ x, HasKernelIntegralDiffAt k ν x)
    (hzero : ∀ x, euclideanGradDriftField k μ ν x = 0) :
    μ = ν := by
  have hp_pos : ∀ x, 0 < kernelSmoothedDensity k μ x := fun x ↦ by
    rcases hdiff_μ x with ⟨_, _, _, _, hk_int, _, _, _⟩
    exact kernelSmoothedDensity_pos (hk_pos x) hk_int
  have hq_pos : ∀ x, 0 < kernelSmoothedDensity k ν x := fun x ↦ by
    rcases hdiff_ν x with ⟨_, _, _, _, hk_int, _, _, _⟩
    exact kernelSmoothedDensity_pos (hk_pos x) hk_int
  have hp_diff : Differentiable ℝ (Real.log ∘ kernelSmoothedDensity k μ) := fun x ↦
    ((Real.hasDerivAt_log (hp_pos x).ne').comp_hasFDerivAt x
      (hasGradientAt_kernelSmoothedDensity (hdiff_μ x)).hasFDerivAt).differentiableAt
  have hq_diff : Differentiable ℝ (Real.log ∘ kernelSmoothedDensity k ν) := fun x ↦
    ((Real.hasDerivAt_log (hq_pos x).ne').comp_hasFDerivAt x
      (hasGradientAt_kernelSmoothedDensity (hdiff_ν x)).hasFDerivAt).differentiableAt
  let f : E → ℝ := fun x ↦
    Real.log (kernelSmoothedDensity k μ x) - Real.log (kernelSmoothedDensity k ν x)
  have hf_diff : Differentiable ℝ f := hp_diff.sub hq_diff
  have hf_fderiv : ∀ x : E, fderiv ℝ f x = 0 := by
    intro x
    have hgrad_eq : gradient (Real.log ∘ kernelSmoothedDensity k μ) x =
        gradient (Real.log ∘ kernelSmoothedDensity k ν) x := by
      have hz := hzero x
      rw [euclideanGradDriftField_eq_grad_log_sub (hk_pos x) (hdiff_μ x) (hdiff_ν x),
        sub_eq_zero] at hz
      exact hz
    have hfd_eq : fderiv ℝ (Real.log ∘ kernelSmoothedDensity k μ) x =
        fderiv ℝ (Real.log ∘ kernelSmoothedDensity k ν) x := by
      rw [← toDual_gradient, ← toDual_gradient, hgrad_eq]
    change fderiv ℝ ((Real.log ∘ kernelSmoothedDensity k μ) -
      (Real.log ∘ kernelSmoothedDensity k ν)) x = 0
    rw [fderiv_sub (hp_diff x) (hq_diff x), hfd_eq, sub_self]
  set c : ℝ := f 0
  have hratio : ∀ x : E,
      kernelSmoothedDensity k μ x = Real.exp c * kernelSmoothedDensity k ν x := by
    intro x
    have hconst : f x = c := is_const_of_fderiv_eq_zero hf_diff hf_fderiv x 0
    have hlog : Real.log (kernelSmoothedDensity k μ x) =
        c + Real.log (kernelSmoothedDensity k ν x) := by
      dsimp [f] at hconst
      linarith
    calc
      kernelSmoothedDensity k μ x = Real.exp (Real.log (kernelSmoothedDensity k μ x)) :=
        (Real.exp_log (hp_pos x)).symm
      _ = Real.exp (c + Real.log (kernelSmoothedDensity k ν x)) := by rw [hlog]
      _ = Real.exp c * Real.exp (Real.log (kernelSmoothedDensity k ν x)) := Real.exp_add _ _
      _ = Real.exp c * kernelSmoothedDensity k ν x := by rw [Real.exp_log (hq_pos x)]
  have hint_μ : ∫ x, kernelSmoothedDensity k μ x = 1 := by
    simp only [kernelSmoothedDensity_def]
    rw [MeasureTheory.integral_integral_swap hk_int_μ]
    simp only [hk_norm, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
      smul_eq_mul, mul_one]
  have hint_ν : ∫ x, kernelSmoothedDensity k ν x = 1 := by
    simp only [kernelSmoothedDensity_def]
    rw [MeasureTheory.integral_integral_swap hk_int_ν]
    simp only [hk_norm, integral_const, Measure.real, measure_univ, ENNReal.toReal_one,
      smul_eq_mul, mul_one]
  have hexp_c : Real.exp c = 1 := by
    have h1 : (∫ x, kernelSmoothedDensity k μ x) =
        ∫ x, Real.exp c * kernelSmoothedDensity k ν x := by
      refine integral_congr_ae (ae_of_all _ fun x ↦ hratio x)
    rw [hint_μ, integral_const_mul, hint_ν, mul_one] at h1
    exact h1.symm
  refine hk_char μ ν fun x ↦ ?_
  change kernelSmoothedDensity k μ x = kernelSmoothedDensity k ν x
  rw [hratio x, hexp_c, one_mul]

/-- **Non-identifiability of imbalanced drift**: for imbalanced weights `c = 2` and `d = 1`,
there exist a strictly positive normalized kernel `k` on `ℝ` and distinct probability measures
`p ≠ q` such that `2 • G_p^+(x) - 1 • G_q^-(x) = 0` for all `x ∈ ℝ`. -/
theorem imbalanced_gradDrift_non_identifiable :
    ∃ (k : ℝ → ℝ → ℝ) (p q : Measure ℝ),
      IsProbabilityMeasure p ∧
      IsProbabilityMeasure q ∧
      (∀ x y, 0 < k x y) ∧
      (∀ y, ∫ x, k x y = 1) ∧
      (∀ x, (2 : ℝ) • euclideanGradPositiveDrift k p x -
        (1 : ℝ) • euclideanGradNegativeDrift k q x = 0) ∧
      p ≠ q := by
  let k : ℝ → ℝ → ℝ := gaussianKernel 1 1
  let p : Measure ℝ := gaussianReal 0 1
  let q : Measure ℝ := gaussianReal 0 0
  have hp_prob : IsProbabilityMeasure p := inferInstance
  have hq_prob : IsProbabilityMeasure q := inferInstance
  have hk_pos : ∀ x y : ℝ, 0 < k x y := gaussianKernel_pos one_ne_zero
  have hk_norm : ∀ y : ℝ, ∫ x, k x y = 1 := by
    intro y
    have hconv : (fun x : ℝ ↦ k x y) =
        fun x : ℝ ↦ (2 * Real.pi * 1 ^ 2) ^ (-(1 : ℝ) / 2) *
          Real.exp (-(1 / 2 : ℝ) * (x - y) ^ 2) := by
      ext x
      simp only [k, gaussianKernel_def, Real.norm_eq_abs, sq_abs]
      ring_nf
    rw [hconv, integral_const_mul,
      integral_sub_right_eq_self (μ := volume) (fun x : ℝ ↦ Real.exp (-(1 / 2 : ℝ) * x ^ 2)) y,
      integral_gaussian (1 / 2)]
    have hsqrt : Real.sqrt (Real.pi / (1 / 2 : ℝ)) = Real.sqrt (2 * Real.pi) := by ring_nf
    have hrpow : (2 * Real.pi * 1 ^ 2) ^ (-(1 : ℝ) / 2) = (Real.sqrt (2 * Real.pi))⁻¹ := by
      simp only [one_pow, mul_one, neg_div]
      rw [Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
    rw [hsqrt, hrpow, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr (by positivity))]
  have hq_drift : ∀ x : ℝ, euclideanGradNegativeDrift k q x = -x := by
    intro x
    have hq_eq : q = Measure.dirac 0 := gaussianReal_zero_var 0
    rw [euclideanGradNegativeDrift_def, hq_eq, integral_dirac, integral_dirac]
    simp only [k, gradient_gaussianKernel one_ne_zero, one_pow, div_one, one_mul, zero_sub,
      smul_eq_mul]
    have hne : gaussianKernel (E := ℝ) 1 1 x 0 ≠ 0 := (hk_pos x 0).ne'
    calc
      (gaussianKernel (E := ℝ) 1 1 x 0)⁻¹ * (gaussianKernel (E := ℝ) 1 1 x 0 * -x)
        = ((gaussianKernel (E := ℝ) 1 1 x 0)⁻¹ * gaussianKernel (E := ℝ) 1 1 x 0) * -x := by ring
      _ = 1 * -x := by rw [inv_mul_cancel₀ hne]
      _ = -x := one_mul _
  have hp_density : ∀ x : ℝ,
      kernelSmoothedDensity k p x =
        (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-x ^ 2 / 4) * Real.sqrt Real.pi := by
    intro x
    rw [kernelSmoothedDensity_def, integral_gaussianReal_eq_integral_smul one_ne_zero]
    have hprod : (fun y : ℝ ↦ gaussianPDFReal 0 1 y • k x y) =
        fun y : ℝ ↦ ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-x ^ 2 / 4)) * Real.exp (-1 * (y - x / 2) ^ 2) := by
      ext y
      simp only [gaussianPDFReal_def, k, gaussianKernel_def, smul_eq_mul, sub_zero,
        NNReal.coe_one, mul_one, one_pow, Nat.cast_one, Real.norm_eq_abs, sq_abs]
      have hrpow : (2 * Real.pi) ^ (-(1 : ℝ) / 2) = (Real.sqrt (2 * Real.pi))⁻¹ := by
        rw [neg_div, Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
      rw [hrpow]
      calc
        (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-y ^ 2 / 2) *
            ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(x - y) ^ 2 / 2))
          = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
              (Real.exp (-y ^ 2 / 2) * Real.exp (-(x - y) ^ 2 / 2)) := by ring
        _ = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
              Real.exp (-y ^ 2 / 2 + -(x - y) ^ 2 / 2) := by rw [← Real.exp_add]
        _ = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
              Real.exp (-x ^ 2 / 4 + -1 * (y - x / 2) ^ 2) := by
            congr 2
            ring
        _ = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
              (Real.exp (-x ^ 2 / 4) * Real.exp (-1 * (y - x / 2) ^ 2)) := by rw [Real.exp_add]
        _ = (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
              Real.exp (-x ^ 2 / 4) * Real.exp (-1 * (y - x / 2) ^ 2) := by ring
    rw [hprod, integral_const_mul,
      integral_sub_right_eq_self (μ := volume) (fun y : ℝ ↦ Real.exp (-1 * y ^ 2)) (x / 2),
      integral_gaussian 1, div_one]
  have hp_drift : ∀ x : ℝ, euclideanGradPositiveDrift k p x = -x / 2 := by
    intro x
    have hdiff := hasKernelIntegralDiffAt_gaussian (E := ℝ) (d := 1) (τ := 1) one_ne_zero p x
    have hgrad_int := gradient_kernelSmoothedDensity hdiff
    have hd_eq : kernelSmoothedDensity k p =
        fun z : ℝ ↦ ((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
          Real.sqrt Real.pi) * Real.exp (-z ^ 2 / 4) := by
      ext z
      rw [hp_density z]
      ring
    have hderiv : HasDerivAt (kernelSmoothedDensity k p)
        (((Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
          Real.sqrt Real.pi) * (Real.exp (-x ^ 2 / 4) * (-x / 2))) x := by
      rw [hd_eq]
      have harg : HasDerivAt (fun z : ℝ ↦ -z ^ 2 / 4) (-x / 2) x := by
        convert ((hasDerivAt_pow 2 x).neg.div_const (4 : ℝ)) using 1
        ring
      exact ((Real.hasDerivAt_exp (-x ^ 2 / 4)).comp x harg).const_mul _
    rw [euclideanGradPositiveDrift_def, ← kernelSmoothedDensity_def, ← hgrad_int,
      gradient_eq_deriv', hderiv.deriv, hp_density x]
    set A : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
      Real.exp (-x ^ 2 / 4) * Real.sqrt Real.pi
    have hA : A ≠ 0 := by positivity
    have hnum : (Real.sqrt (2 * Real.pi))⁻¹ * (Real.sqrt (2 * Real.pi))⁻¹ *
        Real.sqrt Real.pi * (Real.exp (-x ^ 2 / 4) * (-x / 2)) = A * (-x / 2) := by
      dsimp [A]
      ring
    rw [hnum, smul_eq_mul]
    calc
      A⁻¹ * (A * (-x / 2)) = (A⁻¹ * A) * (-x / 2) := by ring
      _ = 1 * (-x / 2) := by rw [inv_mul_cancel₀ hA]
      _ = -x / 2 := one_mul _
  refine ⟨k, p, q, hp_prob, hq_prob, hk_pos, hk_norm, ?_, ?_⟩
  · intro x
    rw [hp_drift x, hq_drift x]
    simp only [smul_eq_mul]
    ring
  · intro hpq
    have h0 := congrArg (fun μ : Measure ℝ ↦ μ ({0} : Set ℝ)) hpq
    have hnull : NullSingletonClass p := nullSingletonClass_gaussianReal one_ne_zero
    have hp0 : p ({0} : Set ℝ) = 0 := measure_singleton 0
    have hq0 : q ({0} : Set ℝ) = 1 := by
      simp [q, gaussianReal_zero_var]
    rw [hp0, hq0] at h0
    exact zero_ne_one h0

end Identifiability

end Papers.arxiv_2605_10727
