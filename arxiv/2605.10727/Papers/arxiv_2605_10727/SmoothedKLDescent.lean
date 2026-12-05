module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maria Esteban-Casadevall, Jorge
   Carrasco-Pollo, Max Welling, Jan-Willem van de Meent, Erik J. Bekkers, Floor Eijkelboom,
   "Kernel-Gradient Drifting Models", arXiv:2605.10727 (v1), https://arxiv.org/abs/2605.10727.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.WithDensity
public import Papers.arxiv_2605_10727.EuclideanDrifting
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Trace
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# Smoothed-KL Descent and Stein Operator Identities

This module formalizes Section 3.5 (`Proposition 3.4`) and Appendix D of
*Kernel-Gradient Drifting Models* (`arXiv:2605.10727v1`):

* Spatial divergence `div v(z) = Tr(Df(v)(z))` and the Stein operator trace
  `Tr(A_p v(z)) = ⟪∇ log p(z), v(z)⟫ + div v(z)` on a finite-dimensional real inner product
  space.
* Product divergence identity `div(q • v)(z) = ⟪∇ q(z), v(z)⟫ + q(z) div v(z)` and Stein's
  identity under integration by parts (`∫ div(q • v) = 0`), specialized to smoothed densities
  `p̂_k`, `q̂_k` and the kernel-gradient drift field `V^∇_{p, q}`.
* First variation of the smoothed KL divergence
  `δ D_KL(q̂_k ‖ p̂_k)[v] = -∫ Tr(A_{p̂_k} v(z)) q̂_k(z) dz = -∫ ⟪V^∇_{p, q}(z), v(z)⟫ q̂_k(z) dz`,
  `L²(q̂_k)` Cauchy-Schwarz inequality, and Proposition 3.4 showing that the kernel-gradient drift
  direction achieves the steepest infinitesimal decrease of smoothed KL divergence among vector
  fields of bounded `L²(q̂_k)` norm.
* Data-processing contraction `klDiv_smoothed_le` (`D_KL(κ ∘ₘ ν ‖ κ ∘ₘ μ) ≤ D_KL(ν ‖ μ)`) for
  Markov smoothing kernels `κ`, constructive realization `smoothingKernel` from a normalized
  kernel `k`, and the zero-KL characterization `klDiv_smoothingKernel_eq_zero_iff`
  (`D_KL(κ ∘ₘ ν ‖ κ ∘ₘ μ) = 0 ↔ μ = ν`) for characteristic kernels.

All results are proved under standard Lean axioms.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory InformationTheory Filter Topology
open scoped InnerProductSpace Real ENNReal NNReal

namespace Papers.arxiv_2605_10727

section SteinOperator

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Spatial divergence `div v(z) = Tr(Df(v)(z))` of a vector field `v : E → E` on a
finite-dimensional real inner product space. -/
def divergence (v : E → E) (z : E) : ℝ :=
  LinearMap.trace ℝ E (fderiv ℝ v z)

omit [FiniteDimensional ℝ E] in
theorem divergence_def (v : E → E) (z : E) :
    divergence v z = LinearMap.trace ℝ E (fderiv ℝ v z) :=
  rfl

/-- Trace of the Stein operator `Tr(A_p v(z)) = ⟪score(z), v(z)⟫ + div v(z)` associated with a
score field `score : E → E` and vector field `v : E → E`. -/
def steinOperatorTrace (score : E → E) (v : E → E) (z : E) : ℝ :=
  inner ℝ (score z) (v z) + divergence v z

omit [FiniteDimensional ℝ E] in
theorem steinOperatorTrace_def (score : E → E) (v : E → E) (z : E) :
    steinOperatorTrace score v z = inner ℝ (score z) (v z) + divergence v z :=
  rfl

/-- Product rule for spatial divergence:
`div(q • v)(z) = ⟪∇ q(z), v(z)⟫ + q(z) * div v(z)`. -/
theorem divergence_smul {q : E → ℝ} {v : E → E} {z : E}
    (hq : DifferentiableAt ℝ q z) (hv : DifferentiableAt ℝ v z) :
    divergence (fun w ↦ q w • v w) z = inner ℝ (gradient q z) (v z) + q z * divergence v z := by
  have hf : fderiv ℝ (fun w ↦ q w • v w) z =
      q z • fderiv ℝ v z + (fderiv ℝ q z).smulRight (v z) :=
    fderiv_smul hq hv
  have hlin : (fderiv ℝ (fun w ↦ q w • v w) z).toLinearMap =
      q z • (fderiv ℝ v z).toLinearMap + (fderiv ℝ q z).toLinearMap.smulRight (v z) := by
    ext u
    simp [hf]
  rw [divergence_def, hlin, map_add, map_smul, LinearMap.trace_smulRight, smul_eq_mul,
    ← toDual_gradient]
  simp [divergence_def, add_comm]

/-- Logarithmic gradient identity `∇ q(z) = q(z) • ∇ log q(z)` at points where `q(z) > 0`. -/
theorem gradient_eq_smul_gradient_log {q : E → ℝ} {z : E}
    (hq : DifferentiableAt ℝ q z) (hq_pos : 0 < q z) :
    gradient q z = q z • gradient (Real.log ∘ q) z := by
  have hlog : HasFDerivAt (Real.log ∘ q) ((q z)⁻¹ • fderiv ℝ q z) z :=
    (Real.hasDerivAt_log hq_pos.ne').comp_hasFDerivAt z hq.hasFDerivAt
  have hfd : fderiv ℝ (Real.log ∘ q) z = (q z)⁻¹ • fderiv ℝ q z := hlog.fderiv
  have hgrad : gradient (Real.log ∘ q) z = (q z)⁻¹ • gradient q z := by
    apply (InnerProductSpace.toDual ℝ E).injective
    rw [map_smul, toDual_gradient, toDual_gradient, hfd]
  rw [hgrad, smul_smul, mul_inv_cancel₀ hq_pos.ne', one_smul]

/-- Inner-product form of the logarithmic gradient identity:
`⟪∇ q(z), v(z)⟫ = ⟪∇ log q(z), v(z)⟫ * q(z)` when `q(z) > 0`. -/
private lemma inner_gradient_eq_mul_inner_gradient_log {q : E → ℝ} (v : E → E) {z : E}
    (hq : DifferentiableAt ℝ q z) (hq_pos : 0 < q z) :
    inner ℝ (gradient q z) (v z) = inner ℝ (gradient (Real.log ∘ q) z) (v z) * q z := by
  rw [gradient_eq_smul_gradient_log hq hq_pos, inner_smul_left, RCLike.conj_to_real, mul_comm]

/-- Pointwise algebraic identity relating the weighted Stein operator trace to the flux
divergence `div(q • v)` and the score-difference pairing:
`Tr(A_p v(z)) * q(z) = div(q • v)(z) + ⟪∇ log p(z) - ∇ log q(z), v(z)⟫ * q(z)`. -/
theorem steinOperatorTrace_mul_eq_divergence_sub (p q : E → ℝ) (v : E → E) {z : E}
    (hq : DifferentiableAt ℝ q z) (hv : DifferentiableAt ℝ v z) (hq_pos : 0 < q z) :
    steinOperatorTrace (gradient (Real.log ∘ p)) v z * q z =
      divergence (fun w ↦ q w • v w) z +
        inner ℝ (gradient (Real.log ∘ p) z - gradient (Real.log ∘ q) z) (v z) * q z := by
  have hdiv := divergence_smul hq hv
  have hlog := inner_gradient_eq_mul_inner_gradient_log v hq hq_pos
  rw [steinOperatorTrace_def, add_mul, inner_sub_left, sub_mul]
  linarith

section IntegrationByParts

variable [MeasurableSpace E] [BorelSpace E]

/-- **Stein's identity under integration by parts (Appendix D, Eqs. 1368–1395)**: when the
boundary flux integral vanishes (`∫ z, div(q • v)(z) = 0`), the `q`-weighted expectation of the
Stein operator trace `Tr(A_p v)` equals the `q`-weighted expectation of the score-difference
inner product `⟪∇ log p - ∇ log q, v⟫`. -/
theorem stein_identity_of_ibp {p q : E → ℝ} {v : E → E}
    (hq : Differentiable ℝ q) (hv : Differentiable ℝ v) (hq_pos : ∀ z, 0 < q z)
    (hdiv_int : Integrable (fun z ↦ divergence (fun w ↦ q w • v w) z))
    (hdiff_int :
      Integrable (fun z ↦ inner ℝ (gradient (Real.log ∘ p) z - gradient (Real.log ∘ q) z) (v z) *
        q z))
    (hibp : ∫ z, divergence (fun w ↦ q w • v w) z = 0) :
    (∫ z, steinOperatorTrace (gradient (Real.log ∘ p)) v z * q z) =
      ∫ z, inner ℝ (gradient (Real.log ∘ p) z - gradient (Real.log ∘ q) z) (v z) * q z := by
  have hpt : (fun z ↦ steinOperatorTrace (gradient (Real.log ∘ p)) v z * q z) =
      fun z ↦ divergence (fun w ↦ q w • v w) z +
        inner ℝ (gradient (Real.log ∘ p) z - gradient (Real.log ∘ q) z) (v z) * q z := by
    ext z
    exact steinOperatorTrace_mul_eq_divergence_sub p q v (hq z) (hv z) (hq_pos z)
  rw [hpt, integral_add hdiv_int hdiff_int, hibp, zero_add]

/-- **Stein's identity for the kernel-gradient drift field**: substituting the kernel-smoothed
densities `p̂_k` and `q̂_k` and applying smoothed score-ratio matching (`V^∇_{μ, ν} = ∇ log p̂_k -
∇ log q̂_k`), the `q̂_k`-weighted Stein trace equals the `q̂_k`-weighted pairing with
`V^∇_{μ, ν}`. -/
theorem stein_identity_kernelGradDrift {k : E → E → ℝ}
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {v : E → E}
    (hk_pos : ∀ x y, 0 < k x y)
    (hdiff_μ : ∀ x, HasKernelIntegralDiffAt k μ x)
    (hdiff_ν : ∀ x, HasKernelIntegralDiffAt k ν x)
    (hv : Differentiable ℝ v)
    (hdiv_int :
      Integrable (fun z ↦ divergence (fun w ↦ kernelSmoothedDensity k ν w • v w) z))
    (hinner_int :
      Integrable (fun z ↦ inner ℝ (euclideanGradDriftField k μ ν z) (v z) *
        kernelSmoothedDensity k ν z))
    (hibp : ∫ z, divergence (fun w ↦ kernelSmoothedDensity k ν w • v w) z = 0) :
    (∫ z, steinOperatorTrace (gradient (Real.log ∘ kernelSmoothedDensity k μ)) v z *
        kernelSmoothedDensity k ν z) =
      ∫ z, inner ℝ (euclideanGradDriftField k μ ν z) (v z) * kernelSmoothedDensity k ν z := by
  have hq_diff : Differentiable ℝ (kernelSmoothedDensity k ν) := fun z ↦
    (hasGradientAt_kernelSmoothedDensity (hdiff_ν z)).differentiableAt
  have hq_pos : ∀ z, 0 < kernelSmoothedDensity k ν z := fun z ↦ by
    rcases hdiff_ν z with ⟨_, _, _, _, hk_int, _, _, _⟩
    exact kernelSmoothedDensity_pos (hk_pos z) hk_int
  have hscore_eq :
      (fun z ↦ inner ℝ (gradient (Real.log ∘ kernelSmoothedDensity k μ) z -
        gradient (Real.log ∘ kernelSmoothedDensity k ν) z) (v z) * kernelSmoothedDensity k ν z) =
      (fun z ↦ inner ℝ (euclideanGradDriftField k μ ν z) (v z) * kernelSmoothedDensity k ν z) := by
    ext z
    rw [← euclideanGradDriftField_eq_grad_log_sub (hk_pos z) (hdiff_μ z) (hdiff_ν z)]
  have hdiff_int :
      Integrable
        (fun z ↦ inner ℝ (gradient (Real.log ∘ kernelSmoothedDensity k μ) z -
          gradient (Real.log ∘ kernelSmoothedDensity k ν) z) (v z) *
          kernelSmoothedDensity k ν z) := by
    rwa [hscore_eq]
  rw [stein_identity_of_ibp hq_diff hv hq_pos hdiv_int hdiff_int hibp, hscore_eq]

end IntegrationByParts

end SteinOperator

section SteepestKLDescent

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- First variation of the smoothed KL divergence `D_KL(q̂ ‖ p̂)` along a transport vector field
`v : E → E`: `δ D_KL(q̂ ‖ p̂)[v] = - ∫ z, Tr(A_{p̂} v(z)) * q̂(z) dz` (Appendix D, Eq. 1352). -/
def smoothedKLFirstVariation (p q : E → ℝ) (v : E → E) : ℝ :=
  -∫ z, steinOperatorTrace (gradient (Real.log ∘ p)) v z * q z

theorem smoothedKLFirstVariation_def (p q : E → ℝ) (v : E → E) :
    smoothedKLFirstVariation p q v =
      -∫ z, steinOperatorTrace (gradient (Real.log ∘ p)) v z * q z :=
  rfl

/-- First variation of the smoothed KL divergence `D_KL(q̂_k ‖ p̂_k)` expressed as the negative
`q̂_k`-weighted inner product with the kernel-gradient drift field `V^∇_{μ, ν}`. -/
theorem smoothedKLFirstVariation_eq_neg_inner_gradDrift {k : E → E → ℝ}
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {v : E → E}
    (hk_pos : ∀ x y, 0 < k x y)
    (hdiff_μ : ∀ x, HasKernelIntegralDiffAt k μ x)
    (hdiff_ν : ∀ x, HasKernelIntegralDiffAt k ν x)
    (hv : Differentiable ℝ v)
    (hdiv_int :
      Integrable (fun z ↦ divergence (fun w ↦ kernelSmoothedDensity k ν w • v w) z))
    (hinner_int :
      Integrable (fun z ↦ inner ℝ (euclideanGradDriftField k μ ν z) (v z) *
        kernelSmoothedDensity k ν z))
    (hibp : ∫ z, divergence (fun w ↦ kernelSmoothedDensity k ν w • v w) z = 0) :
    smoothedKLFirstVariation (kernelSmoothedDensity k μ) (kernelSmoothedDensity k ν) v =
      -∫ z, inner ℝ (euclideanGradDriftField k μ ν z) (v z) * kernelSmoothedDensity k ν z := by
  rw [smoothedKLFirstVariation_def,
    stein_identity_kernelGradDrift hk_pos hdiff_μ hdiff_ν hv hdiv_int hinner_int hibp]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
/-- Algebraic expansion of `‖z • V x - v x‖ ^ 2 * q x` when `z = t`. -/
private theorem norm_smul_sub_sq_mul (V v : E → E) (q : E → ℝ) (t z : ℝ) (x : E)
    (hz : z = t) :
    ‖z • V x - v x‖ ^ 2 * q x =
      t ^ 2 * (‖V x‖ ^ 2 * q x) - 2 * t * (inner ℝ (V x) (v x) * q x) + ‖v x‖ ^ 2 * q x := by
  subst hz
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_comm (v x) (V x),
    real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  ring

/-- `L²(q)` Cauchy-Schwarz inequality for vector fields weighted by a nonnegative density `q`:
`(∫ z, ⟪V(z), v(z)⟫ * q(z)) ^ 2 ≤ (∫ z, ‖V(z)‖ ^ 2 * q(z)) * (∫ z, ‖v(z)‖ ^ 2 * q(z))`. -/
theorem integral_inner_mul_le_L2 {V v : E → E} {q : E → ℝ}
    (hq_nonneg : ∀ z, 0 ≤ q z)
    (hV_int : Integrable (fun z ↦ ‖V z‖ ^ 2 * q z))
    (hv_int : Integrable (fun z ↦ ‖v z‖ ^ 2 * q z))
    (hVv_int : Integrable (fun z ↦ inner ℝ (V z) (v z) * q z)) :
    (∫ z, inner ℝ (V z) (v z) * q z) ^ 2 ≤
      (∫ z, ‖V z‖ ^ 2 * q z) * (∫ z, ‖v z‖ ^ 2 * q z) := by
  set A : ℝ := ∫ z, ‖V z‖ ^ 2 * q z
  set B : ℝ := ∫ z, inner ℝ (V z) (v z) * q z
  set C : ℝ := ∫ z, ‖v z‖ ^ 2 * q z
  have hA_nonneg : 0 ≤ A := integral_nonneg fun z ↦ mul_nonneg (sq_nonneg _) (hq_nonneg z)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := by
    intro t
    have hpt_nonneg : ∀ x : E, 0 ≤ ‖t • V x - v x‖ ^ 2 * q x := fun x ↦
      mul_nonneg (sq_nonneg _) (hq_nonneg x)
    have hpt_eq : (fun x : E ↦ ‖t • V x - v x‖ ^ 2 * q x) =
        fun x : E ↦ t ^ 2 * (‖V x‖ ^ 2 * q x) -
          2 * t * (inner ℝ (V x) (v x) * q x) + ‖v x‖ ^ 2 * q x := by
      ext x
      exact norm_smul_sub_sq_mul V v q t t x rfl
    have hint_poly : (∫ x, ‖t • V x - v x‖ ^ 2 * q x) = t ^ 2 * A - 2 * t * B + C := by
      rw [hpt_eq,
        integral_add
          (f := fun x : E ↦ t ^ 2 * (‖V x‖ ^ 2 * q x) - 2 * t * (inner ℝ (V x) (v x) * q x))
          (g := fun x : E ↦ ‖v x‖ ^ 2 * q x)
          ((hV_int.const_mul (t ^ 2)).sub (hVv_int.const_mul (2 * t))) hv_int,
        integral_sub
          (f := fun x : E ↦ t ^ 2 * (‖V x‖ ^ 2 * q x))
          (g := fun x : E ↦ 2 * t * (inner ℝ (V x) (v x) * q x))
          (hV_int.const_mul (t ^ 2)) (hVv_int.const_mul (2 * t)),
        integral_const_mul, integral_const_mul]
    rw [← hint_poly]
    exact integral_nonneg hpt_nonneg
  by_cases hA : A = 0
  · have hB : B = 0 := by
      by_contra hB_ne
      have hspec := hquad ((C + 1) / (2 * B))
      rw [hA] at hspec
      have hmul : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by field_simp [hB_ne]
      linarith
    have hC_nonneg : 0 ≤ C := integral_nonneg fun z ↦ mul_nonneg (sq_nonneg _) (hq_nonneg z)
    rw [hA, hB]
    linarith
  · have hA_pos : 0 < A := lt_of_le_of_ne hA_nonneg (Ne.symm hA)
    have hspec := hquad (B / A)
    have hsimp : (B / A) ^ 2 * A - 2 * (B / A) * B + C = (-B ^ 2 + A * C) / A := by
      field_simp [hA]
      ring
    rw [hsimp, div_nonneg_iff] at hspec
    rcases hspec with ⟨hnum, _⟩ | ⟨_, hden⟩
    · linarith
    · linarith

/-- **Steepest smoothed-KL descent direction (Proposition 3.4, `prop:smoothed_kl_descent`)**:
among all vector fields `v : E → E` whose `L²(q̂_k)` norm does not exceed that of the
kernel-gradient drift `V = V^∇_{μ, ν}`, the kernel-gradient drift direction minimizes the first
variation `-∫ ⟪V(z), v(z)⟫ q̂_k(z) dz` of `D_KL(q̂_k ‖ p̂_k)`. -/
theorem steepest_kl_descent_direction {k : E → E → ℝ} {μ ν : Measure E} {v : E → E}
    (hk_nonneg : ∀ x y, 0 ≤ k x y)
    (hV_int :
      Integrable (fun z ↦ ‖euclideanGradDriftField k μ ν z‖ ^ 2 * kernelSmoothedDensity k ν z))
    (hv_int : Integrable (fun z ↦ ‖v z‖ ^ 2 * kernelSmoothedDensity k ν z))
    (hVv_int :
      Integrable (fun z ↦ inner ℝ (euclideanGradDriftField k μ ν z) (v z) *
        kernelSmoothedDensity k ν z))
    (hbound :
      (∫ z, ‖v z‖ ^ 2 * kernelSmoothedDensity k ν z) ≤
        ∫ z, ‖euclideanGradDriftField k μ ν z‖ ^ 2 * kernelSmoothedDensity k ν z) :
    (-∫ z, inner ℝ (euclideanGradDriftField k μ ν z) (euclideanGradDriftField k μ ν z) *
        kernelSmoothedDensity k ν z) ≤
      -∫ z, inner ℝ (euclideanGradDriftField k μ ν z) (v z) * kernelSmoothedDensity k ν z := by
  set V : E → E := euclideanGradDriftField k μ ν
  set q : E → ℝ := kernelSmoothedDensity k ν
  have hq_nonneg : ∀ z, 0 ≤ q z := fun z ↦ integral_nonneg fun y ↦ hk_nonneg z y
  have hA_nonneg : 0 ≤ ∫ z, ‖V z‖ ^ 2 * q z :=
    integral_nonneg fun z ↦ mul_nonneg (sq_nonneg _) (hq_nonneg z)
  have hcs := integral_inner_mul_le_L2 hq_nonneg hV_int hv_int hVv_int
  have hsq : (∫ z, inner ℝ (V z) (v z) * q z) ^ 2 ≤ (∫ z, ‖V z‖ ^ 2 * q z) ^ 2 := by
    calc
      (∫ z, inner ℝ (V z) (v z) * q z) ^ 2
        ≤ (∫ z, ‖V z‖ ^ 2 * q z) * (∫ z, ‖v z‖ ^ 2 * q z) := hcs
      _ ≤ (∫ z, ‖V z‖ ^ 2 * q z) * (∫ z, ‖V z‖ ^ 2 * q z) :=
          mul_le_mul_of_nonneg_left hbound hA_nonneg
      _ = (∫ z, ‖V z‖ ^ 2 * q z) ^ 2 := (sq _).symm
  have hle : (∫ z, inner ℝ (V z) (v z) * q z) ≤ ∫ z, ‖V z‖ ^ 2 * q z := by
    nlinarith [sq_nonneg (∫ z, inner ℝ (V z) (v z) * q z)]
  have hself : (∫ z, inner ℝ (V z) (V z) * q z) = ∫ z, ‖V z‖ ^ 2 * q z := by
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    dsimp only
    rw [real_inner_self_eq_norm_sq]
  rw [hself]
  linarith

/-- Corollary of Proposition 3.4 in terms of `smoothedKLFirstVariation`: under the Stein IBP
conditions for `V = V^∇_{μ, ν}` and `v`, `V` achieves a smaller (more negative) smoothed KL
first variation than any vector field `v` with `‖v‖_{L²(q̂_k)} ≤ ‖V‖_{L²(q̂_k)}`. -/
theorem smoothedKLFirstVariation_gradDrift_le {k : E → E → ℝ}
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {v : E → E}
    (hk_pos : ∀ x y, 0 < k x y)
    (hdiff_μ : ∀ x, HasKernelIntegralDiffAt k μ x)
    (hdiff_ν : ∀ x, HasKernelIntegralDiffAt k ν x)
    (hV_diff : Differentiable ℝ (euclideanGradDriftField k μ ν))
    (hv_diff : Differentiable ℝ v)
    (hV_div_int :
      Integrable (fun z ↦ divergence (fun w ↦ kernelSmoothedDensity k ν w •
        euclideanGradDriftField k μ ν w) z))
    (hv_div_int :
      Integrable (fun z ↦ divergence (fun w ↦ kernelSmoothedDensity k ν w • v w) z))
    (hV_int :
      Integrable (fun z ↦ ‖euclideanGradDriftField k μ ν z‖ ^ 2 * kernelSmoothedDensity k ν z))
    (hv_int : Integrable (fun z ↦ ‖v z‖ ^ 2 * kernelSmoothedDensity k ν z))
    (hVv_int :
      Integrable (fun z ↦ inner ℝ (euclideanGradDriftField k μ ν z) (v z) *
        kernelSmoothedDensity k ν z))
    (hV_ibp :
      ∫ z, divergence (fun w ↦ kernelSmoothedDensity k ν w •
        euclideanGradDriftField k μ ν w) z = 0)
    (hv_ibp : ∫ z, divergence (fun w ↦ kernelSmoothedDensity k ν w • v w) z = 0)
    (hbound :
      (∫ z, ‖v z‖ ^ 2 * kernelSmoothedDensity k ν z) ≤
        ∫ z, ‖euclideanGradDriftField k μ ν z‖ ^ 2 * kernelSmoothedDensity k ν z) :
    smoothedKLFirstVariation (kernelSmoothedDensity k μ) (kernelSmoothedDensity k ν)
        (euclideanGradDriftField k μ ν) ≤
      smoothedKLFirstVariation (kernelSmoothedDensity k μ) (kernelSmoothedDensity k ν) v := by
  have hVV_int :
      Integrable (fun z ↦ inner ℝ (euclideanGradDriftField k μ ν z)
        (euclideanGradDriftField k μ ν z) * kernelSmoothedDensity k ν z) := by
    have heq : (fun z ↦ inner ℝ (euclideanGradDriftField k μ ν z)
        (euclideanGradDriftField k μ ν z) * kernelSmoothedDensity k ν z) =
        fun z ↦ ‖euclideanGradDriftField k μ ν z‖ ^ 2 * kernelSmoothedDensity k ν z := by
      ext z
      rw [real_inner_self_eq_norm_sq]
    rwa [heq]
  rw [smoothedKLFirstVariation_eq_neg_inner_gradDrift hk_pos hdiff_μ hdiff_ν hV_diff
        hV_div_int hVV_int hV_ibp,
      smoothedKLFirstVariation_eq_neg_inner_gradDrift hk_pos hdiff_μ hdiff_ν hv_diff
        hv_div_int hVv_int hv_ibp]
  exact steepest_kl_descent_direction (fun x y ↦ (hk_pos x y).le) hV_int hv_int hVv_int hbound

/-- Along any positively scaled kernel-gradient drift direction `c • V^∇_{μ, ν}` (`c ≥ 0`),
the smoothed KL first variation equals `- c * ∫ z, ‖V^∇_{μ, ν}(z)‖ ^ 2 * q̂_k(z) dz ≤ 0`. -/
theorem smoothedKLFirstVariation_smul_gradDrift {k : E → E → ℝ}
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {c : ℝ}
    (hk_pos : ∀ x y, 0 < k x y)
    (hdiff_μ : ∀ x, HasKernelIntegralDiffAt k μ x)
    (hdiff_ν : ∀ x, HasKernelIntegralDiffAt k ν x)
    (hV_diff : Differentiable ℝ (euclideanGradDriftField k μ ν))
    (hdiv_int :
      Integrable (fun z ↦ divergence (fun w ↦ kernelSmoothedDensity k ν w •
        (c • euclideanGradDriftField k μ ν w)) z))
    (hV_int :
      Integrable (fun z ↦ ‖euclideanGradDriftField k μ ν z‖ ^ 2 * kernelSmoothedDensity k ν z))
    (hibp :
      ∫ z, divergence (fun w ↦ kernelSmoothedDensity k ν w •
        (c • euclideanGradDriftField k μ ν w)) z = 0) :
    smoothedKLFirstVariation (kernelSmoothedDensity k μ) (kernelSmoothedDensity k ν)
        (fun z ↦ c • euclideanGradDriftField k μ ν z) =
      -c * ∫ z, ‖euclideanGradDriftField k μ ν z‖ ^ 2 * kernelSmoothedDensity k ν z := by
  have hpt : (fun z ↦ inner ℝ (euclideanGradDriftField k μ ν z)
      (c • euclideanGradDriftField k μ ν z) * kernelSmoothedDensity k ν z) =
      fun z ↦ c * (‖euclideanGradDriftField k μ ν z‖ ^ 2 * kernelSmoothedDensity k ν z) := by
    ext z
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    ring
  have hinner_int :
      Integrable (fun z ↦ inner ℝ (euclideanGradDriftField k μ ν z)
        (c • euclideanGradDriftField k μ ν z) * kernelSmoothedDensity k ν z) := by
    rw [hpt]
    exact hV_int.const_mul c
  rw [smoothedKLFirstVariation_eq_neg_inner_gradDrift
    (v := fun z ↦ c • euclideanGradDriftField k μ ν z)
    hk_pos hdiff_μ hdiff_ν (hV_diff.const_smul c) hdiv_int hinner_int hibp, hpt, integral_const_mul]
  ring

end SteepestKLDescent

section SmoothedKLDataProcessing

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] in
/-- **Smoothed KL data-processing contraction (Appendix D, line 1404)**: applying any Markov
smoothing kernel `κ : ProbabilityTheory.Kernel E E` contracts the Kullback-Leibler divergence:
`D_KL(κ ∘ₘ ν ‖ κ ∘ₘ μ) ≤ D_KL(ν ‖ μ)`. -/
theorem klDiv_smoothed_le (κ : ProbabilityTheory.Kernel E E) [IsMarkovKernel κ]
    (μ ν : Measure E) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    InformationTheory.klDiv (κ ∘ₘ ν) (κ ∘ₘ μ) ≤ InformationTheory.klDiv ν μ :=
  InformationTheory.klDiv_comp_right_le ν μ κ

/-- **Zero-KL characterization for characteristic smoothing kernels (Appendix D, line 1404)**:
when the Markov-smoothed measures `κ ∘ₘ ν` and `κ ∘ₘ μ` have continuous densities
`kernelSmoothedDensity k ν` and `kernelSmoothedDensity k μ` with respect to Lebesgue `volume` and
`k` is characteristic, `D_KL(κ ∘ₘ ν ‖ κ ∘ₘ μ) = 0 ↔ μ = ν`. -/
theorem klDiv_smoothed_eq_zero_iff {k : E → E → ℝ}
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {κ : ProbabilityTheory.Kernel E E} [IsMarkovKernel κ]
    (hk_nonneg : ∀ x y, 0 ≤ k x y)
    (hk_char : IsCharacteristicKernel k)
    (hp_cont : Continuous (kernelSmoothedDensity k μ))
    (hq_cont : Continuous (kernelSmoothedDensity k ν))
    (hκ_μ : κ ∘ₘ μ = volume.withDensity (fun x ↦ ENNReal.ofReal (kernelSmoothedDensity k μ x)))
    (hκ_ν : κ ∘ₘ ν = volume.withDensity (fun x ↦ ENNReal.ofReal (kernelSmoothedDensity k ν x))) :
    InformationTheory.klDiv (κ ∘ₘ ν) (κ ∘ₘ μ) = 0 ↔ μ = ν := by
  rw [InformationTheory.klDiv_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  have hdens :
      volume.withDensity (fun x ↦ ENNReal.ofReal (kernelSmoothedDensity k μ x)) =
        volume.withDensity (fun x ↦ ENNReal.ofReal (kernelSmoothedDensity k ν x)) := by
    rw [← hκ_μ, ← hκ_ν, h]
  have hp_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (kernelSmoothedDensity k μ x)) volume :=
    (ENNReal.continuous_ofReal.comp hp_cont).measurable.aemeasurable
  have hq_meas : AEMeasurable (fun x ↦ ENNReal.ofReal (kernelSmoothedDensity k ν x)) volume :=
    (ENNReal.continuous_ofReal.comp hq_cont).measurable.aemeasurable
  have hae : (fun x ↦ ENNReal.ofReal (kernelSmoothedDensity k μ x)) =ᵐ[volume]
      (fun x ↦ ENNReal.ofReal (kernelSmoothedDensity k ν x)) :=
    (withDensity_eq_iff_of_sigmaFinite hp_meas hq_meas).mp hdens
  have heq_fun : (fun x ↦ ENNReal.ofReal (kernelSmoothedDensity k μ x)) =
      (fun x ↦ ENNReal.ofReal (kernelSmoothedDensity k ν x)) :=
    ((ENNReal.continuous_ofReal.comp hp_cont).ae_eq_iff_eq (μ := volume)
      (ENNReal.continuous_ofReal.comp hq_cont)).mp hae
  refine hk_char μ ν fun x ↦ ?_
  have hx := congrFun heq_fun x
  have hp_nonneg : 0 ≤ kernelSmoothedDensity k μ x := integral_nonneg fun y ↦ hk_nonneg x y
  have hq_nonneg : 0 ≤ kernelSmoothedDensity k ν x := integral_nonneg fun y ↦ hk_nonneg x y
  exact (ENNReal.ofReal_eq_ofReal_iff hp_nonneg hq_nonneg).mp hx

/-- Constructive Markov transition kernel `y ↦ volume.withDensity (fun x ↦ ENNReal.ofReal (k x y))`
induced by a spatial smoothing kernel `k : E → E → ℝ`. -/
def smoothingKernel (k : E → E → ℝ) : ProbabilityTheory.Kernel E E :=
  (ProbabilityTheory.Kernel.const E volume).withDensity (fun y x ↦ ENNReal.ofReal (k x y))

/-- Every jointly measurable, nonnegative, normalized kernel `k` induces a genuine Markov
transition kernel `smoothingKernel k`. -/
theorem isMarkovKernel_smoothingKernel {k : E → E → ℝ}
    (hk_meas : Measurable (Function.uncurry k))
    (hk_nonneg : ∀ x y, 0 ≤ k x y)
    (hk_norm : ∀ y, ∫ x, k x y = 1) :
    IsMarkovKernel (smoothingKernel k) := by
  have huncurry : Measurable (Function.uncurry fun y x : E ↦ ENNReal.ofReal (k x y)) :=
    ENNReal.measurable_ofReal.comp (hk_meas.comp measurable_swap)
  refine ⟨fun y ↦ ⟨?_⟩⟩
  rw [smoothingKernel, Kernel.withDensity_apply _ huncurry, Kernel.const_apply,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hint_x : Integrable (fun x ↦ k x y) volume := by
    by_contra hnot
    have hzero : ∫ x, k x y = 0 := integral_undef hnot
    rw [hk_norm y] at hzero
    exact one_ne_zero hzero
  rw [← ofReal_integral_eq_lintegral_ofReal hint_x (ae_of_all _ fun x ↦ hk_nonneg x y),
    hk_norm y, ENNReal.ofReal_one]

/-- Composing a probability measure `μ` with `smoothingKernel k` yields the Lebesgue-absolutely
continuous measure with density `kernelSmoothedDensity k μ`. -/
theorem smoothingKernel_comp_eq_withDensity {k : E → E → ℝ}
    (hk_meas : Measurable (Function.uncurry k))
    (hk_nonneg : ∀ x y, 0 ≤ k x y)
    (μ : Measure E) [IsProbabilityMeasure μ]
    (hk_int_y : ∀ x, Integrable (fun y ↦ k x y) μ) :
    smoothingKernel k ∘ₘ μ =
      volume.withDensity (fun x ↦ ENNReal.ofReal (kernelSmoothedDensity k μ x)) := by
  have huncurry : Measurable (Function.uncurry fun y x : E ↦ ENNReal.ofReal (k x y)) :=
    ENNReal.measurable_ofReal.comp (hk_meas.comp measurable_swap)
  ext s hs
  rw [Measure.bind_apply hs (smoothingKernel k).aemeasurable, withDensity_apply _ hs]
  have hstep1 : (∫⁻ y, smoothingKernel k y s ∂μ) =
      ∫⁻ y, (∫⁻ x in s, ENNReal.ofReal (k x y) ∂volume) ∂μ := by
    refine lintegral_congr fun y ↦ ?_
    rw [smoothingKernel, Kernel.withDensity_apply _ huncurry, Kernel.const_apply,
      withDensity_apply _ hs]
  rw [hstep1, lintegral_lintegral_swap huncurry.aemeasurable]
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  rw [kernelSmoothedDensity_def,
    ofReal_integral_eq_lintegral_ofReal (hk_int_y x) (ae_of_all _ fun y ↦ hk_nonneg x y)]

/-- End-to-end smoothed KL contraction and zero-KL identifiability for the constructive Markov
smoothing kernel `smoothingKernel k`. -/
theorem klDiv_smoothingKernel_eq_zero_iff {k : E → E → ℝ}
    {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (hk_meas : Measurable (Function.uncurry k))
    (hk_nonneg : ∀ x y, 0 ≤ k x y)
    (hk_norm : ∀ y, ∫ x, k x y = 1)
    (hk_char : IsCharacteristicKernel k)
    (hk_int_μ : ∀ x, Integrable (fun y ↦ k x y) μ)
    (hk_int_ν : ∀ x, Integrable (fun y ↦ k x y) ν)
    (hp_cont : Continuous (kernelSmoothedDensity k μ))
    (hq_cont : Continuous (kernelSmoothedDensity k ν)) :
    InformationTheory.klDiv (smoothingKernel k ∘ₘ ν) (smoothingKernel k ∘ₘ μ) = 0 ↔ μ = ν := by
  have _ : IsMarkovKernel (smoothingKernel k) :=
    isMarkovKernel_smoothingKernel hk_meas hk_nonneg hk_norm
  exact klDiv_smoothed_eq_zero_iff hk_nonneg hk_char hp_cont hq_cont
    (smoothingKernel_comp_eq_withDensity hk_meas hk_nonneg μ hk_int_μ)
    (smoothingKernel_comp_eq_withDensity hk_meas hk_nonneg ν hk_int_ν)

end SmoothedKLDataProcessing

end Papers.arxiv_2605_10727
