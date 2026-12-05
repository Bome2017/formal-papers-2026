module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cătălin I. Cârstea, "A note on several
   inverse problems with generally random coefficients", arXiv:2605.20004,
   https://arxiv.org/abs/2605.20004. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Papers.arxiv_2605_20004.GreenInteriorSymbols
public import Papers.arxiv_2605_20004.RadialSphericalHarmonics

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.Sobolev.WeakDeriv.Laplacian

/-!
# Symbol Recovery, Quadratic Invariant, and Two-Atom Rigidity for Conductivity Green's Operators

Principal and subleading interior symbol recovery for $\overline{R} = \mathbb{E} R_\gamma$,
the weighted logarithmic-gradient covariance matrix $C_a(x)$ and order-`-4` invariant
$\mathcal{V}_\gamma(x, \theta) = \mathrm{tr}\,C_a(x) - \theta^T C_a(x)\theta$, reconstruction of
$C_a(x)$ for $n \ge 2$, two-atom convex-combination rigidity up to positive scalar multiples, and
random scalar-multiple non-identifiability in Lean with
standard axioms for Cătălin I. Cârstea, *"A note on several inverse problems with generally random
coefficients"* (`arXiv:2605.20004`).

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2605_20004

open Bornology ContinuousLinearMap Filter Function InnerProductSpace Laplacian MeasureTheory
open Metric Set TopologicalSpace Topology TauCeti TauCeti.PDE
open scoped Distributions ENNReal Gradient InnerProductSpace Matrix NNReal
open scoped Real RealInnerProductSpace

local notation:max "eVec " j:max => EuclideanSpace.single j (1 : ℝ)

private lemma diffAt_spc {n : ℕ} {Ω : Opens (CoordinateSpace n)} (g : SmoothPosConductivity Ω)
    {x : CoordinateSpace n} (hx : x ∈ Ω) : DifferentiableAt ℝ g.eval x :=
  (g.contDiffOn_eval.contDiffAt (Ω.isOpen.mem_nhds hx)).differentiableAt (by simp)

private lemma norm_smul_inv_self {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : E} (hv : v ≠ 0) : ‖‖v‖⁻¹ • v‖ = 1 := by
  have hp : 0 < ‖v‖ := norm_pos_iff.mpr hv
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), inv_mul_cancel₀ hp.ne']

private lemma inner_gradient_eVec {n : ℕ} {f : CoordinateSpace n → ℝ}
    {x : CoordinateSpace n} (hf : DifferentiableAt ℝ f x) (j : Fin n) :
    ⟪∇ f x, eVec j⟫_ℝ = lineDeriv ℝ f x (eVec j) := by
  rw [← toDual_apply_apply (𝕜 := ℝ), toDual_gradient, hf.lineDeriv_eq_fderiv]

private lemma inner_gradient_eq_sum_lineDeriv {n : ℕ} {f : CoordinateSpace n → ℝ}
    {x : CoordinateSpace n} (hf : DifferentiableAt ℝ f x) (ξ : CoordinateSpace n) :
    ⟪∇ f x, ξ⟫_ℝ = ∑ j : Fin n, lineDeriv ℝ f x (eVec j) * ⟪ξ, eVec j⟫_ℝ := by
  have hbas : ξ = ∑ j : Fin n, ⟪ξ, eVec j⟫_ℝ • eVec j := by
    have h0 := ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr' ξ).symm
    simp only [EuclideanSpace.basisFun_apply] at h0
    simpa only [real_inner_comm (eVec _)] using h0
  calc ⟪∇ f x, ξ⟫_ℝ
      = ⟪∇ f x, ∑ j : Fin n, ⟪ξ, eVec j⟫_ℝ • eVec j⟫_ℝ := by nth_rw 1 [hbas]
    _ = ∑ j : Fin n, ⟪ξ, eVec j⟫_ℝ * ⟪∇ f x, eVec j⟫_ℝ := by
        rw [inner_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_smul_right]
    _ = ∑ j : Fin n, lineDeriv ℝ f x (eVec j) * ⟪ξ, eVec j⟫_ℝ :=
        Finset.sum_congr rfl fun j _ ↦ by rw [inner_gradient_eVec hf j, mul_comm]

private lemma norm_sq_eq_sum_lineDeriv_sq {n : ℕ} {f : CoordinateSpace n → ℝ}
    {x : CoordinateSpace n} (hf : DifferentiableAt ℝ f x) :
    ‖∇ f x‖ ^ 2 = ∑ j : Fin n, lineDeriv ℝ f x (eVec j) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_gradient_eq_sum_lineDeriv hf (∇ f x)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [inner_gradient_eVec hf j, sq]

private lemma interiorSymbolCoeff_op_congr {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {T₁ T₂ : L2Space Ω →L[ℝ] L2Space Ω} (hT : T₁ = T₂)
    (s₁ : HasInteriorRightSymbol Ω T₁ (-2) (by norm_num))
    (s₂ : HasInteriorRightSymbol Ω T₂ (-2) (by norm_num))
    (j : ℕ) (x ξ : CoordinateSpace n) :
    interiorSymbolCoeff s₁ j x ξ = interiorSymbolCoeff s₂ j x ξ := by
  subst hT; exact interiorSymbolCoeff_congr s₁ s₂ j x ξ

private lemma interiorSymbolCoeff_op_zero {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    {T : L2Space Ω →L[ℝ] L2Space Ω} (hT : T = 0)
    (s : HasInteriorRightSymbol Ω T (-2) (by norm_num))
    (j : ℕ) (x ξ : CoordinateSpace n) : interiorSymbolCoeff s j x ξ = 0 := by
  rw [interiorSymbolCoeff_op_congr hT s (HasInteriorRightSymbol.zero Ω (-2) (by norm_num)),
    interiorSymbolCoeff_zero]

private lemma integrable_inv_eval {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {γ : 𝒳 → SmoothPosConductivity Ω}
    (hγ : IsUniformlyBoundedConductivity hΩ μ γ) {x : CoordinateSpace n} (hx : x ∈ Ω) :
    Integrable (fun ω ↦ ((γ ω).invOfIsBounded hΩ).eval x) μ :=
  integrable_smoothPosConductivity_inv_eval hΩ hγ hx

private lemma integral_inv_eval {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {γ : 𝒳 → SmoothPosConductivity Ω}
    (hγ : IsUniformlyBoundedConductivity hΩ μ γ) {x : CoordinateSpace n} (hx : x ∈ Ω) :
    ∫ ω, ((γ ω).invOfIsBounded hΩ).eval x ∂μ = (meanInvConductivity hΩ hγ).eval x := by
  rw [meanInvConductivity_eval_of_mem hΩ hγ hx]
  exact integral_congr_ae (.of_forall fun ω ↦ by
    dsimp only
    rw [SmoothPosConductivity.eval_of_mem _ hx, SmoothPosConductivity.eval_of_mem _ hx,
      SmoothPosConductivity.invOfIsBounded_apply])

private lemma integral_lineDeriv_inv_eval {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {γ : 𝒳 → SmoothPosConductivity Ω}
    (hγ : IsUniformlyBoundedConductivity hΩ μ γ) {x : CoordinateSpace n} (hx : x ∈ Ω)
    (k : Fin n) :
    ∫ ω, lineDeriv ℝ ((γ ω).invOfIsBounded hΩ).eval x (eVec k) ∂μ =
      lineDeriv ℝ (meanInvConductivity hΩ hγ).eval x (eVec k) := by
  have hcd : ∀ g : SmoothPosConductivity Ω,
      lineDeriv ℝ g.eval x (eVec k) = TauCeti.coordinateDeriv [k] g.eval x := fun g ↦ by
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil,
      (diffAt_spc g hx).lineDeriv_eq_fderiv]
  simp_rw [hcd]
  exact (coordinateDeriv_meanInvConductivity_eval hΩ hγ [k] hx).symm

private lemma integrable_inv_mul_grad_inner_sq {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {γ : 𝒳 → SmoothPosConductivity Ω}
    (hγ : IsUniformlyBoundedConductivity hΩ μ γ) {x : CoordinateSpace n} (hx : x ∈ Ω)
    (v : CoordinateSpace n) :
    Integrable (fun ω ↦ (((γ ω).invOfIsBounded hΩ).eval x)⁻¹ *
      ⟪∇ ((γ ω).invOfIsBounded hΩ).eval x, v⟫_ℝ ^ 2) μ := by
  have heq : (fun ω ↦ (((γ ω).invOfIsBounded hΩ).eval x)⁻¹ *
      ⟪∇ ((γ ω).invOfIsBounded hΩ).eval x, v⟫_ℝ ^ 2) =
      fun ω ↦ (((γ ω).invOfIsBounded hΩ).eval x)⁻¹ *
        (∑ j : Fin n, lineDeriv ℝ ((γ ω).invOfIsBounded hΩ).eval x (eVec j) *
          ⟪v, eVec j⟫_ℝ) ^ 2 :=
    funext fun ω ↦ by rw [inner_gradient_eq_sum_lineDeriv (diffAt_spc _ hx) v]
  rw [heq]; exact integrable_inv_mul_sum_inner_sq_lineDeriv_eval hΩ hγ hx v

/-! ### 1. Principal and Order-`-3` Interior Symbols of $\overline{R}$ -/

section PrincipalSymbolRecovery

/-- Exact recovery of $m(x) = \mathbb{E}(\gamma^{-1})(x)$ from the principal interior symbol
(`j = 0`) of $\overline{R} = \mathbb{E} R_\gamma$. -/
theorem meanInvConductivity_eq_rpow_mul_interiorSymbolCoeff_zero {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {γ : 𝒳 → SmoothPosConductivity Ω} (hγ : IsUniformlyBoundedConductivity hΩ μ γ)
    {x ξ : CoordinateSpace n} (hx : x ∈ Ω) (hξ : ξ ≠ 0) :
    (((meanInvConductivity hΩ hγ).eval x : ℝ) : ℂ) =
      ((‖ξ‖ ^ (2 : ℝ) : ℝ) : ℂ) *
        interiorSymbolCoeff (hasInteriorRightSymbol_averagedConductivityGreen hΩ hγ) 0 x ξ ∧
      (meanInvConductivity hΩ hγ).eval x =
        ‖ξ‖ ^ (2 : ℝ) *
          (interiorSymbolCoeff (hasInteriorRightSymbol_averagedConductivityGreen hΩ hγ)
            0 x ξ).re := by
  have hnorm : ‖ξ‖ ^ (2 : ℝ) * ‖ξ‖ ^ (-2 : ℝ) = 1 := by
    rw [← Real.rpow_add (norm_pos_iff.mpr hξ)]; norm_num
  have hc : (((meanInvConductivity hΩ hγ).eval x : ℝ) : ℂ) =
      ((‖ξ‖ ^ (2 : ℝ) : ℝ) : ℂ) *
        interiorSymbolCoeff (hasInteriorRightSymbol_averagedConductivityGreen hΩ hγ) 0 x ξ := by
    rw [interiorSymbolCoeff_averagedConductivityGreen_zero hΩ hγ hx hξ]; push_cast
    rw [← mul_assoc, mul_comm ((‖ξ‖ ^ (2 : ℝ) : ℝ) : ℂ), mul_assoc, ← Complex.ofReal_mul,
      hnorm, Complex.ofReal_one, mul_one]
  have hre := congrArg Complex.re hc
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero] at hre
  exact ⟨hc, hre⟩

/-- Order-`-3` interior symbol (`j = 1`) of $\overline{R} = \mathbb{E} R_\gamma$ in gradient form
(`i (∇m(x) · ξ) |ξ|⁻⁴`). -/
theorem interiorSymbolCoeff_averagedConductivityGreen_one_eq_gradient {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {γ : 𝒳 → SmoothPosConductivity Ω} (hγ : IsUniformlyBoundedConductivity hΩ μ γ)
    {x ξ : CoordinateSpace n} (hx : x ∈ Ω) (hξ : ξ ≠ 0) :
    interiorSymbolCoeff (hasInteriorRightSymbol_averagedConductivityGreen hΩ hγ) 1 x ξ =
      Complex.I *
        ((⟪∇ (meanInvConductivity hΩ hγ).eval x, ξ⟫_ℝ * ‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ) := by
  rw [interiorSymbolCoeff_averagedConductivityGreen_one hΩ hγ hx hξ,
    inner_gradient_eq_sum_lineDeriv (diffAt_spc _ hx) ξ]
  congr 1; push_cast; rw [Finset.sum_mul]

/-- Coordinate expansion of the order-`-3` interior symbol (`j = 1`) of $\overline{R}$. -/
theorem grad_meanInvConductivity_eq_interiorSymbolCoeff_one {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {γ : 𝒳 → SmoothPosConductivity Ω} (hγ : IsUniformlyBoundedConductivity hΩ μ γ)
    {x ξ : CoordinateSpace n} (hx : x ∈ Ω) (hξ : ξ ≠ 0) :
    interiorSymbolCoeff (hasInteriorRightSymbol_averagedConductivityGreen hΩ hγ) 1 x ξ =
      Complex.I *
        ∑ j : Fin n,
          ((lineDeriv ℝ (meanInvConductivity hΩ hγ).eval x (eVec j) * ⟪ξ, eVec j⟫_ℝ : ℝ) : ℂ) *
            ((‖ξ‖ ^ (-4 : ℝ) : ℝ) : ℂ) :=
  interiorSymbolCoeff_averagedConductivityGreen_one hΩ hγ hx hξ

/-- $\overline{R} = \mathbb{E} R_\gamma$ uniquely determines $m = \mathbb{E}(\gamma^{-1})$. -/
theorem meanInvConductivity_eq_of_averagedConductivityGreen_eq {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳₁ : Type*} [MeasurableSpace 𝒳₁] {μ₁ : Measure 𝒳₁} [IsProbabilityMeasure μ₁]
    {γ₁ : 𝒳₁ → SmoothPosConductivity Ω} (hγ₁ : IsUniformlyBoundedConductivity hΩ μ₁ γ₁)
    {𝒳₂ : Type*} [MeasurableSpace 𝒳₂] {μ₂ : Measure 𝒳₂} [IsProbabilityMeasure μ₂]
    {γ₂ : 𝒳₂ → SmoothPosConductivity Ω} (hγ₂ : IsUniformlyBoundedConductivity hΩ μ₂ γ₂)
    (hR : averagedConductivityGreen hΩ hγ₁ = averagedConductivityGreen hΩ hγ₂) :
    meanInvConductivity hΩ hγ₁ = meanInvConductivity hΩ hγ₂ := by
  refine SmoothPosConductivity.ext_of_eqOn_open fun x hx ↦ ?_
  have hξ₀ : (eVec (0 : Fin n) : CoordinateSpace n) ≠ 0 := fun h0 ↦ by
    have h1 := congrArg (fun v : CoordinateSpace n ↦ v 0) h0
    simp at h1
  rw [← SmoothPosConductivity.eval_of_mem _ hx, ← SmoothPosConductivity.eval_of_mem _ hx,
    (meanInvConductivity_eq_rpow_mul_interiorSymbolCoeff_zero hΩ hγ₁ hx hξ₀).2,
    (meanInvConductivity_eq_rpow_mul_interiorSymbolCoeff_zero hΩ hγ₂ hx hξ₀).2,
    interiorSymbolCoeff_op_congr hR _ _ 0 x (eVec 0)]

/-- $\overline{R} = \mathbb{E} R_\gamma$ uniquely determines the harmonic-mean conductivity
$\gamma_h = (\mathbb{E}(\gamma^{-1}))^{-1}$. -/
theorem harmonicMeanConductivity_eq_of_averagedConductivityGreen_eq {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳₁ : Type*} [MeasurableSpace 𝒳₁] {μ₁ : Measure 𝒳₁} [IsProbabilityMeasure μ₁]
    {γ₁ : 𝒳₁ → SmoothPosConductivity Ω} (hγ₁ : IsUniformlyBoundedConductivity hΩ μ₁ γ₁)
    {𝒳₂ : Type*} [MeasurableSpace 𝒳₂] {μ₂ : Measure 𝒳₂} [IsProbabilityMeasure μ₂]
    {γ₂ : 𝒳₂ → SmoothPosConductivity Ω} (hγ₂ : IsUniformlyBoundedConductivity hΩ μ₂ γ₂)
    (hR : averagedConductivityGreen hΩ hγ₁ = averagedConductivityGreen hΩ hγ₂) :
    harmonicMeanConductivity hΩ hγ₁ = harmonicMeanConductivity hΩ hγ₂ := by
  rw [harmonicMeanConductivity_def, harmonicMeanConductivity_def,
    meanInvConductivity_eq_of_averagedConductivityGreen_eq hΩ hγ₁ hγ₂ hR]

end PrincipalSymbolRecovery

/-! ### 2. Covariance Matrix $C_a(x)$ and Order-`-4` Invariant $\mathcal{V}_\gamma(x, \theta)$ -/

section ConductivityFirstInvariant

/-- Orthogonal projection $\Pi_\theta v = v - \langle v, \theta \rangle \theta$ onto
$\theta^\perp$. -/
def orthProjPerp {n : ℕ} (θ v : CoordinateSpace n) : CoordinateSpace n :=
  v - ⟪v, θ⟫_ℝ • θ

theorem orthProjPerp_def {n : ℕ} (θ v : CoordinateSpace n) :
    orthProjPerp θ v = v - ⟪v, θ⟫_ℝ • θ := by rfl

@[simp, grind =] theorem orthProjPerp_apply {n : ℕ} (θ v : CoordinateSpace n) :
    orthProjPerp θ v = v - ⟪v, θ⟫_ℝ • θ := by rfl

private lemma norm_sq_orthProjPerp_of_norm_eq_one {n : ℕ} {θ : CoordinateSpace n}
    (hθ : ‖θ‖ = 1) (v : CoordinateSpace n) :
    ‖orthProjPerp θ v‖ ^ 2 = ‖v‖ ^ 2 - ⟪v, θ⟫_ℝ ^ 2 := by
  rw [orthProjPerp_apply, ← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right,
    inner_sub_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hθ, one_pow,
    real_inner_comm θ v]; ring

/-- Pointwise logarithmic gradient $b(\omega, x) = a(\omega, x)^{-1} \nabla a(\omega, x)$ for
$a = \gamma^{-1}$. -/
def condLogGrad {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) (γ : SmoothPosConductivity Ω)
    (x : CoordinateSpace n) : CoordinateSpace n :=
  ((γ.invOfIsBounded hΩ).eval x)⁻¹ • ∇ (γ.invOfIsBounded hΩ).eval x

theorem condLogGrad_def {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) (γ : SmoothPosConductivity Ω)
    (x : CoordinateSpace n) :
    condLogGrad hΩ γ x =
      ((γ.invOfIsBounded hΩ).eval x)⁻¹ • ∇ (γ.invOfIsBounded hΩ).eval x := by rfl

@[simp, grind =] theorem condLogGrad_apply {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) (γ : SmoothPosConductivity Ω)
    (x : CoordinateSpace n) :
    condLogGrad hΩ γ x =
      ((γ.invOfIsBounded hΩ).eval x)⁻¹ • ∇ (γ.invOfIsBounded hΩ).eval x := by rfl

/-- On $\Omega$, `condLogGrad` coincides with $\nabla \log a(x)$. -/
theorem condLogGrad_eq_gradient_log {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) (γ : SmoothPosConductivity Ω)
    {x : CoordinateSpace n} (hx : x ∈ Ω) :
    condLogGrad hΩ γ x = ∇ (fun y ↦ Real.log ((γ.invOfIsBounded hΩ).eval y)) x := by
  let a := γ.invOfIsBounded hΩ
  apply (toDual ℝ (CoordinateSpace n)).injective
  rw [condLogGrad_apply, map_smul, toDual_gradient, toDual_gradient,
    ((diffAt_spc a hx).hasFDerivAt.log (a.eval_pos x).ne').fderiv]

/-- Pointwise logarithmic gradient $\overline{b}(x) = m(x)^{-1} \nabla m(x)$ of
$m = \mathbb{E}(\gamma^{-1})$. -/
def meanInvLogGrad {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {γ : 𝒳 → SmoothPosConductivity Ω}
    (hγ : IsUniformlyBoundedConductivity hΩ μ γ) (x : CoordinateSpace n) : CoordinateSpace n :=
  ((meanInvConductivity hΩ hγ).eval x)⁻¹ • ∇ (meanInvConductivity hΩ hγ).eval x

theorem meanInvLogGrad_def {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {γ : 𝒳 → SmoothPosConductivity Ω}
    (hγ : IsUniformlyBoundedConductivity hΩ μ γ) (x : CoordinateSpace n) :
    meanInvLogGrad hΩ hγ x =
      ((meanInvConductivity hΩ hγ).eval x)⁻¹ • ∇ (meanInvConductivity hΩ hγ).eval x := by rfl

@[simp, grind =] theorem meanInvLogGrad_apply {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {γ : 𝒳 → SmoothPosConductivity Ω}
    (hγ : IsUniformlyBoundedConductivity hΩ μ γ) (x : CoordinateSpace n) :
    meanInvLogGrad hΩ hγ x =
      ((meanInvConductivity hΩ hγ).eval x)⁻¹ • ∇ (meanInvConductivity hΩ hγ).eval x := by rfl

/-- Weighted logarithmic-gradient covariance matrix $C_a(x)$
(`\eqref{eq:conductivity-covariance-matrix}`). -/
def conductivityCovMatrix {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {γ : 𝒳 → SmoothPosConductivity Ω}
    (hγ : IsUniformlyBoundedConductivity hΩ μ γ) (x : CoordinateSpace n) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    ∫ ω, ((γ ω).invOfIsBounded hΩ).eval x *
      (⟪condLogGrad hΩ (γ ω) x - meanInvLogGrad hΩ hγ x, eVec i⟫_ℝ *
        ⟪condLogGrad hΩ (γ ω) x - meanInvLogGrad hΩ hγ x, eVec j⟫_ℝ) ∂μ

theorem conductivityCovMatrix_def {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {γ : 𝒳 → SmoothPosConductivity Ω}
    (hγ : IsUniformlyBoundedConductivity hΩ μ γ) (x : CoordinateSpace n) :
    conductivityCovMatrix hΩ hγ x =
      Matrix.of fun i j ↦
        ∫ ω, ((γ ω).invOfIsBounded hΩ).eval x *
          (⟪condLogGrad hΩ (γ ω) x - meanInvLogGrad hΩ hγ x, eVec i⟫_ℝ *
            ⟪condLogGrad hΩ (γ ω) x - meanInvLogGrad hΩ hγ x, eVec j⟫_ℝ) ∂μ := by rfl

@[simp, grind =] theorem conductivityCovMatrix_apply {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {γ : 𝒳 → SmoothPosConductivity Ω}
    (hγ : IsUniformlyBoundedConductivity hΩ μ γ) (x : CoordinateSpace n) (i j : Fin n) :
    conductivityCovMatrix hΩ hγ x i j =
      ∫ ω, ((γ ω).invOfIsBounded hΩ).eval x *
        (⟪condLogGrad hΩ (γ ω) x - meanInvLogGrad hΩ hγ x, eVec i⟫_ℝ *
          ⟪condLogGrad hΩ (γ ω) x - meanInvLogGrad hΩ hγ x, eVec j⟫_ℝ) ∂μ := by rfl

private lemma measurable_and_ae_bound_lineDeriv_inv {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} {γ : 𝒳 → SmoothPosConductivity Ω}
    (hγ : IsUniformlyBoundedConductivity hΩ μ γ) {x : CoordinateSpace n} (hx : x ∈ Ω) :
    ∃ B₁ : ℝ, 0 ≤ B₁ ∧ ∀ k : Fin n,
      Measurable (fun s ↦ lineDeriv ℝ ((γ s).invOfIsBounded hΩ).eval x (eVec k)) ∧
      ∀ᵐ s ∂μ, |lineDeriv ℝ ((γ s).invOfIsBounded hΩ).eval x (eVec k)| ≤ B₁ := by
  have hinv := hγ.invOfIsBounded; obtain ⟨C₁, hC₁⟩ := hinv.2.1 1
  refine ⟨max 0 C₁, le_max_left 0 C₁, fun k ↦ ?_⟩
  have heq : (fun s ↦ lineDeriv ℝ ((γ s).invOfIsBounded hΩ).eval x (eVec k)) =
      fun s ↦ (((γ s).invOfIsBounded hΩ).toSmooth.iteratedCoordDeriv [k]).eval x := by
    funext s
    have hev : ((γ s).invOfIsBounded hΩ).eval =ᶠ[𝓝 x]
        ((γ s).invOfIsBounded hΩ).toSmooth.eval :=
      Filter.eventuallyEq_of_mem (Ω.isOpen.mem_nhds hx) fun y hy ↦
        ((γ s).invOfIsBounded hΩ).eval_eq_toSmooth_eval_on (subset_closure hy)
    rw [(diffAt_spc _ hx).lineDeriv_eq_fderiv,
      ← TauCeti.coordinateDeriv_nil (((γ s).invOfIsBounded hΩ).eval),
      ← TauCeti.coordinateDeriv_cons k [], (hev.coordinateDeriv [k]).self_of_nhds,
      ← SmoothOnClosure.iteratedCoordDeriv_eval_of_mem [k] _ hx]
  refine ⟨heq ▸ (SmoothOnClosure.continuous_eval_pt x).measurable.comp
    ((SmoothOnClosure.continuous_iteratedCoordDeriv [k]).measurable.comp
      (SmoothPosConductivity.continuous_toSmooth.measurable.comp hinv.1)),
    hC₁.mono fun s hs ↦ ?_⟩
  rw [congrFun heq s, SmoothOnClosure.eval_of_mem _ hx]
  have hcd := ((γ s).invOfIsBounded hΩ).toSmooth.cNorm_iteratedCoordDeriv_le hΩ 0 [k]
  rw [zero_add, List.length_singleton] at hcd
  exact ((((γ s).invOfIsBounded hΩ).toSmooth.iteratedCoordDeriv [k]).abs_apply_le_cNorm hΩ 0
    ⟨x, subset_closure hx⟩ |>.trans hcd).trans (hs.trans (le_max_right 0 C₁))

private lemma integrable_lineDeriv_inv_eval {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsFiniteMeasure μ] {γ : 𝒳 → SmoothPosConductivity Ω}
    (hγ : IsUniformlyBoundedConductivity hΩ μ γ) {x : CoordinateSpace n} (hx : x ∈ Ω)
    (k : Fin n) :
    Integrable (fun ω ↦ lineDeriv ℝ ((γ ω).invOfIsBounded hΩ).eval x (eVec k)) μ := by
  obtain ⟨B₁, _, h1⟩ := measurable_and_ae_bound_lineDeriv_inv hΩ hγ hx
  exact (integrable_const B₁).mono' (h1 k).1.aestronglyMeasurable
    ((h1 k).2.mono fun _ h ↦ (Real.norm_eq_abs _).trans_le h)

private lemma integrable_covMatrix_entry {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {γ : 𝒳 → SmoothPosConductivity Ω}
    (hγ : IsUniformlyBoundedConductivity hΩ μ γ) {x : CoordinateSpace n} (hx : x ∈ Ω)
    (i j : Fin n) :
    Integrable (fun ω ↦ ((γ ω).invOfIsBounded hΩ).eval x *
      (⟪condLogGrad hΩ (γ ω) x - meanInvLogGrad hΩ hγ x, eVec i⟫_ℝ *
        ⟪condLogGrad hΩ (γ ω) x - meanInvLogGrad hΩ hγ x, eVec j⟫_ℝ)) μ := by
  let a : 𝒳 → SmoothPosConductivity Ω := fun ω ↦ (γ ω).invOfIsBounded hΩ
  let d : Fin n → 𝒳 → ℝ := fun k ω ↦ lineDeriv ℝ (a ω).eval x (eVec k)
  let bbar := meanInvLogGrad hΩ hγ x
  obtain ⟨C₀, hC₀⟩ := hγ.2.1 0
  have heq0 : (fun s ↦ ((a s).eval x)⁻¹) = fun s ↦ (γ s).toSmooth.eval x := by
    funext s; dsimp only [a]; rw [SmoothPosConductivity.eval_of_mem _ hx,
      SmoothPosConductivity.invOfIsBounded_apply, inv_inv, ← SmoothPosConductivity.toSmooth_apply,
      SmoothOnClosure.eval_of_mem _ hx]
  have hm₀ : Measurable (fun s ↦ ((a s).eval x)⁻¹) :=
    heq0 ▸ (SmoothOnClosure.continuous_eval_pt x).measurable.comp
      (SmoothPosConductivity.continuous_toSmooth.measurable.comp hγ.1)
  have hbd₀ : ∀ᵐ s ∂μ, |((a s).eval x)⁻¹| ≤ max 0 C₀ := hC₀.mono fun s hs ↦ by
    rw [congrFun heq0 s, SmoothOnClosure.eval_of_mem _ hx]
    exact ((γ s).toSmooth.abs_apply_le_cNorm hΩ 0 ⟨x, subset_closure hx⟩).trans
      (hs.trans (le_max_right 0 C₀))
  obtain ⟨B₁, hB₁, h1⟩ := measurable_and_ae_bound_lineDeriv_inv hΩ hγ hx
  have hint1 : Integrable (fun ω ↦ ((a ω).eval x)⁻¹ * d i ω * d j ω) μ := by
    refine (integrable_const (max 0 C₀ * B₁ * B₁)).mono'
      ((hm₀.mul (h1 i).1).mul (h1 j).1).aestronglyMeasurable ?_
    filter_upwards [hbd₀, (h1 i).2, (h1 j).2] with ω h0 hi hj
    rw [Real.norm_eq_abs, abs_mul, abs_mul]
    exact mul_le_mul (mul_le_mul h0 hi (abs_nonneg _) (le_max_left 0 C₀)) hj (abs_nonneg _)
      (mul_nonneg (le_max_left 0 C₀) hB₁)
  have hpt : (fun ω ↦ (a ω).eval x *
      (⟪condLogGrad hΩ (γ ω) x - bbar, eVec i⟫_ℝ * ⟪condLogGrad hΩ (γ ω) x - bbar, eVec j⟫_ℝ)) =
      fun ω ↦ ((a ω).eval x)⁻¹ * d i ω * d j ω - ⟪bbar, eVec i⟫_ℝ * d j ω -
        ⟪bbar, eVec j⟫_ℝ * d i ω + (⟪bbar, eVec i⟫_ℝ * ⟪bbar, eVec j⟫_ℝ) * (a ω).eval x := by
    funext ω; have hda := diffAt_spc (a ω) hx
    rw [inner_sub_left, inner_sub_left, condLogGrad_apply, inner_smul_left, inner_smul_left,
      RCLike.conj_to_real, inner_gradient_eVec hda i, inner_gradient_eVec hda j]
    dsimp only [a, d]
    have hpos : ((γ ω).invOfIsBounded hΩ).eval x ≠ 0 :=
      (((γ ω).invOfIsBounded hΩ).eval_pos x).ne'
    field_simp [hpos]; ring
  rw [hpt]
  exact ((hint1.sub ((integrable_lineDeriv_inv_eval hΩ hγ hx j).const_mul _)).sub
    ((integrable_lineDeriv_inv_eval hΩ hγ hx i).const_mul _)).add
    ((integrable_inv_eval hΩ hγ hx).const_mul _)

/-- Symmetry of the weighted logarithmic-gradient covariance matrix $C_a(x)$. -/
theorem isSymm_conductivityCovMatrix {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {γ : 𝒳 → SmoothPosConductivity Ω}
    (hγ : IsUniformlyBoundedConductivity hΩ μ γ) (x : CoordinateSpace n) :
    (conductivityCovMatrix hΩ hγ x).IsSymm := by
  ext i j; simp only [Matrix.transpose_apply, conductivityCovMatrix_apply]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only; rw [mul_comm (⟪_, eVec j⟫_ℝ)]

private lemma quadForm_covMatrix_eq_integral_sq {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {γ : 𝒳 → SmoothPosConductivity Ω}
    (hγ : IsUniformlyBoundedConductivity hΩ μ γ) {x : CoordinateSpace n} (hx : x ∈ Ω)
    (v : CoordinateSpace n) :
    ∑ i : Fin n, ∑ j : Fin n, v i * conductivityCovMatrix hΩ hγ x i j * v j =
      ∫ ω, ((γ ω).invOfIsBounded hΩ).eval x *
        ⟪condLogGrad hΩ (γ ω) x - meanInvLogGrad hΩ hγ x, v⟫_ℝ ^ 2 ∂μ := by
  let F : Fin n → Fin n → 𝒳 → ℝ := fun i j ω ↦ (v i * v j) *
    (((γ ω).invOfIsBounded hΩ).eval x *
      (⟪condLogGrad hΩ (γ ω) x - meanInvLogGrad hΩ hγ x, eVec i⟫_ℝ *
        ⟪condLogGrad hΩ (γ ω) x - meanInvLogGrad hΩ hγ x, eVec j⟫_ℝ))
  have hint_ij : ∀ i j : Fin n, Integrable (F i j) μ :=
    fun i j ↦ (integrable_covMatrix_entry hΩ hγ hx i j).const_mul _
  have h1 : ∀ i j : Fin n, v i * conductivityCovMatrix hΩ hγ x i j * v j = ∫ ω, F i j ω ∂μ :=
    fun i j ↦ by
      rw [conductivityCovMatrix_apply, ← integral_const_mul, ← integral_mul_const]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      simp only [F]; ring
  simp_rw [h1]
  have h2 : ∀ i : Fin n, ∑ j : Fin n, ∫ ω, F i j ω ∂μ = ∫ ω, ∑ j : Fin n, F i j ω ∂μ :=
    fun i ↦ (integral_finsetSum _ fun j _ ↦ hint_ij i j).symm
  simp_rw [h2]
  rw [← integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint_ij i j]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  have hv : v = ∑ i : Fin n, v i • eVec i := by
    have h0 := ((EuclideanSpace.basisFun (Fin n) ℝ).sum_repr' v).symm
    simpa only [EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
      one_mul, conj_trivial] using h0
  have hinner : ⟪condLogGrad hΩ (γ ω) x - meanInvLogGrad hΩ hγ x, v⟫_ℝ =
      ∑ i : Fin n, v i * ⟪condLogGrad hΩ (γ ω) x - meanInvLogGrad hΩ hγ x, eVec i⟫_ℝ := by
    conv_lhs => rw [hv]
    rw [inner_sum]; exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_smul_right]
  simp only [F]; rw [hinner, sq, Finset.sum_mul]; simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Positive semidefiniteness of $C_a(x)$ on $\Omega$.
-/
theorem posSemidef_conductivityCovMatrix {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {γ : 𝒳 → SmoothPosConductivity Ω}
    (hγ : IsUniformlyBoundedConductivity hΩ μ γ) {x : CoordinateSpace n} (hx : x ∈ Ω) :
    (conductivityCovMatrix hΩ hγ x).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.isHermitian_iff_isSymm.mpr (isSymm_conductivityCovMatrix hΩ hγ x)) fun v ↦ ?_
  let vE : CoordinateSpace n := WithLp.toLp 2 v
  have hquad : star v ⬝ᵥ ((conductivityCovMatrix hΩ hγ x) *ᵥ v) =
      ∑ i : Fin n, ∑ j : Fin n, vE i * conductivityCovMatrix hΩ hγ x i j * vE j := by
    simp [vE, dotProduct, Matrix.mulVec, Finset.mul_sum, mul_assoc]
  rw [hquad, quadForm_covMatrix_eq_integral_sq hΩ hγ hx vE]
  exact integral_nonneg fun ω ↦ mul_nonneg (((γ ω).invOfIsBounded hΩ).eval_pos x).le (sq_nonneg _)

/-- Quadratic form identity for $C_a(x)$ on $\Omega$. -/
theorem quadForm_conductivityCovMatrix_eq {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {γ : 𝒳 → SmoothPosConductivity Ω}
    (hγ : IsUniformlyBoundedConductivity hΩ μ γ) {x : CoordinateSpace n} (hx : x ∈ Ω)
    (v : CoordinateSpace n) :
    ∑ i : Fin n, ∑ j : Fin n, v i * conductivityCovMatrix hΩ hγ x i j * v j =
      (∫ ω, (((γ ω).invOfIsBounded hΩ).eval x)⁻¹ *
        ⟪∇ ((γ ω).invOfIsBounded hΩ).eval x, v⟫_ℝ ^ 2 ∂μ) -
      ((meanInvConductivity hΩ hγ).eval x)⁻¹ *
        ⟪∇ (meanInvConductivity hΩ hγ).eval x, v⟫_ℝ ^ 2 := by
  let a : 𝒳 → SmoothPosConductivity Ω := fun ω ↦ (γ ω).invOfIsBounded hΩ
  let m := meanInvConductivity hΩ hγ; let bbar := meanInvLogGrad hΩ hγ x
  have hdm := diffAt_spc m hx
  have hda : ∀ ω, DifferentiableAt ℝ (a ω).eval x := fun ω ↦ diffAt_spc (a ω) hx
  have hpt : (fun ω ↦ (a ω).eval x * ⟪condLogGrad hΩ (γ ω) x - bbar, v⟫_ℝ ^ 2) = fun ω ↦
      ((a ω).eval x)⁻¹ * ⟪∇ (a ω).eval x, v⟫_ℝ ^ 2 -
      (2 * ⟪bbar, v⟫_ℝ) * ⟪∇ (a ω).eval x, v⟫_ℝ + ⟪bbar, v⟫_ℝ ^ 2 * (a ω).eval x := by
    funext ω; rw [inner_sub_left, condLogGrad_apply, inner_smul_left, RCLike.conj_to_real]
    dsimp only [a]
    have hpos : ((γ ω).invOfIsBounded hΩ).eval x ≠ 0 :=
      (((γ ω).invOfIsBounded hΩ).eval_pos x).ne'
    field_simp [hpos]; ring
  have hint1 := integrable_inv_mul_grad_inner_sq hΩ hγ hx v
  have hint2 : Integrable (fun ω ↦ ⟪∇ (a ω).eval x, v⟫_ℝ) μ := by
    simp_rw [fun ω ↦ inner_gradient_eq_sum_lineDeriv (hda ω) v]
    exact integrable_finsetSum _ fun j _ ↦ (integrable_lineDeriv_inv_eval hΩ hγ hx j).mul_const _
  have hint3 := integrable_inv_eval hΩ hγ hx
  have hint1' : Integrable (fun ω ↦ ((a ω).eval x)⁻¹ * ⟪∇ (a ω).eval x, v⟫_ℝ ^ 2) μ := hint1
  have hint2_cm : Integrable (fun ω ↦ (2 * ⟪bbar, v⟫_ℝ) * ⟪∇ (a ω).eval x, v⟫_ℝ) μ :=
    hint2.const_mul _
  have hint12 : Integrable (fun ω ↦ ((a ω).eval x)⁻¹ * ⟪∇ (a ω).eval x, v⟫_ℝ ^ 2 -
      (2 * ⟪bbar, v⟫_ℝ) * ⟪∇ (a ω).eval x, v⟫_ℝ) μ := hint1'.sub hint2_cm
  have hint3_cm : Integrable (fun ω ↦ ⟪bbar, v⟫_ℝ ^ 2 * (a ω).eval x) μ := hint3.const_mul _
  rw [quadForm_covMatrix_eq_integral_sq hΩ hγ hx v, hpt,
    integral_add hint12 hint3_cm, integral_sub hint1' hint2_cm,
    integral_const_mul, integral_const_mul]
  have hmean_g : ∫ ω, ⟪∇ (a ω).eval x, v⟫_ℝ ∂μ = ⟪∇ m.eval x, v⟫_ℝ := by
    simp_rw [fun ω ↦ inner_gradient_eq_sum_lineDeriv (hda ω) v,
      inner_gradient_eq_sum_lineDeriv hdm v]
    rw [integral_finsetSum _ fun j _ ↦ (integrable_lineDeriv_inv_eval hΩ hγ hx j).mul_const _]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_mul_const]; dsimp only [a, m]
    rw [integral_lineDeriv_inv_eval hΩ hγ hx j]
  have hb_v : ⟪bbar, v⟫_ℝ = (m.eval x)⁻¹ * ⟪∇ m.eval x, v⟫_ℝ := by
    dsimp only [bbar, m]; rw [meanInvLogGrad_apply, inner_smul_left, RCLike.conj_to_real]
  have hint_a : ∫ ω, (a ω).eval x ∂μ = m.eval x := integral_inv_eval hΩ hγ hx
  rw [hmean_g, hint_a, hb_v]; dsimp only [a, m]
  field_simp [((meanInvConductivity hΩ hγ).eval_pos x).ne']; ring

/-- Order-`-4` conductivity invariant
$\mathcal{V}_\gamma(x, \theta) = \mathrm{tr}\,C_a(x) - \theta^T C_a(x)\theta$
(`\eqref{eq:conductivity-invariant}`). -/
def conductivityFirstInvariant {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {γ : 𝒳 → SmoothPosConductivity Ω}
    (hγ : IsUniformlyBoundedConductivity hΩ μ γ) (x θ : CoordinateSpace n) : ℝ :=
  (conductivityCovMatrix hΩ hγ x).trace -
    ∑ i : Fin n, ∑ j : Fin n, θ i * (conductivityCovMatrix hΩ hγ x) i j * θ j

theorem conductivityFirstInvariant_def {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {γ : 𝒳 → SmoothPosConductivity Ω}
    (hγ : IsUniformlyBoundedConductivity hΩ μ γ) (x θ : CoordinateSpace n) :
    conductivityFirstInvariant hΩ hγ x θ =
      (conductivityCovMatrix hΩ hγ x).trace -
        ∑ i : Fin n, ∑ j : Fin n, θ i * (conductivityCovMatrix hΩ hγ x) i j * θ j := by rfl

@[simp, grind =] theorem conductivityFirstInvariant_apply {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) {𝒳 : Type*} [MeasurableSpace 𝒳]
    {μ : Measure 𝒳} [IsProbabilityMeasure μ] {γ : 𝒳 → SmoothPosConductivity Ω}
    (hγ : IsUniformlyBoundedConductivity hΩ μ γ) (x θ : CoordinateSpace n) :
    conductivityFirstInvariant hΩ hγ x θ =
      (conductivityCovMatrix hΩ hγ x).trace -
        ∑ i : Fin n, ∑ j : Fin n, θ i * (conductivityCovMatrix hΩ hγ x) i j * θ j := by rfl

/-- Equivalent orthogonal-projection formula for $\mathcal{V}_\gamma(x, \theta)$ on $\Omega$ for
unit $\theta$. -/
theorem conductivityFirstInvariant_eq_integral_orthProjPerp {n : ℕ}
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {γ : 𝒳 → SmoothPosConductivity Ω} (hγ : IsUniformlyBoundedConductivity hΩ μ γ)
    {x θ : CoordinateSpace n} (hx : x ∈ Ω) (hθ : ‖θ‖ = 1) :
    conductivityFirstInvariant hΩ hγ x θ =
      (∫ ω, (((γ ω).invOfIsBounded hΩ).eval x)⁻¹ *
        ‖orthProjPerp θ (∇ ((γ ω).invOfIsBounded hΩ).eval x)‖ ^ 2 ∂μ) -
      ((meanInvConductivity hΩ hγ).eval x)⁻¹ *
        ‖orthProjPerp θ (∇ (meanInvConductivity hΩ hγ).eval x)‖ ^ 2 := by
  let a : 𝒳 → SmoothPosConductivity Ω := fun ω ↦ (γ ω).invOfIsBounded hΩ
  let m := meanInvConductivity hΩ hγ
  have hdm := diffAt_spc m hx
  have hda : ∀ ω, DifferentiableAt ℝ (a ω).eval x := fun ω ↦ diffAt_spc (a ω) hx
  have hint_norm : Integrable (fun ω ↦ ((a ω).eval x)⁻¹ * ‖∇ (a ω).eval x‖ ^ 2) μ := by
    have heq : (fun ω ↦ ((a ω).eval x)⁻¹ * ‖∇ (a ω).eval x‖ ^ 2) = fun ω ↦ ((a ω).eval x)⁻¹ *
        ∑ j : Fin n, lineDeriv ℝ (a ω).eval x (eVec j) ^ 2 :=
      funext fun ω ↦ by rw [norm_sq_eq_sum_lineDeriv_sq (hda ω)]
    rw [heq]; exact integrable_inv_mul_sum_sq_lineDeriv_eval hΩ hγ hx
  have htr : (conductivityCovMatrix hΩ hγ x).trace =
      (∫ ω, ((a ω).eval x)⁻¹ * ‖∇ (a ω).eval x‖ ^ 2 ∂μ) - (m.eval x)⁻¹ * ‖∇ m.eval x‖ ^ 2 := by
    have htr_e : (conductivityCovMatrix hΩ hγ x).trace =
        ∑ k : Fin n, ∑ i : Fin n, ∑ j : Fin n,
          (eVec k : CoordinateSpace n) i * conductivityCovMatrix hΩ hγ x i j *
            (eVec k : CoordinateSpace n) j := by
      rw [Matrix.trace]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [Matrix.diag_apply, PiLp.single_apply]
    rw [htr_e]
    simp_rw [quadForm_conductivityCovMatrix_eq hΩ hγ hx (eVec _), Finset.sum_sub_distrib]
    congr 1
    · rw [← integral_finsetSum _ fun k _ ↦ integrable_inv_mul_grad_inner_sq hΩ hγ hx (eVec k)]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only [a]
      rw [norm_sq_eq_sum_lineDeriv_sq (hda ω), Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [inner_gradient_eVec (hda ω) k]
    · rw [norm_sq_eq_sum_lineDeriv_sq hdm, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by rw [inner_gradient_eVec hdm k]
  rw [conductivityFirstInvariant_apply, htr, quadForm_conductivityCovMatrix_eq hΩ hγ hx θ,
    sub_sub_sub_comm, ← integral_sub hint_norm (integrable_inv_mul_grad_inner_sq hΩ hγ hx θ)]
  congr 1
  · refine integral_congr_ae (.of_forall fun ω ↦ ?_)
    dsimp only [a]
    rw [norm_sq_orthProjPerp_of_norm_eq_one hθ, mul_sub]
  · rw [norm_sq_orthProjPerp_of_norm_eq_one hθ, mul_sub]

/-- Exact recovery of $\mathcal{V}_\gamma(x, \theta)$ from the order-`-4` (`j = 2`) interior symbol
of $\overline{R} - R_{\gamma_h}$. -/
theorem conductivityFirstInvariant_eq_neg_rpow_mul_interiorSymbolCoeff_two {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    {γ : 𝒳 → SmoothPosConductivity Ω} (hγ : IsUniformlyBoundedConductivity hΩ μ γ)
    {x ξ : CoordinateSpace n} (hx : x ∈ Ω) (hξ : ξ ≠ 0) :
    ((conductivityFirstInvariant hΩ hγ x (‖ξ‖⁻¹ • ξ) : ℝ) : ℂ) =
      -((‖ξ‖ ^ (4 : ℝ) : ℝ) : ℂ) *
        interiorSymbolCoeff
          ((hasInteriorRightSymbol_averagedConductivityGreen hΩ hγ).sub
            (hasInteriorRightSymbol_conductivityGreen hΩ (harmonicMeanConductivity hΩ hγ)))
          2 x ξ := by
  let θ := ‖ξ‖⁻¹ • ξ
  have hnorm_pos : 0 < ‖ξ‖ := norm_pos_iff.mpr hξ
  have hθ : ‖θ‖ = 1 := norm_smul_inv_self hξ
  let a : 𝒳 → SmoothPosConductivity Ω := fun ω ↦ (γ ω).invOfIsBounded hΩ
  let m := meanInvConductivity hΩ hγ
  have hdm := diffAt_spc m hx
  have hda : ∀ ω, DifferentiableAt ℝ (a ω).eval x := fun ω ↦ diffAt_spc (a ω) hx
  rw [interiorSymbolCoeff_sub (hasInteriorRightSymbol_averagedConductivityGreen hΩ hγ)
      (hasInteriorRightSymbol_conductivityGreen hΩ (harmonicMeanConductivity hΩ hγ)) 2 x ξ,
    interiorSymbolCoeff_averagedConductivityGreen_two hΩ hγ hx hξ,
    interiorSymbolCoeff_conductivityGreen_two hΩ (harmonicMeanConductivity hΩ hγ) hx hξ,
    invOfIsBounded_harmonicMeanConductivity hΩ hγ]
  have h1 : ‖ξ‖ ^ (4 : ℝ) * ‖ξ‖ ^ (-4 : ℝ) = 1 := by rw [← Real.rpow_add hnorm_pos]; norm_num
  have h2 : ‖ξ‖ ^ (4 : ℝ) * ‖ξ‖ ^ (-6 : ℝ) = (‖ξ‖ ^ (2 : ℝ))⁻¹ := by
    rw [← Real.rpow_add hnorm_pos, ← Real.rpow_neg hnorm_pos.le]; norm_num
  have hθ_in : ∀ w : CoordinateSpace n, ⟪w, θ⟫_ℝ ^ 2 = (‖ξ‖ ^ (2 : ℝ))⁻¹ * ⟪w, ξ⟫_ℝ ^ 2 :=
    fun w ↦ by
      simp only [θ, inner_smul_right]
      rw [show (‖ξ‖ ^ (2 : ℝ)) = ‖ξ‖ ^ 2 from by norm_cast]
      field_simp [hnorm_pos.ne']
  set S₁ := ∫ ω, ((a ω).eval x)⁻¹ * ∑ j : Fin n, lineDeriv ℝ (a ω).eval x (eVec j) ^ 2 ∂μ
  set S₂ := (m.eval x)⁻¹ * ∑ j : Fin n, lineDeriv ℝ m.eval x (eVec j) ^ 2
  set T₁ := ∫ ω, ((a ω).eval x)⁻¹ *
    (∑ j : Fin n, lineDeriv ℝ (a ω).eval x (eVec j) * ⟪ξ, eVec j⟫_ℝ) ^ 2 ∂μ
  set T₂ := (m.eval x)⁻¹ * (∑ j : Fin n, lineDeriv ℝ m.eval x (eVec j) * ⟪ξ, eVec j⟫_ℝ) ^ 2
  set L := Δ m.eval x; set H := iteratedFDeriv ℝ 2 m.eval x ![ξ, ξ]
  have hrhs : -‖ξ‖ ^ (4 : ℝ) *
      (((L - S₁) * ‖ξ‖ ^ (-4 : ℝ) + (-2 * H + T₁) * ‖ξ‖ ^ (-6 : ℝ)) -
       ((L - S₂) * ‖ξ‖ ^ (-4 : ℝ) + (-2 * H + T₂) * ‖ξ‖ ^ (-6 : ℝ))) =
      conductivityFirstInvariant hΩ hγ x θ := by
    have halg : -‖ξ‖ ^ (4 : ℝ) *
        (((L - S₁) * ‖ξ‖ ^ (-4 : ℝ) + (-2 * H + T₁) * ‖ξ‖ ^ (-6 : ℝ)) -
         ((L - S₂) * ‖ξ‖ ^ (-4 : ℝ) + (-2 * H + T₂) * ‖ξ‖ ^ (-6 : ℝ))) =
        (S₁ - S₂) * (‖ξ‖ ^ (4 : ℝ) * ‖ξ‖ ^ (-4 : ℝ)) -
          (T₁ - T₂) * (‖ξ‖ ^ (4 : ℝ) * ‖ξ‖ ^ (-6 : ℝ)) := by ring
    rw [halg, h1, h2, mul_one, conductivityFirstInvariant_eq_integral_orthProjPerp hΩ hγ hx hθ,
      sub_mul]
    have hmul : T₁ * (‖ξ‖ ^ (2 : ℝ))⁻¹ =
        ∫ ω, ((a ω).eval x)⁻¹ * ⟪∇ (a ω).eval x, θ⟫_ℝ ^ 2 ∂μ := by
      rw [mul_comm, ← integral_const_mul]
      refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only [a]; rw [hθ_in, inner_gradient_eq_sum_lineDeriv (hda ω) ξ]; ring
    have hint1' : Integrable (fun ω ↦ ((a ω).eval x)⁻¹ *
        ∑ j : Fin n, lineDeriv ℝ (a ω).eval x (eVec j) ^ 2) μ :=
      integrable_inv_mul_sum_sq_lineDeriv_eval hΩ hγ hx
    have hint2' : Integrable (fun ω ↦ ((a ω).eval x)⁻¹ * ⟪∇ (a ω).eval x, θ⟫_ℝ ^ 2) μ :=
      integrable_inv_mul_grad_inner_sq hΩ hγ hx θ
    have hS1_sub : S₁ - ∫ ω, ((a ω).eval x)⁻¹ * ⟪∇ (a ω).eval x, θ⟫_ℝ ^ 2 ∂μ =
        ∫ ω, ((a ω).eval x)⁻¹ * ∑ j : Fin n, lineDeriv ℝ (a ω).eval x (eVec j) ^ 2 -
          ((a ω).eval x)⁻¹ * ⟪∇ (a ω).eval x, θ⟫_ℝ ^ 2 ∂μ :=
      (integral_sub hint1' hint2').symm
    rw [hmul, show S₁ - S₂ -
        (∫ ω, ((a ω).eval x)⁻¹ * ⟪∇ (a ω).eval x, θ⟫_ℝ ^ 2 ∂μ - T₂ * (‖ξ‖ ^ (2 : ℝ))⁻¹) =
        (S₁ - ∫ ω, ((a ω).eval x)⁻¹ * ⟪∇ (a ω).eval x, θ⟫_ℝ ^ 2 ∂μ) -
          (S₂ - T₂ * (‖ξ‖ ^ (2 : ℝ))⁻¹) from by ring,
      hS1_sub]
    congr 1
    · refine integral_congr_ae (.of_forall fun ω ↦ ?_)
      dsimp only [a]
      rw [norm_sq_orthProjPerp_of_norm_eq_one hθ, norm_sq_eq_sum_lineDeriv_sq (hda ω), mul_sub]
    · rw [norm_sq_orthProjPerp_of_norm_eq_one hθ, norm_sq_eq_sum_lineDeriv_sq hdm,
        hθ_in, inner_gradient_eq_sum_lineDeriv hdm ξ]; ring
  have hc := congrArg (fun r : ℝ ↦ (r : ℂ)) hrhs
  push_cast at hc ⊢
  exact hc.symm

/-- For $n \ge 2$, knowing $\mathcal{V}_\gamma(x, \theta)$ for all unit $\theta$ uniquely
determines the entire covariance matrix $C_a(x)$. -/
theorem conductivityCovMatrix_eq_of_firstInvariant_eq {n : ℕ} (hn : 2 ≤ n)
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳₁ : Type*} [MeasurableSpace 𝒳₁] {μ₁ : Measure 𝒳₁} [IsProbabilityMeasure μ₁]
    {γ₁ : 𝒳₁ → SmoothPosConductivity Ω} (hγ₁ : IsUniformlyBoundedConductivity hΩ μ₁ γ₁)
    {𝒳₂ : Type*} [MeasurableSpace 𝒳₂] {μ₂ : Measure 𝒳₂} [IsProbabilityMeasure μ₂]
    {γ₂ : 𝒳₂ → SmoothPosConductivity Ω} (hγ₂ : IsUniformlyBoundedConductivity hΩ μ₂ γ₂)
    {x : CoordinateSpace n}
    (hV : ∀ θ : CoordinateSpace n, ‖θ‖ = 1 →
      conductivityFirstInvariant hΩ hγ₁ x θ = conductivityFirstInvariant hΩ hγ₂ x θ) :
    conductivityCovMatrix hΩ hγ₁ x = conductivityCovMatrix hΩ hγ₂ x := by
  let M₁ := conductivityCovMatrix hΩ hγ₁ x; let M₂ := conductivityCovMatrix hΩ hγ₂ x
  have he_quad : ∀ (M : Matrix (Fin n) (Fin n) ℝ) (k : Fin n),
      ∑ i : Fin n, ∑ j : Fin n, (eVec k : CoordinateSpace n) i * M i j *
        (eVec k : CoordinateSpace n) j = M k k := fun M k ↦ by simp [PiLp.single_apply]
  have hsum_V : ∀ M : Matrix (Fin n) (Fin n) ℝ,
      ∑ k : Fin n, (M.trace - ∑ i : Fin n, ∑ j : Fin n,
        (eVec k : CoordinateSpace n) i * M i j * (eVec k : CoordinateSpace n) j) =
      ((n : ℝ) - 1) * M.trace := fun M ↦ by
    simp_rw [he_quad, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    rw [show ∑ k : Fin n, M k k = M.trace from rfl]; ring
  have hn1 : ((n : ℝ) - 1) ≠ 0 := by
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have htr : M₁.trace = M₂.trace := mul_left_cancel₀ hn1 <| by
    rw [← hsum_V M₁, ← hsum_V M₂]
    exact Finset.sum_congr rfl fun k _ ↦ hV (eVec k) (by simp [PiLp.norm_single])
  have hquad_all : ∀ v : CoordinateSpace n,
      ∑ i : Fin n, ∑ j : Fin n, v i * M₁ i j * v j =
        ∑ i : Fin n, ∑ j : Fin n, v i * M₂ i j * v j := fun v ↦ by
    rcases eq_or_ne v 0 with rfl | hv
    · simp
    · let θ := ‖v‖⁻¹ • v
      have hqu := hV θ (norm_smul_inv_self hv)
      simp only [conductivityFirstInvariant_apply] at hqu
      have hq_θ : ∑ i : Fin n, ∑ j : Fin n, θ i * M₁ i j * θ j =
          ∑ i : Fin n, ∑ j : Fin n, θ i * M₂ i j * θ j := by
        change M₁.trace - ∑ i : Fin n, ∑ j : Fin n, θ i * M₁ i j * θ j =
          M₂.trace - ∑ i : Fin n, ∑ j : Fin n, θ i * M₂ i j * θ j at hqu
        linarith
      have hscale : ∀ M : Matrix (Fin n) (Fin n) ℝ,
          ∑ i : Fin n, ∑ j : Fin n, v i * M i j * v j =
            ‖v‖ ^ 2 * ∑ i : Fin n, ∑ j : Fin n, θ i * M i j * θ j := fun M ↦ by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [θ, PiLp.smul_apply, smul_eq_mul]
        field_simp [(norm_pos_iff.mpr hv).ne']
      rw [hscale M₁, hscale M₂, hq_θ]
  ext i j
  have hpol : ∀ M : Matrix (Fin n) (Fin n) ℝ, M.IsSymm → 2 * M i j =
      (∑ a : Fin n, ∑ b : Fin n, ((eVec i + eVec j : CoordinateSpace n) a) * M a b *
        ((eVec i + eVec j : CoordinateSpace n) b)) -
      (∑ a : Fin n, ∑ b : Fin n, (eVec i : CoordinateSpace n) a * M a b *
        (eVec i : CoordinateSpace n) b) -
      (∑ a : Fin n, ∑ b : Fin n, (eVec j : CoordinateSpace n) a * M a b *
        (eVec j : CoordinateSpace n) b) := fun M hS ↦ by
    have hsym : M j i = M i j := congrFun (congrFun hS i) j
    have he_add : ∀ a : Fin n, ((eVec i + eVec j : CoordinateSpace n) a) =
        (if a = i then 1 else 0) + (if a = j then 1 else 0) := fun a ↦ by
      simp [PiLp.add_apply, PiLp.single_apply]
    have he_single : ∀ (k a : Fin n), ((eVec k : CoordinateSpace n) a) = if a = k then 1 else 0 :=
      fun k a ↦ by simp [PiLp.single_apply]
    simp_rw [he_add, he_single]
    simp only [add_mul, mul_add, Finset.sum_add_distrib, ite_mul, mul_ite, zero_mul, mul_zero,
      one_mul, mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    linarith
  have h1 := hpol M₁ (isSymm_conductivityCovMatrix hΩ hγ₁ x)
  have h2 := hpol M₂ (isSymm_conductivityCovMatrix hΩ hγ₂ x)
  rw [hquad_all (eVec i + eVec j), hquad_all (eVec i), hquad_all (eVec j)] at h1; linarith

/-- For $n \ge 2$, $\overline{R} = \mathbb{E} R_\gamma$ uniquely determines $C_a(x)$ at every
interior point $x \in \Omega$. -/
theorem conductivityCovMatrix_eq_of_averagedConductivityGreen_eq {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳₁ : Type*} [MeasurableSpace 𝒳₁] {μ₁ : Measure 𝒳₁} [IsProbabilityMeasure μ₁]
    {γ₁ : 𝒳₁ → SmoothPosConductivity Ω} (hγ₁ : IsUniformlyBoundedConductivity hΩ μ₁ γ₁)
    {𝒳₂ : Type*} [MeasurableSpace 𝒳₂] {μ₂ : Measure 𝒳₂} [IsProbabilityMeasure μ₂]
    {γ₂ : 𝒳₂ → SmoothPosConductivity Ω} (hγ₂ : IsUniformlyBoundedConductivity hΩ μ₂ γ₂)
    (hR : averagedConductivityGreen hΩ hγ₁ = averagedConductivityGreen hΩ hγ₂)
    {x : CoordinateSpace n} (hx : x ∈ Ω) :
    conductivityCovMatrix hΩ hγ₁ x = conductivityCovMatrix hΩ hγ₂ x := by
  refine conductivityCovMatrix_eq_of_firstInvariant_eq hn hΩ hγ₁ hγ₂ fun θ hθ ↦ ?_
  have hθ_ne : θ ≠ 0 := fun h0 ↦ by simp [h0] at hθ
  have hθ_unit : ‖θ‖⁻¹ • θ = θ := by rw [hθ, inv_one, one_smul]
  have h1 := conductivityFirstInvariant_eq_neg_rpow_mul_interiorSymbolCoeff_two hΩ hγ₁ hx hθ_ne
  have h2 := conductivityFirstInvariant_eq_neg_rpow_mul_interiorSymbolCoeff_two hΩ hγ₂ hx hθ_ne
  rw [hθ_unit] at h1 h2
  have hop_eq : averagedConductivityGreen hΩ hγ₁ - (harmonicMeanConductivity hΩ hγ₁).greenOp hΩ =
      averagedConductivityGreen hΩ hγ₂ - (harmonicMeanConductivity hΩ hγ₂).greenOp hΩ := by
    rw [hR, harmonicMeanConductivity_eq_of_averagedConductivityGreen_eq hΩ hγ₁ hγ₂ hR]
  rw [interiorSymbolCoeff_op_congr hop_eq _
    ((hasInteriorRightSymbol_averagedConductivityGreen hΩ hγ₂).sub
      (hasInteriorRightSymbol_conductivityGreen hΩ (harmonicMeanConductivity hΩ hγ₂)))
    2 x θ] at h1
  exact Complex.ofReal_injective (h1.trans h2.symm)

end ConductivityFirstInvariant

/-! ### 3. Two-Atom Rigidity for Conductivity Green's Operators -/

section TwoAtomRigidity

private def condTwoAtomMeasure {τ : ℝ} (_hτ0 : 0 < τ) (_hτ1 : τ < 1) : Measure Bool :=
  ENNReal.ofReal τ • Measure.dirac true + ENNReal.ofReal (1 - τ) • Measure.dirac false

private lemma isProbabilityMeasure_condTwoAtomMeasure {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) :
    IsProbabilityMeasure (condTwoAtomMeasure hτ0 hτ1) where
  measure_univ := by
    rw [condTwoAtomMeasure, FunLike.coe_add, FunLike.coe_smul, FunLike.coe_smul,
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      Measure.dirac_apply_of_mem (mem_univ _), Measure.dirac_apply_of_mem (mem_univ _),
      smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← ENNReal.ofReal_add hτ0.le (by linarith)]
    norm_num

private lemma integral_condTwoAtomMeasure {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (f : Bool → E) :
    ∫ b, f b ∂(condTwoAtomMeasure hτ0 hτ1) = τ • f true + (1 - τ) • f false := by
  have h1 : Integrable f (ENNReal.ofReal τ • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable f (ENNReal.ofReal (1 - τ) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [condTwoAtomMeasure, integral_add_measure h1 h2, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac,
    ENNReal.toReal_ofReal hτ0.le, ENNReal.toReal_ofReal (by linarith)]

private lemma isUniformlyBoundedConductivity_condBool {n : ℕ}
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1) (γ₁ γ₂ : SmoothPosConductivity Ω) :
    IsUniformlyBoundedConductivity hΩ (condTwoAtomMeasure hτ0 hτ1) (fun b ↦ cond b γ₁ γ₂) := by
  refine ⟨measurable_of_countable _, fun N ↦ ⟨max (γ₁.toSmooth.cNorm hΩ N)
    (γ₂.toSmooth.cNorm hΩ N), .of_forall fun b ↦ ?_⟩,
    min γ₁.exists_pos_lower.choose γ₂.exists_pos_lower.choose,
    lt_min γ₁.exists_pos_lower.choose_spec.1 γ₂.exists_pos_lower.choose_spec.1,
    .of_forall fun b x ↦ ?_⟩
  · cases b <;> [exact le_max_right _ _; exact le_max_left _ _]
  · cases b <;> [exact (min_le_right _ _).trans (γ₂.exists_pos_lower.choose_spec.2 x);
      exact (min_le_left _ _).trans (γ₁.exists_pos_lower.choose_spec.2 x)]

private lemma orthProjPerp_eq_zero_of_forall_unit {n : ℕ} (hn : 2 ≤ n) {w : CoordinateSpace n}
    (hw : ∀ θ : CoordinateSpace n, ‖θ‖ = 1 → orthProjPerp θ w = 0) : w = 0 := by
  by_contra hne
  let i₀ : Fin n := ⟨0, by omega⟩; let i₁ : Fin n := ⟨1, by omega⟩
  have hi_ne : i₀ ≠ i₁ := by simp [i₀, i₁]
  have exists_perp : ∃ θ : CoordinateSpace n, ‖θ‖ = 1 ∧ ⟪w, θ⟫_ℝ = 0 := by
    by_cases h0 : w i₀ = 0
    · exact ⟨eVec i₀, by simp [PiLp.norm_single], by simp [EuclideanSpace.inner_single_right, h0]⟩
    · by_cases h1 : w i₁ = 0
      · exact ⟨eVec i₁, by simp [PiLp.norm_single],
          by simp [EuclideanSpace.inner_single_right, h1]⟩
      · let u : CoordinateSpace n := w i₁ • eVec i₀ - w i₀ • eVec i₁
        have hu_ne : u ≠ 0 := fun hu ↦ by
          have hui : u i₀ = 0 := congrArg (fun v : CoordinateSpace n ↦ v i₀) hu
          simp only [u, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
            PiLp.single_apply, ↓reduceIte, hi_ne, mul_one, mul_zero, sub_zero] at hui
          exact h1 hui
        refine ⟨‖u‖⁻¹ • u, norm_smul_inv_self hu_ne, ?_⟩
        rw [inner_smul_right]
        have hwu : ⟪w, u⟫_ℝ = 0 := by
          simp only [u, inner_sub_right, inner_smul_right, EuclideanSpace.inner_single_right,
            conj_trivial]; ring
        rw [hwu, mul_zero]
  obtain ⟨θ, hθ, hinner⟩ := exists_perp
  have hp := hw θ hθ
  rw [orthProjPerp_apply, hinner, zero_smul, sub_zero] at hp; exact hne hp

private lemma twoAtom_firstInvariant_formula {n : ℕ} {Ω : Opens (CoordinateSpace n)}
    (hΩ : IsBounded (Ω : Set (CoordinateSpace n))) {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (γ₁ γ₂ : SmoothPosConductivity Ω) {x θ : CoordinateSpace n} (hx : x ∈ Ω) (hθ : ‖θ‖ = 1) :
    let _ := isProbabilityMeasure_condTwoAtomMeasure hτ0 hτ1
    let hγB := isUniformlyBoundedConductivity_condBool hΩ hτ0 hτ1 γ₁ γ₂
    let a₁ := (γ₁.invOfIsBounded hΩ).eval x
    let a₂ := (γ₂.invOfIsBounded hΩ).eval x
    let m := τ * a₁ + (1 - τ) * a₂
    conductivityFirstInvariant hΩ hγB x θ =
      (τ * (1 - τ) / (a₁ * a₂ * m)) *
        ‖a₂ • orthProjPerp θ (∇ (γ₁.invOfIsBounded hΩ).eval x) -
          a₁ • orthProjPerp θ (∇ (γ₂.invOfIsBounded hΩ).eval x)‖ ^ 2 := by
  let _ := isProbabilityMeasure_condTwoAtomMeasure hτ0 hτ1
  let hγB := isUniformlyBoundedConductivity_condBool hΩ hτ0 hτ1 γ₁ γ₂
  let a₁ := (γ₁.invOfIsBounded hΩ).eval x; let a₂ := (γ₂.invOfIsBounded hΩ).eval x
  let m := τ * a₁ + (1 - τ) * a₂
  have hm_eq : (meanInvConductivity hΩ hγB).eval x = m := by
    rw [meanInvConductivity_eval_of_mem hΩ hγB hx, integral_condTwoAtomMeasure hτ0 hτ1]
    simp [a₁, a₂, m, SmoothPosConductivity.eval_of_mem _ hx]
  have hgrad_m : ∇ (meanInvConductivity hΩ hγB).eval x =
      τ • ∇ (γ₁.invOfIsBounded hΩ).eval x + (1 - τ) • ∇ (γ₂.invOfIsBounded hΩ).eval x := by
    have hev : (meanInvConductivity hΩ hγB).eval =ᶠ[𝓝 x]
        fun y ↦ τ * (γ₁.invOfIsBounded hΩ).eval y + (1 - τ) * (γ₂.invOfIsBounded hΩ).eval y := by
      filter_upwards [Ω.isOpen.mem_nhds hx] with y hy
      rw [meanInvConductivity_eval_of_mem hΩ hγB hy, integral_condTwoAtomMeasure hτ0 hτ1]
      simp [SmoothPosConductivity.eval_of_mem _ hy]
    have hfd : HasFDerivAt
        (fun y ↦ τ * (γ₁.invOfIsBounded hΩ).eval y + (1 - τ) * (γ₂.invOfIsBounded hΩ).eval y)
        (τ • fderiv ℝ (γ₁.invOfIsBounded hΩ).eval x +
          (1 - τ) • fderiv ℝ (γ₂.invOfIsBounded hΩ).eval x) x :=
      ((diffAt_spc (γ₁.invOfIsBounded hΩ) hx).hasFDerivAt.const_mul τ).add
        ((diffAt_spc (γ₂.invOfIsBounded hΩ) hx).hasFDerivAt.const_mul (1 - τ))
    apply (toDual ℝ (CoordinateSpace n)).injective
    rw [toDual_gradient, hev.fderiv_eq, hfd.fderiv, map_add, map_smul, map_smul,
      toDual_gradient, toDual_gradient]
  have hproj_m : orthProjPerp θ (∇ (meanInvConductivity hΩ hγB).eval x) =
      τ • orthProjPerp θ (∇ (γ₁.invOfIsBounded hΩ).eval x) +
        (1 - τ) • orthProjPerp θ (∇ (γ₂.invOfIsBounded hΩ).eval x) := by
    rw [hgrad_m]; simp only [orthProjPerp_apply, inner_add_left, inner_smul_left,
      RCLike.conj_to_real]; module
  have hV := conductivityFirstInvariant_eq_integral_orthProjPerp hΩ hγB hx hθ
  rw [integral_condTwoAtomMeasure hτ0 hτ1] at hV
  simp only [Bool.cond_true, Bool.cond_false, smul_eq_mul, hm_eq, hproj_m] at hV
  dsimp only; rw [hV]
  have ha₁_pos : 0 < a₁ := (γ₁.invOfIsBounded hΩ).eval_pos x
  have ha₂_pos : 0 < a₂ := (γ₂.invOfIsBounded hΩ).eval_pos x
  have hm_pos : 0 < m := add_pos (mul_pos hτ0 ha₁_pos) (mul_pos (sub_pos.mpr hτ1) ha₂_pos)
  set u₁ := orthProjPerp θ (∇ (γ₁.invOfIsBounded hΩ).eval x)
  set u₂ := orthProjPerp θ (∇ (γ₂.invOfIsBounded hΩ).eval x)
  have hnorm_lin : ∀ (c₁ c₂ : ℝ) (v₁ v₂ : CoordinateSpace n),
      ‖c₁ • v₁ + c₂ • v₂‖ ^ 2 =
        c₁ ^ 2 * ‖v₁‖ ^ 2 + 2 * c₁ * c₂ * ⟪v₁, v₂⟫_ℝ + c₂ ^ 2 * ‖v₂‖ ^ 2 := fun c₁ c₂ v₁ v₂ ↦ by
    rw [← real_inner_self_eq_norm_sq, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      RCLike.conj_to_real, RCLike.conj_to_real, real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq, real_inner_comm v₂ v₁]; ring
  have hsub : a₂ • u₁ - a₁ • u₂ = a₂ • u₁ + (-a₁) • u₂ := by rw [sub_eq_add_neg, neg_smul]
  rw [hnorm_lin τ (1 - τ) u₁ u₂, hsub, hnorm_lin a₂ (-a₁) u₁ u₂]
  have ha₁' : (γ₁.invOfIsBounded hΩ).eval x = a₁ := rfl
  have ha₂' : (γ₂.invOfIsBounded hΩ).eval x = a₂ := rfl
  rw [ha₁', ha₂']
  change τ * (a₁⁻¹ * ‖u₁‖ ^ 2) + (1 - τ) * (a₂⁻¹ * ‖u₂‖ ^ 2) - m⁻¹ * _ =
    (τ * (1 - τ) / (a₁ * a₂ * m)) * _
  field_simp [ha₁_pos.ne', ha₂_pos.ne', hm_pos.ne']; ring

/-- **Two-atom conductivity Green rigidity**:
if $n \ge 2$, $\Omega$ is connected, $0 < \tau < 1$, and
$R_\gamma = \tau R_{\gamma_1} + (1 - \tau) R_{\gamma_2}$, then $\gamma_2 = C \gamma_1$ for some
constant $C > 0$ and $\gamma^{-1} = \tau \gamma_1^{-1} + (1 - \tau) \gamma_2^{-1}$. -/
theorem conductivity_green_rigidity {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    (hconn : IsConnected (Ω : Set (CoordinateSpace n)))
    {γ γ₁ γ₂ : SmoothPosConductivity Ω} {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ < 1)
    (hR : γ.greenOp hΩ = τ • γ₁.greenOp hΩ + (1 - τ) • γ₂.greenOp hΩ) :
    ∃ (C : ℝ) (hC : 0 < C),
      γ₂ = γ₁.posSMul hC ∧
      (γ.invOfIsBounded hΩ).toSmooth =
        τ • (γ₁.invOfIsBounded hΩ).toSmooth + (1 - τ) • (γ₂.invOfIsBounded hΩ).toSmooth := by
  let _ := isProbabilityMeasure_condTwoAtomMeasure hτ0 hτ1
  let hγB := isUniformlyBoundedConductivity_condBool hΩ hτ0 hτ1 γ₁ γ₂
  let hγConst := IsUniformlyBoundedConductivity.const hΩ (condTwoAtomMeasure hτ0 hτ1) γ
  let a₁ := γ₁.invOfIsBounded hΩ; let a₂ := γ₂.invOfIsBounded hΩ
  have havg_const : averagedConductivityGreen hΩ hγConst = γ.greenOp hΩ := by
    refine ContinuousLinearMap.ext fun f ↦ ext_inner_right ℝ fun g ↦ ?_
    rw [inner_averagedConductivityGreen, integral_condTwoAtomMeasure hτ0 hτ1]
    simp only [smul_eq_mul]; ring
  have havg_eq : averagedConductivityGreen hΩ hγB = averagedConductivityGreen hΩ hγConst := by
    rw [havg_const]; refine ContinuousLinearMap.ext fun f ↦ ext_inner_right ℝ fun g ↦ ?_
    rw [inner_averagedConductivityGreen, integral_condTwoAtomMeasure hτ0 hτ1]
    simp only [Bool.cond_true, Bool.cond_false, smul_eq_mul]
    rw [hR, FunLike.coe_add, FunLike.coe_smul, FunLike.coe_smul,
      Pi.add_apply, Pi.smul_apply, Pi.smul_apply,
      inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
      RCLike.conj_to_real]
  have hm_const : meanInvConductivity hΩ hγConst = γ.invOfIsBounded hΩ := by
    refine SmoothPosConductivity.ext fun x ↦ ?_
    rw [meanInvConductivity_apply, integral_condTwoAtomMeasure hτ0 hτ1]
    simp only [smul_eq_mul, SmoothPosConductivity.invOfIsBounded_apply]; ring
  have hm_eq : γ.invOfIsBounded hΩ = meanInvConductivity hΩ hγB :=
    hm_const.symm.trans
      (meanInvConductivity_eq_of_averagedConductivityGreen_eq hΩ hγConst hγB havg_eq.symm)
  have hinv_comb : (γ.invOfIsBounded hΩ).toSmooth =
      τ • a₁.toSmooth + (1 - τ) • a₂.toSmooth := by
    refine SmoothOnClosure.ext fun x ↦ ?_
    rw [SmoothPosConductivity.toSmooth_apply, hm_eq, meanInvConductivity_apply,
      integral_condTwoAtomMeasure hτ0 hτ1]; simp [a₁, a₂, smul_eq_mul]
  have hgrad_zero : ∀ x ∈ Ω, (a₂.eval x) • ∇ a₁.eval x - (a₁.eval x) • ∇ a₂.eval x = 0 :=
    fun x hx ↦ by
      refine orthProjPerp_eq_zero_of_forall_unit hn fun θ hθ ↦ ?_
      have hθ_ne : θ ≠ 0 := fun h0 ↦ by simp [h0] at hθ
      have hθ_unit : ‖θ‖⁻¹ • θ = θ := by rw [hθ, inv_one, one_smul]
      have hV1 := conductivityFirstInvariant_eq_neg_rpow_mul_interiorSymbolCoeff_two hΩ hγB hx hθ_ne
      have hV2 :=
        conductivityFirstInvariant_eq_neg_rpow_mul_interiorSymbolCoeff_two hΩ hγConst hx hθ_ne
      rw [hθ_unit] at hV1 hV2
      have hharm1 : harmonicMeanConductivity hΩ hγB = γ := by
        rw [harmonicMeanConductivity_def, ← hm_eq,
          SmoothPosConductivity.invOfIsBounded_invOfIsBounded]
      have hharm2 : harmonicMeanConductivity hΩ hγConst = γ := by
        rw [harmonicMeanConductivity_def, hm_const,
          SmoothPosConductivity.invOfIsBounded_invOfIsBounded]
      have hop0 : averagedConductivityGreen hΩ hγConst -
          (harmonicMeanConductivity hΩ hγConst).greenOp hΩ = 0 := by
        rw [havg_const, hharm2, sub_self]
      have hop_eq : averagedConductivityGreen hΩ hγB -
          (harmonicMeanConductivity hΩ hγB).greenOp hΩ =
          averagedConductivityGreen hΩ hγConst -
          (harmonicMeanConductivity hΩ hγConst).greenOp hΩ := by rw [havg_eq, hharm1, hharm2]
      have hz2 : interiorSymbolCoeff
          ((hasInteriorRightSymbol_averagedConductivityGreen hΩ hγConst).sub
            (hasInteriorRightSymbol_conductivityGreen hΩ (harmonicMeanConductivity hΩ hγConst)))
          2 x θ = 0 := interiorSymbolCoeff_op_zero hop0 _ 2 x θ
      have hsym_eq : interiorSymbolCoeff
          ((hasInteriorRightSymbol_averagedConductivityGreen hΩ hγB).sub
            (hasInteriorRightSymbol_conductivityGreen hΩ (harmonicMeanConductivity hΩ hγB)))
          2 x θ =
          interiorSymbolCoeff
            ((hasInteriorRightSymbol_averagedConductivityGreen hΩ hγConst).sub
              (hasInteriorRightSymbol_conductivityGreen hΩ (harmonicMeanConductivity hΩ hγConst)))
            2 x θ :=
        interiorSymbolCoeff_op_congr hop_eq _ _ 2 x θ
      rw [hsym_eq, hz2, mul_zero] at hV1
      rw [Complex.ofReal_eq_zero,
        twoAtom_firstInvariant_formula hΩ hτ0 hτ1 γ₁ γ₂ hx hθ] at hV1
      have hm_pos : 0 < τ * a₁.eval x + (1 - τ) * a₂.eval x :=
        add_pos (mul_pos hτ0 (a₁.eval_pos x)) (mul_pos (sub_pos.mpr hτ1) (a₂.eval_pos x))
      have hc_pos : 0 < τ * (1 - τ) / (a₁.eval x * a₂.eval x *
          (τ * a₁.eval x + (1 - τ) * a₂.eval x)) :=
        div_pos (mul_pos hτ0 (sub_pos.mpr hτ1))
          (mul_pos (mul_pos (a₁.eval_pos x) (a₂.eval_pos x)) hm_pos)
      have hsq0 : ‖a₂.eval x • orthProjPerp θ (∇ a₁.eval x) -
          a₁.eval x • orthProjPerp θ (∇ a₂.eval x)‖ ^ 2 = 0 :=
        (mul_eq_zero.mp hV1).resolve_left hc_pos.ne'
      have hlin : orthProjPerp θ (a₂.eval x • ∇ a₁.eval x - a₁.eval x • ∇ a₂.eval x) =
          a₂.eval x • orthProjPerp θ (∇ a₁.eval x) - a₁.eval x • orthProjPerp θ (∇ a₂.eval x) := by
        simp only [orthProjPerp_apply, inner_sub_left, inner_smul_left, RCLike.conj_to_real]; module
      rw [hlin]; exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  let q : CoordinateSpace n → ℝ := fun y ↦ a₁.eval y * (a₂.eval y)⁻¹
  have hq_diff : DifferentiableOn ℝ q (Ω : Set (CoordinateSpace n)) := fun y hy ↦
    ((diffAt_spc a₁ hy).hasFDerivAt.fun_mul
      ((hasFDerivAt_inv (a₂.eval_pos y).ne').comp y
        (diffAt_spc a₂ hy).hasFDerivAt)).differentiableAt.differentiableWithinAt
  have hq_fderiv : (Ω : Set (CoordinateSpace n)).EqOn (fderiv ℝ q) 0 := fun y hy ↦ by
    have hd1 := diffAt_spc a₁ hy; have hd2 := diffAt_spc a₂ hy
    have hne2 : a₂.eval y ≠ 0 := (a₂.eval_pos y).ne'
    have hinv2 := (hasFDerivAt_inv hne2).comp y hd2.hasFDerivAt
    have hq_fd : HasFDerivAt q
        (a₁.eval y • ((toSpanSingleton ℝ (-(a₂.eval y ^ 2)⁻¹)).comp (fderiv ℝ a₂.eval y)) +
          (a₂.eval y)⁻¹ • fderiv ℝ a₁.eval y) y :=
      hd1.hasFDerivAt.fun_mul hinv2
    rw [Pi.zero_apply, hq_fd.fderiv]
    have hnum : a₂.eval y • fderiv ℝ a₁.eval y - a₁.eval y • fderiv ℝ a₂.eval y = 0 := by
      have hg := congrArg (toDual ℝ (CoordinateSpace n)) (hgrad_zero y hy)
      rwa [map_sub, map_smul, map_smul, map_zero, toDual_gradient, toDual_gradient] at hg
    ext v
    have hfv := congrArg (fun L : CoordinateSpace n →L[ℝ] ℝ ↦ L v) hnum
    simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply,
      toSpanSingleton_apply, smul_eq_mul, zero_apply, sub_eq_zero] at hfv ⊢
    field_simp [hne2]; linarith
  obtain ⟨x₀, hx₀⟩ := hconn.nonempty
  refine ⟨q x₀, mul_pos (a₁.eval_pos x₀) (inv_pos.mpr (a₂.eval_pos x₀)),
    SmoothPosConductivity.ext_of_eqOn_open fun x hx ↦ ?_, hinv_comb⟩
  have hq_eq : q x = q x₀ :=
    Ω.isOpen.is_const_of_fderiv_eq_zero hconn.isPreconnected hq_diff hq_fderiv hx hx₀
  have ha12 : a₁.eval x = q x₀ * a₂.eval x := by
    dsimp only [q] at hq_eq
    exact (div_eq_iff (a₂.eval_pos x).ne').mp (by simpa only [div_eq_mul_inv] using hq_eq)
  simp only [a₁, a₂, SmoothPosConductivity.eval_of_mem _ hx,
    SmoothPosConductivity.invOfIsBounded_apply, SmoothPosConductivity.posSMul_apply] at ha12 ⊢
  field_simp [γ₁.apply_ne_zero _, γ₂.apply_ne_zero _] at ha12 ⊢; linarith

end TwoAtomRigidity

/-! ### 4. Remark on Scalar-Multiple Non-Identifiability -/

section ScalarMultipleRemark

/-- **Random scalar-multiple harmonic-mean identity**: for
$\gamma(\omega, x) = \alpha(\omega) \gamma_0(x)$ with uniformly bounded positive measurable
$\alpha$, $\overline{R} = \mathbb{E}[\alpha^{-1}] R_{\gamma_0} = R_{\gamma_h}$ where
$\gamma_h = (\mathbb{E}[\alpha^{-1}])^{-1} \gamma_0$. -/
theorem averagedConductivityGreen_scalarMultiple_eq {n : ℕ} [NeZero n]
    {Ω : Opens (CoordinateSpace n)} (hΩ : IsBounded (Ω : Set (CoordinateSpace n)))
    {𝒳 : Type*} [MeasurableSpace 𝒳] {μ : Measure 𝒳} [IsProbabilityMeasure μ]
    (γ₀ : SmoothPosConductivity Ω) {α : 𝒳 → ℝ} (hα_meas : Measurable α) (hα_pos : ∀ ω, 0 < α ω)
    (hα_lo : ∃ a₀ > (0 : ℝ), ∀ᵐ ω ∂μ, a₀ ≤ α ω) (hα_hi : ∃ A₀ : ℝ, ∀ᵐ ω ∂μ, α ω ≤ A₀) :
    let hγ := isUniformlyBoundedConductivity_posSMul hΩ γ₀ hα_meas hα_pos hα_lo hα_hi
    let hharm := inv_pos.mpr (integral_inv_pos_of_ae_lower hα_meas hα_pos hα_lo)
    averagedConductivityGreen hΩ hγ = (∫ ω, (α ω)⁻¹ ∂μ) • γ₀.greenOp hΩ ∧
      averagedConductivityGreen hΩ hγ = (γ₀.posSMul hharm).greenOp hΩ := by
  refine ⟨averagedConductivityGreen_posSMul_eq_smul hΩ γ₀ hα_meas hα_pos hα_lo hα_hi, ?_⟩
  rw [averagedConductivityGreen_posSMul_eq_harmonicMean hΩ γ₀ hα_meas hα_pos hα_lo hα_hi,
    harmonicMeanConductivity_posSMul_eq hΩ γ₀ hα_meas hα_pos hα_lo hα_hi]

/-- Concrete non-identifiability witness on $B(0, 1) \subset \mathbb{R}^n$: a non-degenerate
two-valued random scalar multiple of $\gamma_0 \equiv 1$ (taking values $1$ and $3$ with equal
probability $1/2$) has the exact same averaged conductivity Green's operator as the deterministic
constant conductivity $\gamma_h \equiv 3/2$. -/
theorem exists_nondegenerate_scalarMultiple_indistinguishable_unitBall (n : ℕ) [NeZero n] :
    let Ω := unitBallOpens n
    let hΩ := isBounded_unitBallOpens n
    ∃ (μ : Measure Bool) (_ : IsProbabilityMeasure μ) (γ : Bool → SmoothPosConductivity Ω)
      (hγ : IsUniformlyBoundedConductivity hΩ μ γ),
      γ true ≠ γ false ∧
      averagedConductivityGreen hΩ hγ =
        (SmoothPosConductivity.const (3 / 2) (by norm_num)).greenOp hΩ := by
  let Ω := unitBallOpens n; let hΩ := isBounded_unitBallOpens n
  let μ := condTwoAtomMeasure (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_condTwoAtomMeasure _ _
  let α : Bool → ℝ := fun b ↦ cond b 1 3
  have hα_pos : ∀ b, 0 < α b := fun b ↦ by cases b <;> norm_num [α]
  have hα_meas : Measurable α := measurable_of_countable α
  have hα_lo : ∃ a₀ > (0 : ℝ), ∀ᵐ b ∂μ, a₀ ≤ α b :=
    ⟨1, zero_lt_one, .of_forall fun b ↦ by cases b <;> norm_num [α]⟩
  have hα_hi : ∃ A₀ : ℝ, ∀ᵐ b ∂μ, α b ≤ A₀ :=
    ⟨3, .of_forall fun b ↦ by cases b <;> norm_num [α]⟩
  refine ⟨μ, inferInstance, _, isUniformlyBoundedConductivity_posSMul (μ := μ) hΩ 1
    hα_meas hα_pos hα_lo hα_hi, ?_, ?_⟩
  · intro heq
    have h0 : (0 : CoordinateSpace n) ∈ closure (Ω : Set (CoordinateSpace n)) :=
      subset_closure (by rw [coe_unitBallOpens]; exact Metric.mem_ball_self zero_lt_one)
    have hval := congrArg (fun g : SmoothPosConductivity Ω ↦ g ⟨0, h0⟩) heq
    simp [α] at hval
  · rw [averagedConductivityGreen_posSMul_eq_harmonicMean hΩ 1 hα_meas hα_pos hα_lo hα_hi]
    congr 1; refine SmoothPosConductivity.ext fun x ↦ ?_
    rw [harmonicMeanConductivity_apply, integral_condTwoAtomMeasure]
    simp only [SmoothPosConductivity.posSMul_apply, SmoothPosConductivity.one_apply, mul_one,
      Bool.cond_true, Bool.cond_false, smul_eq_mul, α]
    norm_num

end ScalarMultipleRemark

end Papers.arxiv_2605_20004
