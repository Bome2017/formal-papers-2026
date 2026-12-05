module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "Separable surfaces that are
   critical points of the Dirichlet energy", arXiv:2605.13033, https://arxiv.org/abs/2605.13033.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.MeanCurvatureBernstein.GraphicalHypersurface
public import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.ImplicitFunctionTheorem
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral

/-!
# Foundations for Separable Critical Points of the Dirichlet Energy

Basic planar differential calculus, the Dirichlet-energy PDE and its variational
characterizations, the definition of regular separable surfaces and their local graph
representation, and a non-degenerate harmonic separable surface witness, formalized in Lean with
standard axioms from Section 1 of Rafael López, *"Separable surfaces that are critical points of
the Dirichlet energy"* (`arXiv:2605.13033`).

## Main declarations
- `Papers.arxiv_2605_13033.pt`, `pdX`, `pdY`, `pdXX`, `pdYY`, `laplacian_pt_eq`,
  `laplacian_eq_zero_iff_harmonicOnNhd`: planar coordinates, partial derivatives, and Laplacian
  formulas on `EuclideanSpace ℝ (Fin 2)`.
- `Papers.arxiv_2605_13033.SatisfiesDirichletPDE`, `anisotropicIntegrand_eq_norm_sq_gradient`:
  the Dirichlet PDE `Δ φ = Λ / 2` and the anisotropic graphical energy integrand identity.
- `Papers.arxiv_2605_13033.hasDerivAt_dirichletEnergyDiff`, `hasDerivAt_dirichletFunctional`,
  `hasDerivAt_dirichletEnergy`, `satisfiesDirichletPDE_iff_forall_critical_diff`,
  `satisfiesDirichletPDE_iff_forall_critical`,
  `exists_satisfiesDirichletPDE_iff_forall_volumePreserving_critical_diff`,
  `exists_satisfiesDirichletPDE_iff_forall_volumePreserving_critical`,
  `exists_satisfiesDirichletPDE_iff_forall_anisotropic_critical`: first variation and
  Euler–Lagrange characterizations for unconstrained and volume-preserving variations.
- `Papers.arxiv_2605_13033.IsSeparableFunctions`, `separableSurface`, `IsRegularSeparable`,
  `separableUnitNormal`, `norm_separableUnitNormal_eq_one`,
  `exists_localGraph_of_deriv_h_ne_zero`: separable regular surfaces and local graph
  representation via the smooth implicit function theorem.
- `Papers.arxiv_2605_13033.exists_nondegenerate_separable_harmonic_surface`: an explicit
  non-degenerate harmonic separable surface witness.

## Source correspondence
- `separable-harmonic-for-arxiv.tex`, Section 1 ("Introduction
  and classification"):
  - Eq. `\eqref{eq1}` and functional `E[φ]`: `SatisfiesDirichletPDE`,
    `hasDerivAt_dirichletEnergyDiff`, `hasDerivAt_dirichletFunctional`,
    `satisfiesDirichletPDE_iff_forall_critical_diff`, `satisfiesDirichletPDE_iff_forall_critical`.
  - Eq. `\eqref{fu}` (anisotropic functional and volume-preserving variations):
    `anisotropicIntegrand_eq_norm_sq_gradient`,
    `setIntegral_anisotropicIntegrand_eq_dirichletEnergy`, `hasDerivAt_dirichletEnergy`,
    `exists_satisfiesDirichletPDE_iff_forall_volumePreserving_critical_diff`,
    `exists_satisfiesDirichletPDE_iff_forall_volumePreserving_critical`,
    `exists_satisfiesDirichletPDE_iff_forall_anisotropic_critical`.
  - Definition 1.1 and Eq. `\eqref{s1}`: `IsSeparableFunctions`, `separableSurface`,
    `IsRegularSeparable`, `separableUnitNormal`, `norm_separableUnitNormal_eq_one`,
    `exists_localGraph_of_deriv_h_ne_zero`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2605_13033

open InnerProductSpace MeasureTheory Set Filter Topology
open scoped ContDiff Gradient Laplacian

/-! ### Part 1: Planar coordinates, partial derivatives, and Laplacian -/

section PlanarCoordinates

/-- Planar point `(x, y)` in `EuclideanSpace ℝ (Fin 2)`. -/
def pt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x, y]

/-- Unfolding identity for `pt`. -/
theorem pt_def (x y : ℝ) : pt x y = WithLp.toLp 2 ![x, y] := by rfl

/-- First coordinate of `pt x y`. -/
@[simp, grind =] theorem pt_zero (x y : ℝ) : pt x y 0 = x := by simp [pt]

/-- Second coordinate of `pt x y`. -/
@[simp, grind =] theorem pt_one (x y : ℝ) : pt x y 1 = y := by simp [pt]

/-- Eta expansion for points in `EuclideanSpace ℝ (Fin 2)` in terms of `pt`. -/
@[simp] theorem pt_eta (p : EuclideanSpace ℝ (Fin 2)) : pt (p 0) (p 1) = p := by
  ext i
  fin_cases i <;> simp

private theorem hasDerivAt_pt_fst (x y : ℝ) :
    HasDerivAt (fun t ↦ pt t y) (EuclideanSpace.single 0 (1 : ℝ)) x := by
  have hfun : (fun t ↦ pt t y) = fun t ↦ pt 0 y + t • EuclideanSpace.single 0 (1 : ℝ) := by
    ext t i
    fin_cases i <;> simp
  rw [hfun]
  simpa using ((hasDerivAt_id x).smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).const_add
    (pt 0 y)

private theorem hasDerivAt_pt_snd (x y : ℝ) :
    HasDerivAt (fun s ↦ pt x s) (EuclideanSpace.single 1 (1 : ℝ)) y := by
  have hfun : (fun s ↦ pt x s) = fun s ↦ pt x 0 + s • EuclideanSpace.single 1 (1 : ℝ) := by
    ext s i
    fin_cases i <;> simp
  rw [hfun]
  simpa using ((hasDerivAt_id y).smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ))).const_add
    (pt x 0)

private theorem continuous_pt_fst (y : ℝ) : Continuous (fun t ↦ pt t y) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_pt_fst t y).continuousAt

private theorem continuous_pt_snd (x : ℝ) : Continuous (fun s ↦ pt x s) :=
  continuous_iff_continuousAt.mpr fun s ↦ (hasDerivAt_pt_snd x s).continuousAt

private theorem norm_pt_sub_pt_sq (x₁ y₁ x₂ y₂ : ℝ) :
    ‖pt x₁ y₁ - pt x₂ y₂‖ ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp

/-- First partial derivative of `φ : EuclideanSpace ℝ (Fin 2) → ℝ` with respect to `x`. -/
noncomputable def pdX (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun t ↦ φ (pt t y)) x

/-- Unfolding identity for `pdX`. -/
theorem pdX_def (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (x y : ℝ) :
    pdX φ x y = deriv (fun t ↦ φ (pt t y)) x := by rfl

/-- First partial derivative of `φ : EuclideanSpace ℝ (Fin 2) → ℝ` with respect to `y`. -/
noncomputable def pdY (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun s ↦ φ (pt x s)) y

/-- Unfolding identity for `pdY`. -/
theorem pdY_def (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (x y : ℝ) :
    pdY φ x y = deriv (fun s ↦ φ (pt x s)) y := by rfl

/-- Second partial derivative of `φ : EuclideanSpace ℝ (Fin 2) → ℝ` with respect to `x`. -/
noncomputable def pdXX (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun t ↦ pdX φ t y) x

/-- Unfolding identity for `pdXX`. -/
theorem pdXX_def (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (x y : ℝ) :
    pdXX φ x y = deriv (fun t ↦ pdX φ t y) x := by rfl

/-- Second partial derivative of `φ : EuclideanSpace ℝ (Fin 2) → ℝ` with respect to `y`. -/
noncomputable def pdYY (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (x y : ℝ) : ℝ :=
  deriv (fun s ↦ pdY φ x s) y

/-- Unfolding identity for `pdYY`. -/
theorem pdYY_def (φ : EuclideanSpace ℝ (Fin 2) → ℝ) (x y : ℝ) :
    pdYY φ x y = deriv (fun s ↦ pdY φ x s) y := by rfl

/-- If `φ` is differentiable at `pt x y`, then `pdX φ x y` equals `Dφ(pt x y)(e₀)`. -/
theorem pdX_eq_fderiv {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {x y : ℝ}
    (hφ : DifferentiableAt ℝ φ (pt x y)) :
    pdX φ x y = fderiv ℝ φ (pt x y) (EuclideanSpace.single 0 1) :=
  (hφ.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_pt_fst x y)).deriv

/-- If `φ` is differentiable at `pt x y`, then `pdY φ x y` equals `Dφ(pt x y)(e₁)`. -/
theorem pdY_eq_fderiv {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {x y : ℝ}
    (hφ : DifferentiableAt ℝ φ (pt x y)) :
    pdY φ x y = fderiv ℝ φ (pt x y) (EuclideanSpace.single 1 1) :=
  (hφ.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_pt_snd x y)).deriv

/-- First coordinate of `∇ φ (pt x y)` for differentiable `φ`. -/
theorem gradient_pt_zero {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {x y : ℝ}
    (hφ : DifferentiableAt ℝ φ (pt x y)) :
    (∇ φ (pt x y)) 0 = pdX φ x y := by
  rw [TauCeti.gradient_euclidean_apply, pdX_eq_fderiv hφ]

/-- Second coordinate of `∇ φ (pt x y)` for differentiable `φ`. -/
theorem gradient_pt_one {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {x y : ℝ}
    (hφ : DifferentiableAt ℝ φ (pt x y)) :
    (∇ φ (pt x y)) 1 = pdY φ x y := by
  rw [TauCeti.gradient_euclidean_apply, pdY_eq_fderiv hφ]

/-- Squared Euclidean norm of `∇ φ (pt x y)` in partial derivatives. -/
theorem norm_sq_gradient_pt {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {x y : ℝ}
    (hφ : DifferentiableAt ℝ φ (pt x y)) :
    ‖∇ φ (pt x y)‖ ^ 2 = pdX φ x y ^ 2 + pdY φ x y ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, gradient_pt_zero hφ, gradient_pt_one hφ]

/-- If `φ` is `C²` at `pt x y`, then `pdXX φ x y = D(z ↦ Dφ(z)(e₀))(pt x y)(e₀)`. -/
theorem pdXX_eq_fderiv_fderiv {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {x y : ℝ}
    (hφ : ContDiffAt ℝ 2 φ (pt x y)) :
    pdXX φ x y = fderiv ℝ (fun z ↦ fderiv ℝ φ z (EuclideanSpace.single 0 1))
      (pt x y) (EuclideanSpace.single 0 1) := by
  have hev : ∀ᶠ z in 𝓝 (pt x y), DifferentiableAt ℝ φ z :=
    (hφ.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by norm_num)
  have hfeq : (fun t ↦ pdX φ t y) =ᶠ[𝓝 x]
      fun t ↦ fderiv ℝ φ (pt t y) (EuclideanSpace.single 0 1) := by
    filter_upwards [(continuous_pt_fst y).continuousAt.preimage_mem_nhds hev] with t ht
    exact pdX_eq_fderiv ht
  have hfd1 : DifferentiableAt ℝ (fun z ↦ fderiv ℝ φ z (EuclideanSpace.single 0 (1 : ℝ)))
      (pt x y) :=
    ((hφ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  rw [pdXX_def, hfeq.deriv_eq]
  exact (hfd1.hasFDerivAt.comp_hasDerivAt x (hasDerivAt_pt_fst x y)).deriv

/-- If `φ` is `C²` at `pt x y`, then `pdYY φ x y = D(z ↦ Dφ(z)(e₁))(pt x y)(e₁)`. -/
theorem pdYY_eq_fderiv_fderiv {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {x y : ℝ}
    (hφ : ContDiffAt ℝ 2 φ (pt x y)) :
    pdYY φ x y = fderiv ℝ (fun z ↦ fderiv ℝ φ z (EuclideanSpace.single 1 1))
      (pt x y) (EuclideanSpace.single 1 1) := by
  have hev : ∀ᶠ z in 𝓝 (pt x y), DifferentiableAt ℝ φ z :=
    (hφ.eventually (by simp)).mono fun z hz ↦ hz.differentiableAt (by norm_num)
  have hfeq : (fun s ↦ pdY φ x s) =ᶠ[𝓝 y]
      fun s ↦ fderiv ℝ φ (pt x s) (EuclideanSpace.single 1 1) := by
    filter_upwards [(continuous_pt_snd x).continuousAt.preimage_mem_nhds hev] with s hs
    exact pdY_eq_fderiv hs
  have hfd1 : DifferentiableAt ℝ (fun z ↦ fderiv ℝ φ z (EuclideanSpace.single 1 (1 : ℝ)))
      (pt x y) :=
    ((hφ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero).clm_apply
      (differentiableAt_const _)
  rw [pdYY_def, hfeq.deriv_eq]
  exact (hfd1.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_pt_snd x y)).deriv

/-- **Coordinate formula for the planar Laplacian**: for `φ` twice continuously differentiable at
`pt x y`, `Δ φ (pt x y) = pdXX φ x y + pdYY φ x y`. -/
theorem laplacian_pt_eq {φ : EuclideanSpace ℝ (Fin 2) → ℝ} {x y : ℝ}
    (hφ : ContDiffAt ℝ 2 φ (pt x y)) :
    Δ φ (pt x y) = pdXX φ x y + pdYY φ x y := by
  have hfd : DifferentiableAt ℝ (fderiv ℝ φ) (pt x y) :=
    (hφ.fderiv_right (m := 1) le_rfl).differentiableAt one_ne_zero
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin 2) ℝ) hfd,
    Fin.sum_univ_two]
  simp only [EuclideanSpace.basisFun_apply]
  rw [pdXX_eq_fderiv_fderiv hφ, pdYY_eq_fderiv_fderiv hφ]

/-- On an open set `Ω`, a function is harmonic in a neighborhood of `Ω` iff it is `C²` on `Ω`
with vanishing Laplacian throughout `Ω`. -/
theorem laplacian_eq_zero_iff_harmonicOnNhd {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} :
    (ContDiffOn ℝ 2 φ Ω ∧ ∀ p ∈ Ω, Δ φ p = 0) ↔ HarmonicOnNhd φ Ω := by
  constructor
  · rintro ⟨hφ, hΔ⟩ p hp
    refine ⟨hφ.contDiffAt (hΩ.mem_nhds hp), ?_⟩
    filter_upwards [hΩ.mem_nhds hp] with q hq
    exact hΔ q hq
  · intro h
    exact ⟨h.contDiffOn, fun p hp ↦ (h p hp).2.self_of_nhds⟩

end PlanarCoordinates

/-! ### Part 2: Dirichlet PDE, anisotropic energy, and Euler–Lagrange characterizations -/

section DirichletEnergyAndEulerLagrange

/-- A function `φ : EuclideanSpace ℝ (Fin 2) → ℝ` satisfies the Dirichlet-energy critical-point
equation with multiplier `Λ` on `Ω` when `φ` is `C²` on `Ω` and `Δ φ = Λ / 2` on `Ω`. -/
def SatisfiesDirichletPDE (Λ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (φ : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ContDiffOn ℝ 2 φ Ω ∧ ∀ p ∈ Ω, Δ φ p = Λ / 2

/-- Unfolding identity for `SatisfiesDirichletPDE`. -/
theorem satisfiesDirichletPDE_def (Λ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (φ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    SatisfiesDirichletPDE Λ Ω φ ↔ ContDiffOn ℝ 2 φ Ω ∧ ∀ p ∈ Ω, Δ φ p = Λ / 2 := Iff.rfl

/-- Characterization of `SatisfiesDirichletPDE`. -/
@[simp, grind =] theorem satisfiesDirichletPDE_iff (Λ : ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (φ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    SatisfiesDirichletPDE Λ Ω φ ↔ ContDiffOn ℝ 2 φ Ω ∧ ∀ p ∈ Ω, Δ φ p = Λ / 2 := Iff.rfl

/-- On an open set `Ω`, `SatisfiesDirichletPDE 0 Ω φ` is equivalent to `HarmonicOnNhd φ Ω`. -/
theorem satisfiesDirichletPDE_zero_iff_harmonicOnNhd {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsOpen Ω) {φ : EuclideanSpace ℝ (Fin 2) → ℝ} :
    SatisfiesDirichletPDE 0 Ω φ ↔ HarmonicOnNhd φ Ω := by
  rw [satisfiesDirichletPDE_iff, zero_div, laplacian_eq_zero_iff_harmonicOnNhd hΩ]

/-- Coordinate characterization of `SatisfiesDirichletPDE Λ Ω φ` on an open set `Ω`. -/
theorem satisfiesDirichletPDE_pt_iff {Λ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} :
    SatisfiesDirichletPDE Λ Ω φ ↔
      ContDiffOn ℝ 2 φ Ω ∧ ∀ x y, pt x y ∈ Ω → pdXX φ x y + pdYY φ x y = Λ / 2 := by
  rw [satisfiesDirichletPDE_iff]
  refine and_congr_right fun hφ ↦ ⟨fun h x y hxy ↦ ?_, fun h p hp ↦ ?_⟩
  · rw [← laplacian_pt_eq (hφ.contDiffAt (hΩ.mem_nhds hxy))]
    exact h (pt x y) hxy
  · have hpt : pt (p 0) (p 1) ∈ Ω := by simpa using hp
    have hΔ := h (p 0) (p 1) hpt
    rw [← laplacian_pt_eq (hφ.contDiffAt (hΩ.mem_nhds hpt))] at hΔ
    simpa using hΔ

/-- **Anisotropic energy integrand identity**: for the upward unit normal `ν` of the graph of `φ`
and graphical area element `dΣ = √(1 + ‖∇φ‖²)`, `(ν₃⁻¹ - ν₃) dΣ = ‖∇φ‖²`. -/
theorem anisotropicIntegrand_eq_norm_sq_gradient (φ : EuclideanSpace ℝ (Fin 2) → ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    ((TauCeti.graphUpwardNormal φ p (Fin.last 2))⁻¹ -
      TauCeti.graphUpwardNormal φ p (Fin.last 2)) * TauCeti.graphAreaElement φ p =
      ‖∇ φ p‖ ^ 2 := by
  have hv : TauCeti.graphAreaElement φ p ≠ 0 := TauCeti.graphAreaElement_ne_zero φ p
  rw [TauCeti.graphUpwardNormal_last, inv_inv, sub_mul, inv_mul_cancel₀ hv, ← sq,
    TauCeti.sq_graphAreaElement, add_sub_cancel_left]

/-- Integrating `(ν₃⁻¹ - ν₃) dΣ` over `Ω` equals the Dirichlet energy `∫ p in Ω, ‖∇ φ p‖ ^ 2`. -/
theorem setIntegral_anisotropicIntegrand_eq_dirichletEnergy
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (φ : EuclideanSpace ℝ (Fin 2) → ℝ) :
    ∫ p in Ω, ((TauCeti.graphUpwardNormal φ p (Fin.last 2))⁻¹ -
      TauCeti.graphUpwardNormal φ p (Fin.last 2)) * TauCeti.graphAreaElement φ p =
      ∫ p in Ω, ‖∇ φ p‖ ^ 2 := by
  simp_rw [anisotropicIntegrand_eq_norm_sq_gradient]

private theorem setIntegral_inner_gradient_eq_neg_setIntegral_laplacian_mul
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    {φ ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω) (hψ : ContDiff ℝ 2 ψ)
    (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Ω) :
    ∫ p in Ω, ⟪∇ φ p, ∇ ψ p⟫_ℝ = -∫ p in Ω, Δ φ p * ψ p := by
  obtain ⟨χ, hχ, -, hχ1, -, hχs⟩ := hψc.exists_contDiff_cutoff hΩ hψs
  let φ_ext : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ χ p • φ p
  have hφ_ext : ContDiff ℝ 2 φ_ext :=
    hφ.contDiff_smul_of_tsupport_subset hΩ ((hχ.of_le (by simp)).contDiffOn) hχs
  have hnear : ∀ p ∈ tsupport ψ, φ_ext =ᶠ[𝓝 p] φ := fun p hp ↦ by
    filter_upwards [isOpen_interior.mem_nhds (hχ1 hp)] with q hq
    have h1 : χ q = 1 := Set.mem_singleton_iff.mp (Set.mem_preimage.mp (interior_subset hq))
    simp [φ_ext, h1]
  have hgreen := TauCeti.integral_inner_gradient_eq_neg_integral_mul_laplacian (μ := volume)
    hφ_ext (hψ.of_le (by norm_num)) hψc
  have hL : ∫ p in Ω, ⟪∇ φ p, ∇ ψ p⟫_ℝ = ∫ p, ⟪∇ φ_ext p, ∇ ψ p⟫_ℝ := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ ?_]
    · refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
      by_cases hp : p ∈ tsupport ψ
      · have hfd : fderiv ℝ φ_ext p = fderiv ℝ φ p := (hnear p hp).fderiv_eq
        simp [gradient, hfd]
      · simp [TauCeti.gradient_of_notMem_tsupport hp]
    · have hp' : p ∉ tsupport ψ := fun h ↦ hp (hψs h)
      simp [TauCeti.gradient_of_notMem_tsupport hp']
  have hR : ∫ p in Ω, Δ φ p * ψ p = ∫ p, ψ p * Δ φ_ext p := by
    rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦ ?_]
    · refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
      by_cases hp : p ∈ tsupport ψ
      · dsimp only
        rw [(laplacian_congr_nhds (hnear p hp)).eq_of_nhds, mul_comm]
      · simp [image_eq_zero_of_notMem_tsupport hp]
    · have hp' : p ∉ tsupport ψ := fun h ↦ hp (hψs h)
      simp [image_eq_zero_of_notMem_tsupport hp']
  rw [hL, hR, hgreen]

private theorem variation_integrand_eq {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    {φ ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω) (hψ : ContDiff ℝ 2 ψ)
    (hψs : tsupport ψ ⊆ Ω) (Λ t : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    (‖∇ (fun q ↦ φ q + t * ψ q) p‖ ^ 2 + Λ * (φ p + t * ψ p)) -
        (‖∇ φ p‖ ^ 2 + Λ * φ p) =
      t * (2 * ⟪∇ φ p, ∇ ψ p⟫_ℝ + Λ * ψ p) + t ^ 2 * ‖∇ ψ p‖ ^ 2 := by
  by_cases hp : p ∈ Ω
  · have hφd : DifferentiableAt ℝ φ p :=
      (hφ.differentiableOn (by norm_num)).differentiableAt (hΩ.mem_nhds hp)
    have hψd : DifferentiableAt ℝ ψ p := (hψ.differentiable (by norm_num)) p
    have hsum : ∇ (fun q ↦ φ q + t * ψ q) p = ∇ φ p + t • ∇ ψ p := by
      have hsm : (fun q ↦ φ q + t * ψ q) = φ + t • ψ := rfl
      rw [hsm, TauCeti.gradient_add hφd (hψd.const_smul t), TauCeti.gradient_const_smul]
      simp
    rw [hsum, norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  · have hp' : p ∉ tsupport ψ := fun h ↦ hp (hψs h)
    have hψ0 : ψ =ᶠ[𝓝 p] 0 := notMem_tsupport_iff_eventuallyEq.mp hp'
    have hsum : (fun q ↦ φ q + t * ψ q) =ᶠ[𝓝 p] φ := by
      filter_upwards [hψ0] with q hq
      simp [hq]
    have hgrad : ∇ (fun q ↦ φ q + t * ψ q) p = ∇ φ p := by
      simp [gradient, hsum.fderiv_eq]
    rw [hgrad, image_eq_zero_of_notMem_tsupport hp', TauCeti.gradient_of_notMem_tsupport hp']
    simp

private theorem continuous_inner_gradient_of_tsupport_subset
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    {φ ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω) (hψ : ContDiff ℝ 2 ψ)
    (hψs : tsupport ψ ⊆ Ω) :
    Continuous fun p ↦ ⟪∇ φ p, ∇ ψ p⟫_ℝ := by
  have hgradφ : ContinuousOn (∇ φ) Ω :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.continuous.comp_continuousOn
      (hφ.continuousOn_fderiv_of_isOpen hΩ (by norm_num))
  have hgradψ : Continuous (∇ ψ) := hψ.continuous_gradient (by norm_num)
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  by_cases hp : p ∈ Ω
  · exact (hgradφ.inner hgradψ.continuousOn).continuousAt (hΩ.mem_nhds hp)
  · have hp' : p ∉ tsupport ψ := fun h ↦ hp (hψs h)
    have h0 : (fun q ↦ ⟪∇ φ q, ∇ ψ q⟫_ℝ) =ᶠ[𝓝 p] 0 := by
      filter_upwards [(isClosed_tsupport ψ).isOpen_compl.mem_nhds hp'] with q hq
      simp [TauCeti.gradient_of_notMem_tsupport hq]
    exact continuousAt_const.congr h0.symm

private theorem continuous_laplacian_mul_of_tsupport_subset
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    {φ ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω) (hψ : Continuous ψ)
    (hψs : tsupport ψ ⊆ Ω) :
    Continuous fun p ↦ -2 * Δ φ p * ψ p := by
  refine continuous_iff_continuousAt.mpr fun p ↦ ?_
  by_cases hp : p ∈ Ω
  · have hco : ContinuousOn (fun q ↦ -2 * Δ φ q * ψ q) Ω :=
      (continuousOn_const.mul (hφ.continuousOn_laplacian hΩ)).mul hψ.continuousOn
    exact hco.continuousAt (hΩ.mem_nhds hp)
  · have hp' : p ∉ tsupport ψ := fun h ↦ hp (hψs h)
    have h0 : (fun q ↦ -2 * Δ φ q * ψ q) =ᶠ[𝓝 p] 0 := by
      filter_upwards [notMem_tsupport_iff_eventuallyEq.mp hp'] with q hq
      simp [hq]
    exact continuousAt_const.congr h0.symm

private theorem integrableOn_first_variation_terms
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    {φ ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω) (hψ : ContDiff ℝ 2 ψ)
    (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Ω) (Λ : ℝ) :
    IntegrableOn (fun p ↦ 2 * ⟪∇ φ p, ∇ ψ p⟫_ℝ + Λ * ψ p) Ω ∧
      IntegrableOn (fun p ↦ ‖∇ ψ p‖ ^ 2) Ω := by
  have hlin_cont : Continuous fun p ↦ 2 * ⟪∇ φ p, ∇ ψ p⟫_ℝ + Λ * ψ p :=
    (continuous_const.mul (continuous_inner_gradient_of_tsupport_subset hΩ hφ hψ hψs)).add
      (continuous_const.mul hψ.continuous)
  have hlin_supp : HasCompactSupport fun p ↦ 2 * ⟪∇ φ p, ∇ ψ p⟫_ℝ + Λ * ψ p :=
    hψc.mono' fun p hp ↦ by_contra fun h ↦
      hp (by simp [image_eq_zero_of_notMem_tsupport h, TauCeti.gradient_of_notMem_tsupport h])
  have hquad_cont : Continuous fun p ↦ ‖∇ ψ p‖ ^ 2 :=
    (hψ.continuous_gradient (by norm_num)).norm.pow 2
  have hquad_supp : HasCompactSupport fun p ↦ ‖∇ ψ p‖ ^ 2 :=
    hψc.mono' fun p hp ↦ by_contra fun h ↦ hp (by simp [TauCeti.gradient_of_notMem_tsupport h])
  exact ⟨(hlin_cont.integrable_of_hasCompactSupport hlin_supp).integrableOn,
    (hquad_cont.integrable_of_hasCompactSupport hquad_supp).integrableOn⟩

/-- **First variation of the energy difference**: for any open set `Ω`, `φ` of class `C²` on `Ω`,
and any compactly supported `C²` variation `ψ` with `tsupport ψ ⊆ Ω`, the first variation of
`E[φ + tψ] - E[φ]` at `t = 0` equals `∫ p in Ω, (-2 * Δ φ p + Λ) * ψ p`. -/
theorem hasDerivAt_dirichletEnergyDiff {Λ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsOpen Ω) {φ ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω)
    (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Ω) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ p in Ω, ((‖∇ (fun q ↦ φ q + t * ψ q) p‖ ^ 2 + Λ * (φ p + t * ψ p)) -
        (‖∇ φ p‖ ^ 2 + Λ * φ p)))
      (∫ p in Ω, (-2 * Δ φ p + Λ) * ψ p) 0 := by
  obtain ⟨hlin, hquad⟩ := integrableOn_first_variation_terms hΩ hφ hψ hψc hψs Λ
  have hfun : (fun t : ℝ ↦
      ∫ p in Ω, ((‖∇ (fun q ↦ φ q + t * ψ q) p‖ ^ 2 + Λ * (φ p + t * ψ p)) -
        (‖∇ φ p‖ ^ 2 + Λ * φ p))) =
      fun t : ℝ ↦ t * (∫ p in Ω, 2 * ⟪∇ φ p, ∇ ψ p⟫_ℝ + Λ * ψ p) +
        t ^ 2 * (∫ p in Ω, ‖∇ ψ p‖ ^ 2) := by
    funext t
    have hpt : (fun p ↦ (‖∇ (fun q ↦ φ q + t * ψ q) p‖ ^ 2 + Λ * (φ p + t * ψ p)) -
        (‖∇ φ p‖ ^ 2 + Λ * φ p)) =
        fun p ↦ t * (2 * ⟪∇ φ p, ∇ ψ p⟫_ℝ + Λ * ψ p) + t ^ 2 * ‖∇ ψ p‖ ^ 2 := by
      funext p
      exact variation_integrand_eq hΩ hφ hψ hψs Λ t p
    rw [hpt, integral_add (hlin.const_mul t) (hquad.const_mul (t ^ 2)), integral_const_mul,
      integral_const_mul]
  have hderiv_val : (∫ p in Ω, 2 * ⟪∇ φ p, ∇ ψ p⟫_ℝ + Λ * ψ p) =
      ∫ p in Ω, (-2 * Δ φ p + Λ) * ψ p := by
    have h1_supp : HasCompactSupport fun p ↦ 2 * ⟪∇ φ p, ∇ ψ p⟫_ℝ :=
      hψc.mono' fun p hp ↦ by_contra fun h ↦ hp (by simp [TauCeti.gradient_of_notMem_tsupport h])
    have h1 : IntegrableOn (fun p ↦ 2 * ⟪∇ φ p, ∇ ψ p⟫_ℝ) Ω :=
      ((continuous_const.mul (continuous_inner_gradient_of_tsupport_subset hΩ hφ hψ hψs))
        |>.integrable_of_hasCompactSupport h1_supp).integrableOn
    have h2 : IntegrableOn (fun p ↦ Λ * ψ p) Ω :=
      ((continuous_const.mul hψ.continuous).integrable_of_hasCompactSupport
        hψc.mul_left).integrableOn
    have h3 : IntegrableOn (fun p ↦ -2 * Δ φ p * ψ p) Ω :=
      ((continuous_laplacian_mul_of_tsupport_subset hΩ hφ hψ.continuous
        hψs).integrable_of_hasCompactSupport hψc.mul_left).integrableOn
    have heq1 : ∫ p in Ω, (-2 * Δ φ p + Λ) * ψ p =
        (∫ p in Ω, -2 * Δ φ p * ψ p) + ∫ p in Ω, Λ * ψ p := by
      simp_rw [add_mul]
      exact integral_add h3 h2
    have heq2 : ∫ p in Ω, 2 * ⟪∇ φ p, ∇ ψ p⟫_ℝ + Λ * ψ p =
        2 * (∫ p in Ω, ⟪∇ φ p, ∇ ψ p⟫_ℝ) + ∫ p in Ω, Λ * ψ p := by
      rw [integral_add h1 h2, integral_const_mul]
    rw [heq1, heq2, setIntegral_inner_gradient_eq_neg_setIntegral_laplacian_mul hΩ hφ hψ hψc hψs]
    have heq3 : ∫ p in Ω, -2 * Δ φ p * ψ p = -2 * ∫ p in Ω, Δ φ p * ψ p := by
      simp_rw [mul_assoc]
      exact integral_const_mul (-2) _
    rw [heq3]
    ring
  rw [hfun, ← hderiv_val]
  have hd : HasDerivAt (fun t : ℝ ↦
      t * (∫ p in Ω, 2 * ⟪∇ φ p, ∇ ψ p⟫_ℝ + Λ * ψ p) + t ^ 2 * (∫ p in Ω, ‖∇ ψ p‖ ^ 2))
      (1 * (∫ p in Ω, 2 * ⟪∇ φ p, ∇ ψ p⟫_ℝ + Λ * ψ p) +
        (2 * 0) * (∫ p in Ω, ‖∇ ψ p‖ ^ 2)) 0 :=
    ((hasDerivAt_id 0).mul_const _).add (((hasDerivAt_pow 2 0).congr_deriv (by ring)).mul_const _)
  simpa using hd

/-- **First variation of `E[φ]`**: when `p ↦ ‖∇ φ p‖ ^ 2 + Λ * φ p` is integrable on `Ω`,
`t ↦ ∫ p in Ω, ‖∇ (φ + tψ) p‖ ^ 2 + Λ * (φ p + tψ p)` has derivative
`∫ p in Ω, (-2 * Δ φ p + Λ) * ψ p` at `t = 0`. -/
theorem hasDerivAt_dirichletFunctional {Λ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsOpen Ω) {φ ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω)
    (hInt : IntegrableOn (fun p ↦ ‖∇ φ p‖ ^ 2 + Λ * φ p) Ω)
    (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Ω) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ p in Ω, ‖∇ (fun q ↦ φ q + t * ψ q) p‖ ^ 2 + Λ * (φ p + t * ψ p))
      (∫ p in Ω, (-2 * Δ φ p + Λ) * ψ p) 0 := by
  obtain ⟨hlin, hquad⟩ := integrableOn_first_variation_terms hΩ hφ hψ hψc hψs Λ
  have hshift : (fun t : ℝ ↦
      ∫ p in Ω, ‖∇ (fun q ↦ φ q + t * ψ q) p‖ ^ 2 + Λ * (φ p + t * ψ p)) =
      fun t : ℝ ↦ (∫ p in Ω, ‖∇ φ p‖ ^ 2 + Λ * φ p) +
        ∫ p in Ω, ((‖∇ (fun q ↦ φ q + t * ψ q) p‖ ^ 2 + Λ * (φ p + t * ψ p)) -
          (‖∇ φ p‖ ^ 2 + Λ * φ p)) := by
    funext t
    have hdiffInt : IntegrableOn (fun p ↦
        (‖∇ (fun q ↦ φ q + t * ψ q) p‖ ^ 2 + Λ * (φ p + t * ψ p)) -
          (‖∇ φ p‖ ^ 2 + Λ * φ p)) Ω := by
      have hpt : (fun p ↦ (‖∇ (fun q ↦ φ q + t * ψ q) p‖ ^ 2 + Λ * (φ p + t * ψ p)) -
          (‖∇ φ p‖ ^ 2 + Λ * φ p)) =
          fun p ↦ t * (2 * ⟪∇ φ p, ∇ ψ p⟫_ℝ + Λ * ψ p) + t ^ 2 * ‖∇ ψ p‖ ^ 2 := by
        funext p
        exact variation_integrand_eq hΩ hφ hψ hψs Λ t p
      rw [hpt]
      exact (hlin.const_mul t).add (hquad.const_mul (t ^ 2))
    rw [← integral_add hInt hdiffInt]
    refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
    ring
  rw [hshift]
  exact (hasDerivAt_dirichletEnergyDiff hΩ hφ hψ hψc hψs).const_add _

/-- **First variation of the Dirichlet energy** (`Λ = 0` case): when `‖∇ φ‖²` is integrable on
`Ω`, `t ↦ ∫ p in Ω, ‖∇ (φ + tψ) p‖ ^ 2` has derivative `∫ p in Ω, (-2 * Δ φ p) * ψ p` at `t = 0`. -/
theorem hasDerivAt_dirichletEnergy {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    {φ ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω)
    (hInt : IntegrableOn (fun p ↦ ‖∇ φ p‖ ^ 2) Ω)
    (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) (hψs : tsupport ψ ⊆ Ω) :
    HasDerivAt (fun t : ℝ ↦ ∫ p in Ω, ‖∇ (fun q ↦ φ q + t * ψ q) p‖ ^ 2)
      (∫ p in Ω, (-2 * Δ φ p) * ψ p) 0 := by
  simpa using hasDerivAt_dirichletFunctional (Λ := 0) hΩ hφ (by simpa using hInt) hψ hψc hψs

private theorem satisfiesDirichletPDE_of_forall_integral_eq_zero
    {Λ : ℝ} {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω)
    {φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : ContDiffOn ℝ 2 φ Ω)
    (h : ∀ ψ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
      ∫ p in Ω, (-2 * Δ φ p + Λ) * ψ p = 0) :
    SatisfiesDirichletPDE Λ Ω φ := by
  refine ⟨hφ, fun p hp ↦ ?_⟩
  have hcont : ContinuousOn (fun q ↦ -2 * Δ φ q + Λ) Ω :=
    (continuousOn_const.mul (hφ.continuousOn_laplacian hΩ)).add continuousOn_const
  have hloc : LocallyIntegrableOn (fun q ↦ -2 * Δ φ q + Λ) Ω volume :=
    hcont.locallyIntegrableOn hΩ.measurableSet
  have hae := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc fun g hg hgc hgs ↦ by
    have hg0 := h g hg hgc hgs
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ω) fun q hq ↦ ?_]
    · simpa [mul_comm] using hg0
    · simp [image_eq_zero_of_notMem_tsupport fun hmem ↦ hq (hgs hmem)]
  have hae_res : (fun q ↦ -2 * Δ φ q + Λ) =ᵐ[volume.restrict Ω] 0 := by
    rw [Filter.EventuallyEq, ae_restrict_iff' hΩ.measurableSet]
    exact hae
  have heq : EqOn (fun q ↦ -2 * Δ φ q + Λ) 0 Ω :=
    Measure.eqOn_open_of_ae_eq hae_res hΩ hcont continuousOn_const
  have h0 : -2 * Δ φ p + Λ = 0 := heq hp
  linarith

/-- **Euler–Lagrange characterization (energy-difference form)**: for `C²` `φ` on open `Ω`,
`SatisfiesDirichletPDE Λ Ω φ` holds iff `φ` is critical for the energy difference under all
compactly supported `C²` variations in `Ω`. -/
theorem satisfiesDirichletPDE_iff_forall_critical_diff {Λ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiffOn ℝ 2 φ Ω) :
    SatisfiesDirichletPDE Λ Ω φ ↔
      ∀ ψ : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContDiff ℝ 2 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
        deriv (fun t : ℝ ↦ ∫ p in Ω, ((‖∇ (fun q ↦ φ q + t * ψ q) p‖ ^ 2 + Λ * (φ p + t * ψ p)) -
          (‖∇ φ p‖ ^ 2 + Λ * φ p))) 0 = 0 := by
  constructor
  · intro hPDE ψ hψ hψc hψs
    rw [(hasDerivAt_dirichletEnergyDiff hΩ hφ hψ hψc hψs).deriv]
    refine setIntegral_eq_zero_of_forall_eq_zero fun p hp ↦ ?_
    rw [hPDE.2 p hp]
    ring
  · intro hcrit
    refine satisfiesDirichletPDE_of_forall_integral_eq_zero hΩ hφ fun ψ hψ hψc hψs ↦ ?_
    have hψ2 : ContDiff ℝ 2 ψ := hψ.of_le (by simp)
    rw [← (hasDerivAt_dirichletEnergyDiff hΩ hφ hψ2 hψc hψs).deriv]
    exact hcrit ψ hψ2 hψc hψs

/-- **Euler–Lagrange characterization for `E[φ]`**: when `‖∇ φ‖² + Λ φ` is integrable on `Ω`,
`SatisfiesDirichletPDE Λ Ω φ` holds iff `φ` is critical for `E[φ]` under all compactly supported
`C²` variations in `Ω`. -/
theorem satisfiesDirichletPDE_iff_forall_critical {Λ : ℝ}
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiffOn ℝ 2 φ Ω) (hInt : IntegrableOn (fun p ↦ ‖∇ φ p‖ ^ 2 + Λ * φ p) Ω) :
    SatisfiesDirichletPDE Λ Ω φ ↔
      ∀ ψ : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContDiff ℝ 2 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω →
        deriv (fun t : ℝ ↦ ∫ p in Ω, ‖∇ (fun q ↦ φ q + t * ψ q) p‖ ^ 2 + Λ * (φ p + t * ψ p))
          0 = 0 := by
  refine (satisfiesDirichletPDE_iff_forall_critical_diff hΩ hφ).trans ?_
  refine forall₄_congr fun ψ hψ hψc hψs ↦ ?_
  rw [(hasDerivAt_dirichletEnergyDiff hΩ hφ hψ hψc hψs).deriv,
    (hasDerivAt_dirichletFunctional hΩ hφ hInt hψ hψc hψs).deriv]

private theorem exists_contDiff_unit_integral_on_open
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) (hne : Ω.Nonempty) :
    ∃ ρ : EuclideanSpace ℝ (Fin 2) → ℝ,
      ContDiff ℝ ∞ ρ ∧ HasCompactSupport ρ ∧ tsupport ρ ⊆ Ω ∧ ∫ p in Ω, ρ p = 1 := by
  obtain ⟨p₀, hp₀⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ p₀ hp₀
  let β : ContDiffBump p₀ := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hts : tsupport (β.normed volume) ⊆ Ω := by
    rw [β.tsupport_normed_eq]
    exact (Metric.closedBall_subset_ball (by change r / 2 < r; linarith)).trans hball
  refine ⟨β.normed volume, β.contDiff_normed, β.hasCompactSupport_normed, hts, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero fun p hp ↦
    image_eq_zero_of_notMem_tsupport fun hmem ↦ hp (hts hmem)]
  exact β.integral_normed

/-- **Volume-preserving Euler–Lagrange characterization (difference form)**: `φ` satisfies
`Δ φ = Λ / 2` on `Ω` for some Lagrange multiplier `Λ : ℝ` iff `φ` is critical for the Dirichlet
energy difference under all compactly supported volume-preserving variations
(`∫ p in Ω, ψ p = 0`). -/
theorem exists_satisfiesDirichletPDE_iff_forall_volumePreserving_critical_diff
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiffOn ℝ 2 φ Ω) :
    (∃ Λ : ℝ, SatisfiesDirichletPDE Λ Ω φ) ↔
      ∀ ψ : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContDiff ℝ 2 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω → (∫ p in Ω, ψ p = 0) →
        deriv (fun t : ℝ ↦ ∫ p in Ω, (‖∇ (fun q ↦ φ q + t * ψ q) p‖ ^ 2 - ‖∇ φ p‖ ^ 2))
          0 = 0 := by
  constructor
  · rintro ⟨Λ, hPDE⟩ ψ hψ hψc hψs hvol
    have hd := hasDerivAt_dirichletEnergyDiff (Λ := 0) hΩ hφ hψ hψc hψs
    simp only [zero_mul, add_zero] at hd
    rw [hd.deriv]
    have hpt : (fun p ↦ (-2 * Δ φ p) * ψ p) =ᵐ[volume.restrict Ω] fun p ↦ (-Λ) * ψ p := by
      refine ae_restrict_of_forall_mem hΩ.measurableSet fun p hp ↦ ?_
      dsimp only
      rw [hPDE.2 p hp]
      ring
    rw [integral_congr_ae hpt, integral_const_mul, hvol, mul_zero]
  · intro hcrit
    rcases Ω.eq_empty_or_nonempty with rfl | hne
    · exact ⟨0, hφ, fun _ hp ↦ hp.elim⟩
    obtain ⟨ρ, hρ, hρc, hρs, hρint⟩ := exists_contDiff_unit_integral_on_open hΩ hne
    let Λ : ℝ := 2 * ∫ p in Ω, Δ φ p * ρ p
    refine ⟨Λ, satisfiesDirichletPDE_of_forall_integral_eq_zero hΩ hφ fun g hg hgc hgs ↦ ?_⟩
    set c : ℝ := ∫ p in Ω, g p
    let ψ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ g p - c * ρ p
    have hψ : ContDiff ℝ ∞ ψ := hg.sub (contDiff_const.mul hρ)
    have hψc : HasCompactSupport ψ := hgc.sub (hρc.mul_left)
    have hψs : tsupport ψ ⊆ Ω := (tsupport_sub _ _).trans (union_subset hgs
      (tsupport_mul_subset_right.trans hρs))
    have hg_int : IntegrableOn g Ω :=
      (hg.continuous.integrable_of_hasCompactSupport hgc).integrableOn
    have hρ_int : IntegrableOn ρ Ω :=
      (hρ.continuous.integrable_of_hasCompactSupport hρc).integrableOn
    have hvol : ∫ p in Ω, ψ p = 0 := by
      simp only [ψ]
      rw [integral_sub hg_int (hρ_int.const_mul c), integral_const_mul, hρint, mul_one, sub_self]
    have hd := hasDerivAt_dirichletEnergyDiff (Λ := 0) hΩ hφ (hψ.of_le (by simp)) hψc hψs
    simp only [zero_mul, add_zero] at hd
    have h0 := hcrit ψ (hψ.of_le (by simp)) hψc hψs hvol
    rw [hd.deriv] at h0
    have hΔg_int : IntegrableOn (fun p ↦ (-2 * Δ φ p) * g p) Ω :=
      ((continuous_laplacian_mul_of_tsupport_subset hΩ hφ hg.continuous hgs)
        |>.integrable_of_hasCompactSupport hgc.mul_left).integrableOn
    have hΔρ_int : IntegrableOn (fun p ↦ (-2 * Δ φ p) * (c * ρ p)) Ω := by
      have hts : tsupport (fun p ↦ c * ρ p) ⊆ Ω := tsupport_mul_subset_right.trans hρs
      exact ((continuous_laplacian_mul_of_tsupport_subset hΩ hφ (continuous_const.mul hρ.continuous)
        hts).integrable_of_hasCompactSupport (hρc.mul_left).mul_left).integrableOn
    have hsplit : (∫ p in Ω, (-2 * Δ φ p) * ψ p) =
        (∫ p in Ω, (-2 * Δ φ p) * g p) - c * ∫ p in Ω, (-2 * Δ φ p) * ρ p := by
      have hpt : (fun p ↦ (-2 * Δ φ p) * ψ p) =
          fun p ↦ (-2 * Δ φ p) * g p - (-2 * Δ φ p) * (c * ρ p) := by
        funext p
        simp [ψ, mul_sub]
      rw [hpt, integral_sub hΔg_int hΔρ_int]
      congr 1
      have hpull : (fun p ↦ (-2 * Δ φ p) * (c * ρ p)) = fun p ↦ c * ((-2 * Δ φ p) * ρ p) := by
        funext p
        ring
      rw [hpull, integral_const_mul]
    have hΛ_eq : ∫ p in Ω, (-2 * Δ φ p) * ρ p = -Λ := by
      have hpull : (fun p ↦ (-2 * Δ φ p) * ρ p) = fun p ↦ -2 * (Δ φ p * ρ p) := by
        funext p
        ring
      rw [hpull, integral_const_mul]
      simp [Λ]
    rw [hsplit, hΛ_eq] at h0
    have heq_main : (∫ p in Ω, (-2 * Δ φ p + Λ) * g p) =
        (∫ p in Ω, (-2 * Δ φ p) * g p) + c * Λ := by
      have hpt : (fun p ↦ (-2 * Δ φ p + Λ) * g p) =
          fun p ↦ (-2 * Δ φ p) * g p + Λ * g p := by
        funext p
        ring
      rw [hpt, integral_add hΔg_int (hg_int.const_mul Λ), integral_const_mul]
      simp [c, mul_comm]
    rw [heq_main]
    linarith

/-- **Volume-preserving Euler–Lagrange characterization for `E_dir`**: when `‖∇ φ‖²` is
integrable on `Ω`, `φ` satisfies `Δ φ = Λ / 2` on `Ω` for some Lagrange multiplier `Λ : ℝ` iff
`φ` is critical for the Dirichlet energy under all compactly supported volume-preserving
variations (`∫ p in Ω, ψ p = 0`). -/
theorem exists_satisfiesDirichletPDE_iff_forall_volumePreserving_critical
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiffOn ℝ 2 φ Ω) (hInt : IntegrableOn (fun p ↦ ‖∇ φ p‖ ^ 2) Ω) :
    (∃ Λ : ℝ, SatisfiesDirichletPDE Λ Ω φ) ↔
      ∀ ψ : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContDiff ℝ 2 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω → (∫ p in Ω, ψ p = 0) →
        deriv (fun t : ℝ ↦ ∫ p in Ω, ‖∇ (fun q ↦ φ q + t * ψ q) p‖ ^ 2) 0 = 0 := by
  refine (exists_satisfiesDirichletPDE_iff_forall_volumePreserving_critical_diff hΩ hφ).trans ?_
  refine forall₅_congr fun ψ hψ hψc hψs _ ↦ ?_
  have hd := hasDerivAt_dirichletEnergyDiff (Λ := 0) hΩ hφ hψ hψc hψs
  simp only [zero_mul, add_zero] at hd
  rw [hd.deriv, (hasDerivAt_dirichletEnergy hΩ hφ hInt hψ hψc hψs).deriv]

/-- **Volume-preserving Euler–Lagrange characterization for the anisotropic graphical energy**:
when `‖∇ φ‖²` is integrable on `Ω`, `φ` satisfies `Δ φ = Λ / 2` on `Ω` for some Lagrange
multiplier `Λ : ℝ` iff `φ` is critical for `∫_Ω (ν₃⁻¹ - ν₃) dΣ` under all compactly supported
volume-preserving variations (`∫ p in Ω, ψ p = 0`). -/
theorem exists_satisfiesDirichletPDE_iff_forall_anisotropic_critical
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} (hΩ : IsOpen Ω) {φ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hφ : ContDiffOn ℝ 2 φ Ω) (hInt : IntegrableOn (fun p ↦ ‖∇ φ p‖ ^ 2) Ω) :
    (∃ Λ : ℝ, SatisfiesDirichletPDE Λ Ω φ) ↔
      ∀ ψ : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContDiff ℝ 2 ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω → (∫ p in Ω, ψ p = 0) →
        deriv (fun t : ℝ ↦ ∫ p in Ω,
          ((TauCeti.graphUpwardNormal (fun q ↦ φ q + t * ψ q) p (Fin.last 2))⁻¹ -
            TauCeti.graphUpwardNormal (fun q ↦ φ q + t * ψ q) p (Fin.last 2)) *
            TauCeti.graphAreaElement (fun q ↦ φ q + t * ψ q) p) 0 = 0 := by
  simp_rw [anisotropicIntegrand_eq_norm_sq_gradient]
  exact exists_satisfiesDirichletPDE_iff_forall_volumePreserving_critical hΩ hφ hInt

/-- Volume preservation of the graph `z = φ + tψ` under integrable `φ` is equivalent to
`∫ p in Ω, ψ p = 0`. -/
theorem integral_add_smul_eq_iff {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {φ ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hφ : IntegrableOn φ Ω)
    (hψ : ContDiff ℝ 2 ψ) (hψc : HasCompactSupport ψ) :
    (∀ t : ℝ, ∫ p in Ω, (φ p + t * ψ p) = ∫ p in Ω, φ p) ↔ ∫ p in Ω, ψ p = 0 := by
  have hψi : IntegrableOn ψ Ω := (hψ.continuous.integrable_of_hasCompactSupport hψc).integrableOn
  constructor
  · intro h
    have h1 := h 1
    rw [integral_add hφ (hψi.const_mul 1), integral_const_mul, one_mul] at h1
    linarith
  · intro h0 t
    rw [integral_add hφ (hψi.const_mul t), integral_const_mul, h0, mul_zero, add_zero]

end DirichletEnergyAndEulerLagrange

/-! ### Part 3: Separable regular surfaces and local graph representation -/

section SeparableSurfaces

/-- Three smooth functions `f, g, h : ℝ → ℝ` defined on nonempty open intervals `I, J, K ⊆ ℝ`. -/
def IsSeparableFunctions (f g h : ℝ → ℝ) (I J K : Set ℝ) : Prop :=
  IsOpen I ∧ I.OrdConnected ∧ I.Nonempty ∧
  IsOpen J ∧ J.OrdConnected ∧ J.Nonempty ∧
  IsOpen K ∧ K.OrdConnected ∧ K.Nonempty ∧
  ContDiffOn ℝ ∞ f I ∧ ContDiffOn ℝ ∞ g J ∧ ContDiffOn ℝ ∞ h K

/-- Unfolding identity for `IsSeparableFunctions`. -/
theorem isSeparableFunctions_def (f g h : ℝ → ℝ) (I J K : Set ℝ) :
    IsSeparableFunctions f g h I J K ↔
      IsOpen I ∧ I.OrdConnected ∧ I.Nonempty ∧
      IsOpen J ∧ J.OrdConnected ∧ J.Nonempty ∧
      IsOpen K ∧ K.OrdConnected ∧ K.Nonempty ∧
      ContDiffOn ℝ ∞ f I ∧ ContDiffOn ℝ ∞ g J ∧ ContDiffOn ℝ ∞ h K := Iff.rfl

/-- Characterization of `IsSeparableFunctions`. -/
@[simp, grind =] theorem isSeparableFunctions_iff (f g h : ℝ → ℝ) (I J K : Set ℝ) :
    IsSeparableFunctions f g h I J K ↔
      IsOpen I ∧ I.OrdConnected ∧ I.Nonempty ∧
      IsOpen J ∧ J.OrdConnected ∧ J.Nonempty ∧
      IsOpen K ∧ K.OrdConnected ∧ K.Nonempty ∧
      ContDiffOn ℝ ∞ f I ∧ ContDiffOn ℝ ∞ g J ∧ ContDiffOn ℝ ∞ h K := Iff.rfl

/-- The separable surface `{(x, y, z) ∈ I × J × K : f(x) + g(y) + h(z) = 0}` in `ℝ³`. -/
def separableSurface (f g h : ℝ → ℝ) (I J K : Set ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ∈ I ∧ p.2.1 ∈ J ∧ p.2.2 ∈ K ∧ f p.1 + g p.2.1 + h p.2.2 = 0}

/-- Unfolding identity for `separableSurface`. -/
theorem separableSurface_def (f g h : ℝ → ℝ) (I J K : Set ℝ) :
    separableSurface f g h I J K =
      {p | p.1 ∈ I ∧ p.2.1 ∈ J ∧ p.2.2 ∈ K ∧ f p.1 + g p.2.1 + h p.2.2 = 0} := by rfl

/-- Membership characterization for `separableSurface`. -/
@[simp, grind =] theorem mem_separableSurface_iff (f g h : ℝ → ℝ) (I J K : Set ℝ)
    (x y z : ℝ) :
    (x, y, z) ∈ separableSurface f g h I J K ↔
      x ∈ I ∧ y ∈ J ∧ z ∈ K ∧ f x + g y + h z = 0 := Iff.rfl

/-- Regularity of a separable surface: the gradient `(f'(x), g'(y), h'(z))` is nonvanishing at
every point of the zero locus in `I × J × K`. -/
def IsRegularSeparable (f g h : ℝ → ℝ) (I J K : Set ℝ) : Prop :=
  ∀ x ∈ I, ∀ y ∈ J, ∀ z ∈ K, f x + g y + h z = 0 →
    deriv f x ^ 2 + deriv g y ^ 2 + deriv h z ^ 2 ≠ 0

/-- Unfolding identity for `IsRegularSeparable`. -/
theorem isRegularSeparable_def (f g h : ℝ → ℝ) (I J K : Set ℝ) :
    IsRegularSeparable f g h I J K ↔
      ∀ x ∈ I, ∀ y ∈ J, ∀ z ∈ K, f x + g y + h z = 0 →
        deriv f x ^ 2 + deriv g y ^ 2 + deriv h z ^ 2 ≠ 0 := Iff.rfl

/-- Characterization of `IsRegularSeparable`. -/
@[simp, grind =] theorem isRegularSeparable_iff (f g h : ℝ → ℝ) (I J K : Set ℝ) :
    IsRegularSeparable f g h I J K ↔
      ∀ x ∈ I, ∀ y ∈ J, ∀ z ∈ K, f x + g y + h z = 0 →
        deriv f x ^ 2 + deriv g y ^ 2 + deriv h z ^ 2 ≠ 0 := Iff.rfl

/-- Unit normal vector `(f'(x), g'(y), h'(z)) / √(f'(x)² + g'(y)² + h'(z)²)` of a separable
surface in `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def separableUnitNormal (f g h : ℝ → ℝ) (x y z : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  let s := √(deriv f x ^ 2 + deriv g y ^ 2 + deriv h z ^ 2)
  WithLp.toLp 2 ![deriv f x / s, deriv g y / s, deriv h z / s]

/-- Unfolding identity for `separableUnitNormal`. -/
theorem separableUnitNormal_def (f g h : ℝ → ℝ) (x y z : ℝ) :
    separableUnitNormal f g h x y z =
      let s := √(deriv f x ^ 2 + deriv g y ^ 2 + deriv h z ^ 2)
      WithLp.toLp 2 ![deriv f x / s, deriv g y / s, deriv h z / s] := by rfl

/-- First component of `separableUnitNormal`. -/
@[simp, grind =] theorem separableUnitNormal_zero (f g h : ℝ → ℝ) (x y z : ℝ) :
    separableUnitNormal f g h x y z 0 =
      deriv f x / √(deriv f x ^ 2 + deriv g y ^ 2 + deriv h z ^ 2) := by
  simp [separableUnitNormal]

/-- Second component of `separableUnitNormal`. -/
@[simp, grind =] theorem separableUnitNormal_one (f g h : ℝ → ℝ) (x y z : ℝ) :
    separableUnitNormal f g h x y z 1 =
      deriv g y / √(deriv f x ^ 2 + deriv g y ^ 2 + deriv h z ^ 2) := by
  simp [separableUnitNormal]

/-- Third component of `separableUnitNormal`. -/
@[simp, grind =] theorem separableUnitNormal_two (f g h : ℝ → ℝ) (x y z : ℝ) :
    separableUnitNormal f g h x y z 2 =
      deriv h z / √(deriv f x ^ 2 + deriv g y ^ 2 + deriv h z ^ 2) := by
  simp [separableUnitNormal]

/-- At any regular point, `separableUnitNormal f g h x y z` has Euclidean norm `1`. -/
theorem norm_separableUnitNormal_eq_one {f g h : ℝ → ℝ} {x y z : ℝ}
    (hreg : deriv f x ^ 2 + deriv g y ^ 2 + deriv h z ^ 2 ≠ 0) :
    ‖separableUnitNormal f g h x y z‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  have hpos : 0 < deriv f x ^ 2 + deriv g y ^ 2 + deriv h z ^ 2 :=
    lt_of_le_of_ne (by positivity) hreg.symm
  rw [one_pow, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
  simp only [separableUnitNormal_zero, separableUnitNormal_one, separableUnitNormal_two, div_pow]
  rw [← add_div, ← add_div, Real.sq_sqrt hpos.le, div_self hpos.ne']

/-- **Local graph theorem for separable surfaces**: near any point `(x₀, y₀, z₀)` of a separable
surface where `h'(z₀) ≠ 0`, the surface is locally the smooth graph `z = φ(x, y)` over a
product of open intervals `I₀ × J₀`. -/
theorem exists_localGraph_of_deriv_h_ne_zero {f g h : ℝ → ℝ} {I J K : Set ℝ}
    (hsep : IsSeparableFunctions f g h I J K) {x₀ y₀ z₀ : ℝ}
    (hmem : (x₀, y₀, z₀) ∈ separableSurface f g h I J K) (hh' : deriv h z₀ ≠ 0) :
    ∃ (I₀ J₀ : Set ℝ) (φ : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsOpen I₀ ∧ I₀.OrdConnected ∧ x₀ ∈ I₀ ∧ I₀ ⊆ I ∧
      IsOpen J₀ ∧ J₀.OrdConnected ∧ y₀ ∈ J₀ ∧ J₀ ⊆ J ∧
      ContDiffOn ℝ ∞ φ {p | p 0 ∈ I₀ ∧ p 1 ∈ J₀} ∧
      φ (pt x₀ y₀) = z₀ ∧
      ∀ x ∈ I₀, ∀ y ∈ J₀, φ (pt x y) ∈ K ∧ f x + g y + h (φ (pt x y)) = 0 := by
  rcases hsep with ⟨hI, _, _, hJ, _, _, hK, _, _, hf, hg, hh⟩
  rw [mem_separableSurface_iff] at hmem
  rcases hmem with ⟨hx₀, hy₀, hz₀, hsum₀⟩
  let D : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 ∈ I ∧ p 1 ∈ J}
  have hD : IsOpen D :=
    (hI.preimage (EuclideanSpace.proj 0).continuous).inter
      (hJ.preimage (EuclideanSpace.proj 1).continuous)
  let s : Set (EuclideanSpace ℝ (Fin 2) × ℝ) := D ×ˢ K
  have hs : IsOpen s := hD.prod hK
  let u : EuclideanSpace ℝ (Fin 2) × ℝ := (pt x₀ y₀, z₀)
  have hu : u ∈ s := ⟨⟨by simp [u, hx₀], by simp [u, hy₀]⟩, hz₀⟩
  let G : EuclideanSpace ℝ (Fin 2) × ℝ → ℝ := fun q ↦ f (q.1 0) + g (q.1 1) + h q.2
  have hG : ContDiffOn ℝ ∞ G s := by
    have hp0 : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ q.1 0) s :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_fst).contDiffOn
    have hp1 : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ q.1 1) s :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_fst).contDiffOn
    have hfs : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ f (q.1 0)) s :=
      hf.comp hp0 fun q hq ↦ hq.1.1
    have hgs : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ g (q.1 1)) s :=
      hg.comp hp1 fun q hq ↦ hq.1.2
    have hhs : ContDiffOn ℝ ∞ (fun q : EuclideanSpace ℝ (Fin 2) × ℝ ↦ h q.2) s :=
      hh.comp contDiffOn_snd fun _ hq ↦ hq.2
    exact (hfs.add hgs).add hhs
  have hG_at : ContDiffAt ℝ ∞ G u := hG.contDiffAt (hs.mem_nhds hu)
  have hGd : HasFDerivAt G (fderiv ℝ G u) u :=
    (hG_at.differentiableAt (by simp)).hasFDerivAt
  have hhd : HasDerivAt h (deriv h z₀) z₀ :=
    ((hh.differentiableOn (by simp)).differentiableAt (hK.mem_nhds hz₀)).hasDerivAt
  have hcomp : fderiv ℝ G u ∘L ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 2)) ℝ =
      ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv h z₀) := by
    have hslice : HasDerivAt (fun z ↦ G (u.1, z)) (deriv h z₀) z₀ := by
      simpa [G] using hhd.const_add (f (u.1 0) + g (u.1 1))
    have hslice' : HasDerivAt (fun z ↦ G (u.1, z)) (fderiv ℝ G u (0, 1)) z₀ :=
      hGd.comp_hasDerivAt z₀ ((hasDerivAt_const z₀ u.1).prodMk (hasDerivAt_id z₀))
    have h2 : fderiv ℝ G u (0, 1) = deriv h z₀ := hslice'.unique hslice
    refine ContinuousLinearMap.ext fun t ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply,
      ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul]
    have hsm : ((0 : EuclideanSpace ℝ (Fin 2)), t) =
        t • ((0 : EuclideanSpace ℝ (Fin 2)), (1 : ℝ)) := by ext <;> simp
    rw [hsm, map_smul, smul_eq_mul, h2]
  have hi :
      (fderiv ℝ G u ∘L ContinuousLinearMap.inr ℝ (EuclideanSpace ℝ (Fin 2)) ℝ).IsInvertible := by
    rw [hcomp]
    refine ⟨ContinuousLinearEquiv.equivOfInverse
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv h z₀))
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (deriv h z₀)⁻¹)
      (fun t ↦ ?_) (fun t ↦ ?_), rfl⟩
    · simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul]
      rw [mul_assoc, mul_inv_cancel₀ hh', mul_one]
    · simp only [ContinuousLinearMap.smulRight_apply, one_apply_eq_self, smul_eq_mul]
      rw [mul_assoc, inv_mul_cancel₀ hh', mul_one]
  obtain ⟨U, hU, hptU, hφ_sm⟩ :=
    hG.exists_isOpen_contDiffOn_implicitFunction hs hu (by simp) hi
  let φ := hG_at.implicitFunction (by simp) hi
  have hφ0 : φ (pt x₀ y₀) = z₀ := hG_at.implicitFunction_apply_self (by simp) hi
  have hev_eq : ∀ᶠ p in 𝓝 (pt x₀ y₀), G (p, φ p) = G u :=
    hG_at.eventually_apply_implicitFunction (by simp) hi
  have hK_mem : K ∈ 𝓝 (φ (pt x₀ y₀)) := by
    rw [hφ0]
    exact hK.mem_nhds hz₀
  have hev_K : ∀ᶠ p in 𝓝 (pt x₀ y₀), φ p ∈ K :=
    (hφ_sm.continuousOn.continuousAt (hU.mem_nhds hptU)).preimage_mem_nhds hK_mem
  have hev_all : ∀ᶠ p in 𝓝 (pt x₀ y₀),
      p ∈ U ∧ p ∈ D ∧ φ p ∈ K ∧ G (p, φ p) = 0 := by
    filter_upwards [hU.mem_nhds hptU, hD.mem_nhds ⟨by simpa using hx₀, by simpa using hy₀⟩,
      hev_K, hev_eq] with p hpU hpD hpK hGp
    refine ⟨hpU, hpD, hpK, ?_⟩
    simpa [G, u, hsum₀] using hGp
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hev_all
  let I₀ : Set ℝ := Set.Ioo (x₀ - ε / 2) (x₀ + ε / 2)
  let J₀ : Set ℝ := Set.Ioo (y₀ - ε / 2) (y₀ + ε / 2)
  have hrect_ball : ∀ {p : EuclideanSpace ℝ (Fin 2)},
      p 0 ∈ I₀ → p 1 ∈ J₀ → p ∈ Metric.ball (pt x₀ y₀) ε := by
    intro p hp0 hp1
    rw [Metric.mem_ball, dist_eq_norm, ← pt_eta p]
    have hx : |p 0 - x₀| < ε / 2 := abs_lt.mpr ⟨by linarith [hp0.1], by linarith [hp0.2]⟩
    have hy : |p 1 - y₀| < ε / 2 := abs_lt.mpr ⟨by linarith [hp1.1], by linarith [hp1.2]⟩
    have hsq : ‖pt (p 0) (p 1) - pt x₀ y₀‖ ^ 2 < ε ^ 2 := by
      rw [norm_pt_sub_pt_sq]
      have hx2 : (p 0 - x₀) ^ 2 < (ε / 2) ^ 2 := by nlinarith [abs_lt.mp hx]
      have hy2 : (p 1 - y₀) ^ 2 < (ε / 2) ^ 2 := by nlinarith [abs_lt.mp hy]
      nlinarith
    have hlt : √(‖pt (p 0) (p 1) - pt x₀ y₀‖ ^ 2) < √(ε ^ 2) :=
      Real.sqrt_lt_sqrt (by positivity) hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq hε.le] at hlt
  refine ⟨I₀, J₀, φ, isOpen_Ioo, ordConnected_Ioo, ⟨by linarith, by linarith⟩,
    fun x hx ↦ ?_, isOpen_Ioo, ordConnected_Ioo, ⟨by linarith, by linarith⟩, fun y hy ↦ ?_,
    hφ_sm.mono fun p hp ↦ (hball (hrect_ball hp.1 hp.2)).1, hφ0, fun x hx y hy ↦ ?_⟩
  · have hmem' := hball (hrect_ball (p := pt x y₀) (by simpa using hx)
      ⟨by simp; linarith, by simp; linarith⟩)
    simpa [D] using hmem'.2.1.1
  · have hmem' := hball (hrect_ball (p := pt x₀ y) ⟨by simp; linarith, by simp; linarith⟩
      (by simpa using hy))
    simpa [D] using hmem'.2.1.2
  · have hmem' := hball (hrect_ball (p := pt x y) (by simpa using hx) (by simpa using hy))
    exact ⟨hmem'.2.2.1, by simpa [G] using hmem'.2.2.2⟩

end SeparableSurfaces

/-! ### Part 4: Non-degenerate intended-domain witness -/

section Witness

/-- **Non-degenerate separable harmonic surface witness**:
`f(x) = cosh x` on `(0, ∞)`, `g(y) = sin y` on `(-π/2, π/2)`, `h(z) = -exp(-z)` on `ℝ`,
with local harmonic graph `φ(x, y) = -log(cosh x + sin y)`. -/
theorem exists_nondegenerate_separable_harmonic_surface :
    ∃ (f g h : ℝ → ℝ) (I J K : Set ℝ) (Ω : Set (EuclideanSpace ℝ (Fin 2)))
      (φ : EuclideanSpace ℝ (Fin 2) → ℝ),
      IsSeparableFunctions f g h I J K ∧
      IsRegularSeparable f g h I J K ∧
      (separableSurface f g h I J K).Nonempty ∧
      IsOpen Ω ∧ Ω.Nonempty ∧
      (∀ p ∈ Ω, p 0 ∈ I ∧ p 1 ∈ J ∧ φ p ∈ K ∧ f (p 0) + g (p 1) + h (φ p) = 0) ∧
      SatisfiesDirichletPDE 0 Ω φ := by
  let f : ℝ → ℝ := Real.cosh
  let g : ℝ → ℝ := Real.sin
  let h : ℝ → ℝ := fun z ↦ -Real.exp (-z)
  let I : Set ℝ := Set.Ioi 0
  let J : Set ℝ := Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)
  let K : Set ℝ := Set.univ
  let Ω : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 ∈ I ∧ p 1 ∈ J}
  let φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ -Real.log (Real.cosh (p 0) + Real.sin (p 1))
  have hpos : ∀ {x y : ℝ}, x ∈ I → 0 < Real.cosh x + Real.sin y := fun {x y} hx ↦ by
    have h1 : 1 < Real.cosh x := Real.one_lt_cosh.mpr (ne_of_gt hx)
    have h2 : -1 ≤ Real.sin y := Real.neg_one_le_sin y
    linarith
  have hsep : IsSeparableFunctions f g h I J K := by
    refine ⟨isOpen_Ioi, ordConnected_Ioi, ⟨1, zero_lt_one⟩,
      isOpen_Ioo, ordConnected_Ioo, ⟨0, neg_lt_zero.mpr Real.pi_div_two_pos,
        Real.pi_div_two_pos⟩,
      isOpen_univ, ordConnected_univ, ⟨0, trivial⟩,
      Real.contDiff_cosh.contDiffOn, Real.contDiff_sin.contDiffOn,
      (Real.contDiff_exp.comp contDiff_neg).neg.contDiffOn⟩
  have hreg : IsRegularSeparable f g h I J K := by
    intro x _ y _ z _ _
    have hh' : deriv h z = Real.exp (-z) := by
      have hd : HasDerivAt h (Real.exp (-z)) z := by
        simpa [h] using ((hasDerivAt_id z).neg.exp.fun_neg)
      exact hd.deriv
    rw [hh']
    positivity
  have hsurf : (separableSurface f g h I J K).Nonempty := by
    refine ⟨(1, 0, -Real.log (Real.cosh 1)), zero_lt_one,
      ⟨neg_lt_zero.mpr Real.pi_div_two_pos, Real.pi_div_two_pos⟩, trivial, ?_⟩
    simp [f, g, h, Real.exp_log (Real.cosh_pos 1)]
  have hΩ : IsOpen Ω :=
    (isOpen_Ioi.preimage (EuclideanSpace.proj 0).continuous).inter
      (isOpen_Ioo.preimage (EuclideanSpace.proj 1).continuous)
  have hΩne : Ω.Nonempty :=
    ⟨pt 1 0, by simp [Ω, I, J, zero_lt_one, Real.pi_pos, neg_lt_zero.mpr Real.pi_div_two_pos]⟩
  have hgraph : ∀ p ∈ Ω, p 0 ∈ I ∧ p 1 ∈ J ∧ φ p ∈ K ∧ f (p 0) + g (p 1) + h (φ p) = 0 := by
    intro p hp
    refine ⟨hp.1, hp.2, trivial, ?_⟩
    simp [f, g, h, φ, Real.exp_log (hpos hp.1)]
  have hφ_cd : ContDiffOn ℝ 2 φ Ω := by
    have hsum_cd : ContDiffOn ℝ ∞ (fun p : EuclideanSpace ℝ (Fin 2) ↦
        Real.cosh (p 0) + Real.sin (p 1)) Ω :=
      (Real.contDiff_cosh.comp (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff).add
        (Real.contDiff_sin.comp (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff)
        |>.contDiffOn
    exact (Real.contDiffOn_log.comp hsum_cd fun p hp ↦ (hpos hp.1).ne').neg.of_le (by simp)
  have hPDE : SatisfiesDirichletPDE 0 Ω φ := by
    rw [satisfiesDirichletPDE_pt_iff hΩ]
    refine ⟨hφ_cd, fun x y hxy ↦ ?_⟩
    have hx : x ∈ I := by simpa [Ω] using hxy.1
    have hpdX_eq : ∀ t ∈ I, pdX φ t y = -(Real.sinh t / (Real.cosh t + Real.sin y)) := by
      intro t ht
      have hpos_t : Real.cosh t + Real.sin y ≠ 0 := (hpos ht).ne'
      have hd : HasDerivAt (fun s ↦ -Real.log (Real.cosh s + Real.sin y))
          (-(Real.sinh t / (Real.cosh t + Real.sin y))) t :=
        ((Real.hasDerivAt_cosh t).add_const (Real.sin y) |>.log hpos_t).neg
      simpa [pdX, φ] using hd.deriv
    have hpdX_nhds : (fun t ↦ pdX φ t y) =ᶠ[𝓝 x]
        fun t ↦ -(Real.sinh t / (Real.cosh t + Real.sin y)) := by
      filter_upwards [isOpen_Ioi.mem_nhds hx] with t ht
      exact hpdX_eq t ht
    have hpos_xy : Real.cosh x + Real.sin y ≠ 0 := (hpos hx).ne'
    have hpdXX_d : HasDerivAt (fun t ↦ -(Real.sinh t / (Real.cosh t + Real.sin y)))
        (-((Real.cosh x * (Real.cosh x + Real.sin y) -
          Real.sinh x * Real.sinh x) / (Real.cosh x + Real.sin y) ^ 2)) x :=
      ((Real.hasDerivAt_sinh x).div ((Real.hasDerivAt_cosh x).add_const (Real.sin y))
        hpos_xy).neg
    have hpdXX : pdXX φ x y =
        -(1 + Real.cosh x * Real.sin y) / (Real.cosh x + Real.sin y) ^ 2 := by
      rw [pdXX_def, hpdX_nhds.deriv_eq, hpdXX_d.deriv]
      have hch : Real.cosh x ^ 2 - Real.sinh x ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq x
      have hnum : Real.cosh x * (Real.cosh x + Real.sin y) - Real.sinh x * Real.sinh x =
          1 + Real.cosh x * Real.sin y := by
        nlinarith [sq (Real.cosh x), sq (Real.sinh x)]
      rw [hnum, neg_div]
    have hpdY_eq : ∀ s : ℝ, pdY φ x s = -(Real.cos s / (Real.cosh x + Real.sin s)) := by
      intro s
      have hpos_s : Real.cosh x + Real.sin s ≠ 0 := (hpos hx).ne'
      have hd : HasDerivAt (fun r ↦ -Real.log (Real.cosh x + Real.sin r))
          (-(Real.cos s / (Real.cosh x + Real.sin s))) s :=
        (((Real.hasDerivAt_sin s).const_add (Real.cosh x)).log hpos_s).neg
      simpa [pdY, φ] using hd.deriv
    have hpdYY_d : HasDerivAt (fun s ↦ -(Real.cos s / (Real.cosh x + Real.sin s)))
        (-((-Real.sin y * (Real.cosh x + Real.sin y) -
          Real.cos y * Real.cos y) / (Real.cosh x + Real.sin y) ^ 2)) y :=
      ((Real.hasDerivAt_cos y).div ((Real.hasDerivAt_sin y).const_add (Real.cosh x))
        hpos_xy).neg
    have hpdYY : pdYY φ x y =
        (1 + Real.cosh x * Real.sin y) / (Real.cosh x + Real.sin y) ^ 2 := by
      rw [pdYY_def, funext hpdY_eq, hpdYY_d.deriv]
      have htrig : Real.sin y ^ 2 + Real.cos y ^ 2 = 1 := Real.sin_sq_add_cos_sq y
      have hnum : -(-Real.sin y * (Real.cosh x + Real.sin y) - Real.cos y * Real.cos y) =
          1 + Real.cosh x * Real.sin y := by
        nlinarith [sq (Real.sin y), sq (Real.cos y)]
      rw [← neg_div, hnum]
    rw [hpdXX, hpdYY]
    ring
  exact ⟨f, g, h, I, J, K, Ω, φ, hsep, hreg, hsurf, hΩ, hΩne, hgraph, hPDE⟩

end Witness

end Papers.arxiv_2605_13033
