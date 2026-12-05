module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Georgia R. Weatherley, Adrianne L. Jenner,
   Michael C. Dallaston, "Invading and receding travelling waves of the Fisher-KPP equation with
   a mass-conserving, moving boundary", arXiv:2607.02779, https://arxiv.org/abs/2607.02779v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Landau Front-Fixing Transformation and Finite-Difference Spatial Discretization

This file formalizes the Landau front-fixing coordinate transformation $\rho = x / L(t)$ and
the second-order central finite-difference spatial discretization of the transformed moving-boundary
Fisher–KPP system.

## Main declarations

* `Papers.arxiv_2607_02779.landauProfile` / `Papers.arxiv_2607_02779.invLandauProfile`:
  forward and inverse Landau profile maps $\mathcal{U}(\rho, t) = u(\rho L(t), t)$ and
  $u(x, t) = \mathcal{U}(x / L(t), t)$, together with exact left/right inversion identities.
* `Papers.arxiv_2607_02779.hasDerivAt_landauProfile_rho`,
  `Papers.arxiv_2607_02779.hasDerivAt_landauProfile_rho_second`,
  `Papers.arxiv_2607_02779.hasDerivAt_landauProfile_t`:
  chain-rule partial derivative identities in $\rho$ and $t$.
* `Papers.arxiv_2607_02779.fisherKPP_iff_landauPDE`:
  equivalence between the moving-boundary Fisher–KPP PDE on $0 < x < L(t)$ and the fixed-domain
  Landau PDE on $0 < \rho < 1$.
* `Papers.arxiv_2607_02779.leftNeumannBC_iff_landau`,
  `Papers.arxiv_2607_02779.rightMassConservingBC_iff_landau`,
  `Papers.arxiv_2607_02779.boundaryVelocity_iff_landau`:
  equivalences for the left Neumann boundary condition, the right mass-conserving flux condition,
  and the boundary velocity law.
* `Papers.arxiv_2607_02779.landauPDE_const_one` and
  `Papers.arxiv_2607_02779.landauPDE_nontrivial_witness`:
  concrete constant and spatially varying smooth witnesses verifying the Landau transformation
  chain-rule identities.
* `Papers.arxiv_2607_02779.meshStep`, `Papers.arxiv_2607_02779.meshNode`,
  `Papers.arxiv_2607_02779.fdDeriv1`, `Papers.arxiv_2607_02779.fdDeriv2`,
  `Papers.arxiv_2607_02779.landauSemidiscreteRHS`:
  uniform spatial grid, central difference operators, and semidiscrete ODE right-hand side with
  left Neumann and right mass-conserving ghost-node boundary stencils.
* `Papers.arxiv_2607_02779.abs_fdDeriv1_sub_deriv_le` and
  `Papers.arxiv_2607_02779.abs_fdDeriv2_sub_deriv_le`:
  second-order $O(h^2)$ truncation error bounds for `fdDeriv1` and `fdDeriv2`.
* `Papers.arxiv_2607_02779.landauSemidiscreteRHS_const_one`:
  the uniform state $\mathcal{U}_i \equiv 1$ is a steady state of the semidiscrete ODE whenever
  $f(1) = 0$.
* `Papers.arxiv_2607_02779.fdDeriv1_quadratic`,
  `Papers.arxiv_2607_02779.fdDeriv2_quadratic`,
  `Papers.arxiv_2607_02779.leftGhostStencil_quadratic`,
  `Papers.arxiv_2607_02779.rightGhostStencil_quadratic`:
  exactness of central differences and both ghost-node stencils on quadratic polynomials.

## Source correspondence

* Landau-transformed PDE on $0 < \rho < 1$:
  `Papers.arxiv_2607_02779.fisherKPP_iff_landauPDE`.
* Left Neumann boundary condition:
  `Papers.arxiv_2607_02779.leftNeumannBC_iff_landau`.
* Right mass-conserving boundary condition:
  `Papers.arxiv_2607_02779.rightMassConservingBC_iff_landau`.
* Boundary velocity law:
  `Papers.arxiv_2607_02779.boundaryVelocity_iff_landau`.
* Uniform mesh, central finite differences, and semidiscrete ODE system (Section 4.1):
  `Papers.arxiv_2607_02779.meshStep`, `Papers.arxiv_2607_02779.meshNode`,
  `Papers.arxiv_2607_02779.fdDeriv1`, `Papers.arxiv_2607_02779.fdDeriv2`,
  `Papers.arxiv_2607_02779.landauSemidiscreteRHS`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_02779

section LandauTransformation

/-- The Landau front-fixing profile $\mathcal{U}(\rho, t) = u(\rho L(t), t)$ mapping the
moving spatial domain $0 < x < L(t)$ to the fixed interval $0 < \rho < 1$. -/
def landauProfile (u : ℝ → ℝ → ℝ) (L : ℝ → ℝ) (ρ t : ℝ) : ℝ :=
  u (ρ * L t) t

/-- The inverse Landau front-fixing profile $u(x, t) = \mathcal{U}(x / L(t), t)$ mapping a
fixed-domain profile on $0 < \rho < 1$ back to physical coordinates $0 < x < L(t)$. -/
noncomputable def invLandauProfile (U : ℝ → ℝ → ℝ) (L : ℝ → ℝ) (x t : ℝ) : ℝ :=
  U (x / L t) t

theorem landauProfile_def (u : ℝ → ℝ → ℝ) (L : ℝ → ℝ) (ρ t : ℝ) :
    landauProfile u L ρ t = u (ρ * L t) t := by rfl

theorem invLandauProfile_def (U : ℝ → ℝ → ℝ) (L : ℝ → ℝ) (x t : ℝ) :
    invLandauProfile U L x t = U (x / L t) t := by rfl

/-- Evaluating the forward Landau profile after the inverse recovers the original profile whenever
$L(t) \neq 0$. -/
@[simp]
theorem landauProfile_invLandauProfile (U : ℝ → ℝ → ℝ) (L : ℝ → ℝ) {ρ t : ℝ} (hL : L t ≠ 0) :
    landauProfile (invLandauProfile U L) L ρ t = U ρ t := by
  simp [landauProfile, invLandauProfile, mul_div_cancel_right₀ ρ hL]

/-- Evaluating the inverse Landau profile after the forward map recovers the original physical
field whenever $L(t) \neq 0$. -/
@[simp]
theorem invLandauProfile_landauProfile (u : ℝ → ℝ → ℝ) (L : ℝ → ℝ) {x t : ℝ} (hL : L t ≠ 0) :
    invLandauProfile (landauProfile u L) L x t = u x t := by
  simp [landauProfile, invLandauProfile, div_mul_cancel₀ x hL]

@[simp]
theorem landauProfile_zero (u : ℝ → ℝ → ℝ) (L : ℝ → ℝ) (t : ℝ) :
    landauProfile u L 0 t = u 0 t := by
  simp [landauProfile]

@[simp]
theorem landauProfile_one (u : ℝ → ℝ → ℝ) (L : ℝ → ℝ) (t : ℝ) :
    landauProfile u L 1 t = u (L t) t := by
  simp [landauProfile]

/-- First spatial partial derivative under the Landau transformation:
$\partial_\rho \mathcal{U}(\rho, t) = L(t)\, \partial_x u(\rho L(t), t)$. -/
theorem hasDerivAt_landauProfile_rho {u : ℝ → ℝ → ℝ} {L : ℝ → ℝ} {ρ t ux : ℝ}
    (hu : HasDerivAt (fun x ↦ u x t) ux (ρ * L t)) :
    HasDerivAt (fun r ↦ landauProfile u L r t) (L t * ux) ρ := by
  have hlin : HasDerivAt (fun r ↦ r * L t) (L t) ρ := by
    simpa using (hasDerivAt_id ρ).mul_const (L t)
  have hcomp : HasDerivAt ((fun x ↦ u x t) ∘ fun r ↦ r * L t) (ux * L t) ρ :=
    hu.comp ρ hlin
  simpa [landauProfile, Function.comp_def, mul_comm] using hcomp

/-- `deriv` form of the first spatial partial derivative under the Landau transformation:
$\partial_\rho \mathcal{U}(\rho, t) = L(t)\, \partial_x u(\rho L(t), t)$. -/
theorem deriv_landauProfile_rho {u : ℝ → ℝ → ℝ} {L : ℝ → ℝ} {ρ t : ℝ}
    (hu : DifferentiableAt ℝ (fun x ↦ u x t) (ρ * L t)) :
    deriv (fun r ↦ landauProfile u L r t) ρ = L t * deriv (fun x ↦ u x t) (ρ * L t) :=
  (hasDerivAt_landauProfile_rho hu.hasDerivAt).deriv

/-- Second spatial partial derivative under the Landau transformation:
$\partial_\rho^2 \mathcal{U}(\rho, t) = L(t)^2\, \partial_x^2 u(\rho L(t), t)$, given first-order
spatial differentiability in a neighborhood of $\rho L(t)$ and second-order differentiability
at $\rho L(t)$. -/
theorem hasDerivAt_landauProfile_rho_second {u : ℝ → ℝ → ℝ} {L : ℝ → ℝ} {ρ t uxx : ℝ}
    (hu1 : ∀ᶠ r in nhds ρ, DifferentiableAt ℝ (fun x ↦ u x t) (r * L t))
    (hu2 : HasDerivAt (fun x ↦ deriv (fun y ↦ u y t) x) uxx (ρ * L t)) :
    HasDerivAt (fun r ↦ deriv (fun s ↦ landauProfile u L s t) r) (L t ^ 2 * uxx) ρ := by
  have hlin : HasDerivAt (fun r ↦ r * L t) (L t) ρ := by
    simpa using (hasDerivAt_id ρ).mul_const (L t)
  have hcomp0 :
      HasDerivAt ((fun x ↦ deriv (fun y ↦ u y t) x) ∘ fun r ↦ r * L t) (uxx * L t) ρ :=
    hu2.comp ρ hlin
  have hcomp :
      HasDerivAt (fun r ↦ L t * deriv (fun y ↦ u y t) (r * L t)) (L t * (uxx * L t)) ρ :=
    hcomp0.const_mul (L t)
  have heq :
      (fun r ↦ deriv (fun s ↦ landauProfile u L s t) r) =ᶠ[nhds ρ]
        (fun r ↦ L t * deriv (fun y ↦ u y t) (r * L t)) :=
    hu1.mono fun r hr ↦ deriv_landauProfile_rho hr
  have hres := hcomp.congr_of_eventuallyEq heq
  convert hres using 1
  ring

/-- `deriv` form of the second spatial partial derivative under the Landau transformation:
$\partial_\rho^2 \mathcal{U}(\rho, t) = L(t)^2\, \partial_x^2 u(\rho L(t), t)$. -/
theorem deriv_landauProfile_rho_second {u : ℝ → ℝ → ℝ} {L : ℝ → ℝ} {ρ t : ℝ}
    (hu1 : ∀ᶠ r in nhds ρ, DifferentiableAt ℝ (fun x ↦ u x t) (r * L t))
    (hu2 : DifferentiableAt ℝ (fun x ↦ deriv (fun y ↦ u y t) x) (ρ * L t)) :
    deriv (fun r ↦ deriv (fun s ↦ landauProfile u L s t) r) ρ =
      L t ^ 2 * deriv (fun x ↦ deriv (fun y ↦ u y t) x) (ρ * L t) :=
  (hasDerivAt_landauProfile_rho_second hu1 hu2.hasDerivAt).deriv

/-- Time partial derivative under the Landau transformation:
$\partial_t \mathcal{U}(\rho, t) = \partial_t u(\rho L(t), t)
+ \rho L'(t)\, \partial_x u(\rho L(t), t)$.
Assumes joint Fréchet differentiability of `Function.uncurry u` at `(ρ * L t, t)` and
differentiability of `L` at `t`. -/
theorem hasDerivAt_landauProfile_t {u : ℝ → ℝ → ℝ} {L : ℝ → ℝ} {ρ t L' : ℝ}
    {du : ℝ × ℝ →L[ℝ] ℝ}
    (hu : HasFDerivAt (Function.uncurry u) du (ρ * L t, t))
    (hL : HasDerivAt L L' t) :
    HasDerivAt (fun s ↦ landauProfile u L ρ s)
      (deriv (fun s ↦ u (ρ * L t) s) t + ρ * L' * deriv (fun x ↦ u x t) (ρ * L t)) t := by
  have hcurve : HasDerivAt (fun s ↦ (ρ * L s, s)) (ρ * L', (1 : ℝ)) t :=
    (hL.const_mul ρ).prodMk (hasDerivAt_id t)
  have hcomp : HasDerivAt (fun s ↦ Function.uncurry u (ρ * L s, s))
      (du (ρ * L', (1 : ℝ))) t := by
    have hc := HasFDerivAt.comp_hasDerivAt (f := fun s ↦ (ρ * L s, s)) t hu hcurve
    simpa [Function.comp_def] using hc
  have hux : HasDerivAt (fun x ↦ u x t) (du (1, 0)) (ρ * L t) := by
    have h1 : HasDerivAt (fun x ↦ (x, t)) ((1 : ℝ), (0 : ℝ)) (ρ * L t) :=
      (hasDerivAt_id (ρ * L t)).prodMk (hasDerivAt_const (ρ * L t) t)
    simpa [Function.comp_def, Function.uncurry] using hu.comp_hasDerivAt (ρ * L t) h1
  have hut : HasDerivAt (fun s ↦ u (ρ * L t) s) (du (0, 1)) t := by
    have h2 : HasDerivAt (fun s ↦ (ρ * L t, s)) ((0 : ℝ), (1 : ℝ)) t :=
      (hasDerivAt_const t (ρ * L t)).prodMk (hasDerivAt_id t)
    simpa [Function.comp_def, Function.uncurry] using hu.comp_hasDerivAt t h2
  have hsplit :
      (ρ * L', (1 : ℝ)) = (ρ * L') • ((1 : ℝ), (0 : ℝ)) + ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hval : du (ρ * L', (1 : ℝ)) =
      deriv (fun s ↦ u (ρ * L t) s) t + ρ * L' * deriv (fun x ↦ u x t) (ρ * L t) := by
    rw [hsplit, map_add, map_smul, smul_eq_mul, hux.deriv, hut.deriv, add_comm]
  rw [← hval]
  exact hcomp

/-- `deriv` form of the time partial derivative under the Landau transformation:
$\partial_t \mathcal{U}(\rho, t) = \partial_t u(\rho L(t), t)
+ \rho L'(t)\, \partial_x u(\rho L(t), t)$. -/
theorem deriv_landauProfile_t {u : ℝ → ℝ → ℝ} {L : ℝ → ℝ} {ρ t L' : ℝ}
    (hu : DifferentiableAt ℝ (Function.uncurry u) (ρ * L t, t))
    (hL : HasDerivAt L L' t) :
    deriv (fun s ↦ landauProfile u L ρ s) t =
      deriv (fun s ↦ u (ρ * L t) s) t + ρ * L' * deriv (fun x ↦ u x t) (ρ * L t) :=
  (hasDerivAt_landauProfile_t hu.hasFDerivAt hL).deriv

/-- Equivalence between the moving-boundary Fisher–KPP PDE on $0 < x < L(t)$ and the
Landau-transformed PDE on $0 < \rho < 1$:
$\partial_t u = \partial_x^2 u + u(1 - u)$ at $(x, t) = (\rho L(t), t)$ if and only if
$\partial_t \mathcal{U} = L(t)^{-2} \partial_\rho^2 \mathcal{U}
+ (\rho / L(t)) L'(t) \partial_\rho \mathcal{U} + \mathcal{U}(1 - \mathcal{U})$
at $(\rho, t)$. -/
theorem fisherKPP_iff_landauPDE {u : ℝ → ℝ → ℝ} {L : ℝ → ℝ} {ρ t L' : ℝ}
    (hLpos : 0 < L t)
    (hL : HasDerivAt L L' t)
    (hu : DifferentiableAt ℝ (Function.uncurry u) (ρ * L t, t))
    (hu1 : ∀ᶠ r in nhds ρ, DifferentiableAt ℝ (fun x ↦ u x t) (r * L t))
    (hu2 : DifferentiableAt ℝ (fun x ↦ deriv (fun y ↦ u y t) x) (ρ * L t)) :
    let x := ρ * L t
    let U := landauProfile u L
    (deriv (fun s ↦ u x s) t =
        deriv (fun y ↦ deriv (fun z ↦ u z t) y) x + u x t * (1 - u x t)) ↔
      (deriv (fun s ↦ U ρ s) t =
        (1 / L t ^ 2) * deriv (fun r ↦ deriv (fun s ↦ U s t) r) ρ +
          (ρ / L t) * L' * deriv (fun r ↦ U r t) ρ + U ρ t * (1 - U ρ t)) := by
  intro x U
  have hLne : L t ≠ 0 := ne_of_gt hLpos
  have hu_x : DifferentiableAt ℝ (fun z ↦ u z t) x := hu1.self_of_nhds
  have hUρ : deriv (fun r ↦ U r t) ρ = L t * deriv (fun z ↦ u z t) x :=
    deriv_landauProfile_rho hu_x
  have hUρρ : deriv (fun r ↦ deriv (fun s ↦ U s t) r) ρ =
      L t ^ 2 * deriv (fun y ↦ deriv (fun z ↦ u z t) y) x :=
    deriv_landauProfile_rho_second hu1 hu2
  have hUt : deriv (fun s ↦ U ρ s) t =
      deriv (fun s ↦ u x s) t + ρ * L' * deriv (fun z ↦ u z t) x :=
    deriv_landauProfile_t hu hL
  have hUeq : U ρ t = u x t := rfl
  rw [hUt, hUρρ, hUρ, hUeq]
  have h1 : (1 / L t ^ 2) * (L t ^ 2 * deriv (fun y ↦ deriv (fun z ↦ u z t) y) x) =
      deriv (fun y ↦ deriv (fun z ↦ u z t) y) x := by
    field_simp [hLne]
  have h2 : (ρ / L t) * L' * (L t * deriv (fun z ↦ u z t) x) =
      ρ * L' * deriv (fun z ↦ u z t) x := by
    field_simp [hLne]
  rw [h1, h2]
  constructor <;> intro h <;> linarith

/-- Pointwise domain bijection between $0 < \rho < 1$ and $0 < x < L(t)$ when $L(t) > 0$. -/
theorem mem_Ioo_zero_L_iff {L : ℝ → ℝ} {t ρ : ℝ} (hLpos : 0 < L t) :
    ρ * L t ∈ Set.Ioo 0 (L t) ↔ ρ ∈ Set.Ioo (0 : ℝ) 1 := by
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨by nlinarith, by nlinarith⟩
  · rintro ⟨h0, h1⟩
    exact ⟨mul_pos h0 hLpos, by nlinarith⟩

/-- Left Neumann boundary condition equivalence under the Landau transformation:
$\partial_x u(0, t) = 0 \iff \partial_\rho \mathcal{U}(0, t) = 0$ for $L(t) > 0$. -/
theorem leftNeumannBC_iff_landau {u : ℝ → ℝ → ℝ} {L : ℝ → ℝ} {t : ℝ}
    (hLpos : 0 < L t)
    (hu : DifferentiableAt ℝ (fun x ↦ u x t) 0) :
    deriv (fun x ↦ u x t) 0 = 0 ↔
      deriv (fun ρ ↦ landauProfile u L ρ t) 0 = 0 := by
  have h0 : DifferentiableAt ℝ (fun x ↦ u x t) (0 * L t) := by simpa using hu
  have hder : deriv (fun ρ ↦ landauProfile u L ρ t) 0 = L t * deriv (fun x ↦ u x t) 0 := by
    simpa using deriv_landauProfile_rho (u := u) (L := L) (ρ := 0) (t := t) h0
  rw [hder, mul_eq_zero]
  exact ⟨fun h ↦ Or.inr h, fun h ↦ h.resolve_left (ne_of_gt hLpos)⟩

/-- Right mass-conserving boundary condition equivalence under the Landau transformation:
$\partial_x u(L(t), t) = -u(L(t), t)\, L'(t)
\iff \partial_\rho \mathcal{U}(1, t) = -\mathcal{U}(1, t)\, L(t)\, L'(t)$
for $L(t) > 0$. -/
theorem rightMassConservingBC_iff_landau {u : ℝ → ℝ → ℝ} {L : ℝ → ℝ} {t L' : ℝ}
    (hLpos : 0 < L t)
    (hu : DifferentiableAt ℝ (fun x ↦ u x t) (L t)) :
    deriv (fun x ↦ u x t) (L t) = -u (L t) t * L' ↔
      deriv (fun ρ ↦ landauProfile u L ρ t) 1 =
        -landauProfile u L 1 t * L t * L' := by
  have h1 : DifferentiableAt ℝ (fun x ↦ u x t) (1 * L t) := by simpa using hu
  have hder : deriv (fun ρ ↦ landauProfile u L ρ t) 1 = L t * deriv (fun x ↦ u x t) (L t) := by
    simpa using deriv_landauProfile_rho (u := u) (L := L) (ρ := 1) (t := t) h1
  rw [hder, landauProfile_one]
  have hLne : L t ≠ 0 := ne_of_gt hLpos
  constructor
  · intro h
    rw [h]
    ring
  · intro h
    have h' : L t * deriv (fun x ↦ u x t) (L t) = L t * (-u (L t) t * L') := by
      linarith
    exact mul_left_cancel₀ hLne h'

/-- Boundary velocity law equivalence under the Landau transformation:
$L'(t) = f(u(L(t), t)) \iff L'(t) = f(\mathcal{U}(1, t))$. -/
theorem boundaryVelocity_iff_landau (u : ℝ → ℝ → ℝ) (L f : ℝ → ℝ) (t L' : ℝ) :
    L' = f (u (L t) t) ↔ L' = f (landauProfile u L 1 t) := by
  simp [landauProfile_one]

/-- Constant steady-state witness: for $u(x, t) \equiv 1$ and any positive differentiable boundary
$L(t)$ with $L'(t) = 0$, the Landau-transformed PDE, the left Neumann condition, and the right
mass-conserving condition all hold identically. -/
theorem landauPDE_const_one {L : ℝ → ℝ} {ρ t : ℝ} (hLpos : 0 < L t) (hL : HasDerivAt L 0 t) :
    let u : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let U := landauProfile u L
    deriv (fun s ↦ U ρ s) t =
        (1 / L t ^ 2) * deriv (fun r ↦ deriv (fun s ↦ U s t) r) ρ +
          (ρ / L t) * 0 * deriv (fun r ↦ U r t) ρ + U ρ t * (1 - U ρ t) ∧
      deriv (fun r ↦ U r t) 0 = 0 ∧
      deriv (fun r ↦ U r t) 1 = -U 1 t * L t * 0 := by
  intro u U
  have hphys :
      deriv (fun s ↦ u (ρ * L t) s) t =
        deriv (fun y ↦ deriv (fun z ↦ u z t) y) (ρ * L t) +
          u (ρ * L t) t * (1 - u (ρ * L t) t) := by
    simp [u]
  have hiff := fisherKPP_iff_landauPDE (u := u) (L := L) (ρ := ρ) (t := t) (L' := 0) hLpos hL
    (differentiableAt_const (1 : ℝ))
    (Filter.Eventually.of_forall fun _ ↦ differentiableAt_const (1 : ℝ))
    (by simp [u])
  have hleft := (leftNeumannBC_iff_landau (u := u) (L := L) (t := t) hLpos
    (differentiableAt_const (1 : ℝ))).mp (by simp [u])
  have hright := (rightMassConservingBC_iff_landau (u := u) (L := L) (t := t) (L' := 0) hLpos
    (differentiableAt_const (1 : ℝ))).mp (by simp [u])
  exact ⟨hiff.mp hphys, hleft, hright⟩

/-- Nontrivial spatially varying smooth witness for the Landau transformation chain-rule
identities: for $u(x, t) = x^2 + t$ and $L(t) = t + 1$ at $t > -1$, both spatial and temporal
Landau derivative formulas hold with nonzero terms and verify `deriv_landauProfile_t`,
`deriv_landauProfile_rho`, and `deriv_landauProfile_rho_second`. -/
theorem landauPDE_nontrivial_witness (ρ t : ℝ) (ht : -1 < t) :
    let u : ℝ → ℝ → ℝ := fun x s ↦ x ^ 2 + s
    let L : ℝ → ℝ := fun s ↦ s + 1
    let U := landauProfile u L
    deriv (fun r ↦ U r t) ρ = 2 * ρ * (t + 1) ^ 2 ∧
      deriv (fun r ↦ deriv (fun s ↦ U s t) r) ρ = 2 * (t + 1) ^ 2 ∧
      deriv (fun s ↦ U ρ s) t = 1 + 2 * ρ ^ 2 * (t + 1) ∧
      (1 / L t ^ 2) * deriv (fun r ↦ deriv (fun s ↦ U s t) r) ρ +
        (ρ / L t) * 1 * deriv (fun r ↦ U r t) ρ =
        2 + 2 * ρ ^ 2 * (t + 1) := by
  intro u L U
  have hLpos : 0 < L t := by dsimp [L]; linarith
  have hLne : L t ≠ 0 := ne_of_gt hLpos
  have hL : HasDerivAt L 1 t := by
    simpa [L] using (hasDerivAt_id t).add_const (1 : ℝ)
  have hu_x : ∀ x, HasDerivAt (fun z ↦ u z t) (2 * x) x := fun x ↦ by
    have hsq : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * x) x := by
      simpa using (hasDerivAt_pow 2 x)
    exact hsq.add_const t
  have hu_t : ∀ x, HasDerivAt (fun s ↦ u x s) 1 t := fun x ↦ by
    simpa [u] using (hasDerivAt_id t).const_add (x ^ 2)
  have hu_xx : ∀ x, HasDerivAt (fun y ↦ deriv (fun z ↦ u z t) y) 2 x := fun x ↦ by
    have heq : (fun y ↦ deriv (fun z ↦ u z t) y) = fun y ↦ 2 * y := by
      funext y
      exact (hu_x y).deriv
    rw [heq]
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  have hUρ : deriv (fun r ↦ U r t) ρ = 2 * ρ * (t + 1) ^ 2 := by
    have h := deriv_landauProfile_rho (u := u) (L := L) (ρ := ρ) (t := t)
      (hu_x (ρ * L t)).differentiableAt
    rw [h, (hu_x (ρ * L t)).deriv]
    dsimp [L]
    ring
  have hUρρ : deriv (fun r ↦ deriv (fun s ↦ U s t) r) ρ = 2 * (t + 1) ^ 2 := by
    have hu1 : ∀ᶠ r in nhds ρ, DifferentiableAt ℝ (fun z ↦ u z t) (r * L t) :=
      Filter.Eventually.of_forall fun r ↦ (hu_x (r * L t)).differentiableAt
    have h := deriv_landauProfile_rho_second (u := u) (L := L) (ρ := ρ) (t := t)
      hu1 (hu_xx (ρ * L t)).differentiableAt
    rw [h, (hu_xx (ρ * L t)).deriv]
    dsimp [L]
    ring
  have hu_diff : DifferentiableAt ℝ (Function.uncurry u) (ρ * L t, t) := by
    have h1 : DifferentiableAt ℝ (fun p : ℝ × ℝ ↦ p.1 ^ 2) (ρ * L t, t) :=
      (differentiableAt_fst.pow 2)
    exact h1.add differentiableAt_snd
  have hUt : deriv (fun s ↦ U ρ s) t = 1 + 2 * ρ ^ 2 * (t + 1) := by
    rw [deriv_landauProfile_t hu_diff hL, (hu_t (ρ * L t)).deriv, (hu_x (ρ * L t)).deriv]
    dsimp [L]
    ring
  refine ⟨hUρ, hUρρ, hUt, ?_⟩
  rw [hUρ, hUρρ]
  dsimp [L] at hLne ⊢
  field_simp [hLne]

end LandauTransformation

section FiniteDifferenceDiscretization

/-- Uniform mesh spacing $\delta \rho = 1 / (N - 1)$ on $[0, 1]$ with $N$ grid nodes. -/
noncomputable def meshStep (N : ℕ) : ℝ :=
  1 / ((N : ℝ) - 1)

/-- The $i$-th uniform mesh node $\rho_i = i\, \delta \rho$ for 0-based index $i : \mathrm{Fin}\, N$
(corresponding to 1-based $\rho_j = (j - 1)\delta \rho$ for $j = 1, \dots, N$). -/
noncomputable def meshNode (N : ℕ) (i : Fin N) : ℝ :=
  (i : ℝ) * meshStep N

theorem meshStep_def (N : ℕ) : meshStep N = 1 / ((N : ℝ) - 1) := by rfl

theorem meshNode_def (N : ℕ) (i : Fin N) : meshNode N i = (i : ℝ) * meshStep N := by rfl

/-- Positivity of the uniform mesh spacing $\delta \rho = 1 / (N - 1)$ whenever $2 \le N$. -/
theorem meshStep_pos {N : ℕ} (hN : 2 ≤ N) : 0 < meshStep N := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hsub : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  exact one_div_pos.mpr hsub

/-- Nonvanishing of the uniform mesh spacing $\delta \rho$ whenever $2 \le N$. -/
theorem meshStep_ne_zero {N : ℕ} (hN : 2 ≤ N) : meshStep N ≠ 0 :=
  ne_of_gt (meshStep_pos hN)

@[simp]
theorem meshNode_zero {N : ℕ} (hN : 0 < N) : meshNode N ⟨0, hN⟩ = 0 := by
  simp [meshNode]

/-- The final grid node lies at $\rho_{N-1} = 1$ whenever $2 \le N$. -/
@[simp]
theorem meshNode_last {N : ℕ} (hN : 2 ≤ N) :
    meshNode N ⟨N - 1, Nat.sub_lt (by omega) (by omega)⟩ = 1 := by
  have hN1 : 1 ≤ N := by omega
  have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub hN1, Nat.cast_one]
  have hne : (N : ℝ) - 1 ≠ 0 := by
    have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  simp only [meshNode, meshStep, hcast]
  field_simp [hne]

/-- Central first finite-difference operator
$D_1 g(\rho; h) = \frac{g(\rho + h) - g(\rho - h)}{2h}$. -/
noncomputable def fdDeriv1 (g : ℝ → ℝ) (ρ h : ℝ) : ℝ :=
  (g (ρ + h) - g (ρ - h)) / (2 * h)

/-- Central second finite-difference operator
$D_2 g(\rho; h) = \frac{g(\rho + h) - 2 g(\rho) + g(\rho - h)}{h^2}$. -/
noncomputable def fdDeriv2 (g : ℝ → ℝ) (ρ h : ℝ) : ℝ :=
  (g (ρ + h) - 2 * g ρ + g (ρ - h)) / h ^ 2

theorem fdDeriv1_def (g : ℝ → ℝ) (ρ h : ℝ) :
    fdDeriv1 g ρ h = (g (ρ + h) - g (ρ - h)) / (2 * h) := by rfl

theorem fdDeriv2_def (g : ℝ → ℝ) (ρ h : ℝ) :
    fdDeriv2 g ρ h = (g (ρ + h) - 2 * g ρ + g (ρ - h)) / h ^ 2 := by rfl

/-- Ghost-node second-derivative stencil at the left Neumann boundary $\rho = 0$
(using $\mathcal{U}_{-1} = \mathcal{U}_1$):
$\frac{2(\mathcal{U}_1 - \mathcal{U}_0)}{h^2}$. -/
noncomputable def leftGhostStencil (u0 u1 h : ℝ) : ℝ :=
  (2 * u1 - 2 * u0) / h ^ 2

theorem leftGhostStencil_def (u0 u1 h : ℝ) :
    leftGhostStencil u0 u1 h = (2 * u1 - 2 * u0) / h ^ 2 := by rfl

/-- Ghost-node second-derivative stencil at the right mass-conserving Robin boundary $\rho = 1$
(using $\mathcal{U}_{N} = \mathcal{U}_{N-2} - 2 h \mathcal{U}_{N-1} L L'$):
$\frac{2 \mathcal{U}_{N-2} - 2 h \mathcal{U}_{N-1} L L' - 2 \mathcal{U}_{N-1}}{h^2}$. -/
noncomputable def rightGhostStencil (uPrev uLast L L' h : ℝ) : ℝ :=
  (uPrev - 2 * h * uLast * L * L' - 2 * uLast + uPrev) / h ^ 2

theorem rightGhostStencil_def (uPrev uLast L L' h : ℝ) :
    rightGhostStencil uPrev uLast L L' h =
      (uPrev - 2 * h * uLast * L * L' - 2 * uLast + uPrev) / h ^ 2 := by rfl

/-- Semidiscrete ODE right-hand side for the Landau-transformed Fisher–KPP system on a uniform
$N$-node grid ($N \ge 2$) with spacing $\delta \rho = 1 / (N - 1)$, left Neumann ghost node at
$i = 0$, central differences on $0 < i < N - 1$, and right mass-conserving ghost node at
$i = N - 1$ with boundary velocity $\mathrm{d}L / \mathrm{d}t = f(\mathcal{U}_{N-1})$. -/
noncomputable def landauSemidiscreteRHS (f : ℝ → ℝ) {N : ℕ} (hN : 2 ≤ N)
    (U : Fin N → ℝ) (L : ℝ) (i : Fin N) : ℝ :=
  let h := meshStep N
  let ρ := meshNode N i
  let uLast := U ⟨N - 1, Nat.sub_lt (by omega) (by omega)⟩
  let dLdt := f uLast
  if _ : i.val = 0 then
    (1 / L ^ 2) * leftGhostStencil (U i) (U ⟨1, by omega⟩) h + U i * (1 - U i)
  else if _ : i.val = N - 1 then
    (1 / L ^ 2) * rightGhostStencil (U ⟨N - 2, by omega⟩) (U i) L dLdt h +
      dLdt * (ρ / L) * (-U i * L * dLdt) + U i * (1 - U i)
  else
    let uPrev := U ⟨i.val - 1, by omega⟩
    let uNext := U ⟨i.val + 1, by omega⟩
    (1 / L ^ 2) * ((uNext - 2 * U i + uPrev) / h ^ 2) +
      dLdt * (ρ / L) * ((uNext - uPrev) / (2 * h)) + U i * (1 - U i)

theorem landauSemidiscreteRHS_def (f : ℝ → ℝ) {N : ℕ} (hN : 2 ≤ N)
    (U : Fin N → ℝ) (L : ℝ) (i : Fin N) :
    landauSemidiscreteRHS f hN U L i =
      let h := meshStep N
      let ρ := meshNode N i
      let uLast := U ⟨N - 1, Nat.sub_lt (by omega) (by omega)⟩
      let dLdt := f uLast
      if _ : i.val = 0 then
        (1 / L ^ 2) * leftGhostStencil (U i) (U ⟨1, by omega⟩) h + U i * (1 - U i)
      else if _ : i.val = N - 1 then
        (1 / L ^ 2) * rightGhostStencil (U ⟨N - 2, by omega⟩) (U i) L dLdt h +
          dLdt * (ρ / L) * (-U i * L * dLdt) + U i * (1 - U i)
      else
        let uPrev := U ⟨i.val - 1, by omega⟩
        let uNext := U ⟨i.val + 1, by omega⟩
        (1 / L ^ 2) * ((uNext - 2 * U i + uPrev) / h ^ 2) +
          dLdt * (ρ / L) * ((uNext - uPrev) / (2 * h)) + U i * (1 - U i) := by rfl

/-- The uniform carrying-capacity profile $\mathcal{U}_i \equiv 1$ is an exact equilibrium of the
semidiscrete ODE system for every $N \ge 2$, $L > 0$, and boundary velocity function $f$ with
$f(1) = 0$. -/
theorem landauSemidiscreteRHS_const_one {f : ℝ → ℝ} (hf1 : f 1 = 0)
    {N : ℕ} (hN : 2 ≤ N) {L : ℝ} (hLpos : 0 < L) (i : Fin N) :
    landauSemidiscreteRHS f hN (fun _ ↦ 1) L i = 0 := by
  have hLne : L ≠ 0 := ne_of_gt hLpos
  unfold landauSemidiscreteRHS
  dsimp only [leftGhostStencil, rightGhostStencil]
  split_ifs
  · simp
  · rw [hf1]
    field_simp [hLne]
    ring
  · rw [hf1]
    field_simp [hLne]
    ring

/-! ### Exactness on quadratic polynomials -/

private lemma hasDerivAt_quadratic (a b c ρ : ℝ) :
    HasDerivAt (fun r ↦ a * r ^ 2 + b * r + c) (2 * a * ρ + b) ρ := by
  have h1 : HasDerivAt (fun r : ℝ ↦ a * r ^ 2) (a * (2 * ρ)) ρ := by
    simpa using (hasDerivAt_pow 2 ρ).const_mul a
  have h2 : HasDerivAt (fun r : ℝ ↦ b * r) b ρ := by
    simpa using (hasDerivAt_id ρ).const_mul b
  convert (h1.add h2).add_const c using 1
  ring

private lemma deriv_quadratic (a b c ρ : ℝ) :
    deriv (fun r ↦ a * r ^ 2 + b * r + c) ρ = 2 * a * ρ + b :=
  (hasDerivAt_quadratic a b c ρ).deriv

private lemma deriv_deriv_quadratic (a b c ρ : ℝ) :
    deriv (deriv (fun r ↦ a * r ^ 2 + b * r + c)) ρ = 2 * a := by
  have heq : deriv (fun r ↦ a * r ^ 2 + b * r + c) = fun r ↦ 2 * a * r + b := by
    funext r
    exact deriv_quadratic a b c r
  rw [heq]
  have h : HasDerivAt (fun r : ℝ ↦ 2 * a * r + b) (2 * a) ρ := by
    simpa using ((hasDerivAt_id ρ).const_mul (2 * a)).add_const b
  exact h.deriv

/-- The central first finite-difference operator is exact on every quadratic polynomial
$g(\rho) = a \rho^2 + b \rho + c$ for any $h \neq 0$, matching `deriv g ρ`. -/
theorem fdDeriv1_quadratic (a b c ρ h : ℝ) (hh : h ≠ 0) :
    let g : ℝ → ℝ := fun r ↦ a * r ^ 2 + b * r + c
    fdDeriv1 g ρ h = deriv g ρ := by
  intro g
  rw [deriv_quadratic]
  dsimp only [fdDeriv1, g]
  field_simp [hh]
  ring

/-- The central second finite-difference operator is exact on every quadratic polynomial
$g(\rho) = a \rho^2 + b \rho + c$ for any $h \neq 0$, matching `deriv (deriv g) ρ`. -/
theorem fdDeriv2_quadratic (a b c ρ h : ℝ) (hh : h ≠ 0) :
    let g : ℝ → ℝ := fun r ↦ a * r ^ 2 + b * r + c
    fdDeriv2 g ρ h = deriv (deriv g) ρ := by
  intro g
  rw [deriv_deriv_quadratic]
  dsimp only [fdDeriv2, g]
  field_simp [hh]
  ring

/-- For a quadratic polynomial $g(\rho) = a \rho^2 + b \rho + c$ satisfying the left Neumann
condition $g'(0) = 0$, the left ghost-node stencil equals $g''(0)$ exactly for every $h \neq 0$. -/
theorem leftGhostStencil_quadratic (a b c h : ℝ) (hh : h ≠ 0)
    (hbc : deriv (fun r ↦ a * r ^ 2 + b * r + c) 0 = 0) :
    let g : ℝ → ℝ := fun r ↦ a * r ^ 2 + b * r + c
    leftGhostStencil (g 0) (g h) h = deriv (deriv g) 0 := by
  intro g
  have hb : b = 0 := by
    rw [deriv_quadratic] at hbc
    linarith
  rw [deriv_deriv_quadratic]
  dsimp only [leftGhostStencil, g]
  subst hb
  field_simp [hh]
  ring

/-- For a quadratic polynomial $g(\rho) = a \rho^2 + b \rho + c$ satisfying the right
mass-conserving boundary condition $g'(1) = -g(1)\, L L'$, the right ghost-node stencil equals
$g''(1)$ exactly for every $h \neq 0$. -/
theorem rightGhostStencil_quadratic (a b c L L' h : ℝ) (hh : h ≠ 0)
    (hbc : deriv (fun r ↦ a * r ^ 2 + b * r + c) 1 = -(a * 1 ^ 2 + b * 1 + c) * L * L') :
    let g : ℝ → ℝ := fun r ↦ a * r ^ 2 + b * r + c
    rightGhostStencil (g (1 - h)) (g 1) L L' h = deriv (deriv g) 1 := by
  intro g
  rw [deriv_quadratic] at hbc
  rw [deriv_deriv_quadratic]
  dsimp only [rightGhostStencil, g]
  have h1 : a * 1 ^ 2 + b * 1 + c = a + b + c := by ring
  rw [h1] at hbc ⊢
  have hLL' : -(a + b + c) * L * L' = 2 * a + b := by linarith
  have hnum :
      (a * (1 - h) ^ 2 + b * (1 - h) + c) - 2 * h * (a + b + c) * L * L' -
        2 * (a + b + c) + (a * (1 - h) ^ 2 + b * (1 - h) + c) =
      2 * a * h ^ 2 := by
    have hmul : 2 * h * (-(a + b + c) * L * L') = 2 * h * (2 * a + b) := by rw [hLL']
    linarith [mul_assoc (2 * h) (a + b + c) (L * L')]
  rw [hnum]
  field_simp [hh]

/-! ### Second-order Taylor truncation error bounds -/

/-- Second-order truncation error for the central first difference: if $g$ is $C^3$ on
$[\rho - h, \rho + h]$ with $h > 0$ and $|g'''(\xi)| \le M_3$ on $[\rho - h, \rho + h]$, then
$|D_1 g(\rho; h) - g'(\rho)| \le (M_3 / 6) h^2$. -/
theorem abs_fdDeriv1_sub_deriv_le {g : ℝ → ℝ} {ρ h M₃ : ℝ} (hh : 0 < h)
    (hg : ContDiffOn ℝ 3 g (Set.Icc (ρ - h) (ρ + h)))
    (hM : ∀ ξ ∈ Set.Icc (ρ - h) (ρ + h), |iteratedDeriv 3 g ξ| ≤ M₃) :
    |fdDeriv1 g ρ h - deriv g ρ| ≤ (M₃ / 6) * h ^ 2 := by
  have hsubR : Set.uIcc ρ (ρ + h) ⊆ Set.Icc (ρ - h) (ρ + h) := by
    rw [Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc_left (by linarith)
  have hsubL : Set.uIcc ρ (ρ - h) ⊆ Set.Icc (ρ - h) (ρ + h) := by
    rw [Set.uIcc_of_ge (by linarith)]
    exact Set.Icc_subset_Icc_right (by linarith)
  have hgR : ContDiffOn ℝ ((2 : ℕ) + 1) g (Set.uIcc ρ (ρ + h)) := by
    convert hg.mono hsubR using 1
    norm_cast
  have hgL : ContDiffOn ℝ ((2 : ℕ) + 1) g (Set.uIcc ρ (ρ - h)) := by
    convert hg.mono hsubL using 1
    norm_cast
  have hneR : ρ ≠ ρ + h := by linarith
  have hneL : ρ ≠ ρ - h := by linarith
  obtain ⟨ξ₁, hξ₁_mem, hR⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hneR hgR
  obtain ⟨ξ₂, hξ₂_mem, hL⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hneL hgL
  have hρ_in_Ioo : ρ ∈ Set.Ioo (ρ - h) (ρ + h) := ⟨by linarith, by linarith⟩
  have hnhds : Set.Icc (ρ - h) (ρ + h) ∈ nhds ρ := Icc_mem_nhds hρ_in_Ioo.1 hρ_in_Ioo.2
  have hgAt2 : ContDiffAt ℝ 2 g ρ := (hg.of_le (by decide)).contDiffAt hnhds
  have hgAt1 : ContDiffAt ℝ 1 g ρ := (hg.of_le (by decide)).contDiffAt hnhds
  have hid1R : iteratedDerivWithin 1 g (Set.uIcc ρ (ρ + h)) ρ = deriv g ρ := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hneR) hgAt1
      Set.left_mem_uIcc, iteratedDeriv_one]
  have hid1L : iteratedDerivWithin 1 g (Set.uIcc ρ (ρ - h)) ρ = deriv g ρ := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hneL) hgAt1
      Set.left_mem_uIcc, iteratedDeriv_one]
  have hid2R : iteratedDerivWithin 2 g (Set.uIcc ρ (ρ + h)) ρ = iteratedDeriv 2 g ρ :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hneR) hgAt2 Set.left_mem_uIcc
  have hid2L : iteratedDerivWithin 2 g (Set.uIcc ρ (ρ - h)) ρ = iteratedDeriv 2 g ρ :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hneL) hgAt2 Set.left_mem_uIcc
  have hTR : taylorWithinEval g 2 (Set.uIcc ρ (ρ + h)) ρ (ρ + h) =
      g ρ + h * deriv g ρ + (h ^ 2 / 2) * iteratedDeriv 2 g ρ := by
    simp only [taylorWithinEval_succ, taylor_within_zero_eval, Nat.factorial, Nat.cast_one,
      Nat.cast_mul, smul_eq_mul, add_sub_cancel_left, hid1R, hid2R]
    ring
  have hTL : taylorWithinEval g 2 (Set.uIcc ρ (ρ - h)) ρ (ρ - h) =
      g ρ - h * deriv g ρ + (h ^ 2 / 2) * iteratedDeriv 2 g ρ := by
    simp only [taylorWithinEval_succ, taylor_within_zero_eval, Nat.factorial, Nat.cast_one,
      Nat.cast_mul, smul_eq_mul, sub_sub_cancel_left, hid1L, hid2L]
    ring
  rw [hTR] at hR
  rw [hTL] at hL
  have hdiff : fdDeriv1 g ρ h - deriv g ρ =
      (iteratedDeriv 3 g ξ₁ + iteratedDeriv 3 g ξ₂) / 12 * h ^ 2 := by
    have hfac : ((Nat.factorial (2 + 1) : ℕ) : ℝ) = 6 := by norm_num [Nat.factorial]
    have hR' : g (ρ + h) = g ρ + h * deriv g ρ + (h ^ 2 / 2) * iteratedDeriv 2 g ρ +
        iteratedDeriv 3 g ξ₁ * h ^ 3 / 6 := by
      have hsub : ρ + h - ρ = h := by ring
      rw [hfac, hsub] at hR
      linarith
    have hL' : g (ρ - h) = g ρ - h * deriv g ρ + (h ^ 2 / 2) * iteratedDeriv 2 g ρ -
        iteratedDeriv 3 g ξ₂ * h ^ 3 / 6 := by
      have hsub : ρ - h - ρ = -h := by ring
      rw [hfac, hsub] at hL
      linarith [show (-h) ^ 3 = -h ^ 3 by ring]
    have hhne : h ≠ 0 := ne_of_gt hh
    simp only [fdDeriv1, hR', hL']
    field_simp [hhne]
    ring
  have hξ₁_Icc : ξ₁ ∈ Set.Icc (ρ - h) (ρ + h) := hsubR (Set.Ioo_subset_Icc_self hξ₁_mem)
  have hξ₂_Icc : ξ₂ ∈ Set.Icc (ρ - h) (ρ + h) := hsubL (Set.Ioo_subset_Icc_self hξ₂_mem)
  have hbound1 : |iteratedDeriv 3 g ξ₁| ≤ M₃ := hM ξ₁ hξ₁_Icc
  have hbound2 : |iteratedDeriv 3 g ξ₂| ≤ M₃ := hM ξ₂ hξ₂_Icc
  rw [hdiff, abs_mul, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ h ^ 2),
    abs_of_pos (by norm_num : (0 : ℝ) < 12)]
  have htri : |iteratedDeriv 3 g ξ₁ + iteratedDeriv 3 g ξ₂| ≤ 2 * M₃ :=
    (abs_add_le _ _).trans (by linarith)
  have hdiv : |iteratedDeriv 3 g ξ₁ + iteratedDeriv 3 g ξ₂| / 12 ≤ M₃ / 6 := by linarith
  exact mul_le_mul_of_nonneg_right hdiv (by positivity)

/-- Second-order truncation error for the central second difference: if $g$ is $C^4$ on
$[\rho - h, \rho + h]$ with $h > 0$ and $|g^{(4)}(\xi)| \le M_4$ on $[\rho - h, \rho + h]$, then
$|D_2 g(\rho; h) - g''(\rho)| \le (M_4 / 12) h^2$. -/
theorem abs_fdDeriv2_sub_deriv_le {g : ℝ → ℝ} {ρ h M₄ : ℝ} (hh : 0 < h)
    (hg : ContDiffOn ℝ 4 g (Set.Icc (ρ - h) (ρ + h)))
    (hM : ∀ ξ ∈ Set.Icc (ρ - h) (ρ + h), |iteratedDeriv 4 g ξ| ≤ M₄) :
    |fdDeriv2 g ρ h - deriv (deriv g) ρ| ≤ (M₄ / 12) * h ^ 2 := by
  have hsubR : Set.uIcc ρ (ρ + h) ⊆ Set.Icc (ρ - h) (ρ + h) := by
    rw [Set.uIcc_of_le (by linarith)]
    exact Set.Icc_subset_Icc_left (by linarith)
  have hsubL : Set.uIcc ρ (ρ - h) ⊆ Set.Icc (ρ - h) (ρ + h) := by
    rw [Set.uIcc_of_ge (by linarith)]
    exact Set.Icc_subset_Icc_right (by linarith)
  have hgR : ContDiffOn ℝ ((3 : ℕ) + 1) g (Set.uIcc ρ (ρ + h)) := by
    convert hg.mono hsubR using 1
    norm_cast
  have hgL : ContDiffOn ℝ ((3 : ℕ) + 1) g (Set.uIcc ρ (ρ - h)) := by
    convert hg.mono hsubL using 1
    norm_cast
  have hneR : ρ ≠ ρ + h := by linarith
  have hneL : ρ ≠ ρ - h := by linarith
  obtain ⟨ξ₁, hξ₁_mem, hR⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hneR hgR
  obtain ⟨ξ₂, hξ₂_mem, hL⟩ := taylor_mean_remainder_lagrange_iteratedDeriv hneL hgL
  have hρ_in_Ioo : ρ ∈ Set.Ioo (ρ - h) (ρ + h) := ⟨by linarith, by linarith⟩
  have hnhds : Set.Icc (ρ - h) (ρ + h) ∈ nhds ρ := Icc_mem_nhds hρ_in_Ioo.1 hρ_in_Ioo.2
  have hgAt3 : ContDiffAt ℝ 3 g ρ := (hg.of_le (by decide)).contDiffAt hnhds
  have hgAt2 : ContDiffAt ℝ 2 g ρ := (hg.of_le (by decide)).contDiffAt hnhds
  have hgAt1 : ContDiffAt ℝ 1 g ρ := (hg.of_le (by decide)).contDiffAt hnhds
  have hid1R : iteratedDerivWithin 1 g (Set.uIcc ρ (ρ + h)) ρ = deriv g ρ := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hneR) hgAt1
      Set.left_mem_uIcc, iteratedDeriv_one]
  have hid1L : iteratedDerivWithin 1 g (Set.uIcc ρ (ρ - h)) ρ = deriv g ρ := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hneL) hgAt1
      Set.left_mem_uIcc, iteratedDeriv_one]
  have hid2R : iteratedDerivWithin 2 g (Set.uIcc ρ (ρ + h)) ρ = deriv (deriv g) ρ := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hneR) hgAt2
      Set.left_mem_uIcc, iteratedDeriv_succ, iteratedDeriv_one]
  have hid2L : iteratedDerivWithin 2 g (Set.uIcc ρ (ρ - h)) ρ = deriv (deriv g) ρ := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hneL) hgAt2
      Set.left_mem_uIcc, iteratedDeriv_succ, iteratedDeriv_one]
  have hid3R : iteratedDerivWithin 3 g (Set.uIcc ρ (ρ + h)) ρ = iteratedDeriv 3 g ρ :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hneR) hgAt3 Set.left_mem_uIcc
  have hid3L : iteratedDerivWithin 3 g (Set.uIcc ρ (ρ - h)) ρ = iteratedDeriv 3 g ρ :=
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc hneL) hgAt3 Set.left_mem_uIcc
  have hTR : taylorWithinEval g 3 (Set.uIcc ρ (ρ + h)) ρ (ρ + h) =
      g ρ + h * deriv g ρ + (h ^ 2 / 2) * deriv (deriv g) ρ +
        (h ^ 3 / 6) * iteratedDeriv 3 g ρ := by
    simp only [taylorWithinEval_succ, taylor_within_zero_eval, Nat.factorial, Nat.cast_one,
      Nat.cast_mul, Nat.cast_ofNat, smul_eq_mul, add_sub_cancel_left, hid1R, hid2R, hid3R]
    ring
  have hTL : taylorWithinEval g 3 (Set.uIcc ρ (ρ - h)) ρ (ρ - h) =
      g ρ - h * deriv g ρ + (h ^ 2 / 2) * deriv (deriv g) ρ -
        (h ^ 3 / 6) * iteratedDeriv 3 g ρ := by
    simp only [taylorWithinEval_succ, taylor_within_zero_eval, Nat.factorial, Nat.cast_one,
      Nat.cast_mul, Nat.cast_ofNat, smul_eq_mul, sub_sub_cancel_left, hid1L, hid2L, hid3L]
    ring
  rw [hTR] at hR
  rw [hTL] at hL
  have hdiff : fdDeriv2 g ρ h - deriv (deriv g) ρ =
      (iteratedDeriv 4 g ξ₁ + iteratedDeriv 4 g ξ₂) / 24 * h ^ 2 := by
    have hfac : ((Nat.factorial (3 + 1) : ℕ) : ℝ) = 24 := by norm_num [Nat.factorial]
    have hR' : g (ρ + h) = g ρ + h * deriv g ρ + (h ^ 2 / 2) * deriv (deriv g) ρ +
        (h ^ 3 / 6) * iteratedDeriv 3 g ρ + iteratedDeriv 4 g ξ₁ * h ^ 4 / 24 := by
      have hsub : ρ + h - ρ = h := by ring
      rw [hfac, hsub] at hR
      linarith
    have hL' : g (ρ - h) = g ρ - h * deriv g ρ + (h ^ 2 / 2) * deriv (deriv g) ρ -
        (h ^ 3 / 6) * iteratedDeriv 3 g ρ + iteratedDeriv 4 g ξ₂ * h ^ 4 / 24 := by
      have hsub : ρ - h - ρ = -h := by ring
      rw [hfac, hsub] at hL
      linarith [show (-h) ^ 4 = h ^ 4 by ring]
    have hhne : h ≠ 0 := ne_of_gt hh
    simp only [fdDeriv2, hR', hL']
    field_simp [hhne]
    ring
  have hξ₁_Icc : ξ₁ ∈ Set.Icc (ρ - h) (ρ + h) := hsubR (Set.Ioo_subset_Icc_self hξ₁_mem)
  have hξ₂_Icc : ξ₂ ∈ Set.Icc (ρ - h) (ρ + h) := hsubL (Set.Ioo_subset_Icc_self hξ₂_mem)
  have hbound1 : |iteratedDeriv 4 g ξ₁| ≤ M₄ := hM ξ₁ hξ₁_Icc
  have hbound2 : |iteratedDeriv 4 g ξ₂| ≤ M₄ := hM ξ₂ hξ₂_Icc
  rw [hdiff, abs_mul, abs_div, abs_of_nonneg (by positivity : (0 : ℝ) ≤ h ^ 2),
    abs_of_pos (by norm_num : (0 : ℝ) < 24)]
  have htri : |iteratedDeriv 4 g ξ₁ + iteratedDeriv 4 g ξ₂| ≤ 2 * M₄ :=
    (abs_add_le _ _).trans (by linarith)
  have hdiv : |iteratedDeriv 4 g ξ₁ + iteratedDeriv 4 g ξ₂| / 24 ≤ M₄ / 12 := by linarith
  exact mul_le_mul_of_nonneg_right hdiv (by positivity)

end FiniteDifferenceDiscretization

end Papers.arxiv_2607_02779
