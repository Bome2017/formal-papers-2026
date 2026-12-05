module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsuyoshi Yoneda, "Vortex Stretching in the
   Navier-Stokes Equations and Information Dissipation in Diffusion Models: A Reformulation from
   a Partial Differential Equation Viewpoint", arXiv:2602.01071,
   https://arxiv.org/abs/2602.01071. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.AxisymmetricEuler
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Axisymmetric Vorticity Equation and Fokker-Planck Reformulation

Formalization of the axisymmetric $z$-vorticity equation with viscosity and its reformulation as
a two-dimensional Fokker-Planck equation with reaction and external forcing, following Tsuyoshi
Yoneda, *Vortex Stretching in the Navier-Stokes Equations and Information Dissipation in Diffusion
Models: A Reformulation from a Partial Differential Equation Viewpoint* (`arXiv:2602.01071`,
Section "Axisymmetric vorticity equation with viscosity").

## Main declarations

* `partialR2`, `partialZ2`, `partialR2_eq_partialRho`, `partialZ2_eq_partialZ`, `partialT3`,
  `partialR3`, `partialZ3`, `partialRR3`, `partialZZ3`: meridional and spatiotemporal partial
  derivatives on $\mathbb{R}^2 \to \mathbb{R}$ and $\mathbb{R}^3 \to \mathbb{R}$.
* `IsCylindricalDivFreeAt`, `isCylindricalDivFreeAt_iff_deriv_add`,
  `isCylindricalDivFreeAt_iff_isAxisymmetricDivergenceFreeAt`,
  `isCylindricalDivFreeAt_iff_pointwiseDiv_axisymmetricVecField`: cylindrical divergence-free
  condition for steady axisymmetric velocity fields and equivalence with `TauCeti.PDE` axisymmetric
  and 3D pointwise divergence on `IncompressibleNavierStokes.Vec3`.
* `IsAxisymmetricVorticityEqAt`, `IsFokkerPlanckReactionAt`: pointwise predicates for the
  axisymmetric $z$-vorticity transport-stretching-diffusion equation and the 2D Fokker-Planck
  equation with reaction and forcing.
* `effectiveDriftR`, `effectiveDriftZ`, `effectiveReaction`, `effectiveReactionVel`,
  `effectiveForcing`, `paperRawReaction`: effective Fokker-Planck drift, reaction, and forcing
  coefficients.
* `effectiveReaction_eq_effectiveReactionVel`, `axisymmetricVorticityEq_iff_fokkerPlanckReaction`,
  `axisymmetricVorticityEq_iff_fokkerPlanckReaction_divFree`: exact pointwise equivalences between
  the axisymmetric $z$-vorticity equation and the Fokker-Planck reaction-forcing equation.
* `burgersUr`, `burgersUz`, `isCylindricalDivFreeAt_burgers`,
  `pointwiseDiv_axisymmetricVecField_burgers`, `effectiveForcing_burgers_eq_zero`,
  `burgersVorticityExact`, `isAxisymmetricVorticityEqAt_burgersVorticityExact`,
  `exists_counterexample_paperRawReaction`, `witness_vorticityFokkerPlanck_nonzeroForcing`:
  Burgers-type strain field, exact exponential vorticity solution, counterexample to the raw
  reaction formula containing $+\nu / r^2$, and non-vacuity shear-flow witness with $F \neq 0$.

## Source correspondence

* Source: `main.tex`, Section "Axisymmetric vorticity equation with
  viscosity".

## Formalization Notes

* In `arXiv:2602.01071`, when rewriting the axisymmetric $z$-vorticity equation in Fokker-Planck
  form with effective radial drift $B_r(r, z) = U_r(r, z) - \nu / r$ and axial drift
  $B_z(r, z) = U_z(r, z)$, the reaction coefficient is written in terms of $(B_r, B_z)$ as
  $S = \partial_r B_r + 2\,\partial_z B_z + \nu / r^2$. Because
  $\partial_r B_r = \partial_r U_r + \nu / r^2$, the exact reaction coefficient is
  $S = \partial_r B_r + 2\,\partial_z B_z = \partial_r U_r + 2\,\partial_z U_z + \nu / r^2$
  (without adding a second $+\nu / r^2$ to $\partial_r B_r$). This discrepancy is verified on the
  Burgers-type strain field by `exists_counterexample_paperRawReaction`.
-/

@[expose] public section
noncomputable section

namespace Papers.arxiv_2602_01071

open IncompressibleNavierStokes TauCeti.PDE

/-! ### 1. Meridional and spatiotemporal partial derivatives -/

/-- Radial partial derivative $\partial_r g(r, z)$ of $g : \mathbb{R}^2 \to \mathbb{R}$. -/
def partialR2 (g : ℝ × ℝ → ℝ) (r z : ℝ) : ℝ := partialRho g (r, z)

theorem partialR2_def (g : ℝ × ℝ → ℝ) (r z : ℝ) :
    partialR2 g r z = deriv (fun r' ↦ g (r', z)) r := rfl

@[simp, grind =]
theorem partialR2_apply (g : ℝ × ℝ → ℝ) (r z : ℝ) :
    partialR2 g r z = deriv (fun r' ↦ g (r', z)) r := rfl

/-- Identification of `partialR2` with `TauCeti.PDE.partialRho`. -/
theorem partialR2_eq_partialRho (g : ℝ × ℝ → ℝ) (r z : ℝ) :
    partialR2 g r z = partialRho g (r, z) := rfl

/-- Axial partial derivative $\partial_z g(r, z)$ of $g : \mathbb{R}^2 \to \mathbb{R}$. -/
def partialZ2 (g : ℝ × ℝ → ℝ) (r z : ℝ) : ℝ := partialZ g (r, z)

theorem partialZ2_def (g : ℝ × ℝ → ℝ) (r z : ℝ) :
    partialZ2 g r z = deriv (fun z' ↦ g (r, z')) z := rfl

@[simp, grind =]
theorem partialZ2_apply (g : ℝ × ℝ → ℝ) (r z : ℝ) :
    partialZ2 g r z = deriv (fun z' ↦ g (r, z')) z := rfl

/-- Identification of `partialZ2` with `TauCeti.PDE.partialZ`. -/
theorem partialZ2_eq_partialZ (g : ℝ × ℝ → ℝ) (r z : ℝ) :
    partialZ2 g r z = partialZ g (r, z) := rfl

/-- Time partial derivative $\partial_t f(t, r, z)$ of $f : \mathbb{R}^3 \to \mathbb{R}$. -/
def partialT3 (f : ℝ × ℝ × ℝ → ℝ) (t r z : ℝ) : ℝ := deriv (fun t' ↦ f (t', r, z)) t

theorem partialT3_def (f : ℝ × ℝ × ℝ → ℝ) (t r z : ℝ) :
    partialT3 f t r z = deriv (fun t' ↦ f (t', r, z)) t := rfl

@[simp, grind =]
theorem partialT3_apply (f : ℝ × ℝ × ℝ → ℝ) (t r z : ℝ) :
    partialT3 f t r z = deriv (fun t' ↦ f (t', r, z)) t := rfl

/-- Radial partial derivative $\partial_r f(t, r, z)$ of $f : \mathbb{R}^3 \to \mathbb{R}$. -/
def partialR3 (f : ℝ × ℝ × ℝ → ℝ) (t r z : ℝ) : ℝ := deriv (fun r' ↦ f (t, r', z)) r

theorem partialR3_def (f : ℝ × ℝ × ℝ → ℝ) (t r z : ℝ) :
    partialR3 f t r z = deriv (fun r' ↦ f (t, r', z)) r := rfl

@[simp, grind =]
theorem partialR3_apply (f : ℝ × ℝ × ℝ → ℝ) (t r z : ℝ) :
    partialR3 f t r z = deriv (fun r' ↦ f (t, r', z)) r := rfl

/-- Axial partial derivative $\partial_z f(t, r, z)$ of $f : \mathbb{R}^3 \to \mathbb{R}$. -/
def partialZ3 (f : ℝ × ℝ × ℝ → ℝ) (t r z : ℝ) : ℝ := deriv (fun z' ↦ f (t, r, z')) z

theorem partialZ3_def (f : ℝ × ℝ × ℝ → ℝ) (t r z : ℝ) :
    partialZ3 f t r z = deriv (fun z' ↦ f (t, r, z')) z := rfl

@[simp, grind =]
theorem partialZ3_apply (f : ℝ × ℝ × ℝ → ℝ) (t r z : ℝ) :
    partialZ3 f t r z = deriv (fun z' ↦ f (t, r, z')) z := rfl

/-- Second radial partial derivative $\partial_r^2 f(t, r, z)$ of
$f : \mathbb{R}^3 \to \mathbb{R}$. -/
def partialRR3 (f : ℝ × ℝ × ℝ → ℝ) (t r z : ℝ) : ℝ :=
  deriv (fun r' ↦ partialR3 f t r' z) r

theorem partialRR3_def (f : ℝ × ℝ × ℝ → ℝ) (t r z : ℝ) :
    partialRR3 f t r z = deriv (fun r' ↦ partialR3 f t r' z) r := rfl

@[simp, grind =]
theorem partialRR3_apply (f : ℝ × ℝ × ℝ → ℝ) (t r z : ℝ) :
    partialRR3 f t r z = deriv (fun r' ↦ deriv (fun r'' ↦ f (t, r'', z)) r') r := rfl

/-- Second axial partial derivative $\partial_z^2 f(t, r, z)$ of
$f : \mathbb{R}^3 \to \mathbb{R}$. -/
def partialZZ3 (f : ℝ × ℝ × ℝ → ℝ) (t r z : ℝ) : ℝ :=
  deriv (fun z' ↦ partialZ3 f t r z') z

theorem partialZZ3_def (f : ℝ × ℝ × ℝ → ℝ) (t r z : ℝ) :
    partialZZ3 f t r z = deriv (fun z' ↦ partialZ3 f t r z') z := rfl

@[simp, grind =]
theorem partialZZ3_apply (f : ℝ × ℝ × ℝ → ℝ) (t r z : ℝ) :
    partialZZ3 f t r z = deriv (fun z' ↦ deriv (fun z'' ↦ f (t, r, z'')) z') z := rfl

/-! ### 2. Cylindrical divergence-free condition -/

/-- Cylindrical divergence-free condition
$\frac{1}{r}\partial_r (r U_r) + \partial_z U_z = 0$ at $(r, z)$. -/
def IsCylindricalDivFreeAt (Ur Uz : ℝ × ℝ → ℝ) (r z : ℝ) : Prop :=
  r⁻¹ * deriv (fun r' ↦ r' * Ur (r', z)) r + partialZ2 Uz r z = 0

theorem isCylindricalDivFreeAt_def (Ur Uz : ℝ × ℝ → ℝ) (r z : ℝ) :
    IsCylindricalDivFreeAt Ur Uz r z =
      (r⁻¹ * deriv (fun r' ↦ r' * Ur (r', z)) r + partialZ2 Uz r z = 0) := rfl

@[simp, grind =]
theorem isCylindricalDivFreeAt_iff (Ur Uz : ℝ × ℝ → ℝ) (r z : ℝ) :
    IsCylindricalDivFreeAt Ur Uz r z ↔
      r⁻¹ * deriv (fun r' ↦ r' * Ur (r', z)) r + partialZ2 Uz r z = 0 := Iff.rfl

/-- Expansion of the cylindrical divergence-free condition off the axis ($r \neq 0$):
$\frac{1}{r}\partial_r(r U_r) + \partial_z U_z = 0 \iff
\partial_r U_r + \frac{U_r}{r} + \partial_z U_z = 0$. -/
theorem isCylindricalDivFreeAt_iff_deriv_add {Ur Uz : ℝ × ℝ → ℝ} {r z : ℝ}
    (hr : r ≠ 0) (hUr : DifferentiableAt ℝ (fun r' ↦ Ur (r', z)) r) :
    IsCylindricalDivFreeAt Ur Uz r z ↔
      partialR2 Ur r z + Ur (r, z) / r + partialZ2 Uz r z = 0 := by
  have hmul : HasDerivAt (fun r' ↦ r' * Ur (r', z))
      (1 * Ur (r, z) + r * deriv (fun r' ↦ Ur (r', z)) r) r :=
    (hasDerivAt_id r).mul hUr.hasDerivAt
  rw [isCylindricalDivFreeAt_iff, hmul.deriv, partialR2_def]
  have hdiv : r⁻¹ * (1 * Ur (r, z) + r * deriv (fun r' ↦ Ur (r', z)) r) =
      deriv (fun r' ↦ Ur (r', z)) r + Ur (r, z) / r := by
    field_simp [hr]
    ring
  rw [hdiv]

/-- Equivalence between `IsCylindricalDivFreeAt Ur Uz r z` and
`TauCeti.PDE.IsAxisymmetricDivergenceFreeAt Ur Uz (r, z)` off the symmetry axis ($r \neq 0$). -/
theorem isCylindricalDivFreeAt_iff_isAxisymmetricDivergenceFreeAt
    {Ur Uz : ℝ × ℝ → ℝ} {r z : ℝ}
    (hr : r ≠ 0) (hUr : DifferentiableAt ℝ (fun r' ↦ Ur (r', z)) r) :
    IsCylindricalDivFreeAt Ur Uz r z ↔
      IsAxisymmetricDivergenceFreeAt Ur Uz (r, z) := by
  rw [isCylindricalDivFreeAt_iff_deriv_add hr hUr, isAxisymmetricDivergenceFreeAt_iff]
  rfl

/-- Equivalence between 3D Cartesian pointwise divergence on `Vec3` and `IsCylindricalDivFreeAt`
for a swirl-free axisymmetric velocity field off the symmetry axis. -/
theorem isCylindricalDivFreeAt_iff_pointwiseDiv_axisymmetricVecField
    {Ur Uz : ℝ × ℝ → ℝ} {x : Vec3} (hρ : cylRadius x ≠ 0)
    (hUr : DifferentiableAt ℝ Ur (cylCoords x))
    (hUz : DifferentiableAt ℝ Uz (cylCoords x)) :
    pointwiseDiv (axisymmetricVecField Ur 0 Uz) x = 0 ↔
      IsCylindricalDivFreeAt Ur Uz (cylRadius x) (cylZ x) := by
  have h0 : DifferentiableAt ℝ (0 : ℝ × ℝ → ℝ) (cylCoords x) := differentiableAt_const 0
  have hUr_r : DifferentiableAt ℝ (fun r' ↦ Ur (r', cylZ x)) (cylRadius x) :=
    (hUr.hasFDerivAt.comp (cylRadius x)
      (hasFDerivAt_prodMk_left (cylRadius x) (cylZ x))).differentiableAt
  rw [pointwiseDiv_eq_zero_iff_axisymmetric hρ hUr h0 hUz]
  exact (isCylindricalDivFreeAt_iff_isAxisymmetricDivergenceFreeAt hρ hUr_r).symm

/-! ### 3. Axisymmetric vorticity and Fokker-Planck equations -/

/-- Axisymmetric $z$-vorticity equation with viscosity $\nu$ at $(t, r, z)$:
$\partial_t \omega_z + U_r \partial_r \omega_z + U_z \partial_z \omega_z =
\omega_z \partial_z U_z + \omega_r \partial_r U_z +
\nu (\partial_r^2 \omega_z + r^{-1} \partial_r \omega_z + \partial_z^2 \omega_z)$. -/
def IsAxisymmetricVorticityEqAt (ωz ωr : ℝ × ℝ × ℝ → ℝ) (Ur Uz : ℝ × ℝ → ℝ)
    (ν t r z : ℝ) : Prop :=
  partialT3 ωz t r z + Ur (r, z) * partialR3 ωz t r z + Uz (r, z) * partialZ3 ωz t r z =
    ωz (t, r, z) * partialZ2 Uz r z + ωr (t, r, z) * partialR2 Uz r z +
      ν * (partialRR3 ωz t r z + r⁻¹ * partialR3 ωz t r z + partialZZ3 ωz t r z)

theorem isAxisymmetricVorticityEqAt_def (ωz ωr : ℝ × ℝ × ℝ → ℝ) (Ur Uz : ℝ × ℝ → ℝ)
    (ν t r z : ℝ) :
    IsAxisymmetricVorticityEqAt ωz ωr Ur Uz ν t r z =
      (partialT3 ωz t r z + Ur (r, z) * partialR3 ωz t r z + Uz (r, z) * partialZ3 ωz t r z =
        ωz (t, r, z) * partialZ2 Uz r z + ωr (t, r, z) * partialR2 Uz r z +
          ν * (partialRR3 ωz t r z + r⁻¹ * partialR3 ωz t r z + partialZZ3 ωz t r z)) := rfl

@[simp, grind =]
theorem isAxisymmetricVorticityEqAt_iff (ωz ωr : ℝ × ℝ × ℝ → ℝ) (Ur Uz : ℝ × ℝ → ℝ)
    (ν t r z : ℝ) :
    IsAxisymmetricVorticityEqAt ωz ωr Ur Uz ν t r z ↔
      partialT3 ωz t r z + Ur (r, z) * partialR3 ωz t r z + Uz (r, z) * partialZ3 ωz t r z =
        ωz (t, r, z) * partialZ2 Uz r z + ωr (t, r, z) * partialR2 Uz r z +
          ν * (partialRR3 ωz t r z + r⁻¹ * partialR3 ωz t r z + partialZZ3 ωz t r z) := Iff.rfl

/-- Two-dimensional Fokker-Planck equation with drift $(B_r, B_z)$, viscosity $\nu$, reaction
$S$, and external forcing $F$ at $(t, r, z)$:
$\partial_t \rho = -\partial_r (B_r \rho) - \partial_z (B_z \rho) +
\nu (\partial_r^2 \rho + \partial_z^2 \rho) + S \rho + F$. -/
def IsFokkerPlanckReactionAt (ρ : ℝ × ℝ × ℝ → ℝ) (Br Bz S : ℝ × ℝ → ℝ)
    (F : ℝ × ℝ × ℝ → ℝ) (ν t r z : ℝ) : Prop :=
  partialT3 ρ t r z =
    -deriv (fun r' ↦ Br (r', z) * ρ (t, r', z)) r -
    deriv (fun z' ↦ Bz (r, z') * ρ (t, r, z')) z +
    ν * (partialRR3 ρ t r z + partialZZ3 ρ t r z) +
    S (r, z) * ρ (t, r, z) + F (t, r, z)

theorem isFokkerPlanckReactionAt_def (ρ : ℝ × ℝ × ℝ → ℝ) (Br Bz S : ℝ × ℝ → ℝ)
    (F : ℝ × ℝ × ℝ → ℝ) (ν t r z : ℝ) :
    IsFokkerPlanckReactionAt ρ Br Bz S F ν t r z =
      (partialT3 ρ t r z =
        -deriv (fun r' ↦ Br (r', z) * ρ (t, r', z)) r -
        deriv (fun z' ↦ Bz (r, z') * ρ (t, r, z')) z +
        ν * (partialRR3 ρ t r z + partialZZ3 ρ t r z) +
        S (r, z) * ρ (t, r, z) + F (t, r, z)) := rfl

@[simp, grind =]
theorem isFokkerPlanckReactionAt_iff (ρ : ℝ × ℝ × ℝ → ℝ) (Br Bz S : ℝ × ℝ → ℝ)
    (F : ℝ × ℝ × ℝ → ℝ) (ν t r z : ℝ) :
    IsFokkerPlanckReactionAt ρ Br Bz S F ν t r z ↔
      partialT3 ρ t r z =
        -deriv (fun r' ↦ Br (r', z) * ρ (t, r', z)) r -
        deriv (fun z' ↦ Bz (r, z') * ρ (t, r, z')) z +
        ν * (partialRR3 ρ t r z + partialZZ3 ρ t r z) +
        S (r, z) * ρ (t, r, z) + F (t, r, z) := Iff.rfl

/-! ### 4. Effective drift, reaction, and forcing -/

/-- Effective radial drift $B_r(r, z) = U_r(r, z) - \nu / r$. -/
def effectiveDriftR (Ur : ℝ × ℝ → ℝ) (ν : ℝ) (q : ℝ × ℝ) : ℝ := Ur q - ν / q.1

theorem effectiveDriftR_def (Ur : ℝ × ℝ → ℝ) (ν : ℝ) (q : ℝ × ℝ) :
    effectiveDriftR Ur ν q = Ur q - ν / q.1 := rfl

@[simp, grind =]
theorem effectiveDriftR_apply (Ur : ℝ × ℝ → ℝ) (ν : ℝ) (q : ℝ × ℝ) :
    effectiveDriftR Ur ν q = Ur q - ν / q.1 := rfl

/-- Effective axial drift $B_z(r, z) = U_z(r, z)$. -/
def effectiveDriftZ (Uz : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := Uz q

theorem effectiveDriftZ_def (Uz : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    effectiveDriftZ Uz q = Uz q := rfl

@[simp, grind =]
theorem effectiveDriftZ_apply (Uz : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    effectiveDriftZ Uz q = Uz q := rfl

/-- Exact effective reaction coefficient in terms of $(B_r, B_z)$:
$S(r, z) = \partial_r B_r(r, z) + 2\,\partial_z B_z(r, z)$. -/
def effectiveReaction (Br Bz : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  partialR2 Br q.1 q.2 + 2 * partialZ2 Bz q.1 q.2

theorem effectiveReaction_def (Br Bz : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    effectiveReaction Br Bz q = partialR2 Br q.1 q.2 + 2 * partialZ2 Bz q.1 q.2 := rfl

@[grind =]
theorem effectiveReaction_apply (Br Bz : ℝ × ℝ → ℝ) (q : ℝ × ℝ) :
    effectiveReaction Br Bz q = partialR2 Br q.1 q.2 + 2 * partialZ2 Bz q.1 q.2 := rfl

/-- Exact effective reaction coefficient in terms of $(U_r, U_z)$ and $\nu$:
$S(r, z) = \partial_r U_r(r, z) + 2\,\partial_z U_z(r, z) + \nu / r^2$. -/
def effectiveReactionVel (Ur Uz : ℝ × ℝ → ℝ) (ν : ℝ) (q : ℝ × ℝ) : ℝ :=
  partialR2 Ur q.1 q.2 + 2 * partialZ2 Uz q.1 q.2 + ν / q.1 ^ 2

theorem effectiveReactionVel_def (Ur Uz : ℝ × ℝ → ℝ) (ν : ℝ) (q : ℝ × ℝ) :
    effectiveReactionVel Ur Uz ν q =
      partialR2 Ur q.1 q.2 + 2 * partialZ2 Uz q.1 q.2 + ν / q.1 ^ 2 := rfl

@[grind =]
theorem effectiveReactionVel_apply (Ur Uz : ℝ × ℝ → ℝ) (ν : ℝ) (q : ℝ × ℝ) :
    effectiveReactionVel Ur Uz ν q =
      partialR2 Ur q.1 q.2 + 2 * partialZ2 Uz q.1 q.2 + ν / q.1 ^ 2 := rfl

/-- Effective forcing term $F(t, r, z) = \omega_r(t, r, z)\,\partial_r U_z(r, z)$. -/
def effectiveForcing (ωr : ℝ × ℝ × ℝ → ℝ) (Uz : ℝ × ℝ → ℝ) (x : ℝ × ℝ × ℝ) : ℝ :=
  ωr x * partialR2 Uz x.2.1 x.2.2

theorem effectiveForcing_def (ωr : ℝ × ℝ × ℝ → ℝ) (Uz : ℝ × ℝ → ℝ) (x : ℝ × ℝ × ℝ) :
    effectiveForcing ωr Uz x = ωr x * partialR2 Uz x.2.1 x.2.2 := rfl

@[grind =]
theorem effectiveForcing_apply (ωr : ℝ × ℝ × ℝ → ℝ) (Uz : ℝ × ℝ → ℝ) (x : ℝ × ℝ × ℝ) :
    effectiveForcing ωr Uz x = ωr x * partialR2 Uz x.2.1 x.2.2 := rfl

/-- Unrepaired reaction formula written in the source paper in terms of $(B_r, B_z)$:
$S_{\mathrm{raw}}(r, z) = \partial_r B_r(r, z) + 2\,\partial_z B_z(r, z) + \nu / r^2$. -/
def paperRawReaction (Br Bz : ℝ × ℝ → ℝ) (ν : ℝ) (q : ℝ × ℝ) : ℝ :=
  partialR2 Br q.1 q.2 + 2 * partialZ2 Bz q.1 q.2 + ν / q.1 ^ 2

theorem paperRawReaction_def (Br Bz : ℝ × ℝ → ℝ) (ν : ℝ) (q : ℝ × ℝ) :
    paperRawReaction Br Bz ν q =
      partialR2 Br q.1 q.2 + 2 * partialZ2 Bz q.1 q.2 + ν / q.1 ^ 2 := rfl

@[grind =]
theorem paperRawReaction_apply (Br Bz : ℝ × ℝ → ℝ) (ν : ℝ) (q : ℝ × ℝ) :
    paperRawReaction Br Bz ν q =
      partialR2 Br q.1 q.2 + 2 * partialZ2 Bz q.1 q.2 + ν / q.1 ^ 2 := rfl

/-! ### 5. Equivalence between axisymmetric vorticity and Fokker-Planck equations -/

private lemma hasDerivAt_effectiveDriftR {Ur : ℝ × ℝ → ℝ} {ν r z : ℝ} (hr : r ≠ 0)
    (hUr : DifferentiableAt ℝ (fun r' ↦ Ur (r', z)) r) :
    HasDerivAt (fun r' ↦ effectiveDriftR Ur ν (r', z))
      (partialR2 Ur r z + ν / r ^ 2) r := by
  have hinv : HasDerivAt (fun r' : ℝ ↦ ν / r') (-(ν / r ^ 2)) r := by
    have h1 := (hasDerivAt_inv hr).const_mul ν
    convert h1 using 1
    · ext r'; simp [div_eq_mul_inv]
    · ring
  have hsub := hUr.hasDerivAt.sub hinv
  convert hsub using 1
  · ext r'; rfl
  · rw [partialR2_def]; ring

/-- Exact identity relating `effectiveReaction` on `(effectiveDriftR Ur ν, Uz)` and
`effectiveReactionVel Ur Uz ν` off the axis ($r \neq 0$). -/
theorem effectiveReaction_eq_effectiveReactionVel {Ur Uz : ℝ × ℝ → ℝ} {ν r z : ℝ}
    (hr : r ≠ 0) (hUr : DifferentiableAt ℝ (fun r' ↦ Ur (r', z)) r) :
    effectiveReaction (effectiveDriftR Ur ν) Uz (r, z) =
      effectiveReactionVel Ur Uz ν (r, z) := by
  rw [effectiveReaction_def, effectiveReactionVel_def, partialR2_def]
  rw [(hasDerivAt_effectiveDriftR hr hUr).deriv]
  ring

/-- **Pointwise equivalence between the axisymmetric $z$-vorticity equation and the 2D
Fokker-Planck equation with reaction and forcing** off the symmetry axis ($r \neq 0$). -/
theorem axisymmetricVorticityEq_iff_fokkerPlanckReaction
    {ωz ωr : ℝ × ℝ × ℝ → ℝ} {Ur Uz : ℝ × ℝ → ℝ} {ν t r z : ℝ}
    (hr : r ≠ 0)
    (hUr : DifferentiableAt ℝ (fun r' ↦ Ur (r', z)) r)
    (hUz : DifferentiableAt ℝ (fun z' ↦ Uz (r, z')) z)
    (hωr : DifferentiableAt ℝ (fun r' ↦ ωz (t, r', z)) r)
    (hωz : DifferentiableAt ℝ (fun z' ↦ ωz (t, r, z')) z) :
    IsAxisymmetricVorticityEqAt ωz ωr Ur Uz ν t r z ↔
      IsFokkerPlanckReactionAt ωz (effectiveDriftR Ur ν) (effectiveDriftZ Uz)
        (effectiveReaction (effectiveDriftR Ur ν) Uz) (effectiveForcing ωr Uz) ν t r z := by
  have hBr_diff : DifferentiableAt ℝ (fun r' ↦ effectiveDriftR Ur ν (r', z)) r :=
    (hasDerivAt_effectiveDriftR hr hUr).differentiableAt
  have hprod_r : HasDerivAt (fun r' ↦ effectiveDriftR Ur ν (r', z) * ωz (t, r', z))
      (partialR2 (effectiveDriftR Ur ν) r z * ωz (t, r, z) +
        effectiveDriftR Ur ν (r, z) * partialR3 ωz t r z) r :=
    hBr_diff.hasDerivAt.mul hωr.hasDerivAt
  have hprod_z : HasDerivAt (fun z' ↦ effectiveDriftZ Uz (r, z') * ωz (t, r, z'))
      (partialZ2 Uz r z * ωz (t, r, z) + Uz (r, z) * partialZ3 ωz t r z) z :=
    hUz.hasDerivAt.mul hωz.hasDerivAt
  rw [isAxisymmetricVorticityEqAt_iff, isFokkerPlanckReactionAt_iff, hprod_r.deriv, hprod_z.deriv]
  simp only [effectiveDriftR_apply, effectiveReaction_apply, effectiveForcing_apply]
  have hdiv_r : (Ur (r, z) - ν / r) * partialR3 ωz t r z =
      Ur (r, z) * partialR3 ωz t r z - ν * (r⁻¹ * partialR3 ωz t r z) := by
    field_simp [hr]
  rw [hdiv_r]
  constructor
  · intro h
    linear_combination h
  · intro h
    linear_combination h

/-- **Divergence-free form of the equivalence**: when $(U_r, U_z)$ is cylindrically
divergence-free at $(r, z)$ ($r \neq 0$), the effective reaction coefficient simplifies to
$\partial_z U_z(r, z) - B_r(r, z) / r$. -/
theorem axisymmetricVorticityEq_iff_fokkerPlanckReaction_divFree
    {ωz ωr : ℝ × ℝ × ℝ → ℝ} {Ur Uz : ℝ × ℝ → ℝ} {ν t r z : ℝ}
    (hr : r ≠ 0)
    (hdiv : IsCylindricalDivFreeAt Ur Uz r z)
    (hUr : DifferentiableAt ℝ (fun r' ↦ Ur (r', z)) r)
    (hUz : DifferentiableAt ℝ (fun z' ↦ Uz (r, z')) z)
    (hωr : DifferentiableAt ℝ (fun r' ↦ ωz (t, r', z)) r)
    (hωz : DifferentiableAt ℝ (fun z' ↦ ωz (t, r, z')) z) :
    IsAxisymmetricVorticityEqAt ωz ωr Ur Uz ν t r z ↔
      IsFokkerPlanckReactionAt ωz (effectiveDriftR Ur ν) (effectiveDriftZ Uz)
        (fun q ↦ partialZ2 Uz q.1 q.2 - effectiveDriftR Ur ν q / q.1)
        (effectiveForcing ωr Uz) ν t r z := by
  rw [axisymmetricVorticityEq_iff_fokkerPlanckReaction hr hUr hUz hωr hωz]
  have hS : effectiveReaction (effectiveDriftR Ur ν) Uz (r, z) =
      partialZ2 Uz r z - effectiveDriftR Ur ν (r, z) / r := by
    rw [effectiveReaction_eq_effectiveReactionVel hr hUr, effectiveReactionVel_apply,
      effectiveDriftR_apply]
    have hdiv' := (isCylindricalDivFreeAt_iff_deriv_add hr hUr).mp hdiv
    have halg :
        partialR2 Ur r z + 2 * partialZ2 Uz r z + ν / r ^ 2 -
          (partialZ2 Uz r z - (Ur (r, z) - ν / r) / r) =
        partialR2 Ur r z + Ur (r, z) / r + partialZ2 Uz r z := by
      field_simp [hr]
      ring
    linarith
  simp only [isFokkerPlanckReactionAt_iff, hS]

/-! ### 6. Burgers-type strain field, exact solution, and reaction counterexample -/

/-- Radial component $U_r(r, z) = -a r$ of the Burgers-type axisymmetric strain field. -/
def burgersUr (a : ℝ) (q : ℝ × ℝ) : ℝ := -a * q.1

theorem burgersUr_def (a : ℝ) (q : ℝ × ℝ) : burgersUr a q = -a * q.1 := rfl

@[simp, grind =]
theorem burgersUr_apply (a : ℝ) (q : ℝ × ℝ) : burgersUr a q = -a * q.1 := rfl

/-- Axial component $U_z(r, z) = 2 a z$ of the Burgers-type axisymmetric strain field. -/
def burgersUz (a : ℝ) (q : ℝ × ℝ) : ℝ := 2 * a * q.2

theorem burgersUz_def (a : ℝ) (q : ℝ × ℝ) : burgersUz a q = 2 * a * q.2 := rfl

@[simp, grind =]
theorem burgersUz_apply (a : ℝ) (q : ℝ × ℝ) : burgersUz a q = 2 * a * q.2 := rfl

/-- The Burgers-type strain field $(U_r, U_z) = (-a r, 2 a z)$ satisfies the cylindrical
divergence-free condition off the axis ($r \neq 0$). -/
theorem isCylindricalDivFreeAt_burgers (a : ℝ) {r z : ℝ} (hr : r ≠ 0) :
    IsCylindricalDivFreeAt (burgersUr a) (burgersUz a) r z := by
  have hUr : DifferentiableAt ℝ (fun r' ↦ burgersUr a (r', z)) r := by
    simp only [burgersUr_apply]; fun_prop
  rw [isCylindricalDivFreeAt_iff_deriv_add hr hUr]
  have hdr : partialR2 (burgersUr a) r z = -a := by
    have h : HasDerivAt (fun r' : ℝ ↦ -a * r') (-a) r := by
      simpa using (hasDerivAt_id r).const_mul (-a)
    exact h.deriv
  have hdz : partialZ2 (burgersUz a) r z = 2 * a := by
    have h : HasDerivAt (fun z' : ℝ ↦ 2 * a * z') (2 * a) z := by
      simpa using (hasDerivAt_id z).const_mul (2 * a)
    exact h.deriv
  rw [hdr, hdz, burgersUr_apply]
  field_simp [hr]
  ring

/-- The Burgers-type strain field has vanishing 3D Cartesian pointwise divergence off the
symmetry axis on `Vec3`. -/
theorem pointwiseDiv_axisymmetricVecField_burgers (a : ℝ) {x : Vec3} (hρ : cylRadius x ≠ 0) :
    pointwiseDiv (axisymmetricVecField (burgersUr a) 0 (burgersUz a)) x = 0 := by
  have hUr : DifferentiableAt ℝ (burgersUr a) (cylCoords x) := by
    change DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ -a * q.1) (cylCoords x)
    fun_prop
  have hUz : DifferentiableAt ℝ (burgersUz a) (cylCoords x) := by
    change DifferentiableAt ℝ (fun q : ℝ × ℝ ↦ 2 * a * q.2) (cylCoords x)
    fun_prop
  rw [isCylindricalDivFreeAt_iff_pointwiseDiv_axisymmetricVecField hρ hUr hUz]
  exact isCylindricalDivFreeAt_burgers a hρ

/-- For the Burgers-type strain field $U_z(r, z) = 2 a z$, the effective forcing
$F = \omega_r \partial_r U_z$ vanishes identically. -/
theorem effectiveForcing_burgers_eq_zero (ωr : ℝ × ℝ × ℝ → ℝ) (a t r z : ℝ) :
    effectiveForcing ωr (burgersUz a) (t, r, z) = 0 := by
  rw [effectiveForcing_apply, partialR2_apply]
  change ωr (t, r, z) * deriv (fun _ : ℝ ↦ 2 * a * z) r = 0
  rw [deriv_const, mul_zero]

/-- Exact spatially uniform exponential vorticity solution $\omega_z(t, r, z) = e^{2 a t}$
associated with the Burgers-type strain field $(U_r, U_z) = (-a r, 2 a z)$ and $\omega_r = 0$. -/
def burgersVorticityExact (a : ℝ) (x : ℝ × ℝ × ℝ) : ℝ := Real.exp (2 * a * x.1)

theorem burgersVorticityExact_def (a : ℝ) (x : ℝ × ℝ × ℝ) :
    burgersVorticityExact a x = Real.exp (2 * a * x.1) := rfl

@[simp, grind =]
theorem burgersVorticityExact_apply (a : ℝ) (x : ℝ × ℝ × ℝ) :
    burgersVorticityExact a x = Real.exp (2 * a * x.1) := rfl

/-- The exact exponential vorticity $\omega_z(t, r, z) = e^{2 a t}$ satisfies both the
axisymmetric $z$-vorticity equation and the Fokker-Planck reaction-forcing equation (with the
exact `effectiveReaction`) for every $a, \nu, t, z \in \mathbb{R}$ and $r \neq 0$. -/
theorem isAxisymmetricVorticityEqAt_burgersVorticityExact (a ν t : ℝ) {r z : ℝ} (hr : r ≠ 0) :
    IsAxisymmetricVorticityEqAt (burgersVorticityExact a) 0 (burgersUr a) (burgersUz a) ν t r z ∧
      IsFokkerPlanckReactionAt (burgersVorticityExact a)
        (effectiveDriftR (burgersUr a) ν) (effectiveDriftZ (burgersUz a))
        (effectiveReaction (effectiveDriftR (burgersUr a) ν) (burgersUz a))
        (effectiveForcing 0 (burgersUz a)) ν t r z := by
  have hvort : IsAxisymmetricVorticityEqAt (burgersVorticityExact a) 0
      (burgersUr a) (burgersUz a) ν t r z := by
    rw [isAxisymmetricVorticityEqAt_iff]
    have hdt : partialT3 (burgersVorticityExact a) t r z = 2 * a * Real.exp (2 * a * t) := by
      rw [partialT3_apply]
      simp only [burgersVorticityExact_apply]
      have hlin : HasDerivAt (fun t' : ℝ ↦ 2 * a * t') (2 * a) t := by
        simpa using (hasDerivAt_id t).const_mul (2 * a)
      have hexp : HasDerivAt (fun t' : ℝ ↦ Real.exp (2 * a * t'))
          (Real.exp (2 * a * t) * (2 * a)) t :=
        (Real.hasDerivAt_exp (2 * a * t)).comp t hlin
      rw [hexp.deriv]; ring
    have hdr : partialR3 (burgersVorticityExact a) t r z = 0 := by
      rw [partialR3_apply]; simp
    have hdz : partialZ3 (burgersVorticityExact a) t r z = 0 := by
      rw [partialZ3_apply]; simp
    have hdrr : partialRR3 (burgersVorticityExact a) t r z = 0 := by
      rw [partialRR3_apply]; simp
    have hdzz : partialZZ3 (burgersVorticityExact a) t r z = 0 := by
      rw [partialZZ3_apply]; simp
    have hdzU : partialZ2 (burgersUz a) r z = 2 * a := by
      rw [partialZ2_apply]
      have hlin : HasDerivAt (fun z' : ℝ ↦ 2 * a * z') (2 * a) z := by
        simpa using (hasDerivAt_id z).const_mul (2 * a)
      exact hlin.deriv
    have hdrU : partialR2 (burgersUz a) r z = 0 := by
      rw [partialR2_apply]; simp
    rw [hdt, hdr, hdz, hdrr, hdzz, hdzU, hdrU, burgersVorticityExact_apply]
    simp only [Pi.zero_apply, add_zero, mul_zero]
    ring
  refine ⟨hvort, ?_⟩
  have hUr : DifferentiableAt ℝ (fun r' ↦ burgersUr a (r', z)) r := by
    simp only [burgersUr_apply]; fun_prop
  have hUz : DifferentiableAt ℝ (fun z' ↦ burgersUz a (r, z')) z := by
    simp only [burgersUz_apply]; fun_prop
  have hωr : DifferentiableAt ℝ (fun r' ↦ burgersVorticityExact a (t, r', z)) r := by
    simp only [burgersVorticityExact_apply]; fun_prop
  have hωz : DifferentiableAt ℝ (fun z' ↦ burgersVorticityExact a (t, r, z')) z := by
    simp only [burgersVorticityExact_apply]; fun_prop
  exact (axisymmetricVorticityEq_iff_fokkerPlanckReaction hr hUr hUz hωr hωz).mp hvort

/-- **Counterexample to the raw reaction formula**: on the exact Burgers solution with
$a = \nu = r = 1$ and $t = z = 0$, the unrepaired reaction formula
$S_{\mathrm{raw}} = \partial_r B_r + 2\,\partial_z B_z + \nu / r^2$ fails to satisfy
`IsFokkerPlanckReactionAt` because $\partial_r B_r = \partial_r U_r + \nu / r^2$ already
incorporates the $+\nu / r^2$ term. -/
theorem exists_counterexample_paperRawReaction :
    ¬ IsFokkerPlanckReactionAt (burgersVorticityExact 1)
      (effectiveDriftR (burgersUr 1) 1) (effectiveDriftZ (burgersUz 1))
      (paperRawReaction (effectiveDriftR (burgersUr 1) 1) (effectiveDriftZ (burgersUz 1)) 1)
      (effectiveForcing 0 (burgersUz 1)) 1 0 1 0 := by
  intro hraw
  have htrue := (isAxisymmetricVorticityEqAt_burgersVorticityExact 1 1 0 (z := 0) one_ne_zero).2
  rw [isFokkerPlanckReactionAt_iff] at hraw htrue
  have hdiff :
      paperRawReaction (effectiveDriftR (burgersUr 1) 1) (effectiveDriftZ (burgersUz 1)) 1
        (1, 0) * burgersVorticityExact 1 (0, 1, 0) =
      effectiveReaction (effectiveDriftR (burgersUr 1) 1) (burgersUz 1) (1, 0) *
        burgersVorticityExact 1 (0, 1, 0) := by
    linarith
  have hω : burgersVorticityExact 1 (0, 1, 0) = 1 := by
    simp [burgersVorticityExact_apply]
  rw [hω, mul_one, mul_one, paperRawReaction_apply, effectiveReaction_apply] at hdiff
  norm_num at hdiff

/-- Non-vacuity witness on a divergence-free planar shear flow ($U_r = 0$, $U_z(r, z) = r$,
$\omega_r = 1$, $\omega_z(t, r, z) = t$, $\nu = 1$) at $(t, r, z) = (0, 1, 0)$ with nonvanishing
effective forcing $F = 1 \neq 0$, together with instantiation of the divergence-free equivalence
on the Burgers-type strain field `(burgersUr 1, burgersUz 1)` and `burgersVorticityExact 1`. -/
theorem witness_vorticityFokkerPlanck_nonzeroForcing :
    let Ur : ℝ × ℝ → ℝ := fun _ ↦ 0
    let Uz : ℝ × ℝ → ℝ := Prod.fst
    let ωr : ℝ × ℝ × ℝ → ℝ := fun _ ↦ 1
    let ωz : ℝ × ℝ × ℝ → ℝ := fun x ↦ x.1
    IsCylindricalDivFreeAt Ur Uz 1 0 ∧
      IsAxisymmetricDivergenceFreeAt Ur Uz (1, 0) ∧
      effectiveForcing ωr Uz (0, 1, 0) = 1 ∧
      effectiveForcing ωr Uz (0, 1, 0) ≠ 0 ∧
      IsAxisymmetricVorticityEqAt ωz ωr Ur Uz 1 0 1 0 ∧
      IsFokkerPlanckReactionAt ωz (effectiveDriftR Ur 1) (effectiveDriftZ Uz)
        (effectiveReaction (effectiveDriftR Ur 1) Uz) (effectiveForcing ωr Uz) 1 0 1 0 ∧
      IsFokkerPlanckReactionAt ωz (effectiveDriftR Ur 1) (effectiveDriftZ Uz)
        (fun q ↦ partialZ2 Uz q.1 q.2 - effectiveDriftR Ur 1 q / q.1)
        (effectiveForcing ωr Uz) 1 0 1 0 ∧
      (IsAxisymmetricVorticityEqAt ωz ωr Ur Uz 1 0 1 0 ↔
        IsFokkerPlanckReactionAt ωz (effectiveDriftR Ur 1) (effectiveDriftZ Uz)
          (fun q ↦ partialZ2 Uz q.1 q.2 - effectiveDriftR Ur 1 q / q.1)
          (effectiveForcing ωr Uz) 1 0 1 0) ∧
      IsCylindricalDivFreeAt (burgersUr 1) (burgersUz 1) 1 0 ∧
      (IsAxisymmetricVorticityEqAt (burgersVorticityExact 1) 0 (burgersUr 1) (burgersUz 1)
          1 0 1 0 ↔
        IsFokkerPlanckReactionAt (burgersVorticityExact 1)
          (effectiveDriftR (burgersUr 1) 1) (effectiveDriftZ (burgersUz 1))
          (fun q ↦ partialZ2 (burgersUz 1) q.1 q.2 -
            effectiveDriftR (burgersUr 1) 1 q / q.1)
          (effectiveForcing 0 (burgersUz 1)) 1 0 1 0) ∧
      IsFokkerPlanckReactionAt (burgersVorticityExact 1)
        (effectiveDriftR (burgersUr 1) 1) (effectiveDriftZ (burgersUz 1))
        (fun q ↦ partialZ2 (burgersUz 1) q.1 q.2 -
          effectiveDriftR (burgersUr 1) 1 q / q.1)
        (effectiveForcing 0 (burgersUz 1)) 1 0 1 0 := by
  dsimp only
  have hUr_diff : DifferentiableAt ℝ (fun _ : ℝ ↦ (0 : ℝ)) 1 := differentiableAt_const 0
  have hUz_diff : DifferentiableAt ℝ (fun _ : ℝ ↦ (1 : ℝ)) 0 := differentiableAt_const 1
  have hωr_diff : DifferentiableAt ℝ (fun _ : ℝ ↦ (0 : ℝ)) 1 := differentiableAt_const 0
  have hωz_diff : DifferentiableAt ℝ (fun _ : ℝ ↦ (0 : ℝ)) 0 := differentiableAt_const 0
  have hdiv_shear : IsCylindricalDivFreeAt (fun _ ↦ 0) Prod.fst 1 0 := by
    rw [isCylindricalDivFreeAt_iff_deriv_add one_ne_zero hUr_diff, partialR2_apply, partialZ2_apply]
    simp
  have hdiv_axi : IsAxisymmetricDivergenceFreeAt (fun _ ↦ 0) Prod.fst (1, 0) :=
    (isCylindricalDivFreeAt_iff_isAxisymmetricDivergenceFreeAt one_ne_zero hUr_diff).mp hdiv_shear
  have hforcing : effectiveForcing (fun _ ↦ 1) Prod.fst (0, 1, 0) = 1 := by
    rw [effectiveForcing_apply, partialR2_apply]
    simp
  have hvort_shear :
      IsAxisymmetricVorticityEqAt (fun x ↦ x.1) (fun _ ↦ 1) (fun _ ↦ 0) Prod.fst 1 0 1 0 := by
    rw [isAxisymmetricVorticityEqAt_iff, partialT3_apply, partialR3_apply, partialZ3_apply,
      partialRR3_apply, partialZZ3_apply, partialZ2_apply, partialR2_apply]
    have hdt : deriv (fun t' : ℝ ↦ t') 0 = 1 := (hasDerivAt_id (0 : ℝ)).deriv
    have hdrU : deriv (fun r' : ℝ ↦ r') 1 = 1 := (hasDerivAt_id (1 : ℝ)).deriv
    simp [hdt, hdrU]
  have hiff_shear :=
    axisymmetricVorticityEq_iff_fokkerPlanckReaction_divFree
      (ωz := fun x ↦ x.1) (ωr := fun _ ↦ 1) (Ur := fun _ ↦ 0) (Uz := Prod.fst)
      (ν := 1) (t := 0) (r := 1) (z := 0)
      one_ne_zero hdiv_shear hUr_diff hUz_diff hωr_diff hωz_diff
  have hfp_shear_exact :=
    (axisymmetricVorticityEq_iff_fokkerPlanckReaction
      (ωz := fun x ↦ x.1) (ωr := fun _ ↦ 1) (Ur := fun _ ↦ 0) (Uz := Prod.fst)
      (ν := 1) (t := 0) (r := 1) (z := 0)
      one_ne_zero hUr_diff hUz_diff hωr_diff hωz_diff).mp hvort_shear
  have hfp_shear_div := hiff_shear.mp hvort_shear
  have hdiv_b : IsCylindricalDivFreeAt (burgersUr 1) (burgersUz 1) 1 0 :=
    isCylindricalDivFreeAt_burgers 1 one_ne_zero
  have hUr_b : DifferentiableAt ℝ (fun r' ↦ burgersUr 1 (r', (0 : ℝ))) 1 := by
    simp only [burgersUr_apply]; fun_prop
  have hUz_b : DifferentiableAt ℝ (fun z' ↦ burgersUz 1 ((1 : ℝ), z')) 0 := by
    simp only [burgersUz_apply]; fun_prop
  have hωr_b : DifferentiableAt ℝ (fun r' ↦ burgersVorticityExact 1 (0, r', 0)) 1 := by
    simp only [burgersVorticityExact_apply]; fun_prop
  have hωz_b : DifferentiableAt ℝ (fun z' ↦ burgersVorticityExact 1 (0, 1, z')) 0 := by
    simp only [burgersVorticityExact_apply]; fun_prop
  have hiff_b :=
    axisymmetricVorticityEq_iff_fokkerPlanckReaction_divFree
      (ωz := burgersVorticityExact 1) (ωr := 0) (Ur := burgersUr 1) (Uz := burgersUz 1)
      (ν := 1) (t := 0) (r := 1) (z := 0)
      one_ne_zero hdiv_b hUr_b hUz_b hωr_b hωz_b
  have hfp_b :=
    hiff_b.mp (isAxisymmetricVorticityEqAt_burgersVorticityExact 1 1 0 (z := 0) one_ne_zero).1
  exact ⟨hdiv_shear, hdiv_axi, hforcing, by rw [hforcing]; exact one_ne_zero,
    hvort_shear, hfp_shear_exact, hfp_shear_div, hiff_shear, hdiv_b, hiff_b, hfp_b⟩

end Papers.arxiv_2602_01071
