module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogna Jaszczak-Dyka, Łukasz Płociniczak,
   "A Unified Model for Blood and Lymph Flow with Coupled Nonsmooth Biochemical Dynamics",
   arXiv:2603.00779, https://arxiv.org/abs/2603.00779. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Axisymmetric Cylindrical Navier–Stokes Equations, Wall Laws, and Lubrication Scaling

Formalization of Sections 2.1–2.2 of Jaszczak-Dyka and Płociniczak,
*A Unified Model for Blood and Lymph Flow with Coupled Nonsmooth Biochemical Dynamics*
(`arXiv:2603.00779v1`).

## Main declarations

1. **Differential operators and cylindrical Navier–Stokes equations**: `dx`, `dt`, `dr`, `dxx`,
   `drr`, `dt2`, `dx2`, `dxx2`, `dxxx2`, `SatisfiesCylindricalNS`, `SatisfiesWallNoSlip`,
   `SatisfiesAxialWallNoSlip`, `SatisfiesCenterlineSymmetry`, `SatisfiesKinematicBC`, and
   `steady_radius_of_wallNoSlip_of_kinematicBC`.
2. **Wall constitutive law and compliance models**: `transmuralPressure`, `wallPressureModel`,
   `SatisfiesConstitutiveLaw`, `powerLawCompliance`, `laplaceLaw_eq`, `rahbarCompliance`, and
   `reciprocalCompliance`, with positivity and strict monotonicity theorems.
3. **Nondimensionalization and lubrication scaling**: `aspectRatio`, `reynoldsNumber`,
   `radialReynoldsNumber`, `pressureScale`, `tubeNumber`, `capillaryNumber`, `scaledTension`,
   `scaleDomain`, `scaleRadius`, `scaleAxialVel`, `scaleRadialVel`, `scalePressure`,
   `SatisfiesNondimCylindricalNS`, `SatisfiesScaledCylindricalNS`,
   `SatisfiesScaledConstitutiveLaw`, regularity-preservation lemmas, and exact rescaling
   equivalences (`cylindricalNS_rescaling_iff`, `scaledCylindricalNS_iff_nondim`,
   `constitutiveLaw_rescaling_iff`, `wallNoSlip_and_centerline_rescaling_iff`,
   `kinematicBC_rescaling_iff`).

## Source correspondence

- Specification source: `main.tex` (`arXiv:2603.00779v1`),
  Sections 2.1–2.2.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2603_00779

open Filter Metric Set Topology

/-! ### 1. Partial derivatives and cylindrical Navier–Stokes equations -/

/-- Partial derivative with respect to axial coordinate `x` of a field `f x t r`. -/
def dx (f : ℝ → ℝ → ℝ → ℝ) (x t r : ℝ) : ℝ := deriv (fun s ↦ f s t r) x

/-- Partial derivative with respect to time `t` of a field `f x t r`. -/
def dt (f : ℝ → ℝ → ℝ → ℝ) (x t r : ℝ) : ℝ := deriv (fun s ↦ f x s r) t

/-- Partial derivative with respect to radial coordinate `r` of a field `f x t r`. -/
def dr (f : ℝ → ℝ → ℝ → ℝ) (x t r : ℝ) : ℝ := deriv (fun s ↦ f x t s) r

/-- Second partial derivative with respect to axial coordinate `x` of `f x t r`. -/
def dxx (f : ℝ → ℝ → ℝ → ℝ) (x t r : ℝ) : ℝ := dx (dx f) x t r

/-- Second partial derivative with respect to radial coordinate `r` of `f x t r`. -/
def drr (f : ℝ → ℝ → ℝ → ℝ) (x t r : ℝ) : ℝ := dr (dr f) x t r

/-- Partial derivative with respect to time `t` of a two-variable field `g x t`. -/
def dt2 (g : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := deriv (fun s ↦ g x s) t

/-- Partial derivative with respect to axial coordinate `x` of a two-variable field `g x t`. -/
def dx2 (g : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := deriv (fun s ↦ g s t) x

/-- Second axial partial derivative of a two-variable field `g x t`. -/
def dxx2 (g : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := dx2 (dx2 g) x t

/-- Third axial partial derivative of a two-variable field `g x t`. -/
def dxxx2 (g : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ := dx2 (dxx2 g) x t

@[simp, grind =]
theorem dx_apply (f : ℝ → ℝ → ℝ → ℝ) (x t r : ℝ) : dx f x t r = deriv (fun s ↦ f s t r) x := rfl

@[simp, grind =]
theorem dt_apply (f : ℝ → ℝ → ℝ → ℝ) (x t r : ℝ) : dt f x t r = deriv (fun s ↦ f x s r) t := rfl

@[simp, grind =]
theorem dr_apply (f : ℝ → ℝ → ℝ → ℝ) (x t r : ℝ) : dr f x t r = deriv (fun s ↦ f x t s) r := rfl

@[simp, grind =]
theorem dxx_apply (f : ℝ → ℝ → ℝ → ℝ) (x t r : ℝ) : dxx f x t r = dx (dx f) x t r := rfl

@[simp, grind =]
theorem drr_apply (f : ℝ → ℝ → ℝ → ℝ) (x t r : ℝ) : drr f x t r = dr (dr f) x t r := rfl

@[simp, grind =]
theorem dt2_apply (g : ℝ → ℝ → ℝ) (x t : ℝ) : dt2 g x t = deriv (fun s ↦ g x s) t := rfl

@[simp, grind =]
theorem dx2_apply (g : ℝ → ℝ → ℝ) (x t : ℝ) : dx2 g x t = deriv (fun s ↦ g s t) x := rfl

@[simp, grind =]
theorem dxx2_apply (g : ℝ → ℝ → ℝ) (x t : ℝ) : dxx2 g x t = dx2 (dx2 g) x t := rfl

@[simp, grind =]
theorem dxxx2_apply (g : ℝ → ℝ → ℝ) (x t : ℝ) : dxxx2 g x t = dx2 (dxx2 g) x t := rfl

/-- Axisymmetric cylindrical Navier–Stokes equations in `(x, t, r)` for axial velocity `u`,
radial velocity `v`, pressure `p`, and positive vessel radius `R` on space-time domain `Ω`, with
nonzero fluid density `ρ ≠ 0`, kinematic viscosity `ν`, and full classical differentiability of all
occurring derivatives. -/
def SatisfiesCylindricalNS (ρ ν : ℝ) (Ω : Set (ℝ × ℝ))
    (u v p : ℝ → ℝ → ℝ → ℝ) (R : ℝ → ℝ → ℝ) : Prop :=
  ρ ≠ 0 ∧
  (∀ x t, (x, t) ∈ Ω → 0 < R x t) ∧
  (∀ x t, (x, t) ∈ Ω → ∀ r, 0 < r → r < R x t →
    DifferentiableAt ℝ (fun s ↦ u x s r) t ∧
    DifferentiableAt ℝ (fun s ↦ u s t r) x ∧
    DifferentiableAt ℝ (fun s ↦ dx u s t r) x ∧
    DifferentiableAt ℝ (fun s ↦ u x t s) r ∧
    DifferentiableAt ℝ (fun s ↦ dr u x t s) r ∧
    DifferentiableAt ℝ (fun s ↦ v x s r) t ∧
    DifferentiableAt ℝ (fun s ↦ v s t r) x ∧
    DifferentiableAt ℝ (fun s ↦ dx v s t r) x ∧
    DifferentiableAt ℝ (fun s ↦ v x t s) r ∧
    DifferentiableAt ℝ (fun s ↦ dr v x t s) r ∧
    DifferentiableAt ℝ (fun s ↦ s * v x t s) r ∧
    DifferentiableAt ℝ (fun s ↦ p s t r) x ∧
    DifferentiableAt ℝ (fun s ↦ p x t s) r ∧
    dt u x t r + u x t r * dx u x t r + v x t r * dr u x t r =
      -(1 / ρ) * dx p x t r + ν * (drr u x t r + (1 / r) * dr u x t r + dxx u x t r) ∧
    dt v x t r + u x t r * dx v x t r + v x t r * dr v x t r =
      -(1 / ρ) * dr p x t r +
        ν * (drr v x t r + (1 / r) * dr v x t r - v x t r / r ^ 2 + dxx v x t r) ∧
    dx u x t r + (1 / r) * deriv (fun s ↦ s * v x t s) r = 0)

theorem SatisfiesCylindricalNS_def (ρ ν : ℝ) (Ω : Set (ℝ × ℝ))
    (u v p : ℝ → ℝ → ℝ → ℝ) (R : ℝ → ℝ → ℝ) :
    SatisfiesCylindricalNS ρ ν Ω u v p R ↔
      ρ ≠ 0 ∧
      (∀ x t, (x, t) ∈ Ω → 0 < R x t) ∧
      (∀ x t, (x, t) ∈ Ω → ∀ r, 0 < r → r < R x t →
        DifferentiableAt ℝ (fun s ↦ u x s r) t ∧
        DifferentiableAt ℝ (fun s ↦ u s t r) x ∧
        DifferentiableAt ℝ (fun s ↦ dx u s t r) x ∧
        DifferentiableAt ℝ (fun s ↦ u x t s) r ∧
        DifferentiableAt ℝ (fun s ↦ dr u x t s) r ∧
        DifferentiableAt ℝ (fun s ↦ v x s r) t ∧
        DifferentiableAt ℝ (fun s ↦ v s t r) x ∧
        DifferentiableAt ℝ (fun s ↦ dx v s t r) x ∧
        DifferentiableAt ℝ (fun s ↦ v x t s) r ∧
        DifferentiableAt ℝ (fun s ↦ dr v x t s) r ∧
        DifferentiableAt ℝ (fun s ↦ s * v x t s) r ∧
        DifferentiableAt ℝ (fun s ↦ p s t r) x ∧
        DifferentiableAt ℝ (fun s ↦ p x t s) r ∧
        dt u x t r + u x t r * dx u x t r + v x t r * dr u x t r =
          -(1 / ρ) * dx p x t r + ν * (drr u x t r + (1 / r) * dr u x t r + dxx u x t r) ∧
        dt v x t r + u x t r * dx v x t r + v x t r * dr v x t r =
          -(1 / ρ) * dr p x t r +
            ν * (drr v x t r + (1 / r) * dr v x t r - v x t r / r ^ 2 + dxx v x t r) ∧
        dx u x t r + (1 / r) * deriv (fun s ↦ s * v x t s) r = 0) := Iff.rfl

/-- Wall no-slip and impermeability boundary condition `u = 0, v = 0` at `r = R(x, t)`. -/
def SatisfiesWallNoSlip (Ω : Set (ℝ × ℝ)) (u v : ℝ → ℝ → ℝ → ℝ) (R : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t, (x, t) ∈ Ω → u x t (R x t) = 0 ∧ v x t (R x t) = 0

theorem SatisfiesWallNoSlip_def (Ω : Set (ℝ × ℝ)) (u v : ℝ → ℝ → ℝ → ℝ) (R : ℝ → ℝ → ℝ) :
    SatisfiesWallNoSlip Ω u v R ↔ ∀ x t, (x, t) ∈ Ω → u x t (R x t) = 0 ∧ v x t (R x t) = 0 :=
  Iff.rfl

/-- Axial wall no-slip condition `u = 0` at `r = R(x, t)` for a radially moving wall. -/
def SatisfiesAxialWallNoSlip (Ω : Set (ℝ × ℝ)) (u : ℝ → ℝ → ℝ → ℝ) (R : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t, (x, t) ∈ Ω → u x t (R x t) = 0

theorem SatisfiesAxialWallNoSlip_def (Ω : Set (ℝ × ℝ)) (u : ℝ → ℝ → ℝ → ℝ) (R : ℝ → ℝ → ℝ) :
    SatisfiesAxialWallNoSlip Ω u R ↔ ∀ x t, (x, t) ∈ Ω → u x t (R x t) = 0 := Iff.rfl

/-- Centerline axisymmetry boundary condition `u_r = 0` at `r = 0`, together with radial
differentiability of `u` at `r = 0`. -/
def SatisfiesCenterlineSymmetry (Ω : Set (ℝ × ℝ)) (u : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ x t, (x, t) ∈ Ω → DifferentiableAt ℝ (fun s ↦ u x t s) 0 ∧ dr u x t 0 = 0

theorem SatisfiesCenterlineSymmetry_def (Ω : Set (ℝ × ℝ)) (u : ℝ → ℝ → ℝ → ℝ) :
    SatisfiesCenterlineSymmetry Ω u ↔
      ∀ x t, (x, t) ∈ Ω → DifferentiableAt ℝ (fun s ↦ u x t s) 0 ∧ dr u x t 0 = 0 := Iff.rfl

/-- Kinematic boundary condition `R_t + u R_x = v` on the moving wall `r = R(x, t)`, together
with temporal and axial differentiability of `R`. -/
def SatisfiesKinematicBC (Ω : Set (ℝ × ℝ)) (u v : ℝ → ℝ → ℝ → ℝ) (R : ℝ → ℝ → ℝ) : Prop :=
  ∀ x t, (x, t) ∈ Ω →
    DifferentiableAt ℝ (fun s ↦ R x s) t ∧
    DifferentiableAt ℝ (fun s ↦ R s t) x ∧
    dt2 R x t + u x t (R x t) * dx2 R x t = v x t (R x t)

theorem SatisfiesKinematicBC_def (Ω : Set (ℝ × ℝ)) (u v : ℝ → ℝ → ℝ → ℝ) (R : ℝ → ℝ → ℝ) :
    SatisfiesKinematicBC Ω u v R ↔
      ∀ x t, (x, t) ∈ Ω →
        DifferentiableAt ℝ (fun s ↦ R x s) t ∧
        DifferentiableAt ℝ (fun s ↦ R s t) x ∧
        dt2 R x t + u x t (R x t) * dx2 R x t = v x t (R x t) := Iff.rfl

/-- Imposing both full wall no-slip (`u = 0, v = 0` at `r = R`) and the kinematic boundary
condition forces `R_t = 0`. -/
theorem steady_radius_of_wallNoSlip_of_kinematicBC {Ω : Set (ℝ × ℝ)}
    {u v : ℝ → ℝ → ℝ → ℝ} {R : ℝ → ℝ → ℝ}
    (h_noslip : SatisfiesWallNoSlip Ω u v R) (h_kin : SatisfiesKinematicBC Ω u v R) :
    ∀ x t, (x, t) ∈ Ω → DifferentiableAt ℝ (fun s ↦ R x s) t ∧ dt2 R x t = 0 := by
  intro x t hxt
  obtain ⟨hu, hv⟩ := h_noslip x t hxt
  obtain ⟨hRt, _, hk⟩ := h_kin x t hxt
  rw [hu, hv, zero_mul, add_zero] at hk
  exact ⟨hRt, hk⟩

/-! ### 2. Wall constitutive law and compliance models -/

/-- Transmural pressure `p - p₀` relative to external reference pressure `p₀`. -/
def transmuralPressure (p : ℝ → ℝ → ℝ → ℝ) (p₀ x t r : ℝ) : ℝ := p x t r - p₀

@[simp, grind =]
theorem transmuralPressure_apply (p : ℝ → ℝ → ℝ → ℝ) (p₀ x t r : ℝ) :
    transmuralPressure p p₀ x t r = p x t r - p₀ := rfl

/-- Wall constitutive pressure–radius response `G * φ(R / R₀) - T * R * R_xx`. -/
def wallPressureModel (G R₀ T : ℝ) (φ : ℝ → ℝ) (R : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  G * φ (R x t / R₀) - T * R x t * dxx2 R x t

@[simp, grind =]
theorem wallPressureModel_apply (G R₀ T : ℝ) (φ : ℝ → ℝ) (R : ℝ → ℝ → ℝ) (x t : ℝ) :
    wallPressureModel G R₀ T φ R x t = G * φ (R x t / R₀) - T * R x t * dxx2 R x t := rfl

/-- Constitutive pressure–radius relation `p - p₀ = G * φ(R / R₀) - T * R * R_xx`, guarded by
nonzero reference radius `R₀ ≠ 0`, positive wall radius `0 < R x t`, and twice axial
differentiability of `R`. -/
def SatisfiesConstitutiveLaw (p₀ G R₀ T : ℝ) (φ : ℝ → ℝ) (Ω : Set (ℝ × ℝ))
    (p : ℝ → ℝ → ℝ → ℝ) (R : ℝ → ℝ → ℝ) : Prop :=
  R₀ ≠ 0 ∧
  (∀ x t, (x, t) ∈ Ω →
    0 < R x t ∧
    DifferentiableAt ℝ (fun s ↦ R s t) x ∧
    DifferentiableAt ℝ (fun s ↦ dx2 R s t) x) ∧
  (∀ x t, (x, t) ∈ Ω → ∀ r, 0 < r → r < R x t →
    transmuralPressure p p₀ x t r = wallPressureModel G R₀ T φ R x t)

theorem SatisfiesConstitutiveLaw_def (p₀ G R₀ T : ℝ) (φ : ℝ → ℝ) (Ω : Set (ℝ × ℝ))
    (p : ℝ → ℝ → ℝ → ℝ) (R : ℝ → ℝ → ℝ) :
    SatisfiesConstitutiveLaw p₀ G R₀ T φ Ω p R ↔
      R₀ ≠ 0 ∧
      (∀ x t, (x, t) ∈ Ω →
        0 < R x t ∧
        DifferentiableAt ℝ (fun s ↦ R s t) x ∧
        DifferentiableAt ℝ (fun s ↦ dx2 R s t) x) ∧
      (∀ x t, (x, t) ∈ Ω → ∀ r, 0 < r → r < R x t →
        transmuralPressure p p₀ x t r = wallPressureModel G R₀ T φ R x t) := Iff.rfl

/-- Power-law wall compliance `φ(z) = z ^ γ - 1` for `γ > 0`. -/
def powerLawCompliance (γ z : ℝ) : ℝ := z ^ γ - 1

@[simp, grind =]
theorem powerLawCompliance_apply (γ z : ℝ) : powerLawCompliance γ z = z ^ γ - 1 := rfl

/-- Laplace's law specialization `γ = 1` of the power-law compliance `φ(z) = z - 1`. -/
theorem laplaceLaw_eq (z : ℝ) : powerLawCompliance 1 z = z - 1 := by
  rw [powerLawCompliance_apply, Real.rpow_one]

/-- Power-law compliance vanishes at the unstretched reference ratio `z = 1`. -/
theorem powerLawCompliance_one (γ : ℝ) : powerLawCompliance γ 1 = 0 := by
  rw [powerLawCompliance_apply, Real.one_rpow, sub_self]

/-- Power-law compliance is strictly increasing on `(0, ∞)` when `γ > 0`. -/
theorem powerLawCompliance_strictMonoOn {γ : ℝ} (hγ : 0 < γ) :
    StrictMonoOn (powerLawCompliance γ) (Set.Ioi 0) := fun _ hx _ _ hxy ↦
  sub_lt_sub_right (Real.rpow_lt_rpow hx.le hxy hγ) 1

/-- Power-law compliance is strictly positive for distended vessels `z > 1` when `γ > 0`. -/
theorem powerLawCompliance_pos {γ z : ℝ} (hγ : 0 < γ) (hz : 1 < z) :
    0 < powerLawCompliance γ z := by
  rw [← powerLawCompliance_one γ]
  exact powerLawCompliance_strictMonoOn hγ zero_lt_one (zero_lt_one.trans hz) hz

/-- Power-law compliance is strictly negative for contracted vessels `0 < z < 1` when `γ > 0`. -/
theorem powerLawCompliance_neg {γ z : ℝ} (hγ : 0 < γ) (hz0 : 0 < z) (hz1 : z < 1) :
    powerLawCompliance γ z < 0 := by
  rw [← powerLawCompliance_one γ]
  exact powerLawCompliance_strictMonoOn hγ hz0 zero_lt_one hz1

/-- Rahbar exponential–reciprocal compliance
`φ(z) = P₀ * (exp(S_p * (z - z₀)) + α * z ^ (-3) - β)`. -/
def rahbarCompliance (P₀ S_p z₀ α β z : ℝ) : ℝ :=
  P₀ * (Real.exp (S_p * (z - z₀)) + α * z ^ (-3 : ℝ) - β)

@[simp, grind =]
theorem rahbarCompliance_apply (P₀ S_p z₀ α β z : ℝ) :
    rahbarCompliance P₀ S_p z₀ α β z =
      P₀ * (Real.exp (S_p * (z - z₀)) + α * z ^ (-3 : ℝ) - β) := rfl

/-- Positivity of Rahbar compliance for `z ≥ z₀` when `P₀ > 0`, `S_p ≥ 0`, `α ≥ 0`, `β < 1`. -/
theorem rahbarCompliance_pos {P₀ S_p z₀ α β z : ℝ}
    (hP : 0 < P₀) (hS : 0 ≤ S_p) (hα : 0 ≤ α) (hz : 0 < z) (hzz₀ : z₀ ≤ z) (hβ : β < 1) :
    0 < rahbarCompliance P₀ S_p z₀ α β z := by
  rw [rahbarCompliance_apply]
  have hexp : 1 ≤ Real.exp (S_p * (z - z₀)) :=
    Real.one_le_exp (mul_nonneg hS (sub_nonneg.mpr hzz₀))
  have hpow : 0 ≤ α * z ^ (-3 : ℝ) := mul_nonneg hα (Real.rpow_nonneg hz.le _)
  exact mul_pos hP (by linarith)

/-- Positivity of Rahbar compliance for all `z > 0` when `P₀ > 0`, `α ≥ 0`, and `β ≤ 0`. -/
theorem rahbarCompliance_pos_of_nonpos_beta {P₀ S_p z₀ α β z : ℝ}
    (hP : 0 < P₀) (hα : 0 ≤ α) (hz : 0 < z) (hβ : β ≤ 0) :
    0 < rahbarCompliance P₀ S_p z₀ α β z := by
  rw [rahbarCompliance_apply]
  have hexp : 0 < Real.exp (S_p * (z - z₀)) := Real.exp_pos _
  have hpow : 0 ≤ α * z ^ (-3 : ℝ) := mul_nonneg hα (Real.rpow_nonneg hz.le _)
  exact mul_pos hP (by linarith)

/-- Strict monotonicity of Rahbar compliance on `[z₁, ∞)` in the non-buckling regime where
`3 * α ≤ S_p * z₁ ^ 4 * exp(S_p * (z₁ - z₀))`. -/
theorem rahbarCompliance_strictMonoOn {P₀ S_p z₀ α β z₁ : ℝ}
    (hP : 0 < P₀) (hS : 0 < S_p) (hz₁ : 0 < z₁)
    (hreg : 3 * α ≤ S_p * z₁ ^ 4 * Real.exp (S_p * (z₁ - z₀))) :
    StrictMonoOn (rahbarCompliance P₀ S_p z₀ α β) (Set.Ici z₁) := by
  have hderiv : ∀ x ∈ Set.Ici z₁,
      HasDerivAt (rahbarCompliance P₀ S_p z₀ α β)
        (P₀ * (S_p * Real.exp (S_p * (x - z₀)) - 3 * α * x ^ (-4 : ℝ))) x := by
    intro x hx
    have h1 : HasDerivAt (fun y ↦ Real.exp (S_p * (y - z₀)))
        (Real.exp (S_p * (x - z₀)) * S_p) x := by
      simpa using ((hasDerivAt_id x).sub_const z₀ |>.const_mul S_p).exp
    have h2 : HasDerivAt (fun y ↦ α * y ^ (-3 : ℝ)) (α * ((-3 : ℝ) * x ^ (-4 : ℝ))) x := by
      convert (Real.hasDerivAt_rpow_const (p := (-3 : ℝ))
        (Or.inl (hz₁.trans_le hx).ne')).const_mul α using 1
      norm_num
    have h3 : HasDerivAt (fun y ↦ Real.exp (S_p * (y - z₀)) + α * y ^ (-3 : ℝ) - β)
        (Real.exp (S_p * (x - z₀)) * S_p + α * (-3 * x ^ (-4 : ℝ))) x := by
      simpa using (h1.fun_add h2).sub_const β
    have h4 : HasDerivAt (rahbarCompliance P₀ S_p z₀ α β)
        (P₀ * (Real.exp (S_p * (x - z₀)) * S_p + α * (-3 * x ^ (-4 : ℝ)))) x := h3.const_mul P₀
    convert h4 using 1; ring
  refine strictMonoOn_of_deriv_pos (convex_Ici z₁)
    (fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt) ?_
  intro x hx; rw [interior_Ici] at hx
  have hx_pos : 0 < x := hz₁.trans hx
  rw [(hderiv x hx.le).deriv]
  have hx4_pos : 0 < x ^ 4 := pow_pos hx_pos 4
  have h_rpow : x ^ (-4 : ℝ) = (x ^ 4)⁻¹ := by
    rw [show (-4 : ℝ) = -((4 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx_pos.le, Real.rpow_natCast]
  have h_mono_exp : Real.exp (S_p * (z₁ - z₀)) ≤ Real.exp (S_p * (x - z₀)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (sub_le_sub_right hx.le z₀) hS.le)
  have h_strict : 3 * α < S_p * x ^ 4 * Real.exp (S_p * (x - z₀)) := by
    rcases le_or_gt α 0 with hα0 | _
    · linarith [mul_pos (mul_pos hS hx4_pos) (Real.exp_pos (S_p * (x - z₀)))]
    · have h2 : S_p * z₁ ^ 4 < S_p * x ^ 4 :=
        mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hx hz₁.le (by norm_num)) hS
      linarith [mul_lt_mul h2 h_mono_exp (Real.exp_pos _) (by positivity)]
  refine mul_pos hP ?_
  rw [h_rpow, sub_pos, mul_inv_lt_iff₀ hx4_pos]; linarith

/-- Rational-reciprocal wall compliance `φ(z) = γ / (z₀ - λ * z) - α * z ^ (-3) + β`. -/
def reciprocalCompliance (γ z₀ lam α β z : ℝ) : ℝ :=
  γ / (z₀ - lam * z) - α * z ^ (-3 : ℝ) + β

@[simp, grind =]
theorem reciprocalCompliance_apply (γ z₀ lam α β z : ℝ) :
    reciprocalCompliance γ z₀ lam α β z = γ / (z₀ - lam * z) - α * z ^ (-3 : ℝ) + β := rfl

/-- Strict monotonicity of reciprocal compliance on `(0, z₀ / λ)` for `γ > 0`, `λ > 0`, `α ≥ 0`. -/
theorem reciprocalCompliance_strictMonoOn {γ z₀ lam α β : ℝ}
    (hγ : 0 < γ) (hlam : 0 < lam) (hα : 0 ≤ α) :
    StrictMonoOn (reciprocalCompliance γ z₀ lam α β) (Set.Ioo 0 (z₀ / lam)) := by
  intro x hx y hy hxy
  rw [reciprocalCompliance_apply, reciprocalCompliance_apply]
  have h1 : γ / (z₀ - lam * x) < γ / (z₀ - lam * y) := div_lt_div_of_pos_left hγ
    (sub_pos.mpr ((lt_div_iff₀' hlam).mp hy.2))
    (sub_lt_sub_left (mul_lt_mul_of_pos_left hxy hlam) z₀)
  have hx3 : x ^ (-3 : ℝ) = (x ^ 3)⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hx.1.le, Real.rpow_natCast]
  have hy3 : y ^ (-3 : ℝ) = (y ^ 3)⁻¹ := by
    rw [show (-3 : ℝ) = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hy.1.le, Real.rpow_natCast]
  have hpow_lt : y ^ (-3 : ℝ) ≤ x ^ (-3 : ℝ) := by
    rw [hx3, hy3]; exact inv_anti₀ (pow_pos hx.1 3) (pow_le_pow_left₀ hx.1.le hxy.le 3)
  linarith [mul_le_mul_of_nonneg_left hpow_lt hα]

/-- Positivity of reciprocal compliance when `β ≥ 0` and `α * z ^ (-3) < γ / (z₀ - λ * z)`. -/
theorem reciprocalCompliance_pos {γ z₀ lam α β z : ℝ}
    (hβ : 0 ≤ β) (hdom : α * z ^ (-3 : ℝ) < γ / (z₀ - lam * z)) :
    0 < reciprocalCompliance γ z₀ lam α β z := by
  rw [reciprocalCompliance_apply]; linarith

/-! ### 3. Nondimensionalization and lubrication scaling -/

/-- Geometric aspect ratio `ε = R₀ / L` of a slender vessel. -/
def aspectRatio (R₀ L : ℝ) : ℝ := R₀ / L

/-- Axial Reynolds number `Re = L * V_x / ν`. -/
def reynoldsNumber (L V_x ν : ℝ) : ℝ := L * V_x / ν

/-- Pipe-flow radial Reynolds number `Re_r = R₀ * V_x / ν`. -/
def radialReynoldsNumber (R₀ V_x ν : ℝ) : ℝ := R₀ * V_x / ν

/-- Lubrication pressure scale `P = ρ * V_x ^ 2 / (ε ^ 2 * Re) = ρ * ν * L * V_x / R₀ ^ 2`. -/
def pressureScale (ρ V_x R₀ L ν : ℝ) : ℝ :=
  ρ * V_x ^ 2 / (aspectRatio R₀ L ^ 2 * reynoldsNumber L V_x ν)

/-- Dimensionless tube number `τ = ε ^ 2 * Re * G / (ρ * V_x ^ 2)`. -/
def tubeNumber (R₀ L V_x ν G ρ : ℝ) : ℝ :=
  aspectRatio R₀ L ^ 2 * reynoldsNumber L V_x ν * (G / (ρ * V_x ^ 2))

/-- Capillary number `Ca = ρ * ν * V_x / (T * L)`. -/
def capillaryNumber (ρ ν V_x T L : ℝ) : ℝ := ρ * ν * V_x / (T * L)

/-- Scaled wall tension parameter `σ = ε ^ 4 / Ca`. -/
def scaledTension (R₀ L ρ ν V_x T : ℝ) : ℝ :=
  aspectRatio R₀ L ^ 4 / capillaryNumber ρ ν V_x T L

@[simp, grind =] theorem aspectRatio_apply (R₀ L : ℝ) : aspectRatio R₀ L = R₀ / L := rfl

@[simp, grind =]
theorem reynoldsNumber_apply (L V_x ν : ℝ) : reynoldsNumber L V_x ν = L * V_x / ν := rfl

@[simp, grind =]
theorem radialReynoldsNumber_apply (R₀ V_x ν : ℝ) :
    radialReynoldsNumber R₀ V_x ν = R₀ * V_x / ν := rfl

@[simp, grind =]
theorem pressureScale_apply (ρ V_x R₀ L ν : ℝ) :
    pressureScale ρ V_x R₀ L ν = ρ * V_x ^ 2 / (aspectRatio R₀ L ^ 2 * reynoldsNumber L V_x ν) :=
  rfl

@[simp, grind =]
theorem tubeNumber_apply (R₀ L V_x ν G ρ : ℝ) :
    tubeNumber R₀ L V_x ν G ρ =
      aspectRatio R₀ L ^ 2 * reynoldsNumber L V_x ν * (G / (ρ * V_x ^ 2)) := rfl

@[simp, grind =]
theorem capillaryNumber_apply (ρ ν V_x T L : ℝ) :
    capillaryNumber ρ ν V_x T L = ρ * ν * V_x / (T * L) := rfl

@[simp, grind =]
theorem scaledTension_apply (R₀ L ρ ν V_x T : ℝ) :
    scaledTension R₀ L ρ ν V_x T = aspectRatio R₀ L ^ 4 / capillaryNumber ρ ν V_x T L := rfl

/-- Relation `Re_r = ε * Re` between pipe-flow radial Reynolds number and axial Reynolds number. -/
theorem radialReynoldsNumber_eq {R₀ L V_x ν : ℝ} (hL : L ≠ 0) (hν : ν ≠ 0) :
    radialReynoldsNumber R₀ V_x ν = aspectRatio R₀ L * reynoldsNumber L V_x ν := by
  rw [radialReynoldsNumber_apply, aspectRatio_apply, reynoldsNumber_apply]
  field_simp [hL, hν]

/-- Simplified formula `P = ρ * ν * L * V_x / R₀ ^ 2` for the lubrication pressure scale. -/
theorem pressureScale_eq {ρ V_x R₀ L ν : ℝ}
    (hρ : ρ ≠ 0) (hL : L ≠ 0) (hV : V_x ≠ 0) (hR₀ : R₀ ≠ 0) (hν : ν ≠ 0) :
    pressureScale ρ V_x R₀ L ν = ρ * ν * L * V_x / R₀ ^ 2 := by
  rw [pressureScale_apply, aspectRatio_apply, reynoldsNumber_apply]
  field_simp [hρ, hL, hV, hR₀, hν]

/-- Simplified formula `τ = G / P` for the tube number in terms of the lubrication pressure scale.
-/
theorem tubeNumber_eq_div_pressureScale {R₀ L V_x ν G ρ : ℝ}
    (hL : L ≠ 0) (hR₀ : R₀ ≠ 0) (hν : ν ≠ 0) (hρ : ρ ≠ 0) (hV : V_x ≠ 0) :
    tubeNumber R₀ L V_x ν G ρ = G / pressureScale ρ V_x R₀ L ν := by
  rw [tubeNumber_apply, pressureScale_apply]
  field_simp [hL, hR₀, hν, hρ, hV]

/-- Simplified formula `σ = T * R₀ ^ 4 / (ρ * ν * V_x * L ^ 3)` for the scaled wall tension. -/
theorem scaledTension_eq {R₀ L ρ ν V_x T : ℝ}
    (hL : L ≠ 0) (hρ : ρ ≠ 0) (hν : ν ≠ 0) (hV : V_x ≠ 0) (hT : T ≠ 0) :
    scaledTension R₀ L ρ ν V_x T = T * R₀ ^ 4 / (ρ * ν * V_x * L ^ 3) := by
  rw [scaledTension_apply, aspectRatio_apply, capillaryNumber_apply]; field_simp

/-- Nondimensional axial velocity `u_s(x', t', r') = u(L x', (L / V_x) t', R₀ r') / V_x`. -/
def scaleAxialVel (V_x L R₀ : ℝ) (u : ℝ → ℝ → ℝ → ℝ) (x t r : ℝ) : ℝ :=
  u (L * x) ((L / V_x) * t) (R₀ * r) / V_x

/-- Nondimensional radial velocity
`v_s(x', t', r') = v(L x', (L / V_x) t', R₀ r') / ((R₀ / L) * V_x)`. -/
def scaleRadialVel (V_x L R₀ : ℝ) (v : ℝ → ℝ → ℝ → ℝ) (x t r : ℝ) : ℝ :=
  v (L * x) ((L / V_x) * t) (R₀ * r) / ((R₀ / L) * V_x)

/-- Nondimensional pressure `p_s(x', t', r') = p(L x', (L / V_x) t', R₀ r') / P`. -/
def scalePressure (P L V_x R₀ : ℝ) (p : ℝ → ℝ → ℝ → ℝ) (x t r : ℝ) : ℝ :=
  p (L * x) ((L / V_x) * t) (R₀ * r) / P

/-- Nondimensional radius `R_s(x', t') = R(L x', (L / V_x) t') / R₀`. -/
def scaleRadius (R₀ L V_x : ℝ) (R : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  R (L * x) ((L / V_x) * t) / R₀

/-- Scaled space-time domain `{(x', t') | (L * x', (L / V_x) * t') ∈ Ω}`. -/
def scaleDomain (L V_x : ℝ) (Ω : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  {q : ℝ × ℝ | (L * q.1, (L / V_x) * q.2) ∈ Ω}

@[simp, grind =]
theorem scaleAxialVel_apply (V_x L R₀ : ℝ) (u : ℝ → ℝ → ℝ → ℝ) (x t r : ℝ) :
    scaleAxialVel V_x L R₀ u x t r = u (L * x) ((L / V_x) * t) (R₀ * r) / V_x := rfl

@[simp, grind =]
theorem scaleRadialVel_apply (V_x L R₀ : ℝ) (v : ℝ → ℝ → ℝ → ℝ) (x t r : ℝ) :
    scaleRadialVel V_x L R₀ v x t r =
      v (L * x) ((L / V_x) * t) (R₀ * r) / ((R₀ / L) * V_x) := rfl

@[simp, grind =]
theorem scalePressure_apply (P L V_x R₀ : ℝ) (p : ℝ → ℝ → ℝ → ℝ) (x t r : ℝ) :
    scalePressure P L V_x R₀ p x t r = p (L * x) ((L / V_x) * t) (R₀ * r) / P := rfl

@[simp, grind =]
theorem scaleRadius_apply (R₀ L V_x : ℝ) (R : ℝ → ℝ → ℝ) (x t : ℝ) :
    scaleRadius R₀ L V_x R x t = R (L * x) ((L / V_x) * t) / R₀ := rfl

@[simp, grind =]
theorem mem_scaleDomain_iff (L V_x : ℝ) (Ω : Set (ℝ × ℝ)) (q : ℝ × ℝ) :
    q ∈ scaleDomain L V_x Ω ↔ (L * q.1, (L / V_x) * q.2) ∈ Ω := Iff.rfl

/-- Intermediate nondimensional cylindrical Navier–Stokes system prior to choosing `P`,
guarded by nonzero physical scales `ρ, V_x, R₀ ≠ 0`, positive radius `0 < R x t`, and
differentiability of all occurring derivatives. -/
def SatisfiesNondimCylindricalNS (ε P ρ V_x ν L R₀ : ℝ) (Ω : Set (ℝ × ℝ))
    (u v p : ℝ → ℝ → ℝ → ℝ) (R : ℝ → ℝ → ℝ) : Prop :=
  ρ ≠ 0 ∧ V_x ≠ 0 ∧ R₀ ≠ 0 ∧
  (∀ x t, (x, t) ∈ Ω → 0 < R x t) ∧
  (∀ x t, (x, t) ∈ Ω → ∀ r, 0 < r → r < R x t →
    DifferentiableAt ℝ (fun s ↦ u x s r) t ∧
    DifferentiableAt ℝ (fun s ↦ u s t r) x ∧
    DifferentiableAt ℝ (fun s ↦ dx u s t r) x ∧
    DifferentiableAt ℝ (fun s ↦ u x t s) r ∧
    DifferentiableAt ℝ (fun s ↦ dr u x t s) r ∧
    DifferentiableAt ℝ (fun s ↦ v x s r) t ∧
    DifferentiableAt ℝ (fun s ↦ v s t r) x ∧
    DifferentiableAt ℝ (fun s ↦ dx v s t r) x ∧
    DifferentiableAt ℝ (fun s ↦ v x t s) r ∧
    DifferentiableAt ℝ (fun s ↦ dr v x t s) r ∧
    DifferentiableAt ℝ (fun s ↦ s * v x t s) r ∧
    DifferentiableAt ℝ (fun s ↦ p s t r) x ∧
    DifferentiableAt ℝ (fun s ↦ p x t s) r ∧
    dt u x t r + u x t r * dx u x t r + v x t r * dr u x t r =
      -(P / (ρ * V_x ^ 2)) * dx p x t r +
        (ν * L / (V_x * R₀ ^ 2)) * (drr u x t r + (1 / r) * dr u x t r + ε ^ 2 * dxx u x t r) ∧
    ε ^ 2 * (dt v x t r + u x t r * dx v x t r + v x t r * dr v x t r) =
      -(P / (ρ * V_x ^ 2)) * dr p x t r +
        ε ^ 2 * (ν * L / (V_x * R₀ ^ 2)) *
          (drr v x t r + (1 / r) * dr v x t r - v x t r / r ^ 2 + ε ^ 2 * dxx v x t r) ∧
    dx u x t r + (1 / r) * deriv (fun s ↦ s * v x t s) r = 0)

theorem SatisfiesNondimCylindricalNS_def (ε P ρ V_x ν L R₀ : ℝ) (Ω : Set (ℝ × ℝ))
    (u v p : ℝ → ℝ → ℝ → ℝ) (R : ℝ → ℝ → ℝ) :
    SatisfiesNondimCylindricalNS ε P ρ V_x ν L R₀ Ω u v p R ↔
      ρ ≠ 0 ∧ V_x ≠ 0 ∧ R₀ ≠ 0 ∧
      (∀ x t, (x, t) ∈ Ω → 0 < R x t) ∧
      (∀ x t, (x, t) ∈ Ω → ∀ r, 0 < r → r < R x t →
        DifferentiableAt ℝ (fun s ↦ u x s r) t ∧
        DifferentiableAt ℝ (fun s ↦ u s t r) x ∧
        DifferentiableAt ℝ (fun s ↦ dx u s t r) x ∧
        DifferentiableAt ℝ (fun s ↦ u x t s) r ∧
        DifferentiableAt ℝ (fun s ↦ dr u x t s) r ∧
        DifferentiableAt ℝ (fun s ↦ v x s r) t ∧
        DifferentiableAt ℝ (fun s ↦ v s t r) x ∧
        DifferentiableAt ℝ (fun s ↦ dx v s t r) x ∧
        DifferentiableAt ℝ (fun s ↦ v x t s) r ∧
        DifferentiableAt ℝ (fun s ↦ dr v x t s) r ∧
        DifferentiableAt ℝ (fun s ↦ s * v x t s) r ∧
        DifferentiableAt ℝ (fun s ↦ p s t r) x ∧
        DifferentiableAt ℝ (fun s ↦ p x t s) r ∧
        dt u x t r + u x t r * dx u x t r + v x t r * dr u x t r =
          -(P / (ρ * V_x ^ 2)) * dx p x t r +
            (ν * L / (V_x * R₀ ^ 2)) *
              (drr u x t r + (1 / r) * dr u x t r + ε ^ 2 * dxx u x t r) ∧
        ε ^ 2 * (dt v x t r + u x t r * dx v x t r + v x t r * dr v x t r) =
          -(P / (ρ * V_x ^ 2)) * dr p x t r +
            ε ^ 2 * (ν * L / (V_x * R₀ ^ 2)) *
              (drr v x t r + (1 / r) * dr v x t r - v x t r / r ^ 2 + ε ^ 2 * dxx v x t r) ∧
        dx u x t r + (1 / r) * deriv (fun s ↦ s * v x t s) r = 0) := Iff.rfl

/-- Scaled cylindrical Navier–Stokes system under lubrication pressure scaling
`P = ρ V_x^2 / (ε^2 Re)`, guarded by positive radius `0 < R x t` and differentiability of
all occurring derivatives. -/
def SatisfiesScaledCylindricalNS (ε Re : ℝ) (Ω : Set (ℝ × ℝ))
    (u v p : ℝ → ℝ → ℝ → ℝ) (R : ℝ → ℝ → ℝ) : Prop :=
  (∀ x t, (x, t) ∈ Ω → 0 < R x t) ∧
  (∀ x t, (x, t) ∈ Ω → ∀ r, 0 < r → r < R x t →
    DifferentiableAt ℝ (fun s ↦ u x s r) t ∧
    DifferentiableAt ℝ (fun s ↦ u s t r) x ∧
    DifferentiableAt ℝ (fun s ↦ dx u s t r) x ∧
    DifferentiableAt ℝ (fun s ↦ u x t s) r ∧
    DifferentiableAt ℝ (fun s ↦ dr u x t s) r ∧
    DifferentiableAt ℝ (fun s ↦ s * dr u x t s) r ∧
    DifferentiableAt ℝ (fun s ↦ v x s r) t ∧
    DifferentiableAt ℝ (fun s ↦ v s t r) x ∧
    DifferentiableAt ℝ (fun s ↦ dx v s t r) x ∧
    DifferentiableAt ℝ (fun s ↦ v x t s) r ∧
    DifferentiableAt ℝ (fun s ↦ dr v x t s) r ∧
    DifferentiableAt ℝ (fun s ↦ s * v x t s) r ∧
    DifferentiableAt ℝ (fun s ↦ p s t r) x ∧
    DifferentiableAt ℝ (fun s ↦ p x t s) r ∧
    ε ^ 2 * Re * (dt u x t r + u x t r * dx u x t r + v x t r * dr u x t r) =
      -dx p x t r + (1 / r) * deriv (fun s ↦ s * dr u x t s) r + ε ^ 2 * dxx u x t r ∧
    ε ^ 4 * Re * (dt v x t r + u x t r * dx v x t r + v x t r * dr v x t r) =
      -dr p x t r +
        ε ^ 2 * (drr v x t r + (1 / r) * dr v x t r - v x t r / r ^ 2 + ε ^ 2 * dxx v x t r) ∧
    dx u x t r + (1 / r) * deriv (fun s ↦ s * v x t s) r = 0)

theorem SatisfiesScaledCylindricalNS_def (ε Re : ℝ) (Ω : Set (ℝ × ℝ))
    (u v p : ℝ → ℝ → ℝ → ℝ) (R : ℝ → ℝ → ℝ) :
    SatisfiesScaledCylindricalNS ε Re Ω u v p R ↔
      (∀ x t, (x, t) ∈ Ω → 0 < R x t) ∧
      (∀ x t, (x, t) ∈ Ω → ∀ r, 0 < r → r < R x t →
        DifferentiableAt ℝ (fun s ↦ u x s r) t ∧
        DifferentiableAt ℝ (fun s ↦ u s t r) x ∧
        DifferentiableAt ℝ (fun s ↦ dx u s t r) x ∧
        DifferentiableAt ℝ (fun s ↦ u x t s) r ∧
        DifferentiableAt ℝ (fun s ↦ dr u x t s) r ∧
        DifferentiableAt ℝ (fun s ↦ s * dr u x t s) r ∧
        DifferentiableAt ℝ (fun s ↦ v x s r) t ∧
        DifferentiableAt ℝ (fun s ↦ v s t r) x ∧
        DifferentiableAt ℝ (fun s ↦ dx v s t r) x ∧
        DifferentiableAt ℝ (fun s ↦ v x t s) r ∧
        DifferentiableAt ℝ (fun s ↦ dr v x t s) r ∧
        DifferentiableAt ℝ (fun s ↦ s * v x t s) r ∧
        DifferentiableAt ℝ (fun s ↦ p s t r) x ∧
        DifferentiableAt ℝ (fun s ↦ p x t s) r ∧
        ε ^ 2 * Re * (dt u x t r + u x t r * dx u x t r + v x t r * dr u x t r) =
          -dx p x t r + (1 / r) * deriv (fun s ↦ s * dr u x t s) r + ε ^ 2 * dxx u x t r ∧
        ε ^ 4 * Re * (dt v x t r + u x t r * dx v x t r + v x t r * dr v x t r) =
          -dr p x t r +
            ε ^ 2 *
              (drr v x t r + (1 / r) * dr v x t r - v x t r / r ^ 2 + ε ^ 2 * dxx v x t r) ∧
        dx u x t r + (1 / r) * deriv (fun s ↦ s * v x t s) r = 0) := Iff.rfl

/-- Scaled wall constitutive law `p - ε^2 Re (p₀ / (ρ V_x^2)) = τ φ(R) - σ R R_xx`, guarded
by nonzero scales `ρ ≠ 0`, `V_x ≠ 0`, positive radius `0 < R x t`, and twice axial
differentiability of `R`. -/
def SatisfiesScaledConstitutiveLaw (ε Re p₀ ρ V_x τ σ : ℝ) (φ : ℝ → ℝ)
    (Ω : Set (ℝ × ℝ)) (p : ℝ → ℝ → ℝ → ℝ) (R : ℝ → ℝ → ℝ) : Prop :=
  ρ ≠ 0 ∧ V_x ≠ 0 ∧
  (∀ x t, (x, t) ∈ Ω →
    0 < R x t ∧
    DifferentiableAt ℝ (fun s ↦ R s t) x ∧
    DifferentiableAt ℝ (fun s ↦ dx2 R s t) x) ∧
  (∀ x t, (x, t) ∈ Ω → ∀ r, 0 < r → r < R x t →
    p x t r - ε ^ 2 * Re * (p₀ / (ρ * V_x ^ 2)) =
      τ * φ (R x t) - σ * R x t * dxx2 R x t)

theorem SatisfiesScaledConstitutiveLaw_def (ε Re p₀ ρ V_x τ σ : ℝ) (φ : ℝ → ℝ)
    (Ω : Set (ℝ × ℝ)) (p : ℝ → ℝ → ℝ → ℝ) (R : ℝ → ℝ → ℝ) :
    SatisfiesScaledConstitutiveLaw ε Re p₀ ρ V_x τ σ φ Ω p R ↔
      ρ ≠ 0 ∧ V_x ≠ 0 ∧
      (∀ x t, (x, t) ∈ Ω →
        0 < R x t ∧
        DifferentiableAt ℝ (fun s ↦ R s t) x ∧
        DifferentiableAt ℝ (fun s ↦ dx2 R s t) x) ∧
      (∀ x t, (x, t) ∈ Ω → ∀ r, 0 < r → r < R x t →
        p x t r - ε ^ 2 * Re * (p₀ / (ρ * V_x ^ 2)) =
          τ * φ (R x t) - σ * R x t * dxx2 R x t) := Iff.rfl

/-- Preservation of pointwise differentiability under linear coordinate rescaling and scalar
division `s ↦ g (c * s) / d` when `c ≠ 0` and `d ≠ 0`. -/
theorem differentiableAt_comp_const_mul_div_iff {g : ℝ → ℝ} {c d x : ℝ}
    (hc : c ≠ 0) (hd : d ≠ 0) :
    DifferentiableAt ℝ (fun s ↦ g (c * s) / d) x ↔ DifferentiableAt ℝ g (c * x) := by
  constructor
  · intro hcomp
    have hmul : DifferentiableAt ℝ (fun s ↦ g (c * s)) x := by
      have heq : (fun s ↦ g (c * s)) = fun s ↦ d * (g (c * s) / d) := by
        ext s; field_simp [hd]
      rw [heq]; exact hcomp.const_mul d
    have hinv : DifferentiableAt ℝ (fun y : ℝ ↦ c⁻¹ * y) (c * x) :=
      (differentiableAt_id : DifferentiableAt ℝ id (c * x)).const_mul c⁻¹
    have hmul' : DifferentiableAt ℝ (fun s ↦ g (c * s)) (c⁻¹ * (c * x)) := by
      rwa [inv_mul_cancel_left₀ hc]
    have h2 : DifferentiableAt ℝ ((fun s ↦ g (c * s)) ∘ fun y : ℝ ↦ c⁻¹ * y) (c * x) :=
      hmul'.comp (c * x) hinv
    have heq : ((fun s ↦ g (c * s)) ∘ fun y : ℝ ↦ c⁻¹ * y) = g := by
      ext y; simp [mul_inv_cancel_left₀ hc]
    rwa [heq] at h2
  · intro hg
    have hmul : DifferentiableAt ℝ (fun s : ℝ ↦ c * s) x :=
      ((hasDerivAt_id x).const_mul c).differentiableAt
    exact (hg.comp x hmul).div_const d

/-- For `r ≠ 0`, `s ↦ s * g s` is differentiable at `r` iff `g` is differentiable at `r`. -/
theorem differentiableAt_id_mul_iff {g : ℝ → ℝ} {r : ℝ} (hr : r ≠ 0) :
    DifferentiableAt ℝ (fun s ↦ s * g s) r ↔ DifferentiableAt ℝ g r := by
  refine ⟨fun h ↦ ?_, fun hg ↦ differentiableAt_id.mul hg⟩
  have hev : (fun s ↦ (s * g s) / s) =ᶠ[𝓝 r] g := by
    filter_upwards [isOpen_ne.mem_nhds hr] with s (hs : s ≠ 0)
    field_simp [hs]
  exact (h.div differentiableAt_id hr).congr_of_eventuallyEq hev.symm

/-- Derivative of `s ↦ g (c * s)` for `c ≠ 0`. -/
theorem deriv_comp_const_mul {g : ℝ → ℝ} {c x : ℝ} (hc : c ≠ 0) :
    deriv (fun s ↦ g (c * s)) x = c * deriv g (c * x) := by
  by_cases hg : DifferentiableAt ℝ g (c * x)
  · have hmul : HasDerivAt (fun s : ℝ ↦ c * s) c x := by
      simpa using (hasDerivAt_id x).const_mul c
    have hd : HasDerivAt (fun s ↦ g (c * s)) (deriv g (c * x) * c) x := hg.hasDerivAt.comp x hmul
    rw [hd.deriv, mul_comm]
  · have hnot : ¬ DifferentiableAt ℝ (fun s ↦ g (c * s)) x := fun hcomp ↦
      hg ((differentiableAt_comp_const_mul_div_iff hc one_ne_zero).mp (by simpa using hcomp))
    rw [deriv_zero_of_not_differentiableAt hg, deriv_zero_of_not_differentiableAt hnot, mul_zero]

/-- Derivative of `s ↦ g (c * s) / d` for `c ≠ 0`. -/
theorem deriv_comp_const_mul_div (g : ℝ → ℝ) {c d x : ℝ} (hc : c ≠ 0) :
    deriv (fun s ↦ g (c * s) / d) x = (c / d) * deriv g (c * x) := by
  have h : (fun s ↦ g (c * s) / d) = (fun s ↦ d⁻¹ * g (c * s)) := by ext s; ring
  rw [h, deriv_const_mul_field, deriv_comp_const_mul hc]; ring

private lemma radialLaplacian_eq {g : ℝ → ℝ} {r : ℝ} (hg : DifferentiableAt ℝ g r) (hr : r ≠ 0) :
    (1 / r) * deriv (fun s ↦ s * g s) r = deriv g r + (1 / r) * g r := by
  have h1 : HasDerivAt (fun s ↦ s * g s) (1 * g r + r * deriv g r) r :=
    (hasDerivAt_id r).fun_mul hg.hasDerivAt
  rw [h1.deriv]; field_simp; ring

private lemma scale_dx_div {L T0 R0 d : ℝ} (hL : L ≠ 0) (f : ℝ → ℝ → ℝ → ℝ) (x t r : ℝ) :
    dx (fun a b e ↦ f (L * a) (T0 * b) (R0 * e) / d) x t r =
      (L / d) * dx f (L * x) (T0 * t) (R0 * r) := by
  rw [dx_apply, dx_apply]; exact deriv_comp_const_mul_div (fun s ↦ f s (T0 * t) (R0 * r)) hL

private lemma scale_dt_div {L T0 R0 d : ℝ} (hT : T0 ≠ 0) (f : ℝ → ℝ → ℝ → ℝ) (x t r : ℝ) :
    dt (fun a b e ↦ f (L * a) (T0 * b) (R0 * e) / d) x t r =
      (T0 / d) * dt f (L * x) (T0 * t) (R0 * r) := by
  rw [dt_apply, dt_apply]; exact deriv_comp_const_mul_div (fun s ↦ f (L * x) s (R0 * r)) hT

private lemma scale_dr_div {L T0 R0 d : ℝ} (hR : R0 ≠ 0) (f : ℝ → ℝ → ℝ → ℝ) (x t r : ℝ) :
    dr (fun a b e ↦ f (L * a) (T0 * b) (R0 * e) / d) x t r =
      (R0 / d) * dr f (L * x) (T0 * t) (R0 * r) := by
  rw [dr_apply, dr_apply]; exact deriv_comp_const_mul_div (fun s ↦ f (L * x) (T0 * t) s) hR

private lemma scale_dxx_div {L T0 R0 d : ℝ} (hL : L ≠ 0) (f : ℝ → ℝ → ℝ → ℝ) (x t r : ℝ) :
    dxx (fun a b e ↦ f (L * a) (T0 * b) (R0 * e) / d) x t r =
      (L ^ 2 / d) * dxx f (L * x) (T0 * t) (R0 * r) := by
  have h1 : dx (fun a b e ↦ f (L * a) (T0 * b) (R0 * e) / d) =
      fun a b e ↦ (L / d) * dx f (L * a) (T0 * b) (R0 * e) :=
    funext (fun a ↦ funext (fun b ↦ funext (scale_dx_div hL f a b)))
  conv_lhs => rw [dxx_apply, h1, dx_apply]
  rw [deriv_const_mul_field, deriv_comp_const_mul (g := fun s ↦ dx f s (T0 * t) (R0 * r)) hL,
    dxx_apply, dx_apply]; ring

private lemma scale_drr_div {L T0 R0 d : ℝ} (hR : R0 ≠ 0) (f : ℝ → ℝ → ℝ → ℝ) (x t r : ℝ) :
    drr (fun a b e ↦ f (L * a) (T0 * b) (R0 * e) / d) x t r =
      (R0 ^ 2 / d) * drr f (L * x) (T0 * t) (R0 * r) := by
  have h1 : dr (fun a b e ↦ f (L * a) (T0 * b) (R0 * e) / d) =
      fun a b e ↦ (R0 / d) * dr f (L * a) (T0 * b) (R0 * e) :=
    funext (fun a ↦ funext (fun b ↦ funext (scale_dr_div hR f a b)))
  conv_lhs => rw [drr_apply, h1, dr_apply]
  rw [deriv_const_mul_field, deriv_comp_const_mul (g := fun s ↦ dr f (L * x) (T0 * t) s) hR,
    drr_apply, dr_apply]; ring

private lemma scale_dx_diff_iff {L T0 R0 d : ℝ} (hL : L ≠ 0) (hd : d ≠ 0)
    (f : ℝ → ℝ → ℝ → ℝ) (x t r : ℝ) :
    DifferentiableAt ℝ (fun s ↦ dx (fun a b e ↦ f (L * a) (T0 * b) (R0 * e) / d) s t r) x ↔
      DifferentiableAt ℝ (fun s ↦ dx f s (T0 * t) (R0 * r)) (L * x) := by
  have hfun : (fun s ↦ dx (fun a b e ↦ f (L * a) (T0 * b) (R0 * e) / d) s t r) =
      fun s ↦ dx f (L * s) (T0 * t) (R0 * r) / (d / L) := by
    ext s; rw [scale_dx_div hL]; field_simp [hL, hd]
  rw [hfun]
  exact differentiableAt_comp_const_mul_div_iff hL (div_ne_zero hd hL)

private lemma scale_dr_diff_iff {L T0 R0 d : ℝ} (hR : R0 ≠ 0) (hd : d ≠ 0)
    (f : ℝ → ℝ → ℝ → ℝ) (x t r : ℝ) :
    DifferentiableAt ℝ (fun s ↦ dr (fun a b e ↦ f (L * a) (T0 * b) (R0 * e) / d) x t s) r ↔
      DifferentiableAt ℝ (fun s ↦ dr f (L * x) (T0 * t) s) (R0 * r) := by
  have hfun : (fun s ↦ dr (fun a b e ↦ f (L * a) (T0 * b) (R0 * e) / d) x t s) =
      fun s ↦ dr f (L * x) (T0 * t) (R0 * s) / (d / R0) := by
    ext s; rw [scale_dr_div hR]; field_simp [hR, hd]
  rw [hfun]
  exact differentiableAt_comp_const_mul_div_iff hR (div_ne_zero hd hR)

private lemma scale_id_mul_diff_iff {L T0 R0 d : ℝ} (hR : R0 ≠ 0) (hd : d ≠ 0)
    (f : ℝ → ℝ → ℝ → ℝ) (x t r : ℝ) :
    DifferentiableAt ℝ (fun s ↦ s * (f (L * x) (T0 * t) (R0 * s) / d)) r ↔
      DifferentiableAt ℝ (fun y ↦ y * f (L * x) (T0 * t) y) (R0 * r) := by
  have hfun : (fun s ↦ s * (f (L * x) (T0 * t) (R0 * s) / d)) =
      fun s ↦ ((R0 * s) * f (L * x) (T0 * t) (R0 * s)) / (R0 * d) := by
    ext s; field_simp [hR, hd]
  rw [hfun]
  exact differentiableAt_comp_const_mul_div_iff
    (g := fun y ↦ y * f (L * x) (T0 * t) y) hR (mul_ne_zero hR hd)

private lemma scale2_dx_diff_iff {d L T0 : ℝ} (hL : L ≠ 0) (hd : d ≠ 0)
    (g : ℝ → ℝ → ℝ) (x t : ℝ) :
    DifferentiableAt ℝ (fun s ↦ dx2 (fun a b ↦ g (L * a) (T0 * b) / d) s t) x ↔
      DifferentiableAt ℝ (fun s ↦ dx2 g s (T0 * t)) (L * x) := by
  have hfun : (fun s ↦ dx2 (fun a b ↦ g (L * a) (T0 * b) / d) s t) =
      fun s ↦ dx2 g (L * s) (T0 * t) / (d / L) := by
    ext s; rw [dx2_apply, dx2_apply, deriv_comp_const_mul_div (fun y ↦ g y (T0 * t)) hL]
    field_simp [hL, hd]
  rw [hfun]
  exact differentiableAt_comp_const_mul_div_iff
    (g := fun s ↦ dx2 g s (T0 * t)) hL (div_ne_zero hd hL)

/-- Scaling of `dt2` under `(x, t) ↦ (L * x, T₀ * t)` and division by `d`. -/
theorem scale2_dt_div {d L T0 : ℝ} (hc : T0 ≠ 0) (g : ℝ → ℝ → ℝ) (x t : ℝ) :
    dt2 (fun a b ↦ g (L * a) (T0 * b) / d) x t = (T0 / d) * dt2 g (L * x) (T0 * t) := by
  rw [dt2_apply, dt2_apply]; exact deriv_comp_const_mul_div (fun s ↦ g (L * x) s) hc

/-- Scaling of `dx2` under `(x, t) ↦ (L * x, T₀ * t)` and division by `d`. -/
theorem scale2_dx_div {d L T0 : ℝ} (hc : L ≠ 0) (g : ℝ → ℝ → ℝ) (x t : ℝ) :
    dx2 (fun a b ↦ g (L * a) (T0 * b) / d) x t = (L / d) * dx2 g (L * x) (T0 * t) := by
  rw [dx2_apply, dx2_apply]; exact deriv_comp_const_mul_div (fun s ↦ g s (T0 * t)) hc

/-- Scaling of `dxx2` under `(x, t) ↦ (L * x, T₀ * t)` and division by `d`. -/
theorem scale2_dxx_div {d L T0 : ℝ} (hc : L ≠ 0) (g : ℝ → ℝ → ℝ) (x t : ℝ) :
    dxx2 (fun a b ↦ g (L * a) (T0 * b) / d) x t = (L ^ 2 / d) * dxx2 g (L * x) (T0 * t) := by
  have h1 : dx2 (fun a b ↦ g (L * a) (T0 * b) / d) =
      fun a b ↦ (L / d) * dx2 g (L * a) (T0 * b) := funext (fun a ↦ funext (scale2_dx_div hc g a))
  conv_lhs => rw [dxx2_apply, h1, dx2_apply]
  rw [deriv_const_mul_field, deriv_comp_const_mul (g := fun s ↦ dx2 g s (T0 * t)) hc,
    dxx2_apply, dx2_apply]; ring

/-- Scaling of `dxxx2` under `(x, t) ↦ (L * x, T₀ * t)` and division by `d`. -/
theorem scale2_dxxx_div {d L T0 : ℝ} (hc : L ≠ 0) (g : ℝ → ℝ → ℝ) (x t : ℝ) :
    dxxx2 (fun a b ↦ g (L * a) (T0 * b) / d) x t =
      (L ^ 3 / d) * dxxx2 g (L * x) (T0 * t) := by
  have h1 : dxx2 (fun a b ↦ g (L * a) (T0 * b) / d) =
      fun a b ↦ (L ^ 2 / d) * dxx2 g (L * a) (T0 * b) :=
    funext (fun a ↦ funext (scale2_dxx_div hc g a))
  conv_lhs => rw [dxxx2_apply, h1, dx2_apply]
  rw [deriv_const_mul_field, deriv_comp_const_mul (g := fun s ↦ dxx2 g s (T0 * t)) hc,
    dxxx2_apply, dx2_apply]; ring

/-- Equivalence between dimensional cylindrical Navier–Stokes and intermediate nondimensional
cylindrical Navier–Stokes under lubrication variable rescaling. -/
theorem cylindricalNS_rescaling_iff {ρ ν L R₀ V_x P : ℝ}
    (hρ : 0 < ρ) (hL : 0 < L) (hR₀ : 0 < R₀) (hV : 0 < V_x) (hP : 0 < P)
    {Ω : Set (ℝ × ℝ)} {u v p : ℝ → ℝ → ℝ → ℝ} {R : ℝ → ℝ → ℝ} :
    SatisfiesCylindricalNS ρ ν Ω u v p R ↔
      SatisfiesNondimCylindricalNS (aspectRatio R₀ L) P ρ V_x ν L R₀
        (scaleDomain L V_x Ω) (scaleAxialVel V_x L R₀ u) (scaleRadialVel V_x L R₀ v)
        (scalePressure P L V_x R₀ p) (scaleRadius R₀ L V_x R) := by
  have hc_t : L / V_x ≠ 0 := div_ne_zero hL.ne' hV.ne'
  have hc_v : (R₀ / L) * V_x ≠ 0 := mul_ne_zero (div_ne_zero hR₀.ne' hL.ne') hV.ne'
  have h_pt : ∀ x' t' r', 0 < r' →
      (DifferentiableAt ℝ (fun s ↦ scaleAxialVel V_x L R₀ u x' s r') t' ↔
        DifferentiableAt ℝ (fun s ↦ u (L * x') s (R₀ * r')) ((L / V_x) * t')) ∧
      (DifferentiableAt ℝ (fun s ↦ scaleAxialVel V_x L R₀ u s t' r') x' ↔
        DifferentiableAt ℝ (fun s ↦ u s ((L / V_x) * t') (R₀ * r')) (L * x')) ∧
      (DifferentiableAt ℝ (fun s ↦ dx (scaleAxialVel V_x L R₀ u) s t' r') x' ↔
        DifferentiableAt ℝ (fun s ↦ dx u s ((L / V_x) * t') (R₀ * r')) (L * x')) ∧
      (DifferentiableAt ℝ (fun s ↦ scaleAxialVel V_x L R₀ u x' t' s) r' ↔
        DifferentiableAt ℝ (fun s ↦ u (L * x') ((L / V_x) * t') s) (R₀ * r')) ∧
      (DifferentiableAt ℝ (fun s ↦ dr (scaleAxialVel V_x L R₀ u) x' t' s) r' ↔
        DifferentiableAt ℝ (fun s ↦ dr u (L * x') ((L / V_x) * t') s) (R₀ * r')) ∧
      (DifferentiableAt ℝ (fun s ↦ scaleRadialVel V_x L R₀ v x' s r') t' ↔
        DifferentiableAt ℝ (fun s ↦ v (L * x') s (R₀ * r')) ((L / V_x) * t')) ∧
      (DifferentiableAt ℝ (fun s ↦ scaleRadialVel V_x L R₀ v s t' r') x' ↔
        DifferentiableAt ℝ (fun s ↦ v s ((L / V_x) * t') (R₀ * r')) (L * x')) ∧
      (DifferentiableAt ℝ (fun s ↦ dx (scaleRadialVel V_x L R₀ v) s t' r') x' ↔
        DifferentiableAt ℝ (fun s ↦ dx v s ((L / V_x) * t') (R₀ * r')) (L * x')) ∧
      (DifferentiableAt ℝ (fun s ↦ scaleRadialVel V_x L R₀ v x' t' s) r' ↔
        DifferentiableAt ℝ (fun s ↦ v (L * x') ((L / V_x) * t') s) (R₀ * r')) ∧
      (DifferentiableAt ℝ (fun s ↦ dr (scaleRadialVel V_x L R₀ v) x' t' s) r' ↔
        DifferentiableAt ℝ (fun s ↦ dr v (L * x') ((L / V_x) * t') s) (R₀ * r')) ∧
      (DifferentiableAt ℝ (fun s ↦ s * scaleRadialVel V_x L R₀ v x' t' s) r' ↔
        DifferentiableAt ℝ (fun s ↦ s * v (L * x') ((L / V_x) * t') s) (R₀ * r')) ∧
      (DifferentiableAt ℝ (fun s ↦ scalePressure P L V_x R₀ p s t' r') x' ↔
        DifferentiableAt ℝ (fun s ↦ p s ((L / V_x) * t') (R₀ * r')) (L * x')) ∧
      (DifferentiableAt ℝ (fun s ↦ scalePressure P L V_x R₀ p x' t' s) r' ↔
        DifferentiableAt ℝ (fun s ↦ p (L * x') ((L / V_x) * t') s) (R₀ * r')) ∧
      (dt (scaleAxialVel V_x L R₀ u) x' t' r' +
          scaleAxialVel V_x L R₀ u x' t' r' * dx (scaleAxialVel V_x L R₀ u) x' t' r' +
          scaleRadialVel V_x L R₀ v x' t' r' * dr (scaleAxialVel V_x L R₀ u) x' t' r' =
        -(P / (ρ * V_x ^ 2)) * dx (scalePressure P L V_x R₀ p) x' t' r' +
          (ν * L / (V_x * R₀ ^ 2)) * (drr (scaleAxialVel V_x L R₀ u) x' t' r' +
            (1 / r') * dr (scaleAxialVel V_x L R₀ u) x' t' r' +
            aspectRatio R₀ L ^ 2 * dxx (scaleAxialVel V_x L R₀ u) x' t' r') ↔
        dt u (L * x') ((L / V_x) * t') (R₀ * r') +
          u (L * x') ((L / V_x) * t') (R₀ * r') * dx u (L * x') ((L / V_x) * t') (R₀ * r') +
          v (L * x') ((L / V_x) * t') (R₀ * r') * dr u (L * x') ((L / V_x) * t') (R₀ * r') =
        -(1 / ρ) * dx p (L * x') ((L / V_x) * t') (R₀ * r') +
          ν * (drr u (L * x') ((L / V_x) * t') (R₀ * r') +
            (1 / (R₀ * r')) * dr u (L * x') ((L / V_x) * t') (R₀ * r') +
            dxx u (L * x') ((L / V_x) * t') (R₀ * r'))) ∧
      (aspectRatio R₀ L ^ 2 * (dt (scaleRadialVel V_x L R₀ v) x' t' r' +
          scaleAxialVel V_x L R₀ u x' t' r' * dx (scaleRadialVel V_x L R₀ v) x' t' r' +
          scaleRadialVel V_x L R₀ v x' t' r' * dr (scaleRadialVel V_x L R₀ v) x' t' r') =
        -(P / (ρ * V_x ^ 2)) * dr (scalePressure P L V_x R₀ p) x' t' r' +
          aspectRatio R₀ L ^ 2 * (ν * L / (V_x * R₀ ^ 2)) *
            (drr (scaleRadialVel V_x L R₀ v) x' t' r' +
              (1 / r') * dr (scaleRadialVel V_x L R₀ v) x' t' r' -
              scaleRadialVel V_x L R₀ v x' t' r' / r' ^ 2 +
              aspectRatio R₀ L ^ 2 * dxx (scaleRadialVel V_x L R₀ v) x' t' r') ↔
        dt v (L * x') ((L / V_x) * t') (R₀ * r') +
          u (L * x') ((L / V_x) * t') (R₀ * r') * dx v (L * x') ((L / V_x) * t') (R₀ * r') +
          v (L * x') ((L / V_x) * t') (R₀ * r') * dr v (L * x') ((L / V_x) * t') (R₀ * r') =
        -(1 / ρ) * dr p (L * x') ((L / V_x) * t') (R₀ * r') +
          ν * (drr v (L * x') ((L / V_x) * t') (R₀ * r') +
            (1 / (R₀ * r')) * dr v (L * x') ((L / V_x) * t') (R₀ * r') -
            v (L * x') ((L / V_x) * t') (R₀ * r') / (R₀ * r') ^ 2 +
            dxx v (L * x') ((L / V_x) * t') (R₀ * r'))) ∧
      (dx (scaleAxialVel V_x L R₀ u) x' t' r' +
          (1 / r') * deriv (fun s ↦ s * scaleRadialVel V_x L R₀ v x' t' s) r' = 0 ↔
        dx u (L * x') ((L / V_x) * t') (R₀ * r') +
          (1 / (R₀ * r')) * deriv (fun y ↦ y * v (L * x') ((L / V_x) * t') y) (R₀ * r') = 0) := by
    intro x' t' r' _
    have hu_unfold : scaleAxialVel V_x L R₀ u =
        fun a b e ↦ u (L * a) ((L / V_x) * b) (R₀ * e) / V_x := rfl
    have hv_unfold : scaleRadialVel V_x L R₀ v =
        fun a b e ↦ v (L * a) ((L / V_x) * b) (R₀ * e) / ((R₀ / L) * V_x) := rfl
    have hp_unfold : scalePressure P L V_x R₀ p =
        fun a b e ↦ p (L * a) ((L / V_x) * b) (R₀ * e) / P := rfl
    have hdiv : (1 / r') * deriv (fun s ↦ s * scaleRadialVel V_x L R₀ v x' t' s) r' =
        (L / V_x) * ((1 / (R₀ * r')) *
          deriv (fun y ↦ y * v (L * x') ((L / V_x) * t') y) (R₀ * r')) := by
      have hfun : (fun s ↦ s * scaleRadialVel V_x L R₀ v x' t' s) =
          fun s ↦ (L / (R₀ ^ 2 * V_x)) * ((R₀ * s) * v (L * x') ((L / V_x) * t') (R₀ * s)) := by
        ext s; rw [scaleRadialVel_apply]; field_simp
      rw [hfun, deriv_const_mul_field,
        deriv_comp_const_mul (g := fun y ↦ y * v (L * x') ((L / V_x) * t') y) hR₀.ne']
      field_simp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hu_unfold]; exact differentiableAt_comp_const_mul_div_iff
        (g := fun s ↦ u (L * x') s (R₀ * r')) hc_t hV.ne'
    · rw [hu_unfold]; exact differentiableAt_comp_const_mul_div_iff
        (g := fun s ↦ u s ((L / V_x) * t') (R₀ * r')) hL.ne' hV.ne'
    · rw [hu_unfold]; exact scale_dx_diff_iff hL.ne' hV.ne' u x' t' r'
    · rw [hu_unfold]; exact differentiableAt_comp_const_mul_div_iff
        (g := fun s ↦ u (L * x') ((L / V_x) * t') s) hR₀.ne' hV.ne'
    · rw [hu_unfold]; exact scale_dr_diff_iff hR₀.ne' hV.ne' u x' t' r'
    · rw [hv_unfold]; exact differentiableAt_comp_const_mul_div_iff
        (g := fun s ↦ v (L * x') s (R₀ * r')) hc_t hc_v
    · rw [hv_unfold]; exact differentiableAt_comp_const_mul_div_iff
        (g := fun s ↦ v s ((L / V_x) * t') (R₀ * r')) hL.ne' hc_v
    · rw [hv_unfold]; exact scale_dx_diff_iff hL.ne' hc_v v x' t' r'
    · rw [hv_unfold]; exact differentiableAt_comp_const_mul_div_iff
        (g := fun s ↦ v (L * x') ((L / V_x) * t') s) hR₀.ne' hc_v
    · rw [hv_unfold]; exact scale_dr_diff_iff hR₀.ne' hc_v v x' t' r'
    · rw [hv_unfold]; exact scale_id_mul_diff_iff hR₀.ne' hc_v v x' t' r'
    · rw [hp_unfold]; exact differentiableAt_comp_const_mul_div_iff
        (g := fun s ↦ p s ((L / V_x) * t') (R₀ * r')) hL.ne' hP.ne'
    · rw [hp_unfold]; exact differentiableAt_comp_const_mul_div_iff
        (g := fun s ↦ p (L * x') ((L / V_x) * t') s) hR₀.ne' hP.ne'
    · rw [hu_unfold, hv_unfold, hp_unfold]
      simp only [aspectRatio_apply, scale_dt_div hc_t, scale_dx_div hL.ne', scale_dr_div hR₀.ne',
        scale_dxx_div hL.ne', scale_drr_div hR₀.ne']
      have h1 : L / V_x / V_x * dt u (L * x') (L / V_x * t') (R₀ * r') +
          u (L * x') (L / V_x * t') (R₀ * r') / V_x *
            (L / V_x * dx u (L * x') (L / V_x * t') (R₀ * r')) +
          v (L * x') (L / V_x * t') (R₀ * r') / (R₀ / L * V_x) *
            (R₀ / V_x * dr u (L * x') (L / V_x * t') (R₀ * r')) =
          (L / V_x ^ 2) * (dt u (L * x') (L / V_x * t') (R₀ * r') +
            u (L * x') (L / V_x * t') (R₀ * r') * dx u (L * x') (L / V_x * t') (R₀ * r') +
            v (L * x') (L / V_x * t') (R₀ * r') * dr u (L * x') (L / V_x * t') (R₀ * r')) := by
        field_simp
      have h2 : -(P / (ρ * V_x ^ 2)) * (L / P * dx p (L * x') (L / V_x * t') (R₀ * r')) +
          ν * L / (V_x * R₀ ^ 2) * (R₀ ^ 2 / V_x * drr u (L * x') (L / V_x * t') (R₀ * r') +
            1 / r' * (R₀ / V_x * dr u (L * x') (L / V_x * t') (R₀ * r')) +
            (R₀ / L) ^ 2 * (L ^ 2 / V_x * dxx u (L * x') (L / V_x * t') (R₀ * r'))) =
          (L / V_x ^ 2) * (-(1 / ρ) * dx p (L * x') (L / V_x * t') (R₀ * r') +
            ν * (drr u (L * x') (L / V_x * t') (R₀ * r') +
              1 / (R₀ * r') * dr u (L * x') (L / V_x * t') (R₀ * r') +
              dxx u (L * x') (L / V_x * t') (R₀ * r'))) := by field_simp
      rw [h1, h2]; exact mul_left_cancel_iff_of_pos (div_pos hL (sq_pos_of_pos hV))
    · rw [hu_unfold, hv_unfold, hp_unfold]
      simp only [aspectRatio_apply, scale_dt_div hc_t, scale_dx_div hL.ne', scale_dr_div hR₀.ne',
        scale_dxx_div hL.ne', scale_drr_div hR₀.ne']
      have h1 : (R₀ / L) ^ 2 * (L / V_x / (R₀ / L * V_x) * dt v (L * x') (L / V_x * t') (R₀ * r') +
          u (L * x') (L / V_x * t') (R₀ * r') / V_x *
            (L / (R₀ / L * V_x) * dx v (L * x') (L / V_x * t') (R₀ * r')) +
          v (L * x') (L / V_x * t') (R₀ * r') / (R₀ / L * V_x) *
            (R₀ / (R₀ / L * V_x) * dr v (L * x') (L / V_x * t') (R₀ * r'))) =
          (R₀ / V_x ^ 2) * (dt v (L * x') (L / V_x * t') (R₀ * r') +
            u (L * x') (L / V_x * t') (R₀ * r') * dx v (L * x') (L / V_x * t') (R₀ * r') +
            v (L * x') (L / V_x * t') (R₀ * r') * dr v (L * x') (L / V_x * t') (R₀ * r')) := by
        field_simp
      have h2 : -(P / (ρ * V_x ^ 2)) * (R₀ / P * dr p (L * x') (L / V_x * t') (R₀ * r')) +
          (R₀ / L) ^ 2 * (ν * L / (V_x * R₀ ^ 2)) *
            (R₀ ^ 2 / (R₀ / L * V_x) * drr v (L * x') (L / V_x * t') (R₀ * r') +
              1 / r' * (R₀ / (R₀ / L * V_x) * dr v (L * x') (L / V_x * t') (R₀ * r')) -
              v (L * x') (L / V_x * t') (R₀ * r') / (R₀ / L * V_x) / r' ^ 2 +
              (R₀ / L) ^ 2 * (L ^ 2 / (R₀ / L * V_x) * dxx v (L * x') (L / V_x * t') (R₀ * r'))) =
          (R₀ / V_x ^ 2) * (-(1 / ρ) * dr p (L * x') (L / V_x * t') (R₀ * r') +
            ν * (drr v (L * x') (L / V_x * t') (R₀ * r') +
              1 / (R₀ * r') * dr v (L * x') (L / V_x * t') (R₀ * r') -
              v (L * x') (L / V_x * t') (R₀ * r') / (R₀ * r') ^ 2 +
              dxx v (L * x') (L / V_x * t') (R₀ * r'))) := by field_simp
      rw [h1, h2]; exact mul_left_cancel_iff_of_pos (div_pos hR₀ (sq_pos_of_pos hV))
    · rw [hu_unfold, scale_dx_div hL.ne', hdiv, ← mul_add]
      exact mul_eq_zero_iff_left hc_t
  rw [SatisfiesCylindricalNS_def, SatisfiesNondimCylindricalNS_def]
  constructor
  · rintro ⟨_, hR_pos, hNS⟩
    refine ⟨hρ.ne', hV.ne', hR₀.ne', ?_, ?_⟩
    · intro x' t' hxt
      rw [mem_scaleDomain_iff] at hxt
      rw [scaleRadius_apply]
      exact div_pos (hR_pos _ _ hxt) hR₀
    · intro x' t' hxt r' hr'0 hr'R
      rw [mem_scaleDomain_iff] at hxt
      rw [scaleRadius_apply, lt_div_iff₀ hR₀, mul_comm] at hr'R
      have h0 := hNS (L * x') ((L / V_x) * t') hxt (R₀ * r') (mul_pos hR₀ hr'0) hr'R
      obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, e1, e2, e3⟩ :=
        h_pt x' t' r' hr'0
      exact ⟨d1.mpr h0.1, d2.mpr h0.2.1, d3.mpr h0.2.2.1, d4.mpr h0.2.2.2.1,
        d5.mpr h0.2.2.2.2.1, d6.mpr h0.2.2.2.2.2.1, d7.mpr h0.2.2.2.2.2.2.1,
        d8.mpr h0.2.2.2.2.2.2.2.1, d9.mpr h0.2.2.2.2.2.2.2.2.1, d10.mpr h0.2.2.2.2.2.2.2.2.2.1,
        d11.mpr h0.2.2.2.2.2.2.2.2.2.2.1, d12.mpr h0.2.2.2.2.2.2.2.2.2.2.2.1,
        d13.mpr h0.2.2.2.2.2.2.2.2.2.2.2.2.1, e1.mpr h0.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        e2.mpr h0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, e3.mpr h0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  · rintro ⟨_, _, _, hR_pos, hNS⟩
    refine ⟨hρ.ne', ?_, ?_⟩
    · intro x t hxt
      set x' := x / L; set t' := (V_x / L) * t
      have hx : L * x' = x := mul_div_cancel₀ x hL.ne'
      have ht : (L / V_x) * t' = t := by dsimp [t']; field_simp
      have hr'pos := hR_pos x' t' (by rw [mem_scaleDomain_iff, hx, ht]; exact hxt)
      rw [scaleRadius_apply, hx, ht, div_pos_iff] at hr'pos
      rcases hr'pos with ⟨hp, _⟩ | ⟨_, hn⟩
      · exact hp
      · linarith [hR₀]
    · intro x t hxt r hr0 hrR
      set x' := x / L; set t' := (V_x / L) * t; set r' := r / R₀
      have hx : L * x' = x := mul_div_cancel₀ x hL.ne'
      have ht : (L / V_x) * t' = t := by dsimp [t']; field_simp
      have hr : R₀ * r' = r := mul_div_cancel₀ r hR₀.ne'
      have hr'0 : 0 < r' := div_pos hr0 hR₀
      have h0 := hNS x' t' (by rw [mem_scaleDomain_iff, hx, ht]; exact hxt) r' hr'0
        (by rw [scaleRadius_apply, hx, ht]; exact div_lt_div_of_pos_right hrR hR₀)
      obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, e1, e2, e3⟩ :=
        h_pt x' t' r' hr'0
      rw [hx, ht, hr] at d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 d11 d12 d13 e1 e2 e3
      exact ⟨d1.mp h0.1, d2.mp h0.2.1, d3.mp h0.2.2.1, d4.mp h0.2.2.2.1,
        d5.mp h0.2.2.2.2.1, d6.mp h0.2.2.2.2.2.1, d7.mp h0.2.2.2.2.2.2.1,
        d8.mp h0.2.2.2.2.2.2.2.1, d9.mp h0.2.2.2.2.2.2.2.2.1, d10.mp h0.2.2.2.2.2.2.2.2.2.1,
        d11.mp h0.2.2.2.2.2.2.2.2.2.2.1, d12.mp h0.2.2.2.2.2.2.2.2.2.2.2.1,
        d13.mp h0.2.2.2.2.2.2.2.2.2.2.2.2.1, e1.mp h0.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
        e2.mp h0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1, e3.mp h0.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

/-- Equivalence between the intermediate nondimensional system and the scaled lubrication system
when `P = pressureScale ρ V_x R₀ L ν`. -/
theorem scaledCylindricalNS_iff_nondim {ρ ν L R₀ V_x : ℝ}
    (hρ : 0 < ρ) (hL : 0 < L) (hR₀ : 0 < R₀) (hV : 0 < V_x) (hν : 0 < ν)
    {Ω : Set (ℝ × ℝ)} {u v p : ℝ → ℝ → ℝ → ℝ} {R : ℝ → ℝ → ℝ} :
    SatisfiesNondimCylindricalNS (aspectRatio R₀ L) (pressureScale ρ V_x R₀ L ν) ρ V_x ν L R₀
        Ω u v p R ↔
      SatisfiesScaledCylindricalNS (aspectRatio R₀ L) (reynoldsNumber L V_x ν) Ω u v p R := by
  have h_coeff : ν * L / (V_x * R₀ ^ 2) =
      1 / (aspectRatio R₀ L ^ 2 * reynoldsNumber L V_x ν) := by
    rw [aspectRatio_apply, reynoldsNumber_apply]; field_simp
  have h_pcoeff : pressureScale ρ V_x R₀ L ν / (ρ * V_x ^ 2) =
      1 / (aspectRatio R₀ L ^ 2 * reynoldsNumber L V_x ν) := by
    rw [pressureScale_apply]; field_simp
  have h_prod_pos : 0 < aspectRatio R₀ L ^ 2 * reynoldsNumber L V_x ν := by
    rw [aspectRatio_apply, reynoldsNumber_apply]; positivity
  set K := aspectRatio R₀ L ^ 2 * reynoldsNumber L V_x ν
  have hK : K ≠ 0 := h_prod_pos.ne'
  rw [SatisfiesNondimCylindricalNS_def, SatisfiesScaledCylindricalNS_def]
  constructor
  · rintro ⟨_, _, _, hR_pos, hNS⟩
    refine ⟨hR_pos, fun x t hxt r hr0 hrR ↦ ?_⟩
    obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, h1, h2, h3⟩ :=
      hNS x t hxt r hr0 hrR
    have hdrr : deriv (dr u x t) r = drr u x t r := rfl
    rw [h_coeff, h_pcoeff] at h1 h2
    refine ⟨d1, d2, d3, d4, d5, (differentiableAt_id_mul_iff hr0.ne').mpr d5,
      d6, d7, d8, d9, d10, d11, d12, d13, ?_, ?_, h3⟩
    · have h1' := congrArg (fun z ↦ K * z) h1
      rw [h1', radialLaplacian_eq d5 hr0.ne', hdrr]; field_simp; ring
    · have h2' := congrArg (fun z ↦ K * z) h2
      have h_lhs : aspectRatio R₀ L ^ 4 * reynoldsNumber L V_x ν *
            (dt v x t r + u x t r * dx v x t r + v x t r * dr v x t r) =
          K * (aspectRatio R₀ L ^ 2 *
            (dt v x t r + u x t r * dx v x t r + v x t r * dr v x t r)) := by dsimp [K]; ring
      rw [h_lhs, h2']; field_simp
  · rintro ⟨hR_pos, hNS⟩
    refine ⟨hρ.ne', hV.ne', hR₀.ne', hR_pos, fun x t hxt r hr0 hrR ↦ ?_⟩
    obtain ⟨d1, d2, d3, d4, d5, _, d6, d7, d8, d9, d10, d11, d12, d13, h1, h2, h3⟩ :=
      hNS x t hxt r hr0 hrR
    have hdrr : deriv (dr u x t) r = drr u x t r := rfl
    rw [h_coeff, h_pcoeff]
    refine ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9, d10, d11, d12, d13, ?_, ?_, h3⟩
    · apply mul_left_cancel₀ hK
      have h_lhs : K * (dt u x t r + u x t r * dx u x t r + v x t r * dr u x t r) =
          -dx p x t r + (drr u x t r + 1 / r * dr u x t r) +
            aspectRatio R₀ L ^ 2 * dxx u x t r := by
        rw [h1, radialLaplacian_eq d5 hr0.ne', hdrr]
      rw [h_lhs]; field_simp; ring
    · apply mul_left_cancel₀ hK
      have h_lhs : K * (aspectRatio R₀ L ^ 2 *
            (dt v x t r + u x t r * dx v x t r + v x t r * dr v x t r)) =
          aspectRatio R₀ L ^ 4 * reynoldsNumber L V_x ν *
            (dt v x t r + u x t r * dx v x t r + v x t r * dr v x t r) := by dsimp [K]; ring
      rw [h_lhs, h2]; field_simp

/-- Equivalence between dimensional constitutive law and scaled constitutive law under lubrication
rescaling. -/
theorem constitutiveLaw_rescaling_iff {p₀ G R₀ T ρ ν L V_x : ℝ}
    (hρ : 0 < ρ) (hL : 0 < L) (hR₀ : 0 < R₀) (hV : 0 < V_x) (hν : 0 < ν) (hT : T ≠ 0)
    {φ : ℝ → ℝ} {Ω : Set (ℝ × ℝ)} {p : ℝ → ℝ → ℝ → ℝ} {R : ℝ → ℝ → ℝ} :
    SatisfiesConstitutiveLaw p₀ G R₀ T φ Ω p R ↔
      SatisfiesScaledConstitutiveLaw (aspectRatio R₀ L) (reynoldsNumber L V_x ν) p₀ ρ V_x
        (tubeNumber R₀ L V_x ν G ρ) (scaledTension R₀ L ρ ν V_x T) φ
        (scaleDomain L V_x Ω) (scalePressure (pressureScale ρ V_x R₀ L ν) L V_x R₀ p)
        (scaleRadius R₀ L V_x R) := by
  set P := pressureScale ρ V_x R₀ L ν
  have hP_eq : P = ρ * ν * L * V_x / R₀ ^ 2 :=
    pressureScale_eq hρ.ne' hL.ne' hV.ne' hR₀.ne' hν.ne'
  have hP_pos : 0 < P := by rw [hP_eq]; positivity
  have h_p0 : aspectRatio R₀ L ^ 2 * reynoldsNumber L V_x ν * (p₀ / (ρ * V_x ^ 2)) = p₀ / P := by
    rw [hP_eq, aspectRatio_apply, reynoldsNumber_apply]; field_simp
  have h_tau : tubeNumber R₀ L V_x ν G ρ = G / P :=
    tubeNumber_eq_div_pressureScale hL.ne' hR₀.ne' hν.ne' hρ.ne' hV.ne'
  have h_sig : scaledTension R₀ L ρ ν V_x T * (L ^ 2 / R₀ ^ 2) = T / P := by
    rw [scaledTension_eq hL.ne' hρ.ne' hν.ne' hV.ne' hT, hP_eq]; field_simp
  have h_reg : ∀ x' t',
      (0 < scaleRadius R₀ L V_x R x' t' ↔ 0 < R (L * x') ((L / V_x) * t')) ∧
      (DifferentiableAt ℝ (fun s ↦ scaleRadius R₀ L V_x R s t') x' ↔
        DifferentiableAt ℝ (fun s ↦ R s ((L / V_x) * t')) (L * x')) ∧
      (DifferentiableAt ℝ (fun s ↦ dx2 (scaleRadius R₀ L V_x R) s t') x' ↔
        DifferentiableAt ℝ (fun s ↦ dx2 R s ((L / V_x) * t')) (L * x')) := by
    intro x' t'
    have hR_unfold : scaleRadius R₀ L V_x R = fun a b ↦ R (L * a) ((L / V_x) * b) / R₀ := rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [scaleRadius_apply, div_pos_iff]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.1) (fun h2 ↦ absurd hR₀ (not_lt.mpr h2.2.le)),
        fun h ↦ Or.inl ⟨h, hR₀⟩⟩
    · rw [hR_unfold]; exact differentiableAt_comp_const_mul_div_iff
        (g := fun s ↦ R s ((L / V_x) * t')) hL.ne' hR₀.ne'
    · rw [hR_unfold]; exact scale2_dx_diff_iff hL.ne' hR₀.ne' R x' t'
  have h_pt : ∀ x' t' r',
      (scalePressure P L V_x R₀ p x' t' r' -
          aspectRatio R₀ L ^ 2 * reynoldsNumber L V_x ν * (p₀ / (ρ * V_x ^ 2)) =
        tubeNumber R₀ L V_x ν G ρ * φ (scaleRadius R₀ L V_x R x' t') -
          scaledTension R₀ L ρ ν V_x T * scaleRadius R₀ L V_x R x' t' *
            dxx2 (scaleRadius R₀ L V_x R) x' t' ↔
      transmuralPressure p p₀ (L * x') ((L / V_x) * t') (R₀ * r') =
        wallPressureModel G R₀ T φ R (L * x') ((L / V_x) * t')) := by
    intro x' t' r'
    have hR_unfold : scaleRadius R₀ L V_x R = fun a b ↦ R (L * a) ((L / V_x) * b) / R₀ := rfl
    rw [scalePressure_apply, hR_unfold, scale2_dxx_div hL.ne' R, h_p0, h_tau,
      transmuralPressure_apply, wallPressureModel_apply]
    have h1 : p (L * x') (L / V_x * t') (R₀ * r') / P - p₀ / P =
        (p (L * x') (L / V_x * t') (R₀ * r') - p₀) * P⁻¹ := by ring
    have h2 : G / P * φ (R (L * x') (L / V_x * t') / R₀) -
          scaledTension R₀ L ρ ν V_x T * (R (L * x') (L / V_x * t') / R₀) *
            (L ^ 2 / R₀ * dxx2 R (L * x') (L / V_x * t')) =
        (G * φ (R (L * x') (L / V_x * t') / R₀) -
          T * R (L * x') (L / V_x * t') * dxx2 R (L * x') (L / V_x * t')) * P⁻¹ := by
      have h2' : scaledTension R₀ L ρ ν V_x T * (R (L * x') (L / V_x * t') / R₀) *
            (L ^ 2 / R₀ * dxx2 R (L * x') (L / V_x * t')) =
          (scaledTension R₀ L ρ ν V_x T * (L ^ 2 / R₀ ^ 2)) *
            R (L * x') (L / V_x * t') * dxx2 R (L * x') (L / V_x * t') := by ring
      rw [h2', h_sig]; ring
    rw [h1, h2]; exact mul_right_cancel_iff_of_pos (inv_pos.mpr hP_pos)
  rw [SatisfiesConstitutiveLaw_def, SatisfiesScaledConstitutiveLaw_def]
  constructor
  · rintro ⟨_, hR_reg, hC⟩
    refine ⟨hρ.ne', hV.ne', fun x' t' hxt ↦ ?_, fun x' t' hxt r' hr'0 hr'R ↦ ?_⟩
    · rw [mem_scaleDomain_iff] at hxt
      obtain ⟨hpos, hd1, hd2⟩ := hR_reg _ _ hxt
      obtain ⟨e1, e2, e3⟩ := h_reg x' t'
      exact ⟨e1.mpr hpos, e2.mpr hd1, e3.mpr hd2⟩
    · rw [mem_scaleDomain_iff] at hxt; rw [scaleRadius_apply, lt_div_iff₀ hR₀, mul_comm] at hr'R
      exact (h_pt x' t' r').mpr (hC _ _ hxt (R₀ * r') (mul_pos hR₀ hr'0) hr'R)
  · rintro ⟨_, _, hR_reg, hC⟩
    refine ⟨hR₀.ne', fun x t hxt ↦ ?_, fun x t hxt r hr0 hrR ↦ ?_⟩
    · set x' := x / L; set t' := (V_x / L) * t
      have hx : L * x' = x := mul_div_cancel₀ x hL.ne'
      have ht : (L / V_x) * t' = t := by dsimp [t']; field_simp
      obtain ⟨hpos, hd1, hd2⟩ := hR_reg x' t' (by rw [mem_scaleDomain_iff, hx, ht]; exact hxt)
      obtain ⟨e1, e2, e3⟩ := h_reg x' t'
      rw [hx, ht] at e1 e2 e3
      exact ⟨e1.mp hpos, e2.mp hd1, e3.mp hd2⟩
    · set x' := x / L; set t' := (V_x / L) * t; set r' := r / R₀
      have hx : L * x' = x := mul_div_cancel₀ x hL.ne'
      have ht : (L / V_x) * t' = t := by dsimp [t']; field_simp
      have hr : R₀ * r' = r := mul_div_cancel₀ r hR₀.ne'
      have h0 := (h_pt x' t' r').mp (hC x' t' (by rw [mem_scaleDomain_iff, hx, ht]; exact hxt)
        r' (div_pos hr0 hR₀)
        (by rw [scaleRadius_apply, hx, ht]; exact div_lt_div_of_pos_right hrR hR₀))
      rwa [hx, ht, hr] at h0

/-- Equivalence of wall no-slip and centerline symmetry under lubrication rescaling. -/
theorem wallNoSlip_and_centerline_rescaling_iff {L R₀ V_x : ℝ}
    (hL : 0 < L) (hR₀ : 0 < R₀) (hV : 0 < V_x)
    {Ω : Set (ℝ × ℝ)} {u v : ℝ → ℝ → ℝ → ℝ} {R : ℝ → ℝ → ℝ} :
    (SatisfiesWallNoSlip Ω u v R ↔
      SatisfiesWallNoSlip (scaleDomain L V_x Ω)
        (scaleAxialVel V_x L R₀ u) (scaleRadialVel V_x L R₀ v) (scaleRadius R₀ L V_x R)) ∧
    (SatisfiesCenterlineSymmetry Ω u ↔
      SatisfiesCenterlineSymmetry (scaleDomain L V_x Ω) (scaleAxialVel V_x L R₀ u)) := by
  have hc_v : (R₀ / L) * V_x ≠ 0 := mul_ne_zero (div_ne_zero hR₀.ne' hL.ne') hV.ne'
  refine ⟨?_, ?_⟩
  · constructor
    · intro hW x' t' hxt; rw [mem_scaleDomain_iff] at hxt
      obtain ⟨hu, hv⟩ := hW (L * x') ((L / V_x) * t') hxt
      simp only [scaleAxialVel_apply, scaleRadialVel_apply, scaleRadius_apply,
        mul_div_cancel₀ _ hR₀.ne', hu, hv, zero_div, and_self]
    · intro hW x t hxt
      set x' := x / L; set t' := (V_x / L) * t
      have hx : L * x' = x := mul_div_cancel₀ x hL.ne'
      have ht : (L / V_x) * t' = t := by dsimp [t']; field_simp
      obtain ⟨hu, hv⟩ := hW x' t' (by rw [mem_scaleDomain_iff, hx, ht]; exact hxt)
      simp only [scaleAxialVel_apply, scaleRadialVel_apply, scaleRadius_apply,
        mul_div_cancel₀ _ hR₀.ne', hx, ht] at hu hv
      exact ⟨(div_eq_zero_iff.mp hu).resolve_right hV.ne',
        (div_eq_zero_iff.mp hv).resolve_right hc_v⟩
  · have h_diff : ∀ x' t',
        DifferentiableAt ℝ (fun s ↦ scaleAxialVel V_x L R₀ u x' t' s) 0 ↔
          DifferentiableAt ℝ (fun s ↦ u (L * x') ((L / V_x) * t') s) 0 := by
      intro x' t'
      have hu_unfold : scaleAxialVel V_x L R₀ u =
          fun a b e ↦ u (L * a) ((L / V_x) * b) (R₀ * e) / V_x := rfl
      rw [hu_unfold]
      simpa only [mul_zero] using
        differentiableAt_comp_const_mul_div_iff
          (g := fun s ↦ u (L * x') ((L / V_x) * t') s) hR₀.ne' hV.ne' (x := 0)
    have h_dr0 : ∀ x' t', dr (scaleAxialVel V_x L R₀ u) x' t' 0 =
        (R₀ / V_x) * dr u (L * x') ((L / V_x) * t') 0 := by
      intro x' t'
      have hu_unfold : scaleAxialVel V_x L R₀ u =
          fun a b e ↦ u (L * a) ((L / V_x) * b) (R₀ * e) / V_x := rfl
      rw [hu_unfold, scale_dr_div hR₀.ne', mul_zero]
    rw [SatisfiesCenterlineSymmetry_def, SatisfiesCenterlineSymmetry_def]
    constructor
    · intro hC x' t' hxt; rw [mem_scaleDomain_iff] at hxt
      obtain ⟨hd, h0⟩ := hC (L * x') ((L / V_x) * t') hxt
      exact ⟨(h_diff x' t').mpr hd, by rw [h_dr0, h0, mul_zero]⟩
    · intro hC x t hxt
      set x' := x / L; set t' := (V_x / L) * t
      have hx : L * x' = x := mul_div_cancel₀ x hL.ne'
      have ht : (L / V_x) * t' = t := by dsimp [t']; field_simp
      obtain ⟨hd, hc⟩ := hC x' t' (by rw [mem_scaleDomain_iff, hx, ht]; exact hxt)
      rw [h_dr0, hx, ht] at hc
      have hd' := (h_diff x' t').mp hd
      rw [hx, ht] at hd'
      exact ⟨hd', (mul_eq_zero.mp hc).resolve_left (div_ne_zero hR₀.ne' hV.ne')⟩

/-- Equivalence of the kinematic boundary condition under lubrication rescaling. -/
theorem kinematicBC_rescaling_iff {L R₀ V_x : ℝ} (hL : 0 < L) (hR₀ : 0 < R₀) (hV : 0 < V_x)
    {Ω : Set (ℝ × ℝ)} {u v : ℝ → ℝ → ℝ → ℝ} {R : ℝ → ℝ → ℝ} :
    SatisfiesKinematicBC Ω u v R ↔
      SatisfiesKinematicBC (scaleDomain L V_x Ω)
        (scaleAxialVel V_x L R₀ u) (scaleRadialVel V_x L R₀ v) (scaleRadius R₀ L V_x R) := by
  have hc_t : L / V_x ≠ 0 := div_ne_zero hL.ne' hV.ne'
  have h_pt : ∀ x' t',
      (DifferentiableAt ℝ (fun s ↦ scaleRadius R₀ L V_x R x' s) t' ↔
        DifferentiableAt ℝ (fun s ↦ R (L * x') s) ((L / V_x) * t')) ∧
      (DifferentiableAt ℝ (fun s ↦ scaleRadius R₀ L V_x R s t') x' ↔
        DifferentiableAt ℝ (fun s ↦ R s ((L / V_x) * t')) (L * x')) ∧
      (dt2 (scaleRadius R₀ L V_x R) x' t' +
          scaleAxialVel V_x L R₀ u x' t' (scaleRadius R₀ L V_x R x' t') *
            dx2 (scaleRadius R₀ L V_x R) x' t' =
        scaleRadialVel V_x L R₀ v x' t' (scaleRadius R₀ L V_x R x' t') ↔
      dt2 R (L * x') ((L / V_x) * t') +
          u (L * x') ((L / V_x) * t') (R (L * x') ((L / V_x) * t')) *
            dx2 R (L * x') ((L / V_x) * t') =
        v (L * x') ((L / V_x) * t') (R (L * x') ((L / V_x) * t'))) := by
    intro x' t'
    have hR_unfold : scaleRadius R₀ L V_x R = fun a b ↦ R (L * a) ((L / V_x) * b) / R₀ := rfl
    refine ⟨?_, ?_, ?_⟩
    · rw [hR_unfold]
      exact differentiableAt_comp_const_mul_div_iff (g := fun s ↦ R (L * x') s) hc_t hR₀.ne'
    · rw [hR_unfold]
      exact differentiableAt_comp_const_mul_div_iff
        (g := fun s ↦ R s ((L / V_x) * t')) hL.ne' hR₀.ne'
    · rw [hR_unfold, scale2_dt_div hc_t R, scale2_dx_div hL.ne' R, scaleAxialVel_apply,
        scaleRadialVel_apply, mul_div_cancel₀ _ hR₀.ne']
      have h1 : (L / V_x) / R₀ * dt2 R (L * x') (L / V_x * t') +
            u (L * x') (L / V_x * t') (R (L * x') (L / V_x * t')) / V_x *
              (L / R₀ * dx2 R (L * x') (L / V_x * t')) =
          (L / (R₀ * V_x)) * (dt2 R (L * x') (L / V_x * t') +
            u (L * x') (L / V_x * t') (R (L * x') (L / V_x * t')) *
              dx2 R (L * x') (L / V_x * t')) := by ring
      have h2 : v (L * x') (L / V_x * t') (R (L * x') (L / V_x * t')) / (R₀ / L * V_x) =
          (L / (R₀ * V_x)) * v (L * x') (L / V_x * t') (R (L * x') (L / V_x * t')) := by
        field_simp
      rw [h1, h2]; exact mul_left_cancel_iff_of_pos (div_pos hL (mul_pos hR₀ hV))
  rw [SatisfiesKinematicBC_def, SatisfiesKinematicBC_def]
  constructor
  · intro hK x' t' hxt; rw [mem_scaleDomain_iff] at hxt
    obtain ⟨h1, h2, h3⟩ := hK (L * x') ((L / V_x) * t') hxt
    obtain ⟨e1, e2, e3⟩ := h_pt x' t'
    exact ⟨e1.mpr h1, e2.mpr h2, e3.mpr h3⟩
  · intro hK x t hxt
    set x' := x / L; set t' := (V_x / L) * t
    have hx : L * x' = x := mul_div_cancel₀ x hL.ne'
    have ht : (L / V_x) * t' = t := by dsimp [t']; field_simp
    obtain ⟨h1, h2, h3⟩ := hK x' t' (by rw [mem_scaleDomain_iff, hx, ht]; exact hxt)
    obtain ⟨e1, e2, e3⟩ := h_pt x' t'
    rw [hx, ht] at e1 e2 e3
    exact ⟨e1.mp h1, e2.mp h2, e3.mp h3⟩

end Papers.arxiv_2603_00779
