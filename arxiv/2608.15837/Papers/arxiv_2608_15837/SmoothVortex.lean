module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zefeng Chen, Riccardo Demattè, Walter
   Boscheri, Stephen Millmore, "A Structure- and Pressure-Positivity-Preserving Semi-implicit
   IMEX Finite Volume Scheme for Ideal MHD at All Acoustic Mach and Alfvén Mach Numbers with
   Generic Equation of State", arXiv:2608.15837, https://arxiv.org/abs/2608.15837. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_15837.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Analytic Smooth MHD Vortex Equilibrium (§4.1, §4.3)

Formalization of the analytic smooth stationary/traveling MHD vortex equilibrium (`eq:vortex_vel`,
`eq:vortex_mag`, `eq:vortex_Az`, `eq:vortex_equil`, `eq:vortex_theta`, `eq:vortex_dp`,
`eq:vortex_ic`) from Chen, Demattè, Boscheri, and Millmore (`arXiv:2608.15837`):

1. **Cartesian velocity, magnetic, and vector-potential perturbations**: `vortexVelPerturb`,
   `vortexMagPerturb`, `vortexPotPerturb`, exact curl relations `∂_y(δA_z) = δB_x` and
   `-∂_x(δA_z) = δB_y`, and exact divergence-free property `∂_x(δB_x) + ∂_y(δB_y) = 0`.
2. **Radial equilibrium ODE and stationary vortex specialization**: `vortexAzimuthalVel`,
   `vortexAzimuthalMag`, `vortexPressurePerturb`, exact radial force balance
   `vortexPressurePerturb_hasDerivAt_equil`, and `stationaryVortexIC` coinciding with `1 + δp(r)` at
   `ε = 1, μ̃ = √(4π)`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside `namespace Papers.arxiv_2608_15837`.
-/

public section

namespace Papers.arxiv_2608_15837

/-! ## 1. Analytic Smooth MHD Vortex Equilibrium (§4.1, §4.3) -/

section SmoothMHDVortex

/-- Smooth MHD vortex velocity perturbation `(δu, δv)` (`eq:vortex_vel`, line 2765). -/
noncomputable def vortexVelPerturb (vTilde x y : ℝ) : ℝ × ℝ :=
  let fac := (vTilde / (2 * Real.pi)) * Real.exp ((1 - (x ^ 2 + y ^ 2)) / 2)
  (-fac * y, fac * x)

/-- Definitional unfolding of `vortexVelPerturb`. -/
theorem vortexVelPerturb_def :
    vortexVelPerturb = fun vTilde x y ↦
      let fac := (vTilde / (2 * Real.pi)) * Real.exp ((1 - (x ^ 2 + y ^ 2)) / 2)
      (-fac * y, fac * x) :=
  (rfl)

/-- Evaluation formula for `vortexVelPerturb`. -/
@[simp, grind =]
theorem vortexVelPerturb_apply (vTilde x y : ℝ) :
    vortexVelPerturb vTilde x y =
      let fac := (vTilde / (2 * Real.pi)) * Real.exp ((1 - (x ^ 2 + y ^ 2)) / 2)
      (-fac * y, fac * x) :=
  (rfl)

/-- Smooth MHD vortex magnetic perturbation `(δB_x, δB_y)` (`eq:vortex_mag`, line 2769). -/
noncomputable def vortexMagPerturb (BTilde x y : ℝ) : ℝ × ℝ :=
  let fac := (BTilde / (2 * Real.pi)) * Real.exp ((1 - (x ^ 2 + y ^ 2)) / 2)
  (-fac * y, fac * x)

/-- Definitional unfolding of `vortexMagPerturb`. -/
theorem vortexMagPerturb_def :
    vortexMagPerturb = fun BTilde x y ↦
      let fac := (BTilde / (2 * Real.pi)) * Real.exp ((1 - (x ^ 2 + y ^ 2)) / 2)
      (-fac * y, fac * x) :=
  (rfl)

/-- Evaluation formula for `vortexMagPerturb`. -/
@[simp, grind =]
theorem vortexMagPerturb_apply (BTilde x y : ℝ) :
    vortexMagPerturb BTilde x y =
      let fac := (BTilde / (2 * Real.pi)) * Real.exp ((1 - (x ^ 2 + y ^ 2)) / 2)
      (-fac * y, fac * x) :=
  (rfl)

/-- Out-of-plane magnetic vector potential `δA_z` (`eq:vortex_Az`, line 2779). -/
noncomputable def vortexPotPerturb (BTilde x y : ℝ) : ℝ :=
  (BTilde / (2 * Real.pi)) * Real.exp ((1 - (x ^ 2 + y ^ 2)) / 2)

/-- Definitional unfolding of `vortexPotPerturb`. -/
theorem vortexPotPerturb_def :
    vortexPotPerturb = fun BTilde x y ↦
      (BTilde / (2 * Real.pi)) * Real.exp ((1 - (x ^ 2 + y ^ 2)) / 2) :=
  (rfl)

/-- Evaluation formula for `vortexPotPerturb`. -/
@[simp, grind =]
theorem vortexPotPerturb_apply (BTilde x y : ℝ) :
    vortexPotPerturb BTilde x y =
      (BTilde / (2 * Real.pi)) * Real.exp ((1 - (x ^ 2 + y ^ 2)) / 2) :=
  (rfl)

/-- Exact `x`-component curl relation `∂_y(δA_z) = δB_x` (`eq:vortex_Az` / `eq:vortex_mag`). -/
theorem hasDerivAt_vortexPotPerturb_y (BTilde x y : ℝ) :
    HasDerivAt (fun y' ↦ vortexPotPerturb BTilde x y') (vortexMagPerturb BTilde x y).1 y := by
  have harg : HasDerivAt (fun y' : ℝ ↦ (1 - (x ^ 2 + y' ^ 2)) / 2) (-y) y := by
    have hp := (hasDerivAt_pow 2 y).const_add (x ^ 2)
    have hsub := ((hasDerivAt_const y (1 : ℝ)).sub hp).div_const 2
    refine hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y' ↦ ?_) |>.congr_deriv ?_
    · dsimp
    · ring
  have hexp := harg.exp
  have hmul := hexp.const_mul (BTilde / (2 * Real.pi))
  have hfun : (fun y' ↦ (BTilde / (2 * Real.pi)) * Real.exp ((1 - (x ^ 2 + y' ^ 2)) / 2)) =
      fun y' ↦ vortexPotPerturb BTilde x y' := rfl
  have hd : (BTilde / (2 * Real.pi)) * (Real.exp ((1 - (x ^ 2 + y ^ 2)) / 2) * (-y)) =
      (vortexMagPerturb BTilde x y).1 := by
    simp [vortexMagPerturb_apply]
    ring
  exact (hmul.congr_deriv hd).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

/-- Exact `y`-component curl relation `-∂_x(δA_z) = δB_y` (`eq:vortex_Az` / `eq:vortex_mag`). -/
theorem hasDerivAt_neg_vortexPotPerturb_x (BTilde x y : ℝ) :
    HasDerivAt (fun x' ↦ -vortexPotPerturb BTilde x' y) (vortexMagPerturb BTilde x y).2 x := by
  have harg : HasDerivAt (fun x' : ℝ ↦ (1 - (x' ^ 2 + y ^ 2)) / 2) (-x) x := by
    have hp := (hasDerivAt_pow 2 x).add_const (y ^ 2)
    have hsub := ((hasDerivAt_const x (1 : ℝ)).sub hp).div_const 2
    refine hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
    ring
  have hmul := (harg.exp.const_mul (BTilde / (2 * Real.pi))).neg
  have hd : -(BTilde / (2 * Real.pi) * (Real.exp ((1 - (x ^ 2 + y ^ 2)) / 2) * (-x))) =
      (vortexMagPerturb BTilde x y).2 := by
    simp [vortexMagPerturb_apply]
    ring
  refine (hmul.congr_deriv hd).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x' ↦ ?_)
  simp [vortexPotPerturb_apply]

/-- Exact analytic divergence-free identity `∂_x(δB_x) + ∂_y(δB_y) = 0` for `vortexMagPerturb`. -/
theorem vortexMagPerturb_div_free (BTilde x y : ℝ) :
    ∃ gx gy : ℝ,
      HasDerivAt (fun x' ↦ (vortexMagPerturb BTilde x' y).1) gx x ∧
      HasDerivAt (fun y' ↦ (vortexMagPerturb BTilde x y').2) gy y ∧
      gx + gy = 0 := by
  let fac := (BTilde / (2 * Real.pi)) * Real.exp ((1 - (x ^ 2 + y ^ 2)) / 2)
  refine ⟨fac * x * y, -(fac * x * y), ?_, ?_, by ring⟩
  · have harg : HasDerivAt (fun x' : ℝ ↦ (1 - (x' ^ 2 + y ^ 2)) / 2) (-x) x := by
      have hp := (hasDerivAt_pow 2 x).add_const (y ^ 2)
      have hsub := ((hasDerivAt_const x (1 : ℝ)).sub hp).div_const 2
      refine hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
      ring
    have hmul := ((harg.exp.const_mul (BTilde / (2 * Real.pi))).neg).mul_const y
    refine (hmul.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x' ↦ ?_)
    · dsimp only [fac]
      ring
    · simp [vortexMagPerturb_apply]
  · have harg : HasDerivAt (fun y' : ℝ ↦ (1 - (x ^ 2 + y' ^ 2)) / 2) (-y) y := by
      have hp := (hasDerivAt_pow 2 y).const_add (x ^ 2)
      have hsub := ((hasDerivAt_const y (1 : ℝ)).sub hp).div_const 2
      refine hsub.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
      ring
    have hmul := (harg.exp.const_mul (BTilde / (2 * Real.pi))).mul_const x
    refine (hmul.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun y' ↦ ?_)
    · dsimp only [fac]
      ring
    · simp [vortexMagPerturb_apply]

/-- Azimuthal velocity profile `δv_θ(r)` (`eq:vortex_theta`, line 2799). -/
noncomputable def vortexAzimuthalVel (vTilde r : ℝ) : ℝ :=
  (vTilde / (2 * Real.pi)) * r * Real.exp ((1 - r ^ 2) / 2)

/-- Definitional unfolding of `vortexAzimuthalVel`. -/
theorem vortexAzimuthalVel_def :
    vortexAzimuthalVel = fun vTilde r ↦
      (vTilde / (2 * Real.pi)) * r * Real.exp ((1 - r ^ 2) / 2) :=
  (rfl)

/-- Evaluation formula for `vortexAzimuthalVel`. -/
@[simp, grind =]
theorem vortexAzimuthalVel_apply (vTilde r : ℝ) :
    vortexAzimuthalVel vTilde r = (vTilde / (2 * Real.pi)) * r * Real.exp ((1 - r ^ 2) / 2) :=
  (rfl)

/-- Azimuthal magnetic profile `δB_θ(r)` (`eq:vortex_theta`, line 2801). -/
noncomputable def vortexAzimuthalMag (BTilde r : ℝ) : ℝ :=
  (BTilde / (2 * Real.pi)) * r * Real.exp ((1 - r ^ 2) / 2)

/-- Definitional unfolding of `vortexAzimuthalMag`. -/
theorem vortexAzimuthalMag_def :
    vortexAzimuthalMag = fun BTilde r ↦
      (BTilde / (2 * Real.pi)) * r * Real.exp ((1 - r ^ 2) / 2) :=
  (rfl)

/-- Evaluation formula for `vortexAzimuthalMag`. -/
@[simp, grind =]
theorem vortexAzimuthalMag_apply (BTilde r : ℝ) :
    vortexAzimuthalMag BTilde r = (BTilde / (2 * Real.pi)) * r * Real.exp ((1 - r ^ 2) / 2) :=
  (rfl)

/-- Closed-form radial equilibrium pressure perturbation `δp(r)`
(`eq:vortex_dp`, lines 2809–2812). -/
noncomputable def vortexPressurePerturb (ρ0 vTilde BTilde r : ℝ) : ℝ :=
  (1 / 2 : ℝ) * Real.exp (1 - r ^ 2) *
    ((BTilde / (2 * Real.pi)) ^ 2 * (1 - r ^ 2) - ρ0 * (vTilde / (2 * Real.pi)) ^ 2)

/-- Definitional unfolding of `vortexPressurePerturb`. -/
theorem vortexPressurePerturb_def :
    vortexPressurePerturb = fun ρ0 vTilde BTilde r ↦
      (1 / 2 : ℝ) * Real.exp (1 - r ^ 2) *
        ((BTilde / (2 * Real.pi)) ^ 2 * (1 - r ^ 2) - ρ0 * (vTilde / (2 * Real.pi)) ^ 2) :=
  (rfl)

/-- Evaluation formula for `vortexPressurePerturb`. -/
@[simp, grind =]
theorem vortexPressurePerturb_apply (ρ0 vTilde BTilde r : ℝ) :
    vortexPressurePerturb ρ0 vTilde BTilde r =
      (1 / 2 : ℝ) * Real.exp (1 - r ^ 2) *
        ((BTilde / (2 * Real.pi)) ^ 2 * (1 - r ^ 2) - ρ0 * (vTilde / (2 * Real.pi)) ^ 2) :=
  (rfl)

/-- Radial equilibrium ODE (`eq:vortex_equil`, line 2789–2793): `d(δp)/dr` equals the balance of
centrifugal force, magnetic tension, and magnetic pressure gradient for `r ≠ 0`. -/
theorem vortexPressurePerturb_hasDerivAt_equil (ρ0 vTilde BTilde : ℝ) {r : ℝ} (hr : r ≠ 0) :
    ∃ dBsq : ℝ,
      HasDerivAt (fun s ↦ vortexAzimuthalMag BTilde s ^ 2) dBsq r ∧
      HasDerivAt (vortexPressurePerturb ρ0 vTilde BTilde)
        (ρ0 * vortexAzimuthalVel vTilde r ^ 2 / r -
          vortexAzimuthalMag BTilde r ^ 2 / r - (1 / 2 : ℝ) * dBsq) r := by
  let aB := (BTilde / (2 * Real.pi)) ^ 2
  let av := (vTilde / (2 * Real.pi)) ^ 2
  have harg : HasDerivAt (fun s : ℝ ↦ 1 - s ^ 2) (-(2 * r)) r := by
    have h0 := (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_pow 2 r)
    refine h0.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl) |>.congr_deriv ?_
    norm_num
  have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (1 - s ^ 2)) (Real.exp (1 - r ^ 2) * (-(2 * r))) r :=
    harg.exp
  have hB : HasDerivAt (fun s ↦ vortexAzimuthalMag BTilde s ^ 2)
      (aB * ((2 * r) * Real.exp (1 - r ^ 2) + r ^ 2 * (Real.exp (1 - r ^ 2) * (-(2 * r))))) r := by
    have hr2 := (hasDerivAt_pow 2 r).congr_deriv (by norm_num : ↑(2 : ℕ) * r ^ (2 - 1) = 2 * r)
    have hr2e : HasDerivAt (fun s : ℝ ↦ s ^ 2 * Real.exp (1 - s ^ 2))
        ((2 * r) * Real.exp (1 - r ^ 2) + r ^ 2 * (Real.exp (1 - r ^ 2) * (-(2 * r)))) r :=
      (hr2.mul hexp).congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)
    have hmul := hr2e.const_mul aB
    refine hmul.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
    dsimp only [vortexAzimuthalMag_apply, aB]
    have hexp_sq : Real.exp ((1 - s ^ 2) / 2) ^ 2 = Real.exp (1 - s ^ 2) := by
      rw [sq, ← Real.exp_add]
      congr 1
      ring
    calc
      ((BTilde / (2 * Real.pi)) * s * Real.exp ((1 - s ^ 2) / 2)) ^ 2
        = (BTilde / (2 * Real.pi)) ^ 2 * (s ^ 2 * Real.exp ((1 - s ^ 2) / 2) ^ 2) := by ring
      _ = (BTilde / (2 * Real.pi)) ^ 2 * (s ^ 2 * Real.exp (1 - s ^ 2)) := by rw [hexp_sq]
  refine ⟨_, hB, ?_⟩
  have hlin : HasDerivAt (fun s : ℝ ↦ aB * (1 - s ^ 2) - ρ0 * av) (aB * (-(2 * r))) r :=
    ((harg.const_mul aB).sub_const (ρ0 * av)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hp := (hexp.const_mul (1 / 2 : ℝ)).mul hlin
  have hexp_eq : Real.exp ((1 - r ^ 2) / 2) ^ 2 = Real.exp (1 - r ^ 2) := by
    rw [sq, ← Real.exp_add]
    congr 1
    ring
  refine (hp.congr_deriv ?_).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_)
  · simp only [vortexAzimuthalVel_apply, vortexAzimuthalMag_apply, aB, av]
    rw [mul_pow, mul_pow, mul_pow, mul_pow, hexp_eq]
    field_simp
    ring
  · simp [vortexPressurePerturb_apply, aB, av]

/-- Stationary, isodensity MHD vortex initial condition (`eq:vortex_ic`, lines 3192–3204)
returning `(ρ0, u0, v0, Bx0, By0, p0)`. -/
noncomputable def stationaryVortexIC (eps muTilde x y : ℝ) : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ :=
  let r2 := x ^ 2 + y ^ 2
  let ehalf := Real.exp ((1 - r2) / 2)
  let efull := Real.exp (1 - r2)
  (1,
   -(eps / (2 * Real.pi)) * ehalf * y,
   (eps / (2 * Real.pi)) * ehalf * x,
   -(1 / (2 * Real.pi)) * ehalf * y,
   (1 / (2 * Real.pi)) * ehalf * x,
   1 + (1 / (8 * Real.pi)) * (muTilde / (2 * Real.pi)) ^ 2 * (1 - r2) * efull -
     (1 / 2 : ℝ) * (eps / (2 * Real.pi)) ^ 2 * efull)

/-- Definitional unfolding of `stationaryVortexIC`. -/
theorem stationaryVortexIC_def :
    stationaryVortexIC = fun eps muTilde x y ↦
      let r2 := x ^ 2 + y ^ 2
      let ehalf := Real.exp ((1 - r2) / 2)
      let efull := Real.exp (1 - r2)
      (1,
       -(eps / (2 * Real.pi)) * ehalf * y,
       (eps / (2 * Real.pi)) * ehalf * x,
       -(1 / (2 * Real.pi)) * ehalf * y,
       (1 / (2 * Real.pi)) * ehalf * x,
       1 + (1 / (8 * Real.pi)) * (muTilde / (2 * Real.pi)) ^ 2 * (1 - r2) * efull -
         (1 / 2 : ℝ) * (eps / (2 * Real.pi)) ^ 2 * efull) :=
  (rfl)

/-- For the parameter choice `eps = 1` and `muTilde = √(4π)` (`main.tex`, line 3206), the pressure
in `stationaryVortexIC` coincides with `1 + vortexPressurePerturb 1 1 1 √(x^2 + y^2)`. -/
theorem stationaryVortexIC_pressure_eq (x y : ℝ) :
    (stationaryVortexIC 1 (Real.sqrt (4 * Real.pi)) x y).2.2.2.2.2 =
      1 + vortexPressurePerturb 1 1 1 (Real.sqrt (x ^ 2 + y ^ 2)) := by
  have hpi : (4 * Real.pi : ℝ) ≥ 0 := mul_nonneg (by norm_num) Real.pi_pos.le
  have hr : 0 ≤ x ^ 2 + y ^ 2 := by positivity
  have hsqrt4 : Real.sqrt (4 * Real.pi) ^ 2 = 4 * Real.pi := Real.sq_sqrt hpi
  have hsqrtr : Real.sqrt (x ^ 2 + y ^ 2) ^ 2 = x ^ 2 + y ^ 2 := Real.sq_sqrt hr
  simp only [stationaryVortexIC_def, vortexPressurePerturb_apply, hsqrtr]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  calc
    1 + 1 / (8 * Real.pi) * (Real.sqrt (4 * Real.pi) / (2 * Real.pi)) ^ 2 *
        (1 - (x ^ 2 + y ^ 2)) * Real.exp (1 - (x ^ 2 + y ^ 2)) -
        1 / 2 * (1 / (2 * Real.pi)) ^ 2 * Real.exp (1 - (x ^ 2 + y ^ 2))
      = 1 + 1 / (8 * Real.pi) * (Real.sqrt (4 * Real.pi) ^ 2 / (2 * Real.pi) ^ 2) *
          (1 - (x ^ 2 + y ^ 2)) * Real.exp (1 - (x ^ 2 + y ^ 2)) -
          1 / 2 * (1 / (2 * Real.pi)) ^ 2 * Real.exp (1 - (x ^ 2 + y ^ 2)) := by ring
    _ = 1 + 1 / (8 * Real.pi) * (4 * Real.pi / (2 * Real.pi) ^ 2) *
          (1 - (x ^ 2 + y ^ 2)) * Real.exp (1 - (x ^ 2 + y ^ 2)) -
          1 / 2 * (1 / (2 * Real.pi)) ^ 2 * Real.exp (1 - (x ^ 2 + y ^ 2)) := by rw [hsqrt4]
    _ = 1 + (1 / 2 : ℝ) * Real.exp (1 - (x ^ 2 + y ^ 2)) *
          ((1 / (2 * Real.pi)) ^ 2 * (1 - (x ^ 2 + y ^ 2)) - 1 * (1 / (2 * Real.pi)) ^ 2) := by
          field_simp
          ring

end SmoothMHDVortex

end Papers.arxiv_2608_15837
