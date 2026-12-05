module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bodhinanda Chandra, Sachith Dunatunga, Ken
   Kamrin, "Continuum granular flow model with restitution-derived viscoelastic damping",
   arXiv:2604.21448 (v3), https://arxiv.org/abs/2604.21448v3, DOI:
   https://doi.org/10.1103/gcml-wkmk. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.SphericalBessel.Zeros
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Radial Spherical Mode, Traction-Free Eigenvalue, and Stiff-Grain Asymptotics

Formalizes Section 2.2 (lines 294–387) of Chandra, Dunatunga, and Kamrin (2026),
`arXiv:2604.21448v3`:

1. Averaged volumetric strain rate of a radially deforming spherical assembly via spherical radial
   divergence (`eq:continuum_restitution`, `eq:continuum_restitution_a`).
2. Radial viscoelastic momentum balance in spherical coordinates (`eq:spherical_equilibrium`).
3. Separation of variables (`eq:separation_variables`, `eq:space_time_ode`) and spatial solution
   in terms of `Real.sphericalBesselJ 1` (`eq:traction_free_spherical`).
4. Monotonicity, existence/uniqueness, and high-stiffness `λ / G → ∞` asymptotic expansion
   `k = π / a + O(1 / (λ / G))` (`eq:zeroth_order_k`).

All theorems are proved under standard Lean axioms using `Real.sphericalBesselJ` from
`PaperLib.Analysis.SpecialFunctions.SphericalBessel.Zeros`.

## Main declarations

- Radial divergence and ball average: `radialVolStrainRate`, `euclidRadius`, `radialVectorField`,
  `hasDerivAt_radialVectorField_coord`, `cartesianDiv_radialVectorField`,
  `avgVolStrainRate_radial_ball`, `avgVolStrainRate_radial_ball_radialVolStrainRate`,
  `continuumRestitution_eq_radialRatio`.
- Radial viscoelastic PDE: `radialStressRR`, `hoopStressTT`, `sphericalRadialOp`,
  `hasDerivAt_radialStressRR`, `hasDerivAt_radialStressRR_add_hoop_diff`.
- Separation of variables and spherical Bessel mode: `separatedSolution_satisfies_radialPDE`,
  `separation_quotient_eq`, `radialSpatialMode`, `radialSpatialMode_satisfies_ode`,
  `tractionFreeBC_iff_lameRatio`.
- Eigenvalue existence and stiff-grain asymptotics: `lameRatioFromWavenumber`,
  `strictMonoOn_lameRatioFromWavenumber`, `existsUnique_fundamentalAngle`,
  `existsUnique_fundamentalWavenumber`, `fundamentalAngle`, `fundamentalWavenumber`,
  `fundamentalWavenumber_tractionFree`, `tendsto_fundamentalAngle_pi`,
  `fundamentalWavenumber_isBigO`.

## Source correspondence

* `article.tex` (`\label{subsec:bulk_visc}`, lines 294–387):
  - `eq:continuum_restitution`, `eq:continuum_restitution_a`: `radialVolStrainRate`,
    `euclidRadius`, `radialVectorField`, `hasDerivAt_radialVectorField_coord`,
    `cartesianDiv_radialVectorField`, `hasDerivAt_sq_mul_radial`, `avgVolStrainRate_radial_ball`,
    `avgVolStrainRate_radial_ball_radialVolStrainRate`, `continuumRestitution_eq_radialRatio`.
  - `eq:spherical_equilibrium`: `radialStressRR`, `hoopStressTT`, `sphericalRadialOp`,
    `hasDerivAt_radialStressRR`, `hasDerivAt_radialStressRR_add_hoop_diff`.
  - `eq:separation_variables`, `eq:space_time_ode`, `eq:traction_free_spherical`:
    `separatedSolution_satisfies_radialPDE`, `separation_quotient_eq`, `radialSpatialMode`,
    `radialSpatialMode_zero`, `hasDerivAt_radialSpatialMode`,
    `hasDerivAt_radialSpatialMode_deriv`, `radialSpatialMode_satisfies_ode`,
    `tractionFreeBC_iff_lameRatio`.
  - `eq:zeroth_order_k`: `lameRatioFromWavenumber`, `strictMonoOn_lameRatioFromWavenumber`,
    `tendsto_lameRatioFromWavenumber_atTop`, `existsUnique_fundamentalAngle`,
    `existsUnique_fundamentalWavenumber`, `fundamentalAngle`, `fundamentalWavenumber`,
    `fundamentalWavenumber_tractionFree`, `tendsto_fundamentalAngle_pi`,
    `fundamentalWavenumber_isBigO`.

## Formalization notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_21448

open Filter Set MeasureTheory
open scoped Topology

/-! ### 1. Averaged Volumetric Strain Rate via Radial Divergence -/

/-- Radial spherical divergence `v_r' + 2 v_r / r` for a purely radial velocity field. -/
def radialVolStrainRate (vr vr' r : ℝ) : ℝ :=
  vr' + 2 * vr / r

/-- Unfolding formula for `radialVolStrainRate`. -/
theorem radialVolStrainRate_def :
    radialVolStrainRate = fun vr vr' r ↦ vr' + 2 * vr / r := by
  rfl

/-- Pointwise evaluation formula for `radialVolStrainRate`. -/
@[simp]
theorem radialVolStrainRate_apply (vr vr' r : ℝ) :
    radialVolStrainRate vr vr' r = vr' + 2 * vr / r := by
  rfl

/-- Euclidean radial distance `√(x₀^2 + x₁^2 + x₂^2)` in `ℝ³`. -/
def euclidRadius (x : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2)

theorem euclidRadius_def (x : Fin 3 → ℝ) :
    euclidRadius x = Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by rfl

@[simp]
theorem euclidRadius_apply (x : Fin 3 → ℝ) :
    euclidRadius x = Real.sqrt (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) := by rfl

/-- Three-dimensional purely radial velocity field `v(x) = v_r(‖x‖) (x / ‖x‖)`. -/
def radialVectorField (vr : ℝ → ℝ) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i ↦ vr (euclidRadius x) * (x i / euclidRadius x)

theorem radialVectorField_def (vr : ℝ → ℝ) (x : Fin 3 → ℝ) :
    radialVectorField vr x = fun i ↦ vr (euclidRadius x) * (x i / euclidRadius x) := by rfl

@[simp]
theorem radialVectorField_apply (vr : ℝ → ℝ) (x : Fin 3 → ℝ) (i : Fin 3) :
    radialVectorField vr x i = vr (euclidRadius x) * (x i / euclidRadius x) := by rfl

/-- Coordinate partial derivative of the `i`-th Cartesian component of `radialVectorField` at any
nonzero point `x : Fin 3 → ℝ`. -/
theorem hasDerivAt_radialVectorField_coord {vr : ℝ → ℝ} {vr' : ℝ} {x : Fin 3 → ℝ}
    (hx : euclidRadius x ≠ 0) (hvr : HasDerivAt vr vr' (euclidRadius x)) (i : Fin 3) :
    HasDerivAt (fun s ↦ radialVectorField vr (Function.update x i s) i)
      (vr (euclidRadius x) / euclidRadius x +
        x i ^ 2 * (vr' * euclidRadius x - vr (euclidRadius x)) / euclidRadius x ^ 3) (x i) := by
  have hsum_pos : 0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    by_contra hle
    exact hx (by rw [euclidRadius_def]; exact Real.sqrt_eq_zero_of_nonpos (not_lt.mp hle))
  have hsq : HasDerivAt (fun s ↦
      Function.update x i s 0 ^ 2 + Function.update x i s 1 ^ 2 +
        Function.update x i s 2 ^ 2) (2 * x i) (x i) := by
    fin_cases i
    · change HasDerivAt (fun s ↦ Function.update x 0 s 0 ^ 2 + Function.update x 0 s 1 ^ 2 +
          Function.update x 0 s 2 ^ 2) (2 * x 0) (x 0)
      have hev : (fun s ↦ Function.update x 0 s 0 ^ 2 + Function.update x 0 s 1 ^ 2 +
          Function.update x 0 s 2 ^ 2) = fun s ↦ s ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
        ext s; simp [Fin.isValue]
      rw [hev]
      simpa using ((hasDerivAt_pow 2 (x 0)).add_const (x 1 ^ 2)).add_const (x 2 ^ 2)
    · change HasDerivAt (fun s ↦ Function.update x 1 s 0 ^ 2 + Function.update x 1 s 1 ^ 2 +
          Function.update x 1 s 2 ^ 2) (2 * x 1) (x 1)
      have hev : (fun s ↦ Function.update x 1 s 0 ^ 2 + Function.update x 1 s 1 ^ 2 +
          Function.update x 1 s 2 ^ 2) = fun s ↦ x 0 ^ 2 + s ^ 2 + x 2 ^ 2 := by
        ext s; simp [Fin.isValue]
      rw [hev]
      simpa using ((hasDerivAt_pow 2 (x 1)).const_add (x 0 ^ 2)).add_const (x 2 ^ 2)
    · change HasDerivAt (fun s ↦ Function.update x 2 s 0 ^ 2 + Function.update x 2 s 1 ^ 2 +
          Function.update x 2 s 2 ^ 2) (2 * x 2) (x 2)
      have hev : (fun s ↦ Function.update x 2 s 0 ^ 2 + Function.update x 2 s 1 ^ 2 +
          Function.update x 2 s 2 ^ 2) = fun s ↦ x 0 ^ 2 + x 1 ^ 2 + s ^ 2 := by
        ext s; simp [Fin.isValue]
      rw [hev]
      simpa using (hasDerivAt_pow 2 (x 2)).const_add (x 0 ^ 2 + x 1 ^ 2)
  have hupd : Function.update x i (x i) = x := Function.update_eq_self i x
  have hrad : HasDerivAt (fun s ↦ euclidRadius (Function.update x i s))
      (x i / euclidRadius x) (x i) := by
    have hsqrt := Real.hasDerivAt_sqrt hsum_pos.ne'
    have hpt : Function.update x i (x i) 0 ^ 2 + Function.update x i (x i) 1 ^ 2 +
        Function.update x i (x i) 2 ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by rw [hupd]
    rw [← hpt] at hsqrt
    have hcomp := hsqrt.comp (x i) hsq
    refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
    · dsimp only [Function.comp_apply]; rw [euclidRadius_def]
    · rw [hpt, ← euclidRadius_def x]
      field_simp [hx]
  have hupd_r : euclidRadius (Function.update x i (x i)) = euclidRadius x := by rw [hupd]
  have hvr_comp : HasDerivAt (fun s ↦ vr (euclidRadius (Function.update x i s)))
      (vr' * (x i / euclidRadius x)) (x i) := by
    have hvr' := hvr
    rw [← hupd_r] at hvr'
    exact hvr'.comp (x i) hrad
  have hquot : HasDerivAt (fun s ↦ s / euclidRadius (Function.update x i s))
      ((1 * euclidRadius x - x i * (x i / euclidRadius x)) / euclidRadius x ^ 2) (x i) := by
    have h := (hasDerivAt_id' (x i)).div hrad (by rw [hupd_r]; exact hx)
    refine h.congr_deriv ?_
    rw [hupd_r]
  have hprod := hvr_comp.mul hquot
  refine hprod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
  · simp [radialVectorField_apply]
  · rw [hupd_r]
    field_simp [hx]
    ring

/-- The 3D Cartesian divergence `∑ᵢ ∂ᵢ vᵢ(x)` of a radial velocity field `v(x) = v_r(‖x‖) x / ‖x‖`
at `x ≠ 0` equals `radialVolStrainRate (v_r ‖x‖) v_r' ‖x‖ = v_r' + 2 v_r(‖x‖) / ‖x‖`. -/
theorem cartesianDiv_radialVectorField {vr : ℝ → ℝ} {vr' : ℝ} {x dv : Fin 3 → ℝ}
    (hx : euclidRadius x ≠ 0) (hvr : HasDerivAt vr vr' (euclidRadius x))
    (hdv : ∀ i : Fin 3,
      HasDerivAt (fun s ↦ radialVectorField vr (Function.update x i s) i) (dv i) (x i)) :
    ∑ i : Fin 3, dv i = radialVolStrainRate (vr (euclidRadius x)) vr' (euclidRadius x) := by
  have hsum_nn : 0 ≤ x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by positivity
  have hr_sq : euclidRadius x ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [euclidRadius_def, Real.sq_sqrt hsum_nn]
  have hcoord : ∀ i : Fin 3, dv i = vr (euclidRadius x) / euclidRadius x +
      x i ^ 2 * (vr' * euclidRadius x - vr (euclidRadius x)) / euclidRadius x ^ 3 := fun i ↦
    (hdv i).unique (hasDerivAt_radialVectorField_coord hx hvr i)
  rw [Fin.sum_univ_three, hcoord 0, hcoord 1, hcoord 2, radialVolStrainRate_apply]
  field_simp [hx]
  linear_combination (vr' * euclidRadius x - vr (euclidRadius x)) * hr_sq.symm

/-- Unconditional product derivative `(d/ds)(s^2 v_r(s)) = r^2 v_r' + 2 r v_r(r)`. -/
theorem hasDerivAt_sq_mul_radial_raw {vr : ℝ → ℝ} {vr' r : ℝ} (hvr : HasDerivAt vr vr' r) :
    HasDerivAt (fun s ↦ s ^ 2 * vr s) (r ^ 2 * vr' + 2 * r * vr r) r := by
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by
    simpa using hasDerivAt_pow 2 r
  refine (hsq.mul hvr).congr_deriv ?_
  ring

/-- Radial divergence derivative identity `(d/ds)(s^2 v_r(s)) = r^2 (v_r' + 2 v_r(r) / r)`
for `r ≠ 0`. -/
theorem hasDerivAt_sq_mul_radial {vr : ℝ → ℝ} {vr' r : ℝ} (hvr : HasDerivAt vr vr' r)
    (hr : r ≠ 0) :
    HasDerivAt (fun s ↦ s ^ 2 * vr s) (r ^ 2 * radialVolStrainRate (vr r) vr' r) r := by
  refine (hasDerivAt_sq_mul_radial_raw hvr).congr_deriv ?_
  rw [radialVolStrainRate_apply]
  field_simp [hr]

/-- Volume-averaged volumetric strain rate over a ball of radius `a > 0` equals `(3 / a) v_r(a)`
using the polynomial radial integrand `4 π (r^2 v_r'(r) + 2 r v_r(r))`. -/
theorem avgVolStrainRate_radial_ball {a : ℝ} (ha : 0 < a) {vr vr' : ℝ → ℝ}
    (hcont : ContinuousOn vr (Set.Icc 0 a))
    (hderiv : ∀ r ∈ Set.Ioo 0 a, HasDerivAt vr (vr' r) r)
    (hint : IntervalIntegrable (fun r ↦ 4 * Real.pi * (r ^ 2 * vr' r + 2 * r * vr r))
      MeasureTheory.volume 0 a) :
    ((4 / 3 : ℝ) * Real.pi * a ^ 3)⁻¹ *
        ∫ r in (0 : ℝ)..a, 4 * Real.pi * (r ^ 2 * vr' r + 2 * r * vr r) =
      (3 / a) * vr a := by
  let F : ℝ → ℝ := fun r ↦ 4 * Real.pi * (r ^ 2 * vr r)
  have hF_cont : ContinuousOn F (Set.Icc 0 a) :=
    continuousOn_const.mul ((continuousOn_pow 2).mul hcont)
  have hF_deriv : ∀ r ∈ Set.Ioo 0 a,
      HasDerivAt F (4 * Real.pi * (r ^ 2 * vr' r + 2 * r * vr r)) r := fun r hr ↦
    (hasDerivAt_sq_mul_radial_raw (hderiv r hr)).const_mul (4 * Real.pi)
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ha.le hF_cont hF_deriv hint
  rw [hFTC]
  dsimp only [F]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have ha0 : a ≠ 0 := ha.ne'
  field_simp [hpi, ha0]
  ring

/-- Matching radial-divergence integral over `[0, a]`: since `{0}` has Lebesgue measure zero,
the `radialVolStrainRate` integral equals `(3 / a) v_r(a)` after dividing by `(4/3) π a^3`. -/
theorem avgVolStrainRate_radial_ball_radialVolStrainRate {a : ℝ} (ha : 0 < a) {vr vr' : ℝ → ℝ}
    (hcont : ContinuousOn vr (Set.Icc 0 a))
    (hderiv : ∀ r ∈ Set.Ioo 0 a, HasDerivAt vr (vr' r) r)
    (hint : IntervalIntegrable (fun r ↦ 4 * Real.pi * (r ^ 2 * vr' r + 2 * r * vr r))
      MeasureTheory.volume 0 a) :
    ((4 / 3 : ℝ) * Real.pi * a ^ 3)⁻¹ *
        ∫ r in (0 : ℝ)..a,
          4 * Real.pi * (r ^ 2 * radialVolStrainRate (vr r) (vr' r) r) =
      (3 / a) * vr a := by
  have heq : ∀ᵐ r ∂MeasureTheory.volume, r ∈ Set.uIoc 0 a →
      4 * Real.pi * (r ^ 2 * radialVolStrainRate (vr r) (vr' r) r) =
        4 * Real.pi * (r ^ 2 * vr' r + 2 * r * vr r) := by
    refine Filter.Eventually.of_forall fun r hr ↦ ?_
    rw [Set.uIoc_of_le ha.le] at hr
    have hr0 : r ≠ 0 := hr.1.ne'
    rw [radialVolStrainRate_apply]
    field_simp [hr0]
  rw [intervalIntegral.integral_congr_ae heq]
  exact avgVolStrainRate_radial_ball ha hcont hderiv hint

/-- Under constant area-to-volume ratio `3 / a`, the continuum restitution ratio reduces to the
boundary radial velocity ratio `-v_r(a, t_c) / v_r(a, 0)`. -/
theorem continuumRestitution_eq_radialRatio {a v0 vtc : ℝ} (ha : a ≠ 0) (hv0 : v0 ≠ 0) :
    -((3 / a) * vtc) / ((3 / a) * v0) = -vtc / v0 := by
  field_simp [ha, hv0]

/-! ### 2. Radial Viscoelastic Equilibrium PDE Derivation -/

/-- Radial viscoelastic normal stress `σ_rr` in spherical coordinates. -/
def radialStressRR (lam G ϑ u' u uDot' uDot r : ℝ) : ℝ :=
  lam * (u' + 2 * u / r) + 2 * G * u' + ϑ * (uDot' + 2 * uDot / r)

/-- Unfolding formula for `radialStressRR`. -/
theorem radialStressRR_def :
    radialStressRR = fun lam G ϑ u' u uDot' uDot r ↦
      lam * (u' + 2 * u / r) + 2 * G * u' + ϑ * (uDot' + 2 * uDot / r) := by
  rfl

/-- Pointwise evaluation formula for `radialStressRR`. -/
@[simp]
theorem radialStressRR_apply (lam G ϑ u' u uDot' uDot r : ℝ) :
    radialStressRR lam G ϑ u' u uDot' uDot r =
      lam * (u' + 2 * u / r) + 2 * G * u' + ϑ * (uDot' + 2 * uDot / r) := by
  rfl

/-- Hoop viscoelastic normal stress `σ_θθ = σ_φφ` in spherical coordinates. -/
def hoopStressTT (lam G ϑ u' u uDot' uDot r : ℝ) : ℝ :=
  lam * (u' + 2 * u / r) + 2 * G * (u / r) + ϑ * (uDot' + 2 * uDot / r)

/-- Unfolding formula for `hoopStressTT`. -/
theorem hoopStressTT_def :
    hoopStressTT = fun lam G ϑ u' u uDot' uDot r ↦
      lam * (u' + 2 * u / r) + 2 * G * (u / r) + ϑ * (uDot' + 2 * uDot / r) := by
  rfl

/-- Pointwise evaluation formula for `hoopStressTT`. -/
@[simp]
theorem hoopStressTT_apply (lam G ϑ u' u uDot' uDot r : ℝ) :
    hoopStressTT lam G ϑ u' u uDot' uDot r =
      lam * (u' + 2 * u / r) + 2 * G * (u / r) + ϑ * (uDot' + 2 * uDot / r) := by
  rfl

/-- Spherical radial Laplacian operator `u'' + 2 u' / r - 2 u / r^2`. -/
def sphericalRadialOp (u'' u' u r : ℝ) : ℝ :=
  u'' + 2 * u' / r - 2 * u / r ^ 2

/-- Unfolding formula for `sphericalRadialOp`. -/
theorem sphericalRadialOp_def :
    sphericalRadialOp = fun u'' u' u r ↦ u'' + 2 * u' / r - 2 * u / r ^ 2 := by
  rfl

/-- Pointwise evaluation formula for `sphericalRadialOp`. -/
@[simp]
theorem sphericalRadialOp_apply (u'' u' u r : ℝ) :
    sphericalRadialOp u'' u' u r = u'' + 2 * u' / r - 2 * u / r ^ 2 := by
  rfl

/-- Exact radial derivative of `σ_rr` in terms of `sphericalRadialOp` and `(2/r)(σ_rr - σ_θθ)`. -/
theorem hasDerivAt_radialStressRR {lam G ϑ r u'' uDot'' : ℝ} (hr : r ≠ 0)
    {u u' uDot uDot' : ℝ → ℝ}
    (hu : HasDerivAt u (u' r) r) (hu' : HasDerivAt u' u'' r)
    (huDot : HasDerivAt uDot (uDot' r) r) (huDot' : HasDerivAt uDot' uDot'' r) :
    HasDerivAt (fun s ↦ radialStressRR lam G ϑ (u' s) (u s) (uDot' s) (uDot s) s)
      ((lam + 2 * G) * sphericalRadialOp u'' (u' r) (u r) r +
        ϑ * sphericalRadialOp uDot'' (uDot' r) (uDot r) r -
        (2 / r) * (radialStressRR lam G ϑ (u' r) (u r) (uDot' r) (uDot r) r -
          hoopStressTT lam G ϑ (u' r) (u r) (uDot' r) (uDot r) r)) r := by
  have huDiv : HasDerivAt (fun s ↦ u s / s) ((u' r * r - u r * 1) / r ^ 2) r :=
    hu.div (hasDerivAt_id r) hr
  have huDotDiv : HasDerivAt (fun s ↦ uDot s / s) ((uDot' r * r - uDot r * 1) / r ^ 2) r :=
    huDot.div (hasDerivAt_id r) hr
  have h1 : HasDerivAt (fun s ↦ lam * (u' s + 2 * (u s / s)))
      (lam * (u'' + 2 * ((u' r * r - u r * 1) / r ^ 2))) r :=
    (hu'.add (huDiv.const_mul 2)).const_mul lam
  have h2 : HasDerivAt (fun s ↦ 2 * G * u' s) (2 * G * u'') r :=
    hu'.const_mul (2 * G)
  have h3 : HasDerivAt (fun s ↦ ϑ * (uDot' s + 2 * (uDot s / s)))
      (ϑ * (uDot'' + 2 * ((uDot' r * r - uDot r * 1) / r ^ 2))) r :=
    (huDot'.add (huDotDiv.const_mul 2)).const_mul ϑ
  have hsum : HasDerivAt (fun s ↦ radialStressRR lam G ϑ (u' s) (u s) (uDot' s) (uDot s) s)
      (lam * (u'' + 2 * ((u' r * r - u r * 1) / r ^ 2)) + 2 * G * u'' +
        ϑ * (uDot'' + 2 * ((uDot' r * r - uDot r * 1) / r ^ 2))) r := by
    refine ((h1.fun_add h2).fun_add h3).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ ?_)
    simp only [radialStressRR_apply]
    ring
  refine hsum.congr_deriv ?_
  simp only [sphericalRadialOp_apply, radialStressRR_apply, hoopStressTT_apply]
  field_simp [hr]
  ring

/-- Radial momentum equilibrium identity: `∂_r σ_rr + (2/r)(σ_rr - σ_θθ)` equals the
viscoelastic operator `(λ + 2G) L_r[u] + ϑ L_r[u_dot]`. -/
theorem hasDerivAt_radialStressRR_add_hoop_diff {lam G ϑ r u'' uDot'' S' : ℝ} (hr : r ≠ 0)
    {u u' uDot uDot' : ℝ → ℝ}
    (hu : HasDerivAt u (u' r) r) (hu' : HasDerivAt u' u'' r)
    (huDot : HasDerivAt uDot (uDot' r) r) (huDot' : HasDerivAt uDot' uDot'' r)
    (hS : HasDerivAt (fun s ↦ radialStressRR lam G ϑ (u' s) (u s) (uDot' s) (uDot s) s) S' r) :
    S' + (2 / r) * (radialStressRR lam G ϑ (u' r) (u r) (uDot' r) (uDot r) r -
        hoopStressTT lam G ϑ (u' r) (u r) (uDot' r) (uDot r) r) =
      (lam + 2 * G) * sphericalRadialOp u'' (u' r) (u r) r +
        ϑ * sphericalRadialOp uDot'' (uDot' r) (uDot r) r := by
  have hS_eq := hS.unique (hasDerivAt_radialStressRR hr hu hu' huDot huDot')
  linarith

/-! ### 3. Separation of Variables and Spherical Bessel Spatial Mode -/

/-- Separated product `u_r(r, t) = R(r) T(t)` satisfies the viscoelastic radial PDE whenever
`R` satisfies the spatial spherical Bessel ODE with eigenvalue `k^2` and `T` satisfies the
damped harmonic oscillator ODE. -/
theorem separatedSolution_satisfies_radialPDE {M ϑ ρ k r R'' R' R T'' T' T : ℝ}
    (hR : sphericalRadialOp R'' R' R r + k ^ 2 * R = 0)
    (hT : ρ * T'' + k ^ 2 * ϑ * T' + k ^ 2 * M * T = 0) :
    M * sphericalRadialOp (R'' * T) (R' * T) (R * T) r +
        ϑ * sphericalRadialOp (R'' * T') (R' * T') (R * T') r =
      ρ * (R * T'') := by
  simp only [sphericalRadialOp_apply] at hR ⊢
  linear_combination M * T * hR + ϑ * T' * hR - R * hT

/-- Separation-of-variables quotient identity in spherical coordinates. -/
theorem separation_quotient_eq {M ϑ ρ r R'' R' R T'' T' T : ℝ}
    (hr : r ≠ 0) (hR : R ≠ 0) (hT : T ≠ 0) (hDen : M + ϑ * (T' / T) ≠ 0)
    (hPDE : M * sphericalRadialOp (R'' * T) (R' * T) (R * T) r +
        ϑ * sphericalRadialOp (R'' * T') (R' * T') (R * T') r = ρ * (R * T'')) :
    R'' / R + 2 * R' / (r * R) - 2 / r ^ 2 = ρ * T'' / ((M + ϑ * (T' / T)) * T) := by
  simp only [sphericalRadialOp_apply] at hPDE
  field_simp [hr] at hPDE
  have hMT : M * T + ϑ * T' ≠ 0 := by
    have heq : M * T + ϑ * T' = (M + ϑ * (T' / T)) * T := by
      field_simp [hT]
    rw [heq]
    exact mul_ne_zero hDen hT
  field_simp [hr, hR, hT, hDen, hMT]
  linear_combination hPDE

/-- Spatial radial eigenmode `R(r) = A₁ j₁(k r)` using canonical `Real.sphericalBesselJ 1`. -/
def radialSpatialMode (A₁ k r : ℝ) : ℝ :=
  A₁ * Real.sphericalBesselJ 1 (k * r)

/-- Unfolding formula for `radialSpatialMode`. -/
theorem radialSpatialMode_def :
    radialSpatialMode = fun A₁ k r ↦ A₁ * Real.sphericalBesselJ 1 (k * r) := by
  rfl

/-- Pointwise evaluation formula for `radialSpatialMode`. -/
@[simp]
theorem radialSpatialMode_apply (A₁ k r : ℝ) :
    radialSpatialMode A₁ k r = A₁ * Real.sphericalBesselJ 1 (k * r) := by
  rfl

/-- Center boundary condition `R(0) = 0`. -/
theorem radialSpatialMode_zero (A₁ k : ℝ) : radialSpatialMode A₁ k 0 = 0 := by
  simp [radialSpatialMode_apply]

/-- First radial derivative of `radialSpatialMode` for `k ≠ 0` and `r ≠ 0`. -/
theorem hasDerivAt_radialSpatialMode {A₁ k r : ℝ} (hk : k ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (radialSpatialMode A₁ k)
      (A₁ * k * (Real.sphericalBesselJ 0 (k * r) -
        2 / (k * r) * Real.sphericalBesselJ 1 (k * r))) r := by
  have hkr : k * r ≠ 0 := mul_ne_zero hk hr
  have hj1 := Real.hasDerivAt_sphericalBesselJ_succ 0 hkr
  have hlin : HasDerivAt (fun s : ℝ ↦ k * s) k r := by
    simpa using (hasDerivAt_id' r).const_mul k
  refine ((hj1.comp r hlin).const_mul A₁).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s ↦ ?_) |>.congr_deriv ?_
  · simp [radialSpatialMode_apply]
  · push_cast
    ring

/-- Second radial derivative of `radialSpatialMode` for `k ≠ 0` and `r ≠ 0`. -/
theorem hasDerivAt_radialSpatialMode_deriv {A₁ k r : ℝ} (hk : k ≠ 0) (hr : r ≠ 0) :
    HasDerivAt (fun s ↦ A₁ * k * (Real.sphericalBesselJ 0 (k * s) -
        2 / (k * s) * Real.sphericalBesselJ 1 (k * s)))
      (A₁ * k ^ 2 * (-2 / (k * r) * Real.sphericalBesselJ 0 (k * r) +
        (6 / (k * r) ^ 2 - 1) * Real.sphericalBesselJ 1 (k * r))) r := by
  have hkr : k * r ≠ 0 := mul_ne_zero hk hr
  have hlin : HasDerivAt (fun s : ℝ ↦ k * s) k r := by
    simpa using (hasDerivAt_id' r).const_mul k
  have hj0 : HasDerivAt (fun s ↦ Real.sphericalBesselJ 0 (k * s))
      (-Real.sphericalBesselJ 1 (k * r) * k) r := by
    refine ((Real.hasDerivAt_sphericalBesselJ 0 hkr).comp r hlin).congr_deriv ?_
    simp
  have hj1 : HasDerivAt (fun s ↦ Real.sphericalBesselJ 1 (k * s))
      ((Real.sphericalBesselJ 0 (k * r) -
        2 / (k * r) * Real.sphericalBesselJ 1 (k * r)) * k) r := by
    refine ((Real.hasDerivAt_sphericalBesselJ_succ 0 hkr).comp r hlin).congr_deriv ?_
    push_cast
    ring
  have hinv : HasDerivAt (fun s ↦ 2 / (k * s)) (-2 * k / (k * r) ^ 2) r := by
    have hdiv := (hasDerivAt_const r (2 : ℝ)).div hlin hkr
    refine hdiv.congr_deriv ?_
    ring
  have hprod := hinv.mul hj1
  have hdiff := (hj0.fun_sub hprod).const_mul (A₁ * k)
  refine hdiff.congr_deriv ?_
  field_simp [hk, hr]
  ring

/-- The spatial spherical Bessel mode `R(r) = A₁ j₁(k r)` solves the radial spatial ODE
`R'' + (2/r) R' + (k^2 - 2/r^2) R = 0` for `k ≠ 0` and `r ≠ 0`. -/
theorem radialSpatialMode_satisfies_ode {A₁ k r : ℝ} (hk : k ≠ 0) (hr : r ≠ 0) :
    sphericalRadialOp
      (A₁ * k ^ 2 * (-2 / (k * r) * Real.sphericalBesselJ 0 (k * r) +
        (6 / (k * r) ^ 2 - 1) * Real.sphericalBesselJ 1 (k * r)))
      (A₁ * k * (Real.sphericalBesselJ 0 (k * r) -
        2 / (k * r) * Real.sphericalBesselJ 1 (k * r)))
      (radialSpatialMode A₁ k r) r + k ^ 2 * radialSpatialMode A₁ k r = 0 := by
  simp only [sphericalRadialOp_apply, radialSpatialMode_apply]
  field_simp [hk, hr]
  ring

/-- Equivalence between the traction-free boundary condition at `r = a` and the eigenvalue
relation `λ / G = 4 j₁(k a) / sin(k a) - 2`. -/
theorem tractionFreeBC_iff_lameRatio {a k A₁ lam G : ℝ} (ha : 0 < a) (hk : 0 < k)
    (hA : A₁ ≠ 0) (hG : G ≠ 0) (hsin : Real.sin (k * a) ≠ 0) :
    let R' := A₁ * k * (Real.sphericalBesselJ 0 (k * a) -
      2 / (k * a) * Real.sphericalBesselJ 1 (k * a))
    lam * (R' + 2 * radialSpatialMode A₁ k a / a) + 2 * G * R' = 0 ↔
      lam / G = 4 * Real.sphericalBesselJ 1 (k * a) / Real.sin (k * a) - 2 := by
  intro R'
  have hka : k * a ≠ 0 := (mul_pos hk ha).ne'
  have hj0 : Real.sphericalBesselJ 0 (k * a) = Real.sin (k * a) / (k * a) :=
    Real.sphericalBesselJ_zero_eq hka
  have hR'_add : R' + 2 * radialSpatialMode A₁ k a / a = A₁ * Real.sin (k * a) / a := by
    dsimp only [R']
    rw [radialSpatialMode_apply, hj0]
    field_simp [hk.ne', ha.ne']
    ring
  have hR'_eq : R' =
      A₁ * Real.sin (k * a) / a - 2 * A₁ * Real.sphericalBesselJ 1 (k * a) / a := by
    rw [radialSpatialMode_apply] at hR'_add
    linear_combination hR'_add
  rw [hR'_add, hR'_eq]
  constructor
  · intro hbc
    have hbc' : lam * (A₁ * Real.sin (k * a)) +
        2 * G * (A₁ * Real.sin (k * a) - 2 * A₁ * Real.sphericalBesselJ 1 (k * a)) = 0 := by
      field_simp [ha.ne'] at hbc
      linear_combination hbc
    have hfac : A₁ * (lam * Real.sin (k * a) +
        2 * G * (Real.sin (k * a) - 2 * Real.sphericalBesselJ 1 (k * a))) = 0 := by
      linear_combination hbc'
    have hcore : lam * Real.sin (k * a) +
        2 * G * (Real.sin (k * a) - 2 * Real.sphericalBesselJ 1 (k * a)) = 0 :=
      (mul_eq_zero.mp hfac).resolve_left hA
    field_simp [hG, hsin]
    linear_combination hcore
  · intro hrat
    have hlam : lam = (4 * Real.sphericalBesselJ 1 (k * a) / Real.sin (k * a) - 2) * G :=
      (div_eq_iff hG).mp hrat
    rw [hlam]
    field_simp [hsin, ha.ne']
    ring

/-! ### 4. Fundamental Eigenvalue Existence and High-Stiffness Asymptotics -/

/-- Lamé ratio `λ / G` as a function of the dimensionless wavenumber `x = k a`:
`4 j₁(x) / sin x - 2`. -/
def lameRatioFromWavenumber (x : ℝ) : ℝ :=
  4 * Real.sphericalBesselJ 1 x / Real.sin x - 2

/-- Unfolding formula for `lameRatioFromWavenumber`. -/
theorem lameRatioFromWavenumber_def :
    lameRatioFromWavenumber = fun x ↦ 4 * Real.sphericalBesselJ 1 x / Real.sin x - 2 := by
  rfl

/-- Pointwise evaluation formula for `lameRatioFromWavenumber`. -/
@[simp]
theorem lameRatioFromWavenumber_apply (x : ℝ) :
    lameRatioFromWavenumber x = 4 * Real.sphericalBesselJ 1 x / Real.sin x - 2 := by
  rfl

/-- Value at `x = π / 2`: `16 / π^2 - 2`. -/
theorem lameRatioFromWavenumber_pi_div_two :
    lameRatioFromWavenumber (Real.pi / 2) = 16 / Real.pi ^ 2 - 2 := by
  have hpi2 : Real.pi / 2 ≠ 0 := by positivity
  rw [lameRatioFromWavenumber_apply, Real.sphericalBesselJ_one_eq hpi2,
    Real.sin_pi_div_two, Real.cos_pi_div_two]
  field_simp [Real.pi_ne_zero]
  ring

/-- At `x = π / 2`, the Lamé ratio function is strictly negative (`16 / π^2 - 2 < 0`). -/
theorem lameRatioFromWavenumber_pi_div_two_neg :
    lameRatioFromWavenumber (Real.pi / 2) < 0 := by
  rw [lameRatioFromWavenumber_pi_div_two]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h8 : (8 : ℝ) < Real.pi ^ 2 := by nlinarith
  rw [sub_neg, div_lt_iff₀ (pow_pos Real.pi_pos 2)]
  linarith

/-- Continuity of `lameRatioFromWavenumber` on `[π / 2, π)`. -/
theorem continuousOn_lameRatioFromWavenumber :
    ContinuousOn lameRatioFromWavenumber (Set.Ico (Real.pi / 2) Real.pi) := by
  have hnum : ContinuousOn (fun x ↦ 4 * Real.sphericalBesselJ 1 x)
      (Set.Ico (Real.pi / 2) Real.pi) :=
    (continuous_const.mul (Real.continuous_sphericalBesselJ 1)).continuousOn
  have hden : ContinuousOn Real.sin (Set.Ico (Real.pi / 2) Real.pi) :=
    Real.continuous_sin.continuousOn
  have hne : ∀ x ∈ Set.Ico (Real.pi / 2) Real.pi, Real.sin x ≠ 0 := fun x hx ↦
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hx.1]) hx.2).ne'
  exact (hnum.div hden hne).sub continuousOn_const

/-- Derivative of `lameRatioFromWavenumber` at any `x > 0` with `sin x ≠ 0`. -/
theorem hasDerivAt_lameRatioFromWavenumber {x : ℝ} (hx : 0 < x) (hsin : Real.sin x ≠ 0) :
    HasDerivAt lameRatioFromWavenumber
      (4 * (x ^ 2 + x * Real.sin x * Real.cos x - 2 * Real.sin x ^ 2) /
        (x ^ 3 * Real.sin x ^ 2)) x := by
  have hev : (fun y ↦ 4 / y ^ 2 - 4 * Real.cos y / (y * Real.sin y) - 2) =ᶠ[𝓝 x]
      lameRatioFromWavenumber := by
    filter_upwards [eventually_ne_nhds hx.ne',
      Real.continuous_sin.continuousAt.eventually_ne hsin] with y hy hsy
    rw [lameRatioFromWavenumber_apply, Real.sphericalBesselJ_one_eq hy]
    field_simp [hy, hsy]
  have h1 : HasDerivAt (fun y : ℝ ↦ 4 / y ^ 2) (-8 / x ^ 3) x := by
    have hpow : HasDerivAt (fun y : ℝ ↦ y ^ 2) (2 * x) x := by
      simpa using hasDerivAt_pow 2 x
    refine ((hasDerivAt_const x (4 : ℝ)).div hpow (pow_ne_zero 2 hx.ne')).congr_deriv ?_
    field_simp [hx.ne']
    ring
  have h2 : HasDerivAt (fun y : ℝ ↦ 4 * Real.cos y / (y * Real.sin y))
      (4 * (-x - Real.sin x * Real.cos x) / (x ^ 2 * Real.sin x ^ 2)) x := by
    have hnum : HasDerivAt (fun y : ℝ ↦ 4 * Real.cos y) (-4 * Real.sin x) x := by
      refine (Real.hasDerivAt_cos x).const_mul 4 |>.congr_deriv ?_
      ring
    have hden : HasDerivAt (fun y : ℝ ↦ y * Real.sin y) (Real.sin x + x * Real.cos x) x := by
      refine ((hasDerivAt_id' x).mul (Real.hasDerivAt_sin x)).congr_deriv ?_
      ring
    have hsc : Real.sin x ^ 2 + Real.cos x ^ 2 = 1 := Real.sin_sq_add_cos_sq x
    have hnum_eq : (-4 * Real.sin x) * (x * Real.sin x) -
        (4 * Real.cos x) * (Real.sin x + x * Real.cos x) =
        4 * (-x - Real.sin x * Real.cos x) := by
      linear_combination -4 * x * hsc
    refine (hnum.div hden (mul_ne_zero hx.ne' hsin)).congr_deriv ?_
    rw [← hnum_eq]
    field_simp [hx.ne', hsin]
  have hsub := ((h1.fun_sub h2).fun_sub (hasDerivAt_const x (2 : ℝ))).congr_of_eventuallyEq hev.symm
  refine hsub.congr_deriv ?_
  field_simp [hx.ne', hsin]
  ring

private lemma deriv_numerator_pos {x : ℝ} (hx1 : Real.pi / 2 ≤ x) (hx2 : x < Real.pi) :
    0 < x ^ 2 + x * Real.sin x * Real.cos x - 2 * Real.sin x ^ 2 := by
  set u : ℝ := x - Real.pi / 2
  have hu_def : u = x - Real.pi / 2 := rfl
  have hu0 : 0 ≤ u := sub_nonneg.mpr hx1
  have hu_lt : u < Real.pi / 2 := by linarith [hu_def]
  have hx_eq : x = u + Real.pi / 2 := by linarith [hu_def]
  have hsin_eq : Real.sin x = Real.cos u := by rw [hx_eq, Real.sin_add_pi_div_two]
  have hcos_eq : Real.cos x = -Real.sin u := by rw [hx_eq, Real.cos_add_pi_div_two]
  have hcos_pos : 0 < Real.cos u :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], hu_lt⟩
  have hcos_le : Real.cos u ≤ 1 := Real.cos_le_one u
  have hsin_nn : 0 ≤ Real.sin u :=
    Real.sin_nonneg_of_nonneg_of_le_pi hu0 (by linarith [Real.pi_pos])
  have hsin_le : Real.sin u ≤ u := Real.sin_le hu0
  have hx_pos : 0 < x := by linarith [Real.pi_pos]
  have hprod_le : x * Real.cos u * Real.sin u ≤ x * u := by
    calc x * Real.cos u * Real.sin u
        ≤ x * 1 * Real.sin u := by gcongr
      _ = x * Real.sin u := by ring
      _ ≤ x * u := by gcongr
  have hsq_le : Real.cos u ^ 2 ≤ 1 := by nlinarith [hcos_pos.le]
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi_sq : (8 : ℝ) < Real.pi ^ 2 := by nlinarith
  rw [hsin_eq, hcos_eq]
  have hmain : (Real.pi / 2) * x - 2 ≤
      x ^ 2 + x * Real.cos u * (-Real.sin u) - 2 * Real.cos u ^ 2 := by
    nlinarith [hu_def]
  have hlow : 0 < (Real.pi / 2) * x - 2 := by
    have : (Real.pi / 2) * (Real.pi / 2) ≤ (Real.pi / 2) * x := by
      nlinarith [Real.pi_pos]
    linarith
  linarith

/-- `lameRatioFromWavenumber` is strictly increasing on `[π / 2, π)`. -/
theorem strictMonoOn_lameRatioFromWavenumber :
    StrictMonoOn lameRatioFromWavenumber (Set.Ico (Real.pi / 2) Real.pi) := by
  refine strictMonoOn_of_deriv_pos (convex_Ico (Real.pi / 2) Real.pi)
    continuousOn_lameRatioFromWavenumber fun x hx ↦ ?_
  rw [interior_Ico] at hx
  have hx0 : 0 < x := by linarith [Real.pi_pos, hx.1]
  have hsin : 0 < Real.sin x := Real.sin_pos_of_pos_of_lt_pi hx0 hx.2
  rw [(hasDerivAt_lameRatioFromWavenumber hx0 hsin.ne').deriv]
  have hnum := deriv_numerator_pos hx.1.le hx.2
  exact div_pos (mul_pos (by norm_num) hnum) (mul_pos (pow_pos hx0 3) (sq_pos_of_pos hsin))

/-- As `x → π⁻`, `lameRatioFromWavenumber x → +∞`. -/
theorem tendsto_lameRatioFromWavenumber_atTop :
    Tendsto lameRatioFromWavenumber (𝓝[<] Real.pi) Filter.atTop := by
  have hj1_lim : Tendsto (fun x ↦ 4 * Real.sphericalBesselJ 1 x) (𝓝[<] Real.pi)
      (nhds (4 / Real.pi)) := by
    have hcont : Continuous (fun x ↦ 4 * Real.sphericalBesselJ 1 x) :=
      continuous_const.mul (Real.continuous_sphericalBesselJ 1)
    have hval : 4 * Real.sphericalBesselJ 1 Real.pi = 4 / Real.pi := by
      rw [Real.sphericalBesselJ_one_eq Real.pi_ne_zero, Real.sin_pi, Real.cos_pi]
      field_simp [Real.pi_ne_zero]
      ring
    have ht := (hcont.tendsto Real.pi).mono_left (nhdsWithin_le_nhds (s := Set.Iio Real.pi))
    simpa [hval] using ht
  have hsin_lim : Tendsto Real.sin (𝓝[<] Real.pi) (𝓝[>] 0) := by
    have h0 : Tendsto Real.sin (𝓝[<] Real.pi) (nhds 0) := by
      have ht := (Real.continuous_sin.tendsto Real.pi).mono_left
        (nhdsWithin_le_nhds (s := Set.Iio Real.pi))
      simpa [Real.sin_pi] using ht
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0 ?_
    have hmem : Set.Ioo 0 Real.pi ∈ 𝓝[<] Real.pi := Ioo_mem_nhdsLT Real.pi_pos
    filter_upwards [hmem] with x hx
    exact Real.sin_pos_of_pos_of_lt_pi hx.1 hx.2
  have hinv_lim : Tendsto (fun x ↦ (Real.sin x)⁻¹) (𝓝[<] Real.pi) Filter.atTop :=
    tendsto_inv_nhdsGT_zero.comp hsin_lim
  have hmul : Tendsto (fun x ↦ 4 * Real.sphericalBesselJ 1 x * (Real.sin x)⁻¹)
      (𝓝[<] Real.pi) Filter.atTop :=
    hj1_lim.pos_mul_atTop (div_pos (by norm_num) Real.pi_pos) hinv_lim
  have hsub : Tendsto (fun x ↦ 4 * Real.sphericalBesselJ 1 x / Real.sin x - 2)
      (𝓝[<] Real.pi) Filter.atTop := by
    simpa [div_eq_mul_inv, sub_eq_add_neg] using hmul.atTop_add tendsto_const_nhds
  exact hsub

/-- For every `r ≥ 0`, there is a unique angle `x ∈ (π / 2, π)` satisfying
`lameRatioFromWavenumber x = r`. -/
theorem existsUnique_fundamentalAngle {r : ℝ} (hr : 0 ≤ r) :
    ∃! x ∈ Set.Ioo (Real.pi / 2) Real.pi, lameRatioFromWavenumber x = r := by
  have hev_gt : ∀ᶠ x in 𝓝[<] Real.pi, r < lameRatioFromWavenumber x :=
    tendsto_lameRatioFromWavenumber_atTop.eventually (eventually_gt_atTop r)
  have hev_mem : ∀ᶠ x in 𝓝[<] Real.pi, x ∈ Set.Ioo (Real.pi / 2) Real.pi :=
    Ioo_mem_nhdsLT (half_lt_self Real.pi_pos)
  obtain ⟨b, hb_mem, hb_gt⟩ := (hev_mem.and hev_gt).exists
  have hsub : Set.Icc (Real.pi / 2) b ⊆ Set.Ico (Real.pi / 2) Real.pi := fun _ hx ↦
    ⟨hx.1, hx.2.trans_lt hb_mem.2⟩
  have hcont : ContinuousOn lameRatioFromWavenumber (Set.Icc (Real.pi / 2) b) :=
    continuousOn_lameRatioFromWavenumber.mono hsub
  have hfa : lameRatioFromWavenumber (Real.pi / 2) ≤ r :=
    lameRatioFromWavenumber_pi_div_two_neg.le.trans hr
  obtain ⟨x, hx_mem, hx_eq⟩ := intermediate_value_Icc hb_mem.1.le hcont ⟨hfa, hb_gt.le⟩
  have hx_ne : x ≠ Real.pi / 2 := by
    intro h
    rw [h] at hx_eq
    linarith [lameRatioFromWavenumber_pi_div_two_neg]
  have hx_oo : x ∈ Set.Ioo (Real.pi / 2) Real.pi :=
    ⟨lt_of_le_of_ne hx_mem.1 hx_ne.symm, hx_mem.2.trans_lt hb_mem.2⟩
  refine ⟨x, ⟨hx_oo, hx_eq⟩, fun y ⟨hy_oo, hy_eq⟩ ↦ ?_⟩
  exact strictMonoOn_lameRatioFromWavenumber.injOn ⟨hy_oo.1.le, hy_oo.2⟩
    ⟨hx_oo.1.le, hx_oo.2⟩ (hy_eq.trans hx_eq.symm)

/-- For every `a > 0` and `r ≥ 0`, there is a unique fundamental wavenumber
`k ∈ (π / (2 a), π / a)` satisfying `lameRatioFromWavenumber (k * a) = r`. -/
theorem existsUnique_fundamentalWavenumber {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    ∃! k ∈ Set.Ioo (Real.pi / (2 * a)) (Real.pi / a),
      lameRatioFromWavenumber (k * a) = r := by
  obtain ⟨x, ⟨hx_oo, hx_eq⟩, hx_uniq⟩ := existsUnique_fundamentalAngle hr
  refine ⟨x / a, ⟨⟨?_, ?_⟩, ?_⟩, fun k ⟨hk_oo, hk_eq⟩ ↦ ?_⟩
  · rw [div_lt_div_iff₀ (mul_pos two_pos ha) ha]
    have : Real.pi / 2 < x := hx_oo.1
    rw [div_lt_iff₀ two_pos] at this
    nlinarith
  · exact (div_lt_div_iff_of_pos_right ha).mpr hx_oo.2
  · rw [div_mul_cancel₀ _ ha.ne']
    exact hx_eq
  · have hka_oo : k * a ∈ Set.Ioo (Real.pi / 2) Real.pi := by
      refine ⟨?_, (lt_div_iff₀ ha).mp hk_oo.2⟩
      have hk1 : Real.pi / (2 * a) < k := hk_oo.1
      rw [div_lt_iff₀ (mul_pos two_pos ha)] at hk1
      rw [div_lt_iff₀ two_pos]
      linarith
    have hka_eq : k * a = x := hx_uniq (k * a) ⟨hka_oo, hk_eq⟩
    exact (eq_div_iff ha.ne').mpr hka_eq

/-- Fundamental dimensionless eigenvalue angle `x = k a ∈ (π / 2, π)` for `r = λ / G ≥ 0`
(defaulting to `π` when `r < 0`), defined as the infimum of its singleton solution set. -/
def fundamentalAngle (r : ℝ) : ℝ :=
  if 0 ≤ r then sInf {x : ℝ | x ∈ Set.Ioo (Real.pi / 2) Real.pi ∧ lameRatioFromWavenumber x = r}
  else Real.pi

/-- Unfolding formula for `fundamentalAngle`. -/
theorem fundamentalAngle_def :
    fundamentalAngle = fun r ↦
      if 0 ≤ r then sInf {x : ℝ | x ∈ Set.Ioo (Real.pi / 2) Real.pi ∧ lameRatioFromWavenumber x = r}
      else Real.pi := by
  rfl

/-- Pointwise evaluation formula for `fundamentalAngle`. -/
@[simp]
theorem fundamentalAngle_apply (r : ℝ) :
    fundamentalAngle r =
      if 0 ≤ r then sInf {x : ℝ | x ∈ Set.Ioo (Real.pi / 2) Real.pi ∧ lameRatioFromWavenumber x = r}
      else Real.pi := by
  rfl

/-- Defining specification of `fundamentalAngle` for `r ≥ 0`. -/
theorem fundamentalAngle_spec {r : ℝ} (hr : 0 ≤ r) :
    fundamentalAngle r ∈ Set.Ioo (Real.pi / 2) Real.pi ∧
      lameRatioFromWavenumber (fundamentalAngle r) = r := by
  obtain ⟨x₀, hx₀, huniq⟩ := existsUnique_fundamentalAngle hr
  have hset :
      {x : ℝ | x ∈ Set.Ioo (Real.pi / 2) Real.pi ∧ lameRatioFromWavenumber x = r} = {x₀} :=
    Set.ext fun y ↦ ⟨fun hy ↦ huniq y hy, fun hy ↦ by rwa [Set.mem_singleton_iff.mp hy]⟩
  rw [fundamentalAngle_apply, ite_eq_left_iff.mpr fun h ↦ absurd hr h, hset, csInf_singleton]
  exact hx₀

/-- Uniqueness characterization of `fundamentalAngle` on `(π / 2, π)`. -/
theorem fundamentalAngle_eq_iff {r x : ℝ} (hr : 0 ≤ r)
    (hx : x ∈ Set.Ioo (Real.pi / 2) Real.pi) :
    fundamentalAngle r = x ↔ lameRatioFromWavenumber x = r := by
  constructor
  · intro h
    rw [← h]
    exact (fundamentalAngle_spec hr).2
  · intro h
    exact (existsUnique_fundamentalAngle hr).unique (fundamentalAngle_spec hr) ⟨hx, h⟩

/-- Fundamental wavenumber `k = fundamentalAngle r / a` for assembly radius `a` and ratio
`r = λ / G`. -/
def fundamentalWavenumber (a r : ℝ) : ℝ :=
  fundamentalAngle r / a

/-- Unfolding formula for `fundamentalWavenumber`. -/
theorem fundamentalWavenumber_def :
    fundamentalWavenumber = fun a r ↦ fundamentalAngle r / a := by
  rfl

/-- Pointwise evaluation formula for `fundamentalWavenumber`. -/
@[simp]
theorem fundamentalWavenumber_apply (a r : ℝ) :
    fundamentalWavenumber a r = fundamentalAngle r / a := by
  rfl

/-- Defining specification of `fundamentalWavenumber` for `a > 0` and `r ≥ 0`. -/
theorem fundamentalWavenumber_spec {a r : ℝ} (ha : 0 < a) (hr : 0 ≤ r) :
    fundamentalWavenumber a r ∈ Set.Ioo (Real.pi / (2 * a)) (Real.pi / a) ∧
      lameRatioFromWavenumber (fundamentalWavenumber a r * a) = r := by
  obtain ⟨hx_oo, hx_eq⟩ := fundamentalAngle_spec hr
  rw [fundamentalWavenumber_apply, div_mul_cancel₀ _ ha.ne']
  refine ⟨⟨?_, (div_lt_div_iff_of_pos_right ha).mpr hx_oo.2⟩, hx_eq⟩
  rw [div_lt_div_iff₀ (mul_pos two_pos ha) ha]
  have h1 : Real.pi / 2 < fundamentalAngle r := hx_oo.1
  rw [div_lt_iff₀ two_pos] at h1
  nlinarith

/-- The fundamental wavenumber `fundamentalWavenumber a (λ / G)` produces a spatial mode
satisfying the traction-free boundary condition at `r = a` and center condition at `r = 0`. -/
theorem fundamentalWavenumber_tractionFree {a lam G A₁ : ℝ} (ha : 0 < a)
    (hlam : 0 ≤ lam) (hG : 0 < G) (hA : A₁ ≠ 0) :
    let k := fundamentalWavenumber a (lam / G)
    let R' := A₁ * k * (Real.sphericalBesselJ 0 (k * a) -
      2 / (k * a) * Real.sphericalBesselJ 1 (k * a))
    0 < k ∧ Real.sin (k * a) ≠ 0 ∧ radialSpatialMode A₁ k 0 = 0 ∧
      lam * (R' + 2 * radialSpatialMode A₁ k a / a) + 2 * G * R' = 0 := by
  have hr : 0 ≤ lam / G := div_nonneg hlam hG.le
  set k := fundamentalWavenumber a (lam / G)
  obtain ⟨hk_oo, hratio⟩ := fundamentalWavenumber_spec ha hr
  have hk_pos : 0 < k := (div_pos Real.pi_pos (mul_pos two_pos ha)).trans hk_oo.1
  have hka_oo : k * a ∈ Set.Ioo (Real.pi / 2) Real.pi := by
    have hk_eq : k = fundamentalWavenumber a (lam / G) := rfl
    rw [hk_eq, fundamentalWavenumber_apply, div_mul_cancel₀ _ ha.ne']
    exact (fundamentalAngle_spec hr).1
  have hsin : Real.sin (k * a) ≠ 0 :=
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [Real.pi_pos, hka_oo.1]) hka_oo.2).ne'
  refine ⟨hk_pos, hsin, radialSpatialMode_zero A₁ k, ?_⟩
  exact (tractionFreeBC_iff_lameRatio ha hk_pos hA hG.ne' hsin).mpr
    (by rw [← lameRatioFromWavenumber_apply (k * a)]; exact hratio.symm)

/-- High-stiffness limit: `fundamentalAngle r → π` as `r = λ / G → +∞`. -/
theorem tendsto_fundamentalAngle_pi :
    Tendsto fundamentalAngle Filter.atTop (nhds Real.pi) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  set x₀ : ℝ := max (Real.pi / 2) (Real.pi - ε / 2)
  have hx₀_ge : Real.pi / 2 ≤ x₀ := le_max_left _ _
  have hx₀_lt : x₀ < Real.pi := max_lt (half_lt_self Real.pi_pos) (by linarith)
  refine ⟨max 0 (lameRatioFromWavenumber x₀ + 1), fun r hr ↦ ?_⟩
  have hr0 : 0 ≤ r := le_trans (le_max_left _ _) hr
  have hr_gt : lameRatioFromWavenumber x₀ < r := by
    linarith [le_trans (le_max_right _ _) hr]
  obtain ⟨hx_oo, hx_eq⟩ := fundamentalAngle_spec hr0
  have hx_gt : x₀ < fundamentalAngle r := by
    by_contra! hle
    have hmono := strictMonoOn_lameRatioFromWavenumber.monotoneOn
      ⟨hx_oo.1.le, hx_oo.2⟩ ⟨hx₀_ge, hx₀_lt⟩ hle
    rw [hx_eq] at hmono
    linarith
  rw [Real.dist_eq, abs_sub_lt_iff]
  have h1 : Real.pi - ε / 2 ≤ x₀ := le_max_right _ _
  constructor <;> linarith [hx_oo.2]

/-- Quantitative high-stiffness scaling limit `(π - fundamentalAngle r) * r → 4 / π`. -/
theorem tendsto_pi_sub_fundamentalAngle_mul :
    Tendsto (fun r ↦ (Real.pi - fundamentalAngle r) * r) Filter.atTop (nhds (4 / Real.pi)) := by
  have hsinc : Tendsto (fun u ↦ Real.sin u / u) (𝓝[≠] 0) (nhds 1) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp (Real.hasDerivAt_sin 0)
    have hs' : slope Real.sin 0 = fun u ↦ Real.sin u / u := by
      ext u
      simp [slope_def_field]
    rw [hs', Real.cos_zero] at hs
    exact hs
  have hinv_sinc : Tendsto (fun u ↦ u / Real.sin u) (𝓝[≠] 0) (nhds 1) := by
    have h := hsinc.inv₀ one_ne_zero
    simpa [inv_div] using h
  have hsub_tend : Tendsto (fun x ↦ Real.pi - x) (𝓝[<] Real.pi) (𝓝[≠] 0) := by
    have hcont_sub : Continuous (fun x ↦ Real.pi - x) := by fun_prop
    have h0 : Tendsto (fun x ↦ Real.pi - x) (𝓝[<] Real.pi) (nhds 0) := by
      have ht := (hcont_sub.tendsto Real.pi).mono_left
        (nhdsWithin_le_nhds (s := Set.Iio Real.pi))
      simpa using ht
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ h0 ?_
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact sub_ne_zero.mpr hx.ne'
  have hquo_x : Tendsto (fun x ↦ (Real.pi - x) / Real.sin x) (𝓝[<] Real.pi) (nhds 1) := by
    have hcomp := hinv_sinc.comp hsub_tend
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _
    simp [Real.sin_pi_sub]
  have hj1_x : Tendsto (fun x ↦ 4 * Real.sphericalBesselJ 1 x) (𝓝[<] Real.pi)
      (nhds (4 / Real.pi)) := by
    have hval : 4 * Real.sphericalBesselJ 1 Real.pi = 4 / Real.pi := by
      rw [Real.sphericalBesselJ_one_eq Real.pi_ne_zero, Real.sin_pi, Real.cos_pi]
      field_simp [Real.pi_ne_zero]
      ring
    have hcont : Continuous (fun x ↦ 4 * Real.sphericalBesselJ 1 x) :=
      continuous_const.mul (Real.continuous_sphericalBesselJ 1)
    have ht := (hcont.tendsto Real.pi).mono_left (nhdsWithin_le_nhds (s := Set.Iio Real.pi))
    simpa [hval] using ht
  have hlin_x : Tendsto (fun x ↦ 2 * (Real.pi - x)) (𝓝[<] Real.pi) (nhds 0) := by
    have hcont_lin : Continuous (fun x ↦ 2 * (Real.pi - x)) := by fun_prop
    have ht := (hcont_lin.tendsto Real.pi).mono_left
      (nhdsWithin_le_nhds (s := Set.Iio Real.pi))
    simpa using ht
  have hprod_x : Tendsto (fun x ↦ (Real.pi - x) * lameRatioFromWavenumber x)
      (𝓝[<] Real.pi) (nhds (4 / Real.pi)) := by
    have hmain : Tendsto (fun x ↦ 4 * Real.sphericalBesselJ 1 x * ((Real.pi - x) / Real.sin x) -
        2 * (Real.pi - x)) (𝓝[<] Real.pi) (nhds (4 / Real.pi * 1 - 0)) :=
      (hj1_x.mul hquo_x).sub hlin_x
    rw [mul_one, sub_zero] at hmain
    refine hmain.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x _
    rw [lameRatioFromWavenumber_apply]
    ring
  have hfa_within : Tendsto fundamentalAngle Filter.atTop (𝓝[<] Real.pi) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ tendsto_fundamentalAngle_pi ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
    exact (fundamentalAngle_spec hr).1.2
  have hcomp := hprod_x.comp hfa_within
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with r hr
  dsimp only [Function.comp_def]
  rw [(fundamentalAngle_spec hr).2]

/-- Asymptotic Big-O expansion for the fundamental angle: `fundamentalAngle r - π = O(1 / r)`
as `r = λ / G → +∞`. -/
theorem fundamentalAngle_sub_pi_isBigO :
    (fun r ↦ fundamentalAngle r - Real.pi) =O[Filter.atTop] (fun r ↦ 1 / r) := by
  have hlim := tendsto_pi_sub_fundamentalAngle_mul
  have hball : ∀ᶠ r in Filter.atTop,
      ‖(Real.pi - fundamentalAngle r) * r‖ ≤ 4 / Real.pi + 1 := by
    have hmem := hlim.eventually (Metric.ball_mem_nhds (4 / Real.pi) one_pos)
    filter_upwards [hmem] with r hr
    rw [Real.dist_eq] at hr
    have h0 : 0 < 4 / Real.pi := div_pos (by norm_num) Real.pi_pos
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [abs_lt.mp hr]
  refine Asymptotics.IsBigO.of_bound (4 / Real.pi + 1) ?_
  filter_upwards [hball, eventually_ge_atTop (1 : ℝ)] with r hr_bd hr1
  have hr0 : r ≠ 0 := (by linarith : (0 : ℝ) < r).ne'
  have hmul_eq : ‖fundamentalAngle r - Real.pi‖ =
      ‖(Real.pi - fundamentalAngle r) * r‖ * ‖1 / r‖ := by
    rw [← norm_mul]
    have heq : (Real.pi - fundamentalAngle r) * r * (1 / r) = -(fundamentalAngle r - Real.pi) := by
      field_simp [hr0]
      ring
    rw [heq, norm_neg]
  rw [hmul_eq]
  exact mul_le_mul_of_nonneg_right hr_bd (norm_nonneg _)

/-- High-stiffness asymptotic expansion for the fundamental wavenumber:
`k = π / a + O(1 / (λ / G))` as `λ / G → +∞`. -/
theorem fundamentalWavenumber_isBigO {a : ℝ} :
    (fun r ↦ fundamentalWavenumber a r - Real.pi / a) =O[Filter.atTop] (fun r ↦ 1 / r) := by
  have heq : (fun r ↦ fundamentalWavenumber a r - Real.pi / a) =
      fun r ↦ a⁻¹ * (fundamentalAngle r - Real.pi) := by
    ext r
    rw [fundamentalWavenumber_apply]
    ring
  rw [heq]
  exact fundamentalAngle_sub_pi_isBigO.const_mul_left a⁻¹

end Papers.arxiv_2604_21448
