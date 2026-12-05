module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramón Guevara, Marco Zenari, Giorgio
   Nicoletti, Elisa Marini, Samir Suweis, Sandro Azaele, Marco Formentin, "Pulse
   desynchronization of neural populations by targeting the centroid of the limit cycle in phase
   space", arXiv:2603.12878 (v1), https://arxiv.org/abs/2603.12878v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import TauCeti.Analysis.Convex.Caratheodory

/-!
# Limit-Cycle Geometric Centroid and Time Average

Formalization under standard Lean axioms of the phase-space geometric centroid, enclosed area,
area centroid, and finite- and infinite-horizon time averages of planar limit cycles from
`arXiv:2603.12878v1` (`main_2026_03_05.tex`, Section 3.1).

## Main declarations

* `curveLength`, `wireCentroid`, `signedArea`, `areaCentroid`, `timeAverage`: geometric and
  dynamical averages of planar phase-space curves on `[0, T]`, together with unfolding equations
  (`*_def`), coordinate formulas (`wireCentroid_apply`, `timeAverage_apply`,
  `areaCentroid_apply`), and unit-circle evaluations (`signedArea_unitCircle`,
  `areaCentroid_unitCircle`).
* `tendsto_cesaro_timeAverage_of_periodic`: Cesàro convergence of `t⁻¹ • ∫ s in 0..t, γ s` as
  `t → +∞` to the one-period time average for any continuous `T`-periodic normed-space trajectory.
* `curveLength_comp_reparam`, `wireCentroid_comp_reparam`, `curveLength_comp_reparam_rev`,
  `wireCentroid_comp_reparam_rev`: invariance of arc length and geometric wire centroid under
  orientation-preserving and orientation-reversing `C¹` reparametrizations.
* `wireCentroid_eq_timeAverage_of_const_speed`: coincidence of the wire centroid and time average
  for constant-speed trajectories.
* `wireCentroid_sub_timeAverage_eq`: speed--position covariance identity quantifying the discrepancy
  between wire centroid and time average.
* `exists_periodic_curve_wireCentroid_ne_timeAverage`: explicit smooth `2π`-periodic planar closed
  curve whose geometric centroid is the origin while its time average has strictly positive first
  coordinate.
* `wireCentroid_mem_convexHull`, `wireCentroid_add_const`, `norm_wireCentroid_sub_le`,
  `norm_wireCentroid_sub_le_diam`: convex-hull enclosure, rigid-translation equivariance, and
  quantitative `C¹` perturbation bounds for the geometric centroid.

## Source correspondence

* `main_2026_03_05.tex` (`arXiv:2603.12878v1`), Section 3.1
  ("Pulse control on the basis of the centroid of the limit cycle in phase space"): all
  definitions and theorems above.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped Topology Interval

noncomputable section

namespace Papers.arxiv_2603_12878

/-! ### Definitions and Coordinate API -/

/-- Arc length of a planar curve `γ` over `[0, T]`. -/
def curveLength (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..T, ‖deriv γ s‖

/-- Geometric wire centroid (arc-length center of mass) of a planar curve `γ` over `[0, T]`. -/
def wireCentroid (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (curveLength γ T)⁻¹ • ∫ s in (0 : ℝ)..T, ‖deriv γ s‖ • γ s

/-- Signed enclosed area of a closed planar curve `γ` over `[0, T]` via Green's formula. -/
def signedArea (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T : ℝ) : ℝ :=
  (2 : ℝ)⁻¹ * ∫ s in (0 : ℝ)..T,
    (γ s 0 * deriv (fun t ↦ γ t 1) s - γ s 1 * deriv (fun t ↦ γ t 0) s)

/-- Planar area centroid of the region enclosed by `γ` over `[0, T]`. -/
def areaCentroid (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[((2 : ℝ)⁻¹ * ∫ s in (0 : ℝ)..T, (γ s 0) ^ 2 * deriv (fun t ↦ γ t 1) s) /
      signedArea γ T,
    (-(2 : ℝ)⁻¹ * ∫ s in (0 : ℝ)..T, (γ s 1) ^ 2 * deriv (fun t ↦ γ t 0) s) /
      signedArea γ T]

/-- Time average of a planar trajectory `γ` over `[0, T]`. -/
def timeAverage (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  T⁻¹ • ∫ s in (0 : ℝ)..T, γ s

/-- Unfolding equation for `curveLength`. -/
theorem curveLength_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T : ℝ) :
    curveLength γ T = ∫ s in (0 : ℝ)..T, ‖deriv γ s‖ := rfl

/-- Unfolding equation for `wireCentroid`. -/
theorem wireCentroid_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T : ℝ) :
    wireCentroid γ T = (curveLength γ T)⁻¹ • ∫ s in (0 : ℝ)..T, ‖deriv γ s‖ • γ s := rfl

/-- Unfolding equation for `signedArea`. -/
theorem signedArea_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T : ℝ) :
    signedArea γ T = (2 : ℝ)⁻¹ * ∫ s in (0 : ℝ)..T,
      (γ s 0 * deriv (fun t ↦ γ t 1) s - γ s 1 * deriv (fun t ↦ γ t 0) s) := rfl

/-- Unfolding equation for `areaCentroid`. -/
theorem areaCentroid_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T : ℝ) :
    areaCentroid γ T =
      !₂[((2 : ℝ)⁻¹ * ∫ s in (0 : ℝ)..T, (γ s 0) ^ 2 * deriv (fun t ↦ γ t 1) s) /
          signedArea γ T,
        (-(2 : ℝ)⁻¹ * ∫ s in (0 : ℝ)..T, (γ s 1) ^ 2 * deriv (fun t ↦ γ t 0) s) /
          signedArea γ T] := rfl

/-- Unfolding equation for `timeAverage`. -/
theorem timeAverage_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T : ℝ) :
    timeAverage γ T = T⁻¹ • ∫ s in (0 : ℝ)..T, γ s := rfl

/-- Coordinate projection of `wireCentroid`. -/
@[simp]
theorem wireCentroid_apply {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hγ : IntervalIntegrable (fun s ↦ ‖deriv γ s‖ • γ s) volume 0 T) (i : Fin 2) :
    wireCentroid γ T i = (curveLength γ T)⁻¹ * ∫ s in (0 : ℝ)..T, ‖deriv γ s‖ * γ s i := by
  rw [wireCentroid, PiLp.smul_apply, smul_eq_mul]
  exact congrArg ((curveLength γ T)⁻¹ * ·)
    (ContinuousLinearMap.intervalIntegral_comp_comm (EuclideanSpace.proj i) hγ).symm

/-- Coordinate projection of `timeAverage`. -/
@[simp]
theorem timeAverage_apply {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hγ : IntervalIntegrable γ volume 0 T) (i : Fin 2) :
    timeAverage γ T i = T⁻¹ * ∫ s in (0 : ℝ)..T, γ s i := by
  rw [timeAverage, PiLp.smul_apply, smul_eq_mul]
  exact congrArg (T⁻¹ * ·)
    (ContinuousLinearMap.intervalIntegral_comp_comm (EuclideanSpace.proj i) hγ).symm

/-- Coordinate projection of `areaCentroid`. -/
@[simp]
theorem areaCentroid_apply (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T : ℝ) (i : Fin 2) :
    areaCentroid γ T i = ![
      ((2 : ℝ)⁻¹ * ∫ s in (0 : ℝ)..T, (γ s 0) ^ 2 * deriv (fun t ↦ γ t 1) s) /
        signedArea γ T,
      (-(2 : ℝ)⁻¹ * ∫ s in (0 : ℝ)..T, (γ s 1) ^ 2 * deriv (fun t ↦ γ t 0) s) /
        signedArea γ T] i := rfl

/-- First coordinate of `areaCentroid`. -/
theorem areaCentroid_apply_zero (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T : ℝ) :
    areaCentroid γ T 0 =
      ((2 : ℝ)⁻¹ * ∫ s in (0 : ℝ)..T, (γ s 0) ^ 2 * deriv (fun t ↦ γ t 1) s) /
        signedArea γ T := rfl

/-- Second coordinate of `areaCentroid`. -/
theorem areaCentroid_apply_one (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (T : ℝ) :
    areaCentroid γ T 1 =
      (-(2 : ℝ)⁻¹ * ∫ s in (0 : ℝ)..T, (γ s 1) ^ 2 * deriv (fun t ↦ γ t 0) s) /
        signedArea γ T := rfl

/-- The counterclockwise unit circle encloses signed area `π`. -/
theorem signedArea_unitCircle :
    signedArea (fun u : ℝ ↦ !₂[Real.cos u, Real.sin u]) (2 * Real.pi) = Real.pi := by
  rw [signedArea]
  have h_integrand :
      (fun s : ℝ ↦
        (!₂[Real.cos s, Real.sin s] : EuclideanSpace ℝ (Fin 2)) 0 *
          deriv (fun t ↦ (!₂[Real.cos t, Real.sin t] : EuclideanSpace ℝ (Fin 2)) 1) s -
        (!₂[Real.cos s, Real.sin s] : EuclideanSpace ℝ (Fin 2)) 1 *
          deriv (fun t ↦ (!₂[Real.cos t, Real.sin t] : EuclideanSpace ℝ (Fin 2)) 0) s) =
      fun _ ↦ (1 : ℝ) := by
    ext s
    have h1 : deriv (fun t : ℝ ↦ (!₂[Real.cos t, Real.sin t] : EuclideanSpace ℝ (Fin 2)) 1) s =
        Real.cos s := (Real.hasDerivAt_sin s).deriv
    have h0 : deriv (fun t : ℝ ↦ (!₂[Real.cos t, Real.sin t] : EuclideanSpace ℝ (Fin 2)) 0) s =
        -Real.sin s := (Real.hasDerivAt_cos s).deriv
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 h0 ⊢
    rw [h1, h0]
    linear_combination Real.sin_sq_add_cos_sq s
  rw [h_integrand, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  ring

/-- The area centroid of the unit disk bounded by the unit circle is the origin. -/
theorem areaCentroid_unitCircle :
    areaCentroid (fun u : ℝ ↦ !₂[Real.cos u, Real.sin u]) (2 * Real.pi) = 0 := by
  have h_cos3 : ∫ s in (0 : ℝ)..(2 * Real.pi), Real.cos s ^ 3 = 0 := by
    have hc : Continuous (fun s : ℝ ↦ Real.cos s ^ 3) := by fun_prop
    rw [two_mul Real.pi, ← intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable 0 Real.pi)
      (hc.intervalIntegrable Real.pi (Real.pi + Real.pi))]
    have h_shift : ∫ s in Real.pi..(Real.pi + Real.pi), Real.cos s ^ 3 =
        ∫ s in (0 : ℝ)..Real.pi, Real.cos (s + Real.pi) ^ 3 := by
      convert (intervalIntegral.integral_comp_add_right (fun s ↦ Real.cos s ^ 3) Real.pi).symm
        using 2; ring
    have h_odd : (fun s : ℝ ↦ Real.cos (s + Real.pi) ^ 3) = fun s ↦ -(Real.cos s ^ 3) := by
      ext s
      rw [Real.cos_add_pi]
      ring
    rw [h_shift, h_odd, intervalIntegral.integral_neg, add_neg_cancel]
  have h_sin3 : ∫ s in (0 : ℝ)..(2 * Real.pi), Real.sin s ^ 3 = 0 := by
    have hs : Continuous (fun s : ℝ ↦ Real.sin s ^ 3) := by fun_prop
    rw [two_mul Real.pi, ← intervalIntegral.integral_add_adjacent_intervals
      (hs.intervalIntegrable 0 Real.pi)
      (hs.intervalIntegrable Real.pi (Real.pi + Real.pi))]
    have h_shift : ∫ s in Real.pi..(Real.pi + Real.pi), Real.sin s ^ 3 =
        ∫ s in (0 : ℝ)..Real.pi, Real.sin (s + Real.pi) ^ 3 := by
      convert (intervalIntegral.integral_comp_add_right (fun s ↦ Real.sin s ^ 3) Real.pi).symm
        using 2; ring
    have h_odd : (fun s : ℝ ↦ Real.sin (s + Real.pi) ^ 3) = fun s ↦ -(Real.sin s ^ 3) := by
      ext s
      rw [Real.sin_add_pi]
      ring
    rw [h_shift, h_odd, intervalIntegral.integral_neg, add_neg_cancel]
  ext i
  fin_cases i
  · change ((2 : ℝ)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi),
      (!₂[Real.cos s, Real.sin s] : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 *
        deriv (fun t ↦ (!₂[Real.cos t, Real.sin t] : EuclideanSpace ℝ (Fin 2)) 1) s) /
      signedArea (fun u : ℝ ↦ !₂[Real.cos u, Real.sin u]) (2 * Real.pi) = 0
    have h_eq :
        (fun s : ℝ ↦
          (!₂[Real.cos s, Real.sin s] : EuclideanSpace ℝ (Fin 2)) 0 ^ 2 *
            deriv (fun t ↦ (!₂[Real.cos t, Real.sin t] : EuclideanSpace ℝ (Fin 2)) 1) s) =
          fun s ↦ Real.cos s ^ 3 := by
      ext s
      have h1 : deriv (fun t : ℝ ↦ (!₂[Real.cos t, Real.sin t] : EuclideanSpace ℝ (Fin 2)) 1) s =
          Real.cos s := (Real.hasDerivAt_sin s).deriv
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h1 ⊢
      rw [h1]
      ring
    rw [h_eq, h_cos3, mul_zero, zero_div]
  · change (-(2 : ℝ)⁻¹ * ∫ s in (0 : ℝ)..(2 * Real.pi),
      (!₂[Real.cos s, Real.sin s] : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 *
        deriv (fun t ↦ (!₂[Real.cos t, Real.sin t] : EuclideanSpace ℝ (Fin 2)) 0) s) /
      signedArea (fun u : ℝ ↦ !₂[Real.cos u, Real.sin u]) (2 * Real.pi) = 0
    have h_eq :
        (fun s : ℝ ↦
          (!₂[Real.cos s, Real.sin s] : EuclideanSpace ℝ (Fin 2)) 1 ^ 2 *
            deriv (fun t ↦ (!₂[Real.cos t, Real.sin t] : EuclideanSpace ℝ (Fin 2)) 0) s) =
          fun s ↦ -(Real.sin s ^ 3) := by
      ext s
      have h0 : deriv (fun t : ℝ ↦ (!₂[Real.cos t, Real.sin t] : EuclideanSpace ℝ (Fin 2)) 0) s =
          -Real.sin s := (Real.hasDerivAt_cos s).deriv
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h0 ⊢
      rw [h0]
      ring
    rw [h_eq, intervalIntegral.integral_neg, h_sin3, neg_zero, mul_zero, zero_div]

/-! ### Cesàro Limit of Periodic Trajectories -/

/-- For any continuous `T`-periodic trajectory in a normed space (`0 < T`), the finite-time
Cesàro average `t⁻¹ • ∫ s in 0..t, γ s` converges as `t → +∞` to the one-period time average
`T⁻¹ • ∫ s in 0..T, γ s`. -/
theorem tendsto_cesaro_timeAverage_of_periodic {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {T : ℝ} (hT : 0 < T) (hγ_cont : Continuous γ)
    (hγ_per : Function.Periodic γ T) :
    Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • ∫ s in (0 : ℝ)..t, γ s)
      Filter.atTop (nhds (T⁻¹ • ∫ s in (0 : ℝ)..T, γ s)) := by
  set M : E := ∫ s in (0 : ℝ)..T, γ s
  set μ : E := T⁻¹ • M
  have hγ_int : ∀ a b : ℝ, IntervalIntegrable γ volume a b :=
    fun a b ↦ hγ_cont.intervalIntegrable a b
  obtain ⟨s₀, _, hs₀⟩ := isCompact_Icc.exists_isMaxOn ⟨(0 : ℝ), left_mem_Icc.mpr hT.le⟩
    hγ_cont.norm.continuousOn
  set C : ℝ := ‖γ s₀‖
  have hC_nonneg : 0 ≤ C := norm_nonneg _
  have h_bound : ∀ s : ℝ, ‖γ s‖ ≤ C := by
    intro s
    have h_mem : Int.fract (s / T) * T ∈ Set.Icc 0 T :=
      Ico_subset_Icc_self (Int.fract_div_mul_self_mem_Ico T s hT)
    have h_eq : γ s = γ (Int.fract (s / T) * T) := by
      conv_lhs => rw [← Int.fract_div_mul_self_add_zsmul_eq T s hT.ne']
      exact (hγ_per.zsmul ⌊s / T⌋) (Int.fract (s / T) * T)
    rw [h_eq]
    exact hs₀ h_mem
  have hM_eq : M = T • μ := (smul_inv_smul₀ hT.ne' M).symm
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun t ↦ norm_nonneg _) ?_
    (by simpa only [mul_zero] using
      (tendsto_const_nhds.mul tendsto_inv_atTop_zero :
        Tendsto (fun t : ℝ ↦ (C * T + T * ‖μ‖) * t⁻¹) atTop (nhds ((C * T + T * ‖μ‖) * 0))))
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  set r : ℝ := Int.fract (t / T) * T
  have hr_mem : r ∈ Set.Ico 0 T := Int.fract_div_mul_self_mem_Ico T t hT
  have ht_decomp : r + ⌊t / T⌋ • T = t := Int.fract_div_mul_self_add_zsmul_eq T t hT.ne'
  have h_int_split : ∫ s in (0 : ℝ)..t, γ s = (∫ s in (0 : ℝ)..r, γ s) + ⌊t / T⌋ • M := by
    conv_lhs => rw [← ht_decomp]
    rw [← intervalIntegral.integral_add_adjacent_intervals (hγ_int 0 r) (hγ_int r _),
      hγ_per.intervalIntegral_add_zsmul_eq ⌊t / T⌋ r hγ_int,
      hγ_per.intervalIntegral_add_eq r 0, zero_add]
  have hzsmul_eq : ⌊t / T⌋ • M = t • μ - r • μ := by
    rw [hM_eq, ← Int.cast_smul_eq_zsmul ℝ ⌊t / T⌋ (T • μ), smul_smul]
    have h_cast : (⌊t / T⌋ : ℝ) * T = t - r := by
      have h1 : r + (⌊t / T⌋ : ℝ) * T = t := by
        simpa [← Int.cast_smul_eq_zsmul ℝ ⌊t / T⌋ T] using ht_decomp
      linarith
    rw [h_cast, sub_smul]
  have h_diff : t⁻¹ • (∫ s in (0 : ℝ)..t, γ s) - μ =
      t⁻¹ • (∫ s in (0 : ℝ)..r, γ s) - (t⁻¹ * r) • μ := by
    rw [h_int_split, hzsmul_eq, smul_add, smul_sub, smul_smul, inv_mul_cancel₀ ht.ne', one_smul,
      smul_smul]
    abel
  have h_rem_norm : ‖∫ s in (0 : ℝ)..r, γ s‖ ≤ C * T := by
    calc
      ‖∫ s in (0 : ℝ)..r, γ s‖ ≤ C * |r - 0| :=
        intervalIntegral.norm_integral_le_of_norm_le_const fun s _ ↦ h_bound s
      _ = C * r := by rw [sub_zero, abs_of_nonneg hr_mem.1]
      _ ≤ C * T := mul_le_mul_of_nonneg_left hr_mem.2.le hC_nonneg
  have h_err_norm : ‖(t⁻¹ * r) • μ‖ ≤ T * ‖μ‖ * t⁻¹ := by
    rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr ht.le) hr_mem.1)]
    calc
      t⁻¹ * r * ‖μ‖ = r * ‖μ‖ * t⁻¹ := by ring
      _ ≤ T * ‖μ‖ * t⁻¹ := by
        gcongr
        exact hr_mem.2.le
  calc
    ‖t⁻¹ • (∫ s in (0 : ℝ)..t, γ s) - μ‖
        = ‖t⁻¹ • (∫ s in (0 : ℝ)..r, γ s) - (t⁻¹ * r) • μ‖ := by rw [h_diff]
    _ ≤ ‖t⁻¹ • (∫ s in (0 : ℝ)..r, γ s)‖ + ‖(t⁻¹ * r) • μ‖ := norm_sub_le _ _
    _ = t⁻¹ * ‖∫ s in (0 : ℝ)..r, γ s‖ + ‖(t⁻¹ * r) • μ‖ := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le)]
    _ ≤ t⁻¹ * (C * T) + T * ‖μ‖ * t⁻¹ := add_le_add
        (mul_le_mul_of_nonneg_left h_rem_norm (inv_nonneg.mpr ht.le)) h_err_norm
    _ = (C * T + T * ‖μ‖) * t⁻¹ := by ring

/-! ### Reparametrization Invariance of the Geometric Centroid -/

private lemma deriv_comp_real {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {φ : ℝ → ℝ} (hγ : Differentiable ℝ γ) (hφ : Differentiable ℝ φ) (s : ℝ) :
    deriv (γ ∘ φ) s = deriv φ s • deriv γ (φ s) :=
  ((hγ (φ s)).hasDerivAt.scomp s (hφ s).hasDerivAt).deriv

/-- Arc length is invariant under orientation-preserving `C¹` reparametrization. -/
theorem curveLength_comp_reparam
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {φ : ℝ → ℝ} {T₁ T₂ : ℝ}
    (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) (hγ : ContDiff ℝ 1 γ) (hφ : ContDiff ℝ 1 φ)
    (hφ0 : φ 0 = 0) (hφT : φ T₁ = T₂)
    (hφ_deriv : ∀ s ∈ Set.Icc 0 T₁, 0 ≤ deriv φ s) :
    curveLength (γ ∘ φ) T₁ = curveLength γ T₂ := by
  have hγ_diff : Differentiable ℝ γ := (contDiff_one_iff_deriv.mp hγ).1
  have hφ_diff : Differentiable ℝ φ := (contDiff_one_iff_deriv.mp hφ).1
  rw [curveLength, intervalIntegral.integral_of_le hT₁, ← integral_Icc_eq_integral_Ioc,
    curveLength, intervalIntegral.integral_of_le hT₂, ← integral_Icc_eq_integral_Ioc]
  have h_integrand :
      Set.EqOn (fun s ↦ ‖deriv (γ ∘ φ) s‖) (fun s ↦ deriv φ s • ‖deriv γ (φ s)‖)
        (Set.Icc 0 T₁) := by
    intro s hs
    dsimp only
    rw [deriv_comp_real hγ_diff hφ_diff s, norm_smul, Real.norm_of_nonneg (hφ_deriv s hs),
      smul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_Icc h_integrand]
  simpa [hφ0, hφT] using integral_Icc_deriv_smul_of_deriv_nonneg (g := fun u ↦ ‖deriv γ u‖)
    hφ.continuous.continuousOn (fun x _ ↦ (hφ_diff x).hasDerivAt)
    (fun x hx ↦ hφ_deriv x (Ioo_subset_Icc_self hx)) hT₁

/-- The geometric wire centroid is invariant under orientation-preserving `C¹`
reparametrization. -/
theorem wireCentroid_comp_reparam
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {φ : ℝ → ℝ} {T₁ T₂ : ℝ}
    (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) (hγ : ContDiff ℝ 1 γ) (hφ : ContDiff ℝ 1 φ)
    (hφ0 : φ 0 = 0) (hφT : φ T₁ = T₂)
    (hφ_deriv : ∀ s ∈ Set.Icc 0 T₁, 0 ≤ deriv φ s) :
    wireCentroid (γ ∘ φ) T₁ = wireCentroid γ T₂ := by
  have hγ_diff : Differentiable ℝ γ := (contDiff_one_iff_deriv.mp hγ).1
  have hφ_diff : Differentiable ℝ φ := (contDiff_one_iff_deriv.mp hφ).1
  rw [wireCentroid, wireCentroid,
    curveLength_comp_reparam hT₁ hT₂ hγ hφ hφ0 hφT hφ_deriv]
  congr 1
  rw [intervalIntegral.integral_of_le hT₁, ← integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hT₂, ← integral_Icc_eq_integral_Ioc]
  have h_integrand :
      Set.EqOn (fun s ↦ ‖deriv (γ ∘ φ) s‖ • (γ ∘ φ) s)
        (fun s ↦ deriv φ s • (‖deriv γ (φ s)‖ • γ (φ s))) (Set.Icc 0 T₁) := by
    intro s hs
    dsimp only [Function.comp_apply]
    rw [deriv_comp_real hγ_diff hφ_diff s, norm_smul, Real.norm_of_nonneg (hφ_deriv s hs),
      smul_smul]
  rw [setIntegral_congr_fun measurableSet_Icc h_integrand]
  simpa [hφ0, hφT] using integral_Icc_deriv_smul_of_deriv_nonneg (g := fun u ↦ ‖deriv γ u‖ • γ u)
    hφ.continuous.continuousOn (fun x _ ↦ (hφ_diff x).hasDerivAt)
    (fun x hx ↦ hφ_deriv x (Ioo_subset_Icc_self hx)) hT₁

/-- Arc length is invariant under orientation-reversing `C¹` reparametrization. -/
theorem curveLength_comp_reparam_rev
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {φ : ℝ → ℝ} {T₁ T₂ : ℝ}
    (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) (hγ : ContDiff ℝ 1 γ) (hφ : ContDiff ℝ 1 φ)
    (hφ0 : φ 0 = T₂) (hφT : φ T₁ = 0)
    (hφ_deriv : ∀ s ∈ Set.Icc 0 T₁, deriv φ s ≤ 0) :
    curveLength (γ ∘ φ) T₁ = curveLength γ T₂ := by
  have hγ_diff : Differentiable ℝ γ := (contDiff_one_iff_deriv.mp hγ).1
  have hφ_diff : Differentiable ℝ φ := (contDiff_one_iff_deriv.mp hφ).1
  rw [curveLength, intervalIntegral.integral_of_le hT₁, ← integral_Icc_eq_integral_Ioc,
    curveLength, intervalIntegral.integral_of_le hT₂, ← integral_Icc_eq_integral_Ioc]
  have h_integrand :
      Set.EqOn (fun s ↦ ‖deriv (γ ∘ φ) s‖) (fun s ↦ -(deriv φ s • ‖deriv γ (φ s)‖))
        (Set.Icc 0 T₁) := by
    intro s hs
    dsimp only
    rw [deriv_comp_real hγ_diff hφ_diff s, norm_smul, Real.norm_of_nonpos (hφ_deriv s hs),
      smul_eq_mul, neg_mul]
  rw [setIntegral_congr_fun measurableSet_Icc h_integrand, integral_neg]
  have h_sub := integral_Icc_deriv_smul_of_deriv_nonpos (g := fun u ↦ ‖deriv γ u‖)
    hφ.continuous.continuousOn (fun x _ ↦ (hφ_diff x).hasDerivAt)
    (fun x hx ↦ hφ_deriv x (Ioo_subset_Icc_self hx)) hT₁
  rw [hφ0, hφT] at h_sub
  rw [h_sub, neg_neg]

/-- The geometric wire centroid is invariant under orientation-reversing `C¹`
reparametrization. -/
theorem wireCentroid_comp_reparam_rev
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {φ : ℝ → ℝ} {T₁ T₂ : ℝ}
    (hT₁ : 0 ≤ T₁) (hT₂ : 0 ≤ T₂) (hγ : ContDiff ℝ 1 γ) (hφ : ContDiff ℝ 1 φ)
    (hφ0 : φ 0 = T₂) (hφT : φ T₁ = 0)
    (hφ_deriv : ∀ s ∈ Set.Icc 0 T₁, deriv φ s ≤ 0) :
    wireCentroid (γ ∘ φ) T₁ = wireCentroid γ T₂ := by
  have hγ_diff : Differentiable ℝ γ := (contDiff_one_iff_deriv.mp hγ).1
  have hφ_diff : Differentiable ℝ φ := (contDiff_one_iff_deriv.mp hφ).1
  rw [wireCentroid, wireCentroid,
    curveLength_comp_reparam_rev hT₁ hT₂ hγ hφ hφ0 hφT hφ_deriv]
  congr 1
  rw [intervalIntegral.integral_of_le hT₁, ← integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le hT₂, ← integral_Icc_eq_integral_Ioc]
  have h_integrand :
      Set.EqOn (fun s ↦ ‖deriv (γ ∘ φ) s‖ • (γ ∘ φ) s)
        (fun s ↦ -(deriv φ s • (‖deriv γ (φ s)‖ • γ (φ s)))) (Set.Icc 0 T₁) := by
    intro s hs
    dsimp only [Function.comp_apply]
    rw [deriv_comp_real hγ_diff hφ_diff s, norm_smul, Real.norm_of_nonpos (hφ_deriv s hs),
      neg_mul, neg_smul, smul_smul]
  rw [setIntegral_congr_fun measurableSet_Icc h_integrand, integral_neg]
  have h_sub := integral_Icc_deriv_smul_of_deriv_nonpos (g := fun u ↦ ‖deriv γ u‖ • γ u)
    hφ.continuous.continuousOn (fun x _ ↦ (hφ_diff x).hasDerivAt)
    (fun x hx ↦ hφ_deriv x (Ioo_subset_Icc_self hx)) hT₁
  rw [hφ0, hφT] at h_sub
  rw [h_sub, neg_neg]

/-! ### Constant-Speed Coincidence and Non-Uniform-Speed Separation -/

/-- Any curve whose derivative norm equals a strictly positive constant `c` on `(0, T)` is
automatically differentiable on `(0, T)`. -/
theorem differentiableOn_of_norm_deriv_eq {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T c : ℝ}
    (hc : 0 < c) (hspeed : ∀ s ∈ Set.Ioo 0 T, ‖deriv γ s‖ = c) :
    DifferentiableOn ℝ γ (Set.Ioo 0 T) := by
  intro s hs
  refine DifferentiableAt.differentiableWithinAt ?_
  by_contra hnd
  have h0 : ‖deriv γ s‖ = 0 := by rw [deriv_zero_of_not_differentiableAt hnd, norm_zero]
  linarith [hspeed s hs]

/-- If a curve on `[0, T]` (`0 < T`) is continuous on `[0, T]` and has constant speed `c > 0`
on `(0, T)` (which automatically implies differentiability on `(0, T)`), then its geometric wire
centroid coincides with its time average. -/
theorem wireCentroid_eq_timeAverage_of_const_speed
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T c : ℝ}
    (hT : 0 < T) (hγ : ContinuousOn γ (Set.Icc 0 T))
    (hc : 0 < c) (hspeed : ∀ s ∈ Set.Ioo 0 T, ‖deriv γ s‖ = c) :
    wireCentroid γ T = timeAverage γ T := by
  have hγ_int : IntervalIntegrable γ volume 0 T := hγ.intervalIntegrable_of_Icc hT.le
  have h_ne_T : ∀ᵐ s ∂volume, s ≠ T :=
    compl_mem_ae_iff.mpr (Real.volume_singleton : volume ({T} : Set ℝ) = 0)
  have h_ae : ∀ᵐ s ∂volume, s ∈ Ι (0 : ℝ) T → ‖deriv γ s‖ = c := by
    filter_upwards [h_ne_T] with s hs hmem
    rw [uIoc_of_le hT.le] at hmem
    exact hspeed s ⟨hmem.1, lt_of_le_of_ne hmem.2 hs⟩
  have h_len : curveLength γ T = T * c := by
    rw [curveLength, intervalIntegral.integral_congr_ae h_ae, intervalIntegral.integral_const,
      sub_zero, smul_eq_mul]
  have h_smul_ae : (fun s ↦ c • γ s) =ᵐ[volume.restrict (Ι (0 : ℝ) T)]
      fun s ↦ ‖deriv γ s‖ • γ s := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_uIoc]
    filter_upwards [h_ae] with s hs hmem
    rw [hs hmem]
  have h_smul_int : IntervalIntegrable (fun s ↦ ‖deriv γ s‖ • γ s) volume 0 T :=
    IntervalIntegrable.congr_ae (IntervalIntegrable.smul hγ_int c) h_smul_ae
  ext i
  rw [wireCentroid_apply h_smul_int i, timeAverage_apply hγ_int i, h_len]
  have h_coord_ae : ∀ᵐ s ∂volume, s ∈ Ι (0 : ℝ) T → ‖deriv γ s‖ * γ s i = c * γ s i := by
    filter_upwards [h_ae] with s hs hmem
    rw [hs hmem]
  rw [intervalIntegral.integral_congr_ae h_coord_ae, intervalIntegral.integral_const_mul]
  field_simp [hT.ne', hc.ne']

/-- Speed--position covariance identity: when `curveLength γ T ≠ 0` (`0 < T`), the difference
between the geometric wire centroid and the time average equals the normalized covariance of the
speed fluctuation `‖deriv γ s‖ - curveLength γ T / T` with `γ s - timeAverage γ T`. -/
theorem wireCentroid_sub_timeAverage_eq
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hT : 0 < T) (hγ : ContinuousOn γ (Set.Icc 0 T))
    (hdγ : ContinuousOn (fun s ↦ ‖deriv γ s‖) (Set.Icc 0 T))
    (hL : curveLength γ T ≠ 0) :
    wireCentroid γ T - timeAverage γ T =
      (curveLength γ T)⁻¹ • ∫ s in (0 : ℝ)..T,
        (‖deriv γ s‖ - curveLength γ T / T) • (γ s - timeAverage γ T) := by
  set L : ℝ := curveLength γ T
  set μ : EuclideanSpace ℝ (Fin 2) := timeAverage γ T
  have hγ_int : IntervalIntegrable γ volume 0 T := hγ.intervalIntegrable_of_Icc hT.le
  have hdγ_int : IntervalIntegrable (fun s ↦ ‖deriv γ s‖) volume 0 T :=
    hdγ.intervalIntegrable_of_Icc hT.le
  have h1_int : IntervalIntegrable (fun s ↦ ‖deriv γ s‖ • γ s) volume 0 T :=
    (hdγ.smul hγ).intervalIntegrable_of_Icc hT.le
  have h2_int : IntervalIntegrable (fun s ↦ ‖deriv γ s‖ • μ) volume 0 T :=
    IntervalIntegrable.smul_continuousOn hdγ_int continuousOn_const
  have h3_int : IntervalIntegrable (fun s ↦ (L / T) • γ s) volume 0 T :=
    IntervalIntegrable.smul hγ_int (L / T)
  have h4_int : IntervalIntegrable (fun _ : ℝ ↦ (L / T) • μ) volume 0 T :=
    intervalIntegrable_const
  have h_expand :
      (fun s ↦ (‖deriv γ s‖ - L / T) • (γ s - μ)) =
        fun s ↦ (‖deriv γ s‖ • γ s - ‖deriv γ s‖ • μ) - ((L / T) • γ s - (L / T) • μ) := by
    ext s i
    simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  have h_int2 : ∫ s in (0 : ℝ)..T, ‖deriv γ s‖ • μ = L • μ := by
    rw [intervalIntegral.integral_smul_const]
    rfl
  have h_int3 : ∫ s in (0 : ℝ)..T, (L / T) • γ s = L • μ := by
    rw [intervalIntegral.integral_smul]
    have h_avg : ∫ s in (0 : ℝ)..T, γ s = T • μ := (smul_inv_smul₀ hT.ne' _).symm
    rw [h_avg, smul_smul, div_mul_cancel₀ L hT.ne']
  have h_int4 : ∫ _ in (0 : ℝ)..T, (L / T) • μ = L • μ := by
    rw [intervalIntegral.integral_const, sub_zero, smul_smul, mul_div_cancel₀ L hT.ne']
  have h_cov :
      ∫ s in (0 : ℝ)..T, (‖deriv γ s‖ - L / T) • (γ s - μ) =
        (∫ s in (0 : ℝ)..T, ‖deriv γ s‖ • γ s) - L • μ := by
    rw [h_expand, intervalIntegral.integral_sub (h1_int.sub h2_int) (h3_int.sub h4_int),
      intervalIntegral.integral_sub h1_int h2_int, intervalIntegral.integral_sub h3_int h4_int,
      h_int2, h_int3, h_int4, sub_self, sub_zero]
  rw [h_cov, smul_sub, inv_smul_smul₀ hL]
  rfl

private def nonUniformCircle (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[Real.cos (t - 1 / 2 * Real.sin t), Real.sin (t - 1 / 2 * Real.sin t)]

private lemma nonUniformCircle_periodic : Function.Periodic nonUniformCircle (2 * Real.pi) := by
  intro t
  have h_arg : t + 2 * Real.pi - 1 / 2 * Real.sin (t + 2 * Real.pi) =
      (t - 1 / 2 * Real.sin t) + 2 * Real.pi := by
    rw [Real.sin_add_two_pi]
    ring
  simp only [nonUniformCircle]
  rw [h_arg, Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma nonUniformCircle_contDiff : ContDiff ℝ 1 nonUniformCircle := by
  have h_eq : nonUniformCircle =
      (EuclideanSpace.equiv (Fin 2) ℝ).symm ∘
        fun t ↦ ![Real.cos (t - 1 / 2 * Real.sin t), Real.sin (t - 1 / 2 * Real.sin t)] :=
    rfl
  rw [h_eq]
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.contDiff.comp
    (contDiff_pi.mpr fun i ↦ ?_)
  fin_cases i
  · change ContDiff ℝ 1 (fun t : ℝ ↦ Real.cos (t - 1 / 2 * Real.sin t))
    fun_prop
  · change ContDiff ℝ 1 (fun t : ℝ ↦ Real.sin (t - 1 / 2 * Real.sin t))
    fun_prop

private lemma wireCentroid_unitCircle :
    wireCentroid (fun u : ℝ ↦ !₂[Real.cos u, Real.sin u]) (2 * Real.pi) = 0 := by
  set γ₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun u ↦ !₂[Real.cos u, Real.sin u]
  set e₀ : EuclideanSpace ℝ (Fin 2) := !₂[1, 0]
  set e₁ : EuclideanSpace ℝ (Fin 2) := !₂[0, 1]
  have h_decomp : γ₀ = fun u ↦ Real.cos u • e₀ + Real.sin u • e₁ := by
    ext u i
    fin_cases i <;> simp [γ₀, e₀, e₁]
  have h_deriv : ∀ u : ℝ, deriv γ₀ u = !₂[-Real.sin u, Real.cos u] := by
    intro u
    have hd : HasDerivAt γ₀ ((-Real.sin u) • e₀ + Real.cos u • e₁) u := by
      rw [h_decomp]
      exact ((Real.hasDerivAt_cos u).smul_const e₀).add ((Real.hasDerivAt_sin u).smul_const e₁)
    rw [hd.deriv]
    ext i
    fin_cases i <;> simp [e₀, e₁]
  have h_norm : ∀ u : ℝ, ‖deriv γ₀ u‖ = 1 := by
    intro u
    rw [h_deriv u, EuclideanSpace.norm_eq, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, neg_sq]
    rw [Real.sin_sq_add_cos_sq, Real.sqrt_one]
  have h_int_zero : ∫ u in (0 : ℝ)..(2 * Real.pi), ‖deriv γ₀ u‖ • γ₀ u = 0 := by
    have h_eq : (fun u ↦ ‖deriv γ₀ u‖ • γ₀ u) =
        fun u ↦ Real.cos u • e₀ + Real.sin u • e₁ := by
      ext u i
      rw [h_norm u, one_smul, h_decomp]
    rw [h_eq, intervalIntegral.integral_add
      (IntervalIntegrable.smul_continuousOn
        (Real.continuous_cos.intervalIntegrable 0 (2 * Real.pi)) continuousOn_const)
      (IntervalIntegrable.smul_continuousOn
        (Real.continuous_sin.intervalIntegrable 0 (2 * Real.pi)) continuousOn_const),
      intervalIntegral.integral_smul_const, intervalIntegral.integral_smul_const,
      integral_cos, integral_sin, Real.sin_two_pi, Real.sin_zero, Real.cos_zero,
      Real.cos_two_pi, sub_self, sub_self, zero_smul, zero_smul, add_zero]
  rw [wireCentroid, h_int_zero, smul_zero]

private lemma wireCentroid_nonUniformCircle :
    wireCentroid nonUniformCircle (2 * Real.pi) = 0 := by
  set γ₀ : ℝ → EuclideanSpace ℝ (Fin 2) := fun u ↦ !₂[Real.cos u, Real.sin u]
  set φ : ℝ → ℝ := fun t ↦ t - 1 / 2 * Real.sin t
  have h_comp : nonUniformCircle = γ₀ ∘ φ := rfl
  have hγ₀ : ContDiff ℝ 1 γ₀ := by
    change ContDiff ℝ 1 ((EuclideanSpace.equiv (Fin 2) ℝ).symm ∘
      fun u : ℝ ↦ ![Real.cos u, Real.sin u])
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.toContinuousLinearMap.contDiff.comp
      (contDiff_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact Real.contDiff_cos.of_le le_top
    · exact Real.contDiff_sin.of_le le_top
  have hφ : ContDiff ℝ 1 φ := by
    change ContDiff ℝ 1 (fun t : ℝ ↦ t - 1 / 2 * Real.sin t)
    fun_prop
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφT : φ (2 * Real.pi) = 2 * Real.pi := by simp [φ, Real.sin_two_pi]
  have hφ_deriv : ∀ s ∈ Set.Icc 0 (2 * Real.pi), 0 ≤ deriv φ s := by
    intro s _
    have hd : HasDerivAt φ (1 - (1 / 2 : ℝ) * Real.cos s) s :=
      (hasDerivAt_id s).sub ((Real.hasDerivAt_sin s).const_mul (1 / 2 : ℝ))
    rw [hd.deriv]
    linarith [Real.cos_le_one s]
  rw [h_comp, wireCentroid_comp_reparam Real.two_pi_pos.le Real.two_pi_pos.le hγ₀ hφ hφ0 hφT
    hφ_deriv]
  exact wireCentroid_unitCircle

private lemma timeAverage_nonUniformCircle_zero_pos :
    0 < (timeAverage nonUniformCircle (2 * Real.pi)) 0 := by
  have h_int : IntervalIntegrable nonUniformCircle volume 0 (2 * Real.pi) :=
    nonUniformCircle_contDiff.continuous.intervalIntegrable 0 (2 * Real.pi)
  rw [timeAverage_apply h_int 0]
  refine mul_pos (inv_pos.mpr Real.two_pi_pos) ?_
  set f₁ : ℝ → ℝ := fun t ↦ Real.cos t * Real.cos (1 / 2 * Real.sin t)
  set f₂ : ℝ → ℝ := fun t ↦ Real.sin t * Real.sin (1 / 2 * Real.sin t)
  have hf₁_cont : Continuous f₁ := by fun_prop
  have hf₂_cont : Continuous f₂ := by fun_prop
  have h_decomp :
      (fun t ↦ nonUniformCircle t 0) = fun t ↦ f₁ t + f₂ t := by
    ext t
    simp only [nonUniformCircle, Matrix.cons_val_zero, f₁, f₂]
    exact Real.cos_sub t (1 / 2 * Real.sin t)
  rw [h_decomp, intervalIntegral.integral_add (hf₁_cont.intervalIntegrable 0 (2 * Real.pi))
    (hf₂_cont.intervalIntegrable 0 (2 * Real.pi))]
  have h_int1 : ∫ t in (0 : ℝ)..(2 * Real.pi), f₁ t = 0 := by
    have h2pi : (2 : ℝ) * Real.pi = Real.pi + Real.pi := two_mul Real.pi
    rw [h2pi, ← intervalIntegral.integral_add_adjacent_intervals
      (hf₁_cont.intervalIntegrable 0 Real.pi)
      (hf₁_cont.intervalIntegrable Real.pi (Real.pi + Real.pi))]
    have h_shift : ∫ t in Real.pi..(Real.pi + Real.pi), f₁ t =
        ∫ t in (0 : ℝ)..Real.pi, f₁ (t + Real.pi) := by
      convert (intervalIntegral.integral_comp_add_right f₁ Real.pi).symm using 2; ring
    have h_odd : (fun t ↦ f₁ (t + Real.pi)) = fun t ↦ -f₁ t := by
      ext t
      simp only [f₁, Real.cos_add_pi, Real.sin_add_pi, mul_neg, Real.cos_neg, neg_mul]
    rw [h_shift, h_odd, intervalIntegral.integral_neg, add_neg_cancel]
  have h_int2 : 0 < ∫ t in (0 : ℝ)..(2 * Real.pi), f₂ t := by
    refine intervalIntegral.integral_pos Real.two_pi_pos hf₂_cont.continuousOn ?_ ?_
    · intro t _
      rcases le_total 0 (Real.sin t) with hsin | hsin
      · refine mul_nonneg hsin
          (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by norm_num) hsin) ?_)
        linarith [Real.sin_le_one t, Real.two_le_pi]
      · have h_eq : f₂ t = (-Real.sin t) * Real.sin (1 / 2 * (-Real.sin t)) := by
          simp only [f₂]
          rw [mul_neg, Real.sin_neg, neg_mul_neg]
        rw [h_eq]
        have hsin' : 0 ≤ -Real.sin t := neg_nonneg.mpr hsin
        refine mul_nonneg hsin'
          (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg (by norm_num) hsin') ?_)
        linarith [Real.neg_one_le_sin t, Real.two_le_pi]
    · refine ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, ?_⟩
      simp only [f₂, Real.sin_pi_div_two, mul_one, one_mul]
      exact Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
  linarith

/-- There exists a smooth `2π`-periodic planar closed curve (a non-uniform-speed
reparametrization of the unit circle) whose geometric wire centroid is the origin while its time
average has strictly positive first coordinate and therefore differs from the geometric centroid. -/
theorem exists_periodic_curve_wireCentroid_ne_timeAverage :
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 2),
      Function.Periodic γ (2 * Real.pi) ∧
      ContDiff ℝ 1 γ ∧
      wireCentroid γ (2 * Real.pi) = 0 ∧
      0 < (timeAverage γ (2 * Real.pi)) 0 ∧
      wireCentroid γ (2 * Real.pi) ≠ timeAverage γ (2 * Real.pi) := by
  refine ⟨nonUniformCircle, nonUniformCircle_periodic, nonUniformCircle_contDiff,
    wireCentroid_nonUniformCircle, timeAverage_nonUniformCircle_zero_pos, ?_⟩
  intro h_eq
  have h0 : wireCentroid nonUniformCircle (2 * Real.pi) 0 =
      timeAverage nonUniformCircle (2 * Real.pi) 0 := congrArg (fun v ↦ v 0) h_eq
  rw [wireCentroid_nonUniformCircle, PiLp.zero_apply] at h0
  linarith [timeAverage_nonUniformCircle_zero_pos]

/-! ### Convex-Hull Enclosure, Translation Equivariance, and Perturbation Stability -/

/-- If `0 ≤ T`, `γ` and `‖deriv γ ·‖` are continuous on `[0, T]`, and `0 < curveLength γ T`,
then the geometric wire centroid lies in the convex hull of the curve image `γ '' [0, T]`. -/
theorem wireCentroid_mem_convexHull
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ}
    (hT : 0 ≤ T) (hγ : ContinuousOn γ (Set.Icc 0 T))
    (hdγ : ContinuousOn (fun s ↦ ‖deriv γ s‖) (Set.Icc 0 T))
    (hL : 0 < curveLength γ T) :
    wireCentroid γ T ∈ convexHull ℝ (γ '' Set.Icc 0 T) := by
  by_contra h_not_mem
  have hK_closed : IsClosed (convexHull ℝ (γ '' Set.Icc 0 T)) :=
    (isCompact_Icc.image_of_continuousOn hγ).convexHull.isClosed
  obtain ⟨f, u, hfc, hfu⟩ :=
    geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hK_closed h_not_mem
  have h_int : IntervalIntegrable (fun s ↦ ‖deriv γ s‖ • γ s) volume 0 T :=
    (hdγ.smul hγ).intervalIntegrable_of_Icc hT
  have h_fc_eq : f (wireCentroid γ T) =
      (curveLength γ T)⁻¹ * ∫ s in (0 : ℝ)..T, ‖deriv γ s‖ * f (γ s) := by
    have h_comm := ContinuousLinearMap.intervalIntegral_comp_comm f h_int
    rw [wireCentroid, map_smul, smul_eq_mul, ← h_comm]
    congr 1
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    rw [map_smul, smul_eq_mul]
  have h_mono : ∫ s in (0 : ℝ)..T, ‖deriv γ s‖ * u ≤
      ∫ s in (0 : ℝ)..T, ‖deriv γ s‖ * f (γ s) := by
    refine intervalIntegral.integral_mono_on hT
      ((hdγ.mul continuousOn_const).intervalIntegrable_of_Icc hT)
      ((hdγ.mul (f.continuous.comp_continuousOn hγ)).intervalIntegrable_of_Icc hT) ?_
    intro s hs
    exact mul_le_mul_of_nonneg_left
      (hfu (γ s) (subset_convexHull ℝ _ (mem_image_of_mem γ hs))).le (norm_nonneg _)
  have h_rhs : ∫ s in (0 : ℝ)..T, ‖deriv γ s‖ * u = curveLength γ T * u := by
    rw [intervalIntegral.integral_mul_const]
    rfl
  have h_le : u ≤ f (wireCentroid γ T) := by
    rw [h_fc_eq]
    calc
      u = (curveLength γ T)⁻¹ * (curveLength γ T * u) := by
          rw [← mul_assoc, inv_mul_cancel₀ hL.ne', one_mul]
      _ ≤ (curveLength γ T)⁻¹ * ∫ s in (0 : ℝ)..T, ‖deriv γ s‖ * f (γ s) := by
          gcongr
          exact h_rhs ▸ h_mono
  linarith

/-- Rigid-translation equivariance of the geometric wire centroid: shifting a curve by a constant
vector `v` shifts its wire centroid by `v`. -/
theorem wireCentroid_add_const
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {T : ℝ} (v : EuclideanSpace ℝ (Fin 2))
    (hT : 0 ≤ T) (hγ : ContinuousOn γ (Set.Icc 0 T))
    (hdγ : ContinuousOn (fun s ↦ ‖deriv γ s‖) (Set.Icc 0 T))
    (hL : curveLength γ T ≠ 0) :
    wireCentroid (fun s ↦ γ s + v) T = wireCentroid γ T + v := by
  have h_deriv : (fun s ↦ deriv (fun t ↦ γ t + v) s) = deriv γ := by
    ext s i
    rw [deriv_add_const]
  have h_len : curveLength (fun s ↦ γ s + v) T = curveLength γ T := by
    simp only [curveLength, h_deriv]
  have h1_int : IntervalIntegrable (fun s ↦ ‖deriv γ s‖ • γ s) volume 0 T :=
    (hdγ.smul hγ).intervalIntegrable_of_Icc hT
  have h2_int : IntervalIntegrable (fun s ↦ ‖deriv γ s‖ • v) volume 0 T :=
    (hdγ.smul continuousOn_const).intervalIntegrable_of_Icc hT
  rw [wireCentroid, h_len]
  simp_rw [h_deriv, smul_add]
  rw [intervalIntegral.integral_add h1_int h2_int, intervalIntegral.integral_smul_const]
  change (curveLength γ T)⁻¹ •
      ((∫ s in (0 : ℝ)..T, ‖deriv γ s‖ • γ s) + curveLength γ T • v) =
    wireCentroid γ T + v
  rw [smul_add, inv_smul_smul₀ hL]
  rfl

private lemma abs_curveLength_sub_le
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)} {T M₁ : ℝ}
    (hT : 0 ≤ T) (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂)
    (hM₁ : ∀ s ∈ Set.Icc 0 T, ‖deriv γ₁ s - deriv γ₂ s‖ ≤ M₁) :
    |curveLength γ₁ T - curveLength γ₂ T| ≤ T * M₁ := by
  have hd1_int : IntervalIntegrable (fun s ↦ ‖deriv γ₁ s‖) volume 0 T :=
    hγ₁.continuous_deriv_one.norm.intervalIntegrable 0 T
  have hd2_int : IntervalIntegrable (fun s ↦ ‖deriv γ₂ s‖) volume 0 T :=
    hγ₂.continuous_deriv_one.norm.intervalIntegrable 0 T
  rw [curveLength, curveLength, ← intervalIntegral.integral_sub hd1_int hd2_int]
  calc
    |∫ s in (0 : ℝ)..T, (‖deriv γ₁ s‖ - ‖deriv γ₂ s‖)|
        ≤ ∫ s in (0 : ℝ)..T, |‖deriv γ₁ s‖ - ‖deriv γ₂ s‖| :=
          intervalIntegral.abs_integral_le_integral_abs hT
    _ ≤ ∫ _ in (0 : ℝ)..T, M₁ := by
        refine intervalIntegral.integral_mono_on hT
          (IntervalIntegrable.abs (hd1_int.sub hd2_int)) intervalIntegrable_const ?_
        intro s hs
        exact (abs_norm_sub_norm_le (deriv γ₁ s) (deriv γ₂ s)).trans (hM₁ s hs)
    _ = T * M₁ := by
        rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]

/-- Quantitative `C¹` perturbation bound for `wireCentroid`: when `0 < L₁ ≤ curveLength γ₁ T`,
the displacement `‖wireCentroid γ₁ T - wireCentroid γ₂ T‖` is bounded by the `C⁰` distance on
`[0, T]` plus a multiple of the `C¹` derivative distance on `[0, T]`. -/
theorem norm_wireCentroid_sub_le
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)} {T L₁ : ℝ}
    (hT : 0 ≤ T) (hL₁_pos : 0 < L₁) (hL₁ : L₁ ≤ curveLength γ₁ T)
    (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂) :
    ‖wireCentroid γ₁ T - wireCentroid γ₂ T‖ ≤
      sSup ((fun s ↦ ‖γ₁ s - γ₂ s‖) '' Set.Icc 0 T) +
        2 * (T / L₁) * sSup ((fun s ↦ ‖deriv γ₁ s - deriv γ₂ s‖) '' Set.Icc 0 T) *
          sSup ((fun s ↦ ‖γ₂ s‖) '' Set.Icc 0 T) := by
  set M₀ : ℝ := sSup ((fun s ↦ ‖γ₁ s - γ₂ s‖) '' Set.Icc 0 T)
  set M₁ : ℝ := sSup ((fun s ↦ ‖deriv γ₁ s - deriv γ₂ s‖) '' Set.Icc 0 T)
  set R₂ : ℝ := sSup ((fun s ↦ ‖γ₂ s‖) '' Set.Icc 0 T)
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := left_mem_Icc.mpr hT
  have h_bdd0 : BddAbove ((fun s ↦ ‖γ₁ s - γ₂ s‖) '' Set.Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn
      (hγ₁.continuous.sub hγ₂.continuous).norm.continuousOn).bddAbove
  have h_bdd1 : BddAbove ((fun s ↦ ‖deriv γ₁ s - deriv γ₂ s‖) '' Set.Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn
      (hγ₁.continuous_deriv_one.sub hγ₂.continuous_deriv_one).norm.continuousOn).bddAbove
  have h_bdd2 : BddAbove ((fun s ↦ ‖γ₂ s‖) '' Set.Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn hγ₂.continuous.norm.continuousOn).bddAbove
  have hM₀ : ∀ s ∈ Set.Icc 0 T, ‖γ₁ s - γ₂ s‖ ≤ M₀ :=
    fun s hs ↦ le_csSup h_bdd0 (mem_image_of_mem _ hs)
  have hM₁ : ∀ s ∈ Set.Icc 0 T, ‖deriv γ₁ s - deriv γ₂ s‖ ≤ M₁ :=
    fun s hs ↦ le_csSup h_bdd1 (mem_image_of_mem _ hs)
  have hR₂ : ∀ s ∈ Set.Icc 0 T, ‖γ₂ s‖ ≤ R₂ :=
    fun s hs ↦ le_csSup h_bdd2 (mem_image_of_mem _ hs)
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 h0_mem)
  have hR₂_nn : 0 ≤ R₂ := (norm_nonneg _).trans (hR₂ 0 h0_mem)
  have h_len1_pos : 0 < curveLength γ₁ T := hL₁_pos.trans_le hL₁
  have h_len2_nn : 0 ≤ curveLength γ₂ T :=
    intervalIntegral.integral_nonneg hT fun s _ ↦ norm_nonneg _
  have h_len_diff : |curveLength γ₁ T - curveLength γ₂ T| ≤ T * M₁ :=
    abs_curveLength_sub_le hT hγ₁ hγ₂ hM₁
  have hI1_int : IntervalIntegrable (fun s ↦ ‖deriv γ₁ s‖ • γ₁ s) volume 0 T :=
    (hγ₁.continuous_deriv_one.norm.smul hγ₁.continuous).intervalIntegrable 0 T
  have hI2_int : IntervalIntegrable (fun s ↦ ‖deriv γ₂ s‖ • γ₂ s) volume 0 T :=
    (hγ₂.continuous_deriv_one.norm.smul hγ₂.continuous).intervalIntegrable 0 T
  rcases eq_or_lt_of_le h_len2_nn with hL2_zero | hL2_pos
  · have h_wc2 : wireCentroid γ₂ T = 0 := by
      rw [wireCentroid, ← hL2_zero, inv_zero, zero_smul]
    have h_L1_le : curveLength γ₁ T ≤ T * M₁ := by
      have h1 : curveLength γ₁ T = |curveLength γ₁ T - curveLength γ₂ T| := by
        rw [← hL2_zero, sub_zero, abs_of_pos h_len1_pos]
      exact h1 ▸ h_len_diff
    have h_one_le : 1 ≤ (T / L₁) * M₁ := by
      rw [div_mul_eq_mul_div, one_le_div hL₁_pos]
      exact hL₁.trans h_L1_le
    have hI1_norm : ‖∫ s in (0 : ℝ)..T, ‖deriv γ₁ s‖ • γ₁ s‖ ≤
        curveLength γ₁ T * (M₀ + R₂) := by
      calc
        ‖∫ s in (0 : ℝ)..T, ‖deriv γ₁ s‖ • γ₁ s‖
            ≤ ∫ s in (0 : ℝ)..T, ‖‖deriv γ₁ s‖ • γ₁ s‖ :=
              intervalIntegral.norm_integral_le_integral_norm hT
        _ ≤ ∫ s in (0 : ℝ)..T, ‖deriv γ₁ s‖ * (M₀ + R₂) := by
            refine intervalIntegral.integral_mono_on hT hI1_int.norm
              ((hγ₁.continuous_deriv_one.norm.mul_const (M₀ + R₂)).intervalIntegrable 0 T)
              fun s hs ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
            refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
            calc
              ‖γ₁ s‖ = ‖(γ₁ s - γ₂ s) + γ₂ s‖ := by rw [sub_add_cancel]
              _ ≤ ‖γ₁ s - γ₂ s‖ + ‖γ₂ s‖ := norm_add_le _ _
              _ ≤ M₀ + R₂ := add_le_add (hM₀ s hs) (hR₂ s hs)
        _ = curveLength γ₁ T * (M₀ + R₂) := by
            rw [intervalIntegral.integral_mul_const]
            rfl
    have h_wc1_norm : ‖wireCentroid γ₁ T‖ ≤ M₀ + R₂ := by
      rw [wireCentroid, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h_len1_pos.le)]
      calc
        (curveLength γ₁ T)⁻¹ * ‖∫ s in (0 : ℝ)..T, ‖deriv γ₁ s‖ • γ₁ s‖
            ≤ (curveLength γ₁ T)⁻¹ * (curveLength γ₁ T * (M₀ + R₂)) :=
              mul_le_mul_of_nonneg_left hI1_norm (inv_nonneg.mpr h_len1_pos.le)
        _ = M₀ + R₂ := by rw [← mul_assoc, inv_mul_cancel₀ h_len1_pos.ne', one_mul]
    rw [h_wc2, sub_zero]
    have hR₂_le : R₂ ≤ 2 * (T / L₁) * M₁ * R₂ := by
      calc
        R₂ = 1 * R₂ := (one_mul R₂).symm
        _ ≤ ((T / L₁) * M₁) * R₂ := mul_le_mul_of_nonneg_right h_one_le hR₂_nn
        _ ≤ 2 * ((T / L₁) * M₁ * R₂) :=
            le_mul_of_one_le_left
              (mul_nonneg (mul_nonneg (div_nonneg hT hL₁_pos.le) hM₁_nn) hR₂_nn) (by norm_num)
        _ = 2 * (T / L₁) * M₁ * R₂ := by ring
    linarith
  · set I₁ : EuclideanSpace ℝ (Fin 2) := ∫ s in (0 : ℝ)..T, ‖deriv γ₁ s‖ • γ₁ s
    set I₂ : EuclideanSpace ℝ (Fin 2) := ∫ s in (0 : ℝ)..T, ‖deriv γ₂ s‖ • γ₂ s
    have h_split :
        wireCentroid γ₁ T - wireCentroid γ₂ T =
          (curveLength γ₁ T)⁻¹ • (I₁ - I₂) +
            ((curveLength γ₂ T - curveLength γ₁ T) / curveLength γ₁ T) • wireCentroid γ₂ T := by
      rw [wireCentroid, wireCentroid]
      change (curveLength γ₁ T)⁻¹ • I₁ - (curveLength γ₂ T)⁻¹ • I₂ =
        (curveLength γ₁ T)⁻¹ • (I₁ - I₂) +
          ((curveLength γ₂ T - curveLength γ₁ T) / curveLength γ₁ T) •
            ((curveLength γ₂ T)⁻¹ • I₂)
      rw [smul_sub, smul_smul]
      have h_coeff :
          (curveLength γ₂ T - curveLength γ₁ T) / curveLength γ₁ T * (curveLength γ₂ T)⁻¹ =
            (curveLength γ₁ T)⁻¹ - (curveLength γ₂ T)⁻¹ := by
        field_simp [h_len1_pos.ne', hL2_pos.ne']
      rw [h_coeff, sub_smul]
      abel
    have h_integrand_int :
        IntervalIntegrable
          (fun s ↦ ‖deriv γ₁ s‖ • (γ₁ s - γ₂ s) + (‖deriv γ₁ s‖ - ‖deriv γ₂ s‖) • γ₂ s)
          volume 0 T :=
      ((hγ₁.continuous_deriv_one.norm.smul (hγ₁.continuous.sub hγ₂.continuous)).add
        ((hγ₁.continuous_deriv_one.norm.sub hγ₂.continuous_deriv_one.norm).smul
          hγ₂.continuous)).intervalIntegrable 0 T
    have h_I_diff : ‖I₁ - I₂‖ ≤ curveLength γ₁ T * M₀ + T * M₁ * R₂ := by
      have h_sub_eq : I₁ - I₂ = ∫ s in (0 : ℝ)..T,
          (‖deriv γ₁ s‖ • (γ₁ s - γ₂ s) + (‖deriv γ₁ s‖ - ‖deriv γ₂ s‖) • γ₂ s) := by
        rw [← intervalIntegral.integral_sub hI1_int hI2_int]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [smul_sub, sub_smul]
        abel
      have h_bound_cont : Continuous (fun s ↦ ‖deriv γ₁ s‖ * M₀ + M₁ * R₂) := by fun_prop
      rw [h_sub_eq]
      calc
        ‖∫ s in (0 : ℝ)..T,
            (‖deriv γ₁ s‖ • (γ₁ s - γ₂ s) + (‖deriv γ₁ s‖ - ‖deriv γ₂ s‖) • γ₂ s)‖
            ≤ ∫ s in (0 : ℝ)..T,
                ‖‖deriv γ₁ s‖ • (γ₁ s - γ₂ s) + (‖deriv γ₁ s‖ - ‖deriv γ₂ s‖) • γ₂ s‖ :=
              intervalIntegral.norm_integral_le_integral_norm hT
        _ ≤ ∫ s in (0 : ℝ)..T, (‖deriv γ₁ s‖ * M₀ + M₁ * R₂) := by
            refine intervalIntegral.integral_mono_on hT h_integrand_int.norm
              (h_bound_cont.intervalIntegrable 0 T) fun s hs ↦ ?_
            refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
              exact mul_le_mul_of_nonneg_left (hM₀ s hs) (norm_nonneg _)
            · rw [norm_smul, Real.norm_eq_abs]
              exact mul_le_mul
                ((abs_norm_sub_norm_le (deriv γ₁ s) (deriv γ₂ s)).trans (hM₁ s hs))
                (hR₂ s hs) (norm_nonneg _) hM₁_nn
        _ = curveLength γ₁ T * M₀ + T * M₁ * R₂ := by
            rw [intervalIntegral.integral_add
              ((hγ₁.continuous_deriv_one.norm.mul_const M₀).intervalIntegrable 0 T)
              intervalIntegrable_const,
              intervalIntegral.integral_mul_const, intervalIntegral.integral_const,
              sub_zero, smul_eq_mul]
            change curveLength γ₁ T * M₀ + T * (M₁ * R₂) = _
            ring
    have h_wc2_norm : ‖wireCentroid γ₂ T‖ ≤ R₂ := by
      have hI2_norm : ‖I₂‖ ≤ curveLength γ₂ T * R₂ := by
        calc
          ‖I₂‖ ≤ ∫ s in (0 : ℝ)..T, ‖‖deriv γ₂ s‖ • γ₂ s‖ :=
            intervalIntegral.norm_integral_le_integral_norm hT
          _ ≤ ∫ s in (0 : ℝ)..T, ‖deriv γ₂ s‖ * R₂ := by
            refine intervalIntegral.integral_mono_on hT hI2_int.norm
              ((hγ₂.continuous_deriv_one.norm.mul_const R₂).intervalIntegrable 0 T)
              fun s hs ↦ ?_
            rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
            exact mul_le_mul_of_nonneg_left (hR₂ s hs) (norm_nonneg _)
          _ = curveLength γ₂ T * R₂ := by
            rw [intervalIntegral.integral_mul_const]
            rfl
      rw [wireCentroid, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hL2_pos.le)]
      calc
        (curveLength γ₂ T)⁻¹ * ‖I₂‖
            ≤ (curveLength γ₂ T)⁻¹ * (curveLength γ₂ T * R₂) :=
              mul_le_mul_of_nonneg_left hI2_norm (inv_nonneg.mpr hL2_pos.le)
        _ = R₂ := by rw [← mul_assoc, inv_mul_cancel₀ hL2_pos.ne', one_mul]
    have h_inv_le : (curveLength γ₁ T)⁻¹ ≤ L₁⁻¹ :=
      inv_anti₀ hL₁_pos hL₁
    have h_term1 : ‖(curveLength γ₁ T)⁻¹ • (I₁ - I₂)‖ ≤ M₀ + (T / L₁) * M₁ * R₂ := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h_len1_pos.le)]
      calc
        (curveLength γ₁ T)⁻¹ * ‖I₁ - I₂‖
            ≤ (curveLength γ₁ T)⁻¹ * (curveLength γ₁ T * M₀ + T * M₁ * R₂) :=
              mul_le_mul_of_nonneg_left h_I_diff (inv_nonneg.mpr h_len1_pos.le)
        _ = M₀ + (curveLength γ₁ T)⁻¹ * (T * M₁ * R₂) := by
            rw [mul_add, ← mul_assoc, inv_mul_cancel₀ h_len1_pos.ne', one_mul]
        _ ≤ M₀ + L₁⁻¹ * (T * M₁ * R₂) := by
            gcongr
        _ = M₀ + (T / L₁) * M₁ * R₂ := by ring
    have h_term2 :
        ‖((curveLength γ₂ T - curveLength γ₁ T) / curveLength γ₁ T) • wireCentroid γ₂ T‖ ≤
          (T / L₁) * M₁ * R₂ := by
      rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos h_len1_pos, abs_sub_comm]
      calc
        |curveLength γ₁ T - curveLength γ₂ T| / curveLength γ₁ T * ‖wireCentroid γ₂ T‖
            ≤ (T * M₁) / curveLength γ₁ T * R₂ := by
              gcongr
        _ = (curveLength γ₁ T)⁻¹ * (T * M₁ * R₂) := by ring
        _ ≤ L₁⁻¹ * (T * M₁ * R₂) := by
              gcongr
        _ = (T / L₁) * M₁ * R₂ := by ring
    calc
      ‖wireCentroid γ₁ T - wireCentroid γ₂ T‖
          = ‖(curveLength γ₁ T)⁻¹ • (I₁ - I₂) +
              ((curveLength γ₂ T - curveLength γ₁ T) / curveLength γ₁ T) • wireCentroid γ₂ T‖ := by
            rw [h_split]
      _ ≤ ‖(curveLength γ₁ T)⁻¹ • (I₁ - I₂)‖ +
            ‖((curveLength γ₂ T - curveLength γ₁ T) / curveLength γ₁ T) • wireCentroid γ₂ T‖ :=
          norm_add_le _ _
      _ ≤ (M₀ + (T / L₁) * M₁ * R₂) + (T / L₁) * M₁ * R₂ := add_le_add h_term1 h_term2
      _ = M₀ + 2 * (T / L₁) * M₁ * R₂ := by ring

/-- Translation-invariant quantitative `C¹` perturbation bound for `wireCentroid` in terms of
the curve diameter when both curves have positive arc length. -/
theorem norm_wireCentroid_sub_le_diam
    {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)} {T L₁ : ℝ}
    (hT : 0 ≤ T) (hL₁_pos : 0 < L₁) (hL₁ : L₁ ≤ curveLength γ₁ T)
    (hL₂_pos : 0 < curveLength γ₂ T)
    (hγ₁ : ContDiff ℝ 1 γ₁) (hγ₂ : ContDiff ℝ 1 γ₂) :
    ‖wireCentroid γ₁ T - wireCentroid γ₂ T‖ ≤
      sSup ((fun s ↦ ‖γ₁ s - γ₂ s‖) '' Set.Icc 0 T) +
        (T / L₁) * sSup ((fun s ↦ ‖deriv γ₁ s - deriv γ₂ s‖) '' Set.Icc 0 T) *
          Metric.diam (γ₂ '' Set.Icc 0 T) := by
  set M₀ : ℝ := sSup ((fun s ↦ ‖γ₁ s - γ₂ s‖) '' Set.Icc 0 T)
  set M₁ : ℝ := sSup ((fun s ↦ ‖deriv γ₁ s - deriv γ₂ s‖) '' Set.Icc 0 T)
  set D₂ : ℝ := Metric.diam (γ₂ '' Set.Icc 0 T)
  have h0_mem : (0 : ℝ) ∈ Set.Icc 0 T := left_mem_Icc.mpr hT
  have h_bdd0 : BddAbove ((fun s ↦ ‖γ₁ s - γ₂ s‖) '' Set.Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn
      (hγ₁.continuous.sub hγ₂.continuous).norm.continuousOn).bddAbove
  have h_bdd1 : BddAbove ((fun s ↦ ‖deriv γ₁ s - deriv γ₂ s‖) '' Set.Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn
      (hγ₁.continuous_deriv_one.sub hγ₂.continuous_deriv_one).norm.continuousOn).bddAbove
  have hM₀ : ∀ s ∈ Set.Icc 0 T, ‖γ₁ s - γ₂ s‖ ≤ M₀ :=
    fun s hs ↦ le_csSup h_bdd0 (mem_image_of_mem _ hs)
  have hM₁ : ∀ s ∈ Set.Icc 0 T, ‖deriv γ₁ s - deriv γ₂ s‖ ≤ M₁ :=
    fun s hs ↦ le_csSup h_bdd1 (mem_image_of_mem _ hs)
  have hM₁_nn : 0 ≤ M₁ := (norm_nonneg _).trans (hM₁ 0 h0_mem)
  have h_len1_pos : 0 < curveLength γ₁ T := hL₁_pos.trans_le hL₁
  have h_hull : wireCentroid γ₂ T ∈ convexHull ℝ (γ₂ '' Set.Icc 0 T) :=
    wireCentroid_mem_convexHull hT hγ₂.continuous.continuousOn
      hγ₂.continuous_deriv_one.norm.continuousOn hL₂_pos
  have h_img_bdd : Bornology.IsBounded (γ₂ '' Set.Icc 0 T) :=
    (isCompact_Icc.image_of_continuousOn hγ₂.continuous.continuousOn).isBounded
  have h_diam_bound : ∀ s ∈ Set.Icc 0 T, ‖γ₂ s - wireCentroid γ₂ T‖ ≤ D₂ := by
    intro s hs
    have h_sub : γ₂ '' Set.Icc 0 T ⊆ Metric.closedBall (γ₂ s) D₂ :=
      fun y hy ↦ Metric.dist_le_diam_of_mem h_img_bdd hy (mem_image_of_mem γ₂ hs)
    have h_mem : wireCentroid γ₂ T ∈ Metric.closedBall (γ₂ s) D₂ :=
      convexHull_min h_sub (convex_closedBall (γ₂ s) D₂) h_hull
    simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using h_mem
  have hI1_int : IntervalIntegrable (fun s ↦ ‖deriv γ₁ s‖ • γ₁ s) volume 0 T :=
    (hγ₁.continuous_deriv_one.norm.smul hγ₁.continuous).intervalIntegrable 0 T
  have hI2_int : IntervalIntegrable (fun s ↦ ‖deriv γ₂ s‖ • γ₂ s) volume 0 T :=
    (hγ₂.continuous_deriv_one.norm.smul hγ₂.continuous).intervalIntegrable 0 T
  have h_wc_diff :
      wireCentroid γ₁ T - wireCentroid γ₂ T =
        (curveLength γ₁ T)⁻¹ • ∫ s in (0 : ℝ)..T,
          (‖deriv γ₁ s‖ • (γ₁ s - γ₂ s) +
            (‖deriv γ₁ s‖ - ‖deriv γ₂ s‖) • (γ₂ s - wireCentroid γ₂ T)) := by
    have hI2_eq : ∫ s in (0 : ℝ)..T, ‖deriv γ₂ s‖ • γ₂ s =
        curveLength γ₂ T • wireCentroid γ₂ T :=
      (smul_inv_smul₀ hL₂_pos.ne' _).symm
    have hd1_int : IntervalIntegrable (fun s ↦ ‖deriv γ₁ s‖) volume 0 T :=
      hγ₁.continuous_deriv_one.norm.intervalIntegrable 0 T
    have hd2_int : IntervalIntegrable (fun s ↦ ‖deriv γ₂ s‖) volume 0 T :=
      hγ₂.continuous_deriv_one.norm.intervalIntegrable 0 T
    have h_int_eq :
        ∫ s in (0 : ℝ)..T,
          (‖deriv γ₁ s‖ • (γ₁ s - γ₂ s) +
            (‖deriv γ₁ s‖ - ‖deriv γ₂ s‖) • (γ₂ s - wireCentroid γ₂ T)) =
          (∫ s in (0 : ℝ)..T, ‖deriv γ₁ s‖ • γ₁ s) -
            curveLength γ₁ T • wireCentroid γ₂ T := by
      have h_fn :
          (fun s ↦ ‖deriv γ₁ s‖ • (γ₁ s - γ₂ s) +
            (‖deriv γ₁ s‖ - ‖deriv γ₂ s‖) • (γ₂ s - wireCentroid γ₂ T)) =
            fun s ↦ (‖deriv γ₁ s‖ • γ₁ s - ‖deriv γ₂ s‖ • γ₂ s) -
              (‖deriv γ₁ s‖ - ‖deriv γ₂ s‖) • wireCentroid γ₂ T := by
        ext s i
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
        ring
      rw [h_fn, intervalIntegral.integral_sub (hI1_int.sub hI2_int)
        (IntervalIntegrable.smul_continuousOn (hd1_int.sub hd2_int) continuousOn_const),
        intervalIntegral.integral_sub hI1_int hI2_int,
        intervalIntegral.integral_smul_const, intervalIntegral.integral_sub hd1_int hd2_int,
        hI2_eq, sub_smul]
      change _ - (curveLength γ₁ T • wireCentroid γ₂ T - curveLength γ₂ T • wireCentroid γ₂ T) = _
      abel
    rw [h_int_eq, smul_sub, inv_smul_smul₀ h_len1_pos.ne']
    rfl
  have h_integrand_int :
      IntervalIntegrable
        (fun s ↦ ‖deriv γ₁ s‖ • (γ₁ s - γ₂ s) +
          (‖deriv γ₁ s‖ - ‖deriv γ₂ s‖) • (γ₂ s - wireCentroid γ₂ T))
        volume 0 T :=
    ((hγ₁.continuous_deriv_one.norm.smul
      (hγ₁.continuous.sub hγ₂.continuous)).add
      ((hγ₁.continuous_deriv_one.norm.sub hγ₂.continuous_deriv_one.norm).smul
        (hγ₂.continuous.sub continuous_const))).intervalIntegrable 0 T
  have h_bound_cont : Continuous (fun s ↦ ‖deriv γ₁ s‖ * M₀ + M₁ * D₂) := by fun_prop
  rw [h_wc_diff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr h_len1_pos.le)]
  have h_int_bound :
      ‖∫ s in (0 : ℝ)..T,
          (‖deriv γ₁ s‖ • (γ₁ s - γ₂ s) +
            (‖deriv γ₁ s‖ - ‖deriv γ₂ s‖) • (γ₂ s - wireCentroid γ₂ T))‖ ≤
        curveLength γ₁ T * M₀ + T * M₁ * D₂ := by
    calc
      ‖∫ s in (0 : ℝ)..T,
          (‖deriv γ₁ s‖ • (γ₁ s - γ₂ s) +
            (‖deriv γ₁ s‖ - ‖deriv γ₂ s‖) • (γ₂ s - wireCentroid γ₂ T))‖
          ≤ ∫ s in (0 : ℝ)..T,
              ‖‖deriv γ₁ s‖ • (γ₁ s - γ₂ s) +
                (‖deriv γ₁ s‖ - ‖deriv γ₂ s‖) • (γ₂ s - wireCentroid γ₂ T)‖ :=
            intervalIntegral.norm_integral_le_integral_norm hT
      _ ≤ ∫ s in (0 : ℝ)..T, (‖deriv γ₁ s‖ * M₀ + M₁ * D₂) := by
          refine intervalIntegral.integral_mono_on hT h_integrand_int.norm
            (h_bound_cont.intervalIntegrable 0 T) fun s hs ↦ ?_
          refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
            exact mul_le_mul_of_nonneg_left (hM₀ s hs) (norm_nonneg _)
          · rw [norm_smul, Real.norm_eq_abs]
            exact mul_le_mul
              ((abs_norm_sub_norm_le (deriv γ₁ s) (deriv γ₂ s)).trans (hM₁ s hs))
              (h_diam_bound s hs) (norm_nonneg _) hM₁_nn
      _ = curveLength γ₁ T * M₀ + T * M₁ * D₂ := by
          rw [intervalIntegral.integral_add
            ((hγ₁.continuous_deriv_one.norm.mul_const M₀).intervalIntegrable 0 T)
            intervalIntegrable_const,
            intervalIntegral.integral_mul_const, intervalIntegral.integral_const,
            sub_zero, smul_eq_mul]
          change curveLength γ₁ T * M₀ + T * (M₁ * D₂) = _
          ring
  have h_inv_le : (curveLength γ₁ T)⁻¹ ≤ L₁⁻¹ := inv_anti₀ hL₁_pos hL₁
  calc
    (curveLength γ₁ T)⁻¹ *
        ‖∫ s in (0 : ℝ)..T,
          (‖deriv γ₁ s‖ • (γ₁ s - γ₂ s) +
            (‖deriv γ₁ s‖ - ‖deriv γ₂ s‖) • (γ₂ s - wireCentroid γ₂ T))‖
        ≤ (curveLength γ₁ T)⁻¹ * (curveLength γ₁ T * M₀ + T * M₁ * D₂) :=
          mul_le_mul_of_nonneg_left h_int_bound (inv_nonneg.mpr h_len1_pos.le)
    _ = M₀ + (curveLength γ₁ T)⁻¹ * (T * M₁ * D₂) := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ h_len1_pos.ne', one_mul]
    _ ≤ M₀ + L₁⁻¹ * (T * M₁ * D₂) := by gcongr
    _ = M₀ + (T / L₁) * M₁ * D₂ := by ring

end Papers.arxiv_2603_12878
