/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benedetta Bertoli, Benjamin D. Goddard,
   Grigorios A. Pavliotis, "Critical coupling thresholds for tilted Kuramoto-Vicsek models with
   a confining potential", arXiv:2603.18185 (v1), https://arxiv.org/abs/2603.18185. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2603_18185.HomogeneousBessel
public import Papers.arxiv_2603_18185.HomogeneousReference
public import Papers.arxiv_2603_18185.LinearisedOperator
public import Papers.arxiv_2603_18185.SpatialSelfConsistency
public import TauCeti.Analysis.Sobolev.Circle.Basic
public import TauCeti.Analysis.Sobolev.Circle.Derivative
public import TauCeti.Analysis.Sobolev.Circle.Multiplier
public import TauCeti.Analysis.Sobolev.Circle.OfContinuousMap

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Spatial Dependence Under Confinement (`h ≠ 0`), Mode Decoupling, and Kato Obstruction

Formalization of Section 5 (`sec:spatial`) of Bertoli, Goddard, and Pavliotis
(`arXiv:2603.18185v1`) under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2603.18185».spatialKernelMass`, `spatialKernelHat`, `spatialKernelHat_of_even`,
  `norm_spatialKernelHat_le_mass`, `diskIndicatorKernel`,
  `re_spatialKernelHat_diskIndicatorKernel_lt_mass`,
  `norm_spatialKernelHat_diskIndicatorKernel_lt_mass`: spatial interaction kernel mass `κ₀`,
  spatial Fourier transform `K̂(k)`, reality and cosine representation for even `L¹` kernels,
  uniform `L¹` bound `‖K̂(k)‖ ≤ κ₀`, and strict attenuation `K̂_R(k) = π R² S_R(|k|) < κ₀` and
  `‖K̂_R(k)‖ < κ₀` for `k ≠ 0` on the disk indicator kernel.
* `Papers.«arxiv-2603.18185».spatialLinearisedPDE`, `spatialConfinedOp`,
  `spatialAlignConv_planeWave`, `neg_fderiv_planeWave_posDrift`,
  `spatialLinearisedPDE_planeWave`, `spatialConfinedOp_zero_k`,
  `spatialConfinedOp_zero_h_diskIndicatorKernel`: full spatially nonlocal linearised PDE operator
  (`eq:Lh-spatial`), wavenumber-indexed operator (`eq:Lh-k`), plane-wave decoupling across
  wavenumbers, and exact reductions at `k = 0` and `h = 0`.
* `Papers.«arxiv-2603.18185».inner_transportOp_add_inner_eq_zero`,
  `re_inner_spatialConfinedOp_indep_speed`,
  `coeff_spatialConfinedOp_zero_h_single_neighbors_ne_zero`,
  `not_finset_invariant_spatialConfinedOp`,
  `continuousAt_spatialConfinedOp`,
  `not_finset_invariant_spatialConfinedOp_nhds`,
  `eq_zero_of_finset_supp_eigenvec_spatialConfinedOp`: full skew-adjointness of the
  self-propulsion transport operator on `L²(0, 2π)` and the mode-coupling obstruction preventing
  any finite-dimensional Fourier/Kato reduction at `k ≠ 0, v₀ ≠ 0` (both at `h = 0` and on
  fixed finite mode truncations for `(h, γ)` near `(0, γ₀)`).
* `Papers.«arxiv-2603.18185».nonvacuity_spatialLinearisedPDE_planeWave`,
  `nonvacuity_not_finset_invariant_spatialConfinedOp`,
  `nonvacuity_not_finset_invariant_spatialConfinedOp_nonzero_h`: concrete intended-domain
  non-vacuity witnesses at `(v₀, F, Γ, R, k) = (1, 1, 1, 1, !₂[1, 0])` and `γ₀ = 2`.

## Source correspondence

* `main_draft.tex` (lines 125, 831–856, 868),
  `arXiv:2603.18185v1`.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Real Set Filter TauCeti
open scoped Topology RealInnerProductSpace

namespace Papers.arxiv_2603_18185

local instance instFactTwoPiPosSpatConf : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### Part 1: Spatial kernel Fourier transform and structural attenuation bounds -/

/-- Total spatial mass `κ₀ := ∫_{ℝ²} K(y) dy` of a translation-invariant interaction kernel. -/
def spatialKernelMass (K : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin 2), K y

/-- Definitional unfolding of `spatialKernelMass`. -/
theorem spatialKernelMass_def (K : EuclideanSpace ℝ (Fin 2) → ℝ) :
    spatialKernelMass K = ∫ y : EuclideanSpace ℝ (Fin 2), K y := by
  rfl

/-- Nonnegativity of `spatialKernelMass` for a pointwise nonnegative kernel `K`. -/
theorem spatialKernelMass_nonneg {K : EuclideanSpace ℝ (Fin 2) → ℝ} (hK_nn : 0 ≤ K) :
    0 ≤ spatialKernelMass K :=
  integral_nonneg hK_nn

/-- Spatial Fourier transform `K̂(k) := ∫_{ℝ²} e^{-i ⟪k, y⟫} K(y) dy` governing convolution on
plane waves `e^{i ⟪k, x⟫}`. -/
def spatialKernelHat (K : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ∫ y : EuclideanSpace ℝ (Fin 2), Complex.exp (-Complex.I * (⟪k, y⟫ : ℂ)) * (K y : ℂ)

/-- Definitional unfolding of `spatialKernelHat`. -/
theorem spatialKernelHat_def (K : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) :
    spatialKernelHat K k =
      ∫ y : EuclideanSpace ℝ (Fin 2), Complex.exp (-Complex.I * (⟪k, y⟫ : ℂ)) * (K y : ℂ) := by
  rfl

/-- At zero wavenumber `k = 0`, `spatialKernelHat K 0` equals the total mass `spatialKernelMass K`.
-/
@[simp]
theorem spatialKernelHat_zero (K : EuclideanSpace ℝ (Fin 2) → ℝ) :
    spatialKernelHat K 0 = (spatialKernelMass K : ℂ) := by
  rw [spatialKernelHat_def, spatialKernelMass_def, ← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  simp

private theorem integrable_cexp_mul_kernel {K : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hK_int : Integrable K volume) (c : ℂ) (k : EuclideanSpace ℝ (Fin 2))
    (hc : c = Complex.I ∨ c = -Complex.I) :
    Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (c * (⟪k, y⟫ : ℂ)) * (K y : ℂ)) volume := by
  have hK_c : Integrable (fun y : EuclideanSpace ℝ (Fin 2) ↦ (K y : ℂ)) volume :=
    hK_int.ofReal
  have hexp_cont : Continuous (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (c * (⟪k, y⟫ : ℂ))) := by
    refine Complex.continuous_exp.comp (continuous_const.mul ?_)
    exact Complex.continuous_ofReal.comp ((innerSL ℝ k).continuous)
  refine hK_c.bdd_mul (c := 1) hexp_cont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ le_of_eq ?_)
  rcases hc with rfl | rfl
  · rw [show Complex.I * (⟪k, y⟫ : ℂ) = ((⟪k, y⟫ : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I]
  · rw [show -Complex.I * (⟪k, y⟫ : ℂ) = ((-⟪k, y⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]

/-- For an even integrable spatial kernel `K(-y) = K(y)`, `spatialKernelHat K k` coincides with
the positive-phase Fourier integral and is purely real, equal to `∫_{ℝ²} cos ⟪k, y⟫ K(y) dy`. -/
theorem spatialKernelHat_of_even {K : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hK_even : ∀ y, K (-y) = K y) (hK_int : Integrable K volume)
    (k : EuclideanSpace ℝ (Fin 2)) :
    spatialKernelHat K k =
        (∫ y : EuclideanSpace ℝ (Fin 2), Complex.exp (Complex.I * (⟪k, y⟫ : ℂ)) * (K y : ℂ)) ∧
      spatialKernelHat K k =
        ((∫ y : EuclideanSpace ℝ (Fin 2), Real.cos ⟪k, y⟫ * K y : ℝ) : ℂ) := by
  have hpos : spatialKernelHat K k =
      ∫ y : EuclideanSpace ℝ (Fin 2), Complex.exp (Complex.I * (⟪k, y⟫ : ℂ)) * (K y : ℂ) := by
    rw [spatialKernelHat_def,
      ← MeasureTheory.integral_neg_eq_self
        (fun y : EuclideanSpace ℝ (Fin 2) ↦
          Complex.exp (-Complex.I * (⟪k, y⟫ : ℂ)) * (K y : ℂ)) volume]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
    dsimp only
    rw [inner_neg_right, Complex.ofReal_neg, mul_neg, neg_mul, neg_neg, hK_even y]
  refine ⟨hpos, ?_⟩
  have hint_neg := integrable_cexp_mul_kernel hK_int (-Complex.I) k (Or.inr rfl)
  have hint_pos := integrable_cexp_mul_kernel hK_int Complex.I k (Or.inl rfl)
  have hhalf : spatialKernelHat K k =
      (2⁻¹ : ℂ) * ((∫ y, Complex.exp (-Complex.I * (⟪k, y⟫ : ℂ)) * (K y : ℂ)) +
        ∫ y, Complex.exp (Complex.I * (⟪k, y⟫ : ℂ)) * (K y : ℂ)) := by
    rw [← spatialKernelHat_def, ← hpos]; ring
  rw [hhalf, ← integral_add hint_neg hint_pos, ← integral_const_mul, ← integral_complex_ofReal]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y ↦ ?_)
  have hcos : (2⁻¹ : ℂ) * (Complex.exp (-Complex.I * (⟪k, y⟫ : ℂ)) +
      Complex.exp (Complex.I * (⟪k, y⟫ : ℂ))) = (Real.cos ⟪k, y⟫ : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]
    ring_nf
  calc (2⁻¹ : ℂ) * (Complex.exp (-Complex.I * (⟪k, y⟫ : ℂ)) * (K y : ℂ) +
        Complex.exp (Complex.I * (⟪k, y⟫ : ℂ)) * (K y : ℂ))
      = ((2⁻¹ : ℂ) * (Complex.exp (-Complex.I * (⟪k, y⟫ : ℂ)) +
          Complex.exp (Complex.I * (⟪k, y⟫ : ℂ)))) * (K y : ℂ) := by ring
    _ = (Real.cos ⟪k, y⟫ : ℂ) * (K y : ℂ) := by rw [hcos]
    _ = ((Real.cos ⟪k, y⟫ * K y : ℝ) : ℂ) := by push_cast; rfl

/-- Uniform Fourier bound: for any nonnegative integrable spatial kernel `K ∈ L¹(ℝ²)`,
`‖spatialKernelHat K k‖ ≤ spatialKernelMass K` for all wavenumbers `k ∈ ℝ²`. -/
theorem norm_spatialKernelHat_le_mass {K : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hK_nn : 0 ≤ K) (hK_int : Integrable K volume) (k : EuclideanSpace ℝ (Fin 2)) :
    ‖spatialKernelHat K k‖ ≤ spatialKernelMass K := by
  rw [spatialKernelHat_def, spatialKernelMass_def]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine integral_mono (integrable_cexp_mul_kernel hK_int (-Complex.I) k (Or.inr rfl)).norm
    hK_int (fun y ↦ ?_)
  rw [norm_mul,
    show -Complex.I * (⟪k, y⟫ : ℂ) = ((-⟪k, y⟫ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (hK_nn y)]

/-- Translation-invariant disk indicator kernel `K_R(y) = 𝟙_{|y| ≤ R}` on `ℝ²`. -/
def diskIndicatorKernel (R : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Set.indicator (Metric.closedBall 0 R) 1 y

/-- Definitional unfolding of `diskIndicatorKernel`. -/
theorem diskIndicatorKernel_def (R : ℝ) :
    diskIndicatorKernel R = Set.indicator (Metric.closedBall 0 R) 1 := by
  rfl

/-- Pointwise evaluation of `diskIndicatorKernel R y` as `if ‖y‖ ≤ R then 1 else 0`. -/
@[simp]
theorem diskIndicatorKernel_apply (R : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    diskIndicatorKernel R y = if ‖y‖ ≤ R then 1 else 0 := by
  by_cases hy : ‖y‖ ≤ R <;>
    simp [diskIndicatorKernel, hy, Metric.mem_closedBall, dist_zero_right]

/-- Translation-invariant representation `diskKernel R x x' = diskIndicatorKernel R (x - x')`. -/
@[simp]
theorem diskKernel_eq_diskIndicatorKernel_sub (R : ℝ) (x x' : EuclideanSpace ℝ (Fin 2)) :
    diskKernel R x x' = diskIndicatorKernel R (x - x') := by
  rw [diskKernel_def, diskIndicatorKernel_apply, dist_eq_norm]

/-- Pointwise nonnegativity of `diskIndicatorKernel R`. -/
theorem diskIndicatorKernel_nonneg (R : ℝ) : 0 ≤ diskIndicatorKernel R := fun y ↦ by
  rw [diskIndicatorKernel_apply]; split_ifs <;> norm_num

/-- Evenness `diskIndicatorKernel R (-y) = diskIndicatorKernel R y`. -/
theorem diskIndicatorKernel_even (R : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    diskIndicatorKernel R (-y) = diskIndicatorKernel R y := by
  simp [norm_neg]

/-- Integrability of `diskIndicatorKernel R` with respect to Lebesgue measure on `ℝ²`. -/
theorem integrable_diskIndicatorKernel (R : ℝ) :
    Integrable (diskIndicatorKernel R) volume := by
  have heq : diskIndicatorKernel R = fun y ↦ diskKernel R 0 y := by
    ext y; simp
  rw [heq]
  exact integrable_diskKernel R 0

/-- Total mass `spatialKernelMass (diskIndicatorKernel R) = π R²` for `0 ≤ R`. -/
theorem spatialKernelMass_diskIndicatorKernel {R : ℝ} (hR : 0 ≤ R) :
    spatialKernelMass (diskIndicatorKernel R) = π * R ^ 2 := by
  rw [spatialKernelMass_def, diskIndicatorKernel_def,
    integral_indicator measurableSet_closedBall]
  exact kappa_unnormalised_disk 0 hR

/-- Exact Bessel representation `spatialKernelHat (diskIndicatorKernel R) k = π R² S_R(|k|)` for
`0 < R`. -/
theorem spatialKernelHat_diskIndicatorKernel {R : ℝ} (hR : 0 < R)
    (k : EuclideanSpace ℝ (Fin 2)) :
    spatialKernelHat (diskIndicatorKernel R) k =
      ((π * R ^ 2 * diskBesselFactor R k : ℝ) : ℂ) := by
  rw [(spatialKernelHat_of_even (diskIndicatorKernel_even R)
    (integrable_diskIndicatorKernel R) k).1]
  have hind : (fun y : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (Complex.I * (⟪k, y⟫ : ℂ)) * (diskIndicatorKernel R y : ℂ)) =
      (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R).indicator
        (fun y ↦ Complex.exp (Complex.I * (⟪k, y⟫ : ℂ))) := by
    ext y
    by_cases hy : ‖y‖ ≤ R <;>
      simp [diskIndicatorKernel_apply, hy, Metric.mem_closedBall, dist_zero_right]
  rw [hind, integral_indicator measurableSet_closedBall]
  have hbes := integral_closedBall_cexp_inner hR k
  calc ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
        Complex.exp (Complex.I * (⟪k, y⟫ : ℂ))
      = ((π * R ^ 2 : ℝ) : ℂ) * (((π * R ^ 2 : ℝ)⁻¹ : ℂ) *
          ∫ y in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
            Complex.exp (Complex.I * (⟪k, y⟫ : ℂ))) := by
        rw [← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
          mul_inv_cancel₀ (mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 hR.ne')),
          Complex.ofReal_one, one_mul]
    _ = ((π * R ^ 2 : ℝ) : ℂ) * (diskBesselFactor R k : ℂ) := by rw [hbes]
    _ = ((π * R ^ 2 * diskBesselFactor R k : ℝ) : ℂ) := by push_cast; rfl

/-- Strict lower bound `-1 < S_R(|k|)` for all `k ∈ ℝ²` when `0 < R`. -/
theorem neg_one_lt_diskBesselFactor {R : ℝ} (hR : 0 < R) (k : EuclideanSpace ℝ (Fin 2)) :
    -1 < diskBesselFactor R k := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [diskBesselFactor_of_ne_zero R hk]
    set z : ℝ := ‖k‖ * R
    have hz : 0 < z := mul_pos (norm_pos_iff.mpr hk) hR
    have h1 : (1 : ℝ) = (2 / π) * ∫ t in (-1 : ℝ)..1, √(1 - t ^ 2) := by
      rw [integral_sqrt_one_sub_sq]; field_simp [Real.pi_ne_zero]
    have hi1 : IntervalIntegrable (fun t : ℝ ↦ √(1 - t ^ 2)) volume (-1) 1 :=
      (by fun_prop : Continuous fun t : ℝ ↦ √(1 - t ^ 2)).intervalIntegrable _ _
    have hi2 : IntervalIntegrable (fun t : ℝ ↦ √(1 - t ^ 2) * Real.cos (z * t)) volume (-1) 1 :=
      (by fun_prop : Continuous fun t : ℝ ↦ √(1 - t ^ 2) * Real.cos (z * t)).intervalIntegrable
        _ _
    have hadd : 1 + 2 * Real.besselJ 1 z / z =
        (2 / π) * ∫ t in (-1 : ℝ)..1, √(1 - t ^ 2) * (1 + Real.cos (z * t)) := by
      calc 1 + 2 * Real.besselJ 1 z / z
          = (2 / π) * ((∫ t in (-1 : ℝ)..1, √(1 - t ^ 2)) +
              ∫ t in (-1 : ℝ)..1, √(1 - t ^ 2) * Real.cos (z * t)) := by
            nth_rw 1 [h1, two_mul_besselJ_one_div_eq_integral hz]; ring
        _ = _ := by
            rw [← intervalIntegral.integral_add hi1 hi2]
            congr 1
            exact intervalIntegral.integral_congr fun t _ ↦ by ring
    have hpos : 0 < 1 + 2 * Real.besselJ 1 z / z := by
      rw [hadd]
      refine mul_pos (div_pos two_pos Real.pi_pos) ?_
      exact intervalIntegral.integral_pos (by norm_num)
        ((by fun_prop :
          Continuous fun t : ℝ ↦ √(1 - t ^ 2) * (1 + Real.cos (z * t))).continuousOn)
        (fun t _ ↦ mul_nonneg (Real.sqrt_nonneg _) (by linarith [Real.neg_one_le_cos (z * t)]))
        ⟨0, ⟨by norm_num, by norm_num⟩, by norm_num⟩
    linarith

/-- Strict contraction `|S_R(|k|)| < 1` for all nonzero wavenumbers `k ≠ 0` when `0 < R`. -/
theorem abs_diskBesselFactor_lt_one {R : ℝ} (hR : 0 < R)
    {k : EuclideanSpace ℝ (Fin 2)} (hk : k ≠ 0) :
    |diskBesselFactor R k| < 1 :=
  abs_lt.mpr ⟨neg_one_lt_diskBesselFactor hR k, diskBesselFactor_lt_one R hR hk⟩

/-- Strict real-part attenuation `(spatialKernelHat (diskIndicatorKernel R) k).re < κ₀` for all
nonzero wavenumbers `k ≠ 0` when `0 < R`. -/
theorem re_spatialKernelHat_diskIndicatorKernel_lt_mass {R : ℝ} (hR : 0 < R)
    {k : EuclideanSpace ℝ (Fin 2)} (hk : k ≠ 0) :
    (spatialKernelHat (diskIndicatorKernel R) k).re <
      spatialKernelMass (diskIndicatorKernel R) := by
  rw [spatialKernelHat_diskIndicatorKernel hR k, spatialKernelMass_diskIndicatorKernel hR.le,
    Complex.ofReal_re]
  exact mul_lt_of_lt_one_right (by positivity) (diskBesselFactor_lt_one R hR hk)

/-- Strict norm attenuation `‖spatialKernelHat (diskIndicatorKernel R) k‖ < κ₀` for all nonzero
wavenumbers `k ≠ 0` when `0 < R`. -/
theorem norm_spatialKernelHat_diskIndicatorKernel_lt_mass {R : ℝ} (hR : 0 < R)
    {k : EuclideanSpace ℝ (Fin 2)} (hk : k ≠ 0) :
    ‖spatialKernelHat (diskIndicatorKernel R) k‖ <
      spatialKernelMass (diskIndicatorKernel R) := by
  rw [spatialKernelHat_diskIndicatorKernel hR k, spatialKernelMass_diskIndicatorKernel hR.le,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : 0 < π * R ^ 2)]
  exact mul_lt_of_lt_one_right (by positivity) (abs_diskBesselFactor_lt_one hR hk)

/-! ### Part 2: Wavenumber-indexed linearised operator `L_h(k)` and plane-wave decoupling -/

/-- Full spatially nonlocal alignment operator
`I[η](x, θ) = ∫_{ℝ²} ∫_0^{2π} K(x - x') sin(θ - θ') η(x', θ') dθ' dx'`. -/
def spatialAlignConv (K : EuclideanSpace ℝ (Fin 2) → ℝ)
    (η : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) (θ : AddCircle (2 * π)) : ℂ :=
  ∫ x' : EuclideanSpace ℝ (Fin 2), ∫ θ' : AddCircle (2 * π),
    (K (x - x') : ℂ) * ((circleSin 1 (θ - θ') : ℂ) * η x' θ')

/-- Definitional unfolding of `spatialAlignConv`. -/
theorem spatialAlignConv_def (K : EuclideanSpace ℝ (Fin 2) → ℝ)
    (η : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) (θ : AddCircle (2 * π)) :
    spatialAlignConv K η x θ =
      ∫ x' : EuclideanSpace ℝ (Fin 2), ∫ θ' : AddCircle (2 * π),
        (K (x - x') : ℂ) * ((circleSin 1 (θ - θ') : ℂ) * η x' θ') := by
  rfl

/-- On any spatially homogeneous profile `g(θ)`, `spatialAlignConv` factors as
`κ₀ ∫_0^{2π} sin(θ - θ') g(θ') dθ'`. -/
theorem spatialAlignConv_homog (K : EuclideanSpace ℝ (Fin 2) → ℝ)
    (g : AddCircle (2 * π) → ℂ) (x : EuclideanSpace ℝ (Fin 2)) (θ : AddCircle (2 * π)) :
    spatialAlignConv K (fun _ θ' ↦ g θ') x θ =
      (spatialKernelMass K : ℂ) *
        ∫ θ' : AddCircle (2 * π), (circleSin 1 (θ - θ') : ℂ) * g θ' := by
  rw [spatialAlignConv_def]
  simp_rw [integral_const_mul]
  rw [integral_mul_const,
    MeasureTheory.integral_sub_left_eq_self (fun y : EuclideanSpace ℝ (Fin 2) ↦ (K y : ℂ))
      volume x,
    integral_complex_ofReal, spatialKernelMass_def]

/-- Wavenumber-indexed angular alignment operator `I_k[φ] = K̂(k) I_0[φ]` on `CircleSobolev`. -/
def spatialModeAlignOp (K : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) (s t : ℝ) :
    CircleSobolev s ℂ →L[ℂ] CircleSobolev t ℂ :=
  spatialKernelHat K k • homogAlignOp s t

/-- Definitional unfolding of `spatialModeAlignOp`. -/
theorem spatialModeAlignOp_def (K : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) (s t : ℝ) :
    spatialModeAlignOp K k s t = spatialKernelHat K k • homogAlignOp s t := by
  rfl

/-- Evaluation of `spatialModeAlignOp` on `φ : CircleSobolev s ℂ`. -/
@[simp]
theorem spatialModeAlignOp_apply (K : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) (s t : ℝ) (φ : CircleSobolev s ℂ) :
    spatialModeAlignOp K k s t φ = spatialKernelHat K k • homogAlignOp s t φ := by
  rfl

/-- Reduction of `spatialModeAlignOp` at `k = 0` to `κ₀ • homogAlignOp s t`. -/
@[simp]
theorem spatialModeAlignOp_zero_k (K : EuclideanSpace ℝ (Fin 2) → ℝ) (s t : ℝ) :
    spatialModeAlignOp K 0 s t = (spatialKernelMass K : ℂ) • homogAlignOp s t := by
  rw [spatialModeAlignOp_def, spatialKernelHat_zero]

/-- Fourier coefficients of `spatialModeAlignOp K k s t φ`, supported strictly on modes `±1`. -/
theorem coeff_spatialModeAlignOp (K : EuclideanSpace ℝ (Fin 2) → ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) (s t : ℝ) (φ : CircleSobolev s ℂ) (n : ℤ) :
    (spatialModeAlignOp K k s t φ).coeff n =
      if n = 1 then spatialKernelHat K k * ((-Complex.I * π) * φ.coeff 1)
      else if n = -1 then spatialKernelHat K k * ((Complex.I * π) * φ.coeff (-1))
      else 0 := by
  rw [spatialModeAlignOp_apply, CircleSobolev.coeff_smul, Pi.smul_apply, smul_eq_mul,
    coeff_homogAlignOp]
  split_ifs <;> ring

/-- Pointwise integral representation of `spatialModeAlignOp` on `CircleSobolev s ℂ` (`s, t > 1/2`).
-/
theorem toContinuousMap_spatialModeAlignOp {s t : ℝ} (hs : 1 / 2 < s) (ht : 1 / 2 < t)
    (K : EuclideanSpace ℝ (Fin 2) → ℝ) (k : EuclideanSpace ℝ (Fin 2))
    (φ : CircleSobolev s ℂ) (θ : AddCircle (2 * π)) :
    CircleSobolev.toContinuousMap (2 * π) ht (spatialModeAlignOp K k s t φ) θ =
      spatialKernelHat K k *
        ∫ θ' : AddCircle (2 * π),
          (circleSin 1 (θ - θ') : ℂ) * CircleSobolev.toContinuousMap (2 * π) hs φ θ' := by
  rw [spatialModeAlignOp_apply, map_smul, ContinuousMap.smul_apply, smul_eq_mul,
    toContinuousMap_homogAlignOp hs ht]

/-- Plane-wave convolution decoupling: on a plane wave `η(x, θ) = e^{i ⟪k, x⟫} φ(θ)`,
`spatialAlignConv` reduces to multiplication by `e^{i ⟪k, x⟫}` and `spatialModeAlignOp K k`. -/
theorem spatialAlignConv_planeWave {s t : ℝ} (hs : 1 / 2 < s) (ht : 1 / 2 < t)
    (K : EuclideanSpace ℝ (Fin 2) → ℝ) (k : EuclideanSpace ℝ (Fin 2))
    (φ : CircleSobolev s ℂ) (x : EuclideanSpace ℝ (Fin 2)) (θ : AddCircle (2 * π)) :
    spatialAlignConv K
        (fun x' θ' ↦ Complex.exp (Complex.I * (⟪k, x'⟫ : ℂ)) *
          CircleSobolev.toContinuousMap (2 * π) hs φ θ') x θ =
      Complex.exp (Complex.I * (⟪k, x⟫ : ℂ)) *
        CircleSobolev.toContinuousMap (2 * π) ht (spatialModeAlignOp K k s t φ) θ := by
  rw [spatialAlignConv_def, toContinuousMap_spatialModeAlignOp hs ht]
  let I₀ : ℂ := ∫ θ' : AddCircle (2 * π),
    (circleSin 1 (θ - θ') : ℂ) * CircleSobolev.toContinuousMap (2 * π) hs φ θ'
  have hinner (x' : EuclideanSpace ℝ (Fin 2)) :
      (∫ θ' : AddCircle (2 * π), (K (x - x') : ℂ) * ((circleSin 1 (θ - θ') : ℂ) *
        (Complex.exp (Complex.I * (⟪k, x'⟫ : ℂ)) *
          CircleSobolev.toContinuousMap (2 * π) hs φ θ'))) =
      Complex.exp (Complex.I * (⟪k, x⟫ : ℂ)) *
        (Complex.exp (-Complex.I * (⟪k, x - x'⟫ : ℂ)) * (K (x - x') : ℂ)) * I₀ := by
    have hpull : (fun θ' : AddCircle (2 * π) ↦ (K (x - x') : ℂ) *
          ((circleSin 1 (θ - θ') : ℂ) * (Complex.exp (Complex.I * (⟪k, x'⟫ : ℂ)) *
            CircleSobolev.toContinuousMap (2 * π) hs φ θ'))) =
        fun θ' ↦ ((K (x - x') : ℂ) * Complex.exp (Complex.I * (⟪k, x'⟫ : ℂ))) *
          ((circleSin 1 (θ - θ') : ℂ) * CircleSobolev.toContinuousMap (2 * π) hs φ θ') := by
      ext θ'; ring
    have hexp : Complex.exp (Complex.I * (⟪k, x'⟫ : ℂ)) =
        Complex.exp (Complex.I * (⟪k, x⟫ : ℂ)) *
          Complex.exp (-Complex.I * (⟪k, x - x'⟫ : ℂ)) := by
      rw [← Complex.exp_add, inner_sub_right, Complex.ofReal_sub]
      congr 1; ring
    rw [hpull, integral_const_mul, hexp]
    dsimp only [I₀]
    ring
  simp_rw [hinner]
  rw [integral_mul_const, integral_const_mul,
    MeasureTheory.integral_sub_left_eq_self
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (-Complex.I * (⟪k, y⟫ : ℂ)) * (K y : ℂ)) volume x,
    ← spatialKernelHat_def]
  ring

/-- Plane-wave directional-transport decoupling:
`-v₀ (cos θ, sin θ) · ∇_x (e^{i ⟪k, x⟫} φ(θ)) = e^{i ⟪k, x⟫} (transportOp s v₀ k φ)(θ)`. -/
theorem neg_fderiv_planeWave_posDrift {s : ℝ} (hs : 1 / 2 < s) (v₀ : ℝ)
    (k : EuclideanSpace ℝ (Fin 2)) (φ : CircleSobolev s ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    -fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
        Complex.exp (Complex.I * (⟪k, y⟫ : ℂ)) *
          CircleSobolev.toContinuousMap (2 * π) hs φ (θ : AddCircle (2 * π)))
        x (posDrift v₀ θ) =
      Complex.exp (Complex.I * (⟪k, x⟫ : ℂ)) *
        CircleSobolev.toContinuousMap (2 * π) hs (transportOp s v₀ k φ)
          (θ : AddCircle (2 * π)) := by
  let c : ℂ := CircleSobolev.toContinuousMap (2 * π) hs φ (θ : AddCircle (2 * π))
  have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ Complex.I * (⟪k, y⟫ : ℂ))
      (Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ k))) x :=
    (Complex.ofRealCLM.hasFDerivAt.comp x (innerSL ℝ k).hasFDerivAt).const_mul Complex.I
  have hexp : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ Complex.exp (Complex.I * (⟪k, y⟫ : ℂ)) * c)
      (c • (Complex.exp (Complex.I * (⟪k, x⟫ : ℂ)) •
        (Complex.I • (Complex.ofRealCLM.comp (innerSL ℝ k))))) x :=
    (hlin.cexp.const_mul c).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ mul_comm _ c)
  rw [hexp.fderiv, toContinuousMap_transportOp hs v₀ k φ (θ : AddCircle (2 * π))]
  simp only [smul_apply, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, innerSL_apply_apply, smul_eq_mul, posDrift_def, inner_smul_right]
  have hinner_vec : ⟪k, !₂[Real.cos θ, Real.sin θ]⟫ =
      k 0 * Real.cos θ + k 1 * Real.sin θ := by
    simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]
  rw [hinner_vec, circleCos_coe, circleSin_coe, Int.cast_one, one_mul]
  dsimp only [c]
  push_cast
  ring

/-- Wavenumber-indexed linearised operator `L_h(k) : CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 0 ℂ`
around the stationary branch `ρ_h`. -/
def spatialConfinedOp (v₀ F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (γ₀ : ℝ)
    (K : EuclideanSpace ℝ (Fin 2) → ℝ) (p : ℂ × ℂ)
    (k : EuclideanSpace ℝ (Fin 2)) :
    CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 0 ℂ :=
  (transportOp 0 v₀ k).comp (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)) -
    derivMulC1Op
      (branchDriftCℂ F hF hΓ (spatialKernelMass K) γ₀ p)
      (branchDriftDerivCℂ F hF hΓ (spatialKernelMass K) γ₀ p) +
    p.2 •
      (derivMulC1Op
        (branchDensityCℂ F hF hΓ (spatialKernelMass K) γ₀ p)
        (branchDensityDerivCℂ F hF hΓ (spatialKernelMass K) γ₀ p)).comp
      (spatialModeAlignOp K k 2 2) +
    (Γ : ℂ) • deriv2Circle20

/-- Definitional unfolding of `spatialConfinedOp`. -/
theorem spatialConfinedOp_def (v₀ F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (γ₀ : ℝ)
    (K : EuclideanSpace ℝ (Fin 2) → ℝ) (p : ℂ × ℂ)
    (k : EuclideanSpace ℝ (Fin 2)) :
    spatialConfinedOp v₀ F hF hΓ γ₀ K p k =
      (transportOp 0 v₀ k).comp (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)) -
        derivMulC1Op
          (branchDriftCℂ F hF hΓ (spatialKernelMass K) γ₀ p)
          (branchDriftDerivCℂ F hF hΓ (spatialKernelMass K) γ₀ p) +
        p.2 •
          (derivMulC1Op
            (branchDensityCℂ F hF hΓ (spatialKernelMass K) γ₀ p)
            (branchDensityDerivCℂ F hF hΓ (spatialKernelMass K) γ₀ p)).comp
          (spatialModeAlignOp K k 2 2) +
        (Γ : ℂ) • deriv2Circle20 := by
  rfl

/-- Exact reduction of `spatialConfinedOp` at `k = 0` to the spatially homogeneous linearised
operator with mass `κ₀ = spatialKernelMass K`. -/
@[simp]
theorem spatialConfinedOp_zero_k (v₀ F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (γ₀ : ℝ)
    (K : EuclideanSpace ℝ (Fin 2) → ℝ) (p : ℂ × ℂ) :
    spatialConfinedOp v₀ F hF hΓ γ₀ K p 0 =
      -derivMulC1Op
          (branchDriftCℂ F hF hΓ (spatialKernelMass K) γ₀ p)
          (branchDriftDerivCℂ F hF hΓ (spatialKernelMass K) γ₀ p) +
        (p.2 * (spatialKernelMass K : ℂ)) •
          (derivMulC1Op
            (branchDensityCℂ F hF hΓ (spatialKernelMass K) γ₀ p)
            (branchDensityDerivCℂ F hF hΓ (spatialKernelMass K) γ₀ p)).comp
          (homogAlignOp 2 2) +
        (Γ : ℂ) • deriv2Circle20 := by
  rw [spatialConfinedOp_def, transportOp_zero_k, ContinuousLinearMap.zero_comp, zero_sub,
    spatialModeAlignOp_zero_k, ContinuousLinearMap.comp_smul, smul_smul]

/-- Full spatially dependent linearised Fokker–Planck PDE operator `L_h η` around the
spatially homogeneous stationary branch `ρ_h`. -/
def spatialLinearisedPDE (v₀ F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (γ₀ : ℝ)
    (K : EuclideanSpace ℝ (Fin 2) → ℝ) (p : ℂ × ℂ)
    (η : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) : ℂ :=
  -fderiv ℝ (fun y ↦ η y (θ : AddCircle (2 * π))) x (posDrift v₀ θ) -
    deriv (fun φ : ℝ ↦
      ((F : ℂ) - p.1 * Complex.sin (φ : ℂ) -
          p.2 * spatialAlignConv K
            (fun _ θ' ↦ branchDensityCℂ F hF hΓ (spatialKernelMass K) γ₀ p θ')
            x (φ : AddCircle (2 * π))) *
        η x (φ : AddCircle (2 * π)) -
      p.2 * branchDensityCℂ F hF hΓ (spatialKernelMass K) γ₀ p (φ : AddCircle (2 * π)) *
        spatialAlignConv K η x (φ : AddCircle (2 * π))) θ +
    (Γ : ℂ) * deriv (fun φ : ℝ ↦ deriv (fun ψ : ℝ ↦ η x (ψ : AddCircle (2 * π))) φ) θ

/-- Definitional unfolding of `spatialLinearisedPDE`. -/
theorem spatialLinearisedPDE_def (v₀ F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (γ₀ : ℝ)
    (K : EuclideanSpace ℝ (Fin 2) → ℝ) (p : ℂ × ℂ)
    (η : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    spatialLinearisedPDE v₀ F hF hΓ γ₀ K p η x θ =
      -fderiv ℝ (fun y ↦ η y (θ : AddCircle (2 * π))) x (posDrift v₀ θ) -
        deriv (fun φ : ℝ ↦
          ((F : ℂ) - p.1 * Complex.sin (φ : ℂ) -
              p.2 * spatialAlignConv K
                (fun _ θ' ↦ branchDensityCℂ F hF hΓ (spatialKernelMass K) γ₀ p θ')
                x (φ : AddCircle (2 * π))) *
            η x (φ : AddCircle (2 * π)) -
          p.2 * branchDensityCℂ F hF hΓ (spatialKernelMass K) γ₀ p (φ : AddCircle (2 * π)) *
            spatialAlignConv K η x (φ : AddCircle (2 * π))) θ +
        (Γ : ℂ) * deriv (fun φ : ℝ ↦ deriv (fun ψ : ℝ ↦ η x (ψ : AddCircle (2 * π))) φ) θ := by
  rfl

/-- Full PDE plane-wave decoupling: for every `φ ∈ CircleSobolev 3 ℂ` and `(h, γ)` near `(0, γ₀)`,
`spatialLinearisedPDE` acting on the plane wave `e^{i ⟪k, x⟫} φ(θ)` factors as `e^{i ⟪k, x⟫} ψ(θ)`
whose `L²` image `ofContinuousMap ψ` equals `spatialConfinedOp ... k (inclusion φ)`. -/
theorem spatialLinearisedPDE_planeWave (v₀ F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (γ₀ : ℝ)
    (K : EuclideanSpace ℝ (Fin 2) → ℝ) (k : EuclideanSpace ℝ (Fin 2))
    (φ : CircleSobolev 3 ℂ) :
    ∀ᶠ p in 𝓝 (0, (γ₀ : ℂ)),
      ∃ ψ : C(AddCircle (2 * π), ℂ),
        CircleSobolev.ofContinuousMap (2 * π) ψ =
          spatialConfinedOp v₀ F hF hΓ γ₀ K p k
            (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) φ) ∧
        ∀ (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ),
          spatialLinearisedPDE v₀ F hF hΓ γ₀ K p
              (fun x' θ' ↦ Complex.exp (Complex.I * (⟪k, x'⟫ : ℂ)) *
                CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3) φ θ')
              x θ =
            Complex.exp (Complex.I * (⟪k, x⟫ : ℂ)) * ψ (θ : AddCircle (2 * π)) := by
  filter_upwards [branchDriftCℂ_eq_integral hF hΓ (spatialKernelMass K) γ₀] with p hdrift
  let κ₀ := spatialKernelMass K
  let b := branchDriftCℂ F hF hΓ κ₀ γ₀ p
  let b' := branchDriftDerivCℂ F hF hΓ κ₀ γ₀ p
  let ρh := branchDensityCℂ F hF hΓ κ₀ γ₀ p
  let ρh' := branchDensityDerivCℂ F hF hΓ κ₀ γ₀ p
  let φ₂ : CircleSobolev 2 ℂ := CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3) φ
  let u : C(AddCircle (2 * π), ℂ) :=
    CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 2) φ₂
  let u' : C(AddCircle (2 * π), ℂ) :=
    CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1)
      (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) φ₂)
  let u'' : C(AddCircle (2 * π), ℂ) :=
    CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1)
      (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2)
        (CircleSobolev.derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) φ))
  let w₂ : CircleSobolev 2 ℂ := spatialModeAlignOp K k 2 2 φ₂
  let w : C(AddCircle (2 * π), ℂ) :=
    CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 2) w₂
  let w' : C(AddCircle (2 * π), ℂ) :=
    CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1)
      (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) w₂)
  let tC : C(AddCircle (2 * π), ℂ) :=
    CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3) (transportOp 3 v₀ k φ)
  let ψ : C(AddCircle (2 * π), ℂ) :=
    tC - (b' * u + b * u') + p.2 • (ρh' * w + ρh * w') + (Γ : ℂ) • u''
  refine ⟨ψ, ?_, fun x θ ↦ ?_⟩
  · have htC : CircleSobolev.ofContinuousMap (2 * π) tC =
        (transportOp 0 v₀ k) (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) φ₂) := by
      rw [CircleSobolev.ofContinuousMap_toContinuousMap]
      refine CircleSobolev.coeff_injective (funext fun n ↦ ?_)
      simp [CircleSobolev.coeff_inclusion, coeff_transportOp, φ₂]
    have hu_inc : CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1)
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) φ₂) = u :=
      CircleSobolev.toContinuousMap_inclusion (2 * π) (by norm_num) (by norm_num) φ₂
    have hw_inc : CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 1)
        (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2) w₂) = w :=
      CircleSobolev.toContinuousMap_inclusion (2 * π) (by norm_num) (by norm_num) w₂
    have hdb : CircleSobolev.ofContinuousMap (2 * π) (b' * u + b * u') =
        derivMulC1Op b b' φ₂ := by
      rw [derivMulC1Op_def, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, mulContToH0_apply, mulContToH0_apply, hu_inc, ← map_add]
    have hdρ : CircleSobolev.ofContinuousMap (2 * π) (ρh' * w + ρh * w') =
        derivMulC1Op ρh ρh' w₂ := by
      rw [derivMulC1Op_def, add_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.comp_apply, mulContToH0_apply, mulContToH0_apply, hw_inc, ← map_add]
    have hdu'' : CircleSobolev.ofContinuousMap (2 * π) u'' = deriv2Circle20 φ₂ := by
      rw [CircleSobolev.ofContinuousMap_toContinuousMap]
      refine CircleSobolev.coeff_injective (funext fun n ↦ ?_)
      simp only [CircleSobolev.coeff_inclusion, CircleSobolev.coeff_derivative,
        coeff_deriv2Circle20, φ₂]
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hfac : 2 * (π : ℂ) * Complex.I * (n : ℂ) / ((2 * π : ℝ) : ℂ) =
          Complex.I * (n : ℂ) := by push_cast; field_simp [hpi]
      rw [hfac, smul_eq_mul, smul_eq_mul]
      ring_nf; rw [Complex.I_sq]; ring
    dsimp only [ψ]
    rw [map_add, map_add, map_sub, map_smul, map_smul, htC, hdb, hdρ, hdu'',
      spatialConfinedOp_def]
    rfl
  · have hu3 : CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3) φ = u :=
      (CircleSobolev.toContinuousMap_inclusion (2 * π) (by norm_num : (1 : ℝ) / 2 < 2)
        (by norm_num : (2 : ℝ) ≤ 3) φ).symm
    have htr := neg_fderiv_planeWave_posDrift (by norm_num : (1 : ℝ) / 2 < 3) v₀ k φ x θ
    have hu_der : ∀ φ₀ : ℝ, HasDerivAt (fun ψ₀ : ℝ ↦ u (ψ₀ : AddCircle (2 * π)))
        (u' (φ₀ : AddCircle (2 * π))) φ₀ :=
      CircleSobolev.hasDerivAt_toContinuousMap (T := 2 * π) (by norm_num) (by norm_num) φ₂
    have hu'_eq : CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 2)
        (CircleSobolev.derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) φ) = u' := by
      have hinc : CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2)
          (CircleSobolev.derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) φ) =
          CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2) φ₂ := by
        refine CircleSobolev.coeff_injective (funext fun n ↦ ?_)
        simp [CircleSobolev.coeff_derivative, φ₂]
      rw [← CircleSobolev.toContinuousMap_inclusion (2 * π) (by norm_num : (1 : ℝ) / 2 < 1)
        (by norm_num : (1 : ℝ) ≤ 2), hinc]
    have hu'_der : ∀ φ₀ : ℝ, HasDerivAt (fun ψ₀ : ℝ ↦ u' (ψ₀ : AddCircle (2 * π)))
        (u'' (φ₀ : AddCircle (2 * π))) φ₀ := fun φ₀ ↦ by
      rw [← hu'_eq]
      exact CircleSobolev.hasDerivAt_toContinuousMap (T := 2 * π) (by norm_num) (by norm_num)
        (CircleSobolev.derivative (2 * π) (by norm_num : (2 : ℝ) + 1 ≤ 3) φ) φ₀
    have hw_der : ∀ φ₀ : ℝ, HasDerivAt (fun ψ₀ : ℝ ↦ w (ψ₀ : AddCircle (2 * π)))
        (w' (φ₀ : AddCircle (2 * π))) φ₀ :=
      CircleSobolev.hasDerivAt_toContinuousMap (T := 2 * π) (by norm_num) (by norm_num) w₂
    let Eₓ : ℂ := Complex.exp (Complex.I * (⟪k, x⟫ : ℂ))
    have hd2 : deriv (fun φ₀ : ℝ ↦
        deriv (fun ψ₀ : ℝ ↦ Eₓ * u (ψ₀ : AddCircle (2 * π))) φ₀) θ =
        Eₓ * u'' (θ : AddCircle (2 * π)) := by
      have hd1 : (fun φ₀ : ℝ ↦ deriv (fun ψ₀ : ℝ ↦ Eₓ * u (ψ₀ : AddCircle (2 * π))) φ₀) =
          fun φ₀ : ℝ ↦ Eₓ * u' (φ₀ : AddCircle (2 * π)) :=
        funext fun φ₀ ↦ ((hu_der φ₀).const_mul Eₓ).deriv
      rw [hd1, ((hu'_der θ).const_mul Eₓ).deriv]
    have hflux_eq : (fun φ₀ : ℝ ↦
          ((F : ℂ) - p.1 * Complex.sin (φ₀ : ℂ) -
              p.2 * spatialAlignConv K (fun _ θ' ↦ ρh θ') x (φ₀ : AddCircle (2 * π))) *
            (Eₓ * u (φ₀ : AddCircle (2 * π))) -
          p.2 * ρh (φ₀ : AddCircle (2 * π)) *
            spatialAlignConv K
              (fun x' θ' ↦ Complex.exp (Complex.I * (⟪k, x'⟫ : ℂ)) * u θ')
              x (φ₀ : AddCircle (2 * π))) =
        fun φ₀ : ℝ ↦ Eₓ * (b (φ₀ : AddCircle (2 * π)) * u (φ₀ : AddCircle (2 * π)) -
          p.2 * (ρh (φ₀ : AddCircle (2 * π)) * w (φ₀ : AddCircle (2 * π)))) := by
      ext φ₀
      rw [spatialAlignConv_homog, spatialAlignConv_planeWave (by norm_num : (1 : ℝ) / 2 < 2)
        (by norm_num : (1 : ℝ) / 2 < 2) K k φ₂ x (φ₀ : AddCircle (2 * π))]
      have hb_φ := hdrift (φ₀ : AddCircle (2 * π))
      rw [circleSinℂ_coe, Int.cast_one, one_mul] at hb_φ
      dsimp only [b, ρh, κ₀, u, w, w₂, Eₓ] at hb_φ ⊢
      linear_combination -(Eₓ * u (φ₀ : AddCircle (2 * π))) * hb_φ
    have hflux_der : deriv (fun φ₀ : ℝ ↦
        Eₓ * (b (φ₀ : AddCircle (2 * π)) * u (φ₀ : AddCircle (2 * π)) -
          p.2 * (ρh (φ₀ : AddCircle (2 * π)) * w (φ₀ : AddCircle (2 * π))))) θ =
        Eₓ * ((b' (θ : AddCircle (2 * π)) * u (θ : AddCircle (2 * π)) +
            b (θ : AddCircle (2 * π)) * u' (θ : AddCircle (2 * π))) -
          p.2 * (ρh' (θ : AddCircle (2 * π)) * w (θ : AddCircle (2 * π)) +
            ρh (θ : AddCircle (2 * π)) * w' (θ : AddCircle (2 * π)))) := by
      have hbu := (hasDerivAt_branchDriftCℂ_theta F hF hΓ κ₀ γ₀ p θ).mul (hu_der θ)
      have hρw := (hasDerivAt_branchDensityCℂ_theta F hF hΓ κ₀ γ₀ p θ).mul (hw_der θ)
      exact ((hbu.sub (hρw.const_mul p.2)).const_mul Eₓ).deriv
    rw [spatialLinearisedPDE_def]
    simp_rw [hu3]
    have htr' : -fderiv ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦
          Complex.exp (Complex.I * (⟪k, y⟫ : ℂ)) * u (θ : AddCircle (2 * π))) x (posDrift v₀ θ) =
        Eₓ * tC (θ : AddCircle (2 * π)) := by
      simpa only [hu3, Eₓ, tC] using htr
    rw [htr', hflux_eq, hflux_der]
    dsimp only [Eₓ] at hd2 ⊢
    rw [hd2]
    dsimp only [ψ, b, b', ρh, ρh', κ₀]
    simp only [ContinuousMap.add_apply, ContinuousMap.sub_apply, ContinuousMap.mul_apply,
      ContinuousMap.smul_apply, smul_eq_mul]
    ring

/-! ### Part 3: Skew-adjointness of transport and mode-coupling Kato obstruction -/

/-- Full skew-adjointness of the self-propulsion transport operator on `CircleSobolev 0 ℂ`
(`L²(0, 2π)`): `⟪T u, v⟫ + ⟪u, T v⟫ = 0`. -/
theorem inner_transportOp_add_inner_eq_zero (v₀ : ℝ) (k : EuclideanSpace ℝ (Fin 2))
    (u v : CircleSobolev 0 ℂ) :
    inner ℂ (transportOp 0 v₀ k u) v + inner ℂ u (transportOp 0 v₀ k v) = 0 := by
  let T := transportOp 0 v₀ k
  have hre : ∀ x y : CircleSobolev 0 ℂ, (inner ℂ (T x) y + inner ℂ x (T y)).re = 0 := by
    intro x y
    have hsum := re_inner_transport_eq_zero v₀ k (x + y)
    rw [map_add, inner_add_left, inner_add_right, inner_add_right, Complex.add_re,
      Complex.add_re, Complex.add_re, re_inner_transport_eq_zero v₀ k x,
      re_inner_transport_eq_zero v₀ k y, zero_add, add_zero] at hsum
    have hsym : (inner ℂ y (T x)).re = (inner ℂ (T x) y).re := by
      rw [← inner_conj_symm (T x) y, Complex.conj_re]
    rw [Complex.add_re]
    linarith
  have him : (inner ℂ (T u) v + inner ℂ u (T v)).im = 0 := by
    have hIu := hre (Complex.I • u) v
    rw [map_smul, inner_smul_left, inner_smul_left, ← mul_add] at hIu
    simp only [Complex.conj_I, Complex.mul_re, Complex.neg_re, Complex.I_re, neg_zero, zero_mul,
      Complex.neg_im, Complex.I_im, zero_sub] at hIu
    linarith
  exact Complex.ext (hre u v) him

/-- Skew-adjoint identity `⟪u, T v⟫ = -⟪T u, v⟫` for `transportOp 0 v₀ k` on `CircleSobolev 0 ℂ`.
-/
theorem inner_transportOp_right (v₀ : ℝ) (k : EuclideanSpace ℝ (Fin 2))
    (u v : CircleSobolev 0 ℂ) :
    inner ℂ u (transportOp 0 v₀ k v) = -inner ℂ (transportOp 0 v₀ k u) v :=
  eq_neg_of_add_eq_zero_right (inner_transportOp_add_inner_eq_zero v₀ k u v)

/-- Because transport is skew-adjoint on `L²(0, 2π)`, the real quadratic form
`Re ⟪φ, L_h(k) φ⟫` of `spatialConfinedOp` is identically independent of the propulsion speed `v₀`
for all `(h, γ)` and all `k ∈ ℝ²`. -/
theorem re_inner_spatialConfinedOp_indep_speed (v₀ F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0)
    (γ₀ : ℝ) (K : EuclideanSpace ℝ (Fin 2) → ℝ) (p : ℂ × ℂ)
    (k : EuclideanSpace ℝ (Fin 2)) (φ : CircleSobolev 2 ℂ) :
    (inner ℂ (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) φ)
        (spatialConfinedOp v₀ F hF hΓ γ₀ K p k φ)).re =
      (inner ℂ (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) φ)
        (spatialConfinedOp 0 F hF hΓ γ₀ K p k φ)).re := by
  have hdecomp : spatialConfinedOp v₀ F hF hΓ γ₀ K p k φ =
      transportOp 0 v₀ k (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) φ) +
        spatialConfinedOp 0 F hF hΓ γ₀ K p k φ := by
    rw [spatialConfinedOp_def, spatialConfinedOp_def, transportOp_zero_speed,
      ContinuousLinearMap.zero_comp, zero_sub]
    simp only [add_apply, sub_apply, neg_apply, ContinuousLinearMap.comp_apply]
    abel
  rw [hdecomp, inner_add_right, Complex.add_re, re_inner_transport_eq_zero, zero_add]

/-- Exact Fourier-mode action of `spatialConfinedOp` at `h = 0` for `γ` near `γ₀`. -/
theorem coeff_spatialConfinedOp_zero_h (v₀ F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (γ₀ : ℝ)
    (K : EuclideanSpace ℝ (Fin 2) → ℝ) (k : EuclideanSpace ℝ (Fin 2)) :
    ∀ᶠ γ in 𝓝 (γ₀ : ℂ), ∀ (φ : CircleSobolev 2 ℂ) (m : ℤ),
      (spatialConfinedOp v₀ F hF hΓ γ₀ K (0, γ) k φ).coeff m =
        -(Complex.I * (v₀ : ℂ) / 2) *
            (((k 0 : ℂ) - Complex.I * (k 1 : ℂ)) * φ.coeff (m - 1) +
              ((k 0 : ℂ) + Complex.I * (k 1 : ℂ)) * φ.coeff (m + 1)) +
          (if m = 1 ∨ m = -1 then (γ * spatialKernelHat K k / 2) else 0) * φ.coeff m -
          ((Γ : ℂ) * (m : ℂ) ^ 2 + Complex.I * (m : ℂ) * (F : ℂ)) * φ.coeff m := by
  let κ₀ := spatialKernelMass K
  filter_upwards [branchMomentsℂ_zero_h hF hΓ κ₀ γ₀,
    branchDensityCℂ_zero_h hF hΓ κ₀ γ₀] with γ hmom hρ φ m
  have hb : branchDriftCℂ F hF hΓ κ₀ γ₀ (0, γ) =
      ContinuousMap.const (AddCircle (2 * π)) (F : ℂ) := by
    rw [branchDriftCℂ_def, hmom]; ext θ; simp
  have hb' : branchDriftDerivCℂ F hF hΓ κ₀ γ₀ (0, γ) = 0 := by
    rw [branchDriftDerivCℂ_def, hmom]; ext θ; simp
  have hρ' : branchDensityDerivCℂ F hF hΓ κ₀ γ₀ (0, γ) = 0 := by
    ext θ
    induction θ using QuotientAddGroup.induction_on with | H x =>
    have hd1 := hasDerivAt_branchDensityCℂ_theta F hF hΓ κ₀ γ₀ (0, γ) x
    rw [hρ] at hd1
    exact hd1.unique (hasDerivAt_const x (2 * π : ℂ)⁻¹)
  have hconst_mul : ∀ (c : ℂ) (v : CircleSobolev 2 ℂ),
      (derivMulC1Op (ContinuousMap.const (AddCircle (2 * π)) c) 0 v).coeff m =
        c * (Complex.I * (m : ℂ)) * v.coeff m := fun c v ↦ by
    rw [derivMulC1Op_def]
    have hmul_c (g : C(AddCircle (2 * π), ℂ)) :
        ContinuousMap.const (AddCircle (2 * π)) c * g = c • g := by ext θ; simp
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hfac : 2 * (π : ℂ) * Complex.I * (m : ℂ) / ((2 * π : ℝ) : ℂ) =
        Complex.I * (m : ℂ) := by push_cast; field_simp [hpi]
    simp only [add_apply, ContinuousLinearMap.comp_apply, mulContToH0_apply, map_zero,
      zero_apply, zero_add, hmul_c, map_smul,
      CircleSobolev.ofContinuousMap_toContinuousMap, CircleSobolev.coeff_smul, Pi.smul_apply,
      smul_eq_mul, CircleSobolev.coeff_inclusion, CircleSobolev.coeff_derivative]
    rw [hfac]; ring
  rw [spatialConfinedOp_def, hb, hb', hρ, hρ']
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    CircleSobolev.coeff_add, CircleSobolev.coeff_sub, CircleSobolev.coeff_smul,
    Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, coeff_transportOp,
    CircleSobolev.coeff_inclusion, hconst_mul, coeff_spatialModeAlignOp, coeff_deriv2Circle20]
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rcases eq_or_ne m 1 with rfl | hm1
  · simp only [↓reduceIte, true_or, Int.cast_one, mul_one, one_pow]
    field_simp [hpi]; ring_nf; rw [Complex.I_sq]; ring
  · rcases eq_or_ne m (-1) with rfl | hmn1
    · simp only [hm1, ↓reduceIte, or_true, Int.cast_neg, Int.cast_one, mul_neg, mul_one,
        even_two.neg_pow, one_pow]
      field_simp [hpi]; ring_nf; rw [Complex.I_sq]; ring
    · simp only [hm1, hmn1, ↓reduceIte, or_self, zero_mul, mul_zero]
      ring

/-- At `h = 0` with `K = diskIndicatorKernel R` (`0 < R`), `spatialConfinedOp` coincides
identically with the homogeneous-density reference operator `homogRefOperator` for real `γ` near
`γ₀`. -/
theorem spatialConfinedOp_zero_h_diskIndicatorKernel (v₀ F : ℝ) (hF : F ≠ 0) {Γ : ℝ}
    (hΓ : Γ ≠ 0) (γ₀ : ℝ) {R : ℝ} (hR : 0 < R) (k : EuclideanSpace ℝ (Fin 2)) :
    ∀ᶠ γ : ℝ in 𝓝 γ₀,
      spatialConfinedOp v₀ F hF hΓ γ₀ (diskIndicatorKernel R) (0, (γ : ℂ)) k =
        homogRefOperator v₀ F Γ (linearisedPrefactor .unnormalised R γ) R k := by
  have hcont : ContinuousAt (fun γ : ℝ ↦ (γ : ℂ)) γ₀ := Complex.continuous_ofReal.continuousAt
  filter_upwards [hcont.eventually
    (coeff_spatialConfinedOp_zero_h v₀ F hF hΓ γ₀ (diskIndicatorKernel R) k)] with γ hcoeff
  refine ContinuousLinearMap.ext fun φ ↦ CircleSobolev.coeff_injective (funext fun m ↦ ?_)
  rw [hcoeff φ m, coeff_homogRefOperator, spatialKernelHat_diskIndicatorKernel hR k,
    linearisedPrefactor_def]
  push_cast
  split_ifs <;> ring

private theorem complex_wavevec_ne_zero {k : EuclideanSpace ℝ (Fin 2)} (hk : k ≠ 0) :
    ((k 0 : ℂ) - Complex.I * (k 1 : ℂ) ≠ 0) ∧ ((k 0 : ℂ) + Complex.I * (k 1 : ℂ) ≠ 0) := by
  have hk_sq : (k 0) ^ 2 + (k 1) ^ 2 = ‖k‖ ^ 2 := by
    have h := EuclideanSpace.norm_sq_eq k
    simpa [Real.norm_eq_abs, sq_abs, Fin.sum_univ_two] using h.symm
  have hk_pos : 0 < ‖k‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hk)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, Complex.zero_re, Complex.sub_im,
      Complex.mul_im, one_mul, zero_sub, Complex.zero_im] at hre him
    nlinarith
  · have hre := congrArg Complex.re h
    have him := congrArg Complex.im h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, mul_zero, zero_mul, sub_zero, Complex.zero_re, Complex.add_im,
      Complex.mul_im, one_mul, zero_add, Complex.zero_im] at hre him
    nlinarith

/-- Mode-coupling obstruction at `k ≠ 0, v₀ ≠ 0`: at `h = 0`, applying `spatialConfinedOp` to every
angular Fourier mode `e_m` excites both neighbouring modes `m + 1` and `m - 1` with nonzero
coefficients. -/
theorem coeff_spatialConfinedOp_zero_h_single_neighbors_ne_zero {v₀ : ℝ} (hv₀ : v₀ ≠ 0)
    (F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (γ₀ : ℝ)
    (K : EuclideanSpace ℝ (Fin 2) → ℝ) {k : EuclideanSpace ℝ (Fin 2)} (hk : k ≠ 0) :
    ∀ᶠ γ in 𝓝 (γ₀ : ℂ), ∀ m : ℤ,
      (spatialConfinedOp v₀ F hF hΓ γ₀ K (0, γ) k
          (CircleSobolev.single m 1)).coeff (m + 1) ≠ 0 ∧
        (spatialConfinedOp v₀ F hF hΓ γ₀ K (0, γ) k
          (CircleSobolev.single m 1)).coeff (m - 1) ≠ 0 := by
  have ⟨hkm, hkp⟩ := complex_wavevec_ne_zero hk
  have hv₀c : -(Complex.I * (v₀ : ℂ) / 2) ≠ 0 := by
    simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hv₀]
  filter_upwards [coeff_spatialConfinedOp_zero_h v₀ F hF hΓ γ₀ K k] with γ hcoeff m
  refine ⟨?_, ?_⟩
  · rw [hcoeff (CircleSobolev.single m 1) (m + 1)]
    simp only [CircleSobolev.coeff_single, Pi.single_apply, add_sub_cancel_right, ↓reduceIte,
      mul_one]
    have hne1 : m + 1 + 1 ≠ m := by omega
    have hne2 : m + 1 ≠ m := by omega
    simp only [hne1, hne2, ↓reduceIte, mul_zero, add_zero, sub_zero]
    exact mul_ne_zero hv₀c hkm
  · rw [hcoeff (CircleSobolev.single m 1) (m - 1)]
    simp only [CircleSobolev.coeff_single, Pi.single_apply, sub_add_cancel, ↓reduceIte, mul_one]
    have hne1 : m - 1 - 1 ≠ m := by omega
    have hne2 : m - 1 ≠ m := by omega
    simp only [hne1, hne2, ↓reduceIte, mul_zero, zero_add, add_zero, sub_zero]
    exact mul_ne_zero hv₀c hkp

/-- Obstruction to finite-dimensional Fourier/Kato reduction: for `v₀ ≠ 0` and `k ≠ 0`, no nonzero
finite-Fourier-support vector `φ ∈ CircleSobolev 2 ℂ` stays inside any finite Fourier mode set `S`
under `spatialConfinedOp` at `h = 0` (in particular, no nonempty finite Fourier subspace is
invariant under `L_0(k)`). -/
theorem not_finset_invariant_spatialConfinedOp {v₀ : ℝ} (hv₀ : v₀ ≠ 0) (F : ℝ) (hF : F ≠ 0)
    {Γ : ℝ} (hΓ : Γ ≠ 0) (γ₀ : ℝ) (K : EuclideanSpace ℝ (Fin 2) → ℝ)
    {k : EuclideanSpace ℝ (Fin 2)} (hk : k ≠ 0) :
    ∀ᶠ γ in 𝓝 (γ₀ : ℂ), ∀ (S : Finset ℤ), S.Nonempty →
      ∃ φ : CircleSobolev 2 ℂ, φ ≠ 0 ∧ (∀ n ∉ S, φ.coeff n = 0) ∧
        ∃ n ∉ S, (spatialConfinedOp v₀ F hF hΓ γ₀ K (0, γ) k φ).coeff n ≠ 0 := by
  filter_upwards [coeff_spatialConfinedOp_zero_h_single_neighbors_ne_zero
    hv₀ F hF hΓ γ₀ K hk] with γ hne S hS
  let m : ℤ := S.max' hS
  have hm_mem : m ∈ S := S.max'_mem hS
  have hm1_not : m + 1 ∉ S := fun hmem ↦ by
    have hle := S.le_max' (m + 1) hmem
    omega
  refine ⟨CircleSobolev.single m 1, ?_, fun n hn ↦ ?_, m + 1, hm1_not, (hne m).1⟩
  · intro h0
    have hc : (CircleSobolev.single (s := 2) m (1 : ℂ)).coeff m = (0 : CircleSobolev 2 ℂ).coeff m :=
      congrArg (fun u ↦ u.coeff m) h0
    simp [CircleSobolev.coeff_single] at hc
  · have hnm : n ≠ m := fun h ↦ hn (h ▸ hm_mem)
    simp [CircleSobolev.coeff_single, hnm]

/-- Furthermore, at `v₀ ≠ 0, k ≠ 0`, `spatialConfinedOp` at `h = 0` admits no nonzero
finitely-supported Fourier eigenfunction (`φ = 0` whenever `φ` is supported in a finite mode set
`S` and `L_0(k) φ = μ • φ`). -/
theorem eq_zero_of_finset_supp_eigenvec_spatialConfinedOp {v₀ : ℝ} (hv₀ : v₀ ≠ 0) (F : ℝ)
    (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (γ₀ : ℝ) (K : EuclideanSpace ℝ (Fin 2) → ℝ)
    {k : EuclideanSpace ℝ (Fin 2)} (hk : k ≠ 0) :
    ∀ᶠ γ in 𝓝 (γ₀ : ℂ), ∀ (S : Finset ℤ) (φ : CircleSobolev 2 ℂ) (μ : ℂ),
      (∀ n ∉ S, φ.coeff n = 0) →
      spatialConfinedOp v₀ F hF hΓ γ₀ K (0, γ) k φ =
        μ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) φ →
      φ = 0 := by
  have ⟨hkm, _⟩ := complex_wavevec_ne_zero hk
  have hv₀c : -(Complex.I * (v₀ : ℂ) / 2) ≠ 0 := by
    simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hv₀]
  filter_upwards [coeff_spatialConfinedOp_zero_h v₀ F hF hΓ γ₀ K k] with γ hcoeff S φ μ hsupp heig
  by_contra hφ
  have hex : ∃ m₀ : ℤ, φ.coeff m₀ ≠ 0 := by
    by_contra! hall
    exact hφ (CircleSobolev.coeff_injective (funext fun n ↦ hall n))
  rcases hex with ⟨m₀, hm₀⟩
  let S' : Finset ℤ := S.filter fun n ↦ φ.coeff n ≠ 0
  have hm₀_mem : m₀ ∈ S' := Finset.mem_filter.mpr ⟨by by_contra h; exact hm₀ (hsupp m₀ h), hm₀⟩
  let M : ℤ := S'.max' ⟨m₀, hm₀_mem⟩
  have hM_ne : φ.coeff M ≠ 0 := (Finset.mem_filter.mp (S'.max'_mem ⟨m₀, hm₀_mem⟩)).2
  have hgt_zero : ∀ r : ℤ, M < r → φ.coeff r = 0 := fun r hr ↦ by
    by_contra hr_ne
    have hr_S : r ∈ S := by by_contra h; exact hr_ne (hsupp r h)
    have hle := S'.le_max' r (Finset.mem_filter.mpr ⟨hr_S, hr_ne⟩)
    omega
  have hM1 : φ.coeff (M + 1) = 0 := hgt_zero (M + 1) (by omega)
  have hM2 : φ.coeff (M + 2) = 0 := hgt_zero (M + 2) (by omega)
  have lhs_eq : (spatialConfinedOp v₀ F hF hΓ γ₀ K (0, γ) k φ).coeff (M + 1) = 0 := by
    rw [heig, CircleSobolev.coeff_smul, Pi.smul_apply, CircleSobolev.coeff_inclusion, smul_eq_mul,
      hM1, mul_zero]
  rw [hcoeff φ (M + 1), add_sub_cancel_right, show M + 1 + 1 = M + 2 by omega, hM1, hM2] at lhs_eq
  simp only [mul_zero, add_zero, sub_zero] at lhs_eq
  exact mul_ne_zero hv₀c (mul_ne_zero hkm hM_ne) lhs_eq

private def spatialDerivMulC1OpCLM :
    (C(AddCircle (2 * π), ℂ) × C(AddCircle (2 * π), ℂ)) →L[ℂ]
      (CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 0 ℂ) :=
  (((ContinuousLinearMap.compL ℂ (CircleSobolev 2 ℂ) (CircleSobolev 1 ℂ)
      (CircleSobolev 0 ℂ)).flip
    (CircleSobolev.inclusion (by norm_num : (1 : ℝ) ≤ 2))).comp mulContToH0).comp
      (ContinuousLinearMap.snd ℂ _ _) +
  (((ContinuousLinearMap.compL ℂ (CircleSobolev 2 ℂ) (CircleSobolev 1 ℂ)
      (CircleSobolev 0 ℂ)).flip
    (CircleSobolev.derivative (2 * π) (by norm_num : (1 : ℝ) + 1 ≤ 2))).comp mulContToH0).comp
      (ContinuousLinearMap.fst ℂ _ _)

private theorem spatialDerivMulC1OpCLM_apply
    (q : C(AddCircle (2 * π), ℂ) × C(AddCircle (2 * π), ℂ)) :
    spatialDerivMulC1OpCLM q = derivMulC1Op q.1 q.2 := by
  rw [derivMulC1Op_def]
  rfl

/-- Joint continuity in `(h, γ)` of `spatialConfinedOp` at `(0, γ₀)`. -/
theorem continuousAt_spatialConfinedOp (v₀ F : ℝ) (hF : F ≠ 0) {Γ : ℝ} (hΓ : Γ ≠ 0) (γ₀ : ℝ)
    (K : EuclideanSpace ℝ (Fin 2) → ℝ) (k : EuclideanSpace ℝ (Fin 2)) :
    ContinuousAt (fun p : ℂ × ℂ ↦ spatialConfinedOp v₀ F hF hΓ γ₀ K p k) (0, (γ₀ : ℂ)) := by
  let κ₀ := spatialKernelMass K
  let p₀ : ℂ × ℂ := (0, (γ₀ : ℂ))
  have hdrift : ContinuousAt
      (fun p : ℂ × ℂ ↦
        derivMulC1Op (branchDriftCℂ F hF hΓ κ₀ γ₀ p) (branchDriftDerivCℂ F hF hΓ κ₀ γ₀ p)) p₀ := by
    have hc : ContinuousAt
        (fun p : ℂ × ℂ ↦
          spatialDerivMulC1OpCLM
            (branchDriftCℂ F hF hΓ κ₀ γ₀ p, branchDriftDerivCℂ F hF hΓ κ₀ γ₀ p)) p₀ :=
      spatialDerivMulC1OpCLM.continuous.continuousAt.comp
        ((analyticAt_branchDriftCℂ hF hΓ κ₀ γ₀).continuousAt.prodMk
          (analyticAt_branchDriftDerivCℂ hF hΓ κ₀ γ₀).continuousAt)
    exact hc.congr (Eventually.of_forall fun p ↦ spatialDerivMulC1OpCLM_apply _)
  have hdens : ContinuousAt
      (fun p : ℂ × ℂ ↦
        (derivMulC1Op (branchDensityCℂ F hF hΓ κ₀ γ₀ p)
          (branchDensityDerivCℂ F hF hΓ κ₀ γ₀ p)).comp (spatialModeAlignOp K k 2 2)) p₀ := by
    let postAlign : (CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 0 ℂ) →L[ℂ]
        (CircleSobolev 2 ℂ →L[ℂ] CircleSobolev 0 ℂ) :=
      (ContinuousLinearMap.compL ℂ (CircleSobolev 2 ℂ) (CircleSobolev 2 ℂ)
        (CircleSobolev 0 ℂ)).flip (spatialModeAlignOp K k 2 2)
    have h1 : ContinuousAt
        (fun p : ℂ × ℂ ↦
          spatialDerivMulC1OpCLM
            (branchDensityCℂ F hF hΓ κ₀ γ₀ p, branchDensityDerivCℂ F hF hΓ κ₀ γ₀ p)) p₀ :=
      spatialDerivMulC1OpCLM.continuous.continuousAt.comp
        ((analyticAt_branchDensityCℂ hF hΓ κ₀ γ₀).continuousAt.prodMk
          (analyticAt_branchDensityDerivCℂ hF hΓ κ₀ γ₀).continuousAt)
    exact (postAlign.continuous.continuousAt.comp h1).congr
      (Eventually.of_forall fun p ↦ congrArg postAlign (spatialDerivMulC1OpCLM_apply _))
  have hcont : ContinuousAt
      (fun p : ℂ × ℂ ↦
        (transportOp 0 v₀ k).comp (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2)) -
          derivMulC1Op (branchDriftCℂ F hF hΓ κ₀ γ₀ p) (branchDriftDerivCℂ F hF hΓ κ₀ γ₀ p) +
          p.2 •
            (derivMulC1Op (branchDensityCℂ F hF hΓ κ₀ γ₀ p)
              (branchDensityDerivCℂ F hF hΓ κ₀ γ₀ p)).comp
            (spatialModeAlignOp K k 2 2) +
          (Γ : ℂ) • deriv2Circle20) p₀ :=
    ((continuousAt_const (y := (transportOp 0 v₀ k).comp
        (CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2))).sub hdrift).add
      (continuousAt_snd.smul hdens)).add
      (continuousAt_const (y := (Γ : ℂ) • deriv2Circle20))
  exact hcont.congr (Eventually.of_forall fun p ↦ (spatialConfinedOp_def v₀ F hF hΓ γ₀ K p k).symm)

/-- Small-`h` Kato reduction obstruction for fixed finite mode truncations (`sec:spatial`):
for `v₀ ≠ 0`, `k ≠ 0`, and any nonempty finite Fourier mode set `S`, every `(h, γ)` sufficiently
close to `(0, γ₀)` (including `h ≠ 0`) fails to leave the `S`-supported subspace invariant under
`spatialConfinedOp`. -/
theorem not_finset_invariant_spatialConfinedOp_nhds {v₀ : ℝ} (hv₀ : v₀ ≠ 0) (F : ℝ) (hF : F ≠ 0)
    {Γ : ℝ} (hΓ : Γ ≠ 0) (γ₀ : ℝ) (K : EuclideanSpace ℝ (Fin 2) → ℝ)
    {k : EuclideanSpace ℝ (Fin 2)} (hk : k ≠ 0) (S : Finset ℤ) (hS : S.Nonempty) :
    ∀ᶠ p in 𝓝 (0, (γ₀ : ℂ)),
      ∃ φ : CircleSobolev 2 ℂ, φ ≠ 0 ∧ (∀ n ∉ S, φ.coeff n = 0) ∧
        ∃ n ∉ S, (spatialConfinedOp v₀ F hF hΓ γ₀ K p k φ).coeff n ≠ 0 := by
  let m : ℤ := S.max' hS
  have hm_mem : m ∈ S := S.max'_mem hS
  have hm1_not : m + 1 ∉ S := fun hmem ↦ by
    have hle := S.le_max' (m + 1) hmem
    omega
  let φ : CircleSobolev 2 ℂ := CircleSobolev.single m 1
  have hφ_ne : φ ≠ 0 := by
    intro h0
    have hc : φ.coeff m = (0 : CircleSobolev 2 ℂ).coeff m := congrArg (fun u ↦ u.coeff m) h0
    simp [φ, CircleSobolev.coeff_single] at hc
  have hφ_supp : ∀ n ∉ S, φ.coeff n = 0 := fun n hn ↦ by
    have hnm : n ≠ m := fun h ↦ hn (h ▸ hm_mem)
    simp [φ, CircleSobolev.coeff_single, hnm]
  have hcont : ContinuousAt
      (fun p : ℂ × ℂ ↦ (spatialConfinedOp v₀ F hF hΓ γ₀ K p k φ).coeff (m + 1)) (0, (γ₀ : ℂ)) := by
    have hc := (CircleSobolev.coeffCLM (s := 0) (m + 1)).continuous.continuousAt.comp
      (((ContinuousLinearMap.apply ℂ (CircleSobolev 0 ℂ) φ).continuous.continuousAt).comp
        (continuousAt_spatialConfinedOp v₀ F hF hΓ γ₀ K k))
    exact hc.congr (Eventually.of_forall fun p ↦ by
      simp only [Function.comp_apply, ContinuousLinearMap.apply_apply,
        CircleSobolev.coeffCLM_apply])
  have hne0 : (spatialConfinedOp v₀ F hF hΓ γ₀ K (0, (γ₀ : ℂ)) k φ).coeff (m + 1) ≠ 0 :=
    ((coeff_spatialConfinedOp_zero_h_single_neighbors_ne_zero hv₀ F hF hΓ γ₀ K hk).self_of_nhds m).1
  filter_upwards [hcont.eventually_ne hne0] with p hp
  exact ⟨φ, hφ_ne, hφ_supp, m + 1, hm1_not, hp⟩

/-! ### Part 4: Concrete intended-domain non-vacuity witnesses -/

private theorem wavevec_unit_x_ne_zero : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 := by
  intro h0
  have h00 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
  norm_num at h00

/-- Concrete intended-domain non-vacuity witness instantiating `spatialLinearisedPDE_planeWave` at
`(v₀, F, Γ, R, k) = (1, 1, 1, 1, !₂[1, 0])`, `γ₀ = 2`, `K = diskIndicatorKernel 1`, and
`φ = CircleSobolev.single 1 1`, exhibiting nontrivial `φ` and `k`, an explicit nonzero real
confinement parameter `h ≠ 0`, and the full neighborhood statement around `(0, 2)`. -/
theorem nonvacuity_spatialLinearisedPDE_planeWave :
    CircleSobolev.single (s := 3) (1 : ℤ) (1 : ℂ) ≠ 0 ∧
      (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 ∧
      (∃ h : ℝ, h ≠ 0 ∧
        ∃ ψ : C(AddCircle (2 * π), ℂ),
          CircleSobolev.ofContinuousMap (2 * π) ψ =
            spatialConfinedOp 1 1 (one_ne_zero : (1 : ℝ) ≠ 0) (one_ne_zero : (1 : ℝ) ≠ 0) 2
              (diskIndicatorKernel 1) ((h : ℂ), (2 : ℂ)) !₂[1, 0]
              (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3)
                (CircleSobolev.single 1 1)) ∧
          ∀ (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ),
            spatialLinearisedPDE 1 1 (one_ne_zero : (1 : ℝ) ≠ 0) (one_ne_zero : (1 : ℝ) ≠ 0) 2
                (diskIndicatorKernel 1) ((h : ℂ), (2 : ℂ))
                (fun x' θ' ↦ Complex.exp (Complex.I * (⟪!₂[1, 0], x'⟫ : ℂ)) *
                  CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3)
                    (CircleSobolev.single 1 1) θ')
                x θ =
              Complex.exp (Complex.I * (⟪!₂[1, 0], x⟫ : ℂ)) * ψ (θ : AddCircle (2 * π))) ∧
      (∀ᶠ p in 𝓝 ((0 : ℂ), (2 : ℂ)),
        ∃ ψ : C(AddCircle (2 * π), ℂ),
          CircleSobolev.ofContinuousMap (2 * π) ψ =
            spatialConfinedOp 1 1 (one_ne_zero : (1 : ℝ) ≠ 0) (one_ne_zero : (1 : ℝ) ≠ 0) 2
              (diskIndicatorKernel 1) p !₂[1, 0]
              (CircleSobolev.inclusion (by norm_num : (2 : ℝ) ≤ 3)
                (CircleSobolev.single 1 1)) ∧
          ∀ (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ),
            spatialLinearisedPDE 1 1 (one_ne_zero : (1 : ℝ) ≠ 0) (one_ne_zero : (1 : ℝ) ≠ 0) 2
                (diskIndicatorKernel 1) p
                (fun x' θ' ↦ Complex.exp (Complex.I * (⟪!₂[1, 0], x'⟫ : ℂ)) *
                  CircleSobolev.toContinuousMap (2 * π) (by norm_num : (1 : ℝ) / 2 < 3)
                    (CircleSobolev.single 1 1) θ')
                x θ =
              Complex.exp (Complex.I * (⟪!₂[1, 0], x⟫ : ℂ)) * ψ (θ : AddCircle (2 * π))) := by
  have hφ : (CircleSobolev.single (s := 3) (1 : ℤ) (1 : ℂ)) ≠ 0 := by
    intro h0
    have hc := congrArg (fun u : CircleSobolev 3 ℂ ↦ u.coeff 1) h0
    simp [CircleSobolev.coeff_single] at hc
  have hP := spatialLinearisedPDE_planeWave 1 1 (one_ne_zero : (1 : ℝ) ≠ 0)
    (one_ne_zero : (1 : ℝ) ≠ 0) 2 (diskIndicatorKernel 1) !₂[1, 0] (CircleSobolev.single 1 1)
  have hcont : ContinuousAt (fun h : ℝ ↦ ((h : ℂ), (2 : ℂ))) 0 :=
    (Complex.continuous_ofReal.prodMk continuous_const).continuousAt
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hcont.tendsto.eventually hP)
  have hdist : dist (ε / 2) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith
  exact ⟨hφ, wavevec_unit_x_ne_zero, ⟨ε / 2, (half_pos hε).ne', hball hdist⟩, hP⟩

/-- Concrete intended-domain non-vacuity witness jointly instantiating
`norm_spatialKernelHat_diskIndicatorKernel_lt_mass`, `not_finset_invariant_spatialConfinedOp`, and
`eq_zero_of_finset_supp_eigenvec_spatialConfinedOp` at `(v₀, F, Γ, R, k) = (1, 1, 1, 1, !₂[1, 0])`
and `γ₀ = 2`. -/
theorem nonvacuity_not_finset_invariant_spatialConfinedOp :
    (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) ≠ 0 ∧
      spatialKernelMass (diskIndicatorKernel 1) = π ∧
      ‖spatialKernelHat (diskIndicatorKernel 1) !₂[1, 0]‖ <
        spatialKernelMass (diskIndicatorKernel 1) ∧
      (∀ (S : Finset ℤ), S.Nonempty →
        ∃ φ : CircleSobolev 2 ℂ, φ ≠ 0 ∧ (∀ n ∉ S, φ.coeff n = 0) ∧
          ∃ n ∉ S,
            (spatialConfinedOp 1 1 (one_ne_zero : (1 : ℝ) ≠ 0) (one_ne_zero : (1 : ℝ) ≠ 0) 2
              (diskIndicatorKernel 1) (0, 2) !₂[1, 0] φ).coeff n ≠ 0) ∧
      (∀ (S : Finset ℤ) (φ : CircleSobolev 2 ℂ) (μ : ℂ),
        (∀ n ∉ S, φ.coeff n = 0) →
        spatialConfinedOp 1 1 (one_ne_zero : (1 : ℝ) ≠ 0) (one_ne_zero : (1 : ℝ) ≠ 0) 2
          (diskIndicatorKernel 1) (0, 2) !₂[1, 0] φ =
          μ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) φ →
        φ = 0) ∧
      (∀ᶠ γ in 𝓝 (2 : ℂ),
        (∀ (S : Finset ℤ), S.Nonempty →
          ∃ φ : CircleSobolev 2 ℂ, φ ≠ 0 ∧ (∀ n ∉ S, φ.coeff n = 0) ∧
            ∃ n ∉ S,
              (spatialConfinedOp 1 1 (one_ne_zero : (1 : ℝ) ≠ 0) (one_ne_zero : (1 : ℝ) ≠ 0) 2
                (diskIndicatorKernel 1) (0, γ) !₂[1, 0] φ).coeff n ≠ 0) ∧
        (∀ (S : Finset ℤ) (φ : CircleSobolev 2 ℂ) (μ : ℂ),
          (∀ n ∉ S, φ.coeff n = 0) →
          spatialConfinedOp 1 1 (one_ne_zero : (1 : ℝ) ≠ 0) (one_ne_zero : (1 : ℝ) ≠ 0) 2
            (diskIndicatorKernel 1) (0, γ) !₂[1, 0] φ =
            μ • CircleSobolev.inclusion (by norm_num : (0 : ℝ) ≤ 2) φ →
          φ = 0)) := by
  have hmass : spatialKernelMass (diskIndicatorKernel 1) = π := by
    simpa using spatialKernelMass_diskIndicatorKernel (by norm_num : (0 : ℝ) ≤ 1)
  have hhat : ‖spatialKernelHat (diskIndicatorKernel 1) !₂[1, 0]‖ <
      spatialKernelMass (diskIndicatorKernel 1) :=
    norm_spatialKernelHat_diskIndicatorKernel_lt_mass (by norm_num : (0 : ℝ) < 1)
      wavevec_unit_x_ne_zero
  have hnoInv := not_finset_invariant_spatialConfinedOp (one_ne_zero : (1 : ℝ) ≠ 0) 1
    (one_ne_zero : (1 : ℝ) ≠ 0) (one_ne_zero : (1 : ℝ) ≠ 0) 2 (diskIndicatorKernel 1)
    wavevec_unit_x_ne_zero
  have hnoEig := eq_zero_of_finset_supp_eigenvec_spatialConfinedOp (one_ne_zero : (1 : ℝ) ≠ 0) 1
    (one_ne_zero : (1 : ℝ) ≠ 0) (one_ne_zero : (1 : ℝ) ≠ 0) 2 (diskIndicatorKernel 1)
    wavevec_unit_x_ne_zero
  exact ⟨wavevec_unit_x_ne_zero, hmass, hhat, hnoInv.self_of_nhds, hnoEig.self_of_nhds,
    hnoInv.and hnoEig⟩

/-- Concrete nonzero-`h` non-vacuity witness for `not_finset_invariant_spatialConfinedOp_nhds`
on any nonempty finite mode truncation `S`. -/
theorem nonvacuity_not_finset_invariant_spatialConfinedOp_nonzero_h
    (S : Finset ℤ) (hS : S.Nonempty) :
    ∃ h : ℝ, h ≠ 0 ∧ ∃ φ : CircleSobolev 2 ℂ, φ ≠ 0 ∧ (∀ n ∉ S, φ.coeff n = 0) ∧
      ∃ n ∉ S,
        (spatialConfinedOp 1 1 (one_ne_zero : (1 : ℝ) ≠ 0) (one_ne_zero : (1 : ℝ) ≠ 0) 2
          (diskIndicatorKernel 1) ((h : ℂ), (2 : ℂ)) !₂[1, 0] φ).coeff n ≠ 0 := by
  have hP := not_finset_invariant_spatialConfinedOp_nhds (one_ne_zero : (1 : ℝ) ≠ 0) 1
    (one_ne_zero : (1 : ℝ) ≠ 0) (one_ne_zero : (1 : ℝ) ≠ 0) 2 (diskIndicatorKernel 1)
    wavevec_unit_x_ne_zero S hS
  have hcont : ContinuousAt (fun h : ℝ ↦ ((h : ℂ), (2 : ℂ))) 0 :=
    (Complex.continuous_ofReal.prodMk continuous_const).continuousAt
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (hcont.tendsto.eventually hP)
  have hdist : dist (ε / 2) 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_pos (half_pos hε)]
    linarith
  exact ⟨ε / 2, (half_pos hε).ne', hball hdist⟩

end Papers.arxiv_2603_18185
