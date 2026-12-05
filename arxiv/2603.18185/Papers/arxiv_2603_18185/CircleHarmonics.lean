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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Mathlib.Topology.Instances.AddCircle.Real

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Trigonometric Harmonics and Fourier Moments on `AddCircle (2 * π)`

Shared `2π`-periodic trigonometric harmonics (`circleCos`, `circleSin`), cosine/sine Fourier moments
(`cosMoment`, `sinMoment`), derivative helpers, and `L²(AddCircle (2 * π))` orthogonality relations
used throughout the formalization of `arXiv:2603.18185v1`.

## Main declarations

* `Papers.«arxiv-2603.18185».circleCos`, `Papers.«arxiv-2603.18185».circleSin`: continuous
  `2π`-periodic harmonics `θ ↦ cos (k * θ)` and `θ ↦ sin (k * θ)` on `AddCircle (2 * π)`.
* `Papers.«arxiv-2603.18185».cosMoment`, `Papers.«arxiv-2603.18185».sinMoment`: angular cosine
  and sine Fourier moments `∫ cos(kθ) ρ(θ) dθ` and `∫ sin(kθ) ρ(θ) dθ`.
* `Papers.«arxiv-2603.18185».integral_circleCos_mul_circleCos`,
  `Papers.«arxiv-2603.18185».integral_circleSin_mul_circleSin`,
  `Papers.«arxiv-2603.18185».integral_circleCos_mul_circleSin`: exact orthogonality identities.

## Source correspondence

* Supports `main_draft.tex` (`arXiv:2603.18185v1`) Sections 2–5.

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology

namespace Papers.arxiv_2603_18185

local instance instFactTwoPiPos : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

theorem periodic_cos_int_mul (k : ℤ) :
    Function.Periodic (fun θ : ℝ ↦ Real.cos ((k : ℝ) * θ)) (2 * π) := fun θ ↦ by
  dsimp only
  rw [mul_add, Real.cos_add_int_mul_two_pi]

theorem periodic_sin_int_mul (k : ℤ) :
    Function.Periodic (fun θ : ℝ ↦ Real.sin ((k : ℝ) * θ)) (2 * π) := fun θ ↦ by
  dsimp only
  rw [mul_add, Real.sin_add_int_mul_two_pi]

/-- Periodic lift of `θ ↦ cos (k * θ)` onto `AddCircle (2 * π)`. -/
def circleCos (k : ℤ) : C(AddCircle (2 * π), ℝ) where
  toFun := (periodic_cos_int_mul k).lift
  continuous_toFun := continuous_coinduced_dom.mpr <| by
    change Continuous fun θ : ℝ ↦ (periodic_cos_int_mul k).lift (θ : AddCircle (2 * π))
    simp only [Function.Periodic.lift_coe]
    fun_prop

/-- Periodic lift of `θ ↦ sin (k * θ)` onto `AddCircle (2 * π)`. -/
def circleSin (k : ℤ) : C(AddCircle (2 * π), ℝ) where
  toFun := (periodic_sin_int_mul k).lift
  continuous_toFun := continuous_coinduced_dom.mpr <| by
    change Continuous fun θ : ℝ ↦ (periodic_sin_int_mul k).lift (θ : AddCircle (2 * π))
    simp only [Function.Periodic.lift_coe]
    fun_prop

@[simp]
theorem circleCos_coe (k : ℤ) (θ : ℝ) : circleCos k (θ : AddCircle (2 * π)) = Real.cos (k * θ) :=
  (periodic_cos_int_mul k).lift_coe θ

@[simp]
theorem circleSin_coe (k : ℤ) (θ : ℝ) : circleSin k (θ : AddCircle (2 * π)) = Real.sin (k * θ) :=
  (periodic_sin_int_mul k).lift_coe θ

@[simp]
theorem abs_circleCos_le_one (k : ℤ) (θ : AddCircle (2 * π)) : |circleCos k θ| ≤ 1 := by
  induction θ using QuotientAddGroup.induction_on with | H x =>
  rw [circleCos_coe]
  exact Real.abs_cos_le_one _

@[simp]
theorem abs_circleSin_le_one (k : ℤ) (θ : AddCircle (2 * π)) : |circleSin k θ| ≤ 1 := by
  induction θ using QuotientAddGroup.induction_on with | H x =>
  rw [circleSin_coe]
  exact Real.abs_sin_le_one _

theorem circleCos_sub (k : ℤ) (θ θ' : AddCircle (2 * π)) :
    circleCos k (θ - θ') = circleCos k θ * circleCos k θ' + circleSin k θ * circleSin k θ' := by
  induction θ using QuotientAddGroup.induction_on with | H x =>
  induction θ' using QuotientAddGroup.induction_on with | H y =>
  rw [← QuotientAddGroup.mk_sub, circleCos_coe, circleCos_coe, circleCos_coe,
    circleSin_coe, circleSin_coe, mul_sub]
  exact Real.cos_sub _ _

theorem circleSin_sub (k : ℤ) (θ θ' : AddCircle (2 * π)) :
    circleSin k (θ - θ') = circleSin k θ * circleCos k θ' - circleCos k θ * circleSin k θ' := by
  induction θ using QuotientAddGroup.induction_on with | H x =>
  induction θ' using QuotientAddGroup.induction_on with | H y =>
  rw [← QuotientAddGroup.mk_sub, circleSin_coe, circleSin_coe, circleCos_coe,
    circleCos_coe, circleSin_coe, mul_sub]
  exact Real.sin_sub _ _

@[simp]
theorem circleCos_add_pi (k : ℤ) (θ : AddCircle (2 * π)) :
    circleCos k (θ + (π : AddCircle (2 * π))) = (-1 : ℝ) ^ k * circleCos k θ := by
  induction θ using QuotientAddGroup.induction_on with | H x =>
  rw [← QuotientAddGroup.mk_add, circleCos_coe, circleCos_coe, mul_add, Real.cos_add_int_mul_pi]

@[simp]
theorem circleSin_add_pi (k : ℤ) (θ : AddCircle (2 * π)) :
    circleSin k (θ + (π : AddCircle (2 * π))) = (-1 : ℝ) ^ k * circleSin k θ := by
  induction θ using QuotientAddGroup.induction_on with | H x =>
  rw [← QuotientAddGroup.mk_add, circleSin_coe, circleSin_coe, mul_add, Real.sin_add_int_mul_pi]

theorem integral_circleCos_zero :
    ∫ θ : AddCircle (2 * π), circleCos 0 θ = 2 * π := by
  rw [← AddCircle.intervalIntegral_preimage (2 * π) 0]
  simp_rw [zero_add, circleCos_coe]
  simp

theorem integral_circleCos_int {k : ℤ} (hk : k ≠ 0) :
    ∫ θ : AddCircle (2 * π), circleCos k θ = 0 := by
  rw [← AddCircle.intervalIntegral_preimage (2 * π) 0]
  simp_rw [zero_add, circleCos_coe]
  have hkd : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hp : ∀ x ∈ Set.uIcc 0 (2 * π),
      HasDerivAt (fun t : ℝ ↦ Real.sin ((k : ℝ) * t) / (k : ℝ))
        (Real.cos ((k : ℝ) * x)) x := fun x _ ↦
    (((Real.hasDerivAt_sin ((k : ℝ) * x)).comp x
      ((hasDerivAt_id' x).const_mul (k : ℝ))).div_const (k : ℝ)).congr_deriv (by
        field_simp [hkd])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hp
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  have hsin : Real.sin ((k : ℝ) * (2 * π)) = 0 := by
    simpa only [zero_add, Real.sin_zero] using Real.sin_add_int_mul_two_pi 0 k
  simp [hsin]

theorem integral_circleSin_int (k : ℤ) :
    ∫ θ : AddCircle (2 * π), circleSin k θ = 0 := by
  rw [← AddCircle.intervalIntegral_preimage (2 * π) 0]
  simp_rw [zero_add, circleSin_coe]
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · have hkd : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hp : ∀ x ∈ Set.uIcc 0 (2 * π),
        HasDerivAt (fun t : ℝ ↦ -Real.cos ((k : ℝ) * t) / (k : ℝ))
          (Real.sin ((k : ℝ) * x)) x := fun x _ ↦
      ((((Real.hasDerivAt_cos ((k : ℝ) * x)).comp x
        ((hasDerivAt_id' x).const_mul (k : ℝ))).neg).div_const (k : ℝ)).congr_deriv (by
          field_simp [hkd])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hp
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    have hcos : Real.cos ((k : ℝ) * (2 * π)) = 1 := by
      simpa only [zero_add, Real.cos_zero] using Real.cos_add_int_mul_two_pi 0 k
    simp [hcos]

theorem integral_circleSin_sub_left (k : ℤ) (θ : AddCircle (2 * π)) :
    ∫ θ' : AddCircle (2 * π), circleSin k (θ - θ') = 0 := by
  simp_rw [circleSin_sub, integral_sub
    (((circleCos k).continuous.const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (((circleSin k).continuous.const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)),
    integral_const_mul]
  rcases eq_or_ne k 0 with rfl | hk
  · have h0 : ∀ x, circleSin 0 x = 0 := fun x ↦ by
      induction x using QuotientAddGroup.induction_on with | H y => simp
    simp [h0]
  · simp [integral_circleCos_int hk, integral_circleSin_int]

private theorem circleCos_mul_circleCos_eq (m n : ℤ) :
    (fun θ : AddCircle (2 * π) ↦ circleCos m θ * circleCos n θ) =
      fun θ ↦ (circleCos (m + n) θ + circleCos (m - n) θ) / 2 := by
  ext θ
  induction θ using QuotientAddGroup.induction_on with | H x =>
  simp only [circleCos_coe, Int.cast_add, Int.cast_sub, add_mul, sub_mul]
  linarith [Real.cos_add (m * x) (n * x), Real.cos_sub (m * x) (n * x)]

private theorem circleSin_mul_circleSin_eq (m n : ℤ) :
    (fun θ : AddCircle (2 * π) ↦ circleSin m θ * circleSin n θ) =
      fun θ ↦ (circleCos (m - n) θ - circleCos (m + n) θ) / 2 := by
  ext θ
  induction θ using QuotientAddGroup.induction_on with | H x =>
  simp only [circleSin_coe, circleCos_coe, Int.cast_add, Int.cast_sub, add_mul, sub_mul]
  linarith [Real.cos_add (m * x) (n * x), Real.cos_sub (m * x) (n * x)]

private theorem circleCos_mul_circleSin_eq (m n : ℤ) :
    (fun θ : AddCircle (2 * π) ↦ circleCos m θ * circleSin n θ) =
      fun θ ↦ (circleSin (m + n) θ - circleSin (m - n) θ) / 2 := by
  ext θ
  induction θ using QuotientAddGroup.induction_on with | H x =>
  simp only [circleCos_coe, circleSin_coe, Int.cast_add, Int.cast_sub, add_mul, sub_mul]
  linarith [Real.sin_add (m * x) (n * x), Real.sin_sub (m * x) (n * x)]

private theorem integral_circleCos_self_zero (k : ℤ) :
    (if k = 0 then (2 * π : ℝ) else 0) = ∫ θ : AddCircle (2 * π), circleCos k θ := by
  split_ifs with h
  · subst h
    exact integral_circleCos_zero.symm
  · exact (integral_circleCos_int h).symm

theorem integral_circleCos_mul_circleCos {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∫ θ : AddCircle (2 * π), circleCos m θ * circleCos n θ =
      if m = n then π else 0 := by
  rw [circleCos_mul_circleCos_eq, integral_div,
    integral_add ((circleCos _).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((circleCos _).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
  have hadd : (m : ℤ) + n ≠ 0 := by omega
  rw [integral_circleCos_int hadd, zero_add, ← integral_circleCos_self_zero ((m : ℤ) - n)]
  split_ifs with h1 h2 h2
  · ring
  · omega
  · omega
  · ring

theorem integral_circleSin_mul_circleSin {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    ∫ θ : AddCircle (2 * π), circleSin m θ * circleSin n θ =
      if m = n then π else 0 := by
  rw [circleSin_mul_circleSin_eq, integral_div,
    integral_sub ((circleCos _).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((circleCos _).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
  have hadd : (m : ℤ) + n ≠ 0 := by omega
  rw [integral_circleCos_int hadd, sub_zero, ← integral_circleCos_self_zero ((m : ℤ) - n)]
  split_ifs with h1 h2 h2
  · ring
  · omega
  · omega
  · ring

theorem integral_circleCos_mul_circleSin (m n : ℤ) :
    ∫ θ : AddCircle (2 * π), circleCos m θ * circleSin n θ = 0 := by
  rw [circleCos_mul_circleSin_eq, integral_div,
    integral_sub ((circleSin _).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))
      ((circleSin _).continuous.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)),
    integral_circleSin_int, integral_circleSin_int, sub_zero, zero_div]

/-- Angular cosine Fourier moment `r_{k,c} = ∫_0^{2π} cos(kθ) ρ(θ) dθ`. -/
def cosMoment (k : ℤ) (ρ : AddCircle (2 * π) → ℝ) : ℝ :=
  ∫ θ : AddCircle (2 * π), circleCos k θ * ρ θ

/-- Angular sine Fourier moment `r_{k,s} = ∫_0^{2π} sin(kθ) ρ(θ) dθ`. -/
def sinMoment (k : ℤ) (ρ : AddCircle (2 * π) → ℝ) : ℝ :=
  ∫ θ : AddCircle (2 * π), circleSin k θ * ρ θ

theorem cosMoment_def (k : ℤ) (ρ : AddCircle (2 * π) → ℝ) :
    cosMoment k ρ = ∫ θ : AddCircle (2 * π), circleCos k θ * ρ θ := rfl

theorem sinMoment_def (k : ℤ) (ρ : AddCircle (2 * π) → ℝ) :
    sinMoment k ρ = ∫ θ : AddCircle (2 * π), circleSin k θ * ρ θ := rfl

theorem cosMoment_eq_intervalIntegral (k : ℤ) (ρ : AddCircle (2 * π) → ℝ) :
    cosMoment k ρ = ∫ θ in (0 : ℝ)..(2 * π), Real.cos (k * θ) * ρ (θ : AddCircle (2 * π)) := by
  rw [cosMoment_def, ← AddCircle.intervalIntegral_preimage (2 * π) 0, zero_add]
  simp_rw [circleCos_coe]

theorem sinMoment_eq_intervalIntegral (k : ℤ) (ρ : AddCircle (2 * π) → ℝ) :
    sinMoment k ρ = ∫ θ in (0 : ℝ)..(2 * π), Real.sin (k * θ) * ρ (θ : AddCircle (2 * π)) := by
  rw [sinMoment_def, ← AddCircle.intervalIntegral_preimage (2 * π) 0, zero_add]
  simp_rw [circleSin_coe]

theorem hasDerivAt_sin_nat_mul (k : ℕ) (θ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.sin ((k : ℝ) * x)) ((k : ℝ) * Real.cos ((k : ℝ) * θ)) θ :=
  ((Real.hasDerivAt_sin ((k : ℝ) * θ)).comp θ
    ((hasDerivAt_id' θ).const_mul (k : ℝ))).congr_deriv (by ring)

theorem hasDerivAt_cos_nat_mul (k : ℕ) (θ : ℝ) :
    HasDerivAt (fun x : ℝ ↦ Real.cos ((k : ℝ) * x)) (-(k : ℝ) * Real.sin ((k : ℝ) * θ)) θ :=
  ((Real.hasDerivAt_cos ((k : ℝ) * θ)).comp θ
    ((hasDerivAt_id' θ).const_mul (k : ℝ))).congr_deriv (by ring)

end Papers.arxiv_2603_18185
