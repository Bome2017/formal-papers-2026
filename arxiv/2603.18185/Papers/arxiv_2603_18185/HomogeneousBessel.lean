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

public import PaperLib.Analysis.Fourier.RadialBessel
public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Papers.arxiv_2603_18185.CircleHarmonics
public import Papers.arxiv_2603_18185.Model

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linearised Alignment, Bessel Factors, and Critical Thresholds (`h = 0`)

Formalization of Sections 3.1, 3.2, and 3.4 of Bertoli, Goddard, and Pavliotis
(`arXiv:2603.18185v1`) under standard Lean axioms:

* Section 3.1 (`subsec:linearisation`): angular harmonic selection (`eq:angular-selection`,
  `integral_sin_sub_mul_fourier`), disk Bessel factor `S_R(|k|) = 2 J₁(|k| R) / (|k| R)`
  (`eq:bessel-factor`, `diskBesselFactor`, `integral_closedBall_cexp_inner`,
  `diskBesselFactor_lt_one`, `diskBesselFactor_eq_one_iff`), and Gâteaux linearisation of all four
  `AlignmentNormalisation` variants around `ρ₀ = 1 / (2π)` (`linearisedAlignment`,
  `hasDerivAt_alignmentInteraction_uniform`, `linearisedAlignmentC_fourierMode`).
* Section 3.2 (`subsec:thresholds`, Table 1): alignment prefactors `linearisedPrefactor` and 2D
  critical thresholds `criticalCoupling2D` (`2Γ`, `2Γ / (π R²)`, `2Γ / (π R²)`, `Γ / π`).
* Section 3.4 (`subsec:numerics-h0`): 1D interval Fourier factor `intervalBesselFactor1D` (`sinc`)
  and 1D critical thresholds `criticalCoupling1D` (`2Γ`, `Γ / R`, `Γ / R`, `Γ / π`).

## Source correspondence

* `main_draft.tex` (lines 295–419, 475–567), `arXiv:2603.18185v1`.

## Formalization notes

None for Sections 3.1a–3.1c, 3.2, and 3.4 (see `HomogeneousReference.lean` for Section 3.1d and
3.3).
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Filter
open scoped Topology RealInnerProductSpace

namespace Papers.arxiv_2603_18185

local instance instFactTwoPiPosHomBessel : Fact (0 < 2 * π) := ⟨Real.two_pi_pos⟩

/-! ### Section 3.1a: Angular harmonic selection (`eq:angular-selection`) -/

theorem fourier_two_pi_coe_apply (m : ℤ) (θ : ℝ) :
    fourier (T := 2 * π) m (θ : AddCircle (2 * π)) =
      Complex.exp (Complex.I * (m : ℂ) * θ) := by
  rw [fourier_coe_apply]; congr 1
  have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp [hpi]

theorem fourier_two_pi_eq (m : ℤ) (θ : AddCircle (2 * π)) :
    fourier (T := 2 * π) m θ = (circleCos m θ : ℂ) + (circleSin m θ : ℂ) * Complex.I := by
  induction θ using QuotientAddGroup.induction_on with | H t =>
  rw [fourier_two_pi_coe_apply, circleCos_coe, circleSin_coe,
    show Complex.I * (m : ℂ) * t = ((m * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]

theorem circleSin_one_eq_fourier (θ : AddCircle (2 * π)) :
    (circleSin 1 θ : ℂ) =
      (fourier (T := 2 * π) 1 θ - fourier (T := 2 * π) (-1) θ) / (2 * Complex.I) := by
  induction θ using QuotientAddGroup.induction_on with | H t =>
  rw [fourier_two_pi_eq 1, fourier_two_pi_eq (-1), circleCos_coe, circleCos_coe,
    circleSin_coe, circleSin_coe]
  simp only [Int.cast_one, Int.cast_neg, one_mul, neg_mul, Real.cos_neg, Real.sin_neg,
    Complex.ofReal_neg]
  field_simp [Complex.I_ne_zero]; ring

private theorem integral_cexp_I_mul {c : ℝ} (hc : c ≠ 0) (a b : ℝ) :
    ∫ s in a..b, Complex.exp (Complex.I * (c : ℂ) * s) =
      (Complex.I * (c : ℂ))⁻¹ *
        (Complex.exp (Complex.I * (c : ℂ) * b) - Complex.exp (Complex.I * (c : ℂ) * a)) := by
  have hic : Complex.I * (c : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hc)
  have hp : ∀ s ∈ Set.uIcc a b,
      HasDerivAt (fun t : ℝ ↦ (Complex.I * (c : ℂ))⁻¹ *
        Complex.exp (Complex.I * (c : ℂ) * t)) (Complex.exp (Complex.I * (c : ℂ) * s)) s :=
    fun s _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (c : ℂ) * (t : ℂ)) (Complex.I * (c : ℂ)) s :=
        by simpa using (Complex.ofRealCLM.hasDerivAt (x := s)).const_mul (Complex.I * (c : ℂ))
      exact (hlin.cexp.const_mul (Complex.I * (c : ℂ))⁻¹).congr_deriv (by
        rw [mul_comm (Complex.exp _), ← mul_assoc, inv_mul_cancel₀ hic, one_mul])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hp
    ((by fun_prop : Continuous fun t : ℝ ↦
      Complex.exp (Complex.I * (c : ℂ) * t)).intervalIntegrable _ _), mul_sub]

theorem integral_fourier_two_pi (k : ℤ) :
    ∫ θ : AddCircle (2 * π), fourier (T := 2 * π) k θ = if k = 0 then (2 * π : ℂ) else 0 := by
  rw [← AddCircle.intervalIntegral_preimage (2 * π) 0, zero_add]
  simp_rw [fourier_two_pi_coe_apply]
  rcases eq_or_ne k 0 with rfl | hk
  · simp [Complex.real_smul]
  · simp_rw [← Complex.ofReal_intCast]
    rw [integral_cexp_I_mul (Int.cast_ne_zero.mpr hk) 0 (2 * π)]
    have hexp : Complex.exp (Complex.I * (k : ℂ) * (2 * (π : ℂ))) = 1 := by
      rw [show Complex.I * (k : ℂ) * (2 * (π : ℂ)) =
          (k : ℂ) * (2 * Real.pi * Complex.I) by ring,
        Complex.exp_int_mul_two_pi_mul_I]
    simp [hk, hexp]

/-- Angular selection identity (`eq:angular-selection`):
`∫_0^{2π} sin(θ - θ') e^{i m θ'} dθ'` equals `-i π e^{iθ}` (`m = 1`), `i π e^{-iθ}` (`m = -1`),
and `0` otherwise. -/
theorem integral_sin_sub_mul_fourier (θ : AddCircle (2 * π)) (m : ℤ) :
    ∫ θ' : AddCircle (2 * π), (circleSin 1 (θ - θ') : ℂ) * fourier (T := 2 * π) m θ' =
      if m = 1 then -Complex.I * π * fourier (T := 2 * π) 1 θ
      else if m = -1 then Complex.I * π * fourier (T := 2 * π) (-1) θ else 0 := by
  have hsub (n : ℤ) (a b : AddCircle (2 * π)) :
      fourier (T := 2 * π) n (a - b) =
        fourier (T := 2 * π) n a * fourier (T := 2 * π) (-n) b := by
    induction a using QuotientAddGroup.induction_on with | H x =>
    induction b using QuotientAddGroup.induction_on with | H y =>
    rw [← QuotientAddGroup.mk_sub, fourier_two_pi_coe_apply, fourier_two_pi_coe_apply,
      fourier_two_pi_coe_apply, ← Complex.exp_add]
    congr 1; push_cast; ring
  have hcongr : (fun θ' : AddCircle (2 * π) ↦
        (circleSin 1 (θ - θ') : ℂ) * fourier (T := 2 * π) m θ') =
      fun θ' ↦ (fourier (T := 2 * π) 1 θ / (2 * Complex.I)) * fourier (T := 2 * π) (m - 1) θ' -
        (fourier (T := 2 * π) (-1) θ / (2 * Complex.I)) * fourier (T := 2 * π) (m + 1) θ' := by
    ext θ'; rw [circleSin_one_eq_fourier, hsub 1, hsub (-1)]; simp only [neg_neg]
    have h1 : fourier (T := 2 * π) (-1) θ' * fourier (T := 2 * π) m θ' =
        fourier (T := 2 * π) (m - 1) θ' := by
      rw [← fourier_add, show (-1 + m : ℤ) = m - 1 by omega]
    have h2 : fourier (T := 2 * π) 1 θ' * fourier (T := 2 * π) m θ' =
        fourier (T := 2 * π) (m + 1) θ' := by rw [← fourier_add, add_comm]
    linear_combination (fourier (T := 2 * π) 1 θ / (2 * Complex.I)) * h1 -
      (fourier (T := 2 * π) (-1) θ / (2 * Complex.I)) * h2
  have hint (n : ℤ) (c : ℂ) :
      Integrable (fun θ' : AddCircle (2 * π) ↦ c * fourier (T := 2 * π) n θ') :=
    ((fourier (T := 2 * π) n).continuous.const_mul c).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hcongr, integral_sub (hint _ _) (hint _ _), integral_const_mul, integral_const_mul,
    integral_fourier_two_pi (m - 1), integral_fourier_two_pi (m + 1)]
  rcases eq_or_ne m 1 with rfl | hm1
  · simp; field_simp [Complex.I_ne_zero]; ring_nf; rw [Complex.I_sq]; ring
  · rcases eq_or_ne m (-1) with rfl | hmn1
    · simp; field_simp [Complex.I_ne_zero]; ring_nf; rw [Complex.I_sq]
    · have h1 : m - 1 ≠ 0 := by omega
      have h2 : m + 1 ≠ 0 := by omega
      simp [hm1, hmn1, h1, h2]

/-! ### Section 3.1b: Spatial disk Bessel factor (`eq:bessel-factor`) -/

/-- Spatial disk Fourier factor `S_R(|k|) = 2 J₁(|k| R) / (|k| R)` with `S_R(0) = 1`
(`eq:bessel-factor`). -/
def diskBesselFactor (R : ℝ) (k : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  if k = 0 then 1 else 2 * Real.besselJ 1 (‖k‖ * R) / (‖k‖ * R)

theorem diskBesselFactor_def (R : ℝ) (k : EuclideanSpace ℝ (Fin 2)) :
    diskBesselFactor R k = if k = 0 then 1 else 2 * Real.besselJ 1 (‖k‖ * R) / (‖k‖ * R) := rfl

@[simp]
theorem diskBesselFactor_zero (R : ℝ) : diskBesselFactor R 0 = 1 := by simp [diskBesselFactor]

theorem diskBesselFactor_of_ne_zero (R : ℝ) {k : EuclideanSpace ℝ (Fin 2)} (hk : k ≠ 0) :
    diskBesselFactor R k = 2 * Real.besselJ 1 (‖k‖ * R) / (‖k‖ * R) := by
  simp [diskBesselFactor, hk]

theorem hasDerivAt_mul_besselJ_one_mul (c r : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t * Real.besselJ 1 (t * c)) (r * c * Real.besselJ 0 (r * c)) r := by
  have h1 := ((Real.hasDerivAt_besselJ_int 1 (r * c)).comp r
    ((hasDerivAt_id' r).mul_const c)).congr_deriv (show
      ((Real.besselJ (((1 : ℤ) : ℝ) - 1) (r * c) -
        Real.besselJ (((1 : ℤ) : ℝ) + 1) (r * c)) / 2) * (1 * c) =
      ((Real.besselJ 0 (r * c) - Real.besselJ 2 (r * c)) / 2) * c by norm_num)
  rw [show ((1 : ℤ) : ℝ) = (1 : ℝ) by norm_num] at h1
  have hrec := Real.two_mul_self_mul_besselJ 1 (r * c)
  norm_num at hrec
  refine ((hasDerivAt_id' r).mul h1).congr_deriv ?_
  dsimp only [Function.comp_apply]
  linear_combination (1 / 2 : ℝ) * hrec

/-- Disk Fourier evaluation (`eq:bessel-factor`): for `0 < R`,
`(π R²)⁻¹ ∫_{|s| ≤ R} exp(i ⟪k, s⟫) ds = S_R(|k|)`. -/
theorem integral_closedBall_cexp_inner {R : ℝ} (hR : 0 < R) (k : EuclideanSpace ℝ (Fin 2)) :
    ((π * R ^ 2 : ℝ)⁻¹ : ℂ) *
        ∫ s in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
          Complex.exp (Complex.I * (⟪k, s⟫ : ℂ)) =
      (diskBesselFactor R k : ℂ) := by
  rcases eq_or_ne k 0 with rfl | hk
  · have hvol : ∫ _ in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R, (1 : ℂ) =
        ((π * R ^ 2 : ℝ) : ℂ) := by
      rw [setIntegral_const, Complex.real_smul, mul_one, Measure.real_def,
        EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow hR.le,
        ← ENNReal.ofReal_mul (pow_nonneg hR.le 2), ENNReal.toReal_ofReal (by positivity)]
      push_cast; ring
    have hne : ((π * R ^ 2 : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 hR.ne'))
    simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, hvol,
      diskBesselFactor_zero, Complex.ofReal_one]
    exact inv_mul_cancel₀ hne
  · let g : ℝ → ℂ := fun r ↦ if r ≤ R then 1 else 0
    have hball_eq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ g ‖x‖) =
        (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R).indicator (fun _ ↦ (1 : ℂ)) := by
      ext x; by_cases hx : ‖x‖ ≤ R <;> simp [g, hx, Metric.mem_closedBall, dist_zero_right]
    have hg_int : Integrable (fun x : EuclideanSpace ℝ (Fin 2) ↦ g ‖x‖) volume := by
      rw [hball_eq]
      exact (integrableOn_const (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2))
        R).measure_lt_top.ne).integrable_indicator measurableSet_closedBall
    have hint_eq :
        ∫ s in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
            Complex.exp (Complex.I * (⟪k, s⟫ : ℂ)) =
          ∫ s : EuclideanSpace ℝ (Fin 2), Complex.exp (Complex.I * (⟪s, k⟫ : ℂ)) * g ‖s‖ := by
      rw [← integral_indicator measurableSet_closedBall]; congr 1; ext s
      by_cases hs : ‖s‖ ≤ R <;>
        simp [g, hs, Metric.mem_closedBall, dist_zero_right, real_inner_comm]
    have hrad := MeasureTheory.fourierPhys_pos_radial (n := 2) le_rfl hg_int hk
    rw [hint_eq, hrad]
    have hnorm_pos : 0 < ‖k‖ := norm_pos_iff.mpr hk
    have hrad_int :
        (∫ r in Ioi (0 : ℝ),
            g r * (Real.besselJ ((((2 : ℕ) : ℝ) - 2) / 2) (r * ‖k‖) : ℂ) *
              ((r ^ (((2 : ℕ) : ℝ) / 2) : ℝ) : ℂ)) =
          ((∫ r in (0 : ℝ)..R, r * Real.besselJ 0 (r * ‖k‖) : ℝ) : ℂ) := by
      simp_rw [show (((2 : ℕ) : ℝ) - 2) / 2 = 0 by norm_num,
        show ((2 : ℕ) : ℝ) / 2 = 1 by norm_num, Real.rpow_one]
      have hsub_eq : (∫ r in Ioi (0 : ℝ), g r * (Real.besselJ 0 (r * ‖k‖) : ℂ) * (r : ℂ)) =
            ∫ r in Ioc (0 : ℝ) R, ((r * Real.besselJ 0 (r * ‖k‖) : ℝ) : ℂ) := by
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
        congr 1; ext r
        by_cases hr0 : 0 < r <;> by_cases hrR : r ≤ R
        · simp [g, hr0, hrR]; ring
        · simp [g, hr0, hrR]
        · simp [g, hr0, hrR]
        · simp [g, hr0, hrR]
      rw [hsub_eq, ← intervalIntegral.integral_of_le hR.le, intervalIntegral.integral_ofReal]
    have hbessel_int :
        ∫ r in (0 : ℝ)..R, r * Real.besselJ 0 (r * ‖k‖) = R * Real.besselJ 1 (‖k‖ * R) / ‖k‖ := by
      have hbc0 : Continuous (Real.besselJ 0) := by
        simpa only [Int.cast_zero] using Real.continuous_besselJ_int 0
      have hbc : Continuous fun r : ℝ ↦ Real.besselJ 0 (r * ‖k‖) :=
        hbc0.comp (continuous_id.mul_const ‖k‖)
      have hc : Continuous fun r : ℝ ↦ r * ‖k‖ * Real.besselJ 0 (r * ‖k‖) :=
        (continuous_id.mul continuous_const).mul hbc
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun r _ ↦ hasDerivAt_mul_besselJ_one_mul ‖k‖ r) (hc.intervalIntegrable 0 R)
      have hcongr : (fun r : ℝ ↦ r * ‖k‖ * Real.besselJ 0 (r * ‖k‖)) =
          fun r ↦ ‖k‖ * (r * Real.besselJ 0 (r * ‖k‖)) := funext fun r ↦ by ring
      rw [zero_mul, sub_zero, hcongr, intervalIntegral.integral_const_mul] at hftc
      exact eq_div_of_mul_eq hnorm_pos.ne' (by rw [mul_comm]; simpa [mul_comm R ‖k‖] using hftc)
    rw [hrad_int, hbessel_int, diskBesselFactor_of_ne_zero R hk]
    have hpref : (((2 * π) ^ (((2 : ℕ) : ℝ) / 2) *
        ‖k‖ ^ (-((((2 : ℕ) : ℝ) - 2) / 2)) : ℝ) : ℂ) = ((2 * π : ℝ) : ℂ) := by norm_num
    rw [hpref, ← Complex.ofReal_inv, ← mul_assoc, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1; field_simp [Real.pi_ne_zero, hR.ne', hnorm_pos.ne']

theorem integral_closedBall_cexp_inner_shift {R : ℝ} (hR : 0 < R)
    (k x : EuclideanSpace ℝ (Fin 2)) :
    ∫ x' in Metric.closedBall x R, Complex.exp (Complex.I * (⟪k, x'⟫ : ℂ)) =
      Complex.exp (Complex.I * (⟪k, x⟫ : ℂ)) * ((π * R ^ 2 * diskBesselFactor R k : ℝ) : ℂ) := by
  have hmp := MeasureTheory.measurePreserving_add_left
    (volume : Measure (EuclideanSpace ℝ (Fin 2))) x
  have hpre : (fun s : EuclideanSpace ℝ (Fin 2) ↦ x + s) ⁻¹' Metric.closedBall x R =
      Metric.closedBall 0 R := by ext s; simp [Metric.mem_closedBall, dist_eq_norm]
  have hshift : ∫ x' in Metric.closedBall x R, Complex.exp (Complex.I * (⟪k, x'⟫ : ℂ)) =
      ∫ s in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
        Complex.exp (Complex.I * (⟪k, x + s⟫ : ℂ)) := by
    rw [← hpre, ← hmp.setIntegral_preimage_emb (measurableEmbedding_addLeft x)
      (fun x' ↦ Complex.exp (Complex.I * (⟪k, x'⟫ : ℂ))) (Metric.closedBall x R)]
  have hfac : (fun s : EuclideanSpace ℝ (Fin 2) ↦ Complex.exp (Complex.I * (⟪k, x + s⟫ : ℂ))) =
      fun s ↦ Complex.exp (Complex.I * (⟪k, x⟫ : ℂ)) * Complex.exp (Complex.I * (⟪k, s⟫ : ℂ)) :=
    funext fun s ↦ by rw [inner_add_right, Complex.ofReal_add, mul_add, Complex.exp_add]
  have hne : ((π * R ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (mul_ne_zero Real.pi_ne_zero (pow_ne_zero 2 hR.ne'))
  have hint0 : ∫ s in Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R,
      Complex.exp (Complex.I * (⟪k, s⟫ : ℂ)) =
      ((π * R ^ 2 : ℝ) : ℂ) * (diskBesselFactor R k : ℂ) := by
    rw [← integral_closedBall_cexp_inner hR k, ← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  rw [hshift, hfac, integral_const_mul, hint0]; push_cast; ring

theorem integral_sqrt_one_sub_sq : ∫ t in (-1 : ℝ)..1, √(1 - t ^ 2) = π / 2 := by
  have hsub := intervalIntegral.integral_comp_mul_deriv'
    (f := Real.sin) (f' := Real.cos) (g := fun t : ℝ ↦ √(1 - t ^ 2))
    (fun u _ ↦ Real.hasDerivAt_sin u) Real.continuous_cos.continuousOn
    (by fun_prop) (a := -(π / 2)) (b := π / 2)
  simp only [Real.sin_neg, Real.sin_pi_div_two] at hsub
  rw [← hsub]
  have hcongr : EqOn (fun u : ℝ ↦ ((fun t ↦ √(1 - t ^ 2)) ∘ Real.sin) u * Real.cos u)
      (fun u : ℝ ↦ (1 + Real.cos (2 * u)) / 2) (Set.uIcc (-(π / 2)) (π / 2)) := by
    intro u hu; rw [Set.uIcc_of_le (by linarith [Real.pi_pos])] at hu
    have hcos_nn : 0 ≤ Real.cos u := Real.cos_nonneg_of_mem_Icc hu
    have h1sin : 1 - Real.sin u ^ 2 = Real.cos u ^ 2 := by linarith [Real.sin_sq_add_cos_sq u]
    dsimp only [Function.comp_apply]; rw [h1sin, Real.sqrt_sq hcos_nn, ← sq, Real.cos_sq u]; ring
  rw [intervalIntegral.integral_congr hcongr]
  have hp : ∀ u ∈ Set.uIcc (-(π / 2)) (π / 2),
      HasDerivAt (fun s : ℝ ↦ s / 2 + Real.sin (2 * s) / 4) ((1 + Real.cos (2 * u)) / 2) u :=
    fun u _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 u := by
        simpa using (hasDerivAt_id' u).const_mul 2
      exact (((hasDerivAt_id' u).div_const 2).add
        (((Real.hasDerivAt_sin (2 * u)).comp u hlin).div_const 4)).congr_deriv (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hp
    ((by fun_prop : Continuous fun u : ℝ ↦ (1 + Real.cos (2 * u)) / 2).intervalIntegrable _ _)]
  simp only [mul_neg, Real.sin_neg]
  rw [show 2 * (π / 2) = π by ring, Real.sin_pi]; ring

theorem two_mul_besselJ_one_div_eq_integral {z : ℝ} (hz : 0 < z) :
    2 * Real.besselJ 1 z / z = (2 / π) * ∫ t in (-1 : ℝ)..1, √(1 - t ^ 2) * Real.cos (z * t) := by
  have hgam : Real.Gamma ((1 : ℝ) + 1 / 2) = √π / 2 := by
    rw [show (1 : ℝ) + 1 / 2 = (1 / 2 : ℝ) + 1 by ring,
      Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
  have hcongr : (fun t : ℝ ↦ (1 - t ^ 2) ^ ((1 : ℝ) - 1 / 2) * Real.cos (z * t)) =
      fun t ↦ √(1 - t ^ 2) * Real.cos (z * t) := by
    ext t; rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  rw [Real.besselJ_eq_poisson_integral (ν := 1) (x := z) (by norm_num) hz, hgam, hcongr,
    Real.rpow_one, show √π * (√π / 2) = π / 2 by
      rw [← mul_div_assoc, Real.mul_self_sqrt Real.pi_pos.le]]
  field_simp [hz.ne', Real.pi_ne_zero]

private theorem one_pm_two_mul_besselJ {z : ℝ} (hz : 0 < z) (ε : ℝ) :
    1 + ε * (2 * Real.besselJ 1 z / z) =
      (2 / π) * ∫ t in (-1 : ℝ)..1, √(1 - t ^ 2) * (1 + ε * Real.cos (z * t)) := by
  have h1 : (1 : ℝ) = (2 / π) * ∫ t in (-1 : ℝ)..1, √(1 - t ^ 2) := by
    rw [integral_sqrt_one_sub_sq]; field_simp [Real.pi_ne_zero]
  have hi1 : IntervalIntegrable (fun t : ℝ ↦ √(1 - t ^ 2)) volume (-1) 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ √(1 - t ^ 2)).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun t : ℝ ↦ √(1 - t ^ 2) * Real.cos (z * t)) volume (-1) 1 :=
    (by fun_prop : Continuous fun t : ℝ ↦ √(1 - t ^ 2) * Real.cos (z * t)).intervalIntegrable _ _
  have hfun : (fun t : ℝ ↦ √(1 - t ^ 2) * (1 + ε * Real.cos (z * t))) =
      fun t ↦ √(1 - t ^ 2) + ε * (√(1 - t ^ 2) * Real.cos (z * t)) := funext fun _ ↦ by ring
  calc 1 + ε * (2 * Real.besselJ 1 z / z)
      = (2 / π) * (∫ t in (-1 : ℝ)..1, √(1 - t ^ 2)) +
          (2 / π) * (ε * ∫ t in (-1 : ℝ)..1, √(1 - t ^ 2) * Real.cos (z * t)) := by
        nth_rw 1 [h1, two_mul_besselJ_one_div_eq_integral hz]; ring
    _ = _ := by
        rw [← mul_add, ← intervalIntegral.integral_const_mul,
          ← intervalIntegral.integral_add hi1 (hi2.const_mul ε), hfun]

/-- Strict inequality `S_R(|k|) < 1` for `0 < R` and `k ≠ 0` (`subsec:spatial-homog`). -/
theorem diskBesselFactor_lt_one (R : ℝ) (hR : 0 < R)
    {k : EuclideanSpace ℝ (Fin 2)} (hk : k ≠ 0) : diskBesselFactor R k < 1 := by
  rw [diskBesselFactor_of_ne_zero R hk]
  set z : ℝ := ‖k‖ * R
  have hz : 0 < z := mul_pos (norm_pos_iff.mpr hk) hR
  have hsub : 1 - 2 * Real.besselJ 1 z / z =
      (2 / π) * ∫ t in (-1 : ℝ)..1, √(1 - t ^ 2) * (1 - Real.cos (z * t)) := by
    simpa [sub_eq_add_neg, neg_mul] using one_pm_two_mul_besselJ hz (-1)
  rw [← sub_pos, hsub]
  refine mul_pos (div_pos two_pos Real.pi_pos) ?_
  let t₀ : ℝ := min (1 / 2) (π / z)
  have ht₀_pos : 0 < t₀ := lt_min (by norm_num) (div_pos Real.pi_pos hz)
  have ht₀_le : t₀ ≤ 1 / 2 := min_le_left _ _
  have hzt₀_le : z * t₀ ≤ π :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) hz.le).trans_eq (mul_div_cancel₀ π hz.ne')
  have hcos_lt : Real.cos (z * t₀) < 1 := by
    rw [← Real.cos_zero]
    exact Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
      ⟨(mul_pos hz ht₀_pos).le, hzt₀_le⟩ (mul_pos hz ht₀_pos)
  exact intervalIntegral.integral_pos (by norm_num)
    ((by fun_prop : Continuous fun t : ℝ ↦ √(1 - t ^ 2) * (1 - Real.cos (z * t))).continuousOn)
    (fun t _ ↦ mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.mpr (Real.cos_le_one _)))
    ⟨t₀, ⟨by linarith, by linarith⟩,
      mul_pos (Real.sqrt_pos.mpr (by nlinarith)) (sub_pos.mpr hcos_lt)⟩

/-- Upper bound `S_R(|k|) ≤ 1` for `0 < R` (`eq:bessel-factor`). -/
theorem diskBesselFactor_le_one (R : ℝ) (hR : 0 < R) (k : EuclideanSpace ℝ (Fin 2)) :
    diskBesselFactor R k ≤ 1 := by
  rcases eq_or_ne k 0 with rfl | hk <;> [simp; exact (diskBesselFactor_lt_one R hR hk).le]

/-- Uniform contraction bound `|S_R(|k|)| ≤ 1` for `0 < R`. -/
theorem abs_diskBesselFactor_le_one (R : ℝ) (hR : 0 < R) (k : EuclideanSpace ℝ (Fin 2)) :
    |diskBesselFactor R k| ≤ 1 := by
  refine abs_le.mpr ⟨?_, diskBesselFactor_le_one R hR k⟩
  rcases eq_or_ne k 0 with rfl | hk
  · norm_num
  · rw [diskBesselFactor_of_ne_zero R hk]
    have hz : 0 < ‖k‖ * R := mul_pos (norm_pos_iff.mpr hk) hR
    have hnonneg : 0 ≤ 1 + 2 * Real.besselJ 1 (‖k‖ * R) / (‖k‖ * R) := by
      have hadd := one_pm_two_mul_besselJ hz 1; simp only [one_mul] at hadd; rw [hadd]
      exact mul_nonneg (div_nonneg zero_le_two Real.pi_pos.le) <|
        intervalIntegral.integral_nonneg (by norm_num) fun t _ ↦
          mul_nonneg (Real.sqrt_nonneg _) (by linarith [Real.neg_one_le_cos (‖k‖ * R * t)])
    linarith

/-- Characterization `S_R(|k|) = 1 ↔ k = 0` for `0 < R` (`eq:bessel-factor`). -/
theorem diskBesselFactor_eq_one_iff (R : ℝ) (hR : 0 < R) (k : EuclideanSpace ℝ (Fin 2)) :
    diskBesselFactor R k = 1 ↔ k = 0 :=
  ⟨fun h ↦ by by_contra hk; exact (diskBesselFactor_lt_one R hR hk).ne h, fun h ↦ by subst h; simp⟩

/-! ### Section 3.1c–3.2: Linearisation of the four normalisations & Table 1 -/

theorem integral_uniformDensity_circle : ∫ _ : AddCircle (2 * π), (uniformDensity : ℝ) = 1 := by
  rw [← AddCircle.intervalIntegral_preimage (2 * π) 0, zero_add, intervalIntegral.integral_const,
    smul_eq_mul, sub_zero, uniformDensity_def, mul_inv_cancel₀ Real.two_pi_pos.ne']

@[simp]
theorem normalisationFactor_uniform (norm : AlignmentNormalisation) {R : ℝ} (hR : 0 < R)
    (x : EuclideanSpace ℝ (Fin 2)) (θ : AddCircle (2 * π)) :
    normalisationFactor norm R (fun _ _ ↦ uniformDensity) x θ =
      match norm with
      | .full => π * R ^ 2
      | .unnormalised => 1
      | .partialTheta => 1
      | .partialX => R ^ 2 / 2 := by
  rw [normalisationFactor_def]
  cases norm
  · simp only [integral_uniformDensity_circle]; exact kappa_unnormalised_disk x hR.le
  · rfl
  · exact integral_uniformDensity_circle
  · have hpx : ∫ _ in Metric.closedBall x R, uniformDensity =
        uniformDensity * ∫ _ in Metric.closedBall x R, (1 : ℝ) := by
      rw [← integral_const_mul]; simp
    rw [hpx, kappa_unnormalised_disk x hR.le, uniformDensity_def]; field_simp [Real.pi_ne_zero]

theorem normalisationFactor_uniform_pos (norm : AlignmentNormalisation) {R : ℝ} (hR : 0 < R)
    (x : EuclideanSpace ℝ (Fin 2)) (θ : AddCircle (2 * π)) :
    0 < normalisationFactor norm R (fun _ _ ↦ uniformDensity) x θ := by
  rw [normalisationFactor_uniform norm hR x θ]; cases norm <;> positivity

/-- Linearised interaction operator `I_lin[φ]` around `ρ₀ = 1 / (2π)` for each normalisation
variant (`subsec:linearisation` and `subsec:thresholds`). -/
def linearisedAlignment (norm : AlignmentNormalisation) (R : ℝ)
    (φ : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (θ : AddCircle (2 * π)) : ℝ :=
  interactionNumerator R φ x θ / normalisationFactor norm R (fun _ _ ↦ uniformDensity) x θ

theorem linearisedAlignment_def (norm : AlignmentNormalisation) (R : ℝ)
    (φ : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (θ : AddCircle (2 * π)) :
    linearisedAlignment norm R φ x θ =
      interactionNumerator R φ x θ /
        normalisationFactor norm R (fun _ _ ↦ uniformDensity) x θ := rfl

private theorem continuous_integral_circle_of_continuous
    {F : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ}
    (hF : Continuous (Function.uncurry F)) :
    Continuous (fun a ↦ ∫ θ' : AddCircle (2 * π), F a θ') := by
  rw [continuous_iff_continuousAt]; intro a₀
  obtain ⟨M, hM⟩ := (isCompact_closedBall a₀ 1 |>.prod isCompact_univ).exists_bound_of_continuousOn
    hF.continuousOn
  refine MeasureTheory.continuousAt_of_dominated (bound := fun _ ↦ M)
    (Eventually.of_forall fun a ↦
      (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.mono (Metric.closedBall_mem_nhds a₀ zero_lt_one) fun a ha ↦
      Eventually.of_forall fun θ' ↦ hM (a, θ') ⟨ha, Set.mem_univ _⟩)
    (integrable_const M)
    (Eventually.of_forall fun θ' ↦ (hF.comp (continuous_id.prodMk continuous_const)).continuousAt)

/-- First-order Gâteaux derivative of `alignmentInteraction` around the uniform density `ρ₀`
for all four normalisation variants (`subsec:linearisation`, `subsec:thresholds`). -/
theorem hasDerivAt_alignmentInteraction_uniform (norm : AlignmentNormalisation) {R : ℝ}
    (hR : 0 < R) (φ : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (hφ : Continuous (Function.uncurry φ)) (x : EuclideanSpace ℝ (Fin 2))
    (θ : AddCircle (2 * π)) :
    HasDerivAt (fun ε : ℝ ↦
        alignmentInteraction norm R (fun x' θ' ↦ uniformDensity + ε * φ x' θ') x θ)
      (linearisedAlignment norm R φ x θ) 0 := by
  have hprod_cont : Continuous (fun p : EuclideanSpace ℝ (Fin 2) × AddCircle (2 * π) ↦
      circleSin 1 (θ - p.2) * φ p.1 p.2) :=
    ((circleSin 1).continuous.comp (continuous_const.sub continuous_snd)).mul hφ
  have hinner_int (x' : EuclideanSpace ℝ (Fin 2)) :
      Integrable (fun θ' : AddCircle (2 * π) ↦ circleSin 1 (θ - θ') * φ x' θ') :=
    (hprod_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hphi_theta_int (x' : EuclideanSpace ℝ (Fin 2)) :
      Integrable (fun θ' : AddCircle (2 * π) ↦ φ x' θ') :=
    (hφ.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hunif_sin_int :
      Integrable (fun θ' : AddCircle (2 * π) ↦ circleSin 1 (θ - θ') * uniformDensity) :=
    (((circleSin 1).continuous.comp (continuous_const.sub continuous_id)).mul_const
      uniformDensity).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hnum (ε : ℝ) :
      interactionNumerator R (fun x' θ' ↦ uniformDensity + ε * φ x' θ') x θ =
        ε * interactionNumerator R φ x θ := by
    rw [interactionNumerator_def, interactionNumerator_def]
    have hcongr : (fun x' : EuclideanSpace ℝ (Fin 2) ↦
          ∫ θ' : AddCircle (2 * π), circleSin 1 (θ - θ') * (uniformDensity + ε * φ x' θ')) =
        fun x' ↦ ε * ∫ θ' : AddCircle (2 * π), circleSin 1 (θ - θ') * φ x' θ' := by
      ext x'
      have hmul : (fun θ' : AddCircle (2 * π) ↦
            circleSin 1 (θ - θ') * (uniformDensity + ε * φ x' θ')) =
          fun θ' ↦ circleSin 1 (θ - θ') * uniformDensity +
            ε * (circleSin 1 (θ - θ') * φ x' θ') := funext fun _ ↦ by ring
      rw [hmul, integral_add hunif_sin_int ((hinner_int x').const_mul ε), integral_const_mul,
        integral_mul_const, integral_circleSin_sub_left 1 θ, zero_mul, zero_add]
    rw [hcongr, integral_const_mul]
  let d₀ : ℝ := normalisationFactor norm R (fun _ _ ↦ uniformDensity) x θ
  have hd₀_pos : 0 < d₀ := normalisationFactor_uniform_pos norm hR x θ
  let d₁ : ℝ := match norm with
    | .full => ∫ x' in Metric.closedBall x R, ∫ θ' : AddCircle (2 * π), φ x' θ'
    | .unnormalised => 0
    | .partialTheta => ∫ θ' : AddCircle (2 * π), φ x θ'
    | .partialX => ∫ x' in Metric.closedBall x R, φ x' θ
  have hden (ε : ℝ) :
      normalisationFactor norm R (fun x' θ' ↦ uniformDensity + ε * φ x' θ') x θ = d₀ + ε * d₁ := by
    rw [normalisationFactor_def]
    cases norm <;> dsimp only [d₀, d₁] <;> rw [normalisationFactor_def]
    · have hinner_eq : (fun x' : EuclideanSpace ℝ (Fin 2) ↦
            ∫ θ' : AddCircle (2 * π), uniformDensity + ε * φ x' θ') =
          fun x' ↦ (1 : ℝ) + ε * ∫ θ' : AddCircle (2 * π), φ x' θ' := by
        ext x'
        rw [integral_add (integrable_const _) ((hphi_theta_int x').const_mul ε),
          integral_const_mul, integral_uniformDensity_circle]
      have hd₀_eq : (∫ x' in Metric.closedBall x R, ∫ θ' : AddCircle (2 * π), uniformDensity) =
          ∫ _ in Metric.closedBall x R, (1 : ℝ) := by
        simp only [integral_uniformDensity_circle]
      rw [hd₀_eq, hinner_eq,
        integral_add (integrableOn_const (isCompact_closedBall x R).measure_lt_top.ne)
          (((continuous_integral_circle_of_continuous hφ).continuousOn.integrableOn_compact
            (isCompact_closedBall x R)).const_mul ε), integral_const_mul]
    · simp
    · rw [integral_add (integrable_const _) ((hphi_theta_int x).const_mul ε), integral_const_mul]
    · have hphi_x_cont : Continuous (fun x' : EuclideanSpace ℝ (Fin 2) ↦ φ x' θ) :=
        hφ.comp (continuous_id.prodMk continuous_const)
      rw [integral_add (integrableOn_const (isCompact_closedBall x R).measure_lt_top.ne)
        ((hphi_x_cont.continuousOn.integrableOn_compact (isCompact_closedBall x R)).const_mul ε),
        integral_const_mul]
  have heq : (fun ε : ℝ ↦
        alignmentInteraction norm R (fun x' θ' ↦ uniformDensity + ε * φ x' θ') x θ) =
      fun ε ↦ (ε * interactionNumerator R φ x θ) / (d₀ + ε * d₁) := by
    ext ε; rw [alignmentInteraction_def, hnum ε, hden ε]
  rw [heq, linearisedAlignment_def]
  have hd_num : HasDerivAt (fun ε : ℝ ↦ ε * interactionNumerator R φ x θ)
      (interactionNumerator R φ x θ) 0 := by
    simpa using (hasDerivAt_id' (0 : ℝ)).mul_const (interactionNumerator R φ x θ)
  have hd_den : HasDerivAt (fun ε : ℝ ↦ d₀ + ε * d₁) d₁ 0 :=
    ((hasDerivAt_const (0 : ℝ) d₀).add ((hasDerivAt_id' (0 : ℝ)).mul_const d₁)).congr_deriv
      (by ring)
  refine (hd_num.div hd_den (by simpa using hd₀_pos.ne')).congr_deriv ?_
  dsimp only [d₀]; simp only [zero_mul, add_zero, sub_zero]; field_simp [hd₀_pos.ne']

/-- Complex-linear extension of `linearisedAlignment` to complex-valued perturbations. -/
def linearisedAlignmentC (norm : AlignmentNormalisation) (R : ℝ)
    (φ : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) (θ : AddCircle (2 * π)) : ℂ :=
  (normalisationFactor norm R (fun _ _ ↦ uniformDensity) x θ : ℂ)⁻¹ *
    ∫ x' in Metric.closedBall x R, ∫ θ' : AddCircle (2 * π), (circleSin 1 (θ - θ') : ℂ) * φ x' θ'

theorem linearisedAlignmentC_def (norm : AlignmentNormalisation) (R : ℝ)
    (φ : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℂ)
    (x : EuclideanSpace ℝ (Fin 2)) (θ : AddCircle (2 * π)) :
    linearisedAlignmentC norm R φ x θ =
      (normalisationFactor norm R (fun _ _ ↦ uniformDensity) x θ : ℂ)⁻¹ *
        ∫ x' in Metric.closedBall x R, ∫ θ' : AddCircle (2 * π),
          (circleSin 1 (θ - θ') : ℂ) * φ x' θ' := rfl

theorem linearisedAlignmentC_ofReal (norm : AlignmentNormalisation) (R : ℝ)
    (φ : EuclideanSpace ℝ (Fin 2) → AddCircle (2 * π) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) (θ : AddCircle (2 * π)) :
    linearisedAlignmentC norm R (fun x' θ' ↦ (φ x' θ' : ℂ)) x θ =
      (linearisedAlignment norm R φ x θ : ℂ) := by
  rw [linearisedAlignmentC_def, linearisedAlignment_def, interactionNumerator_def]
  have hcongr : (fun x' : EuclideanSpace ℝ (Fin 2) ↦
        ∫ θ' : AddCircle (2 * π), (circleSin 1 (θ - θ') : ℂ) * (φ x' θ' : ℂ)) =
      fun x' ↦ ((∫ θ' : AddCircle (2 * π), circleSin 1 (θ - θ') * φ x' θ' : ℝ) : ℂ) := by
    ext x'
    have hmul : (fun θ' : AddCircle (2 * π) ↦ (circleSin 1 (θ - θ') : ℂ) * (φ x' θ' : ℂ)) =
        fun θ' ↦ ((circleSin 1 (θ - θ') * φ x' θ' : ℝ) : ℂ) := funext fun _ ↦ by push_cast; rfl
    rw [hmul, integral_complex_ofReal]
  rw [hcongr, integral_complex_ofReal, Complex.ofReal_div, div_eq_inv_mul]

/-- Alignment prefactor `A = A(γ)` appearing in `eq:growth-rate` (`subsec:thresholds`):
`γ / 2` (fully normalised), `γ π R² / 2` (unnormalised or partial in `θ`), `γ π` (partial in `x`).
-/
def linearisedPrefactor (norm : AlignmentNormalisation) (R γ : ℝ) : ℝ :=
  match norm with
  | .full => γ / 2
  | .unnormalised => γ * π * R ^ 2 / 2
  | .partialTheta => γ * π * R ^ 2 / 2
  | .partialX => γ * π

theorem linearisedPrefactor_def (norm : AlignmentNormalisation) (R γ : ℝ) :
    linearisedPrefactor norm R γ = match norm with
      | .full => γ / 2
      | .unnormalised => γ * π * R ^ 2 / 2
      | .partialTheta => γ * π * R ^ 2 / 2
      | .partialX => γ * π := rfl

/-- Action of `linearisedAlignmentC` on the plane-wave Fourier mode
`exp(i ⟪k, x'⟫) * fourier m θ'`. -/
theorem linearisedAlignmentC_fourierMode (norm : AlignmentNormalisation) {R : ℝ} (hR : 0 < R)
    (k : EuclideanSpace ℝ (Fin 2)) (m : ℤ)
    (x : EuclideanSpace ℝ (Fin 2)) (θ : AddCircle (2 * π)) :
    linearisedAlignmentC norm R
        (fun x' θ' ↦ Complex.exp (Complex.I * (⟪k, x'⟫ : ℂ)) * fourier (T := 2 * π) m θ') x θ =
      (if m = 1 then
        -Complex.I * π * ((π * R ^ 2 /
            normalisationFactor norm R (fun _ _ ↦ uniformDensity) x θ : ℝ) : ℂ) *
          (diskBesselFactor R k : ℂ) * Complex.exp (Complex.I * (⟪k, x⟫ : ℂ)) *
          fourier (T := 2 * π) 1 θ
      else if m = -1 then
        Complex.I * π * ((π * R ^ 2 /
            normalisationFactor norm R (fun _ _ ↦ uniformDensity) x θ : ℝ) : ℂ) *
          (diskBesselFactor R k : ℂ) * Complex.exp (Complex.I * (⟪k, x⟫ : ℂ)) *
          fourier (T := 2 * π) (-1) θ
      else 0) := by
  rw [linearisedAlignmentC_def]
  have hinner : (fun x' : EuclideanSpace ℝ (Fin 2) ↦
        ∫ θ' : AddCircle (2 * π), (circleSin 1 (θ - θ') : ℂ) *
          (Complex.exp (Complex.I * (⟪k, x'⟫ : ℂ)) * fourier (T := 2 * π) m θ')) =
      fun x' ↦ Complex.exp (Complex.I * (⟪k, x'⟫ : ℂ)) *
        ∫ θ' : AddCircle (2 * π), (circleSin 1 (θ - θ') : ℂ) * fourier (T := 2 * π) m θ' := by
    ext x'; rw [← integral_const_mul]; congr 1; ext θ'; ring
  rw [hinner, integral_mul_const, integral_closedBall_cexp_inner_shift hR k x,
    integral_sin_sub_mul_fourier θ m]
  split_ifs <;> push_cast <;> ring

/-- Angular derivative `γ ρ₀ ∂_θ I_lin` on the Fourier mode `exp(i ⟪k, x⟫) e^{i m θ}` yields the
eigenvalue `A S_R(|k|)` for `m = ±1` and `0` otherwise (`subsec:linearisation`). -/
theorem hasDerivAt_fourier_mode_linearisedInteraction (norm : AlignmentNormalisation) {R : ℝ}
    (hR : 0 < R) (γ : ℝ) (k : EuclideanSpace ℝ (Fin 2)) (m : ℤ)
    (x : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    HasDerivAt (fun φ : ℝ ↦
        (γ * uniformDensity : ℂ) * linearisedAlignmentC norm R
          (fun x' θ' ↦ Complex.exp (Complex.I * (⟪k, x'⟫ : ℂ)) *
            fourier (T := 2 * π) m θ') x (φ : AddCircle (2 * π)))
      ((if m = 1 ∨ m = -1 then (linearisedPrefactor norm R γ * diskBesselFactor R k : ℂ) else 0) *
        Complex.exp (Complex.I * (⟪k, x⟫ : ℂ)) *
        fourier (T := 2 * π) m (θ : AddCircle (2 * π))) θ := by
  have hd_four (n : ℤ) :
      HasDerivAt (fun φ : ℝ ↦ fourier (T := 2 * π) n (φ : AddCircle (2 * π)))
        (Complex.I * (n : ℂ) * fourier (T := 2 * π) n (θ : AddCircle (2 * π))) θ := by
    refine (hasDerivAt_fourier (2 * π) n θ).congr_deriv ?_
    have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    push_cast; field_simp [hpi]
  have hfun : (fun φ : ℝ ↦ (γ * uniformDensity : ℂ) * linearisedAlignmentC norm R
        (fun x' θ' ↦ Complex.exp (Complex.I * (⟪k, x'⟫ : ℂ)) *
          fourier (T := 2 * π) m θ') x (φ : AddCircle (2 * π))) =
      fun φ : ℝ ↦
        if m = 1 then
          ((γ * uniformDensity : ℂ) * (-Complex.I * π * ((π * R ^ 2 /
              normalisationFactor norm R (fun _ _ ↦ uniformDensity) x 0 : ℝ) : ℂ) *
            (diskBesselFactor R k : ℂ) * Complex.exp (Complex.I * (⟪k, x⟫ : ℂ)))) *
            fourier (T := 2 * π) 1 (φ : AddCircle (2 * π))
        else if m = -1 then
          ((γ * uniformDensity : ℂ) * (Complex.I * π * ((π * R ^ 2 /
              normalisationFactor norm R (fun _ _ ↦ uniformDensity) x 0 : ℝ) : ℂ) *
            (diskBesselFactor R k : ℂ) * Complex.exp (Complex.I * (⟪k, x⟫ : ℂ)))) *
            fourier (T := 2 * π) (-1) (φ : AddCircle (2 * π))
        else 0 := by
    ext φ
    rw [linearisedAlignmentC_fourierMode norm hR k m x (φ : AddCircle (2 * π)),
      normalisationFactor_uniform norm hR, normalisationFactor_uniform norm hR]
    split_ifs <;> ring
  rw [hfun]
  have hpref_eq :
      (γ : ℂ) * (uniformDensity : ℂ) * π *
          ((π * R ^ 2 / normalisationFactor norm R (fun _ _ ↦ uniformDensity) x 0 : ℝ) : ℂ) =
        (linearisedPrefactor norm R γ : ℂ) := by
    rw [normalisationFactor_uniform norm hR, uniformDensity_def, linearisedPrefactor_def]
    cases norm <;> push_cast <;> field_simp [Real.pi_ne_zero, hR.ne']
  by_cases hm1 : m = 1
  · subst hm1; simp only [↓reduceIte, true_or]
    refine ((hd_four 1).const_mul _).congr_deriv ?_
    have hI : -Complex.I * (Complex.I * ((1 : ℤ) : ℂ)) = 1 := by simp
    calc _ = ((γ : ℂ) * (uniformDensity : ℂ) * π *
            ((π * R ^ 2 / normalisationFactor norm R (fun _ _ ↦ uniformDensity) x 0 : ℝ) : ℂ)) *
          (diskBesselFactor R k : ℂ) * Complex.exp (Complex.I * (⟪k, x⟫ : ℂ)) *
          fourier (T := 2 * π) 1 (θ : AddCircle (2 * π)) *
          (-Complex.I * (Complex.I * ((1 : ℤ) : ℂ))) := by ring
      _ = _ := by rw [hpref_eq, hI]; ring
  · by_cases hmn1 : m = -1
    · subst hmn1; simp only [hm1, ↓reduceIte, or_true]
      refine ((hd_four (-1)).const_mul _).congr_deriv ?_
      have hI : Complex.I * (Complex.I * ((-1 : ℤ) : ℂ)) = 1 := by simp
      calc _ = ((γ : ℂ) * (uniformDensity : ℂ) * π *
              ((π * R ^ 2 /
                normalisationFactor norm R (fun _ _ ↦ uniformDensity) x 0 : ℝ) : ℂ)) *
            (diskBesselFactor R k : ℂ) * Complex.exp (Complex.I * (⟪k, x⟫ : ℂ)) *
            fourier (T := 2 * π) (-1) (θ : AddCircle (2 * π)) *
            (Complex.I * (Complex.I * ((-1 : ℤ) : ℂ))) := by ring
        _ = _ := by rw [hpref_eq, hI]; ring
    · simp only [hm1, hmn1, ↓reduceIte, or_self, zero_mul]
      exact hasDerivAt_const θ (0 : ℂ)

/-- Critical alignment coupling `γ_c` for the four normalisation variants in 2D
(`subsec:thresholds`, Table 1): `2Γ` (fully normalised), `2Γ / (π R²)` (unnormalised or partial in
`θ`), and `Γ / π` (partial in `x`). -/
def criticalCoupling2D (norm : AlignmentNormalisation) (R Γ : ℝ) : ℝ :=
  match norm with
  | .full => 2 * Γ
  | .unnormalised => 2 * Γ / (π * R ^ 2)
  | .partialTheta => 2 * Γ / (π * R ^ 2)
  | .partialX => Γ / π

theorem criticalCoupling2D_def (norm : AlignmentNormalisation) (R Γ : ℝ) :
    criticalCoupling2D norm R Γ = match norm with
      | .full => 2 * Γ
      | .unnormalised => 2 * Γ / (π * R ^ 2)
      | .partialTheta => 2 * Γ / (π * R ^ 2)
      | .partialX => Γ / π := rfl

theorem criticalCoupling2D_pos (norm : AlignmentNormalisation) {R Γ : ℝ} (hR : 0 < R)
    (hΓ : 0 < Γ) : 0 < criticalCoupling2D norm R Γ := by
  rw [criticalCoupling2D_def]; cases norm <;> positivity

theorem criticalCoupling2D_iff (norm : AlignmentNormalisation) {R : ℝ} (hR : 0 < R) (γ Γ : ℝ) :
    linearisedPrefactor norm R γ = Γ ↔ γ = criticalCoupling2D norm R Γ := by
  rw [linearisedPrefactor_def, criticalCoupling2D_def]
  have hpiR : 0 < π * R ^ 2 := by positivity
  cases norm
  · constructor <;> intro h <;> linarith
  · exact ⟨fun h ↦ eq_div_of_mul_eq hpiR.ne' (by linarith),
      fun h ↦ by rw [h]; field_simp [hpiR.ne']⟩
  · exact ⟨fun h ↦ eq_div_of_mul_eq hpiR.ne' (by linarith),
      fun h ↦ by rw [h]; field_simp [hpiR.ne']⟩
  · exact ⟨fun h ↦ eq_div_of_mul_eq Real.pi_ne_zero h,
      fun h ↦ by rw [h]; field_simp [Real.pi_ne_zero]⟩

theorem criticalCoupling2D_lt_iff (norm : AlignmentNormalisation) {R : ℝ} (hR : 0 < R) (γ Γ : ℝ) :
    Γ < linearisedPrefactor norm R γ ↔ criticalCoupling2D norm R Γ < γ := by
  rw [linearisedPrefactor_def, criticalCoupling2D_def]
  have hpiR : 0 < π * R ^ 2 := by positivity
  cases norm
  · constructor <;> intro h <;> linarith
  · rw [div_lt_iff₀ hpiR]; constructor <;> intro h <;> nlinarith
  · rw [div_lt_iff₀ hpiR]; constructor <;> intro h <;> nlinarith
  · exact (div_lt_iff₀ Real.pi_pos).symm

theorem linearisedPrefactor_le_iff_le_criticalCoupling2D (norm : AlignmentNormalisation)
    {R : ℝ} (hR : 0 < R) (γ Γ : ℝ) :
    linearisedPrefactor norm R γ ≤ Γ ↔ γ ≤ criticalCoupling2D norm R Γ := by
  rw [← not_lt, criticalCoupling2D_lt_iff norm hR, not_lt]

theorem linearisedPrefactor_nonneg (norm : AlignmentNormalisation) (R : ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    0 ≤ linearisedPrefactor norm R γ := by
  rw [linearisedPrefactor_def]; cases norm <;> positivity

/-! ### Section 3.4: One-dimensional spatial reduction (`subsec:numerics-h0`) -/

theorem volume_closedBall_real (x : ℝ) {R : ℝ} (hR : 0 ≤ R) :
    ∫ _ in Metric.closedBall x R, (1 : ℝ) = 2 * R := by
  rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real_def, Real.volume_closedBall,
    ENNReal.toReal_ofReal (by linarith)]

/-- One-dimensional interval Fourier factor `S_R^{1D}(k) = sin(k R) / (k R)` with
`S_R^{1D}(0) = 1` (`subsec:numerics-h0`). -/
def intervalBesselFactor1D (R k : ℝ) : ℝ := if k = 0 then 1 else Real.sin (k * R) / (k * R)

theorem intervalBesselFactor1D_def (R k : ℝ) :
    intervalBesselFactor1D R k = if k = 0 then 1 else Real.sin (k * R) / (k * R) := rfl

@[simp]
theorem intervalBesselFactor1D_zero (R : ℝ) : intervalBesselFactor1D R 0 = 1 := by
  simp [intervalBesselFactor1D]

theorem intervalBesselFactor1D_of_ne_zero (R : ℝ) {k : ℝ} (hk : k ≠ 0) :
    intervalBesselFactor1D R k = Real.sin (k * R) / (k * R) := by
  simp [intervalBesselFactor1D, hk]

theorem integral_closedBall_real_cexp {R : ℝ} (hR : 0 < R) (k : ℝ) :
    ((2 * R : ℝ)⁻¹ : ℂ) *
        ∫ s in Metric.closedBall (0 : ℝ) R, Complex.exp (Complex.I * ((k * s : ℝ) : ℂ)) =
      (intervalBesselFactor1D R k : ℂ) := by
  rw [Real.closedBall_eq_Icc, zero_sub, zero_add,
    ← setIntegral_congr_set Ioc_ae_eq_Icc, ← intervalIntegral.integral_of_le (by linarith)]
  rcases eq_or_ne k 0 with rfl | hk
  · have h2R : ((2 * R : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
    simp only [zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      intervalIntegral.integral_const, sub_neg_eq_add, intervalBesselFactor1D_zero,
      Complex.ofReal_one, Complex.real_smul, mul_one]
    rw [show R + R = 2 * R by ring, inv_mul_cancel₀ h2R]
  · have hcongr : (fun s : ℝ ↦ Complex.exp (Complex.I * ((k * s : ℝ) : ℂ))) =
        fun s : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (s : ℂ)) :=
      funext fun s ↦ by congr 1; push_cast; ring
    rw [hcongr, integral_cexp_I_mul hk (-R) R, intervalBesselFactor1D_of_ne_zero R hk]
    have hsin : Complex.exp (Complex.I * (k : ℂ) * (R : ℂ)) -
        Complex.exp (Complex.I * (k : ℂ) * ((-R : ℝ) : ℂ)) =
        2 * Complex.I * (Real.sin (k * R) : ℂ) := by
      rw [Complex.ofReal_sin, Complex.sin,
        show Complex.I * (k : ℂ) * (R : ℂ) = ((k * R : ℝ) : ℂ) * Complex.I by push_cast; ring,
        show Complex.I * (k : ℂ) * ((-R : ℝ) : ℂ) = -(((k * R : ℝ) : ℂ) * Complex.I) by
          push_cast; ring]
      field_simp [Complex.I_ne_zero]; ring_nf; rw [Complex.I_sq]; ring
    rw [hsin]; push_cast
    field_simp [Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr hk, Complex.ofReal_ne_zero.mpr hR.ne']

theorem intervalBesselFactor1D_lt_one {R : ℝ} (hR : 0 < R) {k : ℝ} (hk : k ≠ 0) :
    intervalBesselFactor1D R k < 1 := by
  rw [intervalBesselFactor1D_of_ne_zero R hk]
  rcases lt_or_gt_of_ne (mul_ne_zero hk hR.ne') with hneg | hpos
  · have hlt := Real.sin_lt (neg_pos.mpr hneg); rw [Real.sin_neg] at hlt
    rw [div_lt_one_of_neg hneg]; linarith
  · exact (div_lt_one hpos).mpr (Real.sin_lt hpos)

theorem intervalBesselFactor1D_le_one {R : ℝ} (hR : 0 < R) (k : ℝ) :
    intervalBesselFactor1D R k ≤ 1 := by
  rcases eq_or_ne k 0 with rfl | hk <;> [simp; exact (intervalBesselFactor1D_lt_one hR hk).le]

theorem abs_intervalBesselFactor1D_le_one (R k : ℝ) : |intervalBesselFactor1D R k| ≤ 1 := by
  rcases eq_or_ne k 0 with rfl | hk
  · simp
  · rw [intervalBesselFactor1D_of_ne_zero R hk]
    rcases eq_or_ne (k * R) 0 with h0 | hz
    · simp [h0]
    · rw [abs_div, div_le_one (abs_pos.mpr hz)]; exact Real.abs_sin_le_abs

theorem intervalBesselFactor1D_eq_one_iff {R : ℝ} (hR : 0 < R) (k : ℝ) :
    intervalBesselFactor1D R k = 1 ↔ k = 0 :=
  ⟨fun h ↦ by by_contra hk; exact (intervalBesselFactor1D_lt_one hR hk).ne h,
    fun h ↦ by subst h; simp⟩

/-- Linearised alignment prefactor in 1D (`subsec:numerics-h0`), replacing `π R²` by `2 R`. -/
def linearisedPrefactor1D (norm : AlignmentNormalisation) (R γ : ℝ) : ℝ :=
  match norm with
  | .full => γ / 2
  | .unnormalised => γ * R
  | .partialTheta => γ * R
  | .partialX => γ * π

theorem linearisedPrefactor1D_def (norm : AlignmentNormalisation) (R γ : ℝ) :
    linearisedPrefactor1D norm R γ = match norm with
      | .full => γ / 2
      | .unnormalised => γ * R
      | .partialTheta => γ * R
      | .partialX => γ * π := rfl

/-- Critical alignment coupling `γ_c` in 1D (`subsec:numerics-h0`, lines 479–482):
`2Γ` (fully normalised), `Γ / R` (unnormalised or partial in `θ`), `Γ / π` (partial in `x`). -/
def criticalCoupling1D (norm : AlignmentNormalisation) (R Γ : ℝ) : ℝ :=
  match norm with
  | .full => 2 * Γ
  | .unnormalised => Γ / R
  | .partialTheta => Γ / R
  | .partialX => Γ / π

theorem criticalCoupling1D_def (norm : AlignmentNormalisation) (R Γ : ℝ) :
    criticalCoupling1D norm R Γ = match norm with
      | .full => 2 * Γ
      | .unnormalised => Γ / R
      | .partialTheta => Γ / R
      | .partialX => Γ / π := rfl

theorem criticalCoupling1D_iff (norm : AlignmentNormalisation) {R : ℝ} (hR : 0 < R) (γ Γ : ℝ) :
    linearisedPrefactor1D norm R γ = Γ ↔ γ = criticalCoupling1D norm R Γ := by
  rw [linearisedPrefactor1D_def, criticalCoupling1D_def]
  cases norm
  · constructor <;> intro h <;> linarith
  · exact ⟨fun h ↦ eq_div_of_mul_eq hR.ne' h, fun h ↦ by rw [h]; field_simp [hR.ne']⟩
  · exact ⟨fun h ↦ eq_div_of_mul_eq hR.ne' h, fun h ↦ by rw [h]; field_simp [hR.ne']⟩
  · exact ⟨fun h ↦ eq_div_of_mul_eq Real.pi_ne_zero h,
      fun h ↦ by rw [h]; field_simp [Real.pi_ne_zero]⟩

theorem criticalCoupling1D_lt_iff (norm : AlignmentNormalisation) {R : ℝ} (hR : 0 < R) (γ Γ : ℝ) :
    Γ < linearisedPrefactor1D norm R γ ↔ criticalCoupling1D norm R Γ < γ := by
  rw [linearisedPrefactor1D_def, criticalCoupling1D_def]
  cases norm
  · constructor <;> intro h <;> linarith
  · exact (div_lt_iff₀ hR).symm
  · exact (div_lt_iff₀ hR).symm
  · exact (div_lt_iff₀ Real.pi_pos).symm

end Papers.arxiv_2603_18185
