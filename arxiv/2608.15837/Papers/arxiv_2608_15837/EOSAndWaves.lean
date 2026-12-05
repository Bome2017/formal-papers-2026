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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Basic.Real.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Equations of State and Characteristic MHD Wave Speeds (§2.1–§2.2)

Formalization of the thermodynamic closures and characteristic MHD wave speeds from Chen, Demattè,
Boscheri, and Millmore (`arXiv:2608.15837`):

1. **Characteristic MHD wave speeds** (`§2`, lines 433–451): `soundSpeedSq`, `alfvenSpeed`,
   `alfvenSpeedSq`, `magSpeedSq`, `magnetosonicDisc`, `fastMagnetosonicSpeedSq`,
   `slowMagnetosonicSpeedSq`, discriminant nonnegativity, Vieta identities, quadratic root
   equations, and the canonical ordering `0 ≤ c_s^2 ≤ c_a^2 ≤ c_f^2` and `c_a^2 ≤ c_B^2`.
2. **Ideal gas, general cubic, and Redlich–Kwong equations of state** (`§2.1–§2.2`, lines 456–534):
   `idealGasPressure`, `idealGasInternalEnergy`, `idealInternalEnergy`, `idealPressureOfEnergy`,
   `idealSoundSpeedSq`, `cubicPressure`, `cubicU`, `cubicInternalEnergy`, `rkAttraction`,
   `rkAttractionDeriv`, `rkPressure`, `rkInternalEnergy`, `rkSoundSpeedSq`, exact partial
   derivatives, thermodynamic consistency, and `rkSoundSpeedSq_eq_thermodynamic`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) inside `namespace Papers.arxiv_2608_15837`.
-/

public section

namespace Papers.arxiv_2608_15837

/-! ## 1. Characteristic Wave Speeds (§2) -/

section WaveSpeeds

/-- Squared adiabatic sound speed `a^2 = ∂p/∂ρ + (p / ρ^2) * ∂p/∂e` (`main.tex`, line 435). -/
noncomputable def soundSpeedSq (dp_dρ dp_de ρ p : ℝ) : ℝ :=
  dp_dρ + (p / ρ ^ 2) * dp_de

/-- Definitional unfolding of `soundSpeedSq`. -/
theorem soundSpeedSq_def :
    soundSpeedSq = fun dp_dρ dp_de ρ p ↦ dp_dρ + (p / ρ ^ 2) * dp_de :=
  (rfl)

/-- Evaluation formula for `soundSpeedSq`. -/
@[simp, grind =]
theorem soundSpeedSq_apply (dp_dρ dp_de ρ p : ℝ) :
    soundSpeedSq dp_dρ dp_de ρ p = dp_dρ + (p / ρ ^ 2) * dp_de :=
  (rfl)

/-- Normal Alfvén wave speed `c_a = Bx / √ρ` (`main.tex`, line 436). -/
noncomputable def alfvenSpeed (ρ Bx : ℝ) : ℝ :=
  Bx / Real.sqrt ρ

/-- Definitional unfolding of `alfvenSpeed`. -/
theorem alfvenSpeed_def :
    alfvenSpeed = fun ρ Bx ↦ Bx / Real.sqrt ρ :=
  (rfl)

/-- Evaluation formula for `alfvenSpeed`. -/
@[simp, grind =]
theorem alfvenSpeed_apply (ρ Bx : ℝ) :
    alfvenSpeed ρ Bx = Bx / Real.sqrt ρ :=
  (rfl)

/-- Squared normal Alfvén wave speed `c_a^2 = Bx^2 / ρ`. -/
noncomputable def alfvenSpeedSq (ρ Bx : ℝ) : ℝ :=
  Bx ^ 2 / ρ

/-- Definitional unfolding of `alfvenSpeedSq`. -/
theorem alfvenSpeedSq_def :
    alfvenSpeedSq = fun ρ Bx ↦ Bx ^ 2 / ρ :=
  (rfl)

/-- Evaluation formula for `alfvenSpeedSq`. -/
@[simp, grind =]
theorem alfvenSpeedSq_apply (ρ Bx : ℝ) :
    alfvenSpeedSq ρ Bx = Bx ^ 2 / ρ :=
  (rfl)

/-- Identity `c_a^2 = Bx^2 / ρ` for nonnegative density `0 ≤ ρ`. -/
theorem alfvenSpeed_sq {ρ : ℝ} (hρ : 0 ≤ ρ) (Bx : ℝ) :
    alfvenSpeed ρ Bx ^ 2 = alfvenSpeedSq ρ Bx := by
  simp only [alfvenSpeed_apply, alfvenSpeedSq_apply, div_pow, Real.sq_sqrt hρ]

/-- Nonnegativity of `alfvenSpeedSq` when `0 ≤ ρ`. -/
theorem alfvenSpeedSq_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (Bx : ℝ) :
    0 ≤ alfvenSpeedSq ρ Bx := by
  rw [alfvenSpeedSq_apply]
  positivity

/-- Squared total magnetic wave speed `c_B^2 = (Bx^2 + By^2 + Bz^2) / ρ` (line 663). -/
noncomputable def magSpeedSq (ρ Bx By Bz : ℝ) : ℝ :=
  (Bx ^ 2 + By ^ 2 + Bz ^ 2) / ρ

/-- Definitional unfolding of `magSpeedSq`. -/
theorem magSpeedSq_def :
    magSpeedSq = fun ρ Bx By Bz ↦ (Bx ^ 2 + By ^ 2 + Bz ^ 2) / ρ :=
  (rfl)

/-- Evaluation formula for `magSpeedSq`. -/
@[simp, grind =]
theorem magSpeedSq_apply (ρ Bx By Bz : ℝ) :
    magSpeedSq ρ Bx By Bz = (Bx ^ 2 + By ^ 2 + Bz ^ 2) / ρ :=
  (rfl)

/-- Nonnegativity of `magSpeedSq` when `0 ≤ ρ`. -/
theorem magSpeedSq_nonneg {ρ : ℝ} (hρ : 0 ≤ ρ) (Bx By Bz : ℝ) :
    0 ≤ magSpeedSq ρ Bx By Bz := by
  rw [magSpeedSq_apply]
  positivity

/-- Ordering `c_a^2 ≤ c_B^2` when `0 ≤ ρ`. -/
theorem alfvenSpeedSq_le_magSpeedSq {ρ : ℝ} (hρ : 0 ≤ ρ) (Bx By Bz : ℝ) :
    alfvenSpeedSq ρ Bx ≤ magSpeedSq ρ Bx By Bz := by
  simp only [alfvenSpeedSq_apply, magSpeedSq_apply]
  apply div_le_div_of_nonneg_right _ hρ
  nlinarith [sq_nonneg By, sq_nonneg Bz]

/-- Magnetosonic discriminant `(c_B^2 + a^2)^2 - 4 * Bx^2 * a^2 / ρ` (lines 442–448). -/
noncomputable def magnetosonicDisc (a2 ρ Bx By Bz : ℝ) : ℝ :=
  (magSpeedSq ρ Bx By Bz + a2) ^ 2 - 4 * Bx ^ 2 * a2 / ρ

/-- Definitional unfolding of `magnetosonicDisc`. -/
theorem magnetosonicDisc_def :
    magnetosonicDisc = fun a2 ρ Bx By Bz ↦
      (magSpeedSq ρ Bx By Bz + a2) ^ 2 - 4 * Bx ^ 2 * a2 / ρ :=
  (rfl)

/-- Evaluation formula for `magnetosonicDisc`. -/
@[simp, grind =]
theorem magnetosonicDisc_apply (a2 ρ Bx By Bz : ℝ) :
    magnetosonicDisc a2 ρ Bx By Bz =
      (magSpeedSq ρ Bx By Bz + a2) ^ 2 - 4 * Bx ^ 2 * a2 / ρ :=
  (rfl)

/-- Fast magnetosonic wave speed squared `c_f^2` (lines 437–450). -/
noncomputable def fastMagnetosonicSpeedSq (a2 ρ Bx By Bz : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (magSpeedSq ρ Bx By Bz + a2 + Real.sqrt (magnetosonicDisc a2 ρ Bx By Bz))

/-- Definitional unfolding of `fastMagnetosonicSpeedSq`. -/
theorem fastMagnetosonicSpeedSq_def :
    fastMagnetosonicSpeedSq = fun a2 ρ Bx By Bz ↦
      (1 / 2 : ℝ) * (magSpeedSq ρ Bx By Bz + a2 + Real.sqrt (magnetosonicDisc a2 ρ Bx By Bz)) :=
  (rfl)

/-- Evaluation formula for `fastMagnetosonicSpeedSq`. -/
@[simp, grind =]
theorem fastMagnetosonicSpeedSq_apply (a2 ρ Bx By Bz : ℝ) :
    fastMagnetosonicSpeedSq a2 ρ Bx By Bz =
      (1 / 2 : ℝ) * (magSpeedSq ρ Bx By Bz + a2 + Real.sqrt (magnetosonicDisc a2 ρ Bx By Bz)) :=
  (rfl)

/-- Slow magnetosonic wave speed squared `c_s^2` (lines 437–450). -/
noncomputable def slowMagnetosonicSpeedSq (a2 ρ Bx By Bz : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (magSpeedSq ρ Bx By Bz + a2 - Real.sqrt (magnetosonicDisc a2 ρ Bx By Bz))

/-- Definitional unfolding of `slowMagnetosonicSpeedSq`. -/
theorem slowMagnetosonicSpeedSq_def :
    slowMagnetosonicSpeedSq = fun a2 ρ Bx By Bz ↦
      (1 / 2 : ℝ) * (magSpeedSq ρ Bx By Bz + a2 - Real.sqrt (magnetosonicDisc a2 ρ Bx By Bz)) :=
  (rfl)

/-- Evaluation formula for `slowMagnetosonicSpeedSq`. -/
@[simp, grind =]
theorem slowMagnetosonicSpeedSq_apply (a2 ρ Bx By Bz : ℝ) :
    slowMagnetosonicSpeedSq a2 ρ Bx By Bz =
      (1 / 2 : ℝ) * (magSpeedSq ρ Bx By Bz + a2 - Real.sqrt (magnetosonicDisc a2 ρ Bx By Bz)) :=
  (rfl)

/-- Sum-of-squares decomposition of the magnetosonic discriminant. -/
theorem magnetosonicDisc_eq_sq_add (a2 ρ Bx By Bz : ℝ) :
    magnetosonicDisc a2 ρ Bx By Bz =
      (magSpeedSq ρ Bx By Bz - a2) ^ 2 + 4 * (By ^ 2 + Bz ^ 2) * a2 / ρ := by
  simp only [magnetosonicDisc_apply, magSpeedSq_apply]
  by_cases hρ : ρ = 0
  · simp [hρ]
  · field_simp
    ring

/-- Nonnegativity of the magnetosonic discriminant for `0 ≤ a2` and `0 ≤ ρ`. -/
theorem magnetosonicDisc_nonneg {a2 ρ : ℝ} (ha2 : 0 ≤ a2) (hρ : 0 ≤ ρ) (Bx By Bz : ℝ) :
    0 ≤ magnetosonicDisc a2 ρ Bx By Bz := by
  rw [magnetosonicDisc_eq_sq_add]
  positivity

/-- Vieta trace identity `c_f^2 + c_s^2 = c_B^2 + a^2`. -/
theorem fastMagnetosonicSpeedSq_add_slowMagnetosonicSpeedSq (a2 ρ Bx By Bz : ℝ) :
    fastMagnetosonicSpeedSq a2 ρ Bx By Bz + slowMagnetosonicSpeedSq a2 ρ Bx By Bz =
      magSpeedSq ρ Bx By Bz + a2 := by
  simp only [fastMagnetosonicSpeedSq_apply, slowMagnetosonicSpeedSq_apply]
  ring

/-- Vieta product identity `c_f^2 * c_s^2 = c_a^2 * a^2` when `0 ≤ a2` and `0 ≤ ρ`. -/
theorem fastMagnetosonicSpeedSq_mul_slowMagnetosonicSpeedSq {a2 ρ : ℝ} (ha2 : 0 ≤ a2)
    (hρ : 0 ≤ ρ) (Bx By Bz : ℝ) :
    fastMagnetosonicSpeedSq a2 ρ Bx By Bz * slowMagnetosonicSpeedSq a2 ρ Bx By Bz =
      alfvenSpeedSq ρ Bx * a2 := by
  have hdisc := magnetosonicDisc_nonneg ha2 hρ Bx By Bz
  simp only [fastMagnetosonicSpeedSq_apply, slowMagnetosonicSpeedSq_apply, alfvenSpeedSq_apply]
  have hsq : Real.sqrt (magnetosonicDisc a2 ρ Bx By Bz) ^ 2 = magnetosonicDisc a2 ρ Bx By Bz :=
    Real.sq_sqrt hdisc
  calc
    (1 / 2 : ℝ) * (magSpeedSq ρ Bx By Bz + a2 + Real.sqrt (magnetosonicDisc a2 ρ Bx By Bz)) *
        ((1 / 2 : ℝ) * (magSpeedSq ρ Bx By Bz + a2 - Real.sqrt (magnetosonicDisc a2 ρ Bx By Bz)))
      = (1 / 4 : ℝ) * ((magSpeedSq ρ Bx By Bz + a2) ^ 2 -
          Real.sqrt (magnetosonicDisc a2 ρ Bx By Bz) ^ 2) := by ring
    _ = (1 / 4 : ℝ) * ((magSpeedSq ρ Bx By Bz + a2) ^ 2 - magnetosonicDisc a2 ρ Bx By Bz) := by
          rw [hsq]
    _ = Bx ^ 2 / ρ * a2 := by
          rw [magnetosonicDisc_apply]
          ring

/-- Nonnegativity `0 ≤ c_s^2` when `0 ≤ a2` and `0 ≤ ρ`. -/
theorem slowMagnetosonicSpeedSq_nonneg {a2 ρ : ℝ} (ha2 : 0 ≤ a2) (hρ : 0 ≤ ρ) (Bx By Bz : ℝ) :
    0 ≤ slowMagnetosonicSpeedSq a2 ρ Bx By Bz := by
  have hsum_nonneg : 0 ≤ magSpeedSq ρ Bx By Bz + a2 :=
    add_nonneg (magSpeedSq_nonneg hρ Bx By Bz) ha2
  have hdisc_le : magnetosonicDisc a2 ρ Bx By Bz ≤ (magSpeedSq ρ Bx By Bz + a2) ^ 2 := by
    rw [magnetosonicDisc_apply]
    have h4 : 0 ≤ 4 * Bx ^ 2 * a2 / ρ := by positivity
    linarith
  have hsqrt_le : Real.sqrt (magnetosonicDisc a2 ρ Bx By Bz) ≤ magSpeedSq ρ Bx By Bz + a2 := by
    rw [← Real.sqrt_sq hsum_nonneg]
    exact Real.sqrt_le_sqrt hdisc_le
  rw [slowMagnetosonicSpeedSq_apply]
  linarith

private theorem sq_two_alfven_sub_le_magnetosonicDisc (a2 ρ Bx By Bz : ℝ) :
    (2 * alfvenSpeedSq ρ Bx - (magSpeedSq ρ Bx By Bz + a2)) ^ 2 ≤
      magnetosonicDisc a2 ρ Bx By Bz := by
  have hdiff : magnetosonicDisc a2 ρ Bx By Bz -
      (2 * alfvenSpeedSq ρ Bx - (magSpeedSq ρ Bx By Bz + a2)) ^ 2 =
      4 * (By ^ 2 + Bz ^ 2) * Bx ^ 2 / ρ ^ 2 := by
    simp only [magnetosonicDisc_apply, alfvenSpeedSq_apply, magSpeedSq_apply]
    by_cases h0 : ρ = 0
    · simp [h0]
    · field_simp
      ring
  have hnonneg : 0 ≤ 4 * (By ^ 2 + Bz ^ 2) * Bx ^ 2 / ρ ^ 2 := by positivity
  linarith

/-- Ordering `c_s^2 ≤ c_a^2` unconditionally. -/
theorem slowMagnetosonicSpeedSq_le_alfvenSpeedSq (a2 ρ Bx By Bz : ℝ) :
    slowMagnetosonicSpeedSq a2 ρ Bx By Bz ≤ alfvenSpeedSq ρ Bx := by
  have hle := sq_two_alfven_sub_le_magnetosonicDisc a2 ρ Bx By Bz
  have habs : |2 * alfvenSpeedSq ρ Bx - (magSpeedSq ρ Bx By Bz + a2)| ≤
      Real.sqrt (magnetosonicDisc a2 ρ Bx By Bz) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hle
  have hneg := neg_le_of_abs_le habs
  rw [slowMagnetosonicSpeedSq_apply]
  linarith

/-- Ordering `c_a^2 ≤ c_f^2` unconditionally. -/
theorem alfvenSpeedSq_le_fastMagnetosonicSpeedSq (a2 ρ Bx By Bz : ℝ) :
    alfvenSpeedSq ρ Bx ≤ fastMagnetosonicSpeedSq a2 ρ Bx By Bz := by
  have hle := sq_two_alfven_sub_le_magnetosonicDisc a2 ρ Bx By Bz
  have habs : |2 * alfvenSpeedSq ρ Bx - (magSpeedSq ρ Bx By Bz + a2)| ≤
      Real.sqrt (magnetosonicDisc a2 ρ Bx By Bz) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt hle
  have hpos := le_of_abs_le habs
  rw [fastMagnetosonicSpeedSq_apply]
  linarith

/-- Nonnegativity `0 ≤ c_f^2` when `0 ≤ ρ`. -/
theorem fastMagnetosonicSpeedSq_nonneg (a2 : ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) (Bx By Bz : ℝ) :
    0 ≤ fastMagnetosonicSpeedSq a2 ρ Bx By Bz :=
  le_trans (alfvenSpeedSq_nonneg hρ Bx) (alfvenSpeedSq_le_fastMagnetosonicSpeedSq a2 ρ Bx By Bz)

/-- Characteristic quadratic equation satisfied by `c_f^2`. -/
theorem fastMagnetosonicSpeedSq_sq {a2 ρ : ℝ} (ha2 : 0 ≤ a2) (hρ : 0 ≤ ρ) (Bx By Bz : ℝ) :
    fastMagnetosonicSpeedSq a2 ρ Bx By Bz ^ 2 -
      (magSpeedSq ρ Bx By Bz + a2) * fastMagnetosonicSpeedSq a2 ρ Bx By Bz +
      alfvenSpeedSq ρ Bx * a2 = 0 := by
  have hsum := fastMagnetosonicSpeedSq_add_slowMagnetosonicSpeedSq a2 ρ Bx By Bz
  have hprod := fastMagnetosonicSpeedSq_mul_slowMagnetosonicSpeedSq ha2 hρ Bx By Bz
  calc
    fastMagnetosonicSpeedSq a2 ρ Bx By Bz ^ 2 -
        (magSpeedSq ρ Bx By Bz + a2) * fastMagnetosonicSpeedSq a2 ρ Bx By Bz +
        alfvenSpeedSq ρ Bx * a2
      = fastMagnetosonicSpeedSq a2 ρ Bx By Bz ^ 2 -
          (fastMagnetosonicSpeedSq a2 ρ Bx By Bz + slowMagnetosonicSpeedSq a2 ρ Bx By Bz) *
            fastMagnetosonicSpeedSq a2 ρ Bx By Bz +
          fastMagnetosonicSpeedSq a2 ρ Bx By Bz * slowMagnetosonicSpeedSq a2 ρ Bx By Bz := by
          rw [← hsum, ← hprod]
    _ = 0 := by ring

/-- Characteristic quadratic equation satisfied by `c_s^2`. -/
theorem slowMagnetosonicSpeedSq_sq {a2 ρ : ℝ} (ha2 : 0 ≤ a2) (hρ : 0 ≤ ρ) (Bx By Bz : ℝ) :
    slowMagnetosonicSpeedSq a2 ρ Bx By Bz ^ 2 -
      (magSpeedSq ρ Bx By Bz + a2) * slowMagnetosonicSpeedSq a2 ρ Bx By Bz +
      alfvenSpeedSq ρ Bx * a2 = 0 := by
  have hsum := fastMagnetosonicSpeedSq_add_slowMagnetosonicSpeedSq a2 ρ Bx By Bz
  have hprod := fastMagnetosonicSpeedSq_mul_slowMagnetosonicSpeedSq ha2 hρ Bx By Bz
  calc
    slowMagnetosonicSpeedSq a2 ρ Bx By Bz ^ 2 -
        (magSpeedSq ρ Bx By Bz + a2) * slowMagnetosonicSpeedSq a2 ρ Bx By Bz +
        alfvenSpeedSq ρ Bx * a2
      = slowMagnetosonicSpeedSq a2 ρ Bx By Bz ^ 2 -
          (fastMagnetosonicSpeedSq a2 ρ Bx By Bz + slowMagnetosonicSpeedSq a2 ρ Bx By Bz) *
            slowMagnetosonicSpeedSq a2 ρ Bx By Bz +
          fastMagnetosonicSpeedSq a2 ρ Bx By Bz * slowMagnetosonicSpeedSq a2 ρ Bx By Bz := by
          rw [← hsum, ← hprod]
    _ = 0 := by ring

end WaveSpeeds

/-! ## 2. Ideal Gas, General Cubic, and Redlich–Kwong Equations of State (§2.1–§2.2) -/

section EquationsOfState

/-- Ideal gas thermal equation of state `p = ρ * R * T` (`main.tex`, line 460). -/
noncomputable def idealGasPressure (ρ R T : ℝ) : ℝ :=
  ρ * R * T

/-- Definitional unfolding of `idealGasPressure`. -/
theorem idealGasPressure_def :
    idealGasPressure = fun ρ R T ↦ ρ * R * T :=
  (rfl)

/-- Evaluation formula for `idealGasPressure`. -/
@[simp, grind =]
theorem idealGasPressure_apply (ρ R T : ℝ) :
    idealGasPressure ρ R T = ρ * R * T :=
  (rfl)

/-- Ideal gas caloric equation of state `e = c_v * T` (`main.tex`, line 460). -/
noncomputable def idealGasInternalEnergy (c_v T : ℝ) : ℝ :=
  c_v * T

/-- Definitional unfolding of `idealGasInternalEnergy`. -/
theorem idealGasInternalEnergy_def :
    idealGasInternalEnergy = fun c_v T ↦ c_v * T :=
  (rfl)

/-- Evaluation formula for `idealGasInternalEnergy`. -/
@[simp, grind =]
theorem idealGasInternalEnergy_apply (c_v T : ℝ) :
    idealGasInternalEnergy c_v T = c_v * T :=
  (rfl)

/-- Ideal gas internal energy `e(p, ρ) = p / ((γ - 1) * ρ)` (`main.tex`, line 466). -/
noncomputable def idealInternalEnergy (γ p ρ : ℝ) : ℝ :=
  p / ((γ - 1) * ρ)

/-- Definitional unfolding of `idealInternalEnergy`. -/
theorem idealInternalEnergy_def :
    idealInternalEnergy = fun γ p ρ ↦ p / ((γ - 1) * ρ) :=
  (rfl)

/-- Evaluation formula for `idealInternalEnergy`. -/
@[simp, grind =]
theorem idealInternalEnergy_apply (γ p ρ : ℝ) :
    idealInternalEnergy γ p ρ = p / ((γ - 1) * ρ) :=
  (rfl)

/-- Ideal gas pressure `p(ρ, e) = (γ - 1) * ρ * e`. -/
noncomputable def idealPressureOfEnergy (γ ρ e : ℝ) : ℝ :=
  (γ - 1) * ρ * e

/-- Definitional unfolding of `idealPressureOfEnergy`. -/
theorem idealPressureOfEnergy_def :
    idealPressureOfEnergy = fun γ ρ e ↦ (γ - 1) * ρ * e :=
  (rfl)

/-- Evaluation formula for `idealPressureOfEnergy`. -/
@[simp, grind =]
theorem idealPressureOfEnergy_apply (γ ρ e : ℝ) :
    idealPressureOfEnergy γ ρ e = (γ - 1) * ρ * e :=
  (rfl)

/-- Compatibility of `idealInternalEnergy` with `idealGasPressure`, `idealGasInternalEnergy`, and
Mayer's relation `c_p - c_v = R`. -/
theorem idealInternalEnergy_eq_c_v_mul_T {γ c_p c_v R ρ p T : ℝ}
    (hc_v : c_v ≠ 0) (hR : R ≠ 0) (hmayer : c_p - c_v = R) (hγ : γ = c_p / c_v)
    (hρ : ρ ≠ 0) (hp : p = idealGasPressure ρ R T) :
    idealInternalEnergy γ p ρ = idealGasInternalEnergy c_v T := by
  simp only [idealInternalEnergy_apply, idealGasInternalEnergy_apply, hp, idealGasPressure_apply,
    hγ]
  have hsub : c_p / c_v - 1 = R / c_v := by
    rw [← hmayer]
    field_simp
  rw [hsub]
  field_simp

/-- Right inverse `p(ρ, e(p, ρ)) = p` for ideal gas when `γ ≠ 1` and `ρ ≠ 0`. -/
theorem idealPressureOfEnergy_idealInternalEnergy {γ ρ p : ℝ} (hγ : γ ≠ 1) (hρ : ρ ≠ 0) :
    idealPressureOfEnergy γ ρ (idealInternalEnergy γ p ρ) = p := by
  simp only [idealPressureOfEnergy_apply, idealInternalEnergy_apply]
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  field_simp

/-- Left inverse `e(p(ρ, e), ρ) = e` for ideal gas when `γ ≠ 1` and `ρ ≠ 0`. -/
theorem idealInternalEnergy_idealPressureOfEnergy {γ ρ e : ℝ} (hγ : γ ≠ 1) (hρ : ρ ≠ 0) :
    idealInternalEnergy γ (idealPressureOfEnergy γ ρ e) ρ = e := by
  simp only [idealInternalEnergy_apply, idealPressureOfEnergy_apply]
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  field_simp

/-- Partial derivative `∂p/∂ρ|_e = (γ - 1) * e` for ideal gas. -/
theorem hasDerivAt_idealPressureOfEnergy_rho (γ ρ e : ℝ) :
    HasDerivAt (fun r ↦ idealPressureOfEnergy γ r e) ((γ - 1) * e) ρ := by
  have h := ((hasDerivAt_id ρ).const_mul (γ - 1)).mul_const e
  simpa [idealPressureOfEnergy_def, mul_assoc] using h

/-- Partial derivative `∂p/∂e|_ρ = (γ - 1) * ρ` for ideal gas. -/
theorem hasDerivAt_idealPressureOfEnergy_energy (γ ρ e : ℝ) :
    HasDerivAt (fun e' ↦ idealPressureOfEnergy γ ρ e') ((γ - 1) * ρ) e := by
  have h := (hasDerivAt_id e).const_mul ((γ - 1) * ρ)
  simpa [idealPressureOfEnergy_def, mul_assoc] using h

/-- Ideal-gas squared sound speed `a^2 = γ * p / ρ` (`main.tex`, line 474). -/
theorem idealSoundSpeedSq {γ ρ e p : ℝ} (hρ : ρ ≠ 0) (hp : p = idealPressureOfEnergy γ ρ e) :
    soundSpeedSq ((γ - 1) * e) ((γ - 1) * ρ) ρ p = γ * p / ρ := by
  simp only [soundSpeedSq_apply, hp, idealPressureOfEnergy_apply]
  field_simp
  ring

/-- General cubic thermal EOS `p(T, v_sp)` (`v_sp = 1 / ρ`, `main.tex`, lines 482–483). -/
noncomputable def cubicPressure (R b r1 r2 : ℝ) (aFn : ℝ → ℝ) (T vsp : ℝ) : ℝ :=
  R * T / (vsp - b) - aFn T / ((vsp - b * r1) * (vsp - b * r2))

/-- Definitional unfolding of `cubicPressure`. -/
theorem cubicPressure_def :
    cubicPressure = fun R b r1 r2 aFn T vsp ↦
      R * T / (vsp - b) - aFn T / ((vsp - b * r1) * (vsp - b * r2)) :=
  (rfl)

/-- Evaluation formula for `cubicPressure`. -/
@[simp, grind =]
theorem cubicPressure_apply (R b r1 r2 : ℝ) (aFn : ℝ → ℝ) (T vsp : ℝ) :
    cubicPressure R b r1 r2 aFn T vsp =
      R * T / (vsp - b) - aFn T / ((vsp - b * r1) * (vsp - b * r2)) :=
  (rfl)

/-- Dimensionless logarithmic integral `U(v_sp, b, r1, r2)` (`main.tex`, line 496). -/
noncomputable def cubicU (b r1 r2 vsp : ℝ) : ℝ :=
  (1 / (r1 - r2)) * Real.log ((vsp - b * r1) / (vsp - b * r2))

/-- Definitional unfolding of `cubicU`. -/
theorem cubicU_def :
    cubicU = fun b r1 r2 vsp ↦ (1 / (r1 - r2)) * Real.log ((vsp - b * r1) / (vsp - b * r2)) :=
  (rfl)

/-- Evaluation formula for `cubicU`. -/
@[simp, grind =]
theorem cubicU_apply (b r1 r2 vsp : ℝ) :
    cubicU b r1 r2 vsp = (1 / (r1 - r2)) * Real.log ((vsp - b * r1) / (vsp - b * r2)) :=
  (rfl)

/-- General cubic caloric EOS `e(T, v_sp)` (`main.tex`, line 491). -/
noncomputable def cubicInternalEnergy (c_v b r1 r2 : ℝ) (aFn aDerivFn : ℝ → ℝ) (T vsp : ℝ) : ℝ :=
  c_v * T + ((aFn T - T * aDerivFn T) / b) * cubicU b r1 r2 vsp

/-- Definitional unfolding of `cubicInternalEnergy`. -/
theorem cubicInternalEnergy_def :
    cubicInternalEnergy = fun c_v b r1 r2 aFn aDerivFn T vsp ↦
      c_v * T + ((aFn T - T * aDerivFn T) / b) * cubicU b r1 r2 vsp :=
  (rfl)

/-- Evaluation formula for `cubicInternalEnergy`. -/
@[simp, grind =]
theorem cubicInternalEnergy_apply (c_v b r1 r2 : ℝ) (aFn aDerivFn : ℝ → ℝ) (T vsp : ℝ) :
    cubicInternalEnergy c_v b r1 r2 aFn aDerivFn T vsp =
      c_v * T + ((aFn T - T * aDerivFn T) / b) * cubicU b r1 r2 vsp :=
  (rfl)

/-- Derivative of `cubicU` with respect to specific volume `v_sp`. -/
theorem hasDerivAt_cubicU {b r1 r2 vsp : ℝ} (hr : r1 ≠ r2)
    (h1 : vsp - b * r1 ≠ 0) (h2 : vsp - b * r2 ≠ 0) :
    HasDerivAt (cubicU b r1 r2) (b / ((vsp - b * r1) * (vsp - b * r2))) vsp := by
  have hf1 : HasDerivAt (fun v ↦ v - b * r1) 1 vsp := (hasDerivAt_id vsp).sub_const (b * r1)
  have hf2 : HasDerivAt (fun v ↦ v - b * r2) 1 vsp := (hasDerivAt_id vsp).sub_const (b * r2)
  have hq : HasDerivAt (fun v ↦ (v - b * r1) / (v - b * r2))
      ((1 * (vsp - b * r2) - (vsp - b * r1) * 1) / (vsp - b * r2) ^ 2) vsp :=
    hf1.div hf2 h2
  have hq_ne : (vsp - b * r1) / (vsp - b * r2) ≠ 0 := div_ne_zero h1 h2
  have hlog : HasDerivAt (fun v ↦ Real.log ((v - b * r1) / (v - b * r2)))
      (((1 * (vsp - b * r2) - (vsp - b * r1) * 1) / (vsp - b * r2) ^ 2) /
        ((vsp - b * r1) / (vsp - b * r2))) vsp :=
    hq.log hq_ne
  have hmul := hlog.const_mul (1 / (r1 - r2))
  have hr_ne : r1 - r2 ≠ 0 := sub_ne_zero.mpr hr
  have heq : (1 / (r1 - r2)) * (((1 * (vsp - b * r2) - (vsp - b * r1) * 1) / (vsp - b * r2) ^ 2) /
      ((vsp - b * r1) / (vsp - b * r2))) =
      b / ((vsp - b * r1) * (vsp - b * r2)) := by
    field_simp
    ring
  have hmul' : HasDerivAt (fun v ↦ (1 / (r1 - r2)) * Real.log ((v - b * r1) / (v - b * r2)))
      (b / ((vsp - b * r1) * (vsp - b * r2))) vsp :=
    hmul.congr_deriv heq
  simpa [cubicU_def] using hmul'

/-- Partial derivative `∂e/∂v_sp|_T` for the general cubic caloric EOS. -/
theorem hasDerivAt_cubicInternalEnergy_vsp {c_v b r1 r2 T vsp : ℝ}
    (aFn aDerivFn : ℝ → ℝ) (hb : b ≠ 0) (hr : r1 ≠ r2)
    (h1 : vsp - b * r1 ≠ 0) (h2 : vsp - b * r2 ≠ 0) :
    HasDerivAt (cubicInternalEnergy c_v b r1 r2 aFn aDerivFn T)
      ((aFn T - T * aDerivFn T) / ((vsp - b * r1) * (vsp - b * r2))) vsp := by
  have hu := (hasDerivAt_cubicU hr h1 h2).const_mul ((aFn T - T * aDerivFn T) / b)
  have hadd := hu.const_add (c_v * T)
  have heq : ((aFn T - T * aDerivFn T) / b) * (b / ((vsp - b * r1) * (vsp - b * r2))) =
      (aFn T - T * aDerivFn T) / ((vsp - b * r1) * (vsp - b * r2)) := by
    field_simp
  have hadd' : HasDerivAt
      (fun v ↦ c_v * T + ((aFn T - T * aDerivFn T) / b) * cubicU b r1 r2 v)
      ((aFn T - T * aDerivFn T) / ((vsp - b * r1) * (vsp - b * r2))) vsp :=
    hadd.congr_deriv heq
  simpa [cubicInternalEnergy_def] using hadd'

/-- Partial derivative `∂p/∂v_sp|_T` for the general cubic thermal EOS. -/
theorem hasDerivAt_cubicPressure_vsp {R b r1 r2 T vsp : ℝ} (aFn : ℝ → ℝ)
    (hb : vsp - b ≠ 0) (h1 : vsp - b * r1 ≠ 0) (h2 : vsp - b * r2 ≠ 0) :
    HasDerivAt (cubicPressure R b r1 r2 aFn T)
      (-(R * T) / (vsp - b) ^ 2 +
        aFn T * (2 * vsp - b * (r1 + r2)) / ((vsp - b * r1) * (vsp - b * r2)) ^ 2) vsp := by
  have hlin : HasDerivAt (fun v ↦ v - b) 1 vsp := (hasDerivAt_id vsp).sub_const b
  have hterm1 : HasDerivAt (fun v ↦ R * T / (v - b))
      ((0 * (vsp - b) - R * T * 1) / (vsp - b) ^ 2) vsp :=
    (hasDerivAt_const vsp (R * T)).div hlin hb
  have hd1 : HasDerivAt (fun v ↦ v - b * r1) 1 vsp := (hasDerivAt_id vsp).sub_const (b * r1)
  have hd2 : HasDerivAt (fun v ↦ v - b * r2) 1 vsp := (hasDerivAt_id vsp).sub_const (b * r2)
  have hden : HasDerivAt (fun v ↦ (v - b * r1) * (v - b * r2))
      (1 * (vsp - b * r2) + (vsp - b * r1) * 1) vsp :=
    hd1.mul hd2
  have hden_ne : (vsp - b * r1) * (vsp - b * r2) ≠ 0 := mul_ne_zero h1 h2
  have hterm2 : HasDerivAt (fun v ↦ aFn T / ((v - b * r1) * (v - b * r2)))
      ((0 * ((vsp - b * r1) * (vsp - b * r2)) -
        aFn T * (1 * (vsp - b * r2) + (vsp - b * r1) * 1)) /
        ((vsp - b * r1) * (vsp - b * r2)) ^ 2) vsp :=
    (hasDerivAt_const vsp (aFn T)).div hden hden_ne
  have hsub := hterm1.sub hterm2
  have heq : (0 * (vsp - b) - R * T * 1) / (vsp - b) ^ 2 -
      (0 * ((vsp - b * r1) * (vsp - b * r2)) -
        aFn T * (1 * (vsp - b * r2) + (vsp - b * r1) * 1)) /
        ((vsp - b * r1) * (vsp - b * r2)) ^ 2 =
      -(R * T) / (vsp - b) ^ 2 +
        aFn T * (2 * vsp - b * (r1 + r2)) / ((vsp - b * r1) * (vsp - b * r2)) ^ 2 := by
    field_simp
    ring
  have hsub' : HasDerivAt
      (fun v ↦ R * T / (v - b) - aFn T / ((v - b * r1) * (v - b * r2)))
      (-(R * T) / (vsp - b) ^ 2 +
        aFn T * (2 * vsp - b * (r1 + r2)) / ((vsp - b * r1) * (vsp - b * r2)) ^ 2) vsp :=
    hsub.congr_deriv heq
  simpa [cubicPressure_def] using hsub'

/-- Partial derivative `∂p/∂T|_{v_sp}` for the general cubic thermal EOS. -/
theorem hasDerivAt_cubicPressure_T {R b r1 r2 T vsp : ℝ} {aFn : ℝ → ℝ} {a' : ℝ}
    (ha : HasDerivAt aFn a' T) :
    HasDerivAt (fun T' ↦ cubicPressure R b r1 r2 aFn T' vsp)
      (R / (vsp - b) - a' / ((vsp - b * r1) * (vsp - b * r2))) T := by
  have h1 : HasDerivAt (fun T' ↦ R * T' / (vsp - b)) (R * 1 / (vsp - b)) T :=
    ((hasDerivAt_id T).const_mul R).div_const (vsp - b)
  have h2 : HasDerivAt (fun T' ↦ aFn T' / ((vsp - b * r1) * (vsp - b * r2)))
      (a' / ((vsp - b * r1) * (vsp - b * r2))) T :=
    ha.div_const ((vsp - b * r1) * (vsp - b * r2))
  have hsub := h1.sub h2
  have heq : R * 1 / (vsp - b) - a' / ((vsp - b * r1) * (vsp - b * r2)) =
      R / (vsp - b) - a' / ((vsp - b * r1) * (vsp - b * r2)) := by
    ring
  have hsub' : HasDerivAt
      (fun T' ↦ R * T' / (vsp - b) - aFn T' / ((vsp - b * r1) * (vsp - b * r2)))
      (R / (vsp - b) - a' / ((vsp - b * r1) * (vsp - b * r2))) T :=
    hsub.congr_deriv heq
  simpa [cubicPressure_def] using hsub'

/-- Maxwell thermodynamic consistency identity `T ∂p/∂T - p = ∂e/∂v_sp` for general cubic EOS. -/
theorem cubic_thermodynamic_consistency (R b r1 r2 T vsp : ℝ) (aFn aDerivFn : ℝ → ℝ) :
    T * (R / (vsp - b) - aDerivFn T / ((vsp - b * r1) * (vsp - b * r2))) -
      cubicPressure R b r1 r2 aFn T vsp =
      (aFn T - T * aDerivFn T) / ((vsp - b * r1) * (vsp - b * r2)) := by
  rw [cubicPressure_apply]
  ring

/-- Redlich–Kwong attractive parameter `a(T) = a0 / √T` (`main.tex`, line 505). -/
noncomputable def rkAttraction (a0 T : ℝ) : ℝ :=
  a0 / Real.sqrt T

/-- Definitional unfolding of `rkAttraction`. -/
theorem rkAttraction_def :
    rkAttraction = fun a0 T ↦ a0 / Real.sqrt T :=
  (rfl)

/-- Evaluation formula for `rkAttraction`. -/
@[simp, grind =]
theorem rkAttraction_apply (a0 T : ℝ) :
    rkAttraction a0 T = a0 / Real.sqrt T :=
  (rfl)

/-- Derivative `a'(T) = -(1/2) * a0 / (T * √T)` of the Redlich–Kwong attraction parameter. -/
noncomputable def rkAttractionDeriv (a0 T : ℝ) : ℝ :=
  -(1 / 2 : ℝ) * a0 / (T * Real.sqrt T)

/-- Definitional unfolding of `rkAttractionDeriv`. -/
theorem rkAttractionDeriv_def :
    rkAttractionDeriv = fun a0 T ↦ -(1 / 2 : ℝ) * a0 / (T * Real.sqrt T) :=
  (rfl)

/-- Evaluation formula for `rkAttractionDeriv`. -/
@[simp, grind =]
theorem rkAttractionDeriv_apply (a0 T : ℝ) :
    rkAttractionDeriv a0 T = -(1 / 2 : ℝ) * a0 / (T * Real.sqrt T) :=
  (rfl)

/-- Derivative of `rkAttraction a0` for `0 < T`. -/
theorem hasDerivAt_rkAttraction (a0 : ℝ) {T : ℝ} (hT : 0 < T) :
    HasDerivAt (rkAttraction a0) (rkAttractionDeriv a0 T) T := by
  have hT_ne : T ≠ 0 := ne_of_gt hT
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt T)) T := Real.hasDerivAt_sqrt hT_ne
  have hsqrt_ne : Real.sqrt T ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hT)
  have hdiv := (hasDerivAt_const T a0).div hsqrt hsqrt_ne
  have hsq : Real.sqrt T ^ 2 = T := Real.sq_sqrt (le_of_lt hT)
  have heq : (0 * Real.sqrt T - a0 * (1 / (2 * Real.sqrt T))) / Real.sqrt T ^ 2 =
      rkAttractionDeriv a0 T := by
    rw [rkAttractionDeriv_apply, hsq]
    field_simp
    ring
  have hdiv' : HasDerivAt (fun t ↦ a0 / Real.sqrt t) (rkAttractionDeriv a0 T) T :=
    hdiv.congr_deriv heq
  simpa [rkAttraction_def] using hdiv'

/-- Algebraic identity `a(T) - T a'(T) = (3/2) a(T)` for `0 < T`. -/
theorem rkAttraction_sub_mul_deriv {a0 T : ℝ} (hT : 0 < T) :
    rkAttraction a0 T - T * rkAttractionDeriv a0 T = (3 / 2 : ℝ) * rkAttraction a0 T := by
  simp only [rkAttraction_apply, rkAttractionDeriv_apply]
  have hT_ne : T ≠ 0 := ne_of_gt hT
  field_simp
  ring

/-- Redlich–Kwong thermal equation of state `p(T, v_sp)` (`r1 = 0`, `r2 = -1`, line 503). -/
noncomputable def rkPressure (R b a0 T vsp : ℝ) : ℝ :=
  cubicPressure R b 0 (-1) (rkAttraction a0) T vsp

/-- Definitional unfolding of `rkPressure`. -/
theorem rkPressure_def :
    rkPressure = fun R b a0 T vsp ↦ cubicPressure R b 0 (-1) (rkAttraction a0) T vsp :=
  (rfl)

/-- Evaluation formula for `rkPressure`. -/
@[simp, grind =]
theorem rkPressure_apply (R b a0 T vsp : ℝ) :
    rkPressure R b a0 T vsp = R * T / (vsp - b) - rkAttraction a0 T / (vsp * (vsp + b)) := by
  simp only [rkPressure_def, cubicPressure_apply]
  ring

/-- Redlich–Kwong caloric equation of state `e(T, v_sp)` (`r1 = 0`, `r2 = -1`). -/
noncomputable def rkInternalEnergy (c_v b a0 T vsp : ℝ) : ℝ :=
  cubicInternalEnergy c_v b 0 (-1) (rkAttraction a0) (rkAttractionDeriv a0) T vsp

/-- Definitional unfolding of `rkInternalEnergy`. -/
theorem rkInternalEnergy_def :
    rkInternalEnergy = fun c_v b a0 T vsp ↦
      cubicInternalEnergy c_v b 0 (-1) (rkAttraction a0) (rkAttractionDeriv a0) T vsp :=
  (rfl)

/-- Evaluation formula for `rkInternalEnergy`. -/
@[simp, grind =]
theorem rkInternalEnergy_apply (c_v b a0 T vsp : ℝ) :
    rkInternalEnergy c_v b a0 T vsp =
      c_v * T + ((rkAttraction a0 T - T * rkAttractionDeriv a0 T) / b) *
        Real.log (vsp / (vsp + b)) := by
  simp only [rkInternalEnergy_def, cubicInternalEnergy_apply, cubicU_apply]
  ring

/-- Simplified Redlich–Kwong caloric formula for `0 < T`. -/
theorem rkInternalEnergy_eq {c_v b a0 T vsp : ℝ} (hT : 0 < T) :
    rkInternalEnergy c_v b a0 T vsp =
      c_v * T + ((3 / 2 : ℝ) * rkAttraction a0 T / b) * Real.log (vsp / (vsp + b)) := by
  rw [rkInternalEnergy_apply, rkAttraction_sub_mul_deriv hT]

/-- Partial derivative `∂p/∂v_sp|_T` for the Redlich–Kwong EOS. -/
noncomputable def rkPressure_dVsp (R b a0 T vsp : ℝ) : ℝ :=
  -(R * T) / (vsp - b) ^ 2 +
    rkAttraction a0 T * (1 / (vsp ^ 2 * (vsp + b)) + 1 / (vsp * (vsp + b) ^ 2))

/-- Definitional unfolding of `rkPressure_dVsp`. -/
theorem rkPressure_dVsp_def :
    rkPressure_dVsp = fun R b a0 T vsp ↦
      -(R * T) / (vsp - b) ^ 2 +
        rkAttraction a0 T * (1 / (vsp ^ 2 * (vsp + b)) + 1 / (vsp * (vsp + b) ^ 2)) :=
  (rfl)

/-- Evaluation formula for `rkPressure_dVsp`. -/
@[simp, grind =]
theorem rkPressure_dVsp_apply (R b a0 T vsp : ℝ) :
    rkPressure_dVsp R b a0 T vsp =
      -(R * T) / (vsp - b) ^ 2 +
        rkAttraction a0 T * (1 / (vsp ^ 2 * (vsp + b)) + 1 / (vsp * (vsp + b) ^ 2)) :=
  (rfl)

/-- Partial derivative `∂p/∂T|_{v_sp}` for the Redlich–Kwong EOS. -/
noncomputable def rkPressure_dT (R b a0 T vsp : ℝ) : ℝ :=
  R / (vsp - b) - rkAttractionDeriv a0 T / (vsp * (vsp + b))

/-- Definitional unfolding of `rkPressure_dT`. -/
theorem rkPressure_dT_def :
    rkPressure_dT = fun R b a0 T vsp ↦
      R / (vsp - b) - rkAttractionDeriv a0 T / (vsp * (vsp + b)) :=
  (rfl)

/-- Evaluation formula for `rkPressure_dT`. -/
@[simp, grind =]
theorem rkPressure_dT_apply (R b a0 T vsp : ℝ) :
    rkPressure_dT R b a0 T vsp =
      R / (vsp - b) - rkAttractionDeriv a0 T / (vsp * (vsp + b)) :=
  (rfl)

/-- Volume derivative of `rkPressure` matches `rkPressure_dVsp`. -/
theorem hasDerivAt_rkPressure_vsp {R b a0 T vsp : ℝ}
    (hb : vsp - b ≠ 0) (hv : vsp ≠ 0) (hvb : vsp + b ≠ 0) :
    HasDerivAt (rkPressure R b a0 T) (rkPressure_dVsp R b a0 T vsp) vsp := by
  have h1 : vsp - b * 0 ≠ 0 := by simpa using hv
  have h2 : vsp - b * (-1) ≠ 0 := by simpa [sub_eq_add_neg, neg_mul] using hvb
  have h := hasDerivAt_cubicPressure_vsp (R := R) (T := T) (rkAttraction a0) hb h1 h2
  have heq : -(R * T) / (vsp - b) ^ 2 +
      rkAttraction a0 T * (2 * vsp - b * (0 + -1)) /
        ((vsp - b * 0) * (vsp - b * (-1))) ^ 2 =
      rkPressure_dVsp R b a0 T vsp := by
    rw [rkPressure_dVsp_apply]
    simp only [mul_zero, sub_zero, mul_neg, mul_one, sub_neg_eq_add, zero_add]
    field_simp
    ring
  have h' : HasDerivAt (cubicPressure R b 0 (-1) (rkAttraction a0) T)
      (rkPressure_dVsp R b a0 T vsp) vsp :=
    h.congr_deriv heq
  have hfun : cubicPressure R b 0 (-1) (rkAttraction a0) T = rkPressure R b a0 T := by
    ext v
    rw [rkPressure_def]
  rwa [hfun] at h'

/-- Temperature derivative of `rkPressure` matches `rkPressure_dT` when `0 < T`. -/
theorem hasDerivAt_rkPressure_T {R b a0 T vsp : ℝ} (hT : 0 < T) :
    HasDerivAt (fun T' ↦ rkPressure R b a0 T' vsp) (rkPressure_dT R b a0 T vsp) T := by
  have h := hasDerivAt_cubicPressure_T (R := R) (b := b) (r1 := 0) (r2 := -1) (vsp := vsp)
    (hasDerivAt_rkAttraction a0 hT)
  have heq : R / (vsp - b) - rkAttractionDeriv a0 T / ((vsp - b * 0) * (vsp - b * (-1))) =
      rkPressure_dT R b a0 T vsp := by
    rw [rkPressure_dT_apply]
    ring
  have h' : HasDerivAt (fun T' ↦ cubicPressure R b 0 (-1) (rkAttraction a0) T' vsp)
      (rkPressure_dT R b a0 T vsp) T :=
    h.congr_deriv heq
  simpa [rkPressure_def] using h'

/-- Redlich–Kwong squared sound speed (`main.tex`, lines 517–533) with `v_sp = 1 / ρ`. Note that
`main.tex:527` writes the parameter `c_v` directly in `(T / (ρ^2 c_v)) (∂p/∂T)^2` rather than
`(∂e/∂T)_{v_sp}`; this definition reproduces that formula verbatim. -/
noncomputable def rkSoundSpeedSq (R c_v b a0 T ρ : ℝ) : ℝ :=
  let vsp := 1 / ρ
  (R * T / (vsp - b) ^ 2) * (1 / ρ ^ 2) -
    (rkAttraction a0 T / ρ ^ 2) *
      (1 / (vsp ^ 2 * (vsp + b)) + 1 / (vsp * (vsp + b) ^ 2)) +
    (T / (ρ ^ 2 * c_v)) *
      (R / (vsp - b) - rkAttractionDeriv a0 T / (vsp * (vsp + b))) ^ 2

/-- Definitional unfolding of `rkSoundSpeedSq`. -/
theorem rkSoundSpeedSq_def :
    rkSoundSpeedSq = fun R c_v b a0 T ρ ↦
      let vsp := 1 / ρ
      (R * T / (vsp - b) ^ 2) * (1 / ρ ^ 2) -
        (rkAttraction a0 T / ρ ^ 2) *
          (1 / (vsp ^ 2 * (vsp + b)) + 1 / (vsp * (vsp + b) ^ 2)) +
        (T / (ρ ^ 2 * c_v)) *
          (R / (vsp - b) - rkAttractionDeriv a0 T / (vsp * (vsp + b))) ^ 2 :=
  (rfl)

/-- Evaluation formula for `rkSoundSpeedSq`. -/
@[simp, grind =]
theorem rkSoundSpeedSq_apply (R c_v b a0 T ρ : ℝ) :
    rkSoundSpeedSq R c_v b a0 T ρ =
      let vsp := 1 / ρ
      (R * T / (vsp - b) ^ 2) * (1 / ρ ^ 2) -
        (rkAttraction a0 T / ρ ^ 2) *
          (1 / (vsp ^ 2 * (vsp + b)) + 1 / (vsp * (vsp + b) ^ 2)) +
        (T / (ρ ^ 2 * c_v)) *
          (R / (vsp - b) - rkAttractionDeriv a0 T / (vsp * (vsp + b))) ^ 2 :=
  (rfl)

/-- Exact thermodynamic identity `a^2 = -(1/ρ^2) ∂p/∂v_sp|_T + (T/(ρ^2 c_v)) (∂p/∂T|_{v_sp})^2`
for the Redlich–Kwong equation of state. -/
theorem rkSoundSpeedSq_eq_thermodynamic (R c_v b a0 T ρ : ℝ) :
    rkSoundSpeedSq R c_v b a0 T ρ =
      -(1 / ρ ^ 2) * rkPressure_dVsp R b a0 T (1 / ρ) +
        (T / (ρ ^ 2 * c_v)) * (rkPressure_dT R b a0 T (1 / ρ)) ^ 2 := by
  simp only [rkSoundSpeedSq_apply, rkPressure_dVsp_apply, rkPressure_dT_apply]
  ring

end EquationsOfState

end Papers.arxiv_2608_15837
