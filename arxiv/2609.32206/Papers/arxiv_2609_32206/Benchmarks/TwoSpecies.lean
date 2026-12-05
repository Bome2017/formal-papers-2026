module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dauda Gambo, James A. Rossmanith,
   "Positivity-preserving semi-Lagrangian discontinuous Galerkin methods for multi-species
   Vlasov-Ampère models of plasma", arXiv:2609.32206 (v1), https://arxiv.org/abs/2609.32206.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_32206.Benchmarks.SingleSpecies

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.2: Two-Species Benchmarks (MMS, IAW, IASW, KEEN)

Formalization under standard Lean axioms of Section 4.2 of Gambo
and Rossmanith, *Positivity-preserving semi-Lagrangian discontinuous Galerkin methods for
multi-species Vlasov–Ampère models of plasma* (`arXiv:2609.32206v1`,
`main.tex` lines 1876–2327).

## Main declarations

* **Two-species MMS (`\S\ref{subsec:mms_two_species}`)**: `mmsTwoA`, `mmsTwoB`, `mmsTwoFi`,
  `mmsTwoFe`, `mmsTwoF`, `mmsTwoE`, `mmsTwoPsiI`, `mmsTwoPsiE`, `mmsTwoPsi`, `mmsTwoS2`,
  `mmsTwoF_nonneg`, `mmsTwoFi_va1DRho`, `mmsTwoFe_va1DRho`, `mmsTwoFi_va1DRhoU`,
  `mmsTwoFe_va1DRhoU`, `mmsTwo_vlasov_eq`, `mmsTwo_gauss_eq`, `mmsTwo_ampere_eq`,
  `mmsTwo_periodicity`, `mmsTwo_problemA_char_duhamel`, `mmsTwo_problemA_update`,
  `mmsTwo_params_witness`.
* **Ion-acoustic wave (`\S\ref{subsec:iaw}`)**: `iawF0`, `iawE0`, `iawF0_nonneg`, `iawF0_pos`,
  `iaw_va1DRho`, `iaw_va1DRhoU`, `iaw_gauss_eq`, `iaw_periodicity`, `iaw_params_witness`.
* **Ion-acoustic shock (`\S\ref{subsec:iasw}`)**: `iaswNi0`, `iaswNe0`, `iaswN0`, `iaswDriftVel`,
  `iaswF0`, `iaswE0`, `iaswNi0_nonneg`, `iaswNe0_nonneg`, `iaswF0_nonneg`, `iaswF0_pos`,
  `iasw_va1DRho`, `iasw_va1DRhoU`, `iaswE0_deriv`, `iasw_gauss_eq`, `iasw_periodicity`,
  `iasw_zero_total_charge`, `iasw_params_witness`.
* **KEEN wave (`\S\ref{subsec:keen}`)**: `keenF0`, `keenE0`, `keenEnvelopeG`, `keenEnvelopeA`,
  `keenPondE`, `keenEffectiveE`, `keenDensityHarmonic`, `keenF0_nonneg`, `keenF0_pos`,
  `keen_va1DRho`, `keen_va1DRhoU`, `keen_gauss_eq`, `keen_zero_total_charge`,
  `keenEnvelopeG_abs_lt_one`, `keenEnvelopeA_zero`, `keenEnvelopeA_le_one`, `keenPondE_zero`,
  `keenEffectiveE_zero`, `keenDensityHarmonic_nonneg`, `keenDensityHarmonic_const`,
  `keen_params_witness`.

## Source correspondence

* `main.tex` (`arXiv:2609.32206v1`), lines 1876–2327:
  - `\S\ref{subsec:mms_two_species}`: `\eqref{eq:mms_vlasov_two}`–`\eqref{eq:mms_SL_update_A_two}`
  - `\S\ref{subsec:iaw}`: lines 2057–2082
  - `\S\ref{subsec:iasw}`: `\eqref{eq:iasw_ic}`, `\eqref{eq:iasw_params}`
  - `\S\ref{subsec:keen}`: `\eqref{eq:keen_ic}`–`\eqref{eq:keen_density_harmonics}`

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology Interval BigOperators

namespace Papers.arxiv_2609_32206

/-! ### 1. Private Gaussian, Maxwellian, and Periodicity Helpers -/

section Helpers

private lemma odd_integral_zero {g : ℝ → ℝ} (hodd : ∀ v : ℝ, g (-v) = -g v) :
    ∫ v : ℝ, g v = 0 := by
  have hneg : (∫ v : ℝ, g (-v)) = ∫ v : ℝ, g v := integral_neg_eq_self g volume
  rw [show (fun v : ℝ ↦ g (-v)) = fun v ↦ -g v from funext hodd, integral_neg] at hneg
  linarith

private lemma integral_maxwellian (m T : ℝ) (hm : 0 < m) (hT : 0 < T) (u0 : ℝ) :
    ∫ v : ℝ, Real.sqrt (m / (2 * Real.pi * T)) *
      Real.exp (-(m * (v - u0) ^ 2 / (2 * T))) = 1 := by
  let b : ℝ := m / (2 * T)
  have hb : 0 < b := div_pos hm (mul_pos two_pos hT)
  have heq : (fun v : ℝ ↦ Real.exp (-(m * (v - u0) ^ 2 / (2 * T)))) =
      fun v ↦ Real.exp (-b * (v - u0) ^ 2) := funext fun v ↦ by simp only [b]; ring_nf
  rw [integral_const_mul, heq, integral_sub_right_eq_self (fun v : ℝ ↦ Real.exp (-b * v ^ 2)) u0]
  have hg := integral_gaussian b
  rw [show (fun v : ℝ ↦ Real.exp (-b * v ^ 2)) = fun v ↦ Real.exp (-b * v ^ 2) from rfl] at hg
  rw [hg, ← Real.sqrt_mul (div_nonneg hm.le (by positivity))]
  have hprod : (m / (2 * Real.pi * T)) * (Real.pi / b) = 1 := by
    simp only [b]; field_simp [hm.ne', hT.ne', Real.pi_ne_zero]
  rw [hprod, Real.sqrt_one]

private lemma integral_mul_maxwellian (m T : ℝ) (hm : 0 < m) (hT : 0 < T) (u0 : ℝ) :
    ∫ v : ℝ, v * (Real.sqrt (m / (2 * Real.pi * T)) *
      Real.exp (-(m * (v - u0) ^ 2 / (2 * T)))) = u0 := by
  let b : ℝ := m / (2 * T)
  let c : ℝ := Real.sqrt (m / (2 * Real.pi * T))
  have hb : 0 < b := div_pos hm (mul_pos two_pos hT)
  have h0b : Integrable (fun v : ℝ ↦ Real.exp (-b * v ^ 2)) volume :=
    (integrable_exp_neg_mul_sq hb).congr (ae_of_all _ fun _ ↦ by ring_nf)
  have h1b : Integrable (fun v : ℝ ↦ v * Real.exp (-b * v ^ 2)) volume :=
    (integrable_mul_exp_neg_mul_sq hb).congr (ae_of_all _ fun _ ↦ by ring_nf)
  have hfun : (fun v : ℝ ↦ v * (c * Real.exp (-(m * (v - u0) ^ 2 / (2 * T))))) =
      fun v ↦ c * ((v - u0) * Real.exp (-b * (v - u0) ^ 2)) +
        u0 * (c * Real.exp (-(m * (v - u0) ^ 2 / (2 * T)))) :=
    funext fun v ↦ by simp only [b]; ring_nf
  have hi1 : Integrable (fun v : ℝ ↦ c * ((v - u0) * Real.exp (-b * (v - u0) ^ 2))) volume :=
    (h1b.comp_sub_right u0).const_mul c
  have hi2 : Integrable
      (fun v : ℝ ↦ u0 * (c * Real.exp (-(m * (v - u0) ^ 2 / (2 * T))))) volume := by
    have heq : (fun v : ℝ ↦ u0 * (c * Real.exp (-(m * (v - u0) ^ 2 / (2 * T))))) =
        fun v ↦ (u0 * c) * Real.exp (-b * (v - u0) ^ 2) :=
      funext fun v ↦ by simp only [b]; ring_nf
    rw [heq]; exact (h0b.comp_sub_right u0).const_mul (u0 * c)
  rw [hfun, integral_add hi1 hi2, integral_const_mul,
    integral_sub_right_eq_self (fun v : ℝ ↦ v * Real.exp (-b * v ^ 2)) u0,
    odd_integral_zero (fun _ ↦ by ring_nf), mul_zero, zero_add,
    integral_const_mul, integral_maxwellian m T hm hT u0, mul_one]

private lemma integral_mms_gaussian :
    ∫ v : ℝ, Real.exp (-((4 * v - 1) ^ 2 / 4)) = Real.sqrt Real.pi / 2 := by
  rw [show (fun v : ℝ ↦ Real.exp (-((4 * v - 1) ^ 2 / 4))) =
    fun v ↦ Real.exp (-4 * (v - 1 / 4) ^ 2) from funext fun _ ↦ by ring_nf,
    integral_sub_right_eq_self (fun v : ℝ ↦ Real.exp (-4 * v ^ 2)) (1 / 4)]
  have hg := integral_gaussian (4 : ℝ)
  rw [show (fun v : ℝ ↦ Real.exp (-(4 : ℝ) * v ^ 2)) =
    fun v ↦ Real.exp (-4 * v ^ 2) from funext fun _ ↦ by ring_nf] at hg
  rw [hg, Real.sqrt_div Real.pi_pos.le,
    show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma integral_mul_mms_gaussian :
    ∫ v : ℝ, v * Real.exp (-((4 * v - 1) ^ 2 / 4)) = Real.sqrt Real.pi / 8 := by
  have h0b : Integrable (fun v : ℝ ↦ Real.exp (-4 * v ^ 2)) volume :=
    (integrable_exp_neg_mul_sq (b := (4 : ℝ)) (by norm_num)).congr (ae_of_all _ fun _ ↦ by ring_nf)
  have h1b : Integrable (fun v : ℝ ↦ v * Real.exp (-4 * v ^ 2)) volume :=
    (integrable_mul_exp_neg_mul_sq (b := (4 : ℝ)) (by norm_num)).congr
      (ae_of_all _ fun _ ↦ by ring_nf)
  have hfun : (fun v : ℝ ↦ v * Real.exp (-((4 * v - 1) ^ 2 / 4))) =
      fun v ↦ (v - 1 / 4) * Real.exp (-4 * (v - 1 / 4) ^ 2) +
        (1 / 4 : ℝ) * Real.exp (-4 * (v - 1 / 4) ^ 2) := funext fun _ ↦ by ring_nf
  rw [hfun, integral_add (h1b.comp_sub_right (1 / 4)) ((h0b.comp_sub_right (1 / 4)).const_mul _),
    integral_const_mul,
    integral_sub_right_eq_self (fun v : ℝ ↦ v * Real.exp (-4 * v ^ 2)) (1 / 4),
    odd_integral_zero (fun _ ↦ by ring_nf), zero_add,
    show (fun v : ℝ ↦ Real.exp (-4 * (v - 1 / 4) ^ 2)) =
      fun v ↦ Real.exp (-((4 * v - 1) ^ 2 / 4)) from funext fun _ ↦ by ring_nf,
    integral_mms_gaussian]
  ring

private lemma abs_one_add_mul_trig_nonneg {a trig : ℝ} (ha : |a| ≤ 1) (htrig : |trig| ≤ 1) :
    0 ≤ 1 + a * trig := by
  have hbound : |a * trig| ≤ 1 := by
    rw [abs_mul]
    calc |a| * |trig| ≤ 1 * 1 := mul_le_mul ha htrig (abs_nonneg _) zero_le_one
      _ = 1 := one_mul 1
  linarith [(abs_le.mp hbound).1]

private lemma cos_two_pi_div_periodic {L : ℝ} (hL : L ≠ 0) (x : ℝ) :
    Real.cos ((2 * Real.pi / L) * (x + L)) = Real.cos ((2 * Real.pi / L) * x) := by
  rw [show (2 * Real.pi / L) * (x + L) = (2 * Real.pi / L) * x + 2 * Real.pi by
    field_simp [hL], Real.cos_add_two_pi]

private lemma sin_two_pi_div_periodic {L : ℝ} (hL : L ≠ 0) (x : ℝ) :
    Real.sin ((2 * Real.pi / L) * (x + L)) = Real.sin ((2 * Real.pi / L) * x) := by
  rw [show (2 * Real.pi / L) * (x + L) = (2 * Real.pi / L) * x + 2 * Real.pi by
    field_simp [hL], Real.sin_add_two_pi]

end Helpers

/-! ### 2. Two-Species Method of Manufactured Solution -/

section TwoSpeciesMMS

/-- Auxiliary traveling sine wave `A(t, x) = \sin(2x - 2\pi t)`. -/
def mmsTwoA (t x : ℝ) : ℝ := Real.sin (2 * x - 2 * Real.pi * t)

/-- Explicit defining formula for `mmsTwoA`. -/
theorem mmsTwoA_def (t x : ℝ) : mmsTwoA t x = Real.sin (2 * x - 2 * Real.pi * t) := rfl

/-- Auxiliary traveling cosine wave `B(t, x) = \cos(2x - 2\pi t)`. -/
def mmsTwoB (t x : ℝ) : ℝ := Real.cos (2 * x - 2 * Real.pi * t)

/-- Explicit defining formula for `mmsTwoB`. -/
theorem mmsTwoB_def (t x : ℝ) : mmsTwoB t x = Real.cos (2 * x - 2 * Real.pi * t) := rfl

/-- Manufactured ion distribution:
`f_i(t, x, v) = \exp(-(4v - 1)^2 / 4) (2 - A(t, x))`. -/
def mmsTwoFi (t x v : ℝ) : ℝ := Real.exp (-((4 * v - 1) ^ 2 / 4)) * (2 - mmsTwoA t x)

/-- Explicit defining formula for `mmsTwoFi`. -/
theorem mmsTwoFi_def (t x v : ℝ) :
    mmsTwoFi t x v = Real.exp (-((4 * v - 1) ^ 2 / 4)) * (2 - mmsTwoA t x) := rfl

/-- Manufactured electron distribution:
`f_e(t, x, v) = \exp(-(4v - 1)^2 / 4) (2 - B(t, x))`. -/
def mmsTwoFe (t x v : ℝ) : ℝ := Real.exp (-((4 * v - 1) ^ 2 / 4)) * (2 - mmsTwoB t x)

/-- Explicit defining formula for `mmsTwoFe`. -/
theorem mmsTwoFe_def (t x v : ℝ) :
    mmsTwoFe t x v = Real.exp (-((4 * v - 1) ^ 2 / 4)) * (2 - mmsTwoB t x) := rfl

/-- Two-species manufactured distribution indexed by `s : Fin 2` (`0` = ion, `1` = electron). -/
def mmsTwoF (s : Fin 2) (t x v : ℝ) : ℝ :=
  if s = 0 then mmsTwoFi t x v else mmsTwoFe t x v

/-- Explicit defining formula for `mmsTwoF`. -/
theorem mmsTwoF_def (s : Fin 2) (t x v : ℝ) :
    mmsTwoF s t x v = if s = 0 then mmsTwoFi t x v else mmsTwoFe t x v := rfl

/-- Ion branch (`s = 0`) evaluation of `mmsTwoF`. -/
@[simp, grind =]
theorem mmsTwoF_zero (t x v : ℝ) : mmsTwoF 0 t x v = mmsTwoFi t x v := rfl

/-- Electron branch (`s = 1`) evaluation of `mmsTwoF`. -/
@[simp, grind =]
theorem mmsTwoF_one (t x v : ℝ) : mmsTwoF 1 t x v = mmsTwoFe t x v := rfl

/-- Manufactured electric field:
`E(t, x) = (\sqrt{\pi} / 4)(A(t, x) + B(t, x))`. -/
def mmsTwoE (t x : ℝ) : ℝ := (Real.sqrt Real.pi / 4) * (mmsTwoA t x + mmsTwoB t x)

/-- Explicit defining formula for `mmsTwoE`. -/
theorem mmsTwoE_def (t x : ℝ) :
    mmsTwoE t x = (Real.sqrt Real.pi / 4) * (mmsTwoA t x + mmsTwoB t x) := rfl

/-- Artificial ion Vlasov forcing term `\psi_i(t, x, v)` for the two-species manufactured
solution. -/
def mmsTwoPsiI (m_i t x v : ℝ) : ℝ :=
  Real.exp (-((4 * v - 1) ^ 2 / 4)) *
    ((2 * Real.pi - 2 * v) * mmsTwoB t x -
      (Real.sqrt Real.pi / (2 * m_i)) * (4 * v - 1) * (2 - mmsTwoA t x) *
        (mmsTwoA t x + mmsTwoB t x))

/-- Explicit defining formula for `mmsTwoPsiI`. -/
theorem mmsTwoPsiI_def (m_i t x v : ℝ) :
    mmsTwoPsiI m_i t x v =
      Real.exp (-((4 * v - 1) ^ 2 / 4)) *
        ((2 * Real.pi - 2 * v) * mmsTwoB t x -
          (Real.sqrt Real.pi / (2 * m_i)) * (4 * v - 1) * (2 - mmsTwoA t x) *
            (mmsTwoA t x + mmsTwoB t x)) := rfl

/-- Artificial electron Vlasov forcing term `\psi_e(t, x, v)` for the two-species manufactured
solution. -/
def mmsTwoPsiE (m_e t x v : ℝ) : ℝ :=
  Real.exp (-((4 * v - 1) ^ 2 / 4)) *
    ((2 * v - 2 * Real.pi) * mmsTwoA t x +
      (Real.sqrt Real.pi / (2 * m_e)) * (4 * v - 1) * (2 - mmsTwoB t x) *
        (mmsTwoA t x + mmsTwoB t x))

/-- Explicit defining formula for `mmsTwoPsiE`. -/
theorem mmsTwoPsiE_def (m_e t x v : ℝ) :
    mmsTwoPsiE m_e t x v =
      Real.exp (-((4 * v - 1) ^ 2 / 4)) *
        ((2 * v - 2 * Real.pi) * mmsTwoA t x +
          (Real.sqrt Real.pi / (2 * m_e)) * (4 * v - 1) * (2 - mmsTwoB t x) *
            (mmsTwoA t x + mmsTwoB t x)) := rfl

/-- Two-species manufactured Vlasov forcing term `\psi_s` indexed by `s : Fin 2`. -/
def mmsTwoPsi (m : Fin 2 → ℝ) (s : Fin 2) (t x v : ℝ) : ℝ :=
  if s = 0 then mmsTwoPsiI (m 0) t x v else mmsTwoPsiE (m 1) t x v

/-- Explicit defining formula for `mmsTwoPsi`. -/
theorem mmsTwoPsi_def (m : Fin 2 → ℝ) (s : Fin 2) (t x v : ℝ) :
    mmsTwoPsi m s t x v = if s = 0 then mmsTwoPsiI (m 0) t x v else mmsTwoPsiE (m 1) t x v := rfl

/-- Ion branch (`s = 0`) evaluation of `mmsTwoPsi`. -/
@[simp, grind =]
theorem mmsTwoPsi_zero (m : Fin 2 → ℝ) (t x v : ℝ) :
    mmsTwoPsi m 0 t x v = mmsTwoPsiI (m 0) t x v := rfl

/-- Electron branch (`s = 1`) evaluation of `mmsTwoPsi`. -/
@[simp, grind =]
theorem mmsTwoPsi_one (m : Fin 2 → ℝ) (t x v : ℝ) :
    mmsTwoPsi m 1 t x v = mmsTwoPsiE (m 1) t x v := rfl

/-- Artificial Ampère forcing term `S_2(t, x)` for the two-species manufactured solution. -/
def mmsTwoS2 (t x : ℝ) : ℝ :=
  Real.sqrt Real.pi * ((4 * Real.pi - 1) / 8) * (mmsTwoA t x - mmsTwoB t x)

/-- Explicit defining formula for `mmsTwoS2`. -/
theorem mmsTwoS2_def (t x : ℝ) :
    mmsTwoS2 t x = Real.sqrt Real.pi * ((4 * Real.pi - 1) / 8) * (mmsTwoA t x - mmsTwoB t x) := rfl

/-- Pointwise nonnegativity `0 ≤ mmsTwoF s t x v`. -/
theorem mmsTwoF_nonneg (s : Fin 2) (t x v : ℝ) : 0 ≤ mmsTwoF s t x v := by
  rcases s with ⟨_ | _ | k, hk⟩
  · change 0 ≤ mmsTwoFi t x v
    rw [mmsTwoFi_def, mmsTwoA_def]
    exact mul_nonneg (Real.exp_pos _).le (by linarith [Real.sin_le_one (2 * x - 2 * Real.pi * t)])
  · change 0 ≤ mmsTwoFe t x v
    rw [mmsTwoFe_def, mmsTwoB_def]
    exact mul_nonneg (Real.exp_pos _).le (by linarith [Real.cos_le_one (2 * x - 2 * Real.pi * t)])
  · omega

/-- Exact ion density `\rho_i(t, x) = \sqrt{\pi} - \frac{\sqrt{\pi}}{2} A(t, x)`. -/
theorem mmsTwoFi_va1DRho (t x : ℝ) :
    va1DRho mmsTwoFi t x = Real.sqrt Real.pi - (Real.sqrt Real.pi / 2) * mmsTwoA t x := by
  rw [va1DRho_apply, show (fun v ↦ mmsTwoFi t x v) = fun v ↦
      (2 - mmsTwoA t x) * Real.exp (-((4 * v - 1) ^ 2 / 4)) from
    funext fun _ ↦ by rw [mmsTwoFi_def]; ring, integral_const_mul, integral_mms_gaussian]
  ring

/-- Exact electron density `\rho_e(t, x) = \sqrt{\pi} - \frac{\sqrt{\pi}}{2} B(t, x)`. -/
theorem mmsTwoFe_va1DRho (t x : ℝ) :
    va1DRho mmsTwoFe t x = Real.sqrt Real.pi - (Real.sqrt Real.pi / 2) * mmsTwoB t x := by
  rw [va1DRho_apply, show (fun v ↦ mmsTwoFe t x v) = fun v ↦
      (2 - mmsTwoB t x) * Real.exp (-((4 * v - 1) ^ 2 / 4)) from
    funext fun _ ↦ by rw [mmsTwoFe_def]; ring, integral_const_mul, integral_mms_gaussian]
  ring

/-- Exact ion momentum density `(\rho u)_i(t, x) = \frac{\sqrt{\pi}}{8} (2 - A(t, x))`. -/
theorem mmsTwoFi_va1DRhoU (t x : ℝ) :
    va1DRhoU mmsTwoFi t x = (Real.sqrt Real.pi / 8) * (2 - mmsTwoA t x) := by
  rw [va1DRhoU_apply, show (fun v ↦ v * mmsTwoFi t x v) = fun v ↦
      (2 - mmsTwoA t x) * (v * Real.exp (-((4 * v - 1) ^ 2 / 4))) from
    funext fun _ ↦ by rw [mmsTwoFi_def]; ring, integral_const_mul, integral_mul_mms_gaussian]
  ring

/-- Exact electron momentum density `(\rho u)_e(t, x) = \frac{\sqrt{\pi}}{8} (2 - B(t, x))`. -/
theorem mmsTwoFe_va1DRhoU (t x : ℝ) :
    va1DRhoU mmsTwoFe t x = (Real.sqrt Real.pi / 8) * (2 - mmsTwoB t x) := by
  rw [va1DRhoU_apply, show (fun v ↦ v * mmsTwoFe t x v) = fun v ↦
      (2 - mmsTwoB t x) * (v * Real.exp (-((4 * v - 1) ^ 2 / 4))) from
    funext fun _ ↦ by rw [mmsTwoFe_def]; ring, integral_const_mul, integral_mul_mms_gaussian]
  ring

private lemma hasDerivAt_mmsTwoA_t (t x : ℝ) :
    HasDerivAt (fun τ ↦ mmsTwoA τ x) (-2 * Real.pi * mmsTwoB t x) t :=
  ((((hasDerivAt_id t).const_mul (2 * Real.pi)).const_sub (2 * x)).sin).congr_deriv
    (by rw [mmsTwoB_def]; simp; ring)

private lemma hasDerivAt_mmsTwoA_x (t x : ℝ) :
    HasDerivAt (fun y ↦ mmsTwoA t y) (2 * mmsTwoB t x) x :=
  ((((hasDerivAt_id x).const_mul 2).sub_const (2 * Real.pi * t)).sin).congr_deriv
    (by rw [mmsTwoB_def]; simp; ring)

private lemma hasDerivAt_mmsTwoB_t (t x : ℝ) :
    HasDerivAt (fun τ ↦ mmsTwoB τ x) (2 * Real.pi * mmsTwoA t x) t :=
  ((((hasDerivAt_id t).const_mul (2 * Real.pi)).const_sub (2 * x)).cos).congr_deriv
    (by rw [mmsTwoA_def]; simp; ring)

private lemma hasDerivAt_mmsTwoB_x (t x : ℝ) :
    HasDerivAt (fun y ↦ mmsTwoB t y) (-2 * mmsTwoA t x) x :=
  ((((hasDerivAt_id x).const_mul 2).sub_const (2 * Real.pi * t)).cos).congr_deriv
    (by rw [mmsTwoA_def]; simp; ring)

private lemma hasDerivAt_mms_gaussian (v : ℝ) :
    HasDerivAt (fun w : ℝ ↦ Real.exp (-((4 * w - 1) ^ 2 / 4)))
      (-2 * (4 * v - 1) * Real.exp (-((4 * v - 1) ^ 2 / 4))) v := by
  have hpow : HasDerivAt (fun w : ℝ ↦ -((4 * w - 1) ^ 2 / 4)) (-2 * (4 * v - 1)) v :=
    ((((((hasDerivAt_id v).const_mul 4).sub_const 1).pow 2).div_const 4).fun_neg).congr_deriv
      (by simp)
  exact hpow.exp.congr_deriv (by ring)

/-- Exact forced two-species Vlasov equation
`f_{s,t} + v f_{s,x} + (q_s / m_s) E f_{s,v} = \psi_s` for `q = ![1, -1]` and any nonzero species
masses `m`. -/
theorem mmsTwo_vlasov_eq {m : Fin 2 → ℝ} (hm : ∀ s, m s ≠ 0) (s : Fin 2) (t x v : ℝ) :
    deriv (fun τ ↦ mmsTwoF s τ x v) t + v * deriv (fun y ↦ mmsTwoF s t y v) x +
        ((![1, -1] : Fin 2 → ℝ) s / m s) * mmsTwoE t x *
          deriv (fun w ↦ mmsTwoF s t x w) v =
      mmsTwoPsi m s t x v := by
  rcases s with ⟨_ | _ | k, hk⟩
  · have h0 : (⟨0, hk⟩ : Fin 2) = 0 := rfl
    rw [h0]
    have hm0 : m 0 ≠ 0 := hm 0
    have hdt : HasDerivAt (fun τ ↦ mmsTwoFi τ x v)
        (Real.exp (-((4 * v - 1) ^ 2 / 4)) * (2 * Real.pi * mmsTwoB t x)) t :=
      (((hasDerivAt_mmsTwoA_t t x).const_sub 2).const_mul
        (Real.exp (-((4 * v - 1) ^ 2 / 4)))).congr_deriv (by ring)
    have hdx : HasDerivAt (fun y ↦ mmsTwoFi t y v)
        (Real.exp (-((4 * v - 1) ^ 2 / 4)) * (-2 * mmsTwoB t x)) x :=
      (((hasDerivAt_mmsTwoA_x t x).const_sub 2).const_mul
        (Real.exp (-((4 * v - 1) ^ 2 / 4)))).congr_deriv (by ring)
    have hdv : HasDerivAt (fun w ↦ mmsTwoFi t x w)
        (-2 * (4 * v - 1) * Real.exp (-((4 * v - 1) ^ 2 / 4)) * (2 - mmsTwoA t x)) v :=
      (hasDerivAt_mms_gaussian v).mul_const (2 - mmsTwoA t x)
    have hF0 : (fun τ ↦ mmsTwoF 0 τ x v) = fun τ ↦ mmsTwoFi τ x v := rfl
    have hF0x : (fun y ↦ mmsTwoF 0 t y v) = fun y ↦ mmsTwoFi t y v := rfl
    have hF0v : (fun w ↦ mmsTwoF 0 t x w) = fun w ↦ mmsTwoFi t x w := rfl
    rw [hF0, hF0x, hF0v, mmsTwoPsi_zero, Matrix.cons_val_zero,
      hdt.deriv, hdx.deriv, hdv.deriv, mmsTwoE_def, mmsTwoPsiI_def]
    field_simp [hm0]; ring
  · have h1 : (⟨1, hk⟩ : Fin 2) = 1 := rfl
    rw [h1]
    have hm1 : m 1 ≠ 0 := hm 1
    have hdt : HasDerivAt (fun τ ↦ mmsTwoFe τ x v)
        (Real.exp (-((4 * v - 1) ^ 2 / 4)) * (-2 * Real.pi * mmsTwoA t x)) t :=
      (((hasDerivAt_mmsTwoB_t t x).const_sub 2).const_mul
        (Real.exp (-((4 * v - 1) ^ 2 / 4)))).congr_deriv (by ring)
    have hdx : HasDerivAt (fun y ↦ mmsTwoFe t y v)
        (Real.exp (-((4 * v - 1) ^ 2 / 4)) * (2 * mmsTwoA t x)) x :=
      (((hasDerivAt_mmsTwoB_x t x).const_sub 2).const_mul
        (Real.exp (-((4 * v - 1) ^ 2 / 4)))).congr_deriv (by ring)
    have hdv : HasDerivAt (fun w ↦ mmsTwoFe t x w)
        (-2 * (4 * v - 1) * Real.exp (-((4 * v - 1) ^ 2 / 4)) * (2 - mmsTwoB t x)) v :=
      (hasDerivAt_mms_gaussian v).mul_const (2 - mmsTwoB t x)
    have hF1 : (fun τ ↦ mmsTwoF 1 τ x v) = fun τ ↦ mmsTwoFe τ x v := rfl
    have hF1x : (fun y ↦ mmsTwoF 1 t y v) = fun y ↦ mmsTwoFe t y v := rfl
    have hF1v : (fun w ↦ mmsTwoF 1 t x w) = fun w ↦ mmsTwoFe t x w := rfl
    rw [hF1, hF1x, hF1v, mmsTwoPsi_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      hdt.deriv, hdx.deriv, hdv.deriv, mmsTwoE_def, mmsTwoPsiE_def]
    field_simp [hm1]; ring
  · omega

/-- Exact two-species Gauss's law `E_{,x} = \sum_s q_s \rho_s` for `q = ![1, -1]`. -/
theorem mmsTwo_gauss_eq (t x : ℝ) :
    deriv (fun y ↦ mmsTwoE t y) x =
      ∑ s : Fin 2, (![1, -1] : Fin 2 → ℝ) s * va1DRho (mmsTwoF s) t x := by
  have hdx : HasDerivAt (fun y ↦ mmsTwoE t y)
      ((Real.sqrt Real.pi / 4) * (2 * mmsTwoB t x - 2 * mmsTwoA t x)) x :=
    (((hasDerivAt_mmsTwoA_x t x).add (hasDerivAt_mmsTwoB_x t x)).const_mul
      (Real.sqrt Real.pi / 4)).congr_deriv (by ring)
  rw [hdx.deriv, Fin.sum_univ_two, show mmsTwoF 0 = mmsTwoFi from rfl,
    show mmsTwoF 1 = mmsTwoFe from rfl, mmsTwoFi_va1DRho, mmsTwoFe_va1DRho]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Exact forced two-species Ampère equation `E_{,t} + \sum_s q_s (\rho u)_s = S_2` for
`q = ![1, -1]`. -/
theorem mmsTwo_ampere_eq (t x : ℝ) :
    deriv (fun τ ↦ mmsTwoE τ x) t +
        ∑ s : Fin 2, (![1, -1] : Fin 2 → ℝ) s * va1DRhoU (mmsTwoF s) t x =
      mmsTwoS2 t x := by
  have hdt : HasDerivAt (fun τ ↦ mmsTwoE τ x)
      ((Real.sqrt Real.pi / 4) * (-2 * Real.pi * mmsTwoB t x + 2 * Real.pi * mmsTwoA t x)) t :=
    (((hasDerivAt_mmsTwoA_t t x).add (hasDerivAt_mmsTwoB_t t x)).const_mul
      (Real.sqrt Real.pi / 4)).congr_deriv (by ring)
  rw [hdt.deriv, Fin.sum_univ_two, show mmsTwoF 0 = mmsTwoFi from rfl,
    show mmsTwoF 1 = mmsTwoFe from rfl, mmsTwoFi_va1DRhoU, mmsTwoFe_va1DRhoU, mmsTwoS2_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  ring

/-- Spatial `\pi`-periodicity (hence `2\pi`-periodicity on `[-\pi, \pi]`) of `mmsTwoFi`,
`mmsTwoFe`, `mmsTwoE`, `mmsTwoPsiI`, `mmsTwoPsiE`, and `mmsTwoS2`. -/
theorem mmsTwo_periodicity (m_i m_e t v : ℝ) :
    (Function.Periodic (fun x ↦ mmsTwoFi t x v) Real.pi ∧
      Function.Periodic (fun x ↦ mmsTwoFe t x v) Real.pi ∧
      Function.Periodic (fun x ↦ mmsTwoE t x) Real.pi ∧
      Function.Periodic (fun x ↦ mmsTwoPsiI m_i t x v) Real.pi ∧
      Function.Periodic (fun x ↦ mmsTwoPsiE m_e t x v) Real.pi ∧
      Function.Periodic (fun x ↦ mmsTwoS2 t x) Real.pi) ∧
    (Function.Periodic (fun x ↦ mmsTwoFi t x v) (2 * Real.pi) ∧
      Function.Periodic (fun x ↦ mmsTwoFe t x v) (2 * Real.pi) ∧
      Function.Periodic (fun x ↦ mmsTwoE t x) (2 * Real.pi) ∧
      Function.Periodic (fun x ↦ mmsTwoPsiI m_i t x v) (2 * Real.pi) ∧
      Function.Periodic (fun x ↦ mmsTwoPsiE m_e t x v) (2 * Real.pi) ∧
      Function.Periodic (fun x ↦ mmsTwoS2 t x) (2 * Real.pi)) := by
  have hA : ∀ x, mmsTwoA t (x + Real.pi) = mmsTwoA t x := fun x ↦ by
    rw [mmsTwoA_def, mmsTwoA_def, show 2 * (x + Real.pi) - 2 * Real.pi * t =
      (2 * x - 2 * Real.pi * t) + 2 * Real.pi by ring, Real.sin_add_two_pi]
  have hB : ∀ x, mmsTwoB t (x + Real.pi) = mmsTwoB t x := fun x ↦ by
    rw [mmsTwoB_def, mmsTwoB_def, show 2 * (x + Real.pi) - 2 * Real.pi * t =
      (2 * x - 2 * Real.pi * t) + 2 * Real.pi by ring, Real.cos_add_two_pi]
  have hpi : Function.Periodic (fun x ↦ mmsTwoFi t x v) Real.pi ∧
      Function.Periodic (fun x ↦ mmsTwoFe t x v) Real.pi ∧
      Function.Periodic (fun x ↦ mmsTwoE t x) Real.pi ∧
      Function.Periodic (fun x ↦ mmsTwoPsiI m_i t x v) Real.pi ∧
      Function.Periodic (fun x ↦ mmsTwoPsiE m_e t x v) Real.pi ∧
      Function.Periodic (fun x ↦ mmsTwoS2 t x) Real.pi :=
    ⟨fun x ↦ by simp only [mmsTwoFi_def, hA x],
     fun x ↦ by simp only [mmsTwoFe_def, hB x],
     fun x ↦ by simp only [mmsTwoE_def, hA x, hB x],
     fun x ↦ by simp only [mmsTwoPsiI_def, hA x, hB x],
     fun x ↦ by simp only [mmsTwoPsiE_def, hA x, hB x],
     fun x ↦ by simp only [mmsTwoS2_def, hA x, hB x]⟩
  exact ⟨hpi,
    by simpa [mul_comm] using hpi.1.nat_mul 2,
    by simpa [mul_comm] using hpi.2.1.nat_mul 2,
    by simpa [mul_comm] using hpi.2.2.1.nat_mul 2,
    by simpa [mul_comm] using hpi.2.2.2.1.nat_mul 2,
    by simpa [mul_comm] using hpi.2.2.2.2.1.nat_mul 2,
    by simpa [mul_comm] using hpi.2.2.2.2.2.nat_mul 2⟩

/-- Characteristic Duhamel identity obtained by applying `forcedProblemA_char_duhamel` to the
exact manufactured distribution `mmsTwoF s` with `mmsTwoPsi m s` adjusted by the acceleration
term `-(q_s / m_s) E f_{s,v}` from `mmsTwo_vlasov_eq`. -/
theorem mmsTwo_problemA_char_duhamel {m : Fin 2 → ℝ} (hm : ∀ s, m s ≠ 0)
    (s : Fin 2) (t₀ t₁ x v : ℝ) :
    mmsTwoF s t₁ x v = mmsTwoF s t₀ (x - v * (t₁ - t₀)) v +
      ∫ τ in t₀..t₁,
        (mmsTwoPsi m s τ (x - v * (t₁ - τ)) v -
          ((![1, -1] : Fin 2 → ℝ) s / m s) * mmsTwoE τ (x - v * (t₁ - τ)) *
            deriv (fun w ↦ mmsTwoF s τ (x - v * (t₁ - τ)) w) v) := by
  have hf : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ mmsTwoF s q.1 q.2 v) := by
    fin_cases s
    · change ContDiff ℝ 1 (fun q : ℝ × ℝ ↦
        Real.exp (-((4 * v - 1) ^ 2 / 4)) * (2 - Real.sin (2 * q.2 - 2 * Real.pi * q.1)))
      fun_prop
    · change ContDiff ℝ 1 (fun q : ℝ × ℝ ↦
        Real.exp (-((4 * v - 1) ^ 2 / 4)) * (2 - Real.cos (2 * q.2 - 2 * Real.pi * q.1)))
      fun_prop
  refine forcedProblemA_char_duhamel (mmsTwoF s)
    (fun τ y w ↦ mmsTwoPsi m s τ y w -
      ((![1, -1] : Fin 2 → ℝ) s / m s) * mmsTwoE τ y *
        deriv (fun u ↦ mmsTwoF s τ y u) w)
    t₀ t₁ x v hf (fun τ y ↦ ?_)
  have hv := mmsTwo_vlasov_eq hm s τ y v
  linarith

/-- Forced Problem `\mathcal{A}` Duhamel update for any `C^1` solution `f` satisfying
`f_{s,t} + v f_{s,x} = \psi_s` with `mmsTwoPsi m s`. -/
theorem mmsTwo_problemA_update (m : Fin 2 → ℝ) (f : Fin 2 → ℝ → ℝ → ℝ → ℝ)
    (s : Fin 2) (t₀ t₁ x v : ℝ)
    (hf : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ f s q.1 q.2 v))
    (hpde : ∀ τ y, deriv (fun r ↦ f s r y v) τ + v * deriv (fun z ↦ f s τ z v) y =
      mmsTwoPsi m s τ y v) :
    f s t₁ x v = f s t₀ (x - v * (t₁ - t₀)) v +
      ∫ τ in t₀..t₁, mmsTwoPsi m s τ (x - v * (t₁ - τ)) v :=
  forcedProblemA_char_duhamel (f s) (mmsTwoPsi m s) t₀ t₁ x v hf hpde

/-- Specialization of the two-species manufactured solution at `m = ![1, 1]`, `q = ![1, -1]` on
`[-\pi, \pi] \times [-\pi, \pi]`, checking positivity, forced Vlasov, Gauss's law, forced Ampère,
`2\pi`-periodicity, and zero net charge on `[-\pi, \pi]`. -/
theorem mmsTwo_params_witness (t x v : ℝ) :
    let m : Fin 2 → ℝ := ![1, 1]
    let q : Fin 2 → ℝ := ![1, -1]
    (∀ s, 0 ≤ mmsTwoF s t x v) ∧
    (∀ s, deriv (fun τ ↦ mmsTwoF s τ x v) t + v * deriv (fun y ↦ mmsTwoF s t y v) x +
      (q s / m s) * mmsTwoE t x * deriv (fun w ↦ mmsTwoF s t x w) v =
        mmsTwoPsi m s t x v) ∧
    (deriv (fun y ↦ mmsTwoE t y) x = ∑ s : Fin 2, q s * va1DRho (mmsTwoF s) t x) ∧
    (deriv (fun τ ↦ mmsTwoE τ x) t + ∑ s : Fin 2, q s * va1DRhoU (mmsTwoF s) t x =
      mmsTwoS2 t x) ∧
    (Function.Periodic (fun y ↦ mmsTwoFi t y v) (2 * Real.pi) ∧
      Function.Periodic (fun y ↦ mmsTwoFe t y v) (2 * Real.pi) ∧
      Function.Periodic (fun y ↦ mmsTwoE t y) (2 * Real.pi)) ∧
    (∫ y in (-Real.pi)..Real.pi, ∑ s : Fin 2, q s * va1DRho (mmsTwoF s) t y = 0) := by
  intro m q
  have hm : ∀ s : Fin 2, m s ≠ 0 := fun s ↦ by fin_cases s <;> norm_num [m]
  have hper := mmsTwo_periodicity 1 1 t v
  have hcharge : ∫ y in (-Real.pi)..Real.pi, ∑ s : Fin 2, q s * va1DRho (mmsTwoF s) t y = 0 := by
    have hfun : (fun y ↦ ∑ s : Fin 2, q s * va1DRho (mmsTwoF s) t y) =
        fun y ↦ (Real.sqrt Real.pi / 2) *
          (Real.cos (2 * y - 2 * Real.pi * t) - Real.sin (2 * y - 2 * Real.pi * t)) :=
      funext fun y ↦ by
        rw [Fin.sum_univ_two, show mmsTwoF 0 = mmsTwoFi from rfl,
          show mmsTwoF 1 = mmsTwoFe from rfl, mmsTwoFi_va1DRho, mmsTwoFe_va1DRho,
          mmsTwoA_def, mmsTwoB_def]
        simp only [q, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        ring
    have hG : ∀ y ∈ [[(-Real.pi), Real.pi]],
        HasDerivAt (fun z ↦ mmsTwoE t z)
          ((Real.sqrt Real.pi / 2) *
            (Real.cos (2 * y - 2 * Real.pi * t) - Real.sin (2 * y - 2 * Real.pi * t))) y :=
      fun y _ ↦ (((hasDerivAt_mmsTwoA_x t y).add (hasDerivAt_mmsTwoB_x t y)).const_mul
        (Real.sqrt Real.pi / 4)).congr_deriv (by rw [mmsTwoA_def, mmsTwoB_def]; ring)
    rw [hfun, intervalIntegral.integral_eq_sub_of_hasDerivAt hG
      ((by fun_prop : Continuous _).intervalIntegrable _ _)]
    have hEp := hper.2.2.2.1 (-Real.pi)
    rw [show -Real.pi + 2 * Real.pi = Real.pi by ring] at hEp
    linarith
  exact ⟨fun s ↦ mmsTwoF_nonneg s t x v, fun s ↦ mmsTwo_vlasov_eq hm s t x v,
    mmsTwo_gauss_eq t x, mmsTwo_ampere_eq t x, ⟨hper.2.1, hper.2.2.1, hper.2.2.2.1⟩, hcharge⟩

end TwoSpeciesMMS

/-! ### 3. Ion-Acoustic Wave -/

section IonAcousticWave

/-- Initial ion-acoustic wave distribution:
`f_s(0, x, v) = \sqrt{m_s / (2\pi T_s)} \exp(-m_s v^2 / (2 T_s)) (1 + a \cos(k x))`. -/
def iawF0 (m T : Fin 2 → ℝ) (a k : ℝ) (s : Fin 2) (x v : ℝ) : ℝ :=
  Real.sqrt (m s / (2 * Real.pi * T s)) * Real.exp (-(m s * v ^ 2 / (2 * T s))) *
    (1 + a * Real.cos (k * x))

/-- Explicit defining formula for `iawF0`. -/
theorem iawF0_def (m T : Fin 2 → ℝ) (a k : ℝ) (s : Fin 2) (x v : ℝ) :
    iawF0 m T a k s x v =
      Real.sqrt (m s / (2 * Real.pi * T s)) * Real.exp (-(m s * v ^ 2 / (2 * T s))) *
        (1 + a * Real.cos (k * x)) := rfl

/-- Initial ion-acoustic wave electric field `E(0, x) \equiv 0`. -/
def iawE0 : ℝ → ℝ := fun _ ↦ 0

/-- Explicit defining formula for `iawE0`. -/
theorem iawE0_def (x : ℝ) : iawE0 x = 0 := rfl

/-- Pointwise nonnegativity `0 ≤ iawF0 m T a k s x v` when `|a| ≤ 1`. -/
theorem iawF0_nonneg (m T : Fin 2 → ℝ) {a : ℝ} (ha : |a| ≤ 1) (k : ℝ) (s : Fin 2)
    (x v : ℝ) : 0 ≤ iawF0 m T a k s x v :=
  mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
    (abs_one_add_mul_trig_nonneg ha (Real.abs_cos_le_one (k * x)))

/-- Strict positivity `0 < iawF0 m T a k s x v` when `0 < m s`, `0 < T s`, and `|a| < 1`. -/
theorem iawF0_pos {m T : Fin 2 → ℝ} {a : ℝ} {s : Fin 2} (hm : 0 < m s) (hT : 0 < T s)
    (ha : |a| < 1) (k x v : ℝ) : 0 < iawF0 m T a k s x v := by
  have hcos : |a * Real.cos (k * x)| < 1 := by
    rw [abs_mul]
    calc |a| * |Real.cos (k * x)| ≤ |a| * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg _)
      _ < 1 := by linarith
  exact mul_pos (mul_pos (Real.sqrt_pos.mpr (div_pos hm (by positivity))) (Real.exp_pos _))
    (by linarith [(abs_lt.mp hcos).1])

/-- Exact initial density `\rho_s(0, x) = 1 + a \cos(k x)` for `iawF0`. -/
theorem iaw_va1DRho {m T : Fin 2 → ℝ} (a k : ℝ) {s : Fin 2} (hm : 0 < m s) (hT : 0 < T s)
    (x : ℝ) : va1DRho (fun _ ↦ iawF0 m T a k s) 0 x = 1 + a * Real.cos (k * x) := by
  rw [va1DRho_apply, show (fun v ↦ iawF0 m T a k s x v) = fun v ↦
      (1 + a * Real.cos (k * x)) * (Real.sqrt (m s / (2 * Real.pi * T s)) *
        Real.exp (-(m s * (v - 0) ^ 2 / (2 * T s)))) from
      funext fun v ↦ by rw [iawF0_def, sub_zero]; ring,
    integral_const_mul, integral_maxwellian (m s) (T s) hm hT 0, mul_one]

/-- Exact initial momentum density `(\rho u)_s(0, x) = 0` for `iawF0`. -/
theorem iaw_va1DRhoU {m T : Fin 2 → ℝ} (a k : ℝ) {s : Fin 2} (hm : 0 < m s) (hT : 0 < T s)
    (x : ℝ) : va1DRhoU (fun _ ↦ iawF0 m T a k s) 0 x = 0 := by
  rw [va1DRhoU_apply, show (fun v ↦ v * iawF0 m T a k s x v) = fun v ↦
      (1 + a * Real.cos (k * x)) * (v * (Real.sqrt (m s / (2 * Real.pi * T s)) *
        Real.exp (-(m s * (v - 0) ^ 2 / (2 * T s))))) from
      funext fun v ↦ by rw [iawF0_def, sub_zero]; ring,
    integral_const_mul, integral_mul_maxwellian (m s) (T s) hm hT 0, mul_zero]

/-- Exact Gauss's law `E_{,x}(0, x) = \sum_s q_s \rho_s(0, x)` (`q = ![1, -1]`) for the IAW
initial data. -/
theorem iaw_gauss_eq {m T : Fin 2 → ℝ} (a k : ℝ) (hm : ∀ s, 0 < m s) (hT : ∀ s, 0 < T s)
    (x : ℝ) :
    deriv iawE0 x =
      ∑ s : Fin 2, (![1, -1] : Fin 2 → ℝ) s * va1DRho (fun _ ↦ iawF0 m T a k s) 0 x := by
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    iaw_va1DRho a k (hm 0) (hT 0) x, iaw_va1DRho a k (hm 1) (hT 1) x]
  change deriv (fun _ : ℝ ↦ (0 : ℝ)) x = _
  rw [deriv_const]; ring

/-- Spatial `L`-periodicity on `[0, L]` of `iawF0` and `iawE0` when `k = 2\pi / L` and `L ≠ 0`. -/
theorem iaw_periodicity (m T : Fin 2 → ℝ) (a : ℝ) {L : ℝ} (hL : L ≠ 0) (s : Fin 2) (v : ℝ) :
    Function.Periodic (fun x ↦ iawF0 m T a (2 * Real.pi / L) s x v) L ∧
    Function.Periodic iawE0 L :=
  ⟨fun x ↦ by simp only [iawF0_def, cos_two_pi_div_periodic hL x],
   fun _ ↦ rfl⟩

/-- Concrete parameter witness for the ion-acoustic wave:
`m = ![200, 1]`, `T = ![1e-4, 1]`, `q = ![1, -1]`, `a = 0.2`, `L = 10`, verifying `r_m = 200`,
`r_T = 10^4`, nonnegativity, exact Gauss's law, and `L`-periodicity. -/
theorem iaw_params_witness (x v : ℝ) :
    let m : Fin 2 → ℝ := ![200, 1]
    let T : Fin 2 → ℝ := ![1e-4, 1]
    let q : Fin 2 → ℝ := ![1, -1]
    let a : ℝ := 0.2
    let L : ℝ := 10
    let k : ℝ := 2 * Real.pi / L
    (m 0 / m 1 = 200 ∧ T 1 / T 0 = 10 ^ 4) ∧
    (∀ s, 0 ≤ iawF0 m T a k s x v) ∧
    (deriv iawE0 x = ∑ s : Fin 2, q s * va1DRho (fun _ ↦ iawF0 m T a k s) 0 x) ∧
    (∀ s, Function.Periodic (fun y ↦ iawF0 m T a k s y v) L ∧ Function.Periodic iawE0 L) := by
  intro m T q a L k
  have hm : ∀ s : Fin 2, 0 < m s := fun s ↦ by fin_cases s <;> norm_num [m]
  have hT : ∀ s : Fin 2, 0 < T s := fun s ↦ by fin_cases s <;> norm_num [T]
  refine ⟨⟨by norm_num [m], by norm_num [T]⟩,
    fun s ↦ iawF0_nonneg m T (by norm_num [a]) k s x v,
    iaw_gauss_eq a k hm hT x,
    fun s ↦ iaw_periodicity m T a (by norm_num [L]) s v⟩

end IonAcousticWave

/-! ### 4. Ion-Acoustic Shock -/

section IonAcousticShock

/-- Initial ion number density `n_i^0(x) = 1 + a \sin(k x)`. -/
def iaswNi0 (a k x : ℝ) : ℝ := 1 + a * Real.sin (k * x)

/-- Explicit defining formula for `iaswNi0`. -/
theorem iaswNi0_def (a k x : ℝ) : iaswNi0 a k x = 1 + a * Real.sin (k * x) := rfl

/-- Initial electron number density `n_e^0(x) = 1 + a (1 - k^2) \sin(k x)`. -/
def iaswNe0 (a k x : ℝ) : ℝ := 1 + a * (1 - k ^ 2) * Real.sin (k * x)

/-- Explicit defining formula for `iaswNe0`. -/
theorem iaswNe0_def (a k x : ℝ) :
    iaswNe0 a k x = 1 + a * (1 - k ^ 2) * Real.sin (k * x) := rfl

/-- Initial species number density `n_s^0(x)` indexed by `s : Fin 2` (`0` = ion, `1` = electron). -/
def iaswN0 (a k : ℝ) (s : Fin 2) (x : ℝ) : ℝ :=
  if s = 0 then iaswNi0 a k x else iaswNe0 a k x

/-- Explicit defining formula for `iaswN0`. -/
theorem iaswN0_def (a k : ℝ) (s : Fin 2) (x : ℝ) :
    iaswN0 a k s x = if s = 0 then iaswNi0 a k x else iaswNe0 a k x := rfl

/-- Ion branch (`s = 0`) evaluation of `iaswN0`. -/
@[simp, grind =]
theorem iaswN0_zero (a k x : ℝ) : iaswN0 a k 0 x = iaswNi0 a k x := rfl

/-- Electron branch (`s = 1`) evaluation of `iaswN0`. -/
@[simp, grind =]
theorem iaswN0_one (a k x : ℝ) : iaswN0 a k 1 x = iaswNe0 a k x := rfl

/-- Initial common drift velocity `u_0(x) = -\sqrt{T_e / m_i} (1 - a \sin(k x))`. -/
def iaswDriftVel (T_e m_i a k x : ℝ) : ℝ := -Real.sqrt (T_e / m_i) * (1 - a * Real.sin (k * x))

/-- Explicit defining formula for `iaswDriftVel`. -/
theorem iaswDriftVel_def (T_e m_i a k x : ℝ) :
    iaswDriftVel T_e m_i a k x = -Real.sqrt (T_e / m_i) * (1 - a * Real.sin (k * x)) := rfl

/-- Initial ion-acoustic shock distribution:
`f_s(0, x, v) = \sqrt{m_s / (2\pi T_s)} \exp(-m_s (v - u_0(x))^2 / (2 T_s)) n_s^0(x)`. -/
def iaswF0 (m T : Fin 2 → ℝ) (a k : ℝ) (s : Fin 2) (x v : ℝ) : ℝ :=
  Real.sqrt (m s / (2 * Real.pi * T s)) *
    Real.exp (-(m s * (v - iaswDriftVel (T 1) (m 0) a k x) ^ 2 / (2 * T s))) *
    iaswN0 a k s x

/-- Explicit defining formula for `iaswF0`. -/
theorem iaswF0_def (m T : Fin 2 → ℝ) (a k : ℝ) (s : Fin 2) (x v : ℝ) :
    iaswF0 m T a k s x v =
      Real.sqrt (m s / (2 * Real.pi * T s)) *
        Real.exp (-(m s * (v - iaswDriftVel (T 1) (m 0) a k x) ^ 2 / (2 * T s))) *
        iaswN0 a k s x := rfl

/-- Initial ion-acoustic shock electric field `E(0, x) = -a k \cos(k x)`. -/
def iaswE0 (a k x : ℝ) : ℝ := -a * k * Real.cos (k * x)

/-- Explicit defining formula for `iaswE0`. -/
theorem iaswE0_def (a k x : ℝ) : iaswE0 a k x = -a * k * Real.cos (k * x) := rfl

/-- Pointwise nonnegativity `0 ≤ iaswNi0 a k x` whenever `|a| ≤ 1`. -/
theorem iaswNi0_nonneg {a : ℝ} (ha : |a| ≤ 1) (k x : ℝ) : 0 ≤ iaswNi0 a k x :=
  abs_one_add_mul_trig_nonneg ha (Real.abs_sin_le_one (k * x))

/-- Pointwise nonnegativity `0 ≤ iaswNe0 a k x` whenever `|a * (1 - k^2)| ≤ 1`. -/
theorem iaswNe0_nonneg {a k : ℝ} (hak : |a * (1 - k ^ 2)| ≤ 1) (x : ℝ) : 0 ≤ iaswNe0 a k x := by
  rw [iaswNe0_def]
  exact abs_one_add_mul_trig_nonneg hak (Real.abs_sin_le_one (k * x))

/-- Pointwise nonnegativity `0 ≤ iaswF0 m T a k s x v` when `|a| ≤ 1` and `|a * (1 - k^2)| ≤ 1`. -/
theorem iaswF0_nonneg {a k : ℝ} (ha : |a| ≤ 1) (hak : |a * (1 - k ^ 2)| ≤ 1)
    (m T : Fin 2 → ℝ) (s : Fin 2) (x v : ℝ) : 0 ≤ iaswF0 m T a k s x v := by
  refine mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le) ?_
  fin_cases s
  · exact iaswNi0_nonneg ha k x
  · exact iaswNe0_nonneg hak x

/-- Strict positivity `0 < iaswF0 m T a k s x v` when `0 < m s`, `0 < T s`, `|a| < 1`, and
`|a * (1 - k^2)| < 1`. -/
theorem iaswF0_pos {m T : Fin 2 → ℝ} {a k : ℝ} {s : Fin 2} (hm : 0 < m s) (hT : 0 < T s)
    (ha : |a| < 1) (hak : |a * (1 - k ^ 2)| < 1) (x v : ℝ) : 0 < iaswF0 m T a k s x v := by
  have hn : 0 < iaswN0 a k s x := by
    rcases s with ⟨_ | _ | j, hj⟩
    · have h0 : (⟨0, hj⟩ : Fin 2) = 0 := rfl
      have hb : |a * Real.sin (k * x)| < 1 := by
        rw [abs_mul]
        calc |a| * |Real.sin (k * x)| ≤ |a| * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
          _ < 1 := by linarith
      rw [h0, iaswN0_zero, iaswNi0_def]; linarith [(abs_lt.mp hb).1]
    · have h1 : (⟨1, hj⟩ : Fin 2) = 1 := rfl
      have hb : |a * (1 - k ^ 2) * Real.sin (k * x)| < 1 := by
        rw [abs_mul]
        calc |a * (1 - k ^ 2)| * |Real.sin (k * x)| ≤ |a * (1 - k ^ 2)| * 1 :=
              mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _)
          _ < 1 := by linarith
      rw [h1, iaswN0_one, iaswNe0_def]; linarith [(abs_lt.mp hb).1]
    · omega
  exact mul_pos (mul_pos (Real.sqrt_pos.mpr (div_pos hm (by positivity))) (Real.exp_pos _)) hn

/-- Exact initial density `\rho_s(0, x) = n_s^0(x)` for `iaswF0`. -/
theorem iasw_va1DRho {m T : Fin 2 → ℝ} (a k : ℝ) {s : Fin 2} (hm : 0 < m s) (hT : 0 < T s)
    (x : ℝ) : va1DRho (fun _ ↦ iaswF0 m T a k s) 0 x = iaswN0 a k s x := by
  rw [va1DRho_apply, show (fun v ↦ iaswF0 m T a k s x v) = fun v ↦
      iaswN0 a k s x * (Real.sqrt (m s / (2 * Real.pi * T s)) *
        Real.exp (-(m s * (v - iaswDriftVel (T 1) (m 0) a k x) ^ 2 / (2 * T s)))) from
      funext fun v ↦ by rw [iaswF0_def]; ring,
    integral_const_mul, integral_maxwellian (m s) (T s) hm hT _, mul_one]

/-- Exact initial momentum density `(\rho u)_s(0, x) = n_s^0(x) u_0(x)` for `iaswF0`. -/
theorem iasw_va1DRhoU {m T : Fin 2 → ℝ} (a k : ℝ) {s : Fin 2} (hm : 0 < m s) (hT : 0 < T s)
    (x : ℝ) :
    va1DRhoU (fun _ ↦ iaswF0 m T a k s) 0 x = iaswN0 a k s x * iaswDriftVel (T 1) (m 0) a k x := by
  rw [va1DRhoU_apply, show (fun v ↦ v * iaswF0 m T a k s x v) = fun v ↦
      iaswN0 a k s x * (v * (Real.sqrt (m s / (2 * Real.pi * T s)) *
        Real.exp (-(m s * (v - iaswDriftVel (T 1) (m 0) a k x) ^ 2 / (2 * T s))))) from
      funext fun v ↦ by rw [iaswF0_def]; ring,
    integral_const_mul, integral_mul_maxwellian (m s) (T s) hm hT _]

/-- Exact derivative `E_{,x}(0, x) = a k^2 \sin(k x)` of `iaswE0 a k`. -/
theorem iaswE0_deriv (a k x : ℝ) : deriv (iaswE0 a k) x = a * k ^ 2 * Real.sin (k * x) :=
  ((((hasDerivAt_id x).const_mul k).cos.const_mul (-a * k)).congr_deriv
    (by simp; ring)).deriv

/-- Exact Gauss's law `E_{,x}(0, x) = \sum_s q_s \rho_s(0, x)` (`q = ![1, -1]`) for the
ion-acoustic shock initial data. -/
theorem iasw_gauss_eq {m T : Fin 2 → ℝ} (a k : ℝ) (hm : ∀ s, 0 < m s) (hT : ∀ s, 0 < T s)
    (x : ℝ) :
    deriv (iaswE0 a k) x =
      ∑ s : Fin 2, (![1, -1] : Fin 2 → ℝ) s * va1DRho (fun _ ↦ iaswF0 m T a k s) 0 x := by
  rw [iaswE0_deriv, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    iasw_va1DRho a k (hm 0) (hT 0) x, iasw_va1DRho a k (hm 1) (hT 1) x,
    iaswN0_zero, iaswN0_one, iaswNi0_def, iaswNe0_def]
  ring

/-- Spatial `L`-periodicity on `[0, L]` of `iaswF0` and `iaswE0` when `k = 2\pi / L` and `L ≠ 0`. -/
theorem iasw_periodicity (m T : Fin 2 → ℝ) (a : ℝ) {L : ℝ} (hL : L ≠ 0) (s : Fin 2) (v : ℝ) :
    Function.Periodic (fun x ↦ iaswF0 m T a (2 * Real.pi / L) s x v) L ∧
    Function.Periodic (iaswE0 a (2 * Real.pi / L)) L := by
  refine ⟨fun x ↦ ?_, fun x ↦ ?_⟩
  · simp only [iaswF0_def, iaswDriftVel_def, sin_two_pi_div_periodic hL x]
    fin_cases s <;> simp [iaswNi0_def, iaswNe0_def, sin_two_pi_div_periodic hL x]
  · simp only [iaswE0_def, cos_two_pi_div_periodic hL x]

/-- Zero total net initial charge `\int_0^L \sum_s q_s \rho_s(0, x)\,dx = 0` (`q = ![1, -1]`)
for the periodic IASW initial data with `k = 2\pi / L` and `L ≠ 0`. -/
theorem iasw_zero_total_charge {m T : Fin 2 → ℝ} (a : ℝ) {L : ℝ} (hL : L ≠ 0)
    (hm : ∀ s, 0 < m s) (hT : ∀ s, 0 < T s) :
    ∫ x in (0 : ℝ)..L, ∑ s : Fin 2, (![1, -1] : Fin 2 → ℝ) s *
      va1DRho (fun _ ↦ iaswF0 m T a (2 * Real.pi / L) s) 0 x = 0 := by
  let k : ℝ := 2 * Real.pi / L
  have heq : (fun x ↦ ∑ s : Fin 2, (![1, -1] : Fin 2 → ℝ) s *
      va1DRho (fun _ ↦ iaswF0 m T a k s) 0 x) = fun x ↦ a * k ^ 2 * Real.sin (k * x) :=
    funext fun x ↦ by rw [← iasw_gauss_eq a k hm hT x, iaswE0_deriv]
  have hG : ∀ x ∈ [[(0 : ℝ), L]],
      HasDerivAt (iaswE0 a k) (a * k ^ 2 * Real.sin (k * x)) x := fun x _ ↦
    (((hasDerivAt_id x).const_mul k).cos.const_mul (-a * k)).congr_deriv (by simp; ring)
  rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hG
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]
  simp only [iaswE0_def, mul_zero, Real.cos_zero]
  rw [show k * L = 2 * Real.pi by simp only [k]; field_simp [hL], Real.cos_two_pi]
  ring

/-- Concrete parameter witness for the ion-acoustic shock:
`m = ![1836, 1]`, `T = ![0.05, 1]`, `q = ![1, -1]`, `a = 0.2`, `L = 144`, verifying `r_m = 1836`,
`r_T = 20`, proven nonnegativity of `iaswF0` (with explicit bound `|a (1 - k^2)| ≤ 1`), exact
Gauss's law, `L`-periodicity, and zero total charge on `[0, L]`. -/
theorem iasw_params_witness (x v : ℝ) :
    let m : Fin 2 → ℝ := ![1836, 1]
    let T : Fin 2 → ℝ := ![0.05, 1]
    let q : Fin 2 → ℝ := ![1, -1]
    let a : ℝ := 0.2
    let L : ℝ := 144
    let k : ℝ := 2 * Real.pi / L
    (m 0 / m 1 = 1836 ∧ T 1 / T 0 = 20) ∧
    (∀ s, 0 ≤ iaswF0 m T a k s x v) ∧
    (deriv (iaswE0 a k) x = ∑ s : Fin 2, q s * va1DRho (fun _ ↦ iaswF0 m T a k s) 0 x) ∧
    (∀ s, Function.Periodic (fun y ↦ iaswF0 m T a k s y v) L ∧
      Function.Periodic (iaswE0 a k) L) ∧
    (∫ y in (0 : ℝ)..L, ∑ s : Fin 2, q s * va1DRho (fun _ ↦ iaswF0 m T a k s) 0 y = 0) := by
  intro m T q a L k
  have hm : ∀ s : Fin 2, 0 < m s := fun s ↦ by fin_cases s <;> norm_num [m]
  have hT : ∀ s : Fin 2, 0 < T s := fun s ↦ by fin_cases s <;> norm_num [T]
  have hk_pos : 0 < k := div_pos (mul_pos two_pos Real.pi_pos) (by norm_num [L])
  have hk_lt_one : k < 1 := by
    have hpi : Real.pi < 3.15 := Real.pi_lt_d2
    change 2 * Real.pi / 144 < 1
    linarith
  have hk2_nonneg : 0 ≤ k ^ 2 := sq_nonneg k
  have hk2_le_one : k ^ 2 ≤ 1 := by nlinarith
  have h1k2 : |1 - k ^ 2| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hak : |a * (1 - k ^ 2)| ≤ 1 := by
    rw [abs_mul]
    calc |a| * |1 - k ^ 2| ≤ 0.2 * 1 :=
          mul_le_mul (by norm_num [a]) h1k2 (abs_nonneg _) (by norm_num)
      _ ≤ 1 := by norm_num
  refine ⟨⟨by norm_num [m], by norm_num [T]⟩,
    fun s ↦ iaswF0_nonneg (by norm_num [a]) hak m T s x v,
    iasw_gauss_eq a k hm hT x,
    fun s ↦ iasw_periodicity m T a (by norm_num [L]) s v,
    iasw_zero_total_charge a (by norm_num [L]) hm hT⟩

end IonAcousticShock

/-! ### 5. KEEN Wave -/

section KEENWave

/-- Initial KEEN wave zero-drift Maxwellian distribution:
`f_s(0, x, v) = \sqrt{m_s / (2\pi T_s)} \exp(-m_s v^2 / (2 T_s))`. -/
def keenF0 (m T : Fin 2 → ℝ) (s : Fin 2) (_x v : ℝ) : ℝ :=
  Real.sqrt (m s / (2 * Real.pi * T s)) * Real.exp (-(m s * v ^ 2 / (2 * T s)))

/-- Explicit defining formula for `keenF0`. -/
theorem keenF0_def (m T : Fin 2 → ℝ) (s : Fin 2) (x v : ℝ) :
    keenF0 m T s x v =
      Real.sqrt (m s / (2 * Real.pi * T s)) * Real.exp (-(m s * v ^ 2 / (2 * T s))) := rfl

/-- Initial KEEN wave electric field `E(0, x) = 0`. -/
def keenE0 : ℝ → ℝ := fun _ ↦ 0

/-- Explicit defining formula for `keenE0`. -/
theorem keenE0_def (x : ℝ) : keenE0 x = 0 := rfl

/-- Unnormalized ponderomotive envelope `g(t)`:
`g(t) = \frac{1}{2} [\tanh((t - t_L) / t_{wL}) - \tanh((t - t_R) / t_{wR})]`. -/
def keenEnvelopeG (tL twL tR twR t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (Real.tanh ((t - tL) / twL) - Real.tanh ((t - tR) / twR))

/-- Explicit defining formula for `keenEnvelopeG`. -/
theorem keenEnvelopeG_def (tL twL tR twR t : ℝ) :
    keenEnvelopeG tL twL tR twR t =
      (1 / 2 : ℝ) * (Real.tanh ((t - tL) / twL) - Real.tanh ((t - tR) / twR)) := rfl

/-- Normalized ponderomotive envelope `a(t) = (g(t) - g(0)) / (1 - g(0))`. -/
def keenEnvelopeA (tL twL tR twR t : ℝ) : ℝ :=
  (keenEnvelopeG tL twL tR twR t - keenEnvelopeG tL twL tR twR 0) /
    (1 - keenEnvelopeG tL twL tR twR 0)

/-- Explicit defining formula for `keenEnvelopeA`. -/
theorem keenEnvelopeA_def (tL twL tR twR t : ℝ) :
    keenEnvelopeA tL twL tR twR t =
      (keenEnvelopeG tL twL tR twR t - keenEnvelopeG tL twL tR twR 0) /
        (1 - keenEnvelopeG tL twL tR twR 0) := rfl

/-- Prescribed laser-induced ponderomotive drive field:
`E_{\mathrm{pond}}(x, t) = a_{\mathrm{Dr}} k_{\mathrm{Dr}} a(t)
\sin(k_{\mathrm{Dr}} x - \omega_{\mathrm{Dr}} t)`. -/
def keenPondE (aDr kDr omegaDr tL twL tR twR x t : ℝ) : ℝ :=
  aDr * kDr * keenEnvelopeA tL twL tR twR t * Real.sin (kDr * x - omegaDr * t)

/-- Explicit defining formula for `keenPondE`. -/
theorem keenPondE_def (aDr kDr omegaDr tL twL tR twR x t : ℝ) :
    keenPondE aDr kDr omegaDr tL twL tR twR x t =
      aDr * kDr * keenEnvelopeA tL twL tR twR t * Real.sin (kDr * x - omegaDr * t) := rfl

/-- Effective electric field `\widetilde{E}(t, x) = E(t, x) - E_{\mathrm{pond}}(x, t)`. -/
def keenEffectiveE (E : ℝ → ℝ → ℝ) (aDr kDr omegaDr tL twL tR twR t x : ℝ) : ℝ :=
  E t x - keenPondE aDr kDr omegaDr tL twL tR twR x t

/-- Explicit defining formula for `keenEffectiveE`. -/
theorem keenEffectiveE_def (E : ℝ → ℝ → ℝ) (aDr kDr omegaDr tL twL tR twR t x : ℝ) :
    keenEffectiveE E aDr kDr omegaDr tL twL tR twR t x =
      E t x - keenPondE aDr kDr omegaDr tL twL tR twR x t := rfl

/-- Amplitude of the `m`th spatial Fourier harmonic of a species density `n(t, x)`:
`\left|\frac{1}{L} \int_0^L n(t, x) e^{-i m k_{\mathrm{Dr}} x}\,dx\right|`. -/
def keenDensityHarmonic (L kDr : ℝ) (n : ℝ → ℝ → ℝ) (m : ℕ) (t : ℝ) : ℝ :=
  ‖(1 / (L : ℂ)) * ∫ x in (0 : ℝ)..L, (n t x : ℂ) *
    Complex.exp (-(m : ℂ) * (kDr : ℂ) * (x : ℂ) * Complex.I)‖

/-- Explicit defining formula for `keenDensityHarmonic`. -/
theorem keenDensityHarmonic_def (L kDr : ℝ) (n : ℝ → ℝ → ℝ) (m : ℕ) (t : ℝ) :
    keenDensityHarmonic L kDr n m t =
      ‖(1 / (L : ℂ)) * ∫ x in (0 : ℝ)..L, (n t x : ℂ) *
        Complex.exp (-(m : ℂ) * (kDr : ℂ) * (x : ℂ) * Complex.I)‖ := rfl

/-- Pointwise nonnegativity `0 ≤ keenF0 m T s x v`. -/
theorem keenF0_nonneg (m T : Fin 2 → ℝ) (s : Fin 2) (x v : ℝ) : 0 ≤ keenF0 m T s x v :=
  mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le

/-- Strict positivity `0 < keenF0 m T s x v` when `0 < m s` and `0 < T s`. -/
theorem keenF0_pos {m T : Fin 2 → ℝ} {s : Fin 2} (hm : 0 < m s) (hT : 0 < T s) (x v : ℝ) :
    0 < keenF0 m T s x v :=
  mul_pos (Real.sqrt_pos.mpr (div_pos hm (by positivity))) (Real.exp_pos _)

/-- Exact initial density `\rho_s(0, x) = 1` for `keenF0`. -/
theorem keen_va1DRho {m T : Fin 2 → ℝ} {s : Fin 2} (hm : 0 < m s) (hT : 0 < T s) (x : ℝ) :
    va1DRho (fun _ ↦ keenF0 m T s) 0 x = 1 := by
  rw [va1DRho_apply, show (fun v ↦ keenF0 m T s x v) = fun v ↦
      Real.sqrt (m s / (2 * Real.pi * T s)) *
        Real.exp (-(m s * (v - 0) ^ 2 / (2 * T s))) from
      funext fun v ↦ by rw [keenF0_def, sub_zero],
    integral_maxwellian (m s) (T s) hm hT 0]

/-- Exact initial momentum density `(\rho u)_s(0, x) = 0` for `keenF0`. -/
theorem keen_va1DRhoU {m T : Fin 2 → ℝ} {s : Fin 2} (hm : 0 < m s) (hT : 0 < T s) (x : ℝ) :
    va1DRhoU (fun _ ↦ keenF0 m T s) 0 x = 0 := by
  rw [va1DRhoU_apply, show (fun v ↦ v * keenF0 m T s x v) = fun v ↦
      v * (Real.sqrt (m s / (2 * Real.pi * T s)) *
        Real.exp (-(m s * (v - 0) ^ 2 / (2 * T s)))) from
      funext fun v ↦ by rw [keenF0_def, sub_zero],
    integral_mul_maxwellian (m s) (T s) hm hT 0]

/-- Exact Gauss's law `E_{,x}(0, x) = \sum_s q_s \rho_s(0, x)` (`q = ![1, -1]`) for the KEEN
initial data. -/
theorem keen_gauss_eq {m T : Fin 2 → ℝ} (hm : ∀ s, 0 < m s) (hT : ∀ s, 0 < T s) (x : ℝ) :
    deriv keenE0 x =
      ∑ s : Fin 2, (![1, -1] : Fin 2 → ℝ) s * va1DRho (fun _ ↦ keenF0 m T s) 0 x := by
  rw [Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    keen_va1DRho (hm 0) (hT 0) x, keen_va1DRho (hm 1) (hT 1) x]
  change deriv (fun _ : ℝ ↦ (0 : ℝ)) x = _
  rw [deriv_const]; ring

/-- Zero total net initial charge `\int_0^L \sum_s q_s \rho_s(0, x)\,dx = 0` (`q = ![1, -1]`)
for the KEEN initial data. -/
theorem keen_zero_total_charge {m T : Fin 2 → ℝ} (hm : ∀ s, 0 < m s) (hT : ∀ s, 0 < T s)
    (L : ℝ) :
    ∫ x in (0 : ℝ)..L, ∑ s : Fin 2, (![1, -1] : Fin 2 → ℝ) s *
      va1DRho (fun _ ↦ keenF0 m T s) 0 x = 0 := by
  have heq : (fun x ↦ ∑ s : Fin 2, (![1, -1] : Fin 2 → ℝ) s *
      va1DRho (fun _ ↦ keenF0 m T s) 0 x) = fun _ ↦ (0 : ℝ) := funext fun x ↦ by
    rw [Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      keen_va1DRho (hm 0) (hT 0) x, keen_va1DRho (hm 1) (hT 1) x]
    ring
  rw [heq, intervalIntegral.integral_zero]

private lemma abs_tanh_lt_one_via_sinh_cosh (y : ℝ) : |Real.tanh y| < 1 := by
  rw [Real.tanh_eq_sinh_div_cosh, abs_div, abs_of_pos (Real.cosh_pos y),
    div_lt_one (Real.cosh_pos y)]
  have hsq : |Real.sinh y| ^ 2 < (Real.cosh y) ^ 2 := by
    rw [sq_abs]; linarith [Real.cosh_sq_sub_sinh_sq y]
  exact lt_of_pow_lt_pow_left₀ 2 (Real.cosh_pos y).le hsq

/-- Strict bound `|keenEnvelopeG tL twL tR twR t| < 1` (ensuring `1 - g(0) > 0` in the
normalization denominator of `keenEnvelopeA`). -/
theorem keenEnvelopeG_abs_lt_one (tL twL tR twR t : ℝ) :
    |keenEnvelopeG tL twL tR twR t| < 1 := by
  rw [keenEnvelopeG_def, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have h1 := abs_tanh_lt_one_via_sinh_cosh ((t - tL) / twL)
  have h2 := abs_tanh_lt_one_via_sinh_cosh ((t - tR) / twR)
  linarith [abs_sub (Real.tanh ((t - tL) / twL)) (Real.tanh ((t - tR) / twR))]

/-- Normalized envelope vanishes initially: `keenEnvelopeA tL twL tR twR 0 = 0`. -/
theorem keenEnvelopeA_zero (tL twL tR twR : ℝ) : keenEnvelopeA tL twL tR twR 0 = 0 := by
  rw [keenEnvelopeA_def, sub_self, zero_div]

/-- Global upper bound `keenEnvelopeA tL twL tR twR t ≤ 1`. -/
theorem keenEnvelopeA_le_one (tL twL tR twR t : ℝ) : keenEnvelopeA tL twL tR twR t ≤ 1 := by
  have hden : 0 < 1 - keenEnvelopeG tL twL tR twR 0 :=
    sub_pos.mpr (abs_lt.mp (keenEnvelopeG_abs_lt_one tL twL tR twR 0)).2
  have hg : keenEnvelopeG tL twL tR twR t < 1 :=
    (abs_lt.mp (keenEnvelopeG_abs_lt_one tL twL tR twR t)).2
  rw [keenEnvelopeA_def, div_le_one hden]
  linarith

/-- Ponderomotive drive vanishes initially: `keenPondE aDr kDr omegaDr tL twL tR twR x 0 = 0`. -/
theorem keenPondE_zero (aDr kDr omegaDr tL twL tR twR x : ℝ) :
    keenPondE aDr kDr omegaDr tL twL tR twR x 0 = 0 := by
  rw [keenPondE_def, keenEnvelopeA_zero, mul_zero, zero_mul]

/-- Effective electric field vanishes initially when `E(0, ·) = keenE0`:
`keenEffectiveE (fun _ ↦ keenE0) aDr kDr omegaDr tL twL tR twR 0 x = 0`. -/
theorem keenEffectiveE_zero (aDr kDr omegaDr tL twL tR twR x : ℝ) :
    keenEffectiveE (fun _ ↦ keenE0) aDr kDr omegaDr tL twL tR twR 0 x = 0 := by
  rw [keenEffectiveE_def, keenE0_def, keenPondE_zero, sub_zero]

/-- Nonnegativity `0 ≤ keenDensityHarmonic L kDr n m t`. -/
theorem keenDensityHarmonic_nonneg (L kDr : ℝ) (n : ℝ → ℝ → ℝ) (m : ℕ) (t : ℝ) :
    0 ≤ keenDensityHarmonic L kDr n m t :=
  norm_nonneg _

/-- Any spatially constant density profile `n(t, ·) = c` has vanishing `m`-th Fourier harmonic
(`1 ≤ m`) when `k_{\mathrm{Dr}} = 2\pi / L` and `0 < L`. -/
theorem keenDensityHarmonic_const {L : ℝ} (hL : 0 < L) (n : ℝ → ℝ → ℝ) (c t : ℝ)
    (hconst : ∀ x, n t x = c) {m : ℕ} (hm : 1 ≤ m) :
    keenDensityHarmonic L (2 * Real.pi / L) n m t = 0 := by
  rw [keenDensityHarmonic_def]
  let α : ℂ := -((m : ℂ) * ((2 * Real.pi / L : ℝ) : ℂ) * Complex.I)
  have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hL0 : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL.ne'
  have hk0 : ((2 * Real.pi / L : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (div_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hL.ne')
  have hα : α ≠ 0 := neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero hm0 hk0) Complex.I_ne_zero)
  have heq : (fun x : ℝ ↦ (n t x : ℂ) *
        Complex.exp (-(m : ℂ) * ((2 * Real.pi / L : ℝ) : ℂ) * (x : ℂ) * Complex.I)) =
      fun x : ℝ ↦ (c : ℂ) * Complex.exp (α * (x : ℂ)) := funext fun x ↦ by
    rw [hconst x]; simp only [α]; ring_nf
  have hG : ∀ x ∈ [[(0 : ℝ), L]],
      HasDerivAt (fun y : ℝ ↦ Complex.exp (α * (y : ℂ)) / α)
        (Complex.exp (α * (x : ℂ))) x := fun x _ ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ α * (y : ℂ)) α x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul α
    refine (hlin.cexp.div_const α).congr_deriv ?_
    simp [mul_div_cancel_right₀ _ hα]
  have hcont : Continuous fun x : ℝ ↦ Complex.exp (α * (x : ℂ)) := by fun_prop
  rw [heq, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hG (hcont.intervalIntegrable 0 L)]
  have hαL : α * (L : ℂ) = ((-m : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    simp only [α, Int.cast_neg, Int.cast_natCast, Complex.ofReal_div, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    field_simp [hL0]
  rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, hαL,
    Complex.exp_int_mul_two_pi_mul_I, sub_self, mul_zero, mul_zero, norm_zero]

/-- Concrete parameter witness for the KEEN wave: `m = ![1836, 1]`, `T = ![1, 1]`, `q = ![1, -1]`,
`aDr = 0.2`, `kDrNum = 0.26`, `omegaDr = 0.37`, `tL = 69`, `tw = 20`, `tR = 307`, `L = 24.1`,
verifying `r_m = 1836`, `r_T = 1`, `|2\pi / L - 0.26| < 10^{-3}`, vanishing initial Fourier
density harmonics for modes `m ∈ {1, ..., 5}`, zero initial drive, and Gauss's law. -/
theorem keen_params_witness (x v : ℝ) :
    let m : Fin 2 → ℝ := ![1836, 1]
    let T : Fin 2 → ℝ := ![1, 1]
    let q : Fin 2 → ℝ := ![1, -1]
    let aDr : ℝ := 0.2
    let kDrNum : ℝ := 0.26
    let omegaDr : ℝ := 0.37
    let tL : ℝ := 69
    let tw : ℝ := 20
    let tR : ℝ := 307
    let L : ℝ := 24.1
    (m 0 / m 1 = 1836 ∧ T 1 / T 0 = 1) ∧
    |2 * Real.pi / L - kDrNum| < 1 / 1000 ∧
    (∀ s, 0 ≤ keenF0 m T s x v) ∧
    (∀ s : Fin 2, ∀ mode ∈ Finset.Icc 1 5,
      keenDensityHarmonic L (2 * Real.pi / L)
        (fun t y ↦ va1DRho (fun _ ↦ keenF0 m T s) t y) mode 0 = 0) ∧
    (keenPondE aDr kDrNum omegaDr tL tw tR tw x 0 = 0 ∧
      keenEffectiveE (fun _ ↦ keenE0) aDr kDrNum omegaDr tL tw tR tw 0 x = 0) ∧
    (deriv keenE0 x = ∑ s : Fin 2, q s * va1DRho (fun _ ↦ keenF0 m T s) 0 x) := by
  intro m T q aDr kDrNum omegaDr tL tw tR L
  have hm : ∀ s : Fin 2, 0 < m s := fun s ↦ by fin_cases s <;> norm_num [m]
  have hT : ∀ s : Fin 2, 0 < T s := fun s ↦ by fin_cases s <;> norm_num [T]
  have hk_approx : |2 * Real.pi / L - kDrNum| < 1 / 1000 := by
    have hlo : -(1 / 1000 : ℝ) < 2 * Real.pi / 24.1 - 0.26 := by
      have hpi := Real.pi_gt_d4
      rw [lt_sub_iff_add_lt, lt_div_iff₀ (by norm_num : (0 : ℝ) < 24.1)]
      linarith
    have hhi : 2 * Real.pi / 24.1 - 0.26 < 1 / 1000 := by
      have hpi := Real.pi_lt_d4
      rw [sub_lt_iff_lt_add, div_lt_iff₀ (by norm_num : (0 : ℝ) < 24.1)]
      linarith
    exact abs_lt.mpr ⟨hlo, hhi⟩
  refine ⟨⟨by norm_num [m], by norm_num [T]⟩, hk_approx,
    fun s ↦ keenF0_nonneg m T s x v,
    fun s mode hmode ↦ keenDensityHarmonic_const (by norm_num [L])
      (fun t y ↦ va1DRho (fun _ ↦ keenF0 m T s) t y) 1 0
      (fun y ↦ keen_va1DRho (hm s) (hT s) y) (Finset.mem_Icc.mp hmode).1,
    ⟨keenPondE_zero aDr kDrNum omegaDr tL tw tR tw x,
      keenEffectiveE_zero aDr kDrNum omegaDr tL tw tR tw x⟩,
    keen_gauss_eq hm hT x⟩

end KEENWave

end Papers.arxiv_2609_32206

end
