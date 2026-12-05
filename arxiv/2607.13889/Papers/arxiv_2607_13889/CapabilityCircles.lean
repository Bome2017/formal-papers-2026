module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Malmer, Emil Hillberg, Olof
   Samuelsson, "VSC-HVDC setpoint adjustment for maximum grid utilisation under voltage
   constraints", arXiv:2607.13889 (v1), https://arxiv.org/abs/2607.13889v1, DOI:
   https://doi.org/10.1109/SEST67798.2026.11712298. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# VSC-HVDC Capability Circles and Y-Delta Network Reduction

This module formalizes the steady-state VSC-HVDC converter station model and its circular
$P$--$Q$ capability limits at the AC system bus from Section II, Section III, and Section VI.B
of Malmer, Hillberg, and Samuelsson (`arXiv:2607.13889v1`).

## Main declarations

- `VscConverter`: phase reactor impedance $\underline{Z}_c$, shunt filter impedance
  $\underline{Z}_f$, step-up transformer impedance $\underline{Z}_{tf}$, and maximum
  converter current and voltage magnitudes $I_{c_{\max}}, U_{c_{\max}}$.
- `CapabilityCircle`: a circular capability limit in the $P$--$Q$ plane with centre
  $(P_0, Q_0)$ and radius $r$, together with its closed-disk membership predicate `memDisk`.
- `shuntAdmittanceY1`, `seriesAdmittanceY2`, `converterShuntAdmittanceY3`: the $Y$--$\Delta$
  equivalent admittances of the $(\underline{Z}_c, \underline{Z}_f, \underline{Z}_{tf})$
  star network, proved algebraically equivalent to the star KCL/Ohm circuit equations in
  `yDelta_star_equivalence`.
- `currentLimitCircle` and `voltageLimitCircle`: the closed-form current and PWM voltage
  capability circles at the system bus, proved
  equivalent to the converter current and voltage magnitude bounds in
  `current_limit_equiv_circuit` and `voltage_limit_equiv_circuit`.
- `mmc_filterless_specialization`, `lossless_centers_zero_active_power`, and
  `lossless_filterless_voltage_dominance`: special-case reductions (modular multilevel converter
  filterless limit, zero-resistance lossless limit, and the voltage-margin criterion
  $U_{c_{\max}} - U_s > (X_c + X_{tf}) I_{c_{\max}}$).
- `nordBaltBenchmarkConverter`: concrete parameter instantiation from Table I of the source.

## Source correspondence

- Section II: `currentLimitCircle`,
  `voltageLimitCircle`, `yDelta_star_equivalence`, `current_limit_equiv_circuit`,
  `voltage_limit_equiv_circuit`.
- Section III (Table I and MMC / lossless remarks): `nordBaltBenchmarkConverter`,
  `mmc_filterless_specialization`, `lossless_centers_zero_active_power`.
- Section VI.B (lossless, filterless voltage-limit dominance inequality):
  `lossless_filterless_voltage_dominance`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_13889

noncomputable section

/-- Electrical impedances and converter magnitude limits of a VSC-HVDC station connected
to an AC system bus through a phase reactor `zC`, shunt filter `zF`, and step-up
transformer `zTf`. -/
@[ext]
structure VscConverter where
  /-- Converter phase reactor impedance $\underline{Z}_c = R_c + j X_c$ (in p.u.). -/
  zC : ℂ
  /-- Shunt filter impedance $\underline{Z}_f$ (in p.u.). -/
  zF : ℂ
  /-- Step-up transformer impedance $\underline{Z}_{tf} = R_{tf} + j X_{tf}$ (in p.u.). -/
  zTf : ℂ
  /-- Maximum converter AC current magnitude $I_{c_{\max}}$ (in p.u.). -/
  iCMax : ℝ
  /-- Maximum converter PWM AC voltage magnitude $U_{c_{\max}}$ (in p.u.). -/
  uCMax : ℝ

/-- A circular capability boundary in the active-reactive ($P$--$Q$) power plane with centre
$(P_0, Q_0)$ and radius $r$. -/
@[ext]
structure CapabilityCircle where
  /-- Active power coordinate $P_0$ of the circle centre. -/
  p0 : ℝ
  /-- Reactive power coordinate $Q_0$ of the circle centre. -/
  q0 : ℝ
  /-- Radius $r$ of the capability circle. -/
  r : ℝ

/-- Complex centre $\underline{S}_0 = P_0 + j Q_0$ of a capability circle. -/
def CapabilityCircle.center (c : CapabilityCircle) : ℂ :=
  ⟨c.p0, c.q0⟩

@[simp]
theorem CapabilityCircle.center_re (c : CapabilityCircle) : c.center.re = c.p0 := rfl

@[simp]
theorem CapabilityCircle.center_im (c : CapabilityCircle) : c.center.im = c.q0 := rfl

/-- Membership of a complex power injection $\underline{S} = P + j Q$ in the closed disk
bounded by the capability circle `c`. -/
def CapabilityCircle.memDisk (c : CapabilityCircle) (s : ℂ) : Prop :=
  (s.re - c.p0) ^ 2 + (s.im - c.q0) ^ 2 ≤ c.r ^ 2

theorem CapabilityCircle.memDisk_def (c : CapabilityCircle) (s : ℂ) :
    c.memDisk s ↔ (s.re - c.p0) ^ 2 + (s.im - c.q0) ^ 2 ≤ c.r ^ 2 := Iff.rfl

@[simp]
theorem CapabilityCircle.memDisk_mk (c : CapabilityCircle) (p q : ℝ) :
    c.memDisk ⟨p, q⟩ ↔ (p - c.p0) ^ 2 + (q - c.q0) ^ 2 ≤ c.r ^ 2 := Iff.rfl

/-- Common $Y$--$\Delta$ denominator
$\underline{D} = \underline{Z}_c \underline{Z}_f + \underline{Z}_f \underline{Z}_{tf}
+ \underline{Z}_{tf} \underline{Z}_c$ for the star network of converter, filter, and
transformer impedances. -/
def yDeltaDenominator (conv : VscConverter) : ℂ :=
  conv.zC * conv.zF + conv.zF * conv.zTf + conv.zTf * conv.zC

theorem yDeltaDenominator_def (conv : VscConverter) :
    yDeltaDenominator conv =
      conv.zC * conv.zF + conv.zF * conv.zTf + conv.zTf * conv.zC := rfl

/-- Shunt $\Delta$-admittance $\underline{Y}_1$ at the system bus $\underline{U}_s$ obtained
from the $Y$--$\Delta$ transformation of $(\underline{Z}_c, \underline{Z}_f,
\underline{Z}_{tf})$. -/
def shuntAdmittanceY1 (conv : VscConverter) : ℂ :=
  conv.zC / yDeltaDenominator conv

theorem shuntAdmittanceY1_def (conv : VscConverter) :
    shuntAdmittanceY1 conv = conv.zC / yDeltaDenominator conv := rfl

/-- Series $\Delta$-admittance $\underline{Y}_2$ between the system bus $\underline{U}_s$ and
the converter terminal $\underline{U}_c$ obtained from the $Y$--$\Delta$ transformation. -/
def seriesAdmittanceY2 (conv : VscConverter) : ℂ :=
  conv.zF / yDeltaDenominator conv

theorem seriesAdmittanceY2_def (conv : VscConverter) :
    seriesAdmittanceY2 conv = conv.zF / yDeltaDenominator conv := rfl

/-- Shunt $\Delta$-admittance $\underline{Y}_3$ at the converter bus $\underline{U}_c$ obtained
from the $Y$--$\Delta$ transformation. -/
def converterShuntAdmittanceY3 (conv : VscConverter) : ℂ :=
  conv.zTf / yDeltaDenominator conv

theorem converterShuntAdmittanceY3_def (conv : VscConverter) :
    converterShuntAdmittanceY3 conv = conv.zTf / yDeltaDenominator conv := rfl

/-- Equivalence between the impedance form and the admittance form
$\underline{Y}_1 = \underline{Y}_f \underline{Y}_{tf} / (\underline{Y}_c + \underline{Y}_f
+ \underline{Y}_{tf})$ and $\underline{Y}_2 = \underline{Y}_c \underline{Y}_{tf} /
(\underline{Y}_c + \underline{Y}_f + \underline{Y}_{tf})$ of the $Y$--$\Delta$ transformation. -/
theorem yDelta_admittance_form (conv : VscConverter)
    (hzC : conv.zC ≠ 0) (hzF : conv.zF ≠ 0) (hzTf : conv.zTf ≠ 0)
    (hD : yDeltaDenominator conv ≠ 0) :
    shuntAdmittanceY1 conv =
      (conv.zF⁻¹ * conv.zTf⁻¹) / (conv.zC⁻¹ + conv.zF⁻¹ + conv.zTf⁻¹) ∧
    seriesAdmittanceY2 conv =
      (conv.zC⁻¹ * conv.zTf⁻¹) / (conv.zC⁻¹ + conv.zF⁻¹ + conv.zTf⁻¹) := by
  have hsum : conv.zC⁻¹ + conv.zF⁻¹ + conv.zTf⁻¹ =
      yDeltaDenominator conv / (conv.zC * conv.zF * conv.zTf) := by
    rw [yDeltaDenominator_def]
    field_simp
    ring
  have hsum_ne : conv.zC⁻¹ + conv.zF⁻¹ + conv.zTf⁻¹ ≠ 0 := by
    rw [hsum]
    exact div_ne_zero hD (mul_ne_zero (mul_ne_zero hzC hzF) hzTf)
  refine ⟨?_, ?_⟩
  · rw [shuntAdmittanceY1_def, hsum]
    field_simp
  · rw [seriesAdmittanceY2_def, hsum]
    field_simp

/-- Star-to-delta circuit equivalence for the VSC station: if the filter bus voltage `uF`,
converter terminal voltage `uC`, converter current `iC`, and grid-injected current `iG`
satisfy Kirchhoff's current law at the filter bus and Ohm's law across `zTf`, `zC`, and `zF`,
then `iG` equals the $\Delta$-network port current
$\underline{Y}_2 \underline{U}_c - (\underline{Y}_1 + \underline{Y}_2) \underline{U}_s$. -/
theorem yDelta_star_equivalence (conv : VscConverter)
    (uS uF uC iC iG : ℂ)
    (hzF : conv.zF ≠ 0) (hD : yDeltaDenominator conv ≠ 0)
    (hOhmTf : uF - uS = conv.zTf * iG)
    (hOhmC : uC - uF = conv.zC * iC)
    (hKclF : iC = uF / conv.zF + iG) :
    iG = seriesAdmittanceY2 conv * uC -
      (shuntAdmittanceY1 conv + seriesAdmittanceY2 conv) * uS := by
  have huF : uF = uS + conv.zTf * iG := by linear_combination hOhmTf
  have huC : uC = uS + conv.zTf * iG + conv.zC * (uF / conv.zF + iG) := by
    linear_combination hOhmC + conv.zC * hKclF + huF
  rw [shuntAdmittanceY1_def, seriesAdmittanceY2_def, huC, huF]
  field_simp [hzF, hD]
  rw [yDeltaDenominator_def]
  ring

/-- Complex centre $\underline{S}_0^{(i)} = -U_s^2 / (\underline{Z}_f^* + \underline{Z}_{tf}^*)$
of the VSC-HVDC current-limit circle at the system bus. -/
def currentLimitCenter (conv : VscConverter) (uS : ℝ) : ℂ :=
  -((uS : ℂ) ^ 2) * (1 / (star conv.zF + star conv.zTf))

theorem currentLimitCenter_def (conv : VscConverter) (uS : ℝ) :
    currentLimitCenter conv uS =
      -((uS : ℂ) ^ 2) * (1 / (star conv.zF + star conv.zTf)) := rfl

/-- Radius $r_i = U_s I_{c_{\max}} \left|\underline{Z}_f^* / (\underline{Z}_f^* +
\underline{Z}_{tf}^*)\right|$ of the VSC-HVDC current-limit circle. -/
def currentLimitRadius (conv : VscConverter) (uS : ℝ) : ℝ :=
  uS * conv.iCMax * ‖star conv.zF / (star conv.zF + star conv.zTf)‖

theorem currentLimitRadius_def (conv : VscConverter) (uS : ℝ) :
    currentLimitRadius conv uS =
      uS * conv.iCMax * ‖star conv.zF / (star conv.zF + star conv.zTf)‖ := rfl

/-- Circular $P$--$Q$ capability limit imposed by the maximum converter current $I_{c_{\max}}$
at system bus voltage magnitude $U_s$. -/
def currentLimitCircle (conv : VscConverter) (uS : ℝ) : CapabilityCircle where
  p0 := (currentLimitCenter conv uS).re
  q0 := (currentLimitCenter conv uS).im
  r := currentLimitRadius conv uS

@[simp]
theorem currentLimitCircle_p0 (conv : VscConverter) (uS : ℝ) :
    (currentLimitCircle conv uS).p0 = (currentLimitCenter conv uS).re := rfl

@[simp]
theorem currentLimitCircle_q0 (conv : VscConverter) (uS : ℝ) :
    (currentLimitCircle conv uS).q0 = (currentLimitCenter conv uS).im := rfl

@[simp]
theorem currentLimitCircle_r (conv : VscConverter) (uS : ℝ) :
    (currentLimitCircle conv uS).r = currentLimitRadius conv uS := rfl

@[simp]
theorem currentLimitCircle_center (conv : VscConverter) (uS : ℝ) :
    (currentLimitCircle conv uS).center = currentLimitCenter conv uS := rfl

/-- Complex centre $\underline{S}_0^{(v)} = -U_s^2 (\underline{Y}_1^* + \underline{Y}_2^*)$
of the VSC-HVDC PWM voltage-limit circle at the system bus. -/
def voltageLimitCenter (conv : VscConverter) (uS : ℝ) : ℂ :=
  -((uS : ℂ) ^ 2) * (star (shuntAdmittanceY1 conv) + star (seriesAdmittanceY2 conv))

theorem voltageLimitCenter_def (conv : VscConverter) (uS : ℝ) :
    voltageLimitCenter conv uS =
      -((uS : ℂ) ^ 2) * (star (shuntAdmittanceY1 conv) + star (seriesAdmittanceY2 conv)) := rfl

/-- Radius $r_v = U_s U_{c_{\max}} Y_2$ of the VSC-HVDC PWM voltage-limit circle, where
$Y_2 = \|\underline{Y}_2\|$. -/
def voltageLimitRadius (conv : VscConverter) (uS : ℝ) : ℝ :=
  uS * conv.uCMax * ‖seriesAdmittanceY2 conv‖

theorem voltageLimitRadius_def (conv : VscConverter) (uS : ℝ) :
    voltageLimitRadius conv uS = uS * conv.uCMax * ‖seriesAdmittanceY2 conv‖ := rfl

/-- Circular $P$--$Q$ capability limit imposed by the maximum converter PWM voltage
$U_{c_{\max}}$ at system bus voltage magnitude $U_s$. -/
def voltageLimitCircle (conv : VscConverter) (uS : ℝ) : CapabilityCircle where
  p0 := (voltageLimitCenter conv uS).re
  q0 := (voltageLimitCenter conv uS).im
  r := voltageLimitRadius conv uS

@[simp]
theorem voltageLimitCircle_p0 (conv : VscConverter) (uS : ℝ) :
    (voltageLimitCircle conv uS).p0 = (voltageLimitCenter conv uS).re := rfl

@[simp]
theorem voltageLimitCircle_q0 (conv : VscConverter) (uS : ℝ) :
    (voltageLimitCircle conv uS).q0 = (voltageLimitCenter conv uS).im := rfl

@[simp]
theorem voltageLimitCircle_r (conv : VscConverter) (uS : ℝ) :
    (voltageLimitCircle conv uS).r = voltageLimitRadius conv uS := rfl

@[simp]
theorem voltageLimitCircle_center (conv : VscConverter) (uS : ℝ) :
    (voltageLimitCircle conv uS).center = voltageLimitCenter conv uS := rfl

private lemma normSq_eq_memDisk (c : CapabilityCircle) (s : ℂ) (hr : 0 ≤ c.r) :
    ‖s - c.center‖ ≤ c.r ↔ c.memDisk s := by
  have hnorm : ‖s - c.center‖ ^ 2 = (s.re - c.p0) ^ 2 + (s.im - c.q0) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, CapabilityCircle.center_re,
      CapabilityCircle.center_im]
    ring
  rw [CapabilityCircle.memDisk_def, ← hnorm]
  constructor
  · intro h
    nlinarith [norm_nonneg (s - c.center)]
  · intro h
    nlinarith [norm_nonneg (s - c.center)]

/-- Derivation of the current-limit circle from the station circuit
equations: for positive system bus voltage $U_s > 0$, non-zero filter impedance
$\underline{Z}_f \ne 0$, and non-zero series branch $\underline{Z}_f + \underline{Z}_{tf} \ne 0$,
the converter current bound $\|\underline{I}_c\| \le I_{c_{\max}}$ is equivalent to membership
of the injected complex power $\underline{S}_g = U_s \underline{I}_g^*$ in the closed disk
bounded by `currentLimitCircle conv uS`. -/
theorem current_limit_equiv_circuit (conv : VscConverter) (uS : ℝ)
    (uF iC iG : ℂ)
    (huS : 0 < uS) (hiMax : 0 ≤ conv.iCMax)
    (hzF : conv.zF ≠ 0) (hzSum : conv.zF + conv.zTf ≠ 0)
    (hOhmTf : uF - (uS : ℂ) = conv.zTf * iG)
    (hKclF : iC = uF / conv.zF + iG) :
    ‖iC‖ ≤ conv.iCMax ↔
      (currentLimitCircle conv uS).memDisk ((uS : ℂ) * star iG) := by
  have hzStar : star conv.zF + star conv.zTf ≠ 0 := by
    rw [← star_add]
    exact star_ne_zero.mpr hzSum
  have huF : uF = (uS : ℂ) + conv.zTf * iG := by linear_combination hOhmTf
  have hiG_rel : (conv.zF + conv.zTf) * iG = conv.zF * iC - (uS : ℂ) := by
    rw [hKclF, huF]
    field_simp [hzF]
    ring
  have hs_diff : (uS : ℂ) * star iG - (currentLimitCircle conv uS).center =
      (uS : ℂ) * (star conv.zF / (star conv.zF + star conv.zTf)) * star iC := by
    rw [currentLimitCircle_center, currentLimitCenter_def]
    have hstar_rel : (star conv.zF + star conv.zTf) * star iG =
        star conv.zF * star iC - (uS : ℂ) := by
      have h1 := congrArg star hiG_rel
      simp only [star_mul, star_add, star_sub, Complex.star_def, Complex.conj_ofReal] at h1 ⊢
      linear_combination h1
    have hiG_star : star iG =
        (star conv.zF * star iC - (uS : ℂ)) / (star conv.zF + star conv.zTf) :=
      eq_div_of_mul_eq hzStar (by rw [mul_comm]; exact hstar_rel)
    rw [hiG_star]
    field_simp [hzStar]
    ring
  have hr_nonneg : 0 ≤ (currentLimitCircle conv uS).r := by
    rw [currentLimitCircle_r, currentLimitRadius_def]
    exact mul_nonneg (mul_nonneg (le_of_lt huS) hiMax) (norm_nonneg _)
  rw [← normSq_eq_memDisk _ _ hr_nonneg, hs_diff]
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt huS),
    norm_star, currentLimitCircle_r, currentLimitRadius_def]
  have hzF_star_ne : star conv.zF ≠ 0 := star_ne_zero.mpr hzF
  have hfac_pos : 0 < uS * ‖star conv.zF / (star conv.zF + star conv.zTf)‖ :=
    mul_pos huS (norm_pos_iff.mpr (div_ne_zero hzF_star_ne hzStar))
  constructor
  · intro h
    calc uS * ‖star conv.zF / (star conv.zF + star conv.zTf)‖ * ‖iC‖
        ≤ uS * ‖star conv.zF / (star conv.zF + star conv.zTf)‖ * conv.iCMax :=
          mul_le_mul_of_nonneg_left h (le_of_lt hfac_pos)
      _ = uS * conv.iCMax * ‖star conv.zF / (star conv.zF + star conv.zTf)‖ := by ring
  · intro h
    have h' : uS * ‖star conv.zF / (star conv.zF + star conv.zTf)‖ * ‖iC‖ ≤
        uS * ‖star conv.zF / (star conv.zF + star conv.zTf)‖ * conv.iCMax := by
      linarith
    exact le_of_mul_le_mul_left h' hfac_pos

/-- Derivation of the PWM voltage-limit circle from the station
circuit equations: for $U_s > 0$, $\underline{Z}_f \ne 0$, and non-degenerate $Y$--$\Delta$
denominator, the converter terminal voltage bound $\|\underline{U}_c\| \le U_{c_{\max}}$ is
equivalent to membership of $\underline{S}_g = U_s \underline{I}_g^*$ in the closed disk
bounded by `voltageLimitCircle conv uS`. -/
theorem voltage_limit_equiv_circuit (conv : VscConverter) (uS : ℝ)
    (uF uC iC iG : ℂ)
    (huS : 0 < uS) (huMax : 0 ≤ conv.uCMax)
    (hzF : conv.zF ≠ 0) (hD : yDeltaDenominator conv ≠ 0)
    (hOhmTf : uF - (uS : ℂ) = conv.zTf * iG)
    (hOhmC : uC - uF = conv.zC * iC)
    (hKclF : iC = uF / conv.zF + iG) :
    ‖uC‖ ≤ conv.uCMax ↔
      (voltageLimitCircle conv uS).memDisk ((uS : ℂ) * star iG) := by
  have hiG := yDelta_star_equivalence conv (uS : ℂ) uF uC iC iG hzF hD hOhmTf hOhmC hKclF
  have hs_diff : (uS : ℂ) * star iG - (voltageLimitCircle conv uS).center =
      (uS : ℂ) * star (seriesAdmittanceY2 conv) * star uC := by
    rw [voltageLimitCircle_center, voltageLimitCenter_def, hiG]
    simp only [star_sub, star_add, star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  have hr_nonneg : 0 ≤ (voltageLimitCircle conv uS).r := by
    rw [voltageLimitCircle_r, voltageLimitRadius_def]
    exact mul_nonneg (mul_nonneg (le_of_lt huS) huMax) (norm_nonneg _)
  rw [← normSq_eq_memDisk _ _ hr_nonneg, hs_diff]
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt huS),
    norm_star, norm_star, voltageLimitCircle_r, voltageLimitRadius_def]
  have hY2_ne : seriesAdmittanceY2 conv ≠ 0 := by
    rw [seriesAdmittanceY2_def]
    exact div_ne_zero hzF hD
  have hfac_pos : 0 < uS * ‖seriesAdmittanceY2 conv‖ :=
    mul_pos huS (norm_pos_iff.mpr hY2_ne)
  constructor
  · intro h
    calc uS * ‖seriesAdmittanceY2 conv‖ * ‖uC‖
        ≤ uS * ‖seriesAdmittanceY2 conv‖ * conv.uCMax :=
          mul_le_mul_of_nonneg_left h (le_of_lt hfac_pos)
      _ = uS * conv.uCMax * ‖seriesAdmittanceY2 conv‖ := by ring
  · intro h
    have h' : uS * ‖seriesAdmittanceY2 conv‖ * ‖uC‖ ≤
        uS * ‖seriesAdmittanceY2 conv‖ * conv.uCMax := by
      linarith
    exact le_of_mul_le_mul_left h' hfac_pos

/-- Modular multilevel converter (MMC) filterless specialization (Section III): when the
shunt filter is omitted ($\underline{Z}_f \to \infty$, modeled by zero filter admittance
$Y_f = 0$), the current-limit circle is centred at the origin $(0, 0)$ with radius
$U_s I_{c_{\max}}$, while the voltage-limit circle has centre $-U_s^2 / (\underline{Z}_c^* +
\underline{Z}_{tf}^*)$ and radius $U_s U_{c_{\max}} / \|\underline{Z}_c + \underline{Z}_{tf}\|$. -/
theorem mmc_filterless_specialization (uS iCMax uCMax : ℝ) (zC zTf : ℂ)
    (huS : 0 < uS) (hiMax : 0 ≤ iCMax) (huMax : 0 ≤ uCMax)
    (_hzSum : zC + zTf ≠ 0) :
    let ci : CapabilityCircle := ⟨0, 0, uS * iCMax⟩
    let s0v : ℂ := -((uS : ℂ) ^ 2) * (1 / (star zC + star zTf))
    let cv : CapabilityCircle := ⟨s0v.re, s0v.im, uS * uCMax / ‖zC + zTf‖⟩
    (∀ sG : ℂ, ci.memDisk sG ↔ ‖sG‖ ≤ uS * iCMax) ∧
    (∀ sG : ℂ, cv.memDisk sG ↔ ‖sG - s0v‖ ≤ uS * uCMax / ‖zC + zTf‖) := by
  intro ci s0v cv
  refine ⟨?_, ?_⟩
  · intro sG
    have h := normSq_eq_memDisk ci sG (mul_nonneg (le_of_lt huS) hiMax)
    have hc0 : ci.center = 0 := Complex.ext rfl rfl
    simpa [ci, hc0] using h.symm
  · intro sG
    have hr : 0 ≤ cv.r :=
      div_nonneg (mul_nonneg (le_of_lt huS) huMax) (norm_nonneg (zC + zTf))
    have h := normSq_eq_memDisk cv sG hr
    have hcv : cv.center = s0v := Complex.ext rfl rfl
    simpa [cv, hcv] using h.symm

/-- Lossless converter specialization (Section III): when all resistive components vanish
($R_c = R_f = R_{tf} = 0$, i.e. $\underline{Z}_c, \underline{Z}_f, \underline{Z}_{tf}$ are
purely imaginary), the active-power coordinates $P_0^{(i)}$ and $P_0^{(v)}$ of both
capability circle centres are identically zero. -/
theorem lossless_centers_zero_active_power (conv : VscConverter) (uS : ℝ)
    (hRc : conv.zC.re = 0) (hRf : conv.zF.re = 0) (hRtf : conv.zTf.re = 0) :
    (currentLimitCircle conv uS).p0 = 0 ∧
    (voltageLimitCircle conv uS).p0 = 0 := by
  have hzC : conv.zC = Complex.I * (conv.zC.im : ℂ) := by
    apply Complex.ext <;> simp [hRc]
  have hzF : conv.zF = Complex.I * (conv.zF.im : ℂ) := by
    apply Complex.ext <;> simp [hRf]
  have hzTf : conv.zTf = Complex.I * (conv.zTf.im : ℂ) := by
    apply Complex.ext <;> simp [hRtf]
  have huS2 : ((uS : ℂ) ^ 2).im = 0 := by
    simp [sq, Complex.mul_im]
  refine ⟨?_, ?_⟩
  · rw [currentLimitCircle_p0, currentLimitCenter_def, hzF, hzTf]
    set s : ℝ := -(conv.zF.im + conv.zTf.im)
    have h1 : star (Complex.I * (conv.zF.im : ℂ)) + star (Complex.I * (conv.zTf.im : ℂ)) =
        Complex.I * (s : ℂ) := by
      simp only [s, star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal,
        Complex.ofReal_neg, Complex.ofReal_add]
      ring
    have hinv : (1 : ℂ) / (Complex.I * (s : ℂ)) =
        Complex.I * (((-(s⁻¹) : ℝ) : ℂ)) := by
      by_cases hs : s = 0
      · simp [hs]
      · have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs
        have hIC : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
        field_simp [hsC, hIC]
        rw [Complex.I_sq]
        simp [Complex.ofReal_neg, mul_inv_cancel₀ hsC]
    rw [h1, hinv]
    simp [Complex.mul_re, Complex.I_re, Complex.I_im, huS2]
  · rw [voltageLimitCircle_p0, voltageLimitCenter_def, shuntAdmittanceY1_def,
      seriesAdmittanceY2_def, yDeltaDenominator_def, hzC, hzF, hzTf]
    set a := conv.zC.im
    set b := conv.zF.im
    set c := conv.zTf.im
    have hD : (Complex.I * (a : ℂ)) * (Complex.I * (b : ℂ)) +
        (Complex.I * (b : ℂ)) * (Complex.I * (c : ℂ)) +
        (Complex.I * (c : ℂ)) * (Complex.I * (a : ℂ)) =
        ((-(a * b + b * c + c * a) : ℝ) : ℂ) := by
      calc (Complex.I * (a : ℂ)) * (Complex.I * (b : ℂ)) +
            (Complex.I * (b : ℂ)) * (Complex.I * (c : ℂ)) +
            (Complex.I * (c : ℂ)) * (Complex.I * (a : ℂ))
          = Complex.I ^ 2 * (((a * b + b * c + c * a : ℝ) : ℂ)) := by
              simp only [Complex.ofReal_add, Complex.ofReal_mul]
              ring
        _ = ((-1 : ℝ) : ℂ) * (((a * b + b * c + c * a : ℝ) : ℂ)) := by
              rw [Complex.I_sq]
              norm_num
        _ = ((-(a * b + b * c + c * a) : ℝ) : ℂ) := by
              simp only [Complex.ofReal_neg, Complex.ofReal_one]
              ring
    rw [hD]
    set d : ℝ := -(a * b + b * c + c * a)
    have hstar : star ((Complex.I * (a : ℂ)) / (d : ℂ)) +
        star ((Complex.I * (b : ℂ)) / (d : ℂ)) =
        Complex.I * (((-(a + b) / d : ℝ) : ℂ)) := by
      simp only [star_div₀, star_mul, Complex.star_def, Complex.conj_I, Complex.conj_ofReal,
        Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_add]
      ring
    rw [hstar]
    simp [Complex.mul_re, Complex.I_re, Complex.I_im, huS2]

/-- Lossless, filterless voltage-margin dominance criterion (Section VI.B): when resistances
and shunt filter are neglected ($\underline{Z}_c = j X_c$, $\underline{Z}_{tf} = j X_{tf}$ with
$X_c + X_{tf} > 0$), if $U_{c_{\max}} - U_s > (X_c + X_{tf}) I_{c_{\max}}$ with $U_s > 0$ and
$I_{c_{\max}} > 0$, then every operating point inside the current-limit disk lies strictly
inside the voltage-limit disk, so the voltage limit never restricts capability. -/
theorem lossless_filterless_voltage_dominance
    (uS iCMax uCMax xC xTf : ℝ)
    (huS : 0 < uS) (_hiMax : 0 < iCMax) (hx : 0 < xC + xTf)
    (hmargin : uCMax - uS > (xC + xTf) * iCMax)
    (sG : ℂ)
    (hcurr : ‖sG‖ ≤ uS * iCMax) :
    let s0v : ℂ := ⟨0, -(uS ^ 2 / (xC + xTf))⟩
    ‖sG - s0v‖ < uS * uCMax / (xC + xTf) := by
  intro s0v
  have hs0v_norm : ‖s0v‖ = uS ^ 2 / (xC + xTf) := by
    rw [Complex.norm_def, Complex.normSq_apply]
    simp only [s0v, zero_mul, zero_add]
    have hnonneg : 0 ≤ uS ^ 2 / (xC + xTf) :=
      div_nonneg (sq_nonneg uS) (le_of_lt hx)
    rw [← sq, Real.sqrt_sq_eq_abs, abs_neg, abs_of_nonneg hnonneg]
  calc ‖sG - s0v‖
      ≤ ‖sG‖ + ‖s0v‖ := norm_sub_le sG s0v
    _ ≤ uS * iCMax + uS ^ 2 / (xC + xTf) := by linarith
    _ = uS * (uS + (xC + xTf) * iCMax) / (xC + xTf) := by field_simp [ne_of_gt hx]; ring
    _ < uS * uCMax / (xC + xTf) := by
        apply div_lt_div_of_pos_right _ hx
        exact mul_lt_mul_of_pos_left (by linarith) huS

/-- Benchmark VSC converter parameters from Table I of the paper (in p.u.):
$\underline{Z}_c = 0.0001 + j 0.1643$, $\underline{Z}_f = -j 11.27$,
$\underline{Z}_{tf} = 0.0015 + j 0.1121$, $I_{c_{\max}} = 1.0$, $U_{c_{\max}} = 1.2$. -/
def nordBaltBenchmarkConverter : VscConverter where
  zC := ⟨0.0001, 0.1643⟩
  zF := ⟨0, -11.27⟩
  zTf := ⟨0.0015, 0.1121⟩
  iCMax := 1.0
  uCMax := 1.2

@[simp] theorem nordBaltBenchmarkConverter_zC :
    nordBaltBenchmarkConverter.zC = ⟨0.0001, 0.1643⟩ := rfl

@[simp] theorem nordBaltBenchmarkConverter_zF :
    nordBaltBenchmarkConverter.zF = ⟨0, -11.27⟩ := rfl

@[simp] theorem nordBaltBenchmarkConverter_zTf :
    nordBaltBenchmarkConverter.zTf = ⟨0.0015, 0.1121⟩ := rfl

@[simp] theorem nordBaltBenchmarkConverter_iCMax :
    nordBaltBenchmarkConverter.iCMax = 1.0 := rfl

@[simp] theorem nordBaltBenchmarkConverter_uCMax :
    nordBaltBenchmarkConverter.uCMax = 1.2 := rfl

/-- Non-degeneracy check confirming that the Table I benchmark converter has non-zero
filter impedance, non-zero series branch $\underline{Z}_f + \underline{Z}_{tf}$, and
non-zero $Y$--$\Delta$ denominator. -/
theorem nordBaltBenchmarkConverter_nondegenerate :
    nordBaltBenchmarkConverter.zF ≠ 0 ∧
    nordBaltBenchmarkConverter.zF + nordBaltBenchmarkConverter.zTf ≠ 0 ∧
    yDeltaDenominator nordBaltBenchmarkConverter ≠ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have him := congrArg Complex.im h
    norm_num [nordBaltBenchmarkConverter] at him
  · intro h
    have him := congrArg Complex.im h
    norm_num [nordBaltBenchmarkConverter] at him
  · intro h
    have hre := congrArg Complex.re h
    norm_num [yDeltaDenominator_def, nordBaltBenchmarkConverter,
      Complex.mul_re, Complex.add_re] at hre

end

end Papers.arxiv_2607_13889
