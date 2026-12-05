module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hooman Fatoorehchi, Majid Roohi, Rasmus
   Kold, Matthias Ehrhardt, Andreas Basse-O'Connor, Sebastian Nis Bay Villadsen, Philip L.
   Fosbøl, "Graph-Convolutional Reinforcement Learning for Finite-Time Stabilization of a
   Chaotic Chua Circuit via Unified Flexible Terminal Sliding-Mode Control", arXiv:2610.35613
   (v1), https://arxiv.org/abs/2610.35613. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.DifferentialInclusion
public import PaperLib.Analysis.ODE.FilippovSignum
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import TauCeti.Dynamics.Flow.OfLipschitz

import PaperLib.Analysis.ODE.SqrtDissipation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Dynamics.Flow.Variational
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp

/-!
# Chua Circuit Dynamics, Input Saturation, and Finite-Time Lyapunov Stability

This module formalizes the physical and control-oriented mathematical foundations of the chaotic
Chua circuit in `paper.tex` (arXiv:2610.35613v1, Sections 2.1–3.1)
under standard Lean axioms:

1. **Chua's diode and operational-amplifier breakpoints**: three-segment piecewise-linear
   characteristic `chuaDiode`, oddness, segment evaluations, regional derivatives, global Lipschitz
   continuity, voltage-divider breakpoints `upperBreakpoint` and `lowerBreakpoint`, coincidence
   under matched resistor ratios, and nominal component evaluations.
2. **Physical and state-space Chua circuit dynamics**: `ChuaCircuit`, `nominalChuaCircuit`, derived
   coefficients `paramA`–`paramD`, vector field `chuaDrift`, equivalence between the physical
   circuit ODEs and state-space ODE, global Lipschitz flow `chuaFlow`, and coordinatewise bounds.
3. **Regional Jacobians, variational dynamics, and dimensionless Lyapunov rescaling**: linear
   regional operator `chuaJacobian`, Fréchet derivatives of `chuaDrift`, variational ODE along
   smooth orbit segments, and time rescaling $\Lambda_i = T_0 \lambda_i$ for `IsLyapunovExponent`.
4. **Actuator saturation and mismatch bounds**: `satSignal`, `satMismatch`, `max`–`min` form,
   `1`-Lipschitz continuity, additive decomposition, and active-saturation mismatch bound.
5. **Nonsmooth calculus and finite-time Lyapunov stability**: Stampacchia chain rule for `|z|`,
   fractional power subadditivity, and finite-time convergence to zero before
   `finiteTimeSettlingBound` in both absolutely continuous and pointwise `HasDerivAt` forms.

## Main declarations

- `Papers.arxiv_2610_35613.chuaDiode`, `Papers.arxiv_2610_35613.upperBreakpoint`,
  `Papers.arxiv_2610_35613.lowerBreakpoint`
- `Papers.arxiv_2610_35613.ChuaCircuit`, `Papers.arxiv_2610_35613.nominalChuaCircuit`,
  `Papers.arxiv_2610_35613.ChuaCircuit.chuaDrift`,
  `Papers.arxiv_2610_35613.ChuaCircuit.chuaFlow`,
  `Papers.arxiv_2610_35613.physical_chua_hasDerivAt_iff_state_space`,
  `Papers.arxiv_2610_35613.physical_chua_ode_iff_state_space`
- `Papers.arxiv_2610_35613.ChuaCircuit.chuaJacobian`,
  `Papers.arxiv_2610_35613.ChuaCircuit.hasDerivAt_fderiv_chuaFlow_apply`,
  `Papers.arxiv_2610_35613.IsLyapunovExponent`,
  `Papers.arxiv_2610_35613.isLyapunovExponent_rescale_iff`
- `Papers.arxiv_2610_35613.satSignal`, `Papers.arxiv_2610_35613.satMismatch`,
  `Papers.arxiv_2610_35613.abs_satMismatch_le`
- `Papers.arxiv_2610_35613.isAbsolutelyContinuousOn_abs`,
  `Papers.arxiv_2610_35613.ae_deriv_abs_eq_scalarSgn_mul`,
  `Papers.arxiv_2610_35613.rpow_sum_le_sum_rpow`,
  `Papers.arxiv_2610_35613.finiteTimeSettlingBound`,
  `Papers.arxiv_2610_35613.hittingTimeZero`,
  `Papers.arxiv_2610_35613.finite_time_zero_of_ac_deriv_le`,
  `Papers.arxiv_2610_35613.finite_time_zero_of_hasDerivAt_le`

## Source correspondence

- Section 2.1 (`\eqref{Chua_1}`, breakpoint equations, Table 1): `chuaDiode`, `upperBreakpoint`,
  `lowerBreakpoint`, `ChuaCircuit`, `nominalChuaCircuit`, `physical_chua_ode_iff_state_space`.
- Section 2.2 (variational equation, Lyapunov exponents, $\Lambda_i = T_0 \lambda_i$):
  `chuaJacobian`, `hasFDerivAt_chuaDrift_inner`, `hasFDerivAt_chuaDrift_outer`,
  `hasDerivAt_fderiv_chuaFlow_apply`, `IsLyapunovExponent`, `isLyapunovExponent_rescale_iff`.
- Section 3.1 (`\eqref{Chua_2}`–`\eqref{limit_sat}`, Assumption 1, Lemma 1):
  `paramA`–`paramD`, `chuaDrift`, `chuaCoordBound`, `abs_chuaDrift_apply_le_of_abs_le`,
  `satSignal`, `satMismatch`, `abs_satMismatch_le`, `finiteTimeSettlingBound`, `hittingTimeZero`,
  `finite_time_zero_of_ac_deriv_le`, `finite_time_zero_of_hasDerivAt_le`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Metric Set Topology
open scoped NNReal

namespace Papers.arxiv_2610_35613

/-! ## 1. Chua's Diode and Operational-Amplifier Breakpoints -/

/-- Three-segment piecewise-linear current-voltage characteristic of Chua's diode with outer slope
`m0`, inner slope `m1`, and breakpoint voltage `bp`. -/
noncomputable def chuaDiode (m0 m1 bp v : ℝ) : ℝ :=
  m0 * v + (1 / 2 : ℝ) * (m1 - m0) * (|v + bp| - |v - bp|)

/-- Definitional formula for `chuaDiode`. -/
theorem chuaDiode_def (m0 m1 bp v : ℝ) :
    chuaDiode m0 m1 bp v = m0 * v + (1 / 2 : ℝ) * (m1 - m0) * (|v + bp| - |v - bp|) := by rfl

/-- Chua's diode characteristic vanishes at zero voltage. -/
@[simp, grind =]
theorem chuaDiode_zero (m0 m1 bp : ℝ) : chuaDiode m0 m1 bp 0 = 0 := by simp [chuaDiode_def]

/-- Chua's diode characteristic is an odd function of the applied voltage `v`. -/
@[simp, grind =]
theorem chuaDiode_neg (m0 m1 bp v : ℝ) :
    chuaDiode m0 m1 bp (-v) = -chuaDiode m0 m1 bp v := by
  have h1 : |-v + bp| = |v - bp| := by rw [← abs_neg]; ring_nf
  have h2 : |-v - bp| = |v + bp| := by rw [← abs_neg]; ring_nf
  rw [chuaDiode_def, chuaDiode_def, h1, h2]; ring

/-- Lower outer affine branch of `chuaDiode` when `0 ≤ bp` and `v ≤ -bp`. -/
theorem chuaDiode_of_le_neg {m0 m1 bp v : ℝ} (hbp : 0 ≤ bp) (hv : v ≤ -bp) :
    chuaDiode m0 m1 bp v = m0 * v - (m1 - m0) * bp := by
  rw [chuaDiode_def, abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; ring

/-- Central linear branch of `chuaDiode` when `-bp ≤ v` and `v ≤ bp`. -/
theorem chuaDiode_of_mem_Icc {m0 m1 bp v : ℝ} (hv1 : -bp ≤ v) (hv2 : v ≤ bp) :
    chuaDiode m0 m1 bp v = m1 * v := by
  rw [chuaDiode_def, abs_of_nonneg (by linarith), abs_of_nonpos (by linarith)]; ring

/-- Central linear branch of `chuaDiode` under `|v| ≤ bp`. -/
theorem chuaDiode_of_abs_le {m0 m1 bp v : ℝ} (hv : |v| ≤ bp) :
    chuaDiode m0 m1 bp v = m1 * v :=
  chuaDiode_of_mem_Icc (abs_le.mp hv).1 (abs_le.mp hv).2

/-- Upper outer affine branch of `chuaDiode` when `0 ≤ bp` and `bp ≤ v`. -/
theorem chuaDiode_of_ge {m0 m1 bp v : ℝ} (hbp : 0 ≤ bp) (hv : bp ≤ v) :
    chuaDiode m0 m1 bp v = m0 * v + (m1 - m0) * bp := by
  rw [chuaDiode_def, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; ring

/-- Inside the open inner region `|v| < bp`, `chuaDiode m0 m1 bp` has derivative `m1`. -/
theorem hasDerivAt_chuaDiode_inner {m0 m1 bp v : ℝ} (hv : |v| < bp) :
    HasDerivAt (chuaDiode m0 m1 bp) m1 v := by
  have heq : chuaDiode m0 m1 bp =ᶠ[𝓝 v] fun w ↦ m1 * w :=
    eventually_of_mem (Ioo_mem_nhds (abs_lt.mp hv).1 (abs_lt.mp hv).2)
      fun _ hw ↦ chuaDiode_of_mem_Icc hw.1.le hw.2.le
  exact ((hasDerivAt_id v).const_mul m1 |>.congr_deriv (mul_one m1)).congr_of_eventuallyEq heq

/-- Inside the open outer region `bp < |v|` (`0 ≤ bp`), `chuaDiode m0 m1 bp` has derivative `m0`. -/
theorem hasDerivAt_chuaDiode_outer {m0 m1 bp v : ℝ} (hbp : 0 ≤ bp) (hv : bp < |v|) :
    HasDerivAt (chuaDiode m0 m1 bp) m0 v := by
  rcases lt_abs.mp hv with hv_pos | hv_neg
  · have heq : chuaDiode m0 m1 bp =ᶠ[𝓝 v] fun w ↦ m0 * w + (m1 - m0) * bp :=
      eventually_of_mem (Ioi_mem_nhds hv_pos) fun _ hw ↦ chuaDiode_of_ge hbp hw.le
    exact (((hasDerivAt_id v).const_mul m0).add_const _
      |>.congr_deriv (by ring)).congr_of_eventuallyEq heq
  · have heq : chuaDiode m0 m1 bp =ᶠ[𝓝 v] fun w ↦ m0 * w - (m1 - m0) * bp :=
      eventually_of_mem (Iio_mem_nhds (by linarith : v < -bp)) fun _ hw ↦
        chuaDiode_of_le_neg hbp hw.le
    exact (((hasDerivAt_id v).const_mul m0).sub_const _
      |>.congr_deriv (by ring)).congr_of_eventuallyEq heq

/-- Pointwise `deriv` evaluation for `chuaDiode` on `|v| < bp`. -/
theorem deriv_chuaDiode_inner {m0 m1 bp v : ℝ} (hv : |v| < bp) :
    deriv (chuaDiode m0 m1 bp) v = m1 := (hasDerivAt_chuaDiode_inner hv).deriv

/-- Pointwise `deriv` evaluation for `chuaDiode` on `bp < |v|` (`0 ≤ bp`). -/
theorem deriv_chuaDiode_outer {m0 m1 bp v : ℝ} (hbp : 0 ≤ bp) (hv : bp < |v|) :
    deriv (chuaDiode m0 m1 bp) v = m0 := (hasDerivAt_chuaDiode_outer hbp hv).deriv

/-- Helper: explicit scalar difference bound for `chuaDiode`. -/
private theorem abs_chuaDiode_sub_le (m0 m1 bp u v : ℝ) :
    |chuaDiode m0 m1 bp u - chuaDiode m0 m1 bp v| ≤ (|m0| + |m1 - m0|) * |u - v| := by
  have h1 : |(|u + bp| - |v + bp|)| ≤ |u - v| := by
    simpa [add_sub_add_right_eq_sub] using abs_abs_sub_abs_le_abs_sub (u + bp) (v + bp)
  have h2 : |(|u - bp| - |v - bp|)| ≤ |u - v| := by
    simpa [sub_sub_sub_cancel_right] using abs_abs_sub_abs_le_abs_sub (u - bp) (v - bp)
  have h3 : |(|u + bp| - |v + bp|) - (|u - bp| - |v - bp|)| ≤ 2 * |u - v| :=
    (abs_sub _ _).trans (by linarith)
  rw [chuaDiode_def, chuaDiode_def,
    show m0 * u + (1 / 2 : ℝ) * (m1 - m0) * (|u + bp| - |u - bp|) -
        (m0 * v + (1 / 2 : ℝ) * (m1 - m0) * (|v + bp| - |v - bp|)) =
      m0 * (u - v) + (1 / 2 : ℝ) * (m1 - m0) * ((|u + bp| - |v + bp|) - (|u - bp| - |v - bp|))
      by ring]
  calc _ ≤ |m0 * (u - v)| +
          |(1 / 2 : ℝ) * (m1 - m0) * ((|u + bp| - |v + bp|) - (|u - bp| - |v - bp|))| :=
        abs_add_le _ _
    _ = |m0| * |u - v| +
          (1 / 2 : ℝ) * |m1 - m0| * |(|u + bp| - |v + bp|) - (|u - bp| - |v - bp|)| := by
        rw [abs_mul, abs_mul, abs_mul, show |(1 / 2 : ℝ)| = 1 / 2 by norm_num]
    _ ≤ |m0| * |u - v| + (1 / 2 : ℝ) * |m1 - m0| * (2 * |u - v|) := by gcongr
    _ = (|m0| + |m1 - m0|) * |u - v| := by ring

/-- Global Lipschitz continuity of `chuaDiode m0 m1 bp` with constant `‖m0‖₊ + ‖m1 - m0‖₊`. -/
theorem lipschitzWith_chuaDiode (m0 m1 bp : ℝ) :
    LipschitzWith (‖m0‖₊ + ‖m1 - m0‖₊) (chuaDiode m0 m1 bp) :=
  LipschitzWith.of_dist_le_mul fun u v ↦ by
    simpa [Real.dist_eq, Real.norm_eq_abs] using abs_chuaDiode_sub_le m0 m1 bp u v

/-- Upper operational-amplifier voltage-divider breakpoint `r3 / (r2 + r3) * eSat`. -/
noncomputable def upperBreakpoint (r2 r3 eSat : ℝ) : ℝ := r3 / (r2 + r3) * eSat

/-- Definitional formula for `upperBreakpoint`. -/
theorem upperBreakpoint_def (r2 r3 eSat : ℝ) :
    upperBreakpoint r2 r3 eSat = r3 / (r2 + r3) * eSat := by rfl

/-- Lower operational-amplifier voltage-divider breakpoint `r6 / (r5 + r6) * eSat`. -/
noncomputable def lowerBreakpoint (r5 r6 eSat : ℝ) : ℝ := r6 / (r5 + r6) * eSat

/-- Definitional formula for `lowerBreakpoint`. -/
theorem lowerBreakpoint_def (r5 r6 eSat : ℝ) :
    lowerBreakpoint r5 r6 eSat = r6 / (r5 + r6) * eSat := by rfl

/-- `upperBreakpoint` vanishes at zero saturation voltage. -/
@[simp, grind =]
theorem upperBreakpoint_zero (r2 r3 : ℝ) : upperBreakpoint r2 r3 0 = 0 := by
  simp [upperBreakpoint_def]

/-- `lowerBreakpoint` vanishes at zero saturation voltage. -/
@[simp, grind =]
theorem lowerBreakpoint_zero (r5 r6 : ℝ) : lowerBreakpoint r5 r6 0 = 0 := by
  simp [lowerBreakpoint_def]

/-- Coincidence of upper and lower op-amp breakpoints when `r2 = r5` and `r3 = r6`. -/
theorem upperBreakpoint_eq_lowerBreakpoint {r2 r3 r5 r6 eSat : ℝ}
    (h25 : r2 = r5) (h36 : r3 = r6) :
    upperBreakpoint r2 r3 eSat = lowerBreakpoint r5 r6 eSat := by
  rw [upperBreakpoint_def, lowerBreakpoint_def, h25, h36]

/-- Nominal first operational-amplifier breakpoint (`220 Ω` and `2200 Ω`). -/
@[simp, grind =]
theorem upperBreakpoint_nominal (eSat : ℝ) :
    upperBreakpoint 220 2200 eSat = (10 / 11 : ℝ) * eSat := by
  rw [upperBreakpoint_def]; norm_num

/-- Nominal second operational-amplifier breakpoint (`22000 Ω` and `3300 Ω`). -/
@[simp, grind =]
theorem lowerBreakpoint_nominal (eSat : ℝ) :
    lowerBreakpoint 22000 3300 eSat = (3 / 23 : ℝ) * eSat := by
  rw [lowerBreakpoint_def]; norm_num

/-! ## 2. Physical and State-Space Chua Circuit Dynamics -/

/-- Physical parameters of a Chua circuit with positive capacitances, inductance, variable
resistance, and Chua-diode breakpoint voltage. -/
@[ext]
structure ChuaCircuit where
  /-- First capacitance $C_1$ (in farads). -/
  cap1 : ℝ
  /-- Second capacitance $C_2$ (in farads). -/
  cap2 : ℝ
  /-- Inductance $L$ (in henries). -/
  inductance : ℝ
  /-- Variable resistance $R_P$ (in ohms). -/
  resistance : ℝ
  /-- Outer Chua-diode conductance slope $m_0$ (in siemens). -/
  slopeOuter : ℝ
  /-- Inner Chua-diode conductance slope $m_1$ (in siemens). -/
  slopeInner : ℝ
  /-- Chua-diode breakpoint voltage $B_P$ (in volts). -/
  breakpoint : ℝ
  /-- Strict positivity of $C_1$. -/
  cap1_pos : 0 < cap1
  /-- Strict positivity of $C_2$. -/
  cap2_pos : 0 < cap2
  /-- Strict positivity of $L$. -/
  inductance_pos : 0 < inductance
  /-- Strict positivity of $R_P$. -/
  resistance_pos : 0 < resistance
  /-- Strict positivity of $B_P$. -/
  breakpoint_pos : 0 < breakpoint

/-- Nominal experimental Chua circuit parameters in SI units at $R_P = 1800\,\Omega$
($C_1, C_2, L, R_P$ matching the nominal circuit setup, with standard 3-region Chua-diode values
$m_0 = -5 \times 10^{-4}\,\mathrm{S}$, $m_1 = -8 \times 10^{-4}\,\mathrm{S}$,
$B_P = 1\,\mathrm{V}$).
-/
def nominalChuaCircuit : ChuaCircuit where
  cap1 := 10e-9
  cap2 := 100e-9
  inductance := 20e-3
  resistance := 1800
  slopeOuter := -5e-4
  slopeInner := -8e-4
  breakpoint := 1
  cap1_pos := by norm_num
  cap2_pos := by norm_num
  inductance_pos := by norm_num
  resistance_pos := by norm_num
  breakpoint_pos := by norm_num

/-- Definitional characterization of `nominalChuaCircuit`. -/
theorem nominalChuaCircuit_def :
    nominalChuaCircuit =
      { cap1 := 10e-9, cap2 := 100e-9, inductance := 20e-3, resistance := 1800,
        slopeOuter := -5e-4, slopeInner := -8e-4, breakpoint := 1,
        cap1_pos := by norm_num, cap2_pos := by norm_num, inductance_pos := by norm_num,
        resistance_pos := by norm_num, breakpoint_pos := by norm_num } := by rfl

/-- First capacitance of `nominalChuaCircuit`. -/
@[simp, grind =]
theorem nominalChuaCircuit_cap1 : nominalChuaCircuit.cap1 = 10e-9 := by rfl

/-- Second capacitance of `nominalChuaCircuit`. -/
@[simp, grind =]
theorem nominalChuaCircuit_cap2 : nominalChuaCircuit.cap2 = 100e-9 := by rfl

/-- Inductance of `nominalChuaCircuit`. -/
@[simp, grind =]
theorem nominalChuaCircuit_inductance : nominalChuaCircuit.inductance = 20e-3 := by rfl

/-- Operating resistance of `nominalChuaCircuit`. -/
@[simp, grind =]
theorem nominalChuaCircuit_resistance : nominalChuaCircuit.resistance = 1800 := by rfl

/-- Outer diode slope of `nominalChuaCircuit`. -/
@[simp, grind =]
theorem nominalChuaCircuit_slopeOuter : nominalChuaCircuit.slopeOuter = -5e-4 := by rfl

/-- Inner diode slope of `nominalChuaCircuit`. -/
@[simp, grind =]
theorem nominalChuaCircuit_slopeInner : nominalChuaCircuit.slopeInner = -8e-4 := by rfl

/-- Breakpoint voltage of `nominalChuaCircuit`. -/
@[simp, grind =]
theorem nominalChuaCircuit_breakpoint : nominalChuaCircuit.breakpoint = 1 := by rfl

namespace ChuaCircuit

/-- First state-space rate parameter $a = 1 / (R_P C_1)$. -/
noncomputable def paramA (c : ChuaCircuit) : ℝ := 1 / (c.resistance * c.cap1)

/-- Definitional formula for `paramA`. -/
theorem paramA_def (c : ChuaCircuit) : c.paramA = 1 / (c.resistance * c.cap1) := by rfl

/-- Second state-space rate parameter $b = 1 / (R_P C_2)$. -/
noncomputable def paramB (c : ChuaCircuit) : ℝ := 1 / (c.resistance * c.cap2)

/-- Definitional formula for `paramB`. -/
theorem paramB_def (c : ChuaCircuit) : c.paramB = 1 / (c.resistance * c.cap2) := by rfl

/-- Third state-space coupling parameter $c = 1 / C_2$. -/
noncomputable def paramC (c : ChuaCircuit) : ℝ := 1 / c.cap2

/-- Definitional formula for `paramC`. -/
theorem paramC_def (c : ChuaCircuit) : c.paramC = 1 / c.cap2 := by rfl

/-- Fourth state-space inductive parameter $d = 1 / L$. -/
noncomputable def paramD (c : ChuaCircuit) : ℝ := 1 / c.inductance

/-- Definitional formula for `paramD`. -/
theorem paramD_def (c : ChuaCircuit) : c.paramD = 1 / c.inductance := by rfl

/-- Strict positivity of `paramA`. -/
@[simp]
theorem paramA_pos (c : ChuaCircuit) : 0 < c.paramA :=
  one_div_pos.mpr (mul_pos c.resistance_pos c.cap1_pos)

/-- Strict positivity of `paramB`. -/
@[simp]
theorem paramB_pos (c : ChuaCircuit) : 0 < c.paramB :=
  one_div_pos.mpr (mul_pos c.resistance_pos c.cap2_pos)

/-- Strict positivity of `paramC`. -/
@[simp]
theorem paramC_pos (c : ChuaCircuit) : 0 < c.paramC := one_div_pos.mpr c.cap2_pos

/-- Strict positivity of `paramD`. -/
@[simp]
theorem paramD_pos (c : ChuaCircuit) : 0 < c.paramD := one_div_pos.mpr c.inductance_pos

/-- Product identity `c.resistance * c.cap1 * c.paramA = 1`. -/
@[simp, grind =]
theorem resistance_mul_cap1_mul_paramA (c : ChuaCircuit) :
    c.resistance * c.cap1 * c.paramA = 1 :=
  mul_one_div_cancel (mul_pos c.resistance_pos c.cap1_pos).ne'

/-- Product identity `c.resistance * c.cap2 * c.paramB = 1`. -/
@[simp, grind =]
theorem resistance_mul_cap2_mul_paramB (c : ChuaCircuit) :
    c.resistance * c.cap2 * c.paramB = 1 :=
  mul_one_div_cancel (mul_pos c.resistance_pos c.cap2_pos).ne'

/-- Product identity `c.cap2 * c.paramC = 1`. -/
@[simp, grind =]
theorem cap2_mul_paramC (c : ChuaCircuit) : c.cap2 * c.paramC = 1 :=
  mul_one_div_cancel c.cap2_pos.ne'

/-- Product identity `c.inductance * c.paramD = 1`. -/
@[simp, grind =]
theorem inductance_mul_paramD (c : ChuaCircuit) : c.inductance * c.paramD = 1 :=
  mul_one_div_cancel c.inductance_pos.ne'

/-- Autonomous drift vector field of the Chua circuit on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def chuaDrift (c : ChuaCircuit) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2
    ![c.paramA * (x 1 - x 0) -
        (1 / c.cap1) * chuaDiode c.slopeOuter c.slopeInner c.breakpoint (x 0),
      c.paramB * (x 0 - x 1) + c.paramC * x 2,
      -c.paramD * x 1]

/-- Definitional formula for `chuaDrift`. -/
theorem chuaDrift_def (c : ChuaCircuit) (x : EuclideanSpace ℝ (Fin 3)) :
    c.chuaDrift x =
      WithLp.toLp 2
        ![c.paramA * (x 1 - x 0) -
            (1 / c.cap1) * chuaDiode c.slopeOuter c.slopeInner c.breakpoint (x 0),
          c.paramB * (x 0 - x 1) + c.paramC * x 2,
          -c.paramD * x 1] := by rfl

/-- First coordinate of `chuaDrift`. -/
@[simp, grind =]
theorem chuaDrift_apply_zero (c : ChuaCircuit) (x : EuclideanSpace ℝ (Fin 3)) :
    c.chuaDrift x 0 =
      c.paramA * (x 1 - x 0) -
        (1 / c.cap1) * chuaDiode c.slopeOuter c.slopeInner c.breakpoint (x 0) := by rfl

/-- Second coordinate of `chuaDrift`. -/
@[simp, grind =]
theorem chuaDrift_apply_one (c : ChuaCircuit) (x : EuclideanSpace ℝ (Fin 3)) :
    c.chuaDrift x 1 = c.paramB * (x 0 - x 1) + c.paramC * x 2 := by rfl

/-- Third coordinate of `chuaDrift`. -/
@[simp, grind =]
theorem chuaDrift_apply_two (c : ChuaCircuit) (x : EuclideanSpace ℝ (Fin 3)) :
    c.chuaDrift x 2 = -c.paramD * x 1 := by rfl

/-- The origin is an equilibrium point of `chuaDrift`. -/
@[simp, grind =]
theorem chuaDrift_zero (c : ChuaCircuit) : c.chuaDrift 0 = 0 := by
  ext i; fin_cases i <;> simp

/-- Explicit global Lipschitz constant for `chuaDrift` on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def chuaDriftLipConst (c : ChuaCircuit) : ℝ≥0 :=
  2 * ‖c.paramA‖₊ +
    ‖1 / c.cap1‖₊ * (‖c.slopeOuter‖₊ + ‖c.slopeInner - c.slopeOuter‖₊) +
    2 * ‖c.paramB‖₊ + ‖c.paramC‖₊ + ‖c.paramD‖₊

/-- Definitional formula for `chuaDriftLipConst`. -/
theorem chuaDriftLipConst_def (c : ChuaCircuit) :
    c.chuaDriftLipConst =
      2 * ‖c.paramA‖₊ +
        ‖1 / c.cap1‖₊ * (‖c.slopeOuter‖₊ + ‖c.slopeInner - c.slopeOuter‖₊) +
        2 * ‖c.paramB‖₊ + ‖c.paramC‖₊ + ‖c.paramD‖₊ := by rfl

/-- Real coercion of `chuaDriftLipConst`. -/
@[simp, grind =]
theorem coe_chuaDriftLipConst (c : ChuaCircuit) :
    (c.chuaDriftLipConst : ℝ) =
      2 * |c.paramA| +
        (1 / c.cap1) * (|c.slopeOuter| + |c.slopeInner - c.slopeOuter|) +
        2 * |c.paramB| + |c.paramC| + |c.paramD| := by
  simp [chuaDriftLipConst_def, Real.norm_eq_abs, abs_of_pos c.cap1_pos]

/-- Helper: Euclidean norm on `Fin 3` is bounded by the sum of coordinate magnitudes. -/
private theorem norm_fin3_le_sum_abs (w : EuclideanSpace ℝ (Fin 3)) :
    ‖w‖ ≤ |w 0| + |w 1| + |w 2| := by
  have hnn : 0 ≤ |w 0| + |w 1| + |w 2| := by positivity
  rw [← Real.sqrt_sq hnn, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  rw [Fin.sum_univ_three]
  simp only [Real.norm_eq_abs]
  nlinarith [abs_nonneg (w 0), abs_nonneg (w 1), abs_nonneg (w 2)]

/-- Global Lipschitz continuity of `chuaDrift` on `EuclideanSpace ℝ (Fin 3)`. -/
theorem lipschitzWith_chuaDrift (c : ChuaCircuit) :
    LipschitzWith c.chuaDriftLipConst c.chuaDrift := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, c.coe_chuaDriftLipConst]
  have hc0 : |x 0 - y 0| ≤ ‖x - y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 0
  have hc1 : |x 1 - y 1| ≤ ‖x - y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 1
  have hc2 : |x 2 - y 2| ≤ ‖x - y‖ := by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) 2
  have hdiode : |chuaDiode c.slopeOuter c.slopeInner c.breakpoint (x 0) -
      chuaDiode c.slopeOuter c.slopeInner c.breakpoint (y 0)| ≤
      (|c.slopeOuter| + |c.slopeInner - c.slopeOuter|) * ‖x - y‖ :=
    (abs_chuaDiode_sub_le _ _ _ (x 0) (y 0)).trans
      (mul_le_mul_of_nonneg_left hc0 (by positivity))
  have hc1_nn : 0 ≤ 1 / c.cap1 := (one_div_pos.mpr c.cap1_pos).le
  have hd0 : |(c.chuaDrift x - c.chuaDrift y) 0| ≤
      (2 * |c.paramA| + (1 / c.cap1) * (|c.slopeOuter| + |c.slopeInner - c.slopeOuter|)) *
        ‖x - y‖ := by
    simp only [PiLp.sub_apply, chuaDrift_apply_zero]
    rw [show c.paramA * (x 1 - x 0) -
          (1 / c.cap1) * chuaDiode c.slopeOuter c.slopeInner c.breakpoint (x 0) -
          (c.paramA * (y 1 - y 0) -
            (1 / c.cap1) * chuaDiode c.slopeOuter c.slopeInner c.breakpoint (y 0)) =
        c.paramA * ((x 1 - y 1) - (x 0 - y 0)) -
          (1 / c.cap1) * (chuaDiode c.slopeOuter c.slopeInner c.breakpoint (x 0) -
            chuaDiode c.slopeOuter c.slopeInner c.breakpoint (y 0)) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg hc1_nn]
    have hxy01 : |(x 1 - y 1) - (x 0 - y 0)| ≤ 2 * ‖x - y‖ := (abs_sub _ _).trans (by linarith)
    nlinarith [abs_nonneg c.paramA]
  have hd1 : |(c.chuaDrift x - c.chuaDrift y) 1| ≤ (2 * |c.paramB| + |c.paramC|) * ‖x - y‖ := by
    simp only [PiLp.sub_apply, chuaDrift_apply_one]
    rw [show c.paramB * (x 0 - x 1) + c.paramC * x 2 - (c.paramB * (y 0 - y 1) + c.paramC * y 2) =
        c.paramB * ((x 0 - y 0) - (x 1 - y 1)) + c.paramC * (x 2 - y 2) by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have hxy01 : |(x 0 - y 0) - (x 1 - y 1)| ≤ 2 * ‖x - y‖ := (abs_sub _ _).trans (by linarith)
    nlinarith [abs_nonneg c.paramB, abs_nonneg c.paramC]
  have hd2 : |(c.chuaDrift x - c.chuaDrift y) 2| ≤ |c.paramD| * ‖x - y‖ := by
    simp only [PiLp.sub_apply, chuaDrift_apply_two]
    rw [show -c.paramD * x 1 - -c.paramD * y 1 = -c.paramD * (x 1 - y 1) by ring, abs_mul, abs_neg]
    exact mul_le_mul_of_nonneg_left hc1 (abs_nonneg _)
  linarith [norm_fin3_le_sum_abs (c.chuaDrift x - c.chuaDrift y)]

/-- Global autonomous flow on `EuclideanSpace ℝ (Fin 3)` generated by `chuaDrift`. -/
noncomputable def chuaFlow (c : ChuaCircuit) : Flow ℝ (EuclideanSpace ℝ (Fin 3)) :=
  TauCeti.flowOfLipschitz c.chuaDrift c.lipschitzWith_chuaDrift

/-- Definitional characterization of `chuaFlow`. -/
theorem chuaFlow_def (c : ChuaCircuit) :
    c.chuaFlow = TauCeti.flowOfLipschitz c.chuaDrift c.lipschitzWith_chuaDrift := by rfl

/-- Every orbit of `chuaFlow` solves the autonomous Chua ODE. -/
theorem hasDerivAt_chuaFlow (c : ChuaCircuit) (x : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    HasDerivAt (fun s ↦ c.chuaFlow s x) (c.chuaDrift (c.chuaFlow t x)) t :=
  TauCeti.hasDerivAt_flowOfLipschitz c.lipschitzWith_chuaDrift x t

/-- The origin is fixed for all time by `chuaFlow`. -/
@[simp, grind =]
theorem chuaFlow_zero_right (c : ChuaCircuit) (t : ℝ) : c.chuaFlow t 0 = 0 :=
  (TauCeti.forall_flowOfLipschitz_eq_self_iff c.lipschitzWith_chuaDrift 0).mpr c.chuaDrift_zero t

/-- Explicit coordinatewise bound on `|c.chuaDrift x i|` over `{x | ∀ j, |x j| ≤ R}`. -/
noncomputable def chuaCoordBound (c : ChuaCircuit) (R : ℝ) : Fin 3 → ℝ :=
  ![(2 * c.paramA + (1 / c.cap1) * (|c.slopeOuter| + |c.slopeInner - c.slopeOuter|)) * R,
    (2 * c.paramB + c.paramC) * R,
    c.paramD * R]

/-- Definitional formula for `chuaCoordBound`. -/
theorem chuaCoordBound_def (c : ChuaCircuit) (R : ℝ) :
    c.chuaCoordBound R =
      ![(2 * c.paramA + (1 / c.cap1) * (|c.slopeOuter| + |c.slopeInner - c.slopeOuter|)) * R,
        (2 * c.paramB + c.paramC) * R,
        c.paramD * R] := by rfl

/-- First coordinate of `chuaCoordBound`. -/
@[simp, grind =]
theorem chuaCoordBound_zero (c : ChuaCircuit) (R : ℝ) :
    c.chuaCoordBound R 0 =
      (2 * c.paramA + (1 / c.cap1) * (|c.slopeOuter| + |c.slopeInner - c.slopeOuter|)) * R := by rfl

/-- Second coordinate of `chuaCoordBound`. -/
@[simp, grind =]
theorem chuaCoordBound_one (c : ChuaCircuit) (R : ℝ) :
    c.chuaCoordBound R 1 = (2 * c.paramB + c.paramC) * R := by rfl

/-- Third coordinate of `chuaCoordBound`. -/
@[simp, grind =]
theorem chuaCoordBound_two (c : ChuaCircuit) (R : ℝ) :
    c.chuaCoordBound R 2 = c.paramD * R := by rfl

/-- Strict positivity of `chuaCoordBound c R i` for every positive box radius `R > 0`. -/
theorem chuaCoordBound_pos (c : ChuaCircuit) {R : ℝ} (hR : 0 < R) (i : Fin 3) :
    0 < c.chuaCoordBound R i := by
  have hc1 : 0 < 1 / c.cap1 := one_div_pos.mpr c.cap1_pos
  fin_cases i
  · rw [Fin.zero_eta, chuaCoordBound_zero]
    exact mul_pos (add_pos_of_pos_of_nonneg (by positivity [c.paramA_pos])
      (mul_nonneg hc1.le (by positivity))) hR
  · rw [Fin.mk_one, chuaCoordBound_one]
    exact mul_pos (by positivity [c.paramB_pos, c.paramC_pos]) hR
  · change 0 < c.chuaCoordBound R 2
    rw [chuaCoordBound_two]
    exact mul_pos c.paramD_pos hR

/-- Coordinatewise bound on `chuaDrift` over any bounded box `{x | ∀ j, |x j| ≤ R}`. -/
theorem abs_chuaDrift_apply_le_of_abs_le (c : ChuaCircuit) {x : EuclideanSpace ℝ (Fin 3)} {R : ℝ}
    (hx : ∀ j : Fin 3, |x j| ≤ R) (i : Fin 3) :
    |c.chuaDrift x i| ≤ c.chuaCoordBound R i := by
  have hc1_nn : 0 ≤ 1 / c.cap1 := (one_div_pos.mpr c.cap1_pos).le
  fin_cases i
  · rw [Fin.zero_eta, chuaDrift_apply_zero, chuaCoordBound_zero]
    have hdiode : |chuaDiode c.slopeOuter c.slopeInner c.breakpoint (x 0)| ≤
        (|c.slopeOuter| + |c.slopeInner - c.slopeOuter|) * R := by
      have h0 := abs_chuaDiode_sub_le c.slopeOuter c.slopeInner c.breakpoint (x 0) 0
      rw [chuaDiode_zero, sub_zero, sub_zero] at h0
      exact h0.trans (mul_le_mul_of_nonneg_left (hx 0) (by positivity))
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos c.paramA_pos, abs_of_nonneg hc1_nn]
    have h10 : |x 1 - x 0| ≤ 2 * R := (abs_sub _ _).trans (by linarith [hx 0, hx 1])
    nlinarith [c.paramA_pos]
  · rw [Fin.mk_one, chuaDrift_apply_one, chuaCoordBound_one]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_pos c.paramB_pos, abs_of_pos c.paramC_pos]
    have h01 : |x 0 - x 1| ≤ 2 * R := (abs_sub _ _).trans (by linarith [hx 0, hx 1])
    nlinarith [c.paramB_pos, c.paramC_pos, hx 2]
  · change |c.chuaDrift x 2| ≤ c.chuaCoordBound R 2
    rw [chuaDrift_apply_two, chuaCoordBound_two, neg_mul, abs_neg, abs_mul, abs_of_pos c.paramD_pos]
    exact mul_le_mul_of_nonneg_left (hx 1) c.paramD_pos.le

end ChuaCircuit

/-- Helper: coordinatewise `HasDerivAt` for a 3-vector in `EuclideanSpace ℝ (Fin 3)`. -/
private theorem hasDerivAt_toLp_fin3 {f0 f1 f2 : ℝ → ℝ} {d0 d1 d2 t : ℝ}
    (h0 : HasDerivAt f0 d0 t) (h1 : HasDerivAt f1 d1 t) (h2 : HasDerivAt f2 d2 t) :
    HasDerivAt (fun s ↦ WithLp.toLp 2 ![f0 s, f1 s, f2 s])
      (WithLp.toLp 2 ![d0, d1, d2]) t := by
  have hpi : HasDerivAt (fun s ↦ ![f0 s, f1 s, f2 s]) ![d0, d1, d2] t := by
    rw [hasDerivAt_pi]
    intro i; fin_cases i <;> simpa
  exact ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt
    t hpi)

/-- `HasDerivAt` equivalence between the physical capacitor-inductor Chua circuit equations and the
state-space ODE on `EuclideanSpace ℝ (Fin 3)`. -/
theorem physical_chua_hasDerivAt_iff_state_space (c : ChuaCircuit)
    {vC1 vC2 iL : ℝ → ℝ} {dv1 dv2 diL t : ℝ}
    (hv1 : HasDerivAt vC1 dv1 t) (hv2 : HasDerivAt vC2 dv2 t) (hiL : HasDerivAt iL diL t) :
    (c.cap1 * dv1 =
        (1 / c.resistance) * (vC2 t - vC1 t) -
          chuaDiode c.slopeOuter c.slopeInner c.breakpoint (vC1 t) ∧
      c.cap2 * dv2 = (1 / c.resistance) * (vC1 t - vC2 t) + iL t ∧
      c.inductance * diL = -vC2 t) ↔
      HasDerivAt (fun s ↦ WithLp.toLp 2 ![vC1 s, vC2 s, iL s])
        (c.chuaDrift (WithLp.toLp 2 ![vC1 t, vC2 t, iL t])) t := by
  have hx_deriv := hasDerivAt_toLp_fin3 hv1 hv2 hiL
  have hc1 : c.cap1 ≠ 0 := c.cap1_pos.ne'
  have hc2 : c.cap2 ≠ 0 := c.cap2_pos.ne'
  have hL : c.inductance ≠ 0 := c.inductance_pos.ne'
  have hR : c.resistance ≠ 0 := c.resistance_pos.ne'
  constructor
  · rintro ⟨e1, e2, e3⟩
    refine hx_deriv.congr_deriv ?_
    ext i; fin_cases i
    · simp [ChuaCircuit.paramA_def]
      field_simp [hc1, hR] at e1 ⊢; linarith
    · simp [ChuaCircuit.paramB_def, ChuaCircuit.paramC_def]
      field_simp [hc2, hR] at e2 ⊢; linarith
    · simp [ChuaCircuit.paramD_def]
      field_simp [hL] at e3 ⊢; linarith
  · intro hstate
    have heq := hx_deriv.unique hstate
    refine ⟨?_, ?_, ?_⟩
    · have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) heq
      change dv1 = c.paramA * (vC2 t - vC1 t) -
        (1 / c.cap1) * chuaDiode c.slopeOuter c.slopeInner c.breakpoint (vC1 t) at h0
      rw [h0, ChuaCircuit.paramA_def]; field_simp [hc1, hR]
    · have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) heq
      change dv2 = c.paramB * (vC1 t - vC2 t) + c.paramC * iL t at h1
      rw [h1, ChuaCircuit.paramB_def, ChuaCircuit.paramC_def]; field_simp [hc2, hR]
    · have h2 := congr_arg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 2) heq
      change diL = -c.paramD * vC2 t at h2
      rw [h2, ChuaCircuit.paramD_def]; field_simp [hL]

/-- Equivalence between the physical circuit differential equations in `deriv` form and the
state-space ODE `deriv x t = c.chuaDrift (x t)` for differentiable state signals. -/
theorem physical_chua_ode_iff_state_space (c : ChuaCircuit)
    {vC1 vC2 iL : ℝ → ℝ} {t : ℝ}
    (hv1 : DifferentiableAt ℝ vC1 t) (hv2 : DifferentiableAt ℝ vC2 t)
    (hiL : DifferentiableAt ℝ iL t) :
    (c.cap1 * deriv vC1 t =
        (1 / c.resistance) * (vC2 t - vC1 t) -
          chuaDiode c.slopeOuter c.slopeInner c.breakpoint (vC1 t) ∧
      c.cap2 * deriv vC2 t = (1 / c.resistance) * (vC1 t - vC2 t) + iL t ∧
      c.inductance * deriv iL t = -vC2 t) ↔
      deriv (fun s ↦ WithLp.toLp 2 ![vC1 s, vC2 s, iL s]) t =
        c.chuaDrift (WithLp.toLp 2 ![vC1 t, vC2 t, iL t]) := by
  rw [physical_chua_hasDerivAt_iff_state_space c hv1.hasDerivAt hv2.hasDerivAt hiL.hasDerivAt]
  have hx_diff := (hasDerivAt_toLp_fin3 hv1.hasDerivAt hv2.hasDerivAt hiL.hasDerivAt)
    |>.differentiableAt
  exact ⟨HasDerivAt.deriv, fun h ↦ h ▸ hx_diff.hasDerivAt⟩

/-! ## 3. Regional Jacobian, Variational Equation, and Dimensionless Lyapunov Exponents -/

namespace ChuaCircuit

/-- Regional Jacobian operator of `chuaDrift` on `EuclideanSpace ℝ (Fin 3)` associated with a fixed
diode conductance slope `slope`. -/
noncomputable def chuaJacobian (c : ChuaCircuit) (slope : ℝ) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v ↦ WithLp.toLp 2
        ![c.paramA * (v 1 - v 0) - (1 / c.cap1) * (slope * v 0),
          c.paramB * (v 0 - v 1) + c.paramC * v 2,
          -c.paramD * v 1]
      map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp <;> ring }

/-- Definitional characterization of `chuaJacobian`. -/
theorem chuaJacobian_def (c : ChuaCircuit) (slope : ℝ) :
    c.chuaJacobian slope =
      LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ WithLp.toLp 2
            ![c.paramA * (v 1 - v 0) - (1 / c.cap1) * (slope * v 0),
              c.paramB * (v 0 - v 1) + c.paramC * v 2,
              -c.paramD * v 1]
          map_add' := fun u v ↦ by ext i; fin_cases i <;> simp <;> ring
          map_smul' := fun r v ↦ by ext i; fin_cases i <;> simp <;> ring } := by rfl

/-- First coordinate of `chuaJacobian`. -/
@[simp, grind =]
theorem chuaJacobian_apply_zero (c : ChuaCircuit) (slope : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    c.chuaJacobian slope v 0 = c.paramA * (v 1 - v 0) - (1 / c.cap1) * (slope * v 0) := by rfl

/-- Second coordinate of `chuaJacobian`. -/
@[simp, grind =]
theorem chuaJacobian_apply_one (c : ChuaCircuit) (slope : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    c.chuaJacobian slope v 1 = c.paramB * (v 0 - v 1) + c.paramC * v 2 := by rfl

/-- Third coordinate of `chuaJacobian`. -/
@[simp, grind =]
theorem chuaJacobian_apply_two (c : ChuaCircuit) (slope : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    c.chuaJacobian slope v 2 = -c.paramD * v 1 := by rfl

/-- Fréchet derivative of `chuaDrift` in the open inner region `|x 0| < c.breakpoint`. -/
theorem hasFDerivAt_chuaDrift_inner (c : ChuaCircuit) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : |x 0| < c.breakpoint) :
    HasFDerivAt c.chuaDrift (c.chuaJacobian c.slopeInner) x := by
  have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 3) | |y 0| < c.breakpoint} :=
    isOpen_lt (continuous_abs.comp (EuclideanSpace.proj 0).continuous) continuous_const
  have heq : c.chuaDrift =ᶠ[𝓝 x] fun y ↦ c.chuaJacobian c.slopeInner y := by
    filter_upwards [hopen.mem_nhds hx] with y hy
    ext i; fin_cases i <;> simp [chuaDiode_of_abs_le (le_of_lt hy)]
  exact (c.chuaJacobian c.slopeInner).hasFDerivAt.congr_of_eventuallyEq heq

/-- Fréchet derivative of `chuaDrift` in the open outer region `c.breakpoint < |x 0|`. -/
theorem hasFDerivAt_chuaDrift_outer (c : ChuaCircuit) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : c.breakpoint < |x 0|) :
    HasFDerivAt c.chuaDrift (c.chuaJacobian c.slopeOuter) x := by
  rcases lt_abs.mp hx with hx_pos | hx_neg
  · have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 3) | c.breakpoint < y 0} :=
      isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous
    let b : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 ![-(1 / c.cap1) * ((c.slopeInner - c.slopeOuter) * c.breakpoint), 0, 0]
    have heq : c.chuaDrift =ᶠ[𝓝 x] fun y ↦ c.chuaJacobian c.slopeOuter y + b := by
      filter_upwards [hopen.mem_nhds hx_pos] with y (hy : c.breakpoint < y 0)
      ext i; fin_cases i
      · simp [b, chuaDiode_of_ge c.breakpoint_pos.le hy.le]; ring
      · simp [b]
      · simp [b]
    exact ((c.chuaJacobian c.slopeOuter).hasFDerivAt.add_const b).congr_of_eventuallyEq heq
  · have hx_lt : x 0 < -c.breakpoint := by linarith
    have hopen : IsOpen {y : EuclideanSpace ℝ (Fin 3) | y 0 < -c.breakpoint} :=
      isOpen_lt (EuclideanSpace.proj 0).continuous continuous_const
    let b : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 ![(1 / c.cap1) * ((c.slopeInner - c.slopeOuter) * c.breakpoint), 0, 0]
    have heq : c.chuaDrift =ᶠ[𝓝 x] fun y ↦ c.chuaJacobian c.slopeOuter y + b := by
      filter_upwards [hopen.mem_nhds hx_lt] with y (hy : y 0 < -c.breakpoint)
      ext i; fin_cases i
      · simp [b, chuaDiode_of_le_neg c.breakpoint_pos.le hy.le]; ring
      · simp [b]
      · simp [b]
    exact ((c.chuaJacobian c.slopeOuter).hasFDerivAt.add_const b).congr_of_eventuallyEq heq

/-- `fderiv` evaluation for `chuaDrift` in `|x 0| < c.breakpoint`. -/
theorem fderiv_chuaDrift_inner (c : ChuaCircuit) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : |x 0| < c.breakpoint) :
    fderiv ℝ c.chuaDrift x = c.chuaJacobian c.slopeInner :=
  (c.hasFDerivAt_chuaDrift_inner hx).fderiv

/-- `fderiv` evaluation for `chuaDrift` in `c.breakpoint < |x 0|`. -/
theorem fderiv_chuaDrift_outer (c : ChuaCircuit) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : c.breakpoint < |x 0|) :
    fderiv ℝ c.chuaDrift x = c.chuaJacobian c.slopeOuter :=
  (c.hasFDerivAt_chuaDrift_outer hx).fderiv

/-- Helper: intermediate-value sign persistence for a continuous scalar function on `uIcc 0 t`. -/
private theorem forall_lt_on_uIcc_of_ne {g : ℝ → ℝ} {t a : ℝ} (hg : Continuous g)
    (hne : ∀ τ ∈ uIcc 0 t, g τ ≠ a) (h0 : g 0 < a) :
    ∀ τ ∈ uIcc 0 t, g τ < a := by
  intro τ hτ
  by_contra hge
  push Not at hge
  have hconn : IsPreconnected (g '' uIcc 0 t) := isPreconnected_uIcc.image g hg.continuousOn
  obtain ⟨s, hs, hsa⟩ := hconn.ordConnected.out ⟨0, left_mem_uIcc, rfl⟩ ⟨τ, hτ, rfl⟩ ⟨h0.le, hge⟩
  exact hne s hs hsa

/-- Helper: local variational identification when an orbit segment of `chuaFlow` remains inside an
open set `U` on which `chuaDrift` coincides with `y ↦ A y + b`. -/
private theorem hasDerivAt_fderiv_chuaFlow_of_mem_open (c : ChuaCircuit)
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U)
    (A : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3))
    (b : EuclideanSpace ℝ (Fin 3)) (hagree : ∀ y ∈ U, c.chuaDrift y = A y + b)
    {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ} (horb : ∀ τ ∈ uIcc 0 t, c.chuaFlow τ x ∈ U)
    (w : EuclideanSpace ℝ (Fin 3)) :
    DifferentiableAt ℝ (c.chuaFlow t) x ∧
      HasDerivAt (fun τ ↦ fderiv ℝ (c.chuaFlow τ) x w)
        (A (fderiv ℝ (c.chuaFlow t) x w)) t := by
  classical
  have hW_open : IsOpen {p : ℝ × EuclideanSpace ℝ (Fin 3) | c.chuaFlow p.1 p.2 ∈ U} :=
    hU.preimage (c.chuaFlow.continuous continuous_fst continuous_snd)
  have hrad : ∀ τ : ℝ, ∃ r > 0, τ ∈ uIcc 0 t →
      ∀ s y, dist s τ < r → dist y x < r → c.chuaFlow s y ∈ U := fun τ ↦ by
    by_cases hτ : τ ∈ uIcc 0 t
    · obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp
        (hW_open.mem_nhds (show (τ, x) ∈ {p | c.chuaFlow p.1 p.2 ∈ U} from horb τ hτ))
      refine ⟨δ, hδ, fun _ s y hs hy ↦ @hsub (s, y) ?_⟩
      rw [mem_ball, Prod.dist_eq]
      exact max_lt hs hy
    · exact ⟨1, zero_lt_one, fun h ↦ absurd h hτ⟩
  choose r hr_pos hr_sub using hrad
  obtain ⟨F, hF_cov⟩ := isCompact_uIcc.elim_finite_subcover
    (fun τ : ℝ ↦ if τ ∈ uIcc 0 t then ball τ (r τ) else ∅)
    (fun τ ↦ by split_ifs; exacts [isOpen_ball, isOpen_empty])
    (fun τ hτ ↦ mem_iUnion.mpr ⟨τ, by rw [ite_eq_left hτ]; exact mem_ball_self (hr_pos τ)⟩)
  have hcov : ∀ s ∈ uIcc 0 t, ∃ z ∈ F, z ∈ uIcc 0 t ∧ dist s z < r z := fun s hs ↦ by
    obtain ⟨z, hz1⟩ := mem_iUnion.mp (hF_cov hs)
    obtain ⟨hzF, hsz⟩ := mem_iUnion.mp hz1
    by_cases hz : z ∈ uIcc 0 t
    · rw [ite_eq_left hz, mem_ball] at hsz
      exact ⟨z, hzF, hz, hsz⟩
    · rw [ite_eq_right hz] at hsz
      exact False.elim hsz
  obtain ⟨z0, hz0F, _, _⟩ := hcov 0 left_mem_uIcc
  have hF_ne : F.Nonempty := ⟨z0, hz0F⟩
  obtain ⟨ρ, hρ_pos, hρ_le⟩ : ∃ ρ > 0, ∀ z ∈ F, ρ ≤ r z :=
    ⟨F.inf' hF_ne r, (Finset.lt_inf'_iff hF_ne).mpr fun z _ ↦ hr_pos z,
      fun z hz ↦ Finset.inf'_le r hz⟩
  obtain ⟨zt, hztF, hzt_mem, htz_lt⟩ := hcov t right_mem_uIcc
  obtain ⟨ε, hε_pos, hε_eq⟩ : ∃ ε > 0, ε + dist t zt = r zt :=
    ⟨r zt - dist t zt, sub_pos.mpr htz_lt, sub_add_cancel _ _⟩
  have hv_lip : LipschitzWith ‖A‖₊ (fun y ↦ A y + b) :=
    (A.lipschitzWith.add (LipschitzWith.const b)).weaken (by simp)
  have hv_smooth : ContDiff ℝ 1 (fun y ↦ A y + b) := A.contDiff.add contDiff_const
  have hflow_eq : ∀ s ∈ ball t ε, ∀ y ∈ ball x ρ,
      c.chuaFlow s y = TauCeti.flowOfLipschitz (fun z ↦ A z + b) hv_lip s y := fun s hs y hy ↦ by
    symm
    rw [c.chuaFlow_def]
    refine TauCeti.flowOfLipschitz_apply_eq_of_eqOn hv_lip c.lipschitzWith_chuaDrift fun τ hτ ↦ ?_
    rw [← c.chuaFlow_def]
    have hyU : c.chuaFlow τ y ∈ U := by
      rcases uIcc_subset_uIcc_union_uIcc (a := (0 : ℝ)) (b := t) (c := s) hτ with h1 | h2
      · obtain ⟨z, hzF, hz_mem, hτz⟩ := hcov τ h1
        exact hr_sub z hz_mem τ y hτz (lt_of_lt_of_le (mem_ball.mp hy) (hρ_le z hzF))
      · have hτt := Real.dist_le_of_mem_uIcc h2 (left_mem_uIcc (a := t) (b := s))
        have hst : dist t s < ε := by rw [dist_comm]; exact mem_ball.mp hs
        have hτzt : dist τ zt < r zt := by
          linarith [dist_triangle τ t zt]
        exact hr_sub zt hzt_mem τ y hτzt (lt_of_lt_of_le (mem_ball.mp hy) (hρ_le zt hztF))
    exact (hagree _ hyU).symm
  have hfderiv_eq : ∀ s ∈ ball t ε,
      fderiv ℝ (c.chuaFlow s) x =
        fderiv ℝ (TauCeti.flowOfLipschitz (fun z ↦ A z + b) hv_lip s) x := fun s hs ↦
    Filter.EventuallyEq.fderiv_eq (eventually_of_mem (ball_mem_nhds x hρ_pos) (hflow_eq s hs))
  have hdiff_t : DifferentiableAt ℝ (c.chuaFlow t) x :=
    (TauCeti.differentiable_flowOfLipschitz_apply hv_lip hv_smooth t x).congr_of_eventuallyEq
      (eventually_of_mem (ball_mem_nhds x hρ_pos) (hflow_eq t (mem_ball_self hε_pos)))
  have hvar := TauCeti.hasDerivAt_fderiv_flowOfLipschitz_apply hv_lip hv_smooth x w t
  rw [(A.hasFDerivAt.add_const b).fderiv, ← hfderiv_eq t (mem_ball_self hε_pos)] at hvar
  refine ⟨hdiff_t, hvar.congr_of_eventuallyEq ?_⟩
  filter_upwards [ball_mem_nhds t hε_pos] with s hs
  rw [hfderiv_eq s hs]

/-- **Variational equation along smooth trajectory segments**: if the Chua orbit through `x` avoids
the switching planes `|y 0| = c.breakpoint` on `[[0, t]]`, then `c.chuaFlow t` is differentiable at
`x` and `τ ↦ fderiv ℝ (c.chuaFlow τ) x w` solves `δx' = Df(φ_t(x)) (δx)` at `t`. -/
theorem hasDerivAt_fderiv_chuaFlow_apply (c : ChuaCircuit)
    {x : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (horb : ∀ τ ∈ uIcc 0 t, |c.chuaFlow τ x 0| ≠ c.breakpoint)
    (w : EuclideanSpace ℝ (Fin 3)) :
    DifferentiableAt ℝ (c.chuaFlow t) x ∧
      HasDerivAt (fun τ ↦ fderiv ℝ (c.chuaFlow τ) x w)
        (fderiv ℝ c.chuaDrift (c.chuaFlow t x) (fderiv ℝ (c.chuaFlow t) x w)) t := by
  have hx0 : |x 0| ≠ c.breakpoint := by simpa using horb 0 left_mem_uIcc
  have hcont0 : Continuous fun τ : ℝ ↦ c.chuaFlow τ x 0 :=
    (EuclideanSpace.proj 0).continuous.comp (c.chuaFlow.continuous continuous_id continuous_const)
  rcases lt_or_gt_of_ne hx0 with hinner0 | houter0
  · have hall : ∀ τ ∈ uIcc 0 t, |c.chuaFlow τ x 0| < c.breakpoint :=
      forall_lt_on_uIcc_of_ne (continuous_abs.comp hcont0) horb (by simpa using hinner0)
    have hU : IsOpen {y : EuclideanSpace ℝ (Fin 3) | |y 0| < c.breakpoint} :=
      isOpen_lt (continuous_abs.comp (EuclideanSpace.proj 0).continuous) continuous_const
    rw [c.fderiv_chuaDrift_inner (hall t right_mem_uIcc)]
    exact c.hasDerivAt_fderiv_chuaFlow_of_mem_open hU (c.chuaJacobian c.slopeInner) 0
      (fun y (hy : |y 0| < c.breakpoint) ↦ by
        ext i; fin_cases i <;> simp [chuaDiode_of_abs_le hy.le])
      hall w
  · rcases lt_abs.mp houter0 with hx_pos | hx_neg
    · have hall_neg := forall_lt_on_uIcc_of_ne (g := fun τ ↦ -c.chuaFlow τ x 0)
        (continuous_neg.comp hcont0) (a := -c.breakpoint)
        (fun τ hτ heq ↦ horb τ hτ (by
          have h1 : c.chuaFlow τ x 0 = c.breakpoint := by linarith
          rw [h1, abs_of_pos c.breakpoint_pos]))
        (by simpa using neg_lt_neg hx_pos)
      have hall : ∀ τ ∈ uIcc 0 t, c.breakpoint < c.chuaFlow τ x 0 := fun τ hτ ↦ by
        linarith [hall_neg τ hτ]
      have hU : IsOpen {y : EuclideanSpace ℝ (Fin 3) | c.breakpoint < y 0} :=
        isOpen_lt continuous_const (EuclideanSpace.proj 0).continuous
      let b : EuclideanSpace ℝ (Fin 3) :=
        WithLp.toLp 2 ![-(1 / c.cap1) * ((c.slopeInner - c.slopeOuter) * c.breakpoint), 0, 0]
      rw [c.fderiv_chuaDrift_outer (lt_abs.mpr (Or.inl (hall t right_mem_uIcc)))]
      exact c.hasDerivAt_fderiv_chuaFlow_of_mem_open hU (c.chuaJacobian c.slopeOuter) b
        (fun y (hy : c.breakpoint < y 0) ↦ by
          ext i; fin_cases i
          · simp [b, chuaDiode_of_ge c.breakpoint_pos.le hy.le]; ring
          · simp [b]
          · simp [b])
        hall w
    · have hall : ∀ τ ∈ uIcc 0 t, c.chuaFlow τ x 0 < -c.breakpoint :=
        forall_lt_on_uIcc_of_ne hcont0
          (fun τ hτ heq ↦ horb τ hτ (by
            have h1 : c.chuaFlow τ x 0 = -c.breakpoint := heq
            rw [h1, abs_neg, abs_of_pos c.breakpoint_pos]))
          (by simp; linarith)
      have hU : IsOpen {y : EuclideanSpace ℝ (Fin 3) | y 0 < -c.breakpoint} :=
        isOpen_lt (EuclideanSpace.proj 0).continuous continuous_const
      let b : EuclideanSpace ℝ (Fin 3) :=
        WithLp.toLp 2 ![(1 / c.cap1) * ((c.slopeInner - c.slopeOuter) * c.breakpoint), 0, 0]
      rw [c.fderiv_chuaDrift_outer (lt_abs.mpr (Or.inr (by linarith [hall t right_mem_uIcc])))]
      exact c.hasDerivAt_fderiv_chuaFlow_of_mem_open hU (c.chuaJacobian c.slopeOuter) b
        (fun y (hy : y 0 < -c.breakpoint) ↦ by
          ext i; fin_cases i
          · simp [b, chuaDiode_of_le_neg c.breakpoint_pos.le hy.le]; ring
          · simp [b]
          · simp [b])
        hall w

end ChuaCircuit

export ChuaCircuit (paramA paramA_def paramB paramB_def paramC paramC_def paramD paramD_def
  paramA_pos paramB_pos paramC_pos paramD_pos resistance_mul_cap1_mul_paramA
  resistance_mul_cap2_mul_paramB cap2_mul_paramC inductance_mul_paramD chuaDrift chuaDrift_def
  chuaDrift_apply_zero chuaDrift_apply_one chuaDrift_apply_two chuaDrift_zero chuaDriftLipConst
  chuaDriftLipConst_def coe_chuaDriftLipConst lipschitzWith_chuaDrift chuaFlow chuaFlow_def
  hasDerivAt_chuaFlow chuaFlow_zero_right chuaCoordBound chuaCoordBound_def chuaCoordBound_zero
  chuaCoordBound_one chuaCoordBound_two chuaCoordBound_pos abs_chuaDrift_apply_le_of_abs_le
  chuaJacobian chuaJacobian_def chuaJacobian_apply_zero chuaJacobian_apply_one
  chuaJacobian_apply_two hasFDerivAt_chuaDrift_inner hasFDerivAt_chuaDrift_outer
  fderiv_chuaDrift_inner fderiv_chuaDrift_outer hasDerivAt_fderiv_chuaFlow_apply)

/-- Asymptotic Lyapunov exponent `lam` of a nonzero perturbation trajectory
`δx : ℝ → EuclideanSpace ℝ (Fin 3)`. -/
def IsLyapunovExponent (δx : ℝ → EuclideanSpace ℝ (Fin 3)) (lam : ℝ) : Prop :=
  δx 0 ≠ 0 ∧ (∀ᶠ t in Filter.atTop, δx t ≠ 0) ∧
    Filter.Tendsto (fun t ↦ (1 / t) * Real.log (‖δx t‖ / ‖δx 0‖)) Filter.atTop (𝓝 lam)

/-- Definitional formula for `IsLyapunovExponent`. -/
theorem isLyapunovExponent_def (δx : ℝ → EuclideanSpace ℝ (Fin 3)) (lam : ℝ) :
    IsLyapunovExponent δx lam =
      (δx 0 ≠ 0 ∧ (∀ᶠ t in Filter.atTop, δx t ≠ 0) ∧
        Filter.Tendsto (fun t ↦ (1 / t) * Real.log (‖δx t‖ / ‖δx 0‖)) Filter.atTop (𝓝 lam)) := by
  rfl

/-- Characterization of `IsLyapunovExponent`. -/
@[simp, grind =]
theorem isLyapunovExponent_iff {δx : ℝ → EuclideanSpace ℝ (Fin 3)} {lam : ℝ} :
    IsLyapunovExponent δx lam ↔
      δx 0 ≠ 0 ∧ (∀ᶠ t in Filter.atTop, δx t ≠ 0) ∧
        Filter.Tendsto (fun t ↦ (1 / t) * Real.log (‖δx t‖ / ‖δx 0‖)) Filter.atTop (𝓝 lam) := by
  rfl

/-- Helper: positive time rescaling `τ = t / T0` multiplies a Lyapunov exponent by `T0`. -/
private theorem IsLyapunovExponent.rescale {δx : ℝ → EuclideanSpace ℝ (Fin 3)} {lam T0 : ℝ}
    (hT0 : 0 < T0) (h : IsLyapunovExponent δx lam) :
    IsLyapunovExponent (fun τ ↦ δx (T0 * τ)) (T0 * lam) := by
  obtain ⟨h0, hev, hlim⟩ := h
  have htend : Tendsto (fun τ : ℝ ↦ T0 * τ) atTop atTop := Filter.tendsto_id.const_mul_atTop hT0
  refine ⟨by simpa using h0, htend.eventually hev, ((hlim.comp htend).const_mul T0).congr' ?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with τ hτ
  dsimp only [Function.comp_apply]
  have hT0_ne : T0 ≠ 0 := hT0.ne'
  have hτ_ne : τ ≠ 0 := hτ.ne'
  rw [mul_zero]
  field_simp [hT0_ne, hτ_ne]

/-- Dimensionless time-rescaling equivalence $\Lambda_i = T_0 \lambda_i$ for Lyapunov exponents
under $\tau = t / T_0$ (`0 < T0`). -/
theorem isLyapunovExponent_rescale_iff {δx : ℝ → EuclideanSpace ℝ (Fin 3)} {lam T0 : ℝ}
    (hT0 : 0 < T0) :
    IsLyapunovExponent δx lam ↔ IsLyapunovExponent (fun τ ↦ δx (T0 * τ)) (T0 * lam) := by
  refine ⟨IsLyapunovExponent.rescale hT0, fun h ↦ ?_⟩
  have hback := h.rescale (inv_pos.mpr hT0)
  have hfun : (fun t ↦ δx (T0 * (T0⁻¹ * t))) = δx := funext fun t ↦ by
    rw [mul_inv_cancel_left₀ hT0.ne']
  rwa [hfun, inv_mul_cancel_left₀ hT0.ne' lam] at hback

/-! ## 4. Input Saturation and Controlled Chua Decomposition -/

/-- Asymmetric scalar input saturation clamping `u` to `[uL, uR]`. -/
noncomputable def satSignal (uL uR u : ℝ) : ℝ :=
  if u ≤ uL then uL else if uR ≤ u then uR else u

/-- Definitional formula for `satSignal`. -/
theorem satSignal_def (uL uR u : ℝ) :
    satSignal uL uR u = if u ≤ uL then uL else if uR ≤ u then uR else u := by rfl

/-- Lower-branch evaluation of `satSignal` when `u ≤ uL`. -/
theorem satSignal_of_le_left {uL uR u : ℝ} (h : u ≤ uL) : satSignal uL uR u = uL := by
  rw [satSignal_def, ite_eq_left h]

/-- Linear-region evaluation of `satSignal` when `uL < u` and `u < uR`. -/
theorem satSignal_of_lt_of_lt {uL uR u : ℝ} (hL : uL < u) (hR : u < uR) :
    satSignal uL uR u = u := by
  rw [satSignal_def, ite_eq_right (not_le.mpr hL), ite_eq_right (not_le.mpr hR)]

/-- Upper-branch evaluation of `satSignal` when `uL ≤ uR` and `uR ≤ u`. -/
theorem satSignal_of_ge_right {uL uR u : ℝ} (hLR : uL ≤ uR) (h : uR ≤ u) :
    satSignal uL uR u = uR := by
  rw [satSignal_def]; split_ifs with h1 <;> linarith

/-- Lattice `max`–`min` representation of `satSignal` when `uL ≤ uR`. -/
theorem satSignal_eq_max_min {uL uR : ℝ} (hLR : uL ≤ uR) (u : ℝ) :
    satSignal uL uR u = max uL (min uR u) := by
  rw [satSignal_def]
  split_ifs with h1 h2
  · rw [min_eq_right (h1.trans hLR), max_eq_left h1]
  · rw [min_eq_left h2, max_eq_right hLR]
  · push Not at h1 h2; rw [min_eq_right h2.le, max_eq_right h1.le]

/-- `satSignal uL uR u` always lies in `Set.Icc uL uR` whenever `uL ≤ uR`. -/
theorem satSignal_mem_Icc {uL uR : ℝ} (hLR : uL ≤ uR) (u : ℝ) :
    satSignal uL uR u ∈ Set.Icc uL uR := by
  rw [satSignal_eq_max_min hLR]
  exact ⟨le_max_left _ _, max_le hLR (min_le_left _ _)⟩

/-- `satSignal` fixes `0` whenever `uL ≤ 0` and `0 ≤ uR`. -/
@[simp, grind =]
theorem satSignal_zero {uL uR : ℝ} (hL : uL ≤ 0) (hR : 0 ≤ uR) : satSignal uL uR 0 = 0 := by
  rw [satSignal_eq_max_min (hL.trans hR), min_eq_right hR, max_eq_right hL]

/-- `satSignal uL uR` is globally `1`-Lipschitz whenever `uL ≤ uR`. -/
theorem lipschitzWith_satSignal {uL uR : ℝ} (hLR : uL ≤ uR) :
    LipschitzWith 1 (satSignal uL uR) := by
  rw [funext (satSignal_eq_max_min hLR)]
  simpa using (LipschitzWith.const uL).max ((LipschitzWith.const uR).min LipschitzWith.id)

/-- Saturation-induced input mismatch `satSignal uL uR u - u`. -/
noncomputable def satMismatch (uL uR u : ℝ) : ℝ := satSignal uL uR u - u

/-- Definitional formula for `satMismatch`. -/
theorem satMismatch_def (uL uR u : ℝ) : satMismatch uL uR u = satSignal uL uR u - u := by rfl

/-- Additive control decomposition `satSignal uL uR u = u + satMismatch uL uR u`. -/
theorem satSignal_eq_add_satMismatch (uL uR u : ℝ) :
    satSignal uL uR u = u + satMismatch uL uR u := by rw [satMismatch_def, add_sub_cancel]

/-- Adding `satMismatch` to `u` recovers `satSignal`. -/
@[simp, grind =]
theorem add_satMismatch (uL uR u : ℝ) : u + satMismatch uL uR u = satSignal uL uR u :=
  (satSignal_eq_add_satMismatch uL uR u).symm

/-- `satMismatch` vanishes at `0` whenever `uL ≤ 0` and `0 ≤ uR`. -/
@[simp, grind =]
theorem satMismatch_zero {uL uR : ℝ} (hL : uL ≤ 0) (hR : 0 ≤ uR) : satMismatch uL uR 0 = 0 := by
  simp [satMismatch_def, satSignal_zero hL hR]

/-- Saturation mismatch vanishes when `u` lies within `[uL, uR]`. -/
theorem satMismatch_of_mem_Icc {uL uR u : ℝ} (hL : uL ≤ u) (hR : u ≤ uR) :
    satMismatch uL uR u = 0 := by
  rw [satMismatch_def, satSignal_eq_max_min (hL.trans hR), min_eq_right hR, max_eq_right hL,
    sub_self]

/-- Active-saturation mismatch bound: if the actuator rails cover `[-M, M]` (`uL ≤ -M`, `M ≤ uR`)
and `|u| ≤ M + lam` (`0 ≤ lam`), then `|satMismatch uL uR u| ≤ lam`. -/
theorem abs_satMismatch_le {uL uR M lam u : ℝ}
    (huL : uL ≤ -M) (huR : M ≤ uR) (hlam : 0 ≤ lam) (hu : |u| ≤ M + lam) :
    |satMismatch uL uR u| ≤ lam := by
  obtain ⟨hu_lo, hu_hi⟩ := abs_le.mp hu
  rw [satMismatch_def, satSignal_def]
  split_ifs with h1 h2
  · exact abs_le.mpr ⟨by linarith, by linarith⟩
  · exact abs_le.mpr ⟨by linarith, by linarith⟩
  · simpa using hlam

/-! ## 5. Nonsmooth Absolute-Value Chain Rule, Power Subadditivity, and Finite-Time Stability -/

/-- If `z : ℝ → ℝ` is absolutely continuous on `[a, b]` (`a ≤ b`), then `t ↦ |z t|` is absolutely
continuous on `[a, b]`. -/
theorem isAbsolutelyContinuousOn_abs {z : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hz : ODE.IsAbsolutelyContinuousOn z a b) :
    ODE.IsAbsolutelyContinuousOn (fun t ↦ |z t|) a b := by
  have hlip : LipschitzWith 1 (fun x : ℝ ↦ |x|) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa [Real.dist_eq] using abs_abs_sub_abs_le_abs_sub x y
  exact ODE.isAbsolutelyContinuousOn_comp_lipschitz hab hlip.lipschitzOnWith (mapsTo_univ _ _) hz

/-- **Stampacchia chain rule for `|z|`**: if `z : ℝ → ℝ` is absolutely continuous on `[a, b]`
(`a ≤ b`), then almost everywhere on `Set.Icc a b`, `z t = 0` implies `deriv z t = 0` and
`deriv |z| t = 0`, and `t ↦ |z t|` has derivative `ODE.scalarSgn (z t) * deriv z t`. -/
theorem ae_deriv_abs_eq_scalarSgn_mul {z : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hz : ODE.IsAbsolutelyContinuousOn z a b) :
    ∀ᵐ t ∂volume.restrict (Set.Icc a b),
      (z t = 0 → deriv z t = 0 ∧ deriv (fun s ↦ |z s|) t = 0) ∧
        HasDerivAt (fun s ↦ |z s|) (ODE.scalarSgn (z t) * deriv z t) t ∧
        deriv (fun s ↦ |z s|) t = ODE.scalarSgn (z t) * deriv z t := by
  have habs := isAbsolutelyContinuousOn_abs hab hz
  filter_upwards [hz.ae_hasDerivAt_deriv hab, habs.ae_hasDerivAt_deriv hab] with t hdz hdabs
  rcases lt_trichotomy (z t) 0 with hneg | hzero | hpos
  · have hev : (fun s ↦ |z s|) =ᶠ[𝓝 t] fun s ↦ -z s := by
      filter_upwards [hdz.continuousAt.eventually (Iio_mem_nhds hneg)] with _ hs
      exact abs_of_neg hs
    have hd : HasDerivAt (fun s ↦ |z s|) (ODE.scalarSgn (z t) * deriv z t) t := by
      rw [ODE.scalarSgn_of_neg hneg, neg_one_mul]; exact hdz.neg.congr_of_eventuallyEq hev
    exact ⟨fun h ↦ absurd h hneg.ne, hd, hd.deriv⟩
  · have hmin : IsLocalMin (fun s ↦ |z s|) t := Filter.Eventually.of_forall fun s ↦ by simp [hzero]
    have hdabs0_eq : deriv (fun s ↦ |z s|) t = 0 := hmin.deriv_eq_zero
    have hdabs0 : HasDerivAt (fun s ↦ |z s|) 0 t := hdabs0_eq ▸ hdabs
    have hdz0 : HasDerivAt z 0 t := by
      rw [hasDerivAt_iff_tendsto] at hdabs0 ⊢; simpa [hzero] using hdabs0
    have hdz0_eq : deriv z t = 0 := hdz0.deriv
    have hd : HasDerivAt (fun s ↦ |z s|) (ODE.scalarSgn (z t) * deriv z t) t := by
      simpa [hzero, hdz0_eq] using hdabs0
    exact ⟨fun _ ↦ ⟨hdz0_eq, hdabs0_eq⟩, hd, by simp [hdabs0_eq, hzero]⟩
  · have hev : (fun s ↦ |z s|) =ᶠ[𝓝 t] z := by
      filter_upwards [hdz.continuousAt.eventually (Ioi_mem_nhds hpos)] with _ hs
      exact abs_of_pos hs
    have hd : HasDerivAt (fun s ↦ |z s|) (ODE.scalarSgn (z t) * deriv z t) t := by
      rw [ODE.scalarSgn_of_pos hpos, one_mul]; exact hdz.congr_of_eventuallyEq hev
    exact ⟨fun h ↦ absurd h hpos.ne', hd, hd.deriv⟩

/-- Helper: binary fractional-power subadditivity `(x + y) ^ ω ≤ x ^ ω + y ^ ω`. -/
private theorem rpow_add_le_add_rpow_of_nonneg {x y ω : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hω0 : 0 < ω) (hω1 : ω ≤ 1) :
    (x + y) ^ ω ≤ x ^ ω + y ^ ω := by
  by_cases hxy : x + y = 0
  · simp [show x = 0 by linarith, show y = 0 by linarith, Real.zero_rpow hω0.ne']
  · have hpos : 0 < x + y := lt_of_le_of_ne (add_nonneg hx hy) (Ne.symm hxy)
    have hunit : ∀ u : ℝ, 0 ≤ u → u ≤ 1 → u ≤ u ^ ω := fun u hu0 hu1 ↦ by
      rcases hu0.eq_or_lt with rfl | hupos
      · simp [Real.zero_rpow hω0.ne']
      · simpa using Real.rpow_le_rpow_of_exponent_ge hupos hu1 hω1
    have hp := hunit _ (div_nonneg hx hpos.le) ((div_le_one hpos).mpr (by linarith))
    have hq := hunit _ (div_nonneg hy hpos.le) ((div_le_one hpos).mpr (by linarith))
    have hsum : (1 : ℝ) ≤ (x ^ ω + y ^ ω) / (x + y) ^ ω := by
      calc (1 : ℝ) = x / (x + y) + y / (x + y) := by rw [← add_div, div_self hpos.ne']
        _ ≤ (x / (x + y)) ^ ω + (y / (x + y)) ^ ω := add_le_add hp hq
        _ = (x ^ ω + y ^ ω) / (x + y) ^ ω := by
            rw [Real.div_rpow hx hpos.le, Real.div_rpow hy hpos.le, add_div]
    exact (le_div_iff₀ (Real.rpow_pos_of_pos hpos ω)).mp hsum |>.trans_eq' (one_mul _)

/-- Subadditivity of fractional powers `(∑ i, a i) ^ ω ≤ ∑ i, (a i) ^ ω` (`0 < ω ≤ 1`). -/
theorem rpow_sum_le_sum_rpow {ι : Type*} [Fintype ι] {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    {ω : ℝ} (hω0 : 0 < ω) (hω1 : ω ≤ 1) :
    (∑ i, a i) ^ ω ≤ ∑ i, (a i) ^ ω := by
  classical
  have hfin : ∀ s : Finset ι, (∑ i ∈ s, a i) ^ ω ≤ ∑ i ∈ s, (a i) ^ ω := fun s ↦ by
    induction s using Finset.induction with
    | empty => simp [Real.zero_rpow hω0.ne']
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact (rpow_add_le_add_rpow_of_nonneg (ha i) (Finset.sum_nonneg fun j _ ↦ ha j) hω0 hω1).trans
        (add_le_add_right ih _)
  exact hfin Finset.univ

/-- Explicit upper bound `t0 + v0 ^ (1 - rho) / (q * (1 - rho))` on the finite-time settling
instant of a sublinear Lyapunov differential inequality. -/
noncomputable def finiteTimeSettlingBound (t0 v0 q rho : ℝ) : ℝ :=
  t0 + v0 ^ (1 - rho) / (q * (1 - rho))

/-- Definitional formula for `finiteTimeSettlingBound`. -/
theorem finiteTimeSettlingBound_def (t0 v0 q rho : ℝ) :
    finiteTimeSettlingBound t0 v0 q rho = t0 + v0 ^ (1 - rho) / (q * (1 - rho)) := by rfl

/-- When `v0 = 0` and `rho < 1`, `finiteTimeSettlingBound` equals `t0`. -/
@[simp, grind =]
theorem finiteTimeSettlingBound_zero_val {t0 q rho : ℝ} (hrho : rho < 1) :
    finiteTimeSettlingBound t0 0 q rho = t0 := by
  rw [finiteTimeSettlingBound_def, Real.zero_rpow (sub_pos.mpr hrho).ne', zero_div, add_zero]

/-- `finiteTimeSettlingBound` is at least `t0` for nonnegative `v0`, `0 < q`, and `rho < 1`. -/
theorem le_finiteTimeSettlingBound {t0 v0 q rho : ℝ} (hv0 : 0 ≤ v0) (hq : 0 < q)
    (hrho : rho < 1) :
    t0 ≤ finiteTimeSettlingBound t0 v0 q rho := by
  rw [finiteTimeSettlingBound_def]
  linarith [div_nonneg (Real.rpow_nonneg hv0 (1 - rho)) (mul_pos hq (sub_pos.mpr hrho)).le]

/-- First hitting time `sInf {t | t0 ≤ t ∧ V t = 0}` of zero after initial time `t0`. -/
noncomputable def hittingTimeZero (t0 : ℝ) (V : ℝ → ℝ) : ℝ :=
  sInf {t : ℝ | t0 ≤ t ∧ V t = 0}

/-- Definitional formula for `hittingTimeZero`. -/
theorem hittingTimeZero_def (t0 : ℝ) (V : ℝ → ℝ) :
    hittingTimeZero t0 V = sInf {t : ℝ | t0 ≤ t ∧ V t = 0} := by rfl

/-- If `V t0 = 0`, then `hittingTimeZero t0 V = t0`. -/
@[simp, grind =]
theorem hittingTimeZero_of_eq_zero {t0 : ℝ} {V : ℝ → ℝ} (h0 : V t0 = 0) :
    hittingTimeZero t0 V = t0 := by
  rw [hittingTimeZero_def]
  exact le_antisymm (csInf_le ⟨t0, fun _ h ↦ h.1⟩ ⟨le_rfl, h0⟩)
    (le_csInf ⟨t0, le_rfl, h0⟩ fun _ h ↦ h.1)

/-- Helper: deduces finite-time zero hitting and `hittingTimeZero` bounds from fractional-power
decay on `[t0, Ts]` and continuity on `Set.Ici t0`. -/
private theorem hittingTimeZero_le_of_rpow_decay {V : ℝ → ℝ} {t0 q rho : ℝ}
    (hq : 0 < q) (hrho1 : rho < 1) (hcont : ContinuousOn V (Set.Ici t0))
    (hV_nn : ∀ t ≥ t0, 0 ≤ V t)
    (hdec : ∀ t ≥ t0, (∀ τ ∈ Set.Icc t0 t, 0 < V τ) →
      (V t) ^ (1 - rho) ≤ (V t0) ^ (1 - rho) - q * (1 - rho) * (t - t0)) :
    {t : ℝ | t0 ≤ t ∧ V t = 0}.Nonempty ∧
      t0 ≤ hittingTimeZero t0 V ∧
      hittingTimeZero t0 V ≤ finiteTimeSettlingBound t0 (V t0) q rho ∧
      V (hittingTimeZero t0 V) = 0 := by
  let Ts : ℝ := finiteTimeSettlingBound t0 (V t0) q rho
  have hTs_ge : t0 ≤ Ts := le_finiteTimeSettlingBound (hV_nn t0 le_rfl) hq hrho1
  have hex_zero : ∃ τ ∈ Set.Icc t0 Ts, V τ = 0 := by
    by_contra hno
    push Not at hno
    have hpos : ∀ τ ∈ Set.Icc t0 Ts, 0 < V τ := fun τ hτ ↦
      lt_of_le_of_ne (hV_nn τ hτ.1) (hno τ hτ).symm
    have hbound := hdec Ts hTs_ge hpos
    have hq1 : q * (1 - rho) ≠ 0 := (mul_pos hq (sub_pos.mpr hrho1)).ne'
    have hrhs : (V t0) ^ (1 - rho) - q * (1 - rho) * (Ts - t0) = 0 := by
      dsimp only [Ts]; rw [finiteTimeSettlingBound_def]; field_simp [hq1]; ring
    rw [hrhs] at hbound
    exact not_lt_of_ge hbound (Real.rpow_pos_of_pos (hpos Ts ⟨hTs_ge, le_rfl⟩) (1 - rho))
  obtain ⟨τ0, hτ0_mem, hVτ0⟩ := hex_zero
  let S : Set ℝ := {t : ℝ | t0 ≤ t ∧ V t = 0}
  have hS_ne : S.Nonempty := ⟨τ0, hτ0_mem.1, hVτ0⟩
  have hS_bdd : BddBelow S := ⟨t0, fun _ h ↦ h.1⟩
  have hS_closed : IsClosed S :=
    hcont.preimage_isClosed_of_isClosed isClosed_Ici isClosed_singleton
  have hth_mem : hittingTimeZero t0 V ∈ S := by
    rw [hittingTimeZero_def, ← hS_closed.closure_eq]
    exact csInf_mem_closure hS_ne hS_bdd
  exact ⟨hS_ne, hth_mem.1, (csInf_le hS_bdd ⟨hτ0_mem.1, hVτ0⟩).trans hτ0_mem.2, hth_mem.2⟩

/-- Finite-interval comparison estimate on `(V t) ^ (1 - rho)` while an absolutely continuous
function `V` remains strictly positive on `[t0, t]`. -/
theorem rpow_one_sub_le_of_ac_deriv_le {V : ℝ → ℝ} {t0 t q rho : ℝ}
    (ht : t0 ≤ t) (hrho1 : rho < 1)
    (hV_ac : ODE.IsAbsolutelyContinuousOn V t0 t) (hpos : ∀ τ ∈ Set.Icc t0 t, 0 < V τ)
    (hderiv : ∀ᵐ τ ∂volume.restrict (Set.Icc t0 t), 0 < V τ → deriv V τ ≤ -q * (V τ) ^ rho) :
    (V t) ^ (1 - rho) ≤ (V t0) ^ (1 - rho) - q * (1 - rho) * (t - t0) := by
  have h1rho : 0 < 1 - rho := sub_pos.mpr hrho1
  let W : ℝ → ℝ := fun τ ↦ (V τ) ^ (1 - rho)
  have hW_aci : AbsolutelyContinuousOnInterval W t0 t :=
    (hV_ac.absolutelyContinuousOnInterval ht).comp_of_contDiffAt (φ := fun y : ℝ ↦ y ^ (1 - rho))
      fun _ ⟨τ, hτ, hEq⟩ ↦ hEq ▸ Real.contDiffAt_rpow_const_of_ne (hpos τ (uIcc_of_le ht ▸ hτ)).ne'
  have hW_ac : ODE.IsAbsolutelyContinuousOn W t0 t :=
    ODE.isAbsolutelyContinuousOn_of_absolutelyContinuousOnInterval ht hW_aci
  have hW_le : ∀ᵐ τ ∂volume.restrict (Set.Icc t0 t), deriv W τ ≤ -q * (1 - rho) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hV_ac.ae_hasDerivAt_deriv ht, hderiv]
      with τ hτ hdV hineq
    have hVτ : 0 < V τ := hpos τ hτ
    have hdW : HasDerivAt W (deriv V τ * (1 - rho) * (V τ) ^ (1 - rho - 1)) τ :=
      hdV.rpow_const (Or.inl hVτ.ne')
    rw [hdW.deriv, show 1 - rho - 1 = -rho by ring]
    have hneg_rpow : 0 < (V τ) ^ (-rho) := Real.rpow_pos_of_pos hVτ (-rho)
    calc deriv V τ * (1 - rho) * (V τ) ^ (-rho)
        ≤ (-q * (V τ) ^ rho) * (1 - rho) * (V τ) ^ (-rho) := by gcongr; exact hineq hVτ
      _ = -q * (1 - rho) * ((V τ) ^ rho * (V τ) ^ (-rho)) := by ring
      _ = -q * (1 - rho) := by rw [← Real.rpow_add hVτ, add_neg_cancel, Real.rpow_zero, mul_one]
  have hint := intervalIntegral.integral_mono_ae_restrict ht
    (hW_ac.intervalIntegrable_deriv ht) intervalIntegrable_const hW_le
  rw [hW_ac.integral_deriv_eq_sub ht, intervalIntegral.integral_const, smul_eq_mul] at hint
  dsimp only [W] at hint
  linarith

/-- **Finite-time Lyapunov stability lemma (absolutely continuous form)**: if a nonnegative function
`V : ℝ → ℝ` is absolutely continuous on `[t0, T]` for every `T > t0` and satisfies
`deriv V t ≤ -q * (V t) ^ rho` almost everywhere wherever `0 < V t` (`0 < q`, `0 < rho < 1`), then
`deriv V t ≤ -q * (V t) ^ rho` holds unconditionally almost everywhere, `V` obeys the fractional
power bound on positive intervals, reaches zero at `hittingTimeZero t0 V ≤ finiteTimeSettlingBound`,
and remains zero thereafter. -/
theorem finite_time_zero_of_ac_deriv_le {V : ℝ → ℝ} {t0 q rho : ℝ}
    (hq : 0 < q) (hrho0 : 0 < rho) (hrho1 : rho < 1)
    (hV_nn : ∀ t ≥ t0, 0 ≤ V t)
    (hV_ac : ∀ T > t0, ODE.IsAbsolutelyContinuousOn V t0 T)
    (hderiv : ∀ T > t0, ∀ᵐ t ∂volume.restrict (Set.Icc t0 T),
      0 < V t → deriv V t ≤ -q * (V t) ^ rho) :
    (∀ t ≥ t0, (∀ τ ∈ Set.Icc t0 t, 0 < V τ) →
        (V t) ^ (1 - rho) ≤ (V t0) ^ (1 - rho) - q * (1 - rho) * (t - t0)) ∧
      (∀ T > t0, ∀ᵐ t ∂volume.restrict (Set.Icc t0 T), deriv V t ≤ -q * (V t) ^ rho) ∧
      {t : ℝ | t0 ≤ t ∧ V t = 0}.Nonempty ∧
      t0 ≤ hittingTimeZero t0 V ∧
      hittingTimeZero t0 V ≤ finiteTimeSettlingBound t0 (V t0) q rho ∧
      V (hittingTimeZero t0 V) = 0 ∧
      (∀ t ≥ hittingTimeZero t0 V, V t = 0) ∧
      (∀ t ≥ finiteTimeSettlingBound t0 (V t0) q rho, V t = 0) := by
  have hpart_a : ∀ t ≥ t0, (∀ τ ∈ Set.Icc t0 t, 0 < V τ) →
      (V t) ^ (1 - rho) ≤ (V t0) ^ (1 - rho) - q * (1 - rho) * (t - t0) := fun t ht hpos ↦ by
    rcases ht.eq_or_lt with rfl | hlt
    · simp
    · exact rpow_one_sub_le_of_ac_deriv_le ht hrho1 (hV_ac t hlt) hpos (hderiv t hlt)
  have hcont : ContinuousOn V (Set.Ici t0) := fun t (ht : t0 ≤ t) ↦ by
    have hlt : t0 < t + 1 := by linarith
    have hc := (hV_ac (t + 1) hlt).continuousOn hlt.le t ⟨ht, by linarith⟩
    have hmem : Set.Icc t0 (t + 1) ∈ 𝓝[Set.Ici t0] t :=
      Filter.mem_of_superset
        (Filter.inter_mem self_mem_nhdsWithin (nhdsWithin_le_nhds (Iio_mem_nhds (by linarith))))
        (fun s (hs : s ∈ Set.Ici t0 ∩ Set.Iio (t + 1)) ↦ ⟨hs.1, hs.2.le⟩)
    exact hc.mono_of_mem_nhdsWithin hmem
  obtain ⟨hS_ne, hth_ge, hth_le, hth_zero⟩ :=
    hittingTimeZero_le_of_rpow_decay hq hrho1 hcont hV_nn hpart_a
  have hderiv_uncond : ∀ T > t0, ∀ᵐ s ∂volume.restrict (Set.Icc t0 T),
      deriv V s ≤ -q * (V s) ^ rho := by
    intro T hT
    have hae_t0 : ∀ᵐ s : ℝ, s ≠ t0 := by simp [ae_iff, measure_singleton]
    have hae_T : ∀ᵐ s : ℝ, s ≠ T := by simp [ae_iff, measure_singleton]
    filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hae_t0,
      ae_restrict_of_ae hae_T, hderiv T hT] with s hs hst0 hsT hineq
    rcases (hV_nn s hs.1).eq_or_lt with hVs0 | hVs_pos
    · have hmin : IsLocalMin V s := by
        filter_upwards [Ioo_mem_nhds (lt_of_le_of_ne hs.1 hst0.symm) (lt_of_le_of_ne hs.2 hsT)]
          with r hr
        exact hVs0.symm.trans_le (hV_nn r hr.1.le)
      rw [hmin.deriv_eq_zero, ← hVs0, Real.zero_rpow hrho0.ne', mul_zero]
    · exact hineq hVs_pos
  have hstay : ∀ t ≥ hittingTimeZero t0 V, V t = 0 := fun t ht ↦ by
    rcases ht.eq_or_lt with rfl | hlt
    · exact hth_zero
    · have ht0_lt : t0 < t := lt_of_le_of_lt hth_ge hlt
      have hac_sub := (hV_ac t ht0_lt).mono hth_ge hlt.le le_rfl
      have hsub_ae : ∀ᵐ s ∂volume.restrict (Set.Icc (hittingTimeZero t0 V) t), deriv V s ≤ 0 := by
        filter_upwards [ae_restrict_mem measurableSet_Icc,
          ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_left hth_ge)
            (hderiv_uncond t ht0_lt)] with s hs hineq
        exact hineq.trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hq.le)
          (Real.rpow_nonneg (hV_nn s (hth_ge.trans hs.1)) rho))
      have hle0 := ODE.antitone_of_isAbsolutelyContinuousOn_ae_deriv_nonpos hlt.le hac_sub hsub_ae
      exact le_antisymm (hth_zero ▸ hle0) (hV_nn t ht0_lt.le)
  exact ⟨hpart_a, hderiv_uncond, hS_ne, hth_ge, hth_le, hth_zero, hstay,
    fun t ht ↦ hstay t (hth_le.trans ht)⟩

/-- **Finite-time Lyapunov stability lemma (classical `HasDerivAt` form)**: if `V : ℝ → ℝ` is
continuous and nonnegative on `Set.Ici t0` and satisfies `HasDerivAt V (V' t) t` with
`V' t ≤ -q * (V t) ^ rho` wherever `0 < V t` (`0 < q`, `rho < 1`), then `V` reaches zero at
`hittingTimeZero t0 V ≤ finiteTimeSettlingBound t0 (V t0) q rho` and remains zero thereafter. -/
theorem finite_time_zero_of_hasDerivAt_le {V V' : ℝ → ℝ} {t0 q rho : ℝ}
    (hq : 0 < q) (hrho1 : rho < 1)
    (hV_cont : ContinuousOn V (Set.Ici t0)) (hV_nn : ∀ t ≥ t0, 0 ≤ V t)
    (hderiv : ∀ t ≥ t0, 0 < V t → HasDerivAt V (V' t) t ∧ V' t ≤ -q * (V t) ^ rho) :
    (∀ u t, t0 ≤ u → u ≤ t → (∀ τ ∈ Set.Icc u t, 0 < V τ) →
        (V t) ^ (1 - rho) ≤ (V u) ^ (1 - rho) - q * (1 - rho) * (t - u)) ∧
      {t : ℝ | t0 ≤ t ∧ V t = 0}.Nonempty ∧
      t0 ≤ hittingTimeZero t0 V ∧
      hittingTimeZero t0 V ≤ finiteTimeSettlingBound t0 (V t0) q rho ∧
      V (hittingTimeZero t0 V) = 0 ∧
      (∀ t ≥ hittingTimeZero t0 V, V t = 0) ∧
      (∀ t ≥ finiteTimeSettlingBound t0 (V t0) q rho, V t = 0) := by
  have h1rho : 0 < 1 - rho := sub_pos.mpr hrho1
  have hpart_a : ∀ u t, t0 ≤ u → u ≤ t → (∀ τ ∈ Set.Icc u t, 0 < V τ) →
      (V t) ^ (1 - rho) ≤ (V u) ^ (1 - rho) - q * (1 - rho) * (t - u) := by
    intro u t hu hut hpos
    rcases hut.eq_or_lt with rfl | hlt
    · simp
    · let W : ℝ → ℝ := fun τ ↦ (V τ) ^ (1 - rho)
      let W' : ℝ → ℝ := fun τ ↦ V' τ * (1 - rho) * (V τ) ^ (1 - rho - 1)
      have hsub : Set.Icc u t ⊆ Set.Ici t0 := fun s hs ↦ hu.trans hs.1
      have hW_cont : ContinuousOn W (Set.Icc u t) :=
        (hV_cont.mono hsub).rpow_const fun _ _ ↦ Or.inr h1rho.le
      have hW_deriv : ∀ τ ∈ Set.Ioo u t, HasDerivAt W (W' τ) τ := fun τ hτ ↦ by
        have hVτ : 0 < V τ := hpos τ (Ioo_subset_Icc_self hτ)
        exact (hderiv τ (hu.trans hτ.1.le) hVτ).1.rpow_const (Or.inl hVτ.ne')
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope W W' hlt hW_cont hW_deriv
      have hVc : 0 < V c := hpos c (Ioo_subset_Icc_self hc)
      have hc_le : W' c ≤ -q * (1 - rho) := by
        dsimp only [W']
        rw [show 1 - rho - 1 = -rho by ring]
        have hneg_rpow : 0 < (V c) ^ (-rho) := Real.rpow_pos_of_pos hVc (-rho)
        calc V' c * (1 - rho) * (V c) ^ (-rho)
            ≤ (-q * (V c) ^ rho) * (1 - rho) * (V c) ^ (-rho) := by
              gcongr; exact (hderiv c (hu.trans hc.1.le) hVc).2
          _ = -q * (1 - rho) * ((V c) ^ rho * (V c) ^ (-rho)) := by ring
          _ = -q * (1 - rho) := by
              rw [← Real.rpow_add hVc, add_neg_cancel, Real.rpow_zero, mul_one]
      have hmul := (div_le_iff₀ (sub_pos.mpr hlt)).mp (hslope ▸ hc_le)
      dsimp only [W] at hmul; linarith
  obtain ⟨hS_ne, hth_ge, hth_le, hth_zero⟩ :=
    hittingTimeZero_le_of_rpow_decay hq hrho1 hV_cont hV_nn (fun t ht ↦ hpart_a t0 t le_rfl ht)
  have hstay : ∀ t ≥ hittingTimeZero t0 V, V t = 0 := fun t ht ↦ by
    by_contra hne
    have hVt_pos : 0 < V t := lt_of_le_of_ne (hV_nn t (hth_ge.trans ht)) (Ne.symm hne)
    let Z : Set ℝ := Set.Icc (hittingTimeZero t0 V) t ∩ V ⁻¹' {0}
    have hZ_ne : Z.Nonempty := ⟨hittingTimeZero t0 V, ⟨le_rfl, ht⟩, hth_zero⟩
    have hZ_bdd : BddAbove Z := ⟨t, fun _ h ↦ h.1.2⟩
    have hsub_th : Set.Icc (hittingTimeZero t0 V) t ⊆ Set.Ici t0 := fun _ hs ↦ hth_ge.trans hs.1
    have hZ_closed : IsClosed Z :=
      (hV_cont.mono hsub_th).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
    let s : ℝ := sSup Z
    have hs_mem : s ∈ Z := by rw [← hZ_closed.closure_eq]; exact csSup_mem_closure hZ_ne hZ_bdd
    have hst : s < t := lt_of_le_of_ne hs_mem.1.2 fun hEq ↦ hne (hEq ▸ hs_mem.2)
    let uSeq : ℕ → ℝ := fun n ↦ s + (t - s) / ((n : ℝ) + 2)
    have hu_mem : ∀ n, uSeq n ∈ Set.Ioo s t := fun n ↦ by
      have hts : 0 < t - s := sub_pos.mpr hst
      have hn2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      exact ⟨by dsimp [uSeq]; linarith [div_pos hts (zero_lt_one.trans hn2)],
        by dsimp [uSeq]; linarith [(div_lt_self hts hn2)]⟩
    have hseq_le : ∀ n, (V t) ^ (1 - rho) ≤ (V (uSeq n)) ^ (1 - rho) := fun n ↦ by
      have hu := hu_mem n
      have hpos_ut : ∀ τ ∈ Set.Icc (uSeq n) t, 0 < V τ := fun τ hτ ↦ by
        have hτ_t0 : t0 ≤ τ := hth_ge.trans (hs_mem.1.1.trans (hu.1.le.trans hτ.1))
        refine lt_of_le_of_ne (hV_nn τ hτ_t0) fun h0 ↦ ?_
        have hτ_Z : τ ∈ Z := ⟨⟨hs_mem.1.1.trans (hu.1.le.trans hτ.1), hτ.2⟩, h0.symm⟩
        linarith [le_csSup hZ_bdd hτ_Z, hu.1, hτ.1]
      have hdec := hpart_a (uSeq n) t (hth_ge.trans (hs_mem.1.1.trans hu.1.le)) hu.2.le hpos_ut
      linarith [mul_nonneg (mul_pos hq h1rho).le (sub_pos.mpr hu.2).le]
    have hu_tendsto : Tendsto uSeq atTop (𝓝[Set.Ici t0] s) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦
        hth_ge.trans (hs_mem.1.1.trans (hu_mem n).1.le)⟩
      have hdiv : Tendsto (fun n : ℕ ↦ (t - s) / ((n : ℝ) + 2)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop
          ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_add tendsto_const_nhds)
      simpa [uSeq] using tendsto_const_nhds.add hdiv
    have hV_lim : Tendsto (fun n ↦ (V (uSeq n)) ^ (1 - rho)) atTop (𝓝 0) := by
      have hVs : Tendsto (fun n ↦ V (uSeq n)) atTop (𝓝 0) := by
        have h1 : Tendsto (V ∘ uSeq) atTop (𝓝 (V s)) :=
          (hV_cont s (hth_ge.trans hs_mem.1.1)).tendsto.comp hu_tendsto
        rwa [hs_mem.2] at h1
      simpa [Real.zero_rpow h1rho.ne'] using hVs.rpow_const (Or.inr h1rho.le)
    have hle0 : (V t) ^ (1 - rho) ≤ 0 := ge_of_tendsto hV_lim (Eventually.of_forall hseq_le)
    exact not_lt_of_ge hle0 (Real.rpow_pos_of_pos hVt_pos (1 - rho))
  exact ⟨hpart_a, hS_ne, hth_ge, hth_le, hth_zero, hstay, fun t ht ↦ hstay t (hth_le.trans ht)⟩

end Papers.arxiv_2610_35613
