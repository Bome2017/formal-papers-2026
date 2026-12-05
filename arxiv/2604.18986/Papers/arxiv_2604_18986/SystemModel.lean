module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Ntontin, Symeon Chatzinotas,
   "A Tight Channel-Capacity Lower Bound for the Simultaneous Wireless Information and Power
   Transfer Integrated Receiver", arXiv:2604.18986 (v1), https://arxiv.org/abs/2604.18986v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# SWIPT Integrated Receiver System Model and Rectifier Nonlinearity (arXiv:2604.18986v1)

This module formalizes the physical system model, Friis free-space path-loss equation, Schottky
diode current–voltage characteristic curve, 4th-order Maclaurin/Taylor expansion, even-order DC
rectifier polynomial, and Table I simulation parameter benchmark of Sections I–II of
*A Tight Channel-Capacity Lower Bound for the Simultaneous Wireless Information and Power Transfer
Integrated Receiver* (`arXiv:2604.18986v1`, Ntontin & Chatzinotas, 2026).

## Main declarations

* `Papers.arxiv_2604_18986.SwiptParams`, `Papers.arxiv_2604_18986.SwiptParams.Pos`:
  physical link, LNA, Schottky diode, thermal-noise, and rectifier-noise parameters.
* `Papers.arxiv_2604_18986.diodeCurrent`, `Papers.arxiv_2604_18986.iteratedDeriv_diodeCurrent`,
  `Papers.arxiv_2604_18986.diodeTaylorPoly`,
  `Papers.arxiv_2604_18986.diodeTaylorPoly_eq_maclaurinSum`: Shockley–Schottky diode $i_d - v_d$
  characteristic (Eq. (1)) and its exact $N$-th order Maclaurin polynomial.
* `Papers.arxiv_2604_18986.diodeCoeff`, `Papers.arxiv_2604_18986.k2`,
  `Papers.arxiv_2604_18986.k4`, `Papers.arxiv_2604_18986.evenPart_diodeTaylorPoly_four`:
  rectification coefficients $k_2, k_4$ (repaired Eq. (5) indices $i = 2, 4$) and extraction of
  the even-order DC polynomial from the 4th-order Taylor approximation.
* `Papers.arxiv_2604_18986.friisRxPower`, `Papers.arxiv_2604_18986.thermalNoisePower`,
  `Papers.arxiv_2604_18986.rectifierResponse4`, `Papers.arxiv_2604_18986.rectifierBaseband4`,
  `Papers.arxiv_2604_18986.rectifierBaseband2`,
  `Papers.arxiv_2604_18986.rectifierBaseband2_lt_baseband4`: Friis propagation law (Eq. (3)),
  4th-order baseband channel model (Eqs. (2) and (4)), and 2nd-order vs. 4th-order comparison.
* `Papers.arxiv_2604_18986.tableOneParams`, `Papers.arxiv_2604_18986.tableOneParams_pos`,
  `Papers.arxiv_2604_18986.diodeCoeff_four_ne_one_tableOne`: Table I parameter benchmark and
  counterexample to the printed index range $i = 1, 2$ in Eq. (5).

## Source correspondence

* Compiled source `WPTCE_2026_Submission_without_ACK.tex`
  (`arXiv:2604.18986v1`), Section I (Eqs. (1)–(2)), Section II (Eqs. (3)–(5)), and Section IV
  (Table I).

## Formalization Notes

* In Eq. (5) (line 366 of `WPTCE_2026_Submission_without_ACK.tex`), the subscript index range for
  $k_i = \frac{i_s R_{\mathrm{ant}}^{i/2}}{i!(n v_t)^i}$ is printed as $i = 1, 2$ instead of
  $i = 2, 4$; `diodeCoeff_four_ne_one_tableOne` refutes $k_4 = k_1$ on Table I parameters.
-/

public section

open Real
open scoped BigOperators

namespace Papers.arxiv_2604_18986

/-! ### 1. Physical link, diode, and noise parameters -/

/-- Physical parameters of the SWIPT integrated receiver link: transmit power `txPower` ($P_t$),
antenna gains `txGain` ($G_t$) and `rxGain` ($G_r$), carrier wavelength `wavelength` ($\lambda$),
link distance `distance` ($d$), LNA gain `lnaGain` ($G_{\mathrm{LNA}}$), Schottky saturation current
`satCurrent` ($i_s$), ideality factor `ideality` ($n$), thermal voltage `thermalVoltage` ($v_t$),
antenna impedance `antImpedance` ($R_{\mathrm{ant}}$), Boltzmann constant `boltzmann` ($k_0$),
temperature `temperature` ($T$), bandwidth `bandwidth` ($B$), and rectifier noise variance
`recNoiseVar` ($P_{\mathrm{rec}}$). -/
@[ext]
structure SwiptParams where
  /-- Transmit power $P_t$ (W). -/
  txPower : ℝ
  /-- Linear transmit antenna gain $G_t$. -/
  txGain : ℝ
  /-- Linear receive antenna gain $G_r$. -/
  rxGain : ℝ
  /-- Carrier wavelength $\lambda$ (m). -/
  wavelength : ℝ
  /-- Transmitter–receiver separation distance $d$ (m). -/
  distance : ℝ
  /-- Low-noise amplifier power gain $G_{\mathrm{LNA}}$. -/
  lnaGain : ℝ
  /-- Diode reverse-bias saturation current $i_s$ (A). -/
  satCurrent : ℝ
  /-- Diode ideality factor $n$. -/
  ideality : ℝ
  /-- Thermal voltage $v_t$ (V). -/
  thermalVoltage : ℝ
  /-- Antenna characteristic impedance $R_{\mathrm{ant}}$ ($\Omega$). -/
  antImpedance : ℝ
  /-- Boltzmann's constant $k_0$ (J/K). -/
  boltzmann : ℝ
  /-- Receiver noise temperature $T$ (K). -/
  temperature : ℝ
  /-- Signal bandwidth $B$ (Hz). -/
  bandwidth : ℝ
  /-- Rectifier additive Gaussian noise variance $P_{\mathrm{rec}}$. -/
  recNoiseVar : ℝ

namespace SwiptParams

/-- Positivity of all physical link, circuit, and noise parameters in `SwiptParams`. -/
def Pos (p : SwiptParams) : Prop :=
  0 < p.txPower ∧ 0 < p.txGain ∧ 0 < p.rxGain ∧ 0 < p.wavelength ∧ 0 < p.distance ∧
    0 < p.lnaGain ∧ 0 < p.satCurrent ∧ 0 < p.ideality ∧ 0 < p.thermalVoltage ∧
    0 < p.antImpedance ∧ 0 < p.boltzmann ∧ 0 < p.temperature ∧ 0 < p.bandwidth ∧
    0 < p.recNoiseVar

/-- Unfolding characterization of `SwiptParams.Pos`. -/
@[simp]
theorem pos_iff (p : SwiptParams) :
    p.Pos ↔
      0 < p.txPower ∧ 0 < p.txGain ∧ 0 < p.rxGain ∧ 0 < p.wavelength ∧ 0 < p.distance ∧
        0 < p.lnaGain ∧ 0 < p.satCurrent ∧ 0 < p.ideality ∧ 0 < p.thermalVoltage ∧
        0 < p.antImpedance ∧ 0 < p.boltzmann ∧ 0 < p.temperature ∧ 0 < p.bandwidth ∧
        0 < p.recNoiseVar :=
  Iff.rfl

namespace Pos

lemma txPower {p : SwiptParams} (hp : p.Pos) : 0 < p.txPower := hp.1
lemma txGain {p : SwiptParams} (hp : p.Pos) : 0 < p.txGain := hp.2.1
lemma rxGain {p : SwiptParams} (hp : p.Pos) : 0 < p.rxGain := hp.2.2.1
lemma wavelength {p : SwiptParams} (hp : p.Pos) : 0 < p.wavelength := hp.2.2.2.1
lemma distance {p : SwiptParams} (hp : p.Pos) : 0 < p.distance := hp.2.2.2.2.1
lemma lnaGain {p : SwiptParams} (hp : p.Pos) : 0 < p.lnaGain := hp.2.2.2.2.2.1
lemma satCurrent {p : SwiptParams} (hp : p.Pos) : 0 < p.satCurrent := hp.2.2.2.2.2.2.1
lemma ideality {p : SwiptParams} (hp : p.Pos) : 0 < p.ideality := hp.2.2.2.2.2.2.2.1
lemma thermalVoltage {p : SwiptParams} (hp : p.Pos) : 0 < p.thermalVoltage :=
  hp.2.2.2.2.2.2.2.2.1
lemma antImpedance {p : SwiptParams} (hp : p.Pos) : 0 < p.antImpedance :=
  hp.2.2.2.2.2.2.2.2.2.1
lemma boltzmann {p : SwiptParams} (hp : p.Pos) : 0 < p.boltzmann :=
  hp.2.2.2.2.2.2.2.2.2.2.1
lemma temperature {p : SwiptParams} (hp : p.Pos) : 0 < p.temperature :=
  hp.2.2.2.2.2.2.2.2.2.2.2.1
lemma bandwidth {p : SwiptParams} (hp : p.Pos) : 0 < p.bandwidth :=
  hp.2.2.2.2.2.2.2.2.2.2.2.2.1
lemma recNoiseVar {p : SwiptParams} (hp : p.Pos) : 0 < p.recNoiseVar :=
  hp.2.2.2.2.2.2.2.2.2.2.2.2.2

end Pos

end SwiptParams

/-! ### 2. Schottky diode $i_d - v_d$ curve, Maclaurin expansion, and even-order extraction -/

/-- Shockley–Schottky diode current–voltage characteristic
$i_d(v_d) = i_s (e^{v_d / (n v_t)} - 1)$. -/
noncomputable def diodeCurrent (p : SwiptParams) (v : ℝ) : ℝ :=
  p.satCurrent * (Real.exp (v / (p.ideality * p.thermalVoltage)) - 1)

/-- Definitional unfolding of `diodeCurrent`. -/
theorem diodeCurrent_def (p : SwiptParams) (v : ℝ) :
    diodeCurrent p v = p.satCurrent * (Real.exp (v / (p.ideality * p.thermalVoltage)) - 1) := by
  rfl

private lemma iteratedDeriv_succ_diodeCurrent (p : SwiptParams) (k : ℕ) (v : ℝ) :
    iteratedDeriv (k + 1) (diodeCurrent p) v =
      p.satCurrent / (p.ideality * p.thermalVoltage) ^ (k + 1) *
        Real.exp (v / (p.ideality * p.thermalVoltage)) := by
  set c : ℝ := p.ideality * p.thermalVoltage
  induction k generalizing v with
  | zero =>
    rw [iteratedDeriv_one]
    have hd_exp : HasDerivAt (fun x : ℝ ↦ Real.exp (x / c))
        (Real.exp (v / c) * c⁻¹) v := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id v).mul_const c⁻¹).exp
    have hd0 : HasDerivAt (diodeCurrent p) (p.satCurrent * (Real.exp (v / c) * c⁻¹)) v :=
      (hd_exp.sub_const 1).const_mul p.satCurrent
    rw [hd0.deriv, zero_add, pow_one]
    ring
  | succ k ih =>
    have hfun : iteratedDeriv (k + 1) (diodeCurrent p) =
        fun x : ℝ ↦ p.satCurrent / c ^ (k + 1) * Real.exp (x / c) :=
      funext (ih ·)
    rw [iteratedDeriv_succ, hfun]
    have hd_exp : HasDerivAt (fun x : ℝ ↦ Real.exp (x / c))
        (Real.exp (v / c) * c⁻¹) v := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id v).mul_const c⁻¹).exp
    have hdk : HasDerivAt (fun x : ℝ ↦ p.satCurrent / c ^ (k + 1) * Real.exp (x / c))
        (p.satCurrent / c ^ (k + 1) * (Real.exp (v / c) * c⁻¹)) v :=
      hd_exp.const_mul (p.satCurrent / c ^ (k + 1))
    rw [hdk.deriv, pow_succ]
    ring

/-- Exact $m$-th iterated derivative of `diodeCurrent p` on $\mathbb{R}$: for $m \ge 1$,
$\frac{d^m}{dv^m} i_d(v) = \frac{i_s}{(n v_t)^m} e^{v / (n v_t)}$. -/
theorem iteratedDeriv_diodeCurrent (p : SwiptParams) (m : ℕ) (v : ℝ) :
    iteratedDeriv m (diodeCurrent p) v =
      if m = 0 then diodeCurrent p v
      else p.satCurrent / (p.ideality * p.thermalVoltage) ^ m *
        Real.exp (v / (p.ideality * p.thermalVoltage)) := by
  cases m with
  | zero => simp [iteratedDeriv_zero]
  | succ k => simpa using iteratedDeriv_succ_diodeCurrent p k v

/-- Degree-$N$ Maclaurin polynomial of `diodeCurrent p`:
$T_N(v) = i_s \sum_{m=1}^N \frac{1}{m!} \left(\frac{v}{n v_t}\right)^m$. -/
noncomputable def diodeTaylorPoly (p : SwiptParams) (N : ℕ) (v : ℝ) : ℝ :=
  p.satCurrent * ∑ m ∈ Finset.Icc 1 N, (v / (p.ideality * p.thermalVoltage)) ^ m / (m.factorial : ℝ)

/-- Definitional unfolding of `diodeTaylorPoly`. -/
theorem diodeTaylorPoly_def (p : SwiptParams) (N : ℕ) (v : ℝ) :
    diodeTaylorPoly p N v =
      p.satCurrent * ∑ m ∈ Finset.Icc 1 N,
        (v / (p.ideality * p.thermalVoltage)) ^ m / (m.factorial : ℝ) := by
  rfl

/-- `diodeTaylorPoly p N v` coincides with the standard $N$-th order Maclaurin sum
$\sum_{m=0}^N \frac{i_d^{(m)}(0)}{m!} v^m$. -/
theorem diodeTaylorPoly_eq_maclaurinSum (p : SwiptParams) (N : ℕ) (v : ℝ) :
    diodeTaylorPoly p N v =
      ∑ m ∈ Finset.range (N + 1),
        iteratedDeriv m (diodeCurrent p) 0 / (m.factorial : ℝ) * v ^ m := by
  rw [diodeTaylorPoly_def, Finset.sum_range_succ']
  have h0 : iteratedDeriv 0 (diodeCurrent p) 0 = 0 := by
    simp [iteratedDeriv_diodeCurrent, diodeCurrent]
  rw [h0, zero_div, zero_mul, add_zero, Finset.mul_sum]
  have hIcc : Finset.Icc 1 N = (Finset.range N).map ⟨Nat.succ, Nat.succ_injective⟩ := by
    ext m
    simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨hm1, hmN⟩
      rcases m with _ | k
      · omega
      · exact ⟨k, by omega, rfl⟩
    · rintro ⟨k, hkN, rfl⟩
      exact ⟨by omega, by omega⟩
  rw [hIcc, Finset.sum_map]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp only [Function.Embedding.coeFn_mk, iteratedDeriv_diodeCurrent, Nat.succ_ne_zero, ↓reduceIte,
    zero_div, Real.exp_zero, mul_one, Nat.succ_eq_add_one]
  ring

/-- General $i$-th order rectification coefficient
$k_i = \frac{i_s R_{\mathrm{ant}}^{i/2}}{i! (n v_t)^i}$. -/
noncomputable def diodeCoeff (p : SwiptParams) (i : ℕ) : ℝ :=
  p.satCurrent * p.antImpedance ^ ((i : ℝ) / 2) /
    ((i.factorial : ℝ) * (p.ideality * p.thermalVoltage) ^ i)

/-- Definitional unfolding of `diodeCoeff`. -/
theorem diodeCoeff_def (p : SwiptParams) (i : ℕ) :
    diodeCoeff p i =
      p.satCurrent * p.antImpedance ^ ((i : ℝ) / 2) /
        ((i.factorial : ℝ) * (p.ideality * p.thermalVoltage) ^ i) := by
  rfl

/-- Second-order rectification coefficient $k_2 = \frac{i_s R_{\mathrm{ant}}}{2! (n v_t)^2}$. -/
noncomputable def k2 (p : SwiptParams) : ℝ := diodeCoeff p 2

/-- Fourth-order rectification coefficient $k_4 = \frac{i_s R_{\mathrm{ant}}^2}{4! (n v_t)^4}$. -/
noncomputable def k4 (p : SwiptParams) : ℝ := diodeCoeff p 4

/-- Definitional unfolding of `k2`. -/
theorem k2_def (p : SwiptParams) : k2 p = diodeCoeff p 2 := by rfl

/-- Definitional unfolding of `k4`. -/
theorem k4_def (p : SwiptParams) : k4 p = diodeCoeff p 4 := by rfl

/-- Closed algebraic formula for `k2 p`. -/
theorem k2_eq (p : SwiptParams) :
    k2 p = p.satCurrent * p.antImpedance / (2 * (p.ideality * p.thermalVoltage) ^ 2) := by
  rw [k2_def, diodeCoeff_def]
  norm_num

/-- Closed algebraic formula for `k4 p`. -/
theorem k4_eq (p : SwiptParams) :
    k4 p = p.satCurrent * p.antImpedance ^ 2 / (24 * (p.ideality * p.thermalVoltage) ^ 4) := by
  rw [k4_def, diodeCoeff_def]
  have hpow : p.antImpedance ^ (((4 : ℕ) : ℝ) / 2) = p.antImpedance ^ 2 := by
    norm_num
  rw [hpow]
  norm_num

/-- Positivity of `k2 p` under `p.Pos`. -/
theorem k2_pos {p : SwiptParams} (hp : p.Pos) : 0 < k2 p := by
  rw [k2_eq]
  have his := hp.satCurrent
  have hr := hp.antImpedance
  have hn := hp.ideality
  have hvt := hp.thermalVoltage
  positivity

/-- Positivity of `k4 p` under `p.Pos`. -/
theorem k4_pos {p : SwiptParams} (hp : p.Pos) : 0 < k4 p := by
  rw [k4_eq]
  have his := hp.satCurrent
  have hr := hp.antImpedance
  have hn := hp.ideality
  have hvt := hp.thermalVoltage
  positivity

/-- Extracting the even part of the 4th-order diode Maclaurin polynomial evaluated at voltage
amplitude $\sqrt{R_{\mathrm{ant}}} r$ cancels all odd-order terms ($m = 1, 3$) and produces
$k_2 r^2 + k_4 r^4$. -/
theorem evenPart_diodeTaylorPoly_four {p : SwiptParams} (hr : 0 ≤ p.antImpedance) (r : ℝ) :
    (diodeTaylorPoly p 4 (√p.antImpedance * r) +
        diodeTaylorPoly p 4 (-(√p.antImpedance * r))) / 2 =
      k2 p * r ^ 2 + k4 p * r ^ 4 := by
  rw [diodeTaylorPoly_def, diodeTaylorPoly_def, k2_eq, k4_eq]
  have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [hIcc]
  simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, OfNat.one_ne_ofNat,
    Nat.reduceEqDiff, or_self, not_false_eq_true, Finset.sum_singleton, Nat.factorial_one,
    Nat.cast_one, Nat.factorial_two, Nat.cast_ofNat]
  have hfact3 : ((3 : ℕ).factorial : ℝ) = 6 := by norm_num
  have hfact4 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
  have hsq : √p.antImpedance ^ 2 = p.antImpedance := Real.sq_sqrt hr
  have hpow4 : √p.antImpedance ^ 4 = p.antImpedance ^ 2 := by
    calc √p.antImpedance ^ 4 = (√p.antImpedance ^ 2) ^ 2 := by ring
      _ = p.antImpedance ^ 2 := by rw [hsq]
  rw [hfact3, hfact4]
  have hexpand :
      (p.satCurrent *
          ((√p.antImpedance * r / (p.ideality * p.thermalVoltage)) ^ 1 / 1 +
            ((√p.antImpedance * r / (p.ideality * p.thermalVoltage)) ^ 2 / 2 +
              ((√p.antImpedance * r / (p.ideality * p.thermalVoltage)) ^ 3 / 6 +
                (√p.antImpedance * r / (p.ideality * p.thermalVoltage)) ^ 4 / 24))) +
        p.satCurrent *
          ((-(√p.antImpedance * r) / (p.ideality * p.thermalVoltage)) ^ 1 / 1 +
            ((-(√p.antImpedance * r) / (p.ideality * p.thermalVoltage)) ^ 2 / 2 +
              ((-(√p.antImpedance * r) / (p.ideality * p.thermalVoltage)) ^ 3 / 6 +
                (-(√p.antImpedance * r) / (p.ideality * p.thermalVoltage)) ^ 4 / 24)))) / 2 =
      p.satCurrent * √p.antImpedance ^ 2 / (2 * (p.ideality * p.thermalVoltage) ^ 2) * r ^ 2 +
        p.satCurrent * √p.antImpedance ^ 4 / (24 * (p.ideality * p.thermalVoltage) ^ 4) *
          r ^ 4 := by
    ring
  rw [hexpand, hsq, hpow4]

/-! ### 3. Friis path loss and 4th-order vs. 2nd-order rectifier baseband models -/

/-- Friis free-space received RF power
$P_r = P_t G_t G_r \left(\frac{\lambda}{4\pi d}\right)^2$. -/
noncomputable def friisRxPower (p : SwiptParams) : ℝ :=
  p.txPower * p.txGain * p.rxGain * (p.wavelength / (4 * Real.pi * p.distance)) ^ 2

/-- Definitional unfolding of `friisRxPower`. -/
theorem friisRxPower_def (p : SwiptParams) :
    friisRxPower p =
      p.txPower * p.txGain * p.rxGain * (p.wavelength / (4 * Real.pi * p.distance)) ^ 2 := by
  rfl

/-- Positivity of `friisRxPower p` under `p.Pos`. -/
theorem friisRxPower_pos {p : SwiptParams} (hp : p.Pos) : 0 < friisRxPower p := by
  rw [friisRxPower_def]
  have hpt := hp.txPower
  have hgt := hp.txGain
  have hgr := hp.rxGain
  have hlam := hp.wavelength
  have hd := hp.distance
  have hpi := Real.pi_pos
  positivity

/-- Antenna thermal noise variance $P_{\mathrm{th}} = k_0 T B$. -/
noncomputable def thermalNoisePower (p : SwiptParams) : ℝ :=
  p.boltzmann * p.temperature * p.bandwidth

/-- Definitional unfolding of `thermalNoisePower`. -/
theorem thermalNoisePower_def (p : SwiptParams) :
    thermalNoisePower p = p.boltzmann * p.temperature * p.bandwidth := by
  rfl

/-- Positivity of `thermalNoisePower p` under `p.Pos`. -/
theorem thermalNoisePower_pos {p : SwiptParams} (hp : p.Pos) : 0 < thermalNoisePower p := by
  rw [thermalNoisePower_def]
  have hk0 := hp.boltzmann
  have hT := hp.temperature
  have hB := hp.bandwidth
  positivity

/-- Full 4th-order nonlinear rectifier DC output in terms of normalized transmit symbol
$x \in \mathbb{C}$, antenna thermal noise $n_{\mathrm{th}} \in \mathbb{C}$, and rectifier noise
$n_{\mathrm{rec}} \in \mathbb{R}$. -/
noncomputable def rectifierResponse4 (p : SwiptParams) (x nTh : ℂ) (nRec : ℝ) : ℝ :=
  k2 p * ‖(√(p.lnaGain * friisRxPower p) : ℂ) * x + (√p.lnaGain : ℂ) * nTh‖ ^ 2 +
    k4 p * ‖(√(p.lnaGain * friisRxPower p) : ℂ) * x + (√p.lnaGain : ℂ) * nTh‖ ^ 4 + nRec

/-- Definitional unfolding of `rectifierResponse4`. -/
theorem rectifierResponse4_def (p : SwiptParams) (x nTh : ℂ) (nRec : ℝ) :
    rectifierResponse4 p x nTh nRec =
      k2 p * ‖(√(p.lnaGain * friisRxPower p) : ℂ) * x + (√p.lnaGain : ℂ) * nTh‖ ^ 2 +
        k4 p * ‖(√(p.lnaGain * friisRxPower p) : ℂ) * x + (√p.lnaGain : ℂ) * nTh‖ ^ 4 +
        nRec := by
  rfl

/-- Baseband-scaled 4th-order rectifier DC output
$y_{\mathrm{DC}} = k_2 |\tilde{x} + \tilde{n}_{\mathrm{th}}|^2 +
k_4 |\tilde{x} + \tilde{n}_{\mathrm{th}}|^4 + n_{\mathrm{rec}}$. -/
noncomputable def rectifierBaseband4 (p : SwiptParams) (xTilde nThTilde : ℂ) (nRec : ℝ) : ℝ :=
  k2 p * ‖xTilde + nThTilde‖ ^ 2 + k4 p * ‖xTilde + nThTilde‖ ^ 4 + nRec

/-- Definitional unfolding of `rectifierBaseband4`. -/
theorem rectifierBaseband4_def (p : SwiptParams) (xTilde nThTilde : ℂ) (nRec : ℝ) :
    rectifierBaseband4 p xTilde nThTilde nRec =
      k2 p * ‖xTilde + nThTilde‖ ^ 2 + k4 p * ‖xTilde + nThTilde‖ ^ 4 + nRec := by
  rfl

/-- Simplified 2nd-order rectifier DC output
$y_{\mathrm{DC}}^{(2)} = k_2 |\tilde{x} + \tilde{n}_{\mathrm{th}}|^2 + n_{\mathrm{rec}}$. -/
noncomputable def rectifierBaseband2 (p : SwiptParams) (xTilde nThTilde : ℂ) (nRec : ℝ) : ℝ :=
  k2 p * ‖xTilde + nThTilde‖ ^ 2 + nRec

/-- Definitional unfolding of `rectifierBaseband2`. -/
theorem rectifierBaseband2_def (p : SwiptParams) (xTilde nThTilde : ℂ) (nRec : ℝ) :
    rectifierBaseband2 p xTilde nThTilde nRec =
      k2 p * ‖xTilde + nThTilde‖ ^ 2 + nRec := by
  rfl

/-- Equivalence of `rectifierResponse4` and `rectifierBaseband4` under the substitution
$\tilde{x} = \sqrt{G_{\mathrm{LNA}} P_r} x$ and
$\tilde{n}_{\mathrm{th}} = \sqrt{G_{\mathrm{LNA}}} n_{\mathrm{th}}$. -/
theorem rectifierResponse4_eq_baseband4 (p : SwiptParams) (x nTh : ℂ) (nRec : ℝ) :
    rectifierResponse4 p x nTh nRec =
      rectifierBaseband4 p ((√(p.lnaGain * friisRxPower p) : ℂ) * x)
        ((√p.lnaGain : ℂ) * nTh) nRec := by
  rw [rectifierResponse4_def, rectifierBaseband4_def]

/-- For every realization, the 4th-order rectifier output dominates the 2nd-order truncation by
$k_4 |\tilde{x} + \tilde{n}_{\mathrm{th}}|^4 \ge 0$. -/
theorem rectifierBaseband2_le_baseband4 {p : SwiptParams} (hp : p.Pos)
    (xTilde nThTilde : ℂ) (nRec : ℝ) :
    rectifierBaseband2 p xTilde nThTilde nRec ≤ rectifierBaseband4 p xTilde nThTilde nRec := by
  rw [rectifierBaseband2_def, rectifierBaseband4_def]
  have hk4 := k4_pos hp
  have hextra : 0 ≤ k4 p * ‖xTilde + nThTilde‖ ^ 4 := by positivity
  linarith

/-- Whenever $\tilde{x} + \tilde{n}_{\mathrm{th}} \neq 0$, the 4th-order rectifier output strictly
exceeds the 2nd-order truncation. -/
theorem rectifierBaseband2_lt_baseband4 {p : SwiptParams} (hp : p.Pos)
    {xTilde nThTilde : ℂ} (hne : xTilde + nThTilde ≠ 0) (nRec : ℝ) :
    rectifierBaseband2 p xTilde nThTilde nRec < rectifierBaseband4 p xTilde nThTilde nRec := by
  rw [rectifierBaseband2_def, rectifierBaseband4_def]
  have hk4 := k4_pos hp
  have hnorm : 0 < ‖xTilde + nThTilde‖ := norm_pos_iff.mpr hne
  have hextra : 0 < k4 p * ‖xTilde + nThTilde‖ ^ 4 := by positivity
  linarith

/-! ### 4. Benchmark parameters and rectification index counterexample -/

/-- Physical simulation parameter benchmark with $\lambda = 0.1\,\mathrm{m}$, $d = 10\,\mathrm{m}$,
$P_t = 1\,\mathrm{W}$, $G_t = 20\,\mathrm{dBi} = 100$, $G_r = 3\,\mathrm{dBi} = 10^{3/10}$,
$i_s = 5\,\mu\mathrm{A}$, $n = 1.05$, $v_t = 25.86\,\mathrm{mV}$, $B = 10\,\mathrm{MHz}$,
$T = 300\,\mathrm{K}$, $k_0 = 1.380649 \times 10^{-23}\,\mathrm{J/K}$, and
$P_{\mathrm{rec}} = 10^3 P_{\mathrm{th}}$, parameterized by positive LNA gain `gLna` and antenna
impedance `rAnt`. -/
noncomputable def tableOneParams (gLna rAnt : ℝ) : SwiptParams where
  txPower := 1
  txGain := 100
  rxGain := (10 : ℝ) ^ ((3 : ℝ) / 10)
  wavelength := 1 / 10
  distance := 10
  lnaGain := gLna
  satCurrent := 5e-6
  ideality := 105 / 100
  thermalVoltage := 2586e-5
  antImpedance := rAnt
  boltzmann := 1380649e-29
  temperature := 300
  bandwidth := 1e7
  recNoiseVar := 1e3 * (1380649e-29 * 300 * 1e7)

/-- Definitional unfolding of `tableOneParams`. -/
theorem tableOneParams_def (gLna rAnt : ℝ) :
    tableOneParams gLna rAnt =
      { txPower := 1
        txGain := 100
        rxGain := (10 : ℝ) ^ ((3 : ℝ) / 10)
        wavelength := 1 / 10
        distance := 10
        lnaGain := gLna
        satCurrent := 5e-6
        ideality := 105 / 100
        thermalVoltage := 2586e-5
        antImpedance := rAnt
        boltzmann := 1380649e-29
        temperature := 300
        bandwidth := 1e7
        recNoiseVar := 1e3 * (1380649e-29 * 300 * 1e7) } := by
  rfl

/-- Every benchmark parameter configuration with positive LNA gain `gLna > 0` and antenna impedance
`rAnt > 0` satisfies `SwiptParams.Pos`. -/
theorem tableOneParams_pos {gLna rAnt : ℝ} (hg : 0 < gLna) (hr : 0 < rAnt) :
    (tableOneParams gLna rAnt).Pos := by
  rw [tableOneParams_def, SwiptParams.pos_iff]
  refine ⟨by norm_num, by norm_num, Real.rpow_pos_of_pos (by norm_num) _, by norm_num, by norm_num,
    hg, by norm_num, by norm_num, by norm_num, hr, by norm_num, by norm_num, by norm_num,
    by norm_num⟩

/-- Counterexample showing that on `tableOneParams 50 100`, the index-$1$ coefficient
`diodeCoeff (tableOneParams 50 100) 1` differs from the 4th-order coefficient
`diodeCoeff (tableOneParams 50 100) 4`. -/
theorem diodeCoeff_four_ne_one_tableOne :
    diodeCoeff (tableOneParams 50 100) 4 ≠ diodeCoeff (tableOneParams 50 100) 1 := by
  rw [diodeCoeff_def, diodeCoeff_def, tableOneParams_def]
  have hfact4 : ((4 : ℕ).factorial : ℝ) = 24 := by norm_num
  have hfact1 : ((1 : ℕ).factorial : ℝ) = 1 := by norm_num
  have h100_2 : (100 : ℝ) ^ (((4 : ℕ) : ℝ) / 2) = 10000 := by norm_num
  have h100_half : (100 : ℝ) ^ (((1 : ℕ) : ℝ) / 2) = 10 := by
    norm_num only [Nat.cast_one]
  rw [hfact4, hfact1, h100_2, h100_half]
  norm_num

end Papers.arxiv_2604_18986
