module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mohamed Akrout, Miguel Rodrigo Castellanos,
"Optimality of Bang-Bang Switching for Breaking the Chu Limit via Time-Modulated Matching",
arXiv:2607.23688 (v1), https://arxiv.org/abs/2607.23688v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Probability.GaussianTail.MillsRatio
public import PaperLib.Probability.GaussianTail.InverseTail
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Switching Time Bounds for Direct Antenna Modulation

This module formalizes Section VI ("Bounding the switching time limit for Antenna modulation") of
Mohamed Akrout and Miguel Rodrigo Castellanos, *"Optimality of Bang-Bang Switching for Breaking
the Chu Limit via Time-Modulated Matching"* (`arXiv:2607.23688v1`).

Every antenna acts as an electromagnetic resonator whose reactive near-field amplitude decays
exponentially after excitation removal with time constant `τ_ant = Q / (π f_c)`. To achieve a
target signal-to-interference isolation `S` (in dB) between successive symbols and prevent
inter-symbol interference (ISI) via Direct Antenna Modulation (DAM), the switch transition time
`τ_sw` must be bounded by a fraction `β` of the natural decay time `t_decay`. Substituting the
Chu sphere quality-factor limit `Q = 1 / (k ρ) ^ 3` and the BPSK bit-error-rate (BER) isolation
relation (in terms of `ProbabilityTheory.gaussianQ` and
`ProbabilityTheory.stdNormalUpperQuantile`) yields the maximum allowable switch transition time
as a function of the electrical antenna size and the target BER `P_e`, together with the critical
BER feasibility threshold `P_e < Q(√2)` and its numerical Figure 3 benchmarks.

## Main declarations

* `Papers.arxiv_2607_23688.fieldAmplitude`: Reactive near-field amplitude
  `A(t) = A₀ exp(-t / τ_ant)` during natural resonator decay (Eq. (26)).
* `Papers.arxiv_2607_23688.antennaTimeConstant`: Antenna resonator time constant
  `τ_ant = Q / (π f_c)` (Eq. (27)).
* `Papers.arxiv_2607_23688.exp_neg_div_le_ten_rpow_iff`: Equivalence between the isolation
  threshold inequality `exp(-t_decay / τ_ant) ≤ 10 ^ (-S / 20)` and
  `t_decay ≥ τ_ant ln(10 ^ (S / 20))` (Eq. (28)).
* `Papers.arxiv_2607_23688.decayTime`: Minimum natural field-decay time
  `t_decay = (Q / (π f_c)) ln(10 ^ (S / 20))` for target isolation `S` in dB (Eq. (29)).
* `Papers.arxiv_2607_23688.maxSwitchingTimeFromQ`: Maximum allowable switch transition time
  `(β Q ln(10 ^ (S / 20))) / (π f_c)` in terms of the antenna quality factor `Q` (Eqs. (30)–(31)).
* `Papers.arxiv_2607_23688.chuSphereQ`: Chu limit quality factor `1 / (k ρ) ^ 3` of an
  electrically small antenna of enclosing sphere radius `ρ` and wavenumber `k`.
* `Papers.arxiv_2607_23688.maxSwitchingTimeChu`: Maximum allowable switch transition time
  `(β ln(10 ^ (S / 20))) / (π f_c (k ρ) ^ 3)` under the Chu limit (Eq. (32)).
* `Papers.arxiv_2607_23688.maxSwitchingTimeChu_strictAntiOn_radius`: Miniaturization
  monotonicity showing that smaller antenna radius `ρ` strictly increases the upper bound on the
  switch transition time.
* `Papers.arxiv_2607_23688.bpskIsolationDB`: BPSK isolation requirement
  `S = 10 log₁₀((1 / 2) (Q_inv(P_e))²)` in dB as a function of the target bit error rate `P_e`,
  using `Q_inv = ProbabilityTheory.stdNormalUpperQuantile` (Eq. (33)).
* `Papers.arxiv_2607_23688.maxSwitchingTimeBER`: Maximum allowable switch transition time
  `(β / (2π f_c (k ρ) ^ 3)) ln((1 / 2) (Q_inv(P_e))²)` as a function of the BPSK bit error rate
  `P_e` (Eq. (34)).
* `Papers.arxiv_2607_23688.criticalBERThreshold`: Critical BER threshold `Q(√2)` above which
  the BPSK switching-time bound becomes nonpositive, using `Q = ProbabilityTheory.gaussianQ`.
* `Papers.arxiv_2607_23688.maxSwitchingTimeBER_pos_iff`: Equivalence between positivity of the
  BPSK switching-time bound and `P_e < Q(√2)`.
* `Papers.arxiv_2607_23688.maxSwitchingTimeBER_strictAntiOn_radius` and
  `Papers.arxiv_2607_23688.maxSwitchingTimeBER_strictAntiOn_ber`: Monotonicity of the BPSK
  switching-time bound showing strict increase under smaller antenna radius `ρ` and strict
  decrease under higher target BER `P_e`.
* `Papers.arxiv_2607_23688.criticalBERThreshold_bounds`,
  `Papers.arxiv_2607_23688.stdNormalUpperQuantile_ten_pow_neg_five_bounds`, and
  `Papers.arxiv_2607_23688.fig3_benchmark_ten_pow_neg_five_bounds`: Quantitative Figure 3
  benchmarks establishing `0.078 < Q(√2) < 0.079`, `4.2 < Q_inv(10 ^ (-5)) < 4.3`, and the
  `10` ns / `1` ns transition-time regimes at `P_e = 10 ^ (-5)` for `ρ / λ = 0.02` and `0.08`.
* `Papers.arxiv_2607_23688.fig3_benchmark_pos_and_miniaturization_ratio`: Verification of the
  Figure 3 benchmark (`f_c = 10^9` Hz, `β = 0.25`, `ρ / λ = 0.02` vs. `ρ / λ = 0.08`),
  establishing strict positivity below the critical BER threshold and the exact `64`-fold
  switching-window enlargement from antenna miniaturization.

## Source correspondence

* Section VI, Eq. (26) (`\label{eq:field-resonator}`, line 254):
  `Papers.arxiv_2607_23688.fieldAmplitude`,
  `Papers.arxiv_2607_23688.fieldAmplitude_zero_time`,
  `Papers.arxiv_2607_23688.fieldAmplitude_strictAnti_time`.
* Section VI, Eq. (27) (`\label{eq:tau-ant}`, line 258):
  `Papers.arxiv_2607_23688.antennaTimeConstant`,
  `Papers.arxiv_2607_23688.antennaTimeConstant_pos`.
* Section VI, Eq. (28) (`\label{eq:tdelay}`, line 265):
  `Papers.arxiv_2607_23688.exp_neg_div_le_ten_rpow_iff`.
* Section VI, Eq. (29) (`\label{eq:tdelay2}`, line 269):
  `Papers.arxiv_2607_23688.decayTime`,
  `Papers.arxiv_2607_23688.decayTime_eq_antennaTimeConstant_mul_log`,
  `Papers.arxiv_2607_23688.decayTime_eq_mul_log_ten`,
  `Papers.arxiv_2607_23688.exp_neg_div_le_iff_decayTime_le`.
* Section VI, Eqs. (30)–(31) (`\label{eq:tswitch}`, lines 274–279):
  `Papers.arxiv_2607_23688.maxSwitchingTimeFromQ`,
  `Papers.arxiv_2607_23688.maxSwitchingTimeFromQ_eq_mul_decayTime`,
  `Papers.arxiv_2607_23688.switchingTime_lt_mul_decayTime_iff`.
* Section VI, Eq. (32) and miniaturization scaling (lines 280–285):
  `Papers.arxiv_2607_23688.chuSphereQ`, `Papers.arxiv_2607_23688.maxSwitchingTimeChu`,
  `Papers.arxiv_2607_23688.maxSwitchingTimeFromQ_chuSphereQ`,
  `Papers.arxiv_2607_23688.switchingTime_lt_chu_bound_iff`,
  `Papers.arxiv_2607_23688.maxSwitchingTimeChu_strictAntiOn_radius`.
* Section VI, Eqs. (33)–(34) and critical BER feasibility threshold (lines 286–315):
  `Papers.arxiv_2607_23688.bpskIsolationDB`, `Papers.arxiv_2607_23688.maxSwitchingTimeBER`,
  `Papers.arxiv_2607_23688.maxSwitchingTimeChu_bpskIsolationDB`,
  `Papers.arxiv_2607_23688.switchingTime_lt_bpsk_bound_iff`,
  `Papers.arxiv_2607_23688.criticalBERThreshold`,
  `Papers.arxiv_2607_23688.criticalBERThreshold_mem_Ioo`,
  `Papers.arxiv_2607_23688.log_half_stdNormalUpperQuantile_sq_pos_iff`,
  `Papers.arxiv_2607_23688.sqrt_two_lt_stdNormalUpperQuantile_iff`,
  `Papers.arxiv_2607_23688.maxSwitchingTimeBER_pos_iff`,
  `Papers.arxiv_2607_23688.maxSwitchingTimeBER_nonpos_of_ge_criticalBERThreshold`,
  `Papers.arxiv_2607_23688.maxSwitchingTimeBER_strictAntiOn_radius`,
  `Papers.arxiv_2607_23688.maxSwitchingTimeBER_strictAntiOn_ber`,
  `Papers.arxiv_2607_23688.criticalBERThreshold_bounds`.
* Section VI, Figure 3 (`\label{fig:heatmap-Qchu-excess}`, lines 298–315):
  `Papers.arxiv_2607_23688.stdNormalUpperQuantile_ten_pow_neg_five_bounds`,
  `Papers.arxiv_2607_23688.fig3_benchmark_pos_and_miniaturization_ratio`,
  `Papers.arxiv_2607_23688.fig3_benchmark_ten_pow_neg_five_bounds`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Set

namespace Papers.arxiv_2607_23688

/-! ### Section 1: Field Resonator Decay and Antenna Time Constant -/

/-- Reactive near-field amplitude `A(t) = A₀ * exp(-t / τ_ant)` of an unexcited antenna resonator
with initial amplitude `A₀` and time constant `τ_ant`. -/
noncomputable def fieldAmplitude (A₀ τ_ant t : ℝ) : ℝ :=
  A₀ * Real.exp (-t / τ_ant)

/-- Definitional expansion of `fieldAmplitude`. -/
theorem fieldAmplitude_def (A₀ τ_ant t : ℝ) :
    fieldAmplitude A₀ τ_ant t = A₀ * Real.exp (-t / τ_ant) := by
  rfl

/-- At `t = 0`, the resonator field amplitude equals the initial amplitude `A₀`. -/
@[simp, grind =]
theorem fieldAmplitude_zero_time (A₀ τ_ant : ℝ) :
    fieldAmplitude A₀ τ_ant 0 = A₀ := by
  simp [fieldAmplitude]

/-- The resonator field amplitude remains strictly positive for all times `t` when `0 < A₀`. -/
theorem fieldAmplitude_pos {A₀ τ_ant t : ℝ} (hA₀ : 0 < A₀) :
    0 < fieldAmplitude A₀ τ_ant t :=
  mul_pos hA₀ (Real.exp_pos _)

/-- For positive initial amplitude `A₀` and positive time constant `τ_ant`, the resonator field
amplitude `fieldAmplitude A₀ τ_ant` is strictly decreasing in time `t`. -/
theorem fieldAmplitude_strictAnti_time {A₀ τ_ant : ℝ} (hA₀ : 0 < A₀) (hτ : 0 < τ_ant) :
    StrictAnti (fieldAmplitude A₀ τ_ant) := by
  intro t₁ t₂ ht
  unfold fieldAmplitude
  have hdiv : -t₂ / τ_ant < -t₁ / τ_ant := div_lt_div_of_pos_right (neg_lt_neg ht) hτ
  exact mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr hdiv) hA₀

/-- Antenna resonator time constant `τ_ant = Q / (π * f_c)` for quality factor `Q` and carrier
frequency `f_c`. -/
noncomputable def antennaTimeConstant (Q f_c : ℝ) : ℝ :=
  Q / (Real.pi * f_c)

/-- Definitional expansion of `antennaTimeConstant`. -/
theorem antennaTimeConstant_def (Q f_c : ℝ) :
    antennaTimeConstant Q f_c = Q / (Real.pi * f_c) := by
  rfl

/-- The antenna time constant `antennaTimeConstant Q f_c` is strictly positive for positive
quality factor `Q` and positive carrier frequency `f_c`. -/
theorem antennaTimeConstant_pos {Q f_c : ℝ} (hQ : 0 < Q) (hf : 0 < f_c) :
    0 < antennaTimeConstant Q f_c :=
  div_pos hQ (mul_pos Real.pi_pos hf)

/-! ### Section 2: Isolation Threshold and Minimum Decay Time -/

/-- For a positive antenna time constant `τ_ant`, the normalized field decay factor
`exp(-t_decay / τ_ant)` drops below the dB isolation threshold `10 ^ (-S / 20)` if and only if
`t_decay ≥ τ_ant * ln(10 ^ (S / 20))`. -/
theorem exp_neg_div_le_ten_rpow_iff {t_decay τ_ant S : ℝ} (hτ : 0 < τ_ant) :
    Real.exp (-t_decay / τ_ant) ≤ (10 : ℝ) ^ (-S / 20) ↔
      τ_ant * Real.log ((10 : ℝ) ^ (S / 20)) ≤ t_decay := by
  have h10 : (0 : ℝ) < 10 := by norm_num
  have hpow_pos : 0 < (10 : ℝ) ^ (-S / 20) := Real.rpow_pos_of_pos h10 (-S / 20)
  have hlog : Real.log ((10 : ℝ) ^ (-S / 20)) = -Real.log ((10 : ℝ) ^ (S / 20)) := by
    rw [Real.log_rpow h10, Real.log_rpow h10]
    ring
  rw [← Real.exp_log hpow_pos, hlog, Real.exp_le_exp, div_le_iff₀ hτ]
  constructor <;> intro h <;> linarith

/-- Minimum natural decay time `t_decay = (Q / (π * f_c)) * ln(10 ^ (S / 20))` required for the
antenna near-field amplitude to attenuate by `S` dB. -/
noncomputable def decayTime (Q f_c S : ℝ) : ℝ :=
  (Q / (Real.pi * f_c)) * Real.log ((10 : ℝ) ^ (S / 20))

/-- Definitional expansion of `decayTime`. -/
theorem decayTime_def (Q f_c S : ℝ) :
    decayTime Q f_c S = (Q / (Real.pi * f_c)) * Real.log ((10 : ℝ) ^ (S / 20)) := by
  rfl

/-- The minimum decay time `decayTime Q f_c S` factors as the antenna time constant multiplied by
`ln(10 ^ (S / 20))`. -/
theorem decayTime_eq_antennaTimeConstant_mul_log (Q f_c S : ℝ) :
    decayTime Q f_c S = antennaTimeConstant Q f_c * Real.log ((10 : ℝ) ^ (S / 20)) := by
  rfl

/-- Explicit algebraic form of `decayTime Q f_c S` after expanding `ln(10 ^ (S / 20))`. -/
theorem decayTime_eq_mul_log_ten (Q f_c S : ℝ) :
    decayTime Q f_c S = (Q * S * Real.log 10) / (20 * Real.pi * f_c) := by
  unfold decayTime
  rw [Real.log_rpow (by norm_num : (0 : ℝ) < 10)]
  ring

/-- For positive quality factor `Q` and positive carrier frequency `f_c`, the natural decay factor
with time constant `antennaTimeConstant Q f_c` is at most `10 ^ (-S / 20)` if and only if
`decayTime Q f_c S ≤ t_decay`. -/
theorem exp_neg_div_le_iff_decayTime_le {Q f_c S t_decay : ℝ} (hQ : 0 < Q) (hf : 0 < f_c) :
    Real.exp (-t_decay / antennaTimeConstant Q f_c) ≤ (10 : ℝ) ^ (-S / 20) ↔
      decayTime Q f_c S ≤ t_decay := by
  rw [exp_neg_div_le_ten_rpow_iff (antennaTimeConstant_pos hQ hf),
    decayTime_eq_antennaTimeConstant_mul_log]

/-! ### Section 3: Switching Time Upper Bounds and Miniaturization Scaling -/

/-- Upper bound `(β * Q * ln(10 ^ (S / 20))) / (π * f_c)` on the switch transition time `τ_sw` for
fractional symbol occupancy `β`, quality factor `Q`, carrier frequency `f_c`, and isolation
requirement `S` in dB. -/
noncomputable def maxSwitchingTimeFromQ (β Q f_c S : ℝ) : ℝ :=
  (β * Q * Real.log ((10 : ℝ) ^ (S / 20))) / (Real.pi * f_c)

/-- Definitional expansion of `maxSwitchingTimeFromQ`. -/
theorem maxSwitchingTimeFromQ_def (β Q f_c S : ℝ) :
    maxSwitchingTimeFromQ β Q f_c S =
      (β * Q * Real.log ((10 : ℝ) ^ (S / 20))) / (Real.pi * f_c) := by
  rfl

/-- The quality-factor switching time bound `maxSwitchingTimeFromQ β Q f_c S` equals `β` times the
natural decay time `decayTime Q f_c S`. -/
theorem maxSwitchingTimeFromQ_eq_mul_decayTime (β Q f_c S : ℝ) :
    maxSwitchingTimeFromQ β Q f_c S = β * decayTime Q f_c S := by
  unfold maxSwitchingTimeFromQ decayTime
  ring

/-- The switch transition time `τ_sw` is strictly less than `β * decayTime Q f_c S` if and only if
it is strictly less than `maxSwitchingTimeFromQ β Q f_c S`. -/
theorem switchingTime_lt_mul_decayTime_iff (τ_sw β Q f_c S : ℝ) :
    τ_sw < β * decayTime Q f_c S ↔ τ_sw < maxSwitchingTimeFromQ β Q f_c S := by
  rw [maxSwitchingTimeFromQ_eq_mul_decayTime]

/-- Leading Chu-limit quality factor `1 / (k * ρ) ^ 3` for an electrically small antenna of
wavenumber `k` and enclosing sphere radius `ρ`. -/
noncomputable def chuSphereQ (k ρ : ℝ) : ℝ :=
  1 / (k * ρ) ^ 3

/-- Definitional expansion of `chuSphereQ`. -/
theorem chuSphereQ_def (k ρ : ℝ) :
    chuSphereQ k ρ = 1 / (k * ρ) ^ 3 := by
  rfl

/-- Maximum allowable switch transition time `(β * ln(10 ^ (S / 20))) / (π * f_c * (k * ρ) ^ 3)`
obtained by substituting the Chu quality-factor limit `Q = 1 / (k * ρ) ^ 3`. -/
noncomputable def maxSwitchingTimeChu (β f_c k ρ S : ℝ) : ℝ :=
  (β * Real.log ((10 : ℝ) ^ (S / 20))) / (Real.pi * f_c * (k * ρ) ^ 3)

/-- Definitional expansion of `maxSwitchingTimeChu`. -/
theorem maxSwitchingTimeChu_def (β f_c k ρ S : ℝ) :
    maxSwitchingTimeChu β f_c k ρ S =
      (β * Real.log ((10 : ℝ) ^ (S / 20))) / (Real.pi * f_c * (k * ρ) ^ 3) := by
  rfl

/-- Substituting `Q = chuSphereQ k ρ` into `maxSwitchingTimeFromQ` yields
`maxSwitchingTimeChu`. -/
theorem maxSwitchingTimeFromQ_chuSphereQ (β f_c k ρ S : ℝ) :
    maxSwitchingTimeFromQ β (chuSphereQ k ρ) f_c S = maxSwitchingTimeChu β f_c k ρ S := by
  unfold maxSwitchingTimeFromQ chuSphereQ maxSwitchingTimeChu
  ring

/-- Under the Chu quality-factor limit `Q = chuSphereQ k ρ`, the effectiveness condition
`τ_sw < β * decayTime (chuSphereQ k ρ) f_c S` is equivalent to
`τ_sw < maxSwitchingTimeChu β f_c k ρ S`. -/
theorem switchingTime_lt_chu_bound_iff (τ_sw β f_c k ρ S : ℝ) :
    τ_sw < β * decayTime (chuSphereQ k ρ) f_c S ↔ τ_sw < maxSwitchingTimeChu β f_c k ρ S := by
  rw [switchingTime_lt_mul_decayTime_iff, maxSwitchingTimeFromQ_chuSphereQ]

/-- Smaller antenna radius `ρ` strictly increases the Chu switching-time upper bound
`maxSwitchingTimeChu β f_c k ρ S` when `β`, `f_c`, `k`, and `S` are positive. -/
theorem maxSwitchingTimeChu_strictAntiOn_radius {β f_c k S ρ₁ ρ₂ : ℝ}
    (hβ : 0 < β) (hf : 0 < f_c) (hk : 0 < k) (hS : 0 < S) (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂) :
    maxSwitchingTimeChu β f_c k ρ₂ S < maxSwitchingTimeChu β f_c k ρ₁ S := by
  unfold maxSwitchingTimeChu
  have hlog : 0 < Real.log ((10 : ℝ) ^ (S / 20)) := by
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 10)]
    exact mul_pos (div_pos hS (by norm_num)) (Real.log_pos (by norm_num))
  have hnum : 0 < β * Real.log ((10 : ℝ) ^ (S / 20)) := mul_pos hβ hlog
  have hkρ₁ : 0 < k * ρ₁ := mul_pos hk hρ₁
  have hkρ_lt : k * ρ₁ < k * ρ₂ := mul_lt_mul_of_pos_left hρ hk
  have hpow_lt : (k * ρ₁) ^ 3 < (k * ρ₂) ^ 3 :=
    pow_lt_pow_left₀ hkρ_lt hkρ₁.le (by decide : 3 ≠ 0)
  have hden₁ : 0 < Real.pi * f_c * (k * ρ₁) ^ 3 :=
    mul_pos (mul_pos Real.pi_pos hf) (pow_pos hkρ₁ 3)
  have hden_lt : Real.pi * f_c * (k * ρ₁) ^ 3 < Real.pi * f_c * (k * ρ₂) ^ 3 :=
    mul_lt_mul_of_pos_left hpow_lt (mul_pos Real.pi_pos hf)
  exact div_lt_div_of_pos_left hnum hden₁ hden_lt

/-! ### Section 4: Gaussian Q-Function, BPSK BER Bound, and Critical BER Threshold -/

private theorem stdNormalUpperQuantile_pos {p : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) :
    0 < ProbabilityTheory.stdNormalUpperQuantile p := by
  have hp1 : p ∈ Ioo (0 : ℝ) 1 := ⟨hp.1, hp.2.trans (by norm_num)⟩
  rw [ProbabilityTheory.lt_stdNormalUpperQuantile_iff hp1, ProbabilityTheory.gaussianQ_zero]
  exact hp.2

/-- BPSK target isolation requirement `S = 10 * log₁₀((1 / 2) * (Q_inv(P_e))²)` in dB as a
function of the desired bit error rate `P_e`, where
`Q_inv = ProbabilityTheory.stdNormalUpperQuantile` is the inverse standard normal right-tail
function. -/
noncomputable def bpskIsolationDB (P_e : ℝ) : ℝ :=
  10 * Real.logb 10 ((1 / 2 : ℝ) * (ProbabilityTheory.stdNormalUpperQuantile P_e) ^ 2)

/-- Definitional expansion of `bpskIsolationDB`. -/
theorem bpskIsolationDB_def (P_e : ℝ) :
    bpskIsolationDB P_e =
      10 * Real.logb 10 ((1 / 2 : ℝ) * (ProbabilityTheory.stdNormalUpperQuantile P_e) ^ 2) := by
  rfl

/-- Maximum allowable switch transition time
`(β / (2 * π * f_c * (k * ρ) ^ 3)) * ln((1 / 2) * (Q_inv(P_e))²)` expressed as a function of the
BPSK bit error rate `P_e`, where `Q_inv = ProbabilityTheory.stdNormalUpperQuantile`. -/
noncomputable def maxSwitchingTimeBER (β f_c k ρ P_e : ℝ) : ℝ :=
  (β / (2 * Real.pi * f_c * (k * ρ) ^ 3)) *
    Real.log ((1 / 2 : ℝ) * (ProbabilityTheory.stdNormalUpperQuantile P_e) ^ 2)

/-- Definitional expansion of `maxSwitchingTimeBER`. -/
theorem maxSwitchingTimeBER_def (β f_c k ρ P_e : ℝ) :
    maxSwitchingTimeBER β f_c k ρ P_e =
      (β / (2 * Real.pi * f_c * (k * ρ) ^ 3)) *
        Real.log ((1 / 2 : ℝ) * (ProbabilityTheory.stdNormalUpperQuantile P_e) ^ 2) := by
  rfl

/-- Substituting the BPSK isolation requirement `S = bpskIsolationDB P_e` into the Chu
switching-time bound `maxSwitchingTimeChu` yields the BER switching-time bound
`maxSwitchingTimeBER` whenever `ProbabilityTheory.stdNormalUpperQuantile P_e ≠ 0`. -/
theorem maxSwitchingTimeChu_bpskIsolationDB (β f_c k ρ : ℝ) {P_e : ℝ}
    (hPe : ProbabilityTheory.stdNormalUpperQuantile P_e ≠ 0) :
    maxSwitchingTimeChu β f_c k ρ (bpskIsolationDB P_e) =
      maxSwitchingTimeBER β f_c k ρ P_e := by
  rw [maxSwitchingTimeChu_def, bpskIsolationDB_def, maxSwitchingTimeBER_def]
  have harg : 0 < (1 / 2 : ℝ) * (ProbabilityTheory.stdNormalUpperQuantile P_e) ^ 2 :=
    mul_pos (by norm_num) (sq_pos_of_ne_zero hPe)
  have hexp :
      10 * Real.logb 10 ((1 / 2 : ℝ) * (ProbabilityTheory.stdNormalUpperQuantile P_e) ^ 2) / 20 =
        Real.logb 10 ((1 / 2 : ℝ) * (ProbabilityTheory.stdNormalUpperQuantile P_e) ^ 2) *
          (1 / 2 : ℝ) := by
    ring
  rw [hexp, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 10),
    Real.rpow_logb (by norm_num : (0 : ℝ) < 10) (by norm_num : (10 : ℝ) ≠ 1) harg,
    Real.log_rpow harg]
  ring

/-- For any BPSK bit error rate `P_e` with `ProbabilityTheory.stdNormalUpperQuantile P_e ≠ 0`, the
Chu switching-time bound at isolation `bpskIsolationDB P_e` is equivalent to
`τ_sw < maxSwitchingTimeBER β f_c k ρ P_e`. -/
theorem switchingTime_lt_bpsk_bound_iff (τ_sw β f_c k ρ : ℝ) {P_e : ℝ}
    (hPe : ProbabilityTheory.stdNormalUpperQuantile P_e ≠ 0) :
    τ_sw < maxSwitchingTimeChu β f_c k ρ (bpskIsolationDB P_e) ↔
      τ_sw < maxSwitchingTimeBER β f_c k ρ P_e := by
  rw [maxSwitchingTimeChu_bpskIsolationDB β f_c k ρ hPe]

/-- Critical BPSK bit-error-rate threshold `Q(√2)` above which the DAM switching-time upper bound
becomes nonpositive. -/
noncomputable def criticalBERThreshold : ℝ :=
  ProbabilityTheory.gaussianQ (Real.sqrt 2)

/-- Definitional expansion of `criticalBERThreshold`. -/
theorem criticalBERThreshold_def :
    criticalBERThreshold = ProbabilityTheory.gaussianQ (Real.sqrt 2) := by
  rfl

/-- The critical BER threshold `Q(√2)` lies strictly between `0` and `1 / 2`. -/
theorem criticalBERThreshold_mem_Ioo :
    criticalBERThreshold ∈ Ioo (0 : ℝ) (1 / 2) := by
  refine ⟨ProbabilityTheory.gaussianQ_pos (Real.sqrt 2), ?_⟩
  rw [criticalBERThreshold_def, ← ProbabilityTheory.gaussianQ_zero]
  exact ProbabilityTheory.strictAnti_gaussianQ (Real.sqrt_pos.mpr two_pos)

/-- For `P_e ∈ (0, 1 / 2)`, the logarithmic factor
`ln((1 / 2) * (ProbabilityTheory.stdNormalUpperQuantile P_e)²)` in the BPSK switching-time bound
is strictly positive if and only if `√2 < ProbabilityTheory.stdNormalUpperQuantile P_e`. -/
theorem log_half_stdNormalUpperQuantile_sq_pos_iff {P_e : ℝ} (hPe : P_e ∈ Ioo (0 : ℝ) (1 / 2)) :
    0 < Real.log ((1 / 2 : ℝ) * (ProbabilityTheory.stdNormalUpperQuantile P_e) ^ 2) ↔
      Real.sqrt 2 < ProbabilityTheory.stdNormalUpperQuantile P_e := by
  have hQpos : 0 < ProbabilityTheory.stdNormalUpperQuantile P_e := stdNormalUpperQuantile_pos hPe
  have harg : 0 < (1 / 2 : ℝ) * (ProbabilityTheory.stdNormalUpperQuantile P_e) ^ 2 :=
    mul_pos (by norm_num) (sq_pos_of_pos hQpos)
  rw [Real.log_pos_iff harg.le]
  have h1 : (1 : ℝ) < (1 / 2 : ℝ) * (ProbabilityTheory.stdNormalUpperQuantile P_e) ^ 2 ↔
      (Real.sqrt 2) ^ 2 < (ProbabilityTheory.stdNormalUpperQuantile P_e) ^ 2 := by
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    constructor <;> intro h <;> linarith
  rw [h1, sq_lt_sq, abs_of_pos (Real.sqrt_pos.mpr two_pos), abs_of_pos hQpos]

/-- For `P_e ∈ (0, 1)`, the inverse Gaussian `Q`-function exceeds `√2` if and only if `P_e` is
strictly below `criticalBERThreshold = Q(√2)`. -/
theorem sqrt_two_lt_stdNormalUpperQuantile_iff {P_e : ℝ} (hPe : P_e ∈ Ioo (0 : ℝ) 1) :
    Real.sqrt 2 < ProbabilityTheory.stdNormalUpperQuantile P_e ↔
      P_e < criticalBERThreshold := by
  rw [ProbabilityTheory.lt_stdNormalUpperQuantile_iff hPe, criticalBERThreshold_def]

/-- For positive physical parameters `β, f_c, k, ρ > 0` and `P_e ∈ (0, 1 / 2)`, the BPSK
switching-time upper bound `maxSwitchingTimeBER β f_c k ρ P_e` is strictly positive if and only if
`P_e < criticalBERThreshold`. -/
theorem maxSwitchingTimeBER_pos_iff {β f_c k ρ P_e : ℝ}
    (hβ : 0 < β) (hf : 0 < f_c) (hk : 0 < k) (hρ : 0 < ρ)
    (hPe : P_e ∈ Ioo (0 : ℝ) (1 / 2)) :
    0 < maxSwitchingTimeBER β f_c k ρ P_e ↔ P_e < criticalBERThreshold := by
  rw [maxSwitchingTimeBER_def]
  have hcoeff : 0 < β / (2 * Real.pi * f_c * (k * ρ) ^ 3) :=
    div_pos hβ (mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) hf) (pow_pos (mul_pos hk hρ) 3))
  rw [mul_pos_iff_of_pos_left hcoeff, log_half_stdNormalUpperQuantile_sq_pos_iff hPe,
    sqrt_two_lt_stdNormalUpperQuantile_iff ⟨hPe.1, hPe.2.trans (by norm_num)⟩]

/-- When the BPSK bit error rate `P_e ∈ (0, 1 / 2)` is at or above `criticalBERThreshold = Q(√2)`,
the switching-time upper bound `maxSwitchingTimeBER β f_c k ρ P_e` is nonpositive, so no positive
physical switch transition time `0 < τ_sw` can satisfy the BPSK switching-time bound. -/
theorem maxSwitchingTimeBER_nonpos_of_ge_criticalBERThreshold {β f_c k ρ P_e : ℝ}
    (hβ : 0 < β) (hf : 0 < f_c) (hk : 0 < k) (hρ : 0 < ρ)
    (hPe : P_e ∈ Ioo (0 : ℝ) (1 / 2)) (hcrit : criticalBERThreshold ≤ P_e) :
    maxSwitchingTimeBER β f_c k ρ P_e ≤ 0 := by
  by_contra! hpos
  have hlt := (maxSwitchingTimeBER_pos_iff hβ hf hk hρ hPe).mp hpos
  linarith

/-- Smaller antenna radius `ρ` strictly increases the BPSK switching-time upper bound
`maxSwitchingTimeBER β f_c k ρ P_e` when `β`, `f_c`, and `k` are positive and
`P_e ∈ (0, criticalBERThreshold)`. -/
theorem maxSwitchingTimeBER_strictAntiOn_radius {β f_c k P_e ρ₁ ρ₂ : ℝ}
    (hβ : 0 < β) (hf : 0 < f_c) (hk : 0 < k)
    (hPe : P_e ∈ Ioo (0 : ℝ) criticalBERThreshold) (hρ₁ : 0 < ρ₁) (hρ : ρ₁ < ρ₂) :
    maxSwitchingTimeBER β f_c k ρ₂ P_e < maxSwitchingTimeBER β f_c k ρ₁ P_e := by
  have hPe_half : P_e ∈ Ioo (0 : ℝ) (1 / 2) :=
    ⟨hPe.1, hPe.2.trans criticalBERThreshold_mem_Ioo.2⟩
  have hPe_one : P_e ∈ Ioo (0 : ℝ) 1 := ⟨hPe_half.1, hPe_half.2.trans (by norm_num)⟩
  have hlog : 0 < Real.log ((1 / 2 : ℝ) * (ProbabilityTheory.stdNormalUpperQuantile P_e) ^ 2) :=
    (log_half_stdNormalUpperQuantile_sq_pos_iff hPe_half).mpr
      ((sqrt_two_lt_stdNormalUpperQuantile_iff hPe_one).mpr hPe.2)
  have hkρ₁ : 0 < k * ρ₁ := mul_pos hk hρ₁
  have hkρ_lt : k * ρ₁ < k * ρ₂ := mul_lt_mul_of_pos_left hρ hk
  have hpow_lt : (k * ρ₁) ^ 3 < (k * ρ₂) ^ 3 :=
    pow_lt_pow_left₀ hkρ_lt hkρ₁.le (by decide : 3 ≠ 0)
  have hden₁ : 0 < 2 * Real.pi * f_c * (k * ρ₁) ^ 3 :=
    mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) hf) (pow_pos hkρ₁ 3)
  have hden_lt : 2 * Real.pi * f_c * (k * ρ₁) ^ 3 < 2 * Real.pi * f_c * (k * ρ₂) ^ 3 :=
    mul_lt_mul_of_pos_left hpow_lt (mul_pos (mul_pos two_pos Real.pi_pos) hf)
  rw [maxSwitchingTimeBER_def, maxSwitchingTimeBER_def]
  exact mul_lt_mul_of_pos_right (div_lt_div_of_pos_left hβ hden₁ hden_lt) hlog

/-- Tighter (smaller) target bit error rate `P_e` strictly decreases the BPSK switching-time upper
bound `maxSwitchingTimeBER β f_c k ρ P_e` on `P_e ∈ (0, 1 / 2)` when `β`, `f_c`, `k`, and `ρ`
are positive. -/
theorem maxSwitchingTimeBER_strictAntiOn_ber {β f_c k ρ P₁ P₂ : ℝ}
    (hβ : 0 < β) (hf : 0 < f_c) (hk : 0 < k) (hρ : 0 < ρ)
    (hP₁ : 0 < P₁) (hP : P₁ < P₂) (hP₂ : P₂ < 1 / 2) :
    maxSwitchingTimeBER β f_c k ρ P₂ < maxSwitchingTimeBER β f_c k ρ P₁ := by
  have hP₁_Ioo : P₁ ∈ Ioo (0 : ℝ) 1 := ⟨hP₁, (hP.trans hP₂).trans (by norm_num)⟩
  have hP₂_Ioo : P₂ ∈ Ioo (0 : ℝ) 1 := ⟨hP₁.trans hP, hP₂.trans (by norm_num)⟩
  have hq_lt :
      ProbabilityTheory.stdNormalUpperQuantile P₂ <
        ProbabilityTheory.stdNormalUpperQuantile P₁ :=
    ProbabilityTheory.strictAntiOn_stdNormalUpperQuantile hP₁_Ioo hP₂_Ioo hP
  have hq₂_pos : 0 < ProbabilityTheory.stdNormalUpperQuantile P₂ :=
    stdNormalUpperQuantile_pos ⟨hP₁.trans hP, hP₂⟩
  have hsq_lt :
      (ProbabilityTheory.stdNormalUpperQuantile P₂) ^ 2 <
        (ProbabilityTheory.stdNormalUpperQuantile P₁) ^ 2 :=
    pow_lt_pow_left₀ hq_lt hq₂_pos.le (by decide : 2 ≠ 0)
  have harg_pos : 0 < (1 / 2 : ℝ) * (ProbabilityTheory.stdNormalUpperQuantile P₂) ^ 2 :=
    mul_pos (by norm_num) (sq_pos_of_pos hq₂_pos)
  have harg_lt :
      (1 / 2 : ℝ) * (ProbabilityTheory.stdNormalUpperQuantile P₂) ^ 2 <
        (1 / 2 : ℝ) * (ProbabilityTheory.stdNormalUpperQuantile P₁) ^ 2 :=
    mul_lt_mul_of_pos_left hsq_lt (by norm_num)
  have hlog_lt :
      Real.log ((1 / 2 : ℝ) * (ProbabilityTheory.stdNormalUpperQuantile P₂) ^ 2) <
        Real.log ((1 / 2 : ℝ) * (ProbabilityTheory.stdNormalUpperQuantile P₁) ^ 2) :=
    Real.log_lt_log harg_pos harg_lt
  have hcoeff : 0 < β / (2 * Real.pi * f_c * (k * ρ) ^ 3) :=
    div_pos hβ (mul_pos (mul_pos (mul_pos two_pos Real.pi_pos) hf) (pow_pos (mul_pos hk hρ) 3))
  rw [maxSwitchingTimeBER_def, maxSwitchingTimeBER_def]
  exact mul_lt_mul_of_pos_left hlog_lt hcoeff

private theorem nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hderiv : ∀ t : ℝ, HasDerivAt f (f' t) t) (hnonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ f' t)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ f x := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · exact hf0.ge
  · have hcont : ContinuousOn f (Icc 0 x) :=
      fun t _ ↦ (hderiv t).continuousAt.continuousWithinAt
    obtain ⟨c, hc, hc_eq⟩ :=
      exists_hasDerivAt_eq_slope f f' hx_pos hcont (fun t _ ↦ hderiv t)
    have hmul : f x = x * f' c := by
      rw [hc_eq, hf0, sub_zero, sub_zero, mul_div_cancel₀ _ hx_pos.ne']
    rw [hmul]
    exact mul_nonneg hx_pos.le (hnonneg c hc.1.le)

private theorem exp_neg_taylor_bounds {x : ℝ} (hx : 0 ≤ x) :
    1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 - x ^ 5 / 120 ≤ Real.exp (-x) ∧
      Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24 := by
  have hexp_d : ∀ t : ℝ, HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-t)) t := by
    intro t
    refine ((Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_id t).neg).congr_deriv ?_
    ring
  have h1 : ∀ t : ℝ, 0 ≤ Real.exp (-t) - (1 - t) := fun t ↦ by
    linarith [Real.add_one_le_exp (-t)]
  let g₂ : ℝ → ℝ := fun t ↦ (1 - t + t ^ 2 / 2) - Real.exp (-t)
  have hg₂ : ∀ t : ℝ, 0 ≤ t → 0 ≤ g₂ t := by
    intro t ht
    refine nonneg_of_hasDerivAt_nonneg (by dsimp [g₂]; norm_num) (fun u ↦ ?_) (fun u _ ↦ h1 u) ht
    have hd := ((((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).add
      ((hasDerivAt_pow 2 u).div_const 2)).sub (hexp_d u))
    refine hd.congr_deriv ?_
    dsimp
    ring
  let g₃ : ℝ → ℝ := fun t ↦ Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)
  have hg₃ : ∀ t : ℝ, 0 ≤ t → 0 ≤ g₃ t := by
    intro t ht
    refine nonneg_of_hasDerivAt_nonneg (by dsimp [g₃]; norm_num) (fun u ↦ ?_) hg₂ ht
    have hd := (hexp_d u).sub (((((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).add
      ((hasDerivAt_pow 2 u).div_const 2)).sub ((hasDerivAt_pow 3 u).div_const 6)))
    refine hd.congr_deriv ?_
    dsimp [g₂]
    ring
  let g₄ : ℝ → ℝ := fun t ↦ (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24) - Real.exp (-t)
  have hg₄ : ∀ t : ℝ, 0 ≤ t → 0 ≤ g₄ t := by
    intro t ht
    refine nonneg_of_hasDerivAt_nonneg (by dsimp [g₄]; norm_num) (fun u ↦ ?_) hg₃ ht
    have hd := ((((((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).add
      ((hasDerivAt_pow 2 u).div_const 2)).sub ((hasDerivAt_pow 3 u).div_const 6)).add
      ((hasDerivAt_pow 4 u).div_const 24)).sub (hexp_d u))
    refine hd.congr_deriv ?_
    dsimp [g₃]
    ring
  let g₅ : ℝ → ℝ :=
    fun t ↦ Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 - t ^ 5 / 120)
  have hg₅ : ∀ t : ℝ, 0 ≤ t → 0 ≤ g₅ t := by
    intro t ht
    refine nonneg_of_hasDerivAt_nonneg (by dsimp [g₅]; norm_num) (fun u ↦ ?_) hg₄ ht
    have hd := (hexp_d u).sub (((((((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).add
      ((hasDerivAt_pow 2 u).div_const 2)).sub ((hasDerivAt_pow 3 u).div_const 6)).add
      ((hasDerivAt_pow 4 u).div_const 24)).sub ((hasDerivAt_pow 5 u).div_const 120)))
    refine hd.congr_deriv ?_
    dsimp [g₄]
    ring
  exact ⟨sub_nonneg.mp (hg₅ x hx), sub_nonneg.mp (hg₄ x hx)⟩

/-- Quantitative Figure 3 verification of the critical BER threshold `Q(√2) ≈ 0.0786`:
`0.078 < criticalBERThreshold < 0.079`. -/
theorem criticalBERThreshold_bounds :
    0.078 < criticalBERThreshold ∧ criticalBERThreshold < 0.079 := by
  have hcomp := intervalIntegral.integral_comp_mul_left (a := (0 : ℝ)) (b := (1 : ℝ))
    (c := Real.sqrt 2) (fun u : ℝ ↦ Real.exp (-u ^ 2 / 2)) (Real.sqrt_ne_zero'.mpr two_pos)
  have hfun :
      (fun v : ℝ ↦ Real.exp (-(Real.sqrt 2 * v) ^ 2 / 2)) = fun v : ℝ ↦ Real.exp (-v ^ 2) := by
    ext v
    rw [mul_pow, Real.sq_sqrt zero_le_two]
    ring_nf
  rw [hfun, mul_zero, mul_one, smul_eq_mul] at hcomp
  have hs2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr two_pos
  have hint_sub :
      (∫ u in (0 : ℝ)..(Real.sqrt 2), Real.exp (-u ^ 2 / 2)) =
        Real.sqrt 2 * ∫ v in (0 : ℝ)..1, Real.exp (-v ^ 2) := by
    rw [hcomp, ← mul_assoc, mul_inv_cancel₀ hs2_ne, one_mul]
  have hrepr :
      criticalBERThreshold =
        1 / 2 - (Real.sqrt Real.pi)⁻¹ * ∫ v in (0 : ℝ)..1, Real.exp (-v ^ 2) := by
    rw [criticalBERThreshold_def,
      ProbabilityTheory.gaussianQ_eq_half_sub_intervalIntegral (Real.sqrt 2), hint_sub,
      Real.sqrt_mul zero_le_two, mul_inv, mul_comm (Real.sqrt 2)⁻¹ (Real.sqrt Real.pi)⁻¹,
      ← mul_assoc, mul_assoc (Real.sqrt Real.pi)⁻¹ (Real.sqrt 2)⁻¹ (Real.sqrt 2),
      inv_mul_cancel₀ hs2_ne, mul_one]
  let p_lo : ℝ → ℝ := fun v ↦
    1 - v ^ 2 + v ^ 4 / 2 - v ^ 6 / 6 + v ^ 8 / 24 - v ^ 10 / 120
  let p_hi : ℝ → ℝ := fun v ↦ 1 - v ^ 2 + v ^ 4 / 2 - v ^ 6 / 6 + v ^ 8 / 24
  let P_lo : ℝ → ℝ := fun v ↦
    v - v ^ 3 / 3 + v ^ 5 / 10 - v ^ 7 / 42 + v ^ 9 / 216 - v ^ 11 / 1320
  let P_hi : ℝ → ℝ := fun v ↦ v - v ^ 3 / 3 + v ^ 5 / 10 - v ^ 7 / 42 + v ^ 9 / 216
  have hp_lo_int : IntervalIntegrable p_lo volume 0 1 :=
    (by fun_prop : Continuous p_lo).intervalIntegrable 0 1
  have hp_hi_int : IntervalIntegrable p_hi volume 0 1 :=
    (by fun_prop : Continuous p_hi).intervalIntegrable 0 1
  have hexp_int : IntervalIntegrable (fun v : ℝ ↦ Real.exp (-v ^ 2)) volume 0 1 :=
    (by fun_prop : Continuous fun v : ℝ ↦ Real.exp (-v ^ 2)).intervalIntegrable 0 1
  have hint_lo_val : (∫ v in (0 : ℝ)..1, p_lo v) = 31049 / 41580 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := P_lo) (fun v _ ↦ ?_) hp_lo_int]
    · dsimp [P_lo]
      norm_num
    · have hd := ((((((hasDerivAt_id v).sub ((hasDerivAt_pow 3 v).div_const 3)).add
        ((hasDerivAt_pow 5 v).div_const 10)).sub ((hasDerivAt_pow 7 v).div_const 42)).add
        ((hasDerivAt_pow 9 v).div_const 216)).sub ((hasDerivAt_pow 11 v).div_const 1320))
      refine hd.congr_deriv ?_
      dsimp [p_lo]
      ring
  have hint_hi_val : (∫ v in (0 : ℝ)..1, p_hi v) = 5651 / 7560 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := P_hi) (fun v _ ↦ ?_) hp_hi_int]
    · dsimp [P_hi]
      norm_num
    · have hd := (((((hasDerivAt_id v).sub ((hasDerivAt_pow 3 v).div_const 3)).add
        ((hasDerivAt_pow 5 v).div_const 10)).sub ((hasDerivAt_pow 7 v).div_const 42)).add
        ((hasDerivAt_pow 9 v).div_const 216))
      refine hd.congr_deriv ?_
      dsimp [p_hi]
      ring
  have hI_lo : 0.74672 < ∫ v in (0 : ℝ)..1, Real.exp (-v ^ 2) := by
    have hmono := intervalIntegral.integral_mono_on zero_le_one hp_lo_int hexp_int fun v _ ↦ by
      have hb := (exp_neg_taylor_bounds (sq_nonneg v)).1
      dsimp [p_lo]
      have hsq2 : (v ^ 2) ^ 2 = v ^ 4 := by ring
      have hsq3 : (v ^ 2) ^ 3 = v ^ 6 := by ring
      have hsq4 : (v ^ 2) ^ 4 = v ^ 8 := by ring
      have hsq5 : (v ^ 2) ^ 5 = v ^ 10 := by ring
      linarith
    rw [hint_lo_val] at hmono
    linarith
  have hI_hi : (∫ v in (0 : ℝ)..1, Real.exp (-v ^ 2)) < 0.74749 := by
    have hmono := intervalIntegral.integral_mono_on zero_le_one hexp_int hp_hi_int fun v _ ↦ by
      have hb := (exp_neg_taylor_bounds (sq_nonneg v)).2
      dsimp [p_hi]
      have hsq2 : (v ^ 2) ^ 2 = v ^ 4 := by ring
      have hsq3 : (v ^ 2) ^ 3 = v ^ 6 := by ring
      have hsq4 : (v ^ 2) ^ 4 = v ^ 8 := by ring
      linarith
    rw [hint_hi_val] at hmono
    linarith
  have hpi_lb : 1.7724 < Real.sqrt Real.pi := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.7724)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.pi_gt_d4])
  have hpi_ub : Real.sqrt Real.pi < 1.7725 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1.7725)]
    exact Real.sqrt_lt_sqrt Real.pi_pos.le (by linarith [Real.pi_lt_d4])
  have hinv_lb : (1.7725 : ℝ)⁻¹ < (Real.sqrt Real.pi)⁻¹ :=
    inv_strictAnti₀ (Real.sqrt_pos.mpr Real.pi_pos) hpi_ub
  have hinv_ub : (Real.sqrt Real.pi)⁻¹ < (1.7724 : ℝ)⁻¹ :=
    inv_strictAnti₀ (by norm_num) hpi_lb
  have hprod_lb :
      (1.7725 : ℝ)⁻¹ * 0.74672 <
        (Real.sqrt Real.pi)⁻¹ * ∫ v in (0 : ℝ)..1, Real.exp (-v ^ 2) :=
    mul_lt_mul'' hinv_lb hI_lo (by norm_num) (by norm_num)
  have hprod_ub :
      (Real.sqrt Real.pi)⁻¹ * ∫ v in (0 : ℝ)..1, Real.exp (-v ^ 2) <
        (1.7724 : ℝ)⁻¹ * 0.74749 :=
    mul_lt_mul'' hinv_ub hI_hi (by positivity) (by linarith)
  rw [hrepr]
  constructor <;> linarith

/-- Quantitative Figure 3 verification of the BPSK quantile at `P_e = 10 ^ (-5)`:
`4.2 < ProbabilityTheory.stdNormalUpperQuantile (10 ^ (-5 : ℤ)) < 4.3`. -/
theorem stdNormalUpperQuantile_ten_pow_neg_five_bounds :
    4.2 < ProbabilityTheory.stdNormalUpperQuantile (10 ^ (-5 : ℤ)) ∧
      ProbabilityTheory.stdNormalUpperQuantile (10 ^ (-5 : ℤ)) < 4.3 := by
  have hPe : (10 : ℝ) ^ (-5 : ℤ) ∈ Ioo (0 : ℝ) 1 := by norm_num
  have h2pi_lb : (2.5065 : ℝ) < Real.sqrt (2 * Real.pi) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.5065)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [Real.pi_gt_d4])
  have h2pi_ub : Real.sqrt (2 * Real.pi) < 2.5067 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.5067)]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith [Real.pi_lt_d4])
  have hinv2pi_ub : (Real.sqrt (2 * Real.pi))⁻¹ < (2.5065 : ℝ)⁻¹ :=
    inv_strictAnti₀ (by norm_num) h2pi_lb
  have hinv2pi_lb : (2.5067 : ℝ)⁻¹ < (Real.sqrt (2 * Real.pi))⁻¹ :=
    inv_strictAnti₀ (Real.sqrt_pos.mpr (by positivity)) h2pi_ub
  have hexp9_lb : (8095 : ℝ) < Real.exp 9 := by
    have h1 : (2.718 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h9 : (2.718 : ℝ) ^ 9 < (Real.exp 1) ^ 9 :=
      pow_lt_pow_left₀ h1 (by norm_num) (by decide : 9 ≠ 0)
    rw [← Real.exp_nat_mul] at h9
    norm_num at h9
    linarith
  have hexp9_ub : Real.exp 9 < 8104 := by
    have h1 : Real.exp 1 < 2.7183 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h9 : (Real.exp 1) ^ 9 < (2.7183 : ℝ) ^ 9 :=
      pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by decide : 9 ≠ 0)
    rw [← Real.exp_nat_mul] at h9
    norm_num at h9
    linarith
  have hlo : 4.2 < ProbabilityTheory.stdNormalUpperQuantile (10 ^ (-5 : ℤ)) := by
    rw [ProbabilityTheory.lt_stdNormalUpperQuantile_iff hPe]
    have hbirn := ProbabilityTheory.two_mul_gaussianPDFReal_div_sqrt_add_lt_gaussianQ (4.2 : ℝ)
    have hexp018 : (1.1962 : ℝ) ≤ Real.exp 0.18 := by
      have hq := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.18)
      linarith
    have hexp882_ub : Real.exp 8.82 < 6775 := by
      have hmul : Real.exp 8.82 * Real.exp 0.18 = Real.exp 9 := by
        rw [← Real.exp_add]
        norm_num
      have hle : Real.exp 8.82 * 1.1962 ≤ Real.exp 9 := by
        rw [← hmul]
        exact mul_le_mul_of_nonneg_left hexp018 (Real.exp_pos 8.82).le
      linarith
    have hexp_neg882_lb : (6775 : ℝ)⁻¹ < Real.exp (-(4.2 ^ 2 / 2)) := by
      rw [show -(4.2 ^ 2 / 2 : ℝ) = -8.82 by norm_num, Real.exp_neg]
      exact inv_strictAnti₀ (Real.exp_pos 8.82) hexp882_ub
    have hpdf_lb :
        (2.5067 : ℝ)⁻¹ * (6775 : ℝ)⁻¹ < ProbabilityTheory.gaussianPDFReal 0 1 4.2 := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one]
      exact mul_lt_mul'' hinv2pi_lb hexp_neg882_lb (by norm_num) (by norm_num)
    have hrad_ub : Real.sqrt ((4.2 : ℝ) ^ 2 + 4) + 4.2 < 8.852 := by
      have hsq : Real.sqrt ((4.2 : ℝ) ^ 2 + 4) < 4.652 := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4.652)]
        exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
      linarith
    have hfrac_lb :
        (10 : ℝ) ^ (-5 : ℤ) <
          2 * ProbabilityTheory.gaussianPDFReal 0 1 4.2 / (Real.sqrt (4.2 ^ 2 + 4) + 4.2) := by
      have hnum_lb :
          2 * ((2.5067 : ℝ)⁻¹ * (6775 : ℝ)⁻¹) <
            2 * ProbabilityTheory.gaussianPDFReal 0 1 4.2 := by
        linarith
      have hden_pos : 0 < Real.sqrt ((4.2 : ℝ) ^ 2 + 4) + 4.2 := by positivity
      have hdiv_lt :
          2 * ((2.5067 : ℝ)⁻¹ * (6775 : ℝ)⁻¹) / 8.852 <
            2 * ProbabilityTheory.gaussianPDFReal 0 1 4.2 / (Real.sqrt (4.2 ^ 2 + 4) + 4.2) :=
        div_lt_div₀ hnum_lb hrad_ub.le (by positivity) hden_pos
      have hval : (10 : ℝ) ^ (-5 : ℤ) < 2 * ((2.5067 : ℝ)⁻¹ * (6775 : ℝ)⁻¹) / 8.852 := by
        norm_num
      exact hval.trans hdiv_lt
    exact hfrac_lb.trans hbirn
  have hhi : ProbabilityTheory.stdNormalUpperQuantile (10 ^ (-5 : ℤ)) < 4.3 := by
    rw [ProbabilityTheory.stdNormalUpperQuantile_lt_iff hPe]
    have hmit := ProbabilityTheory.gaussianQ_lt_mitrinovic (by norm_num : (0 : ℝ) < 4.3)
    have hexp0245 : (1.275 : ℝ) < Real.exp 0.245 := by
      have hq := Real.quadratic_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 0.245)
      linarith
    have hexp9245_lb : (10321 : ℝ) < Real.exp 9.245 := by
      have hmul : Real.exp 9 * Real.exp 0.245 = Real.exp 9.245 := by
        rw [← Real.exp_add]
        norm_num
      have hprod : (8095 : ℝ) * 1.275 < Real.exp 9 * Real.exp 0.245 :=
        mul_lt_mul'' hexp9_lb hexp0245 (by norm_num) (by norm_num)
      linarith
    have hexp_neg9245_ub : Real.exp (-(4.3 ^ 2 / 2)) < (10321 : ℝ)⁻¹ := by
      rw [show -(4.3 ^ 2 / 2 : ℝ) = -9.245 by norm_num, Real.exp_neg]
      exact inv_strictAnti₀ (by norm_num) hexp9245_lb
    have hpdf_ub :
        ProbabilityTheory.gaussianPDFReal 0 1 4.3 < (2.5065 : ℝ)⁻¹ * (10321 : ℝ)⁻¹ := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one]
      exact mul_lt_mul'' hinv2pi_ub hexp_neg9245_ub (by positivity) (by positivity)
    have hrad_lb : (8.886 : ℝ) < 4.3 + Real.sqrt (4.3 ^ 2 + 8 / Real.pi) := by
      have hdiv_pi : (2.5464 : ℝ) < 8 / Real.pi := by
        rw [lt_div_iff₀ Real.pi_pos]
        linarith [Real.pi_lt_d4]
      have hsq : (4.586 : ℝ) < Real.sqrt (4.3 ^ 2 + 8 / Real.pi) := by
        rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 4.586)]
        exact Real.sqrt_lt_sqrt (by norm_num) (by linarith)
      linarith
    have hfrac_ub :
        2 * ProbabilityTheory.gaussianPDFReal 0 1 4.3 /
            (4.3 + Real.sqrt (4.3 ^ 2 + 8 / Real.pi)) <
          (10 : ℝ) ^ (-5 : ℤ) := by
      have hnum_ub :
          2 * ProbabilityTheory.gaussianPDFReal 0 1 4.3 <
            2 * ((2.5065 : ℝ)⁻¹ * (10321 : ℝ)⁻¹) := by
        linarith
      have hdiv_lt :
          2 * ProbabilityTheory.gaussianPDFReal 0 1 4.3 /
              (4.3 + Real.sqrt (4.3 ^ 2 + 8 / Real.pi)) <
            2 * ((2.5065 : ℝ)⁻¹ * (10321 : ℝ)⁻¹) / 8.886 :=
        div_lt_div₀ hnum_ub hrad_lb.le (by positivity) (by norm_num)
      have hval : 2 * ((2.5065 : ℝ)⁻¹ * (10321 : ℝ)⁻¹) / 8.886 < (10 : ℝ) ^ (-5 : ℤ) := by
        norm_num
      exact hdiv_lt.trans hval
    exact hmit.trans hfrac_ub
  exact ⟨hlo, hhi⟩

/-- Intended-domain verification for the `1`-GHz BPSK direct antenna modulation benchmark
(`f_c = 10 ^ 9` Hz, `β = 1 / 4`, wavenumber `k = 2π / λ` with wavelength `λ > 0`, and electrical
antenna sizes `ρ₁ / λ = 0.02` vs. `ρ₂ / λ = 0.08`): for every target BER
`P_e ∈ (0, criticalBERThreshold)`, both switching-time bounds are strictly positive and the
`ρ / λ = 0.02` bound is exactly `64` times larger than the `ρ / λ = 0.08` bound. -/
theorem fig3_benchmark_pos_and_miniaturization_ratio {lam P_e : ℝ}
    (hlam : 0 < lam) (hPe : P_e ∈ Ioo (0 : ℝ) criticalBERThreshold) :
    0 < maxSwitchingTimeBER (1 / 4) (10 ^ 9) (2 * Real.pi / lam) ((2 / 100) * lam) P_e ∧
    0 < maxSwitchingTimeBER (1 / 4) (10 ^ 9) (2 * Real.pi / lam) ((8 / 100) * lam) P_e ∧
    maxSwitchingTimeBER (1 / 4) (10 ^ 9) (2 * Real.pi / lam) ((2 / 100) * lam) P_e =
      64 * maxSwitchingTimeBER (1 / 4) (10 ^ 9) (2 * Real.pi / lam) ((8 / 100) * lam) P_e := by
  have hPe_half : P_e ∈ Ioo (0 : ℝ) (1 / 2) :=
    ⟨hPe.1, hPe.2.trans criticalBERThreshold_mem_Ioo.2⟩
  have hk : 0 < 2 * Real.pi / lam := div_pos (mul_pos two_pos Real.pi_pos) hlam
  have hpos₁ :
      0 < maxSwitchingTimeBER (1 / 4) (10 ^ 9) (2 * Real.pi / lam) ((2 / 100) * lam) P_e :=
    (maxSwitchingTimeBER_pos_iff (by norm_num) (by norm_num) hk
      (mul_pos (by norm_num) hlam) hPe_half).mpr hPe.2
  have hpos₂ :
      0 < maxSwitchingTimeBER (1 / 4) (10 ^ 9) (2 * Real.pi / lam) ((8 / 100) * lam) P_e :=
    (maxSwitchingTimeBER_pos_iff (by norm_num) (by norm_num) hk
      (mul_pos (by norm_num) hlam) hPe_half).mpr hPe.2
  refine ⟨hpos₁, hpos₂, ?_⟩
  rw [maxSwitchingTimeBER_def, maxSwitchingTimeBER_def]
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp
  ring

/-- Quantitative Figure 3 transition-time benchmark at `P_e = 10 ^ (-5)` (`f_c = 10 ^ 9` Hz,
`β = 1 / 4`, `k = 2π / λ` with `λ > 0`): an electrically small antenna of size `ρ / λ = 0.02`
has switching-time bound exceeding `10 ^ (-8)` s (`10` ns), whereas an antenna of size
`ρ / λ = 0.08` has switching-time bound strictly below `10 ^ (-9)` s (`1` ns). -/
theorem fig3_benchmark_ten_pow_neg_five_bounds {lam : ℝ} (hlam : 0 < lam) :
    10 ^ (-8 : ℤ) <
      maxSwitchingTimeBER (1 / 4) (10 ^ 9) (2 * Real.pi / lam) ((2 / 100) * lam)
        (10 ^ (-5 : ℤ)) ∧
    maxSwitchingTimeBER (1 / 4) (10 ^ 9) (2 * Real.pi / lam) ((8 / 100) * lam)
      (10 ^ (-5 : ℤ)) < 10 ^ (-9 : ℤ) := by
  obtain ⟨hz_lo, hz_hi⟩ := stdNormalUpperQuantile_ten_pow_neg_five_bounds
  set z : ℝ := ProbabilityTheory.stdNormalUpperQuantile (10 ^ (-5 : ℤ))
  have harg_lo : 8.82 < (1 / 2 : ℝ) * z ^ 2 := by
    have hsq : (4.2 : ℝ) ^ 2 < z ^ 2 := pow_lt_pow_left₀ hz_lo (by norm_num) (by decide : 2 ≠ 0)
    linarith
  have harg_hi : (1 / 2 : ℝ) * z ^ 2 < 9.245 := by
    have hsq : z ^ 2 < (4.3 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ hz_hi (by linarith : 0 ≤ z) (by decide : 2 ≠ 0)
    linarith
  have hlog_lo : 1 < Real.log ((1 / 2 : ℝ) * z ^ 2) := by
    have hexp1_lt : Real.exp 1 < (1 / 2 : ℝ) * z ^ 2 :=
      Real.exp_one_lt_three.trans (by linarith)
    conv_lhs => rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) hexp1_lt
  have hlog_hi : Real.log ((1 / 2 : ℝ) * z ^ 2) < 3 := by
    have hexp3_gt : (1 / 2 : ℝ) * z ^ 2 < Real.exp 3 := by
      have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have h3 : (2.7 : ℝ) ^ 3 < (Real.exp 1) ^ 3 :=
        pow_lt_pow_left₀ h1 (by norm_num) (by decide : 3 ≠ 0)
      rw [← Real.exp_nat_mul] at h3
      norm_num at h3
      linarith
    rw [← Real.log_exp 3]
    exact Real.log_lt_log (by linarith) hexp3_gt
  have hlam_ne : lam ≠ 0 := hlam.ne'
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hpi4_pos : 0 < Real.pi ^ 4 := pow_pos Real.pi_pos 4
  constructor
  · have hpi4_ub : Real.pi ^ 4 < 99 := by
      have h4 : Real.pi ^ 4 < (3.15 : ℝ) ^ 4 :=
        pow_lt_pow_left₀ Real.pi_lt_d2 Real.pi_pos.le (by decide : 4 ≠ 0)
      linarith
    have hcoeff_eq :
        (1 / 4 : ℝ) / (2 * Real.pi * 10 ^ 9 * (2 * Real.pi / lam * ((2 / 100) * lam)) ^ 3) =
          (15625 / (8 * Real.pi ^ 4)) * (10 : ℝ) ^ (-9 : ℤ) := by
      field_simp
      norm_num
    have hfactor_gt : 10 < (15625 / (8 * Real.pi ^ 4)) * Real.log ((1 / 2 : ℝ) * z ^ 2) := by
      have h1 : 10 < 15625 / (8 * Real.pi ^ 4) := by
        rw [lt_div_iff₀ (by positivity)]
        linarith
      nlinarith
    rw [maxSwitchingTimeBER_def, hcoeff_eq, mul_assoc,
      mul_comm ((10 : ℝ) ^ (-9 : ℤ)), ← mul_assoc]
    have hpow : (10 : ℝ) ^ (-8 : ℤ) = 10 * (10 : ℝ) ^ (-9 : ℤ) := by norm_num
    rw [hpow]
    exact mul_lt_mul_of_pos_right hfactor_gt (by norm_num)
  · have hpi4_lb : 97.21 < Real.pi ^ 4 := by
      have h4 : (3.14 : ℝ) ^ 4 < Real.pi ^ 4 :=
        pow_lt_pow_left₀ Real.pi_gt_d2 (by norm_num) (by decide : 4 ≠ 0)
      linarith
    have hcoeff_eq :
        (1 / 4 : ℝ) / (2 * Real.pi * 10 ^ 9 * (2 * Real.pi / lam * ((8 / 100) * lam)) ^ 3) =
          (15625 / (512 * Real.pi ^ 4)) * (10 : ℝ) ^ (-9 : ℤ) := by
      field_simp
      norm_num
    have hfactor_lt : (15625 / (512 * Real.pi ^ 4)) * Real.log ((1 / 2 : ℝ) * z ^ 2) < 1 := by
      have h1 : 15625 / (512 * Real.pi ^ 4) < 1 / 3 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have h2 : 0 < 15625 / (512 * Real.pi ^ 4) := by positivity
      nlinarith
    rw [maxSwitchingTimeBER_def, hcoeff_eq, mul_assoc,
      mul_comm ((10 : ℝ) ^ (-9 : ℤ)), ← mul_assoc]
    conv_rhs => rw [← one_mul ((10 : ℝ) ^ (-9 : ℤ))]
    exact mul_lt_mul_of_pos_right hfactor_lt (by norm_num)

end Papers.arxiv_2607_23688
