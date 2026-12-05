module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wing-Chau Ng, Scott Yam, "On the Bit Error
   Rate Fluctuation Induced by Multipath Interference in the Coherent Regime for Intra Data
   Center Applications", arXiv:2603.20995 (v1), https://arxiv.org/abs/2603.20995v1. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2603_20995/README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Tactic

/-!
# Coherent-Regime Multipath Interference Phasor Model and PAM-4 Signal Representation

This module formalizes the physical-layer PAM-4 constellation, Gray-code bit mapping, complex
optical field phasor interference, extinction ratio, and signal-to-interference ratio (SIR)
definitions from Sections 2 and 3 of Wing-Chau Ng and Scott Yam, *On the Bit Error Rate Fluctuation
Induced by Multipath Interference in the Coherent Regime for Intra Data Center Applications*
(`arXiv:2603.20995v1`), under standard Lean axioms.

## Main declarations

- **PAM-4 constellation (`Papers.arxiv_2603_20995.pam4Level`)**:
  - `Papers.arxiv_2603_20995.pam4Level`, `Papers.arxiv_2603_20995.pam4Level_def`,
    `Papers.arxiv_2603_20995.pam4Level_zero`, `Papers.arxiv_2603_20995.pam4Level_one`,
    `Papers.arxiv_2603_20995.pam4Level_two`, `Papers.arxiv_2603_20995.pam4Level_three`,
    `Papers.arxiv_2603_20995.pam4Level_strictMono`,
    `Papers.arxiv_2603_20995.pam4Level_succ_sub`,
    `Papers.arxiv_2603_20995.pam4Level_mem_Icc`,
    `Papers.arxiv_2603_20995.sum_pam4Level_eq_zero`,
    `Papers.arxiv_2603_20995.sum_sq_pam4Level_eq`,
    `Papers.arxiv_2603_20995.bias_add_pam4Level_pos`,
    `Papers.arxiv_2603_20995.bias_add_pam4Level_nonneg`.
- **PAM-4 Gray code (`Papers.arxiv_2603_20995.pam4GrayEncode`,
  `Papers.arxiv_2603_20995.pam4GrayDecode`)**:
  - `Papers.arxiv_2603_20995.pam4GrayEncode`, `Papers.arxiv_2603_20995.pam4GrayDecode`,
    `Papers.arxiv_2603_20995.pam4GrayDecode_eq_symm`,
    `Papers.arxiv_2603_20995.pam4GrayEncode_symm_eq`,
    `Papers.arxiv_2603_20995.pam4GrayEncode_zero_zero`,
    `Papers.arxiv_2603_20995.pam4GrayEncode_zero_one`,
    `Papers.arxiv_2603_20995.pam4GrayEncode_one_one`,
    `Papers.arxiv_2603_20995.pam4GrayEncode_one_zero`,
    `Papers.arxiv_2603_20995.pam4GrayDecode_zero`,
    `Papers.arxiv_2603_20995.pam4GrayDecode_one`,
    `Papers.arxiv_2603_20995.pam4GrayDecode_two`,
    `Papers.arxiv_2603_20995.pam4GrayDecode_three`,
    `Papers.arxiv_2603_20995.pam4GrayEncode_pam4GrayDecode`,
    `Papers.arxiv_2603_20995.pam4GrayDecode_pam4GrayEncode`,
    `Papers.arxiv_2603_20995.pam4GrayDecode_adjacent_hamming_one`,
    `Papers.arxiv_2603_20995.pam4GrayDecode_adjacent_bit_cases`.
- **Optical field phasors, phase offset, and square-law interference**:
  - `Papers.arxiv_2603_20995.roundTripDelay`, `Papers.arxiv_2603_20995.roundTripDelay_def`,
    `Papers.arxiv_2603_20995.roundTripDelay_nonneg`,
    `Papers.arxiv_2603_20995.roundTripDelay_pos`,
    `Papers.arxiv_2603_20995.roundTripDriftPhase_fiveMeters_fiveMHz`,
    `Papers.arxiv_2603_20995.mpiPhaseOffset`, `Papers.arxiv_2603_20995.mpiPhaseOffset_def`,
    `Papers.arxiv_2603_20995.signalPhasor`, `Papers.arxiv_2603_20995.signalPhasor_def`,
    `Papers.arxiv_2603_20995.interfererPhasor`,
    `Papers.arxiv_2603_20995.interfererPhasor_def`,
    `Papers.arxiv_2603_20995.mpiEnvelope`, `Papers.arxiv_2603_20995.mpiEnvelope_def`,
    `Papers.arxiv_2603_20995.mpiEnvelope_zero_zero`,
    `Papers.arxiv_2603_20995.mpiEnvelope_pi_zero`,
    `Papers.arxiv_2603_20995.mpiEnvelope_pi_div_two_zero`,
    `Papers.arxiv_2603_20995.abs_mpiEnvelope_le_one`,
    `Papers.arxiv_2603_20995.neg_one_le_mpiEnvelope`,
    `Papers.arxiv_2603_20995.mpiEnvelope_le_one`,
    `Papers.arxiv_2603_20995.mpiBiasFluctuation`,
    `Papers.arxiv_2603_20995.mpiBiasFluctuation_def`,
    `Papers.arxiv_2603_20995.receivedSignal`, `Papers.arxiv_2603_20995.receivedSignal_def`,
    `Papers.arxiv_2603_20995.phasor_phase_diff_eq`,
    `Papers.arxiv_2603_20995.normSq_signalPhasor_eq`,
    `Papers.arxiv_2603_20995.normSq_interfererPhasor_eq`,
    `Papers.arxiv_2603_20995.normSq_signalPhasor_add_interfererPhasor`.
- **Extinction ratio and signal-to-interference ratio (SIR)**:
  - `Papers.arxiv_2603_20995.extinctionRatioLinear`,
    `Papers.arxiv_2603_20995.extinctionRatioLinear_def`,
    `Papers.arxiv_2603_20995.extinctionRatioDB`,
    `Papers.arxiv_2603_20995.extinctionRatioDB_def`,
    `Papers.arxiv_2603_20995.extinctionRatioLinear_paper`,
    `Papers.arxiv_2603_20995.one_lt_extinctionRatioLinear`,
    `Papers.arxiv_2603_20995.extinctionRatioDB_pos`,
    `Papers.arxiv_2603_20995.extinctionRatioDB_paper_approx`,
    `Papers.arxiv_2603_20995.sirDB`, `Papers.arxiv_2603_20995.sirDB_def`,
    `Papers.arxiv_2603_20995.mpiAmpOfSirDB`, `Papers.arxiv_2603_20995.mpiAmpOfSirDB_def`,
    `Papers.arxiv_2603_20995.mpiAmpOfSirDB_pos`,
    `Papers.arxiv_2603_20995.sirDB_mpiAmpOfSirDB`,
    `Papers.arxiv_2603_20995.mpiAmpOfSirDB_sirDB`,
    `Papers.arxiv_2603_20995.strictAnti_mpiAmpOfSirDB`,
    `Papers.arxiv_2603_20995.mpiAmpOfSirDB_18_lt_one_seventh`.
- **Physical optical link carrier (`Papers.arxiv_2603_20995.OpticalMpiLink`)**:
  - `Papers.arxiv_2603_20995.OpticalMpiLink`,
    `Papers.arxiv_2603_20995.OpticalMpiLink.phaseOffset`,
    `Papers.arxiv_2603_20995.OpticalMpiLink.phaseOffset_def`,
    `Papers.arxiv_2603_20995.OpticalMpiLink.biasFluctuation`,
    `Papers.arxiv_2603_20995.OpticalMpiLink.biasFluctuation_def`,
    `Papers.arxiv_2603_20995.OpticalMpiLink.receivedSignal`,
    `Papers.arxiv_2603_20995.OpticalMpiLink.receivedSignal_def`,
    `Papers.arxiv_2603_20995.OpticalMpiLink.bias_add_pam4Level_pos`,
    `Papers.arxiv_2603_20995.OpticalMpiLink.one_lt_extinctionRatioLinear`,
    `Papers.arxiv_2603_20995.OpticalMpiLink.extinctionRatioDB_pos`,
    `Papers.arxiv_2603_20995.OpticalMpiLink.normSq_phasor_sum`,
    `Papers.arxiv_2603_20995.OpticalMpiLink.receivedSignal_eq_normSq_sub`,
    `Papers.arxiv_2603_20995.paperNominalLink`,
    `Papers.arxiv_2603_20995.paperNominalLink_bias`,
    `Papers.arxiv_2603_20995.paperNominalLink_mpiAmp`,
    `Papers.arxiv_2603_20995.paperNominalLink_carrierFreq`,
    `Papers.arxiv_2603_20995.paperNominalLink_freqDrift`,
    `Papers.arxiv_2603_20995.paperNominalLink_roundTripDelay`,
    `Papers.arxiv_2603_20995.paperNominalLink_extinctionRatioLinear`,
    `Papers.arxiv_2603_20995.paperBenchmarkLink`,
    `Papers.arxiv_2603_20995.paperBenchmarkLink_bias`,
    `Papers.arxiv_2603_20995.paperBenchmarkLink_mpiAmp`,
    `Papers.arxiv_2603_20995.paperBenchmarkLink_carrierFreq`,
    `Papers.arxiv_2603_20995.paperBenchmarkLink_freqDrift`,
    `Papers.arxiv_2603_20995.paperBenchmarkLink_roundTripDelay`,
    `Papers.arxiv_2603_20995.paperBenchmarkLink_mpiAmp_lt`,
    `Papers.arxiv_2603_20995.paperBenchmarkLink_sirDB`,
    `Papers.arxiv_2603_20995.paperBenchmarkLink_extinctionRatioLinear`.

## Source correspondence

From `OPTICAmeetings.tex` (`arXiv:2603.20995v1`):

- Section 2: `Papers.arxiv_2603_20995.roundTripDelay`,
  `Papers.arxiv_2603_20995.roundTripDriftPhase_fiveMeters_fiveMHz`,
  `Papers.arxiv_2603_20995.mpiPhaseOffset`, `Papers.arxiv_2603_20995.signalPhasor`,
  `Papers.arxiv_2603_20995.interfererPhasor`, `Papers.arxiv_2603_20995.mpiEnvelope`,
  `Papers.arxiv_2603_20995.mpiBiasFluctuation`, `Papers.arxiv_2603_20995.receivedSignal`,
  `Papers.arxiv_2603_20995.phasor_phase_diff_eq`,
  `Papers.arxiv_2603_20995.normSq_signalPhasor_add_interfererPhasor`,
  `Papers.arxiv_2603_20995.OpticalMpiLink`.
- Section 3: `Papers.arxiv_2603_20995.pam4Level`, `Papers.arxiv_2603_20995.pam4GrayEncode`,
  `Papers.arxiv_2603_20995.pam4GrayDecode`,
  `Papers.arxiv_2603_20995.pam4GrayDecode_adjacent_hamming_one`,
  `Papers.arxiv_2603_20995.extinctionRatioLinear`,
  `Papers.arxiv_2603_20995.extinctionRatioDB`,
  `Papers.arxiv_2603_20995.extinctionRatioLinear_paper`,
  `Papers.arxiv_2603_20995.extinctionRatioDB_paper_approx`, `Papers.arxiv_2603_20995.sirDB`,
  `Papers.arxiv_2603_20995.mpiAmpOfSirDB`,
  `Papers.arxiv_2603_20995.mpiAmpOfSirDB_18_lt_one_seventh`,
  `Papers.arxiv_2603_20995.paperNominalLink`, `Papers.arxiv_2603_20995.paperBenchmarkLink`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_20995

/-! ### 1. PAM-4 constellation levels -/

/-- Zero-mean unit-spaced PAM-4 constellation amplitude `d(i) = i - 3 / 2` for `i : Fin 4`,
taking values `-3 / 2`, `-1 / 2`, `1 / 2`, `3 / 2`. -/
noncomputable def pam4Level (i : Fin 4) : ℝ := (i : ℝ) - 3 / 2

/-- Definitional unfolding of `Papers.arxiv_2603_20995.pam4Level`. -/
theorem pam4Level_def (i : Fin 4) : pam4Level i = (i : ℝ) - 3 / 2 := rfl

/-- Evaluation of `Papers.arxiv_2603_20995.pam4Level` at symbol index `0`. -/
@[simp] theorem pam4Level_zero : pam4Level 0 = -(3 / 2 : ℝ) := by
  norm_num [pam4Level_def]

/-- Evaluation of `Papers.arxiv_2603_20995.pam4Level` at symbol index `1`. -/
@[simp] theorem pam4Level_one : pam4Level 1 = -(1 / 2 : ℝ) := by
  norm_num [pam4Level_def]

/-- Evaluation of `Papers.arxiv_2603_20995.pam4Level` at symbol index `2`. -/
@[simp] theorem pam4Level_two : pam4Level 2 = 1 / 2 := by
  norm_num [pam4Level_def]

/-- Evaluation of `Papers.arxiv_2603_20995.pam4Level` at symbol index `3`. -/
@[simp] theorem pam4Level_three : pam4Level 3 = 3 / 2 := by
  norm_num [pam4Level_def]

/-- Strict monotonicity of the PAM-4 constellation map `Papers.arxiv_2603_20995.pam4Level`. -/
theorem pam4Level_strictMono : StrictMono pam4Level := by
  intro i j hij
  rw [pam4Level_def, pam4Level_def]
  exact sub_lt_sub_right (Nat.cast_lt.mpr hij) (3 / 2)

/-- Adjacent PAM-4 constellation levels have unit spacing `1`. -/
theorem pam4Level_succ_sub (k : Fin 3) :
    pam4Level k.succ - pam4Level k.castSucc = 1 := by
  rw [pam4Level_def, pam4Level_def, Fin.val_succ, Fin.val_castSucc]
  push_cast
  ring

/-- Every PAM-4 constellation level lies in the closed interval `[-3 / 2, 3 / 2]`. -/
theorem pam4Level_mem_Icc (i : Fin 4) :
    pam4Level i ∈ Set.Icc (-(3 / 2 : ℝ)) (3 / 2) := by
  have hi : (i : ℕ) ≤ 3 := Nat.le_of_lt_succ i.isLt
  have hi0 : (0 : ℝ) ≤ (i : ℝ) := Nat.cast_nonneg i
  have hi3 : (i : ℝ) ≤ 3 := by exact_mod_cast hi
  rw [pam4Level_def, Set.mem_Icc]
  constructor <;> linarith

/-- The PAM-4 constellation levels are zero-mean (`∑ i, pam4Level i = 0`). -/
theorem sum_pam4Level_eq_zero : ∑ i : Fin 4, pam4Level i = 0 := by
  simp [Fin.sum_univ_four]

/-- The sum of squared PAM-4 constellation levels equals `5` (mean symbol energy `5 / 4`). -/
theorem sum_sq_pam4Level_eq : ∑ i : Fin 4, pam4Level i ^ 2 = 5 := by
  simp [Fin.sum_univ_four]
  norm_num

/-- Shifting any PAM-4 symbol level by bias `Vb > 3 / 2` yields a strictly positive power level. -/
theorem bias_add_pam4Level_pos {Vb : ℝ} (hVb : 3 / 2 < Vb) (i : Fin 4) :
    0 < Vb + pam4Level i := by
  have hi := (pam4Level_mem_Icc i).1
  linarith

/-- Shifting any PAM-4 symbol level by bias `Vb ≥ 3 / 2` yields a nonnegative power level. -/
theorem bias_add_pam4Level_nonneg {Vb : ℝ} (hVb : 3 / 2 ≤ Vb) (i : Fin 4) :
    0 ≤ Vb + pam4Level i := by
  have hi := (pam4Level_mem_Icc i).1
  linarith

/-! ### 2. PAM-4 Gray code mapping -/

/-- Gray-code encoder `Fin 2 × Fin 2 ≃ Fin 4` mapping `(0, 0) ↦ 0`, `(0, 1) ↦ 1`,
`(1, 1) ↦ 2`, and `(1, 0) ↦ 3`. -/
def pam4GrayEncode : Fin 2 × Fin 2 ≃ Fin 4 where
  toFun
    | (0, 0) => 0
    | (0, 1) => 1
    | (1, 1) => 2
    | (1, 0) => 3
  invFun
    | 0 => (0, 0)
    | 1 => (0, 1)
    | 2 => (1, 1)
    | 3 => (1, 0)
  left_inv x := by
    rcases x with ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> rfl
  right_inv x := by
    fin_cases x <;> rfl

/-- Gray-code decoder `Fin 4 ≃ Fin 2 × Fin 2` inverse to
`Papers.arxiv_2603_20995.pam4GrayEncode`. -/
def pam4GrayDecode : Fin 4 ≃ Fin 2 × Fin 2 := pam4GrayEncode.symm

/-- Definitional relation between `Papers.arxiv_2603_20995.pam4GrayDecode` and the symmetric
inverse of `Papers.arxiv_2603_20995.pam4GrayEncode`. -/
theorem pam4GrayDecode_eq_symm : pam4GrayDecode = pam4GrayEncode.symm := rfl

/-- Normalizing `pam4GrayEncode.symm` to `Papers.arxiv_2603_20995.pam4GrayDecode`. -/
@[simp] theorem pam4GrayEncode_symm_eq : pam4GrayEncode.symm = pam4GrayDecode := rfl

/-- Evaluation of `Papers.arxiv_2603_20995.pam4GrayEncode` on `(0, 0)`. -/
@[simp] theorem pam4GrayEncode_zero_zero : pam4GrayEncode (0, 0) = 0 := rfl

/-- Evaluation of `Papers.arxiv_2603_20995.pam4GrayEncode` on `(0, 1)`. -/
@[simp] theorem pam4GrayEncode_zero_one : pam4GrayEncode (0, 1) = 1 := rfl

/-- Evaluation of `Papers.arxiv_2603_20995.pam4GrayEncode` on `(1, 1)`. -/
@[simp] theorem pam4GrayEncode_one_one : pam4GrayEncode (1, 1) = 2 := rfl

/-- Evaluation of `Papers.arxiv_2603_20995.pam4GrayEncode` on `(1, 0)`. -/
@[simp] theorem pam4GrayEncode_one_zero : pam4GrayEncode (1, 0) = 3 := rfl

/-- Evaluation of `Papers.arxiv_2603_20995.pam4GrayDecode` on symbol index `0`. -/
@[simp] theorem pam4GrayDecode_zero : pam4GrayDecode 0 = (0, 0) := rfl

/-- Evaluation of `Papers.arxiv_2603_20995.pam4GrayDecode` on symbol index `1`. -/
@[simp] theorem pam4GrayDecode_one : pam4GrayDecode 1 = (0, 1) := rfl

/-- Evaluation of `Papers.arxiv_2603_20995.pam4GrayDecode` on symbol index `2`. -/
@[simp] theorem pam4GrayDecode_two : pam4GrayDecode 2 = (1, 1) := rfl

/-- Evaluation of `Papers.arxiv_2603_20995.pam4GrayDecode` on symbol index `3`. -/
@[simp] theorem pam4GrayDecode_three : pam4GrayDecode 3 = (1, 0) := rfl

/-- Encoding a Gray-decoded PAM-4 symbol recovers the symbol index. -/
@[simp] theorem pam4GrayEncode_pam4GrayDecode (i : Fin 4) :
    pam4GrayEncode (pam4GrayDecode i) = i :=
  pam4GrayEncode.apply_symm_apply i

/-- Decoding a Gray-encoded bit pair recovers the original bit pair. -/
@[simp] theorem pam4GrayDecode_pam4GrayEncode (b : Fin 2 × Fin 2) :
    pam4GrayDecode (pam4GrayEncode b) = b :=
  pam4GrayEncode.symm_apply_apply b

/-- Adjacent PAM-4 constellation symbols differ in Hamming distance `1` (exact single-bit
change under `Papers.arxiv_2603_20995.pam4GrayDecode`). -/
theorem pam4GrayDecode_adjacent_hamming_one (k : Fin 3) :
    (if (pam4GrayDecode k.castSucc).1 = (pam4GrayDecode k.succ).1 then (0 : ℕ) else 1) +
      (if (pam4GrayDecode k.castSucc).2 = (pam4GrayDecode k.succ).2 then 0 else 1) = 1 := by
  fin_cases k <;> simp

/-- Explicit bit-mismatch disjunction for adjacent Gray-decoded PAM-4 symbols. -/
theorem pam4GrayDecode_adjacent_bit_cases (k : Fin 3) :
    ((pam4GrayDecode k.castSucc).1 ≠ (pam4GrayDecode k.succ).1 ∧
      (pam4GrayDecode k.castSucc).2 = (pam4GrayDecode k.succ).2) ∨
    ((pam4GrayDecode k.castSucc).1 = (pam4GrayDecode k.succ).1 ∧
      (pam4GrayDecode k.castSucc).2 ≠ (pam4GrayDecode k.succ).2) := by
  fin_cases k <;> simp

/-! ### 3. Optical field phasors, phase offset, and square-law interference -/

/-- Round-trip propagation delay `τ = n * L / c` for fiber refractive index `n`,
extra round-trip path length `L`, and vacuum speed of light `c`. -/
noncomputable def roundTripDelay (n L c : ℝ) : ℝ := n * L / c

/-- Definitional unfolding of `Papers.arxiv_2603_20995.roundTripDelay`. -/
theorem roundTripDelay_def (n L c : ℝ) : roundTripDelay n L c = n * L / c := rfl

/-- Nonnegativity of `Papers.arxiv_2603_20995.roundTripDelay` for nonnegative `n`, `L` and
`c > 0`. -/
theorem roundTripDelay_nonneg {n L c : ℝ} (hn : 0 ≤ n) (hL : 0 ≤ L) (hc : 0 < c) :
    0 ≤ roundTripDelay n L c := by
  rw [roundTripDelay_def]
  positivity

/-- Strict positivity of `Papers.arxiv_2603_20995.roundTripDelay` when `n > 0`, `L > 0`, and
`c > 0`. -/
theorem roundTripDelay_pos {n L c : ℝ} (hn : 0 < n) (hL : 0 < L) (hc : 0 < c) :
    0 < roundTripDelay n L c := by
  rw [roundTripDelay_def]
  positivity

/-- Section 2.1 phase-drift example: a `5` MHz laser frequency drift (`Δω = 2π · 5 × 10⁶` rad/s)
over an optical path of `10` m (two-way `2 × 5` m) in silica fiber (`n = 3 / 2`,
`c = 3 × 10⁸` m/s) yields a drift phase shift `Δω · τ = (1 / 2) π`. -/
theorem roundTripDriftPhase_fiveMeters_fiveMHz :
    (2 * Real.pi * (5 * 10 ^ 6 : ℝ)) *
      roundTripDelay (3 / 2) 10 (3 * 10 ^ 8) = (1 / 2) * Real.pi := by
  rw [roundTripDelay_def]
  ring

/-- Coherent multipath phase offset `Φ = ω₀ * τ - Δω * t + Δω * τ` induced by carrier
angular frequency `ω₀`, frequency drift `Δω`, and round-trip delay `τ` at time `t`. -/
def mpiPhaseOffset (ω₀ Δω τ t : ℝ) : ℝ := ω₀ * τ - Δω * t + Δω * τ

/-- Definitional unfolding of `Papers.arxiv_2603_20995.mpiPhaseOffset`. -/
theorem mpiPhaseOffset_def (ω₀ Δω τ t : ℝ) :
    mpiPhaseOffset ω₀ Δω τ t = ω₀ * τ - Δω * t + Δω * τ := rfl

/-- Complex optical signal field phasor `√(Vb + d) * exp(i (ω₀ * t + θ))`. -/
noncomputable def signalPhasor (Vb d ω₀ θ t : ℝ) : ℂ :=
  (Real.sqrt (Vb + d) : ℂ) * Complex.exp (Complex.I * ((ω₀ * t + θ : ℝ) : ℂ))

/-- Definitional unfolding of `Papers.arxiv_2603_20995.signalPhasor`. -/
theorem signalPhasor_def (Vb d ω₀ θ t : ℝ) :
    signalPhasor Vb d ω₀ θ t =
      (Real.sqrt (Vb + d) : ℂ) * Complex.exp (Complex.I * ((ω₀ * t + θ : ℝ) : ℂ)) := rfl

/-- Complex optical single-reflection interferer field phasor
`ρ * √(Vb + dDelayed) * exp(i ((ω₀ + Δω) * (t - τ) + θDelayed))`. -/
noncomputable def interfererPhasor (Vb dDelayed ρ ω₀ Δω τ θDelayed t : ℝ) : ℂ :=
  ((ρ * Real.sqrt (Vb + dDelayed) : ℝ) : ℂ) *
    Complex.exp (Complex.I * (((ω₀ + Δω) * (t - τ) + θDelayed : ℝ) : ℂ))

/-- Definitional unfolding of `Papers.arxiv_2603_20995.interfererPhasor`. -/
theorem interfererPhasor_def (Vb dDelayed ρ ω₀ Δω τ θDelayed t : ℝ) :
    interfererPhasor Vb dDelayed ρ ω₀ Δω τ θDelayed t =
      ((ρ * Real.sqrt (Vb + dDelayed) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((ω₀ + Δω) * (t - τ) + θDelayed : ℝ) : ℂ)) := rfl

/-- Normalized multipath interference cosine envelope `B(Φ, Δθ) = cos(Φ + Δθ)`,
where `Φ` is the deterministic phase offset and `Δθ` is the phase-noise difference. -/
noncomputable def mpiEnvelope (Φ Δθ : ℝ) : ℝ := Real.cos (Φ + Δθ)

/-- Definitional unfolding of `Papers.arxiv_2603_20995.mpiEnvelope`. -/
theorem mpiEnvelope_def (Φ Δθ : ℝ) : mpiEnvelope Φ Δθ = Real.cos (Φ + Δθ) := rfl

/-- At `Φ = 0` and `Δθ = 0`, `Papers.arxiv_2603_20995.mpiEnvelope` attains its maximum `1`
(constructive interference / constellation dilation). -/
@[simp] theorem mpiEnvelope_zero_zero : mpiEnvelope 0 0 = 1 := by
  simp [mpiEnvelope_def]

/-- At `Φ = π` and `Δθ = 0`, `Papers.arxiv_2603_20995.mpiEnvelope` attains its minimum `-1`
(destructive interference / constellation contraction). -/
@[simp] theorem mpiEnvelope_pi_zero : mpiEnvelope Real.pi 0 = -1 := by
  simp [mpiEnvelope_def]

/-- At `Φ = π / 2` and `Δθ = 0`, `Papers.arxiv_2603_20995.mpiEnvelope` vanishes (`0`). -/
@[simp] theorem mpiEnvelope_pi_div_two_zero : mpiEnvelope (Real.pi / 2) 0 = 0 := by
  simp [mpiEnvelope_def]

/-- The absolute value of `Papers.arxiv_2603_20995.mpiEnvelope` is bounded above by `1`. -/
theorem abs_mpiEnvelope_le_one (Φ Δθ : ℝ) : |mpiEnvelope Φ Δθ| ≤ 1 :=
  Real.abs_cos_le_one (Φ + Δθ)

/-- Lower bound `-1 ≤ mpiEnvelope Φ Δθ`. -/
theorem neg_one_le_mpiEnvelope (Φ Δθ : ℝ) : -1 ≤ mpiEnvelope Φ Δθ :=
  Real.neg_one_le_cos (Φ + Δθ)

/-- Upper bound `mpiEnvelope Φ Δθ ≤ 1`. -/
theorem mpiEnvelope_le_one (Φ Δθ : ℝ) : mpiEnvelope Φ Δθ ≤ 1 :=
  Real.cos_le_one (Φ + Δθ)

/-- Multipath-interference-induced bias fluctuation term
`2 * ρ * √(Vb + d) * √(Vb + dDelayed) * mpiEnvelope Φ (θ - θDelayed)`. -/
noncomputable def mpiBiasFluctuation (Vb d dDelayed ρ Φ θ θDelayed : ℝ) : ℝ :=
  2 * ρ * Real.sqrt (Vb + d) * Real.sqrt (Vb + dDelayed) * mpiEnvelope Φ (θ - θDelayed)

/-- Definitional unfolding of `Papers.arxiv_2603_20995.mpiBiasFluctuation`. -/
theorem mpiBiasFluctuation_def (Vb d dDelayed ρ Φ θ θDelayed : ℝ) :
    mpiBiasFluctuation Vb d dDelayed ρ Φ θ θDelayed =
      2 * ρ * Real.sqrt (Vb + d) * Real.sqrt (Vb + dDelayed) *
        mpiEnvelope Φ (θ - θDelayed) := rfl

/-- Received electrical signal `y = d + Vb + mpiBiasFluctuation + noise` under coherent
single-reflection multipath interference and additive noise. -/
noncomputable def receivedSignal (Vb d dDelayed ρ Φ θ θDelayed noise : ℝ) : ℝ :=
  d + Vb + mpiBiasFluctuation Vb d dDelayed ρ Φ θ θDelayed + noise

/-- Definitional unfolding of `Papers.arxiv_2603_20995.receivedSignal`. -/
theorem receivedSignal_def (Vb d dDelayed ρ Φ θ θDelayed noise : ℝ) :
    receivedSignal Vb d dDelayed ρ Φ θ θDelayed noise =
      d + Vb + mpiBiasFluctuation Vb d dDelayed ρ Φ θ θDelayed + noise := rfl

/-- Exact phase difference between the direct signal phasor and the delayed interferer phasor. -/
theorem phasor_phase_diff_eq (ω₀ Δω τ t θ θDelayed : ℝ) :
    (ω₀ * t + θ) - ((ω₀ + Δω) * (t - τ) + θDelayed) =
      mpiPhaseOffset ω₀ Δω τ t + θ - θDelayed := by
  rw [mpiPhaseOffset_def]
  ring

private lemma normSq_polar_add (r₁ r₂ φ₁ φ₂ : ℝ) :
    Complex.normSq ((r₁ : ℂ) * Complex.exp (Complex.I * (φ₁ : ℂ)) +
      (r₂ : ℂ) * Complex.exp (Complex.I * (φ₂ : ℂ))) =
      r₁ * r₁ + r₂ * r₂ + 2 * r₁ * r₂ * Real.cos (φ₁ - φ₂) := by
  let z₁ : ℂ := (r₁ : ℂ) * Complex.exp (Complex.I * (φ₁ : ℂ))
  let z₂ : ℂ := (r₂ : ℂ) * Complex.exp (Complex.I * (φ₂ : ℂ))
  have hz₁ : Complex.normSq z₁ = r₁ * r₁ := by
    rw [Complex.normSq_mul, Complex.normSq_ofReal, mul_comm Complex.I _,
      Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow, mul_one]
  have hz₂ : Complex.normSq z₂ = r₂ * r₂ := by
    rw [Complex.normSq_mul, Complex.normSq_ofReal, mul_comm Complex.I _,
      Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow, mul_one]
  have hconj : starRingEnd ℂ z₂ = (r₂ : ℂ) * Complex.exp (Complex.I * ((-φ₂ : ℝ) : ℂ)) := by
    dsimp [z₂]
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, Complex.ofReal_neg]
    ring_nf
  have hprod : z₁ * starRingEnd ℂ z₂ =
      ((r₁ * r₂ : ℝ) : ℂ) * Complex.exp (((φ₁ - φ₂ : ℝ) : ℂ) * Complex.I) := by
    rw [hconj]
    dsimp [z₁]
    calc
      (r₁ : ℂ) * Complex.exp (Complex.I * (φ₁ : ℂ)) *
          ((r₂ : ℂ) * Complex.exp (Complex.I * ((-φ₂ : ℝ) : ℂ)))
        = ((r₁ : ℂ) * (r₂ : ℂ)) *
            (Complex.exp (Complex.I * (φ₁ : ℂ)) *
              Complex.exp (Complex.I * ((-φ₂ : ℝ) : ℂ))) := by
          ring
      _ = ((r₁ * r₂ : ℝ) : ℂ) *
            Complex.exp (Complex.I * (φ₁ : ℂ) + Complex.I * ((-φ₂ : ℝ) : ℂ)) := by
          rw [← Complex.ofReal_mul, ← Complex.exp_add]
      _ = ((r₁ * r₂ : ℝ) : ℂ) * Complex.exp (((φ₁ - φ₂ : ℝ) : ℂ) * Complex.I) := by
          congr 2
          push_cast
          ring
  have hre : (z₁ * starRingEnd ℂ z₂).re = r₁ * r₂ * Real.cos (φ₁ - φ₂) := by
    rw [hprod, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  rw [Complex.normSq_add, hz₁, hz₂, hre]
  ring

/-- Instantaneous intensity `Complex.normSq` of `Papers.arxiv_2603_20995.signalPhasor` equals
`Vb + d` whenever `0 ≤ Vb + d`. -/
theorem normSq_signalPhasor_eq {Vb d : ℝ} (h : 0 ≤ Vb + d) (ω₀ θ t : ℝ) :
    Complex.normSq (signalPhasor Vb d ω₀ θ t) = Vb + d := by
  rw [signalPhasor_def, Complex.normSq_mul, Complex.normSq_ofReal,
    mul_comm Complex.I _, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I,
    one_pow, mul_one, Real.mul_self_sqrt h]

/-- Instantaneous intensity `Complex.normSq` of `Papers.arxiv_2603_20995.interfererPhasor`
equals `ρ ^ 2 * (Vb + dDelayed)` whenever `0 ≤ Vb + dDelayed`. -/
theorem normSq_interfererPhasor_eq {Vb dDelayed : ℝ} (hDelayed : 0 ≤ Vb + dDelayed)
    (ρ ω₀ Δω τ θDelayed t : ℝ) :
    Complex.normSq (interfererPhasor Vb dDelayed ρ ω₀ Δω τ θDelayed t) =
      ρ ^ 2 * (Vb + dDelayed) := by
  rw [interfererPhasor_def, Complex.normSq_mul, Complex.normSq_ofReal,
    mul_comm Complex.I _, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I,
    one_pow, mul_one]
  calc
    (ρ * Real.sqrt (Vb + dDelayed)) * (ρ * Real.sqrt (Vb + dDelayed)) =
        ρ ^ 2 * (Real.sqrt (Vb + dDelayed) * Real.sqrt (Vb + dDelayed)) := by ring
    _ = ρ ^ 2 * (Vb + dDelayed) := by rw [Real.mul_self_sqrt hDelayed]

/-- Square-law photodiode detection identity: the squared modulus of the sum of
`Papers.arxiv_2603_20995.signalPhasor` and `Papers.arxiv_2603_20995.interfererPhasor` expands
into the direct signal intensity `Vb + d`, the interferer self-intensity
`ρ ^ 2 * (Vb + dDelayed)`, and the coherent beating term
`Papers.arxiv_2603_20995.mpiBiasFluctuation` evaluated at
`Papers.arxiv_2603_20995.mpiPhaseOffset ω₀ Δω τ t`. -/
theorem normSq_signalPhasor_add_interfererPhasor
    {Vb d dDelayed : ℝ} (h : 0 ≤ Vb + d) (hDelayed : 0 ≤ Vb + dDelayed)
    (ρ ω₀ Δω τ θ θDelayed t : ℝ) :
    Complex.normSq (signalPhasor Vb d ω₀ θ t +
      interfererPhasor Vb dDelayed ρ ω₀ Δω τ θDelayed t) =
      (Vb + d) + ρ ^ 2 * (Vb + dDelayed) +
        mpiBiasFluctuation Vb d dDelayed ρ (mpiPhaseOffset ω₀ Δω τ t) θ θDelayed := by
  rw [signalPhasor_def, interfererPhasor_def, normSq_polar_add, Real.mul_self_sqrt h]
  have h2 : (ρ * Real.sqrt (Vb + dDelayed)) * (ρ * Real.sqrt (Vb + dDelayed)) =
      ρ ^ 2 * (Vb + dDelayed) := by
    calc
      (ρ * Real.sqrt (Vb + dDelayed)) * (ρ * Real.sqrt (Vb + dDelayed)) =
          ρ ^ 2 * (Real.sqrt (Vb + dDelayed) * Real.sqrt (Vb + dDelayed)) := by ring
      _ = ρ ^ 2 * (Vb + dDelayed) := by rw [Real.mul_self_sqrt hDelayed]
  rw [h2, phasor_phase_diff_eq, mpiBiasFluctuation_def, mpiEnvelope_def]
  ring_nf

/-! ### 4. Extinction ratio and signal-to-interference ratio (SIR) -/

/-- Linear optical extinction ratio `(Vb + 3 / 2) / (Vb - 3 / 2)` for PAM-4 modulation with
bias `Vb`. -/
noncomputable def extinctionRatioLinear (Vb : ℝ) : ℝ := (Vb + 3 / 2) / (Vb - 3 / 2)

/-- Definitional unfolding of `Papers.arxiv_2603_20995.extinctionRatioLinear`. -/
theorem extinctionRatioLinear_def (Vb : ℝ) :
    extinctionRatioLinear Vb = (Vb + 3 / 2) / (Vb - 3 / 2) := rfl

/-- Optical extinction ratio in decibels (`10 * log₁₀(extinctionRatioLinear Vb)`). -/
noncomputable def extinctionRatioDB (Vb : ℝ) : ℝ :=
  10 * Real.logb 10 (extinctionRatioLinear Vb)

/-- Definitional unfolding of `Papers.arxiv_2603_20995.extinctionRatioDB`. -/
theorem extinctionRatioDB_def (Vb : ℝ) :
    extinctionRatioDB Vb = 10 * Real.logb 10 (extinctionRatioLinear Vb) := rfl

/-- At the nominal bias `Vb = 7 / 2`, the linear extinction ratio equals `5 / 2`. -/
theorem extinctionRatioLinear_paper : extinctionRatioLinear (7 / 2) = 5 / 2 := by
  rw [extinctionRatioLinear_def]
  norm_num

/-- Whenever `3 / 2 < Vb`, the linear extinction ratio strictly exceeds `1`. -/
theorem one_lt_extinctionRatioLinear {Vb : ℝ} (hVb : 3 / 2 < Vb) :
    1 < extinctionRatioLinear Vb := by
  rw [extinctionRatioLinear_def, one_lt_div (by linarith)]
  linarith

/-- Whenever `3 / 2 < Vb`, the decibel extinction ratio is strictly positive. -/
theorem extinctionRatioDB_pos {Vb : ℝ} (hVb : 3 / 2 < Vb) :
    0 < extinctionRatioDB Vb := by
  rw [extinctionRatioDB_def]
  exact mul_pos (by norm_num)
    (Real.logb_pos (by norm_num) (one_lt_extinctionRatioLinear hVb))

/-- At the nominal bias `Vb = 7 / 2`, the decibel extinction ratio lies strictly between
`3.9` dB (`39 / 10`) and `4` dB. -/
theorem extinctionRatioDB_paper_approx :
    (39 / 10 : ℝ) < extinctionRatioDB (7 / 2) ∧ extinctionRatioDB (7 / 2) < 4 := by
  rw [extinctionRatioDB_def, extinctionRatioLinear_paper, Real.logb]
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  constructor
  · have hpow : ((10 : ℝ) ^ 39) < ((5 / 2 : ℝ) ^ 100) := by
      have hbase : (2 : ℝ) ^ 23 < (5 : ℝ) ^ 10 := by norm_num
      have h6 : ((2 : ℝ) ^ 23) ^ 6 < ((5 : ℝ) ^ 10) ^ 6 :=
        pow_lt_pow_left₀ hbase (by positivity) (by norm_num)
      have h139 : (2 : ℝ) ^ 139 < (5 : ℝ) ^ 61 := by
        calc
          (2 : ℝ) ^ 139 = ((2 : ℝ) ^ 23) ^ 6 * 2 := by ring
          _ < ((5 : ℝ) ^ 10) ^ 6 * 5 := by gcongr; norm_num
          _ = (5 : ℝ) ^ 61 := by ring
      have hmul : (10 : ℝ) ^ 39 * (2 : ℝ) ^ 100 < (5 : ℝ) ^ 100 := by
        calc
          (10 : ℝ) ^ 39 * (2 : ℝ) ^ 100 = (2 : ℝ) ^ 139 * (5 : ℝ) ^ 39 := by ring
          _ < (5 : ℝ) ^ 61 * (5 : ℝ) ^ 39 := by gcongr
          _ = (5 : ℝ) ^ 100 := by ring
      rw [div_pow]
      exact (lt_div_iff₀ (by positivity)).2 hmul
    have hlog_lt : Real.log ((10 : ℝ) ^ 39) < Real.log ((5 / 2 : ℝ) ^ 100) :=
      Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog_lt
    push_cast at hlog_lt
    rw [mul_div_assoc', lt_div_iff₀ hlog10]
    linarith
  · have hpow : ((5 / 2 : ℝ) ^ 10) < ((10 : ℝ) ^ 4) := by norm_num
    have hlog_lt : Real.log ((5 / 2 : ℝ) ^ 10) < Real.log ((10 : ℝ) ^ 4) :=
      Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlog_lt
    push_cast at hlog_lt
    rw [mul_div_assoc', div_lt_iff₀ hlog10]
    linarith

/-- Signal-to-interference ratio in decibels (`SIR = -20 * log₁₀ ρ`) for MPI field amplitude
ratio `ρ`. -/
noncomputable def sirDB (ρ : ℝ) : ℝ := -20 * Real.logb 10 ρ

/-- Definitional unfolding of `Papers.arxiv_2603_20995.sirDB`. -/
theorem sirDB_def (ρ : ℝ) : sirDB ρ = -20 * Real.logb 10 ρ := rfl

/-- MPI field amplitude ratio `ρ = 10 ^ (-sir / 20)` corresponding to a given SIR in decibels. -/
noncomputable def mpiAmpOfSirDB (sir : ℝ) : ℝ := (10 : ℝ) ^ (-sir / 20)

/-- Definitional unfolding of `Papers.arxiv_2603_20995.mpiAmpOfSirDB`. -/
theorem mpiAmpOfSirDB_def (sir : ℝ) : mpiAmpOfSirDB sir = (10 : ℝ) ^ (-sir / 20) := rfl

/-- For every `sir : ℝ`, `Papers.arxiv_2603_20995.mpiAmpOfSirDB sir` is strictly positive. -/
theorem mpiAmpOfSirDB_pos (sir : ℝ) : 0 < mpiAmpOfSirDB sir := by
  rw [mpiAmpOfSirDB_def]
  exact Real.rpow_pos_of_pos (by norm_num) (-sir / 20)

/-- `Papers.arxiv_2603_20995.sirDB` is a left inverse to
`Papers.arxiv_2603_20995.mpiAmpOfSirDB`. -/
theorem sirDB_mpiAmpOfSirDB (sir : ℝ) : sirDB (mpiAmpOfSirDB sir) = sir := by
  rw [sirDB_def, mpiAmpOfSirDB_def, Real.logb_rpow (by norm_num) (by norm_num)]
  ring

/-- `Papers.arxiv_2603_20995.mpiAmpOfSirDB` is a left inverse to
`Papers.arxiv_2603_20995.sirDB` on strictly positive field amplitude ratios `0 < ρ`. -/
theorem mpiAmpOfSirDB_sirDB {ρ : ℝ} (hρ : 0 < ρ) : mpiAmpOfSirDB (sirDB ρ) = ρ := by
  rw [mpiAmpOfSirDB_def, sirDB_def]
  have hexp : -(-20 * Real.logb 10 ρ) / 20 = Real.logb 10 ρ := by ring
  rw [hexp]
  exact Real.rpow_logb (by norm_num) (by norm_num) hρ

/-- `Papers.arxiv_2603_20995.mpiAmpOfSirDB` is strictly antitone: higher SIR yields smaller MPI
field amplitude ratio. -/
theorem strictAnti_mpiAmpOfSirDB : StrictAnti mpiAmpOfSirDB := by
  intro a b hab
  rw [mpiAmpOfSirDB_def, mpiAmpOfSirDB_def]
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)

/-- At `SIR = 18` dB, the MPI field amplitude ratio satisfies `mpiAmpOfSirDB 18 < 1 / 7`. -/
theorem mpiAmpOfSirDB_18_lt_one_seventh : mpiAmpOfSirDB 18 < 1 / 7 := by
  have h10 : (mpiAmpOfSirDB 18) ^ 10 < (1 / 7 : ℝ) ^ 10 := by
    rw [mpiAmpOfSirDB_def, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    have hexp : (-18 / 20 : ℝ) * (10 : ℕ) = (-9 : ℤ) := by norm_num
    rw [hexp, Real.rpow_intCast, zpow_neg]
    norm_num
  exact lt_of_pow_lt_pow_left₀ 10 (by positivity) h10

/-! ### 5. Optical multipath link carrier and benchmark instantiations -/

/-- Physical coherent-regime optical PAM-4 link with single-reflection multipath interference. -/
@[ext]
public structure OpticalMpiLink where
  /-- Positive optical bias `V_b > 3 / 2` ensuring strictly positive optical symbol powers. -/
  bias : ℝ
  /-- Nonnegative multipath interference field amplitude ratio `ρ ≥ 0`. -/
  mpiAmp : ℝ
  /-- Strictly positive optical carrier angular frequency `ω_o > 0`. -/
  carrierFreq : ℝ
  /-- Laser angular frequency drift `Δω` over the round-trip interval. -/
  freqDrift : ℝ
  /-- Nonnegative round-trip propagation delay `τ ≥ 0`. -/
  roundTripDelay : ℝ
  /-- Strict positivity margin `3 / 2 < bias` for all PAM-4 levels. -/
  hBias : (3 / 2 : ℝ) < bias
  /-- Nonnegativity `0 ≤ mpiAmp` of the multipath interference field amplitude ratio. -/
  hMpiAmp : 0 ≤ mpiAmp
  /-- Strict positivity `0 < carrierFreq` of the optical carrier angular frequency. -/
  hCarrierFreq : 0 < carrierFreq
  /-- Nonnegativity `0 ≤ roundTripDelay` of the round-trip propagation delay. -/
  hRoundTripDelay : 0 ≤ roundTripDelay

namespace OpticalMpiLink

/-- Extra multipath phase offset `Φ(t)` of link `L` at time `t`. -/
def phaseOffset (L : OpticalMpiLink) (t : ℝ) : ℝ :=
  mpiPhaseOffset L.carrierFreq L.freqDrift L.roundTripDelay t

/-- Definitional unfolding of `Papers.arxiv_2603_20995.OpticalMpiLink.phaseOffset`. -/
theorem phaseOffset_def (L : OpticalMpiLink) (t : ℝ) :
    L.phaseOffset t = mpiPhaseOffset L.carrierFreq L.freqDrift L.roundTripDelay t := rfl

/-- Multipath-induced bias fluctuation on link `L` at time `t` for current symbol `d`,
delayed symbol `dDelayed`, and phase noises `θ`, `θDelayed`. -/
noncomputable def biasFluctuation (L : OpticalMpiLink) (d dDelayed θ θDelayed t : ℝ) : ℝ :=
  mpiBiasFluctuation L.bias d dDelayed L.mpiAmp (L.phaseOffset t) θ θDelayed

/-- Definitional unfolding of `Papers.arxiv_2603_20995.OpticalMpiLink.biasFluctuation`. -/
theorem biasFluctuation_def (L : OpticalMpiLink) (d dDelayed θ θDelayed t : ℝ) :
    L.biasFluctuation d dDelayed θ θDelayed t =
      mpiBiasFluctuation L.bias d dDelayed L.mpiAmp (L.phaseOffset t) θ θDelayed := rfl

/-- Received electrical sample on link `L` at time `t` for current symbol `d`,
delayed symbol `dDelayed`, phase noises `θ`, `θDelayed`, and additive noise `noise`. -/
noncomputable def receivedSignal (L : OpticalMpiLink)
    (d dDelayed θ θDelayed noise t : ℝ) : ℝ :=
  Papers.arxiv_2603_20995.receivedSignal L.bias d dDelayed L.mpiAmp (L.phaseOffset t)
    θ θDelayed noise

/-- Definitional unfolding of `Papers.arxiv_2603_20995.OpticalMpiLink.receivedSignal`. -/
theorem receivedSignal_def (L : OpticalMpiLink) (d dDelayed θ θDelayed noise t : ℝ) :
    L.receivedSignal d dDelayed θ θDelayed noise t =
      Papers.arxiv_2603_20995.receivedSignal L.bias d dDelayed L.mpiAmp (L.phaseOffset t)
        θ θDelayed noise := rfl

/-- Every PAM-4 symbol level produces a strictly positive shifted optical power on `L`. -/
theorem bias_add_pam4Level_pos (L : OpticalMpiLink) (i : Fin 4) :
    0 < L.bias + pam4Level i :=
  Papers.arxiv_2603_20995.bias_add_pam4Level_pos L.hBias i

/-- Every `Papers.arxiv_2603_20995.OpticalMpiLink` has linear extinction ratio strictly above
`1`. -/
theorem one_lt_extinctionRatioLinear (L : OpticalMpiLink) :
    1 < extinctionRatioLinear L.bias :=
  Papers.arxiv_2603_20995.one_lt_extinctionRatioLinear L.hBias

/-- Every `Papers.arxiv_2603_20995.OpticalMpiLink` has strictly positive decibel extinction
ratio. -/
theorem extinctionRatioDB_pos (L : OpticalMpiLink) :
    0 < extinctionRatioDB L.bias :=
  Papers.arxiv_2603_20995.extinctionRatioDB_pos L.hBias

/-- Square-law field intensity expansion on `L` for PAM-4 symbols `pam4Level i` and
`pam4Level j`. -/
theorem normSq_phasor_sum (L : OpticalMpiLink) (i j : Fin 4) (θ θDelayed t : ℝ) :
    Complex.normSq (signalPhasor L.bias (pam4Level i) L.carrierFreq θ t +
      interfererPhasor L.bias (pam4Level j) L.mpiAmp L.carrierFreq
        L.freqDrift L.roundTripDelay θDelayed t) =
      (L.bias + pam4Level i) + L.mpiAmp ^ 2 * (L.bias + pam4Level j) +
        L.biasFluctuation (pam4Level i) (pam4Level j) θ θDelayed t := by
  rw [biasFluctuation_def, phaseOffset_def]
  exact normSq_signalPhasor_add_interfererPhasor
    (L.bias_add_pam4Level_pos i).le (L.bias_add_pam4Level_pos j).le
    L.mpiAmp L.carrierFreq L.freqDrift L.roundTripDelay θ θDelayed t

/-- Received signal on `L` expressed via the square-law complex phasor sum minus the
second-order interferer self-power plus additive noise. -/
theorem receivedSignal_eq_normSq_sub (L : OpticalMpiLink) (i j : Fin 4)
    (θ θDelayed noise t : ℝ) :
    L.receivedSignal (pam4Level i) (pam4Level j) θ θDelayed noise t =
      Complex.normSq (signalPhasor L.bias (pam4Level i) L.carrierFreq θ t +
        interfererPhasor L.bias (pam4Level j) L.mpiAmp L.carrierFreq
          L.freqDrift L.roundTripDelay θDelayed t) -
        L.mpiAmp ^ 2 * (L.bias + pam4Level j) + noise := by
  rw [receivedSignal_def, Papers.arxiv_2603_20995.receivedSignal_def,
    L.normSq_phasor_sum i j θ θDelayed t, L.biasFluctuation_def]
  ring

end OpticalMpiLink

/-- Concrete nominal optical link with the paper's bias `Vb = 7 / 2` (`3.5`),
MPI amplitude ratio `1 / 10` (`20` dB SIR), and unit normalized carrier/drift/delay. -/
noncomputable def paperNominalLink : OpticalMpiLink where
  bias := 7 / 2
  mpiAmp := 1 / 10
  carrierFreq := 1
  freqDrift := 1
  roundTripDelay := 1
  hBias := by norm_num
  hMpiAmp := by norm_num
  hCarrierFreq := by norm_num
  hRoundTripDelay := by norm_num

/-- Bias projection of `Papers.arxiv_2603_20995.paperNominalLink`. -/
@[simp] theorem paperNominalLink_bias : paperNominalLink.bias = 7 / 2 := rfl

/-- MPI amplitude projection of `Papers.arxiv_2603_20995.paperNominalLink`. -/
@[simp] theorem paperNominalLink_mpiAmp : paperNominalLink.mpiAmp = 1 / 10 := rfl

/-- Carrier frequency projection of `Papers.arxiv_2603_20995.paperNominalLink`. -/
@[simp] theorem paperNominalLink_carrierFreq : paperNominalLink.carrierFreq = 1 := rfl

/-- Frequency drift projection of `Papers.arxiv_2603_20995.paperNominalLink`. -/
@[simp] theorem paperNominalLink_freqDrift : paperNominalLink.freqDrift = 1 := rfl

/-- Round-trip delay projection of `Papers.arxiv_2603_20995.paperNominalLink`. -/
@[simp] theorem paperNominalLink_roundTripDelay : paperNominalLink.roundTripDelay = 1 := rfl

/-- The linear extinction ratio of `Papers.arxiv_2603_20995.paperNominalLink` equals `5 / 2`. -/
theorem paperNominalLink_extinctionRatioLinear :
    extinctionRatioLinear paperNominalLink.bias = 5 / 2 :=
  extinctionRatioLinear_paper

/-- Concrete benchmark optical link with bias `Vb = 7 / 2`, MPI amplitude ratio
`mpiAmpOfSirDB 18`, carrier frequency `1`, frequency drift `1`, and round-trip delay `1`. -/
noncomputable def paperBenchmarkLink : OpticalMpiLink where
  bias := 7 / 2
  mpiAmp := mpiAmpOfSirDB 18
  carrierFreq := 1
  freqDrift := 1
  roundTripDelay := 1
  hBias := by norm_num
  hMpiAmp := (mpiAmpOfSirDB_pos 18).le
  hCarrierFreq := by norm_num
  hRoundTripDelay := by norm_num

/-- Bias projection of `Papers.arxiv_2603_20995.paperBenchmarkLink`. -/
@[simp] theorem paperBenchmarkLink_bias : paperBenchmarkLink.bias = 7 / 2 := rfl

/-- MPI amplitude projection of `Papers.arxiv_2603_20995.paperBenchmarkLink`. -/
@[simp] theorem paperBenchmarkLink_mpiAmp :
    paperBenchmarkLink.mpiAmp = mpiAmpOfSirDB 18 := rfl

/-- Carrier frequency projection of `Papers.arxiv_2603_20995.paperBenchmarkLink`. -/
@[simp] theorem paperBenchmarkLink_carrierFreq : paperBenchmarkLink.carrierFreq = 1 := rfl

/-- Frequency drift projection of `Papers.arxiv_2603_20995.paperBenchmarkLink`. -/
@[simp] theorem paperBenchmarkLink_freqDrift : paperBenchmarkLink.freqDrift = 1 := rfl

/-- Round-trip delay projection of `Papers.arxiv_2603_20995.paperBenchmarkLink`. -/
@[simp] theorem paperBenchmarkLink_roundTripDelay :
    paperBenchmarkLink.roundTripDelay = 1 := rfl

/-- The MPI field amplitude ratio of `Papers.arxiv_2603_20995.paperBenchmarkLink` is strictly
below `1 / 7`. -/
theorem paperBenchmarkLink_mpiAmp_lt : paperBenchmarkLink.mpiAmp < 1 / 7 :=
  mpiAmpOfSirDB_18_lt_one_seventh

/-- The decibel SIR of `Papers.arxiv_2603_20995.paperBenchmarkLink` equals `18` dB. -/
theorem paperBenchmarkLink_sirDB : sirDB paperBenchmarkLink.mpiAmp = 18 :=
  sirDB_mpiAmpOfSirDB 18

/-- The linear extinction ratio of `Papers.arxiv_2603_20995.paperBenchmarkLink` equals `5 / 2`. -/
theorem paperBenchmarkLink_extinctionRatioLinear :
    extinctionRatioLinear paperBenchmarkLink.bias = 5 / 2 :=
  extinctionRatioLinear_paper

end Papers.arxiv_2603_20995

end
