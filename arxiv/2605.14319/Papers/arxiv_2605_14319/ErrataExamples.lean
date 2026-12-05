module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wilten Nicola, Sue Ann Campbell,
   "Approximate Macroscopic Dynamics of Spiking Neural Networks Based on Solutions to the
   Transport Equation", arXiv:2605.14319 (v1), https://arxiv.org/abs/2605.14319v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14319.NeuronModels
public import Papers.arxiv_2605_14319.FluxInversion
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Genuine-Carrier Counterexamples to Source Formula Discrepancies

This module constructs compiling counterexamples under the paper's standing assumptions for the
five closed-form expression discrepancies in `arXiv:2605.14319v1` documented in
`README.md#formalization-notes`:

1. The LIF oscillation rate (`main.tex`, equation 36) writes `log(vThr + I)` instead of
   `log(-vThr + I)`, yielding a negative rate at `(vReset, vThr, I) = (-60, -40, -35)`.
2. The LIF inverse phase transform (`main.tex`, equations 34–35) omits the minus sign in the
   exponential `exp(-u / Ω_{LIF}(I))`, mapping `u = 1 / 2` outside `[vReset, vThr]`.
3. The QIF oscillation rate (`main.tex`, equation 38) writes the reciprocal of the true frequency,
   yielding `π / 2` instead of `2 / π` at `(vReset, vThr, I) = (-1, 1, 1)`.
4. The QIF boundary characteristic (`main.tex`, equation 37) carries a minus sign in front of
   `mod(-Ω_{QIF}(I) * t, 1)`, mapping `t = π / 8` outside `[-1, 1]` at `(vReset, vThr, I) =
   (-1, 1, 1)`.
5. The inverse characteristic time map (`main.tex`, equation 42 and `\label{eqfr1}`) writes
   `(g(v) - 1) / Ω(I)` instead of `(1 - g(v)) / Ω(I)`, taking negative values on `[vReset, vThr]`
   and causing `R(R⁻¹(z))` to fail to invert `R` on `(0, Ω(I)⁻¹)`.

## Main declarations

- `Papers.arxiv_2605_14319.paperLifOscillationRate_counterexample`
- `Papers.arxiv_2605_14319.paperLifInvPhaseTransform_counterexample`
- `Papers.arxiv_2605_14319.paperQifOscillationRate_counterexample`
- `Papers.arxiv_2605_14319.paperQifBoundaryCharacteristic_counterexample`
- `Papers.arxiv_2605_14319.paperInvTimeMap_neg_counterexample`
- `Papers.arxiv_2605_14319.paperInvFluxOperator_right_inv_counterexample`

## Source correspondence

- `main.tex` (`arXiv:2605.14319v1`): equations 34–38, equation 42,
  and `\label{eqfr1}`, paired with `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2605_14319

open MeasureTheory Set

public section

/-! ### 1. LIF Oscillation Rate (`main.tex`, equation 36) -/

/-- Uncorrected LIF oscillation rate `(log(-vReset + I) - log(vThr + I))⁻¹` written in
`arXiv:2605.14319v1`, equation 36. -/
@[expose] noncomputable def paperLifOscillationRate (vReset vThr I : ℝ) : ℝ :=
  (Real.log (-vReset + I) - Real.log (vThr + I))⁻¹

theorem paperLifOscillationRate_def (vReset vThr I : ℝ) :
    paperLifOscillationRate vReset vThr I =
      (Real.log (-vReset + I) - Real.log (vThr + I))⁻¹ :=
  rfl

@[simp]
theorem paperLifOscillationRate_apply (vReset vThr I : ℝ) :
    paperLifOscillationRate vReset vThr I =
      (Real.log (-vReset + I) - Real.log (vThr + I))⁻¹ :=
  rfl

/-- Standing hypotheses `vReset < vThr < I` and excitation-driven condition hold for the LIF
parameters `(vReset, vThr, I) = (-60, -40, -35)`. -/
theorem lif_standing_hypotheses : IsExcitationDriven lifDrift (-60) (-40) (-35) :=
  (isExcitationDriven_lif_iff (by norm_num)).mpr (by norm_num)

/-- At `(vReset, vThr, I) = (-60, -40, -35)`, `paperLifOscillationRate` is strictly negative
whereas the true LIF oscillation rate is strictly positive. -/
theorem paperLifOscillationRate_counterexample :
    paperLifOscillationRate (-60) (-40) (-35) ≠ oscillationRate lifDrift (-60) (-40) (-35) := by
  have hpaper_neg : paperLifOscillationRate (-60) (-40) (-35) < 0 := by
    rw [paperLifOscillationRate_def, inv_lt_zero]
    have hneg : (-40 : ℝ) + (-35) = -(75 : ℝ) := by norm_num
    have hreset : -(-60 : ℝ) + (-35) = 25 := by norm_num
    rw [hneg, hreset, Real.log_neg_eq_log]
    have hlog : Real.log 25 < Real.log 75 := Real.log_lt_log (by norm_num) (by norm_num)
    linarith
  have htrue_pos : 0 < oscillationRate lifDrift (-60) (-40) (-35) := by
    rw [oscillationRate_lif (by norm_num) (by norm_num)]
    exact lifOscillationRate_pos (by norm_num) (by norm_num)
  linarith

/-! ### 2. LIF Inverse Phase Transform (`main.tex`, equations 34–35) -/

/-- Uncorrected LIF inverse phase transform `I - exp(u / Ω_{LIF}(I)) * (-vReset + I)` written in
`arXiv:2605.14319v1`, equations 34–35. -/
@[expose] noncomputable def paperLifInvPhaseTransform (vReset vThr I u : ℝ) : ℝ :=
  I - Real.exp (u / lifOscillationRate vReset vThr I) * (-vReset + I)

theorem paperLifInvPhaseTransform_def (vReset vThr I u : ℝ) :
    paperLifInvPhaseTransform vReset vThr I u =
      I - Real.exp (u / lifOscillationRate vReset vThr I) * (-vReset + I) :=
  rfl

@[simp]
theorem paperLifInvPhaseTransform_apply (vReset vThr I u : ℝ) :
    paperLifInvPhaseTransform vReset vThr I u =
      I - Real.exp (u / lifOscillationRate vReset vThr I) * (-vReset + I) :=
  rfl

/-- At `(vReset, vThr, I) = (-60, -40, -35)` and `u = 1 / 2`, `paperLifInvPhaseTransform` lies
strictly below `vReset = -60` and hence outside `[vReset, vThr]`. -/
theorem paperLifInvPhaseTransform_not_mem_Icc :
    paperLifInvPhaseTransform (-60) (-40) (-35) (1 / 2) ∉ Icc (-60 : ℝ) (-40) := by
  have hΩ_pos : 0 < lifOscillationRate (-60) (-40) (-35) :=
    lifOscillationRate_pos (by norm_num) (by norm_num)
  have hexp_gt : 1 < Real.exp ((1 / 2 : ℝ) / lifOscillationRate (-60) (-40) (-35)) :=
    Real.one_lt_exp_iff.mpr (div_pos (by norm_num) hΩ_pos)
  rw [paperLifInvPhaseTransform_def, mem_Icc, not_and_or]
  left
  have hmul : 25 < Real.exp ((1 / 2 : ℝ) / lifOscillationRate (-60) (-40) (-35)) *
      (-(-60 : ℝ) + (-35)) := by
    nlinarith
  linarith

/-- At `(vReset, vThr, I) = (-60, -40, -35)` and `u = 1 / 2`, `paperLifInvPhaseTransform` differs
from the true inverse phase transform `invPhaseTransform lifDrift`. -/
theorem paperLifInvPhaseTransform_counterexample :
    paperLifInvPhaseTransform (-60) (-40) (-35) (1 / 2) ≠
      invPhaseTransform lifDrift (-60) (-40) (-35) (1 / 2) := by
  have hmem : invPhaseTransform lifDrift (-60) (-40) (-35) (1 / 2) ∈ Icc (-60 : ℝ) (-40) :=
    invPhaseTransform_mem_Icc (by norm_num) continuous_neg.continuousOn
      lif_standing_hypotheses (by norm_num)
  intro heq
  exact paperLifInvPhaseTransform_not_mem_Icc (heq ▸ hmem)

/-! ### 3. QIF Oscillation Rate (`main.tex`, equation 38) -/

/-- Uncorrected QIF oscillation rate `(arctan(vThr / √I) - arctan(vReset / √I)) / √I` written
in `arXiv:2605.14319v1`, equation 38. -/
@[expose] noncomputable def paperQifOscillationRate (vReset vThr I : ℝ) : ℝ :=
  (Real.arctan (vThr / Real.sqrt I) - Real.arctan (vReset / Real.sqrt I)) / Real.sqrt I

theorem paperQifOscillationRate_def (vReset vThr I : ℝ) :
    paperQifOscillationRate vReset vThr I =
      (Real.arctan (vThr / Real.sqrt I) - Real.arctan (vReset / Real.sqrt I)) / Real.sqrt I :=
  rfl

@[simp]
theorem paperQifOscillationRate_apply (vReset vThr I : ℝ) :
    paperQifOscillationRate vReset vThr I =
      (Real.arctan (vThr / Real.sqrt I) - Real.arctan (vReset / Real.sqrt I)) / Real.sqrt I :=
  rfl

/-- Standing hypotheses `vReset < vThr` and `0 < I` hold for the QIF parameters
`(vReset, vThr, I) = (-1, 1, 1)`. -/
theorem qif_standing_hypotheses : IsExcitationDriven qifDrift (-1) 1 1 :=
  isExcitationDriven_qif_of_pos (by norm_num)

/-- At `(vReset, vThr, I) = (-1, 1, 1)`, the true QIF oscillation rate equals `2 / π`. -/
theorem oscillationRate_qif_example : oscillationRate qifDrift (-1) 1 1 = 2 / Real.pi := by
  rw [oscillationRate_qif (by norm_num) (by norm_num), qifOscillationRate_def]
  simp only [Real.sqrt_one, div_one, Real.arctan_one, Real.arctan_neg]
  ring

/-- At `(vReset, vThr, I) = (-1, 1, 1)`, `paperQifOscillationRate` evaluates to `π / 2`. -/
theorem paperQifOscillationRate_example : paperQifOscillationRate (-1) 1 1 = Real.pi / 2 := by
  rw [paperQifOscillationRate_def]
  simp only [Real.sqrt_one, div_one, Real.arctan_one, Real.arctan_neg]
  ring

/-- At `(vReset, vThr, I) = (-1, 1, 1)`, `paperQifOscillationRate` differs from the true QIF
oscillation rate because `π ^ 2 ≠ 4`. -/
theorem paperQifOscillationRate_counterexample :
    paperQifOscillationRate (-1) 1 1 ≠ oscillationRate qifDrift (-1) 1 1 := by
  rw [paperQifOscillationRate_example, oscillationRate_qif_example]
  have hpi_pos : 0 < Real.pi := Real.pi_pos
  have hpi_gt : 3 < Real.pi := Real.pi_gt_three
  intro heq
  have hsq : Real.pi ^ 2 = 4 := by
    have hmul := congrArg (fun x ↦ x * (2 * Real.pi)) heq
    field_simp [hpi_pos.ne'] at hmul
    nlinarith
  nlinarith

/-! ### 4. QIF Boundary Characteristic (`main.tex`, equation 37) -/

/-- Uncorrected QIF boundary characteristic
`√I * tan(-mod(-Ω_{QIF}(I) * t, 1) * √I / Ω_{QIF}(I) + arctan(vReset / √I))` written in
`arXiv:2605.14319v1`, equation 37. -/
@[expose] noncomputable def paperQifBoundaryCharacteristic (vReset vThr I t : ℝ) : ℝ :=
  Real.sqrt I *
    Real.tan (-modOne (-qifOscillationRate vReset vThr I * t) * Real.sqrt I /
      qifOscillationRate vReset vThr I + Real.arctan (vReset / Real.sqrt I))

theorem paperQifBoundaryCharacteristic_def (vReset vThr I t : ℝ) :
    paperQifBoundaryCharacteristic vReset vThr I t =
      Real.sqrt I *
        Real.tan (-modOne (-qifOscillationRate vReset vThr I * t) * Real.sqrt I /
          qifOscillationRate vReset vThr I + Real.arctan (vReset / Real.sqrt I)) :=
  rfl

@[simp]
theorem paperQifBoundaryCharacteristic_apply (vReset vThr I t : ℝ) :
    paperQifBoundaryCharacteristic vReset vThr I t =
      Real.sqrt I *
        Real.tan (-modOne (-qifOscillationRate vReset vThr I * t) * Real.sqrt I /
          qifOscillationRate vReset vThr I + Real.arctan (vReset / Real.sqrt I)) :=
  rfl

private lemma qif_example_modOne :
    modOne (-qifOscillationRate (-1) 1 1 * (Real.pi / 8)) = 3 / 4 := by
  have hΩ : qifOscillationRate (-1) 1 1 = 2 / Real.pi := by
    rw [← oscillationRate_qif (by norm_num) (by norm_num), oscillationRate_qif_example]
  have harg : -qifOscillationRate (-1) 1 1 * (Real.pi / 8) = -(1 / 4 : ℝ) := by
    rw [hΩ]
    field_simp [Real.pi_ne_zero]
    ring
  rw [harg, modOne_neg_of_mem_Ioo (by norm_num) (by norm_num)]
  norm_num

/-- At `(vReset, vThr, I) = (-1, 1, 1)` and `t = π / 8`, the true QIF boundary characteristic
equals `tan(π / 8)`. -/
theorem qifBoundaryCharacteristic_example :
    qifBoundaryCharacteristic (-1) 1 1 (Real.pi / 8) = Real.tan (Real.pi / 8) := by
  have hΩ : qifOscillationRate (-1) 1 1 = 2 / Real.pi := by
    rw [← oscillationRate_qif (by norm_num) (by norm_num), oscillationRate_qif_example]
  rw [qifBoundaryCharacteristic_def, qifInvPhaseTransform_def, qif_example_modOne, hΩ]
  simp only [Real.sqrt_one, mul_one, one_mul, div_one, Real.arctan_neg]
  rw [Real.arctan_one]
  congr 1
  field_simp [Real.pi_ne_zero]
  ring

/-- `0 < tan(π / 8)` and `tan(π / 8) < 1`. -/
theorem tan_pi_div_eight_mem_Ioo :
    Real.tan (Real.pi / 8) ∈ Ioo (0 : ℝ) 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have h0 : (0 : ℝ) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have h8 : Real.pi / 8 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have h4 : Real.pi / 4 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  refine ⟨?_, ?_⟩
  · calc (0 : ℝ) = Real.tan 0 := Real.tan_zero.symm
      _ < Real.tan (Real.pi / 8) := Real.strictMonoOn_tan h0 h8 (by linarith)
  · calc Real.tan (Real.pi / 8) < Real.tan (Real.pi / 4) :=
          Real.strictMonoOn_tan h8 h4 (by linarith)
      _ = 1 := Real.tan_pi_div_four

/-- At `(vReset, vThr, I) = (-1, 1, 1)` and `t = π / 8`, `paperQifBoundaryCharacteristic`
equals `tan(-(5 * π / 8))` and satisfies `1 < tan(-(5 * π / 8))`. -/
theorem paperQifBoundaryCharacteristic_example :
    paperQifBoundaryCharacteristic (-1) 1 1 (Real.pi / 8) = Real.tan (-(5 * Real.pi / 8)) ∧
      1 < Real.tan (-(5 * Real.pi / 8)) := by
  have hΩ : qifOscillationRate (-1) 1 1 = 2 / Real.pi := by
    rw [← oscillationRate_qif (by norm_num) (by norm_num), oscillationRate_qif_example]
  have heq : paperQifBoundaryCharacteristic (-1) 1 1 (Real.pi / 8) =
      Real.tan (-(5 * Real.pi / 8)) := by
    rw [paperQifBoundaryCharacteristic_def, qif_example_modOne, hΩ]
    simp only [Real.sqrt_one, mul_one, one_mul, neg_div, div_one, Real.arctan_neg]
    rw [Real.arctan_one]
    congr 1
    field_simp [Real.pi_ne_zero]
    ring
  refine ⟨heq, ?_⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  have h4 : Real.pi / 4 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := ⟨by linarith, by linarith⟩
  have h38 : 3 * Real.pi / 8 ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith, by linarith⟩
  have hshift : -(5 * Real.pi / 8) + Real.pi = 3 * Real.pi / 8 := by ring
  calc (1 : ℝ) = Real.tan (Real.pi / 4) := Real.tan_pi_div_four.symm
    _ < Real.tan (3 * Real.pi / 8) := Real.strictMonoOn_tan h4 h38 (by linarith)
    _ = Real.tan (-(5 * Real.pi / 8) + Real.pi) := by rw [hshift]
    _ = Real.tan (-(5 * Real.pi / 8)) := Real.tan_add_pi _

/-- At `(vReset, vThr, I) = (-1, 1, 1)` and `t = π / 8`, `paperQifBoundaryCharacteristic` lies
outside `[-1, 1]` and differs from `invPhaseTransform qifDrift (-1) 1 1 (mod(-Ω * t, 1))`. -/
theorem paperQifBoundaryCharacteristic_counterexample :
    paperQifBoundaryCharacteristic (-1) 1 1 (Real.pi / 8) ∉ Icc (-1 : ℝ) 1 ∧
      paperQifBoundaryCharacteristic (-1) 1 1 (Real.pi / 8) ≠
        invPhaseTransform qifDrift (-1) 1 1
          (modOne (-oscillationRate qifDrift (-1) 1 1 * (Real.pi / 8))) := by
  obtain ⟨hpaper_eq, hgt_one⟩ := paperQifBoundaryCharacteristic_example
  refine ⟨?_, ?_⟩
  · rw [hpaper_eq, mem_Icc, not_and_or]
    right
    linarith
  · rw [← qifBoundaryCharacteristic_eq (by norm_num) (by norm_num),
      qifBoundaryCharacteristic_example, hpaper_eq]
    have hlt_one : Real.tan (Real.pi / 8) < 1 := tan_pi_div_eight_mem_Ioo.2
    linarith

/-! ### 5. Inverse Time Map and Inverse Flux Operator (`main.tex`, eq. 42 & `\label{eqfr1}`) -/

/-- Uncorrected inverse characteristic time map `(g(v) - 1) / Ω(I)` written in
`arXiv:2605.14319v1`, equation 42 and `\label{eqfr1}`. -/
@[expose] noncomputable def paperInvTimeMap (F : ℝ → ℝ) (vReset vThr I v : ℝ) : ℝ :=
  (phaseTransform F vReset vThr I v - 1) / oscillationRate F vReset vThr I

theorem paperInvTimeMap_def (F : ℝ → ℝ) (vReset vThr I v : ℝ) :
    paperInvTimeMap F vReset vThr I v =
      (phaseTransform F vReset vThr I v - 1) / oscillationRate F vReset vThr I :=
  rfl

@[simp]
theorem paperInvTimeMap_apply (F : ℝ → ℝ) (vReset vThr I v : ℝ) :
    paperInvTimeMap F vReset vThr I v =
      (phaseTransform F vReset vThr I v - 1) / oscillationRate F vReset vThr I :=
  rfl

/-- Uncorrected inverse flux operator `z((g(v) - 1) / Ω(I)) / (F(v) + I)` written in
`arXiv:2605.14319v1`, `\label{eqfr1}`. -/
@[expose] noncomputable def paperInvFluxOperator (F : ℝ → ℝ) (vReset vThr I : ℝ)
    (z : ℝ → ℝ) (v : ℝ) : ℝ :=
  z (paperInvTimeMap F vReset vThr I v) / (F v + I)

theorem paperInvFluxOperator_def (F : ℝ → ℝ) (vReset vThr I : ℝ) (z : ℝ → ℝ) :
    paperInvFluxOperator F vReset vThr I z = fun v ↦
      z (paperInvTimeMap F vReset vThr I v) / (F v + I) :=
  rfl

@[simp]
theorem paperInvFluxOperator_apply (F : ℝ → ℝ) (vReset vThr I : ℝ) (z : ℝ → ℝ) (v : ℝ) :
    paperInvFluxOperator F vReset vThr I z v =
      z (paperInvTimeMap F vReset vThr I v) / (F v + I) :=
  rfl

/-- At `(vReset, vThr, I) = (-60, -40, -35)` and interior voltage `v = -50`, `paperInvTimeMap`
takes a strictly negative value instead of lying in `(0, Ω(I)⁻¹)`. -/
theorem paperInvTimeMap_neg_counterexample :
    paperInvTimeMap lifDrift (-60) (-40) (-35) (-50) < 0 := by
  have hv : (-60 : ℝ) < -40 := by norm_num
  have hcont : ContinuousOn lifDrift (Icc (-60) (-40)) := continuous_neg.continuousOn
  have hex := lif_standing_hypotheses
  have hΩ_pos : 0 < oscillationRate lifDrift (-60) (-40) (-35) :=
    oscillationRate_pos hv hcont hex
  have hg_lt : phaseTransform lifDrift (-60) (-40) (-35) (-50) < 1 := by
    calc phaseTransform lifDrift (-60) (-40) (-35) (-50)
        < phaseTransform lifDrift (-60) (-40) (-35) (-40) :=
          phaseTransform_strictMonoOn hv hcont hex (by norm_num) (by norm_num) (by norm_num)
      _ = 1 := phaseTransform_right hv hcont hex
  rw [paperInvTimeMap_def]
  exact div_neg_of_neg_of_pos (sub_neg.mpr hg_lt) hΩ_pos

/-- For `z(s) = 1` on `(0, Ω(I)⁻¹)` and `z(s) = 0` for `s ≤ 0`, `fluxOperator` composed with
`paperInvFluxOperator` evaluates to `0` rather than `z(t) = 1` at every
`t ∈ (0, Ω(I)⁻¹)`. -/
theorem paperInvFluxOperator_right_inv_counterexample :
    ∀ t ∈ Ioo (0 : ℝ) (oscillationRate lifDrift (-60) (-40) (-35))⁻¹,
      fluxOperator lifDrift (-60) (-40) (-35)
        (paperInvFluxOperator lifDrift (-60) (-40) (-35)
          (fun s ↦ if 0 < s then (1 : ℝ) else 0)) t ≠
        (fun s ↦ if 0 < s then (1 : ℝ) else 0) t := by
  intro t ht
  have hv : (-60 : ℝ) < -40 := by norm_num
  have hcont : ContinuousOn lifDrift (Icc (-60) (-40)) := continuous_neg.continuousOn
  have hex := lif_standing_hypotheses
  have hΩ_pos : 0 < oscillationRate lifDrift (-60) (-40) (-35) :=
    oscillationRate_pos hv hcont hex
  have hv_mem : constBoundaryCharacteristic lifDrift (-60) (-40) (-35) t ∈ Icc (-60 : ℝ) (-40) :=
    Ioo_subset_Icc_self (constBoundaryCharacteristic_mem_Ioo hv hcont hex ht)
  have hpos : lifDrift (constBoundaryCharacteristic lifDrift (-60) (-40) (-35) t) + (-35) ≠ 0 :=
    (hex _ hv_mem).ne'
  have hg_le : phaseTransform lifDrift (-60) (-40) (-35)
      (constBoundaryCharacteristic lifDrift (-60) (-40) (-35) t) ≤ 1 :=
    (phaseTransform_mem_Icc hv hcont hex hv_mem).2
  have htInv_nonpos : paperInvTimeMap lifDrift (-60) (-40) (-35)
      (constBoundaryCharacteristic lifDrift (-60) (-40) (-35) t) ≤ 0 := by
    rw [paperInvTimeMap_def]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hg_le) hΩ_pos.le
  have hlhs : fluxOperator lifDrift (-60) (-40) (-35)
      (paperInvFluxOperator lifDrift (-60) (-40) (-35)
        (fun s ↦ if 0 < s then (1 : ℝ) else 0)) t = 0 := by
    rw [fluxOperator_apply, paperInvFluxOperator_apply, div_mul_cancel₀ _ hpos]
    exact ite_eq_right_iff.mpr (fun hlt ↦ absurd hlt (not_lt.mpr htInv_nonpos))
  have hrhs : (fun s ↦ if 0 < s then (1 : ℝ) else 0) t = 1 :=
    ite_eq_left_iff.mpr (fun hnlt ↦ absurd ht.1 hnlt)
  rw [hlhs, hrhs]
  norm_num

end

end Papers.arxiv_2605_14319
