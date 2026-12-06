module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ishanu Chattopadhyay, "Thermodynamic
   Measure of Intelligence", arXiv:2606.20231 (v1), https://arxiv.org/abs/2606.20231. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_20231.Defs
public import Mathlib.Probability.Distributions.Gamma
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma

import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.IncompleteGamma.Basic
import Mathlib.Probability.Distributions.Bernoulli

/-!
# Thermodynamic Intelligence of Maxwell's Demons

This module formalizes the physical fluctuation-theorem and three-dimensional Maxwell–Boltzmann
velocity-selection Maxwell demon calculations of `arXiv:2606.20231v1`, proved under standard Lean
axioms.

## Main declarations

* `Papers.arxiv_2606_20231.fluctuation_demon_passive_prob`,
  `Papers.arxiv_2606_20231.fluctuation_demon_amplification`,
  `Papers.arxiv_2606_20231.fluctuation_demon_logLiftScale`,
  `Papers.arxiv_2606_20231.fluctuation_demon_partition_amplification`, and
  `Papers.arxiv_2606_20231.exists_fluctuation_demon_nonvacuity_witness`: fluctuation-theorem passive
  exponential suppression, order-one probability-measure demon amplification and log-lift scaling,
  partitioned two-event specialization, and constructive non-vacuity witness on disjoint events.
* `Papers.arxiv_2606_20231.maxwellBoltzmann_gammaPDFReal`,
  `Papers.arxiv_2606_20231.demonTailProb`,
  `Papers.arxiv_2606_20231.demonTailProb_eq_upperIncompleteGamma`,
  `Papers.arxiv_2606_20231.demonTailProb_eq_erfc_add`, and
  `Papers.arxiv_2606_20231.demonExcessEnergy`: three-dimensional Maxwell–Boltzmann kinetic
  energy density on `ProbabilityTheory.gammaMeasure (3 / 2) 1`, exact upper-incomplete-Gamma and
  `\mathrm{erfc}` tail probability formulas, conditional mean energy, and excess kinetic energy.
* `Papers.arxiv_2606_20231.demonEntropyReductionProxy`,
  `Papers.arxiv_2606_20231.demonLogLiftProxy`, `Papers.arxiv_2606_20231.demonCutoffSpeed`,
  and `Papers.arxiv_2606_20231.demonExcessHeat`: one-shot half-chamber entropy-reduction proxy,
  cutoff speed inversion, excess sorted heat, and linear particle-count scaling.

## Source correspondence

* Section IV.A (`sec:demon`), fluctuation-theorem demon (`main.tex:811-860`), Eq.
  `eq:fluctuation_demon_scale`, and Appendix C.5 Eq. `eq:appendix_fluctuation_demon`
  (`main.tex:1923-1938`).
* Section IV.A (`sec:demon`), three-dimensional Maxwell–Boltzmann velocity-selection demon
  (`main.tex:862-967`), Eqs. `eq:demon_entropy` and `eq:demon_logI`, and Appendix C.6 Eq.
  `eq:appendix_velocity_demon` (`main.tex:1939-1962`).
-/

public section

namespace Papers.arxiv_2606_20231

open MeasureTheory ProbabilityTheory Set

section FluctuationDemon

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Passive fluctuation-theorem inversion: if the ratio of forward entropy-producing probability
to reverse entropy-reducing probability equals `exp (ΔS / kB)` with positive reverse mass, then
the reverse event has passive probability `P₀(A_pos) * exp (-ΔS / kB)`. -/
theorem fluctuation_demon_passive_prob (P₀ : Measure Ω) {A_pos A_neg : Set Ω} {ΔS kB : ℝ}
    (h_neg : 0 < P₀.real A_neg)
    (h_ft : P₀.real A_pos / P₀.real A_neg = Real.exp (ΔS / kB)) :
    P₀.real A_neg = P₀.real A_pos * Real.exp (-(ΔS / kB)) := by
  have hpos_eq : P₀.real A_pos = Real.exp (ΔS / kB) * P₀.real A_neg :=
    (div_eq_iff h_neg.ne').1 h_ft
  rw [hpos_eq, Real.exp_neg, mul_comm (Real.exp (ΔS / kB)), mul_assoc,
    mul_inv_cancel₀ (Real.exp_ne_zero _), mul_one]

/-- Multiplicative amplification of a fluctuation-theorem demon under probability measures `P, P₀`
with positive coarse-grained forward passive mass `0 < P₀(A_pos)` and positive demon reverse mass
`0 < P(A_neg)`:
`I + 1 = (P(A_neg) / P₀(A_pos)) * exp (ΔS / kB)`, sandwiched between
`P(A_neg) * exp (ΔS / kB)` and `P₀(A_pos)⁻¹ * exp (ΔS / kB)`. -/
theorem fluctuation_demon_amplification {P P₀ : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P₀]
    {A_pos A_neg : Set Ω} {ΔS kB : ℝ}
    (h_pos : 0 < P₀.real A_pos) (h_neg : 0 < P₀.real A_neg)
    (h_ft : P₀.real A_pos / P₀.real A_neg = Real.exp (ΔS / kB))
    (h_det : 0 < P.real A_neg) :
    rareValidLift P P₀ A_neg + 1 = (P.real A_neg / P₀.real A_pos) * Real.exp (ΔS / kB) ∧
      P.real A_neg * Real.exp (ΔS / kB) ≤ rareValidLift P P₀ A_neg + 1 ∧
      rareValidLift P P₀ A_neg + 1 ≤ (P₀.real A_pos)⁻¹ * Real.exp (ΔS / kB) := by
  have hP₀_le_one : P₀.real A_pos ≤ 1 := measureReal_le_one
  have hP_le_one : P.real A_neg ≤ 1 := measureReal_le_one
  have hP₀_neg : P₀.real A_neg = P₀.real A_pos * Real.exp (-(ΔS / kB)) :=
    fluctuation_demon_passive_prob P₀ h_neg h_ft
  have h_eq :
      rareValidLift P P₀ A_neg + 1 = (P.real A_neg / P₀.real A_pos) * Real.exp (ΔS / kB) := by
    rw [rareValidLift_add_one P P₀ h_neg.ne', hP₀_neg, Real.exp_neg]
    field_simp [h_pos.ne', Real.exp_ne_zero (ΔS / kB)]
  have hexp_pos : 0 < Real.exp (ΔS / kB) := Real.exp_pos _
  have hlo : P.real A_neg ≤ P.real A_neg / P₀.real A_pos := by
    calc
      P.real A_neg = P.real A_neg / 1 := (div_one _).symm
      _ ≤ P.real A_neg / P₀.real A_pos :=
        div_le_div_of_nonneg_left h_det.le h_pos hP₀_le_one
  have hhi : P.real A_neg / P₀.real A_pos ≤ (P₀.real A_pos)⁻¹ := by
    calc
      P.real A_neg / P₀.real A_pos ≤ 1 / P₀.real A_pos :=
        div_le_div_of_nonneg_right hP_le_one h_pos.le
      _ = (P₀.real A_pos)⁻¹ := one_div _
  refine ⟨h_eq, ?_, ?_⟩
  · rw [h_eq]
    exact mul_le_mul_of_nonneg_right hlo hexp_pos.le
  · rw [h_eq]
    exact mul_le_mul_of_nonneg_right hhi hexp_pos.le

/-- Single-logarithmic thermodynamic intelligence scale `L = (ΔS / kB) / log 10 + O(1)` of a
fluctuation-theorem demon under probability measures `P, P₀` with `0 < P₀(A_pos)` and
`0 < P(A_neg)`. -/
theorem fluctuation_demon_logLiftScale {P P₀ : Measure Ω}
    [IsProbabilityMeasure P] [IsProbabilityMeasure P₀]
    {A_pos A_neg : Set Ω} {ΔS kB : ℝ}
    (h_pos : 0 < P₀.real A_pos) (h_neg : 0 < P₀.real A_neg)
    (h_ft : P₀.real A_pos / P₀.real A_neg = Real.exp (ΔS / kB))
    (h_det : 0 < P.real A_neg) :
    logLiftScale (rareValidLift P P₀ A_neg) =
        (ΔS / kB) / Real.log 10 + Real.logb 10 (P.real A_neg / P₀.real A_pos) ∧
      (ΔS / kB) / Real.log 10 + Real.logb 10 (P.real A_neg) ≤
        logLiftScale (rareValidLift P P₀ A_neg) ∧
      logLiftScale (rareValidLift P P₀ A_neg) ≤
        (ΔS / kB) / Real.log 10 - Real.logb 10 (P₀.real A_pos) := by
  have hamp := fluctuation_demon_amplification h_pos h_neg h_ft h_det
  have hratio_pos : 0 < P.real A_neg / P₀.real A_pos := div_pos h_det h_pos
  have hexp_pos : 0 < Real.exp (ΔS / kB) := Real.exp_pos _
  have hlog_exp : Real.logb 10 (Real.exp (ΔS / kB)) = (ΔS / kB) / Real.log 10 := by
    rw [Real.logb, Real.log_exp]
  have h10 : (1 : ℝ) < 10 := by norm_num
  have h_eq :
      logLiftScale (rareValidLift P P₀ A_neg) =
        (ΔS / kB) / Real.log 10 + Real.logb 10 (P.real A_neg / P₀.real A_pos) := by
    rw [logLiftScale_def, hamp.1, Real.logb_mul hratio_pos.ne' hexp_pos.ne', hlog_exp, add_comm]
  refine ⟨h_eq, ?_, ?_⟩
  · rw [logLiftScale_def]
    have hmul_pos : 0 < P.real A_neg * Real.exp (ΔS / kB) := mul_pos h_det hexp_pos
    have hmono := Real.logb_le_logb_of_le h10 hmul_pos hamp.2.1
    rw [Real.logb_mul h_det.ne' hexp_pos.ne', hlog_exp, add_comm] at hmono
    exact hmono
  · rw [logLiftScale_def]
    have hlift_pos : 0 < rareValidLift P P₀ A_neg + 1 := by
      rw [hamp.1]
      exact mul_pos hratio_pos hexp_pos
    have hmono := Real.logb_le_logb_of_le h10 hlift_pos hamp.2.2
    rw [Real.logb_mul (inv_ne_zero h_pos.ne') hexp_pos.ne', Real.logb_inv, hlog_exp] at hmono
    linarith

/-- Two-event partition specialization of fluctuation-theorem demon scaling: if
`P₀(A_pos) + P₀(A_neg) = 1`, `P₀(A_pos) / P₀(A_neg) = exp (ΔS / kB)`,
`P(A_neg) = 1`, and `0 ≤ ΔS / kB`, then `P₀(A_pos) ≥ 1 / 2` and
`exp (ΔS / kB) ≤ I + 1 = exp (ΔS / kB) + 1 ≤ 2 * exp (ΔS / kB)`. -/
theorem fluctuation_demon_partition_amplification {P P₀ : Measure Ω}
    {A_pos A_neg : Set Ω} {ΔS kB : ℝ}
    (h_part : P₀.real A_pos + P₀.real A_neg = 1) (h_neg : 0 < P₀.real A_neg)
    (h_ft : P₀.real A_pos / P₀.real A_neg = Real.exp (ΔS / kB))
    (h_det : P.real A_neg = 1) (hΔS : 0 ≤ ΔS / kB) :
    P₀.real A_pos = 1 / (1 + Real.exp (-(ΔS / kB))) ∧
      1 / 2 ≤ P₀.real A_pos ∧
      P₀.real A_neg = Real.exp (-(ΔS / kB)) / (1 + Real.exp (-(ΔS / kB))) ∧
      rareValidLift P P₀ A_neg + 1 = Real.exp (ΔS / kB) + 1 ∧
      Real.exp (ΔS / kB) ≤ rareValidLift P P₀ A_neg + 1 ∧
      rareValidLift P P₀ A_neg + 1 ≤ 2 * Real.exp (ΔS / kB) := by
  have hP₀_neg_eq : P₀.real A_neg = P₀.real A_pos * Real.exp (-(ΔS / kB)) :=
    fluctuation_demon_passive_prob P₀ h_neg h_ft
  have hden_pos : 0 < 1 + Real.exp (-(ΔS / kB)) := by positivity
  have hpos_eq : P₀.real A_pos = 1 / (1 + Real.exp (-(ΔS / kB))) := by
    have hmul : P₀.real A_pos * (1 + Real.exp (-(ΔS / kB))) = 1 := by
      linarith [h_part, hP₀_neg_eq]
    exact eq_div_of_mul_eq hden_pos.ne' hmul
  have hexp_neg_le : Real.exp (-(ΔS / kB)) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hΔS)
  have hpos_ge : 1 / 2 ≤ P₀.real A_pos := by
    rw [hpos_eq]
    exact div_le_div_of_nonneg_left zero_le_one hden_pos (by linarith)
  have hneg_eq : P₀.real A_neg = Real.exp (-(ΔS / kB)) / (1 + Real.exp (-(ΔS / kB))) := by
    rw [hP₀_neg_eq, hpos_eq]
    ring
  have hamp_eq : rareValidLift P P₀ A_neg + 1 = Real.exp (ΔS / kB) + 1 := by
    rw [rareValidLift_add_one P P₀ h_neg.ne', h_det, hneg_eq, Real.exp_neg]
    field_simp [Real.exp_ne_zero (ΔS / kB)]
  have hexp_ge_one : 1 ≤ Real.exp (ΔS / kB) := Real.one_le_exp hΔS
  refine ⟨hpos_eq, hpos_ge, hneg_eq, hamp_eq, ?_, ?_⟩ <;> linarith

/-- Direct fluctuation-theorem demon calibration when `P₀.real A_neg = exp (-ΔS / kB)` and
`P.real A_neg = 1`. -/
theorem fluctuation_demon_scale_of_passive_exp {P P₀ : Measure Ω} {A_neg : Set Ω} {ΔS kB : ℝ}
    (hP₀ : P₀.real A_neg = Real.exp (-(ΔS / kB))) (hP : P.real A_neg = 1) :
    rareValidLift P P₀ A_neg + 1 = Real.exp (ΔS / kB) ∧
      logLiftScale (rareValidLift P P₀ A_neg) = (ΔS / kB) / Real.log 10 := by
  have h_neg : (P₀.real A_neg) ≠ 0 := by
    rw [hP₀]
    exact Real.exp_ne_zero _
  have hamp : rareValidLift P P₀ A_neg + 1 = Real.exp (ΔS / kB) := by
    rw [rareValidLift_add_one P P₀ h_neg, hP, hP₀, one_div, ← Real.exp_neg, neg_neg]
  refine ⟨hamp, ?_⟩
  rw [logLiftScale_def, hamp, Real.logb, Real.log_exp]

/-- Constructive non-vacuity witness on `Bool` for any `0 < ΔS` and `0 < kB`: there exist
probability measures `P, P₀ : Measure Bool` and disjoint measurable events `A_pos, A_neg`
partitioning `Bool` that satisfy the exact fluctuation-theorem ratio `exp (ΔS / kB)` together with
order-one forward passive mass `1 / 2 ≤ P₀(A_pos)` and deterministic demon realization
`P(A_neg) = 1`. -/
theorem exists_fluctuation_demon_nonvacuity_witness {ΔS kB : ℝ} (hΔS : 0 < ΔS) (hkB : 0 < kB) :
    ∃ (P P₀ : Measure Bool) (A_pos A_neg : Set Bool),
      IsProbabilityMeasure P ∧
      IsProbabilityMeasure P₀ ∧
      MeasurableSet A_pos ∧
      MeasurableSet A_neg ∧
      Disjoint A_pos A_neg ∧
      A_pos ∪ A_neg = Set.univ ∧
      0 < P₀.real A_neg ∧
      1 / 2 ≤ P₀.real A_pos ∧
      P₀.real A_pos / P₀.real A_neg = Real.exp (ΔS / kB) ∧
      P.real A_neg = 1 ∧
      rareValidLift P P₀ A_neg + 1 = Real.exp (ΔS / kB) + 1 := by
  let e : ℝ := Real.exp (-(ΔS / kB))
  have he_pos : 0 < e := Real.exp_pos _
  have hden_pos : 0 < 1 + e := by positivity
  let p_val : ℝ := 1 / (1 + e)
  have hp_mem : p_val ∈ unitInterval := by
    constructor
    · exact div_nonneg zero_le_one hden_pos.le
    · exact div_le_one_of_le₀ (by linarith) hden_pos.le
  let p₀ : unitInterval := ⟨p_val, hp_mem⟩
  let P₀ : Measure Bool := ProbabilityTheory.bernoulliMeasure true false p₀
  let P : Measure Bool := Measure.dirac false
  let A_pos : Set Bool := {true}
  let A_neg : Set Bool := {false}
  refine ⟨P, P₀, A_pos, A_neg, inferInstance, inferInstance,
    MeasurableSet.of_discrete, MeasurableSet.of_discrete,
    Set.disjoint_singleton.2 (by decide), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext b
    cases b <;> simp [A_pos, A_neg]
  · have hneg : P₀.real A_neg = 1 - p_val := by
      simp [P₀, A_neg, p₀]
    rw [hneg]
    have hdiff : 1 - p_val = e / (1 + e) := by
      dsimp [p_val]
      field_simp [hden_pos.ne']
      ring
    rw [hdiff]
    exact div_pos he_pos hden_pos
  · have hpos : P₀.real A_pos = p_val := by
      simp [P₀, A_pos, p₀]
    rw [hpos]
    have hΔS_div : 0 ≤ ΔS / kB := (div_pos hΔS hkB).le
    have he_le : e ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 hΔS_div)
    exact div_le_div_of_nonneg_left zero_le_one hden_pos (by linarith)
  · have hpos : P₀.real A_pos = p_val := by
      simp [P₀, A_pos, p₀]
    have hneg : P₀.real A_neg = 1 - p_val := by
      simp [P₀, A_neg, p₀]
    rw [hpos, hneg]
    dsimp [p_val, e]
    rw [Real.exp_neg]
    field_simp [hden_pos.ne', Real.exp_ne_zero (ΔS / kB)]
    ring
  · simp [P, A_neg]
  · have hneg_val : P₀.real A_neg = 1 - p_val := by
      simp [P₀, A_neg, p₀]
    have hneg_pos : 0 < P₀.real A_neg := by
      rw [hneg_val]
      have hdiff : 1 - p_val = e / (1 + e) := by
        dsimp [p_val]
        field_simp [hden_pos.ne']
        ring
      rw [hdiff]
      exact div_pos he_pos hden_pos
    have hP_det : P.real A_neg = 1 := by simp [P, A_neg]
    rw [rareValidLift_add_one P P₀ hneg_pos.ne', hP_det, hneg_val]
    dsimp [p_val, e]
    rw [Real.exp_neg]
    field_simp [hden_pos.ne', Real.exp_ne_zero (ΔS / kB)]
    ring

end FluctuationDemon

section VelocitySelectionDemon

/-- Exact evaluation `Γ(3/2) = √π / 2`. -/
theorem gamma_three_halves : Real.Gamma (3 / 2) = Real.sqrt Real.pi / 2 := by
  have h : (3 : ℝ) / 2 = 1 / 2 + 1 := by norm_num
  rw [h, Real.Gamma_add_one (by norm_num : (1 / 2 : ℝ) ≠ 0), Real.Gamma_one_half_eq]
  ring

/-- Exact evaluation `Γ(5/2) = 3 √π / 4`. -/
theorem gamma_five_halves : Real.Gamma (5 / 2) = 3 * Real.sqrt Real.pi / 4 := by
  have h : (5 : ℝ) / 2 = 3 / 2 + 1 := by norm_num
  rw [h, Real.Gamma_add_one (by norm_num : (3 / 2 : ℝ) ≠ 0), gamma_three_halves]
  ring

/-- Three-dimensional Maxwell–Boltzmann dimensionless kinetic-energy density: on `[0, ∞)`,
`gammaPDFReal (3 / 2) 1 x = (2 / √π) * √x * exp (-x)`. -/
theorem maxwellBoltzmann_gammaPDFReal {x : ℝ} (hx : 0 ≤ x) :
    gammaPDFReal (3 / 2) 1 x = (2 / Real.sqrt Real.pi) * Real.sqrt x * Real.exp (-x) := by
  rw [TauCeti.Probability.gammaPDFReal_of_nonneg hx, gamma_three_halves]
  have hpow : x ^ ((3 : ℝ) / 2 - 1) = Real.sqrt x := by
    rw [show (3 : ℝ) / 2 - 1 = 1 / 2 by norm_num, Real.sqrt_eq_rpow]
  rw [hpow, Real.one_rpow, one_mul]
  ring

/-- Tail probability `q(ε) = P(x > ε)` of dimensionless kinetic energy exceeding `ε` under the
three-dimensional Maxwell–Boltzmann distribution `gammaMeasure (3 / 2) 1`. -/
@[nolint defsWithUnderscore]
noncomputable def demonTailProb (ε : ℝ) : ℝ :=
  (gammaMeasure (3 / 2) 1).real (Ioi ε)

theorem demonTailProb_def (ε : ℝ) :
    demonTailProb ε = (gammaMeasure (3 / 2) 1).real (Ioi ε) := by
  rfl

private lemma setIntegral_gammaMeasure_three_halves_Ioi {ε : ℝ} (hε : 0 ≤ ε) (g : ℝ → ℝ) :
    ∫ x in Ioi ε, g x ∂gammaMeasure (3 / 2) 1 =
      (1 / Real.Gamma (3 / 2)) *
        ∫ x in Ioi ε, x ^ ((3 : ℝ) / 2 - 1) * Real.exp (-x) * g x := by
  rw [← integral_indicator measurableSet_Ioi,
    TauCeti.Probability.integral_gammaMeasure_eq_integral_Ioi
      (by norm_num : (0 : ℝ) < 3 / 2) zero_lt_one]
  have hcongr : ∫ x in Ioi (0 : ℝ),
      ((1 : ℝ) ^ ((3 : ℝ) / 2) / Real.Gamma (3 / 2) *
        x ^ ((3 : ℝ) / 2 - 1) * Real.exp (-(1 * x))) • (Ioi ε).indicator g x =
      ∫ x in Ioi (0 : ℝ), (Ioi ε).indicator
        (fun x ↦ (1 / Real.Gamma (3 / 2)) *
          (x ^ ((3 : ℝ) / 2 - 1) * Real.exp (-x) * g x)) x := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x _ ↦ ?_
    by_cases hx : x ∈ Ioi ε
    · simp only [indicator_of_mem hx, smul_eq_mul, Real.one_rpow, one_mul]
      ring
    · simp [indicator_of_notMem hx]
  rw [hcongr, setIntegral_indicator measurableSet_Ioi,
    inter_eq_right.2 (Ioi_subset_Ioi hε), integral_const_mul]

/-- For `0 ≤ ε`, the Maxwell–Boltzmann tail probability equals `Γ(3/2, ε) / Γ(3/2)`. -/
theorem demonTailProb_eq_upperIncompleteGamma {ε : ℝ} (hε : 0 ≤ ε) :
    demonTailProb ε = Real.upperIncompleteGamma (3 / 2) ε / Real.Gamma (3 / 2) := by
  have h1 : demonTailProb ε = ∫ _ in Ioi ε, (1 : ℝ) ∂gammaMeasure (3 / 2) 1 := by
    rw [setIntegral_const, smul_eq_mul, mul_one, demonTailProb_def]
  rw [h1, setIntegral_gammaMeasure_three_halves_Ioi hε (fun _ ↦ 1)]
  simp only [mul_one, ← Real.upperIncompleteGamma_eq_integral hε, one_div_mul_eq_div]

/-- For `0 ≤ ε`, the Maxwell–Boltzmann tail probability equals
`regularizedUpperGamma (3 / 2) ε`. -/
theorem demonTailProb_eq_regularizedUpperGamma {ε : ℝ} (hε : 0 ≤ ε) :
    demonTailProb ε = Real.regularizedUpperGamma (3 / 2) ε := by
  rw [demonTailProb_eq_upperIncompleteGamma hε,
    Real.regularizedUpperGamma_of_pos_left (by norm_num : (0 : ℝ) < 3 / 2)]

/-- At zero threshold `ε = 0`, all kinetic-energy mass lies above threshold:
`demonTailProb 0 = 1`. -/
@[simp]
theorem demonTailProb_zero : demonTailProb 0 = 1 := by
  rw [demonTailProb_eq_regularizedUpperGamma le_rfl,
    Real.regularizedUpperGamma_zero_right (by norm_num : (0 : ℝ) < 3 / 2)]

/-- For any nonpositive threshold `ε ≤ 0`, `demonTailProb ε = 1`. -/
theorem demonTailProb_of_nonpos {ε : ℝ} (hε : ε ≤ 0) : demonTailProb ε = 1 := by
  have hae : (Ioi ε : Set ℝ) =ᵐ[gammaMeasure (3 / 2) 1] Ioi 0 := by
    filter_upwards [TauCeti.Probability.ae_pos_gammaMeasure (3 / 2) 1] with x hx
    exact ⟨fun _ ↦ hx, fun hx0 ↦ hε.trans_lt hx0⟩
  rw [demonTailProb_def, measureReal_congr hae, ← demonTailProb_def, demonTailProb_zero]

/-- Strict positivity of `demonTailProb ε` for every real threshold `ε`. -/
theorem demonTailProb_pos (ε : ℝ) : 0 < demonTailProb ε := by
  rcases le_or_gt 0 ε with hε | hε
  · rw [demonTailProb_eq_regularizedUpperGamma hε]
    exact Real.regularizedUpperGamma_pos (by norm_num : (0 : ℝ) < 3 / 2) ε
  · rw [demonTailProb_of_nonpos hε.le]
    exact zero_lt_one

/-- Complementary error-function form of the three-dimensional Maxwell–Boltzmann tail: for
`0 ≤ ε`, `demonTailProb ε = erfc (√ε) + (2 / √π) * √ε * exp (-ε)`. -/
theorem demonTailProb_eq_erfc_add {ε : ℝ} (hε : 0 ≤ ε) :
    demonTailProb ε =
      TauCeti.Real.erfc (Real.sqrt ε) +
        (2 / Real.sqrt Real.pi) * Real.sqrt ε * Real.exp (-ε) := by
  rw [demonTailProb_eq_regularizedUpperGamma hε, show (3 : ℝ) / 2 = 1 / 2 + 1 by norm_num,
    Real.regularizedUpperGamma_add_one (by norm_num : (0 : ℝ) < 1 / 2) hε,
    Real.regularizedUpperGamma_eq_one_sub (by norm_num : (0 : ℝ) < 1 / 2)]
  have herf : 1 - TauCeti.regularizedGamma (1 / 2) ε = TauCeti.Real.erfc (Real.sqrt ε) := by
    rw [TauCeti.Real.erfc_def,
      TauCeti.Real.erf_eq_regularizedGamma_half_sq (Real.sqrt_nonneg ε), Real.sq_sqrt hε]
  rw [herf, ← Real.sqrt_eq_rpow, show (1 : ℝ) / 2 + 1 = 3 / 2 by norm_num, gamma_three_halves]
  ring

/-- Truncated first moment of the three-dimensional Maxwell–Boltzmann distribution above `ε ≥ 0`:
`∫_{x > ε} x dP = Γ(5/2, ε) / Γ(3/2)`. -/
theorem demonTruncatedFirstMoment_eq {ε : ℝ} (hε : 0 ≤ ε) :
    (∫ x in Ioi ε, x ∂gammaMeasure (3 / 2) 1) =
      Real.upperIncompleteGamma (5 / 2) ε / Real.Gamma (3 / 2) := by
  rw [setIntegral_gammaMeasure_three_halves_Ioi hε (fun x ↦ x)]
  have hcongr : ∫ x in Ioi ε, x ^ ((3 : ℝ) / 2 - 1) * Real.exp (-x) * x =
      ∫ x in Ioi ε, x ^ ((5 : ℝ) / 2 - 1) * Real.exp (-x) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ ?_
    have hx_pos : 0 < x := hε.trans_lt hx
    calc
      x ^ ((3 : ℝ) / 2 - 1) * Real.exp (-x) * x
          = (x ^ ((3 : ℝ) / 2 - 1) * x ^ (1 : ℝ)) * Real.exp (-x) := by
            rw [Real.rpow_one]
            ring
      _ = x ^ ((5 : ℝ) / 2 - 1) * Real.exp (-x) := by
            rw [← Real.rpow_add hx_pos]
            norm_num
  rw [hcongr, ← Real.upperIncompleteGamma_eq_integral hε, one_div_mul_eq_div]

/-- Conditional mean dimensionless kinetic energy above threshold `ε ≥ 0`:
`E[x | x > ε] = Γ(5/2, ε) / Γ(3/2, ε)`. -/
theorem demonConditionalMeanEnergy_eq {ε : ℝ} (hε : 0 ≤ ε) :
    (∫ x in Ioi ε, x ∂gammaMeasure (3 / 2) 1) / demonTailProb ε =
      Real.upperIncompleteGamma (5 / 2) ε / Real.upperIncompleteGamma (3 / 2) ε := by
  rw [demonTruncatedFirstMoment_eq hε, demonTailProb_eq_upperIncompleteGamma hε,
    div_div_div_cancel_right₀ (Real.Gamma_pos_of_pos (by norm_num : (0 : ℝ) < 3 / 2)).ne']

/-- At `ε = 0`, the conditional mean dimensionless kinetic energy equals the thermal mean
`3 / 2`. -/
theorem demonConditionalMeanEnergy_zero :
    (∫ x in Ioi (0 : ℝ), x ∂gammaMeasure (3 / 2) 1) / demonTailProb 0 = 3 / 2 := by
  rw [demonConditionalMeanEnergy_eq le_rfl,
    Real.upperIncompleteGamma_zero_right (by norm_num : (0 : ℝ) < 5 / 2),
    Real.upperIncompleteGamma_zero_right (by norm_num : (0 : ℝ) < 3 / 2),
    gamma_five_halves, gamma_three_halves]
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  field_simp [hpi]
  ring

/-- Excess dimensionless kinetic energy `φ(ε) = E[x | x > ε] - 3/2` of selected particles above
the three-dimensional thermal mean `3 / 2`. -/
@[nolint defsWithUnderscore]
noncomputable def demonExcessEnergy (ε : ℝ) : ℝ :=
  (∫ x in Ioi ε, x ∂gammaMeasure (3 / 2) 1) / demonTailProb ε - 3 / 2

theorem demonExcessEnergy_def (ε : ℝ) :
    demonExcessEnergy ε =
      (∫ x in Ioi ε, x ∂gammaMeasure (3 / 2) 1) / demonTailProb ε - 3 / 2 := by
  rfl

/-- Upper-incomplete-Gamma formula `φ(ε) = Γ(5/2, ε) / Γ(3/2, ε) - 3/2` for `0 ≤ ε`. -/
theorem demonExcessEnergy_eq_upperIncompleteGamma {ε : ℝ} (hε : 0 ≤ ε) :
    demonExcessEnergy ε =
      Real.upperIncompleteGamma (5 / 2) ε / Real.upperIncompleteGamma (3 / 2) ε - 3 / 2 := by
  rw [demonExcessEnergy_def, demonConditionalMeanEnergy_eq hε]

/-- Closed-form recurrence simplification `φ(ε) = ε^(3/2) * exp (-ε) / Γ(3/2, ε)` for `0 ≤ ε`. -/
theorem demonExcessEnergy_eq_closed_form {ε : ℝ} (hε : 0 ≤ ε) :
    demonExcessEnergy ε =
      ε ^ ((3 : ℝ) / 2) * Real.exp (-ε) / Real.upperIncompleteGamma (3 / 2) ε := by
  rw [demonExcessEnergy_eq_upperIncompleteGamma hε, show (5 : ℝ) / 2 = 3 / 2 + 1 by norm_num,
    Real.upperIncompleteGamma_add_one (by norm_num : (0 : ℝ) < 3 / 2) hε]
  have hg : Real.upperIncompleteGamma (3 / 2) ε ≠ 0 :=
    (Real.upperIncompleteGamma_pos (by norm_num : (0 : ℝ) < 3 / 2) ε).ne'
  rw [add_div, mul_div_cancel_right₀ _ hg, add_sub_cancel_left]

/-- At zero threshold `ε = 0`, excess kinetic energy vanishes. -/
@[simp]
theorem demonExcessEnergy_zero : demonExcessEnergy 0 = 0 := by
  rw [demonExcessEnergy_def, demonConditionalMeanEnergy_zero, sub_self]

/-- For every positive threshold `0 < ε`, selected particles have strictly positive excess
kinetic energy above the thermal mean. -/
theorem demonExcessEnergy_pos {ε : ℝ} (hε : 0 < ε) : 0 < demonExcessEnergy ε := by
  rw [demonExcessEnergy_eq_closed_form hε.le]
  exact div_pos (mul_pos (Real.rpow_pos_of_pos hε _) (Real.exp_pos _))
    (Real.upperIncompleteGamma_pos (by norm_num : (0 : ℝ) < 3 / 2) ε)

/-- Exact product identity `q(ε) * φ(ε) = (2 / √π) * ε^(3/2) * exp (-ε)` for `0 ≤ ε`. -/
theorem demonTailProb_mul_demonExcessEnergy {ε : ℝ} (hε : 0 ≤ ε) :
    demonTailProb ε * demonExcessEnergy ε =
      (2 / Real.sqrt Real.pi) * ε ^ ((3 : ℝ) / 2) * Real.exp (-ε) := by
  rw [demonTailProb_eq_upperIncompleteGamma hε, demonExcessEnergy_eq_closed_form hε,
    gamma_three_halves]
  have hg : Real.upperIncompleteGamma (3 / 2) ε ≠ 0 :=
    (Real.upperIncompleteGamma_pos (by norm_num : (0 : ℝ) < 3 / 2) ε).ne'
  have hpi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.2 Real.pi_pos).ne'
  field_simp [hg, hpi]

/-- Dimensionless local entropy-reduction proxy `(N / 2) * q(ε) * φ(ε)` for the one-shot
half-chamber velocity-selection demon. -/
@[nolint defsWithUnderscore]
noncomputable def demonEntropyReductionProxy (N ε : ℝ) : ℝ :=
  (N / 2) * demonTailProb ε * demonExcessEnergy ε

theorem demonEntropyReductionProxy_def (N ε : ℝ) :
    demonEntropyReductionProxy N ε = (N / 2) * demonTailProb ε * demonExcessEnergy ε := by rfl

/-- Single-logarithmic amplification proxy `(N / (2 log 10)) * q(ε) * φ(ε)` for the one-shot
half-chamber velocity-selection demon. -/
@[nolint defsWithUnderscore]
noncomputable def demonLogLiftProxy (N ε : ℝ) : ℝ :=
  (N / (2 * Real.log 10)) * demonTailProb ε * demonExcessEnergy ε

theorem demonLogLiftProxy_def (N ε : ℝ) :
    demonLogLiftProxy N ε =
      (N / (2 * Real.log 10)) * demonTailProb ε * demonExcessEnergy ε := by rfl

/-- Relation `demonLogLiftProxy N ε = demonEntropyReductionProxy N ε / log 10`. -/
theorem demonLogLiftProxy_eq_div_log_ten (N ε : ℝ) :
    demonLogLiftProxy N ε = demonEntropyReductionProxy N ε / Real.log 10 := by
  rw [demonLogLiftProxy_def, demonEntropyReductionProxy_def]; ring

/-- Cutoff speed `v_c(ε) = √(2 kB T ε / m)` corresponding to dimensionless kinetic-energy
threshold `ε`. -/
@[nolint defsWithUnderscore]
noncomputable def demonCutoffSpeed (kB T m ε : ℝ) : ℝ :=
  Real.sqrt (2 * kB * T * ε / m)

theorem demonCutoffSpeed_def (kB T m ε : ℝ) :
    demonCutoffSpeed kB T m ε = Real.sqrt (2 * kB * T * ε / m) := by rfl

/-- Kinetic-energy inversion `m * v_c(ε)^2 / (2 kB T) = ε` for positive `kB, T, m` and `0 ≤ ε`. -/
theorem demonCutoffSpeed_kinetic_energy_ratio {kB T m ε : ℝ}
    (hkB : 0 < kB) (hT : 0 < T) (hm : 0 < m) (hε : 0 ≤ ε) :
    m * demonCutoffSpeed kB T m ε ^ 2 / (2 * kB * T) = ε := by
  rw [demonCutoffSpeed_def, Real.sq_sqrt (by positivity)]
  field_simp [hkB.ne', hT.ne', hm.ne']

/-- Sorted excess kinetic-energy heat scale `Q_excess = (N / 2) * q(ε) * φ(ε) * kB * T`. -/
@[nolint defsWithUnderscore]
noncomputable def demonExcessHeat (kB T N ε : ℝ) : ℝ :=
  (N / 2) * demonTailProb ε * demonExcessEnergy ε * kB * T

theorem demonExcessHeat_def (kB T N ε : ℝ) :
    demonExcessHeat kB T N ε =
      (N / 2) * demonTailProb ε * demonExcessEnergy ε * kB * T := by rfl

/-- Heat-to-temperature ratio `Q_excess / T = kB * demonEntropyReductionProxy N ε` for `0 < T`. -/
theorem demonExcessHeat_div_temp {kB T N ε : ℝ} (hT : 0 < T) :
    demonExcessHeat kB T N ε / T = kB * demonEntropyReductionProxy N ε := by
  rw [demonExcessHeat_def, demonEntropyReductionProxy_def]; field_simp [hT.ne']

/-- Log-lift scale expressed via sorted excess heat:
`Q_excess / (kB * T * log 10) = demonLogLiftProxy N ε` for `0 < kB` and `0 < T`. -/
theorem demonExcessHeat_div_kBT_log_ten {kB T N ε : ℝ} (hkB : 0 < kB) (hT : 0 < T) :
    demonExcessHeat kB T N ε / (kB * T * Real.log 10) = demonLogLiftProxy N ε := by
  rw [demonExcessHeat_def, demonLogLiftProxy_def]; field_simp [hkB.ne', hT.ne']

/-- Linear scaling of `demonEntropyReductionProxy` with particle count (or chamber volume). -/
theorem demonEntropyReductionProxy_mul_left (c N ε : ℝ) :
    demonEntropyReductionProxy (c * N) ε = c * demonEntropyReductionProxy N ε := by
  rw [demonEntropyReductionProxy_def, demonEntropyReductionProxy_def]; ring

/-- Linear scaling of `demonExcessHeat` with particle count (or chamber volume). -/
theorem demonExcessHeat_mul_particles (c kB T N ε : ℝ) :
    demonExcessHeat kB T (c * N) ε = c * demonExcessHeat kB T N ε := by
  rw [demonExcessHeat_def, demonExcessHeat_def]; ring

/-- Linear scaling of `demonLogLiftProxy` with particle count (or chamber volume). -/
theorem demonLogLiftProxy_mul_left (c N ε : ℝ) :
    demonLogLiftProxy (c * N) ε = c * demonLogLiftProxy N ε := by
  rw [demonLogLiftProxy_def, demonLogLiftProxy_def]; ring

end VelocitySelectionDemon

end Papers.arxiv_2606_20231
