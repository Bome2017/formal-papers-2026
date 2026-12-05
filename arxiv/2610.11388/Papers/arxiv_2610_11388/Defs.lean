module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Angel Reyero-Lobo, Michele Meziu, Sebastian Uriel Arias, and Peter Grünwald, "Sequential
Conditional Independence Testing with Machine Learning Models", arXiv:2610.11388 (v1),
https://arxiv.org/abs/2610.11388v1. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2610_11388/README.md. -/

public import PaperLib.Statistics.Sequential.EProcess
public import Mathlib.Basic.Real.Sign
public import Mathlib.Data.EReal.Operations
public import Papers.arxiv_2610_11388.NullHierarchy

import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Null Hypotheses, Growth-Rate Optimality, and Machine-Learning E-Variables

This module formalizes null-class e-variables, extended log-power, growth-rate optimality (GRO),
the three-term e-power regret decomposition, and machine-learning e-variable families for
Reyero-Lobo, Meziu, Arias, and Grünwald, *Sequential Conditional Independence Testing with Machine
Learning Models* (`arXiv:2610.11388v1`), building on `Papers.arxiv-2610.11388.NullHierarchy`.

## Main declarations

- `IsEVariableFor`, `extLog`, `ePower`, `realEPower`, `IsGROFor`, `isGROFor_of_numeraire`:
  null-class e-variables, extended log-power guarding nonpositive values, growth-rate optimality
  (GRO), and the numeraire GRO sufficiency theorem.
- `ePowerRegret`, `nullEnlargementError`, `ePowerApproxError`, `ePowerEstimationError`,
  `ePowerRegret_eq_add_errors`: three-term e-power regret decomposition and nonnegativity of
  null-enlargement, approximation, and estimation errors.
- `antisymEVal`, `expEVal`, `cbEVal`, `cbRBEVal`, `cbCapLossEVal`, `cbClipEVal`,
  `predictivenessSignal`, `kernelPredictivenessSignal`: antisymmetric, exponential, and coin-betting
  machine-learning e-variable families (including unbounded-loss capping/clipping and the
  small-threshold sign limit) together with the feature predictiveness signal and its vanishing
  under the model-X null.

## Source correspondence

- Section 2: `IsEVariableFor`, `extLog`, `ePower`, `realEPower`,
  `IsGROFor`, `isGROFor_of_numeraire`, `antisymEVal`.
- Section 3: `ePowerRegret`, `nullEnlargementError`,
  `ePowerApproxError`, `ePowerEstimationError`, `ePowerRegret_eq_add_errors`, `expEVal`, `cbEVal`,
  `predictivenessSignal`, `kernelPredictivenessSignal`.
- Appendix A.2: `cbRBEVal`, `cbCapLossEVal`,
  `cbClipEVal`, `tendsto_cbClipEVal_sign`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal MeasureTheory ProbabilityTheory Topology

namespace Papers.arxiv_2610_11388

/-! ### 1. Null-class e-variables, extended log-power, GRO, and regret decomposition -/

section NullClassEVariables

variable {Ω : Type*} [MeasurableSpace Ω]

/-- An *e-variable* for a family of null measures `P0` is a random variable that is an e-variable
under every measure `P ∈ P0`. -/
def IsEVariableFor (E : Ω → ℝ) (P0 : Set (Measure Ω)) : Prop := ∀ P ∈ P0, IsEVariable E P

/-- Definitional expansion of `IsEVariableFor`. -/
lemma isEVariableFor_def (E : Ω → ℝ) (P0 : Set (Measure Ω)) :
    IsEVariableFor E P0 = ∀ P ∈ P0, IsEVariable E P := rfl

/-- Characterization of `IsEVariableFor` by universal `IsEVariable` membership over `P0`. -/
@[simp, grind =]
lemma isEVariableFor_iff {E : Ω → ℝ} {P0 : Set (Measure Ω)} :
    IsEVariableFor E P0 ↔ ∀ P ∈ P0, IsEVariable E P := Iff.rfl

/-- Antitonicity of `IsEVariableFor` in the null hypothesis class. -/
theorem IsEVariableFor.anti {E : Ω → ℝ} {P1 P2 : Set (Measure Ω)} (hsub : P1 ⊆ P2)
    (hE : IsEVariableFor E P2) : IsEVariableFor E P1 := fun P hP ↦ hE P (hsub hP)

/-- The identically zero random variable is an e-variable for every null class `P0`. -/
lemma isEVariableFor_zero (P0 : Set (Measure Ω)) : IsEVariableFor 0 P0 :=
  fun P _ ↦ isEVariable_zero P

/-- Constant `1` is an e-variable for any null class consisting of probability measures. -/
theorem isEVariableFor_one {P0 : Set (Measure Ω)} (hprob : ∀ P ∈ P0, IsProbabilityMeasure P) :
    IsEVariableFor 1 P0 := fun P hP ↦ by have := hprob P hP; exact isEVariable_one P

/-- Subconvex combinations of null-class e-variables remain valid e-variables for `P0`. -/
theorem IsEVariableFor.sum_mul {ι : Type*} {s : Finset ι} {w : ι → ℝ} {E : ι → Ω → ℝ}
    {P0 : Set (Measure Ω)} (hw_nn : ∀ j ∈ s, 0 ≤ w j) (hw_sum : ∑ j ∈ s, w j ≤ 1)
    (hE : ∀ j ∈ s, IsEVariableFor (E j) P0) :
    IsEVariableFor (fun ω ↦ ∑ j ∈ s, w j * E j ω) P0 :=
  fun P hP ↦ IsEVariable.sum_mul hw_nn hw_sum (fun j hj ↦ hE j hj P hP)

end NullClassEVariables

section ExtendedLogPower

/-- Extended logarithm `extLog : ℝ → EReal` sending `x > 0` to `(Real.log x : EReal)` and `x ≤ 0`
to `⊥`, guarding Mathlib's totalized `Real.log` on `(-∞, 0]`. -/
noncomputable def extLog (x : ℝ) : EReal := if 0 < x then (Real.log x : EReal) else ⊥

/-- Definitional expansion of `extLog`. -/
lemma extLog_def (x : ℝ) : extLog x = if 0 < x then (Real.log x : EReal) else ⊥ := rfl

/-- On strictly positive arguments `0 < x`, `extLog x` coerces `Real.log x`. -/
lemma extLog_of_pos {x : ℝ} (hx : 0 < x) : extLog x = (Real.log x : EReal) := ite_eq_left hx

/-- On nonpositive arguments `x ≤ 0`, `extLog x = ⊥`. -/
lemma extLog_of_nonpos {x : ℝ} (hx : x ≤ 0) : extLog x = ⊥ := ite_eq_right (not_lt.mpr hx)

/-- Evaluation of `extLog` at `0`. -/
@[simp, grind =] lemma extLog_zero : extLog 0 = ⊥ := extLog_of_nonpos le_rfl

/-- Evaluation of `extLog` at `1`. -/
@[simp, grind =] lemma extLog_one : extLog 1 = 0 := by
  rw [extLog_of_pos zero_lt_one, Real.log_one, EReal.coe_zero]

/-- `extLog` is monotone on all of `ℝ`. -/
theorem extLog_mono : Monotone extLog := fun x y hxy ↦ by
  by_cases hx : 0 < x
  · rw [extLog_of_pos hx, extLog_of_pos (hx.trans_le hxy), EReal.coe_le_coe_iff]
    exact Real.log_le_log hx hxy
  · rw [extLog_of_nonpos (not_lt.mp hx)]; exact bot_le

private lemma eq_max_zero_sub_max_neg_zero (x : ℝ) : x = max x 0 - max (-x) 0 := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
  · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]

private lemma log_max_one_eq_max_log_zero {x : ℝ} (hx : 0 < x) :
    Real.log (max x 1) = max (Real.log x) 0 := by
  rcases le_total x 1 with hx1 | hx1
  · rw [max_eq_right hx1, Real.log_one, max_eq_right (Real.log_nonpos hx.le hx1)]
  · rw [max_eq_left hx1, max_eq_left (Real.log_nonneg hx1)]

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Extended *e-power* (expected log-wealth) of `E` under `Q`, valued in `EReal`: equals `⊥` if `E`
fails to be `Q`-almost everywhere strictly positive, and otherwise equals the difference of the
positive-part and negative-part Lebesgue integrals of `Real.log ∘ E`. -/
noncomputable def ePower (Q : Measure Ω) (E : Ω → ℝ) : EReal := by
  classical
  exact if ¬ ∀ᵐ ω ∂Q, 0 < E ω then ⊥
    else (∫⁻ ω, ENNReal.ofReal (Real.log (max (E ω) 1)) ∂Q : EReal) -
      (∫⁻ ω, (if 0 < E ω then ENNReal.ofReal (max (-Real.log (E ω)) 0) else ⊤) ∂Q : EReal)

/-- Real-valued *e-power* `∫ ω, Real.log (E ω) ∂Q` for integrable `Q`-a.e. positive random
variables. -/
noncomputable def realEPower (Q : Measure Ω) (E : Ω → ℝ) : ℝ := ∫ ω, Real.log (E ω) ∂Q

/-- Definitional expansion of `ePower`. -/
lemma ePower_def (Q : Measure Ω) (E : Ω → ℝ) :
    ePower Q E = by
      classical
      exact if ¬ ∀ᵐ ω ∂Q, 0 < E ω then ⊥
        else (∫⁻ ω, ENNReal.ofReal (Real.log (max (E ω) 1)) ∂Q : EReal) -
          (∫⁻ ω, (if 0 < E ω then ENNReal.ofReal (max (-Real.log (E ω)) 0) else ⊤) ∂Q : EReal) :=
  rfl

/-- Definitional expansion of `realEPower`. -/
lemma realEPower_def (Q : Measure Ω) (E : Ω → ℝ) : realEPower Q E = ∫ ω, Real.log (E ω) ∂Q := rfl

/-- Whenever `E` fails to be `Q`-almost everywhere strictly positive, `ePower Q E = ⊥`. -/
theorem ePower_eq_bot_of_not_ae_pos {Q : Measure Ω} {E : Ω → ℝ}
    (h : ¬ ∀ᵐ ω ∂Q, 0 < E ω) : ePower Q E = ⊥ := by
  classical
  rw [ePower_def, ite_eq_left h]

/-- On `Q`-almost everywhere strictly positive random variables, `ePower Q E` reduces to the
difference of positive-part and negative-part Lebesgue integrals. -/
lemma ePower_of_ae_pos {Q : Measure Ω} {E : Ω → ℝ} (hpos : ∀ᵐ ω ∂Q, 0 < E ω) :
    ePower Q E =
      (∫⁻ ω, ENNReal.ofReal (Real.log (max (E ω) 1)) ∂Q : EReal) -
        (∫⁻ ω, (if 0 < E ω then ENNReal.ofReal (max (-Real.log (E ω)) 0) else ⊤) ∂Q : EReal) := by
  classical
  rw [ePower_def, ite_eq_right (not_not_intro hpos)]

/-- When `E` is `Q`-a.e. strictly positive and `Real.log ∘ E` is `Q`-integrable, `ePower Q E`
agrees with `(realEPower Q E : EReal)`. -/
theorem ePower_eq_coe_realEPower {Q : Measure Ω} {E : Ω → ℝ}
    (hpos : ∀ᵐ ω ∂Q, 0 < E ω) (hint : Integrable (fun ω ↦ Real.log (E ω)) Q) :
    ePower Q E = (realEPower Q E : EReal) := by
  let f : Ω → ℝ := fun ω ↦ Real.log (E ω)
  have hpos_ae : (fun ω ↦ ENNReal.ofReal (Real.log (max (E ω) 1))) =ᵐ[Q]
      fun ω ↦ ENNReal.ofReal (max (f ω) 0) := by
    filter_upwards [hpos] with ω hω using by rw [log_max_one_eq_max_log_zero hω]
  have hneg_ae : (fun ω ↦ if 0 < E ω then ENNReal.ofReal (max (-Real.log (E ω)) 0) else ⊤) =ᵐ[Q]
      fun ω ↦ ENNReal.ofReal (max (-f ω) 0) := by
    filter_upwards [hpos] with ω hω using ite_eq_left hω
  have hint_p : Integrable (fun ω ↦ max (f ω) 0) Q := hint.pos_part
  have hint_n : Integrable (fun ω ↦ max (-f ω) 0) Q := hint.neg_part
  have hl_p := (ofReal_integral_eq_lintegral_ofReal hint_p
    (Eventually.of_forall fun _ ↦ le_max_right _ _)).symm
  have hl_n := (ofReal_integral_eq_lintegral_ofReal hint_n
    (Eventually.of_forall fun _ ↦ le_max_right _ _)).symm
  have hnn_p : 0 ≤ ∫ ω, max (f ω) 0 ∂Q := integral_nonneg fun _ ↦ le_max_right _ _
  have hnn_n : 0 ≤ ∫ ω, max (-f ω) 0 ∂Q := integral_nonneg fun _ ↦ le_max_right _ _
  rw [ePower_of_ae_pos hpos, lintegral_congr_ae hpos_ae, lintegral_congr_ae hneg_ae, hl_p, hl_n,
    EReal.coe_ennreal_ofReal, EReal.coe_ennreal_ofReal, max_eq_left hnn_p, max_eq_left hnn_n,
    ← EReal.coe_sub, ← integral_sub hint_p hint_n]
  congr 1; rw [realEPower_def]
  exact (integral_congr_ae (Eventually.of_forall fun ω ↦ eq_max_zero_sub_max_neg_zero (f ω))).symm

/-- A random variable `Estar` is *growth-rate optimal (GRO)* for a null class `P0` against `Q` if
it is a valid e-variable for `P0` and maximizes `ePower Q` over all valid e-variables for `P0`. -/
def IsGROFor (Q : Measure Ω) (P0 : Set (Measure Ω)) (Estar : Ω → ℝ) : Prop :=
  IsEVariableFor Estar P0 ∧ ∀ E : Ω → ℝ, IsEVariableFor E P0 → ePower Q E ≤ ePower Q Estar

/-- Definitional expansion of `IsGROFor`. -/
lemma isGROFor_def (Q : Measure Ω) (P0 : Set (Measure Ω)) (Estar : Ω → ℝ) :
    IsGROFor Q P0 Estar =
      (IsEVariableFor Estar P0 ∧ ∀ E : Ω → ℝ, IsEVariableFor E P0 → ePower Q E ≤ ePower Q Estar) :=
  rfl

/-- Characterization of `IsGROFor` by null validity and maximal extended e-power. -/
@[simp, grind =]
lemma isGROFor_iff {Q : Measure Ω} {P0 : Set (Measure Ω)} {Estar : Ω → ℝ} :
    IsGROFor Q P0 Estar ↔
      IsEVariableFor Estar P0 ∧ ∀ E : Ω → ℝ, IsEVariableFor E P0 → ePower Q E ≤ ePower Q Estar :=
  Iff.rfl

/-- **Numeraire GRO Sufficiency Theorem**: if `Estar` is a `Q`-a.e. positive valid e-variable for
`P0` with integrable log-wealth under a probability measure `Q`, and every valid e-variable `E` for
`P0` satisfies `0 ≤ᵐ[Q] E` and the numeraire inequality `∫ ω, E ω / Estar ω ∂Q ≤ 1` (with
`E / Estar` `Q`-integrable), then `Estar` is growth-rate optimal (`IsGROFor Q P0 Estar`). -/
theorem isGROFor_of_numeraire {Q : Measure Ω} [IsProbabilityMeasure Q] {P0 : Set (Measure Ω)}
    {Estar : Ω → ℝ} (hEstar : IsEVariableFor Estar P0) (hpos_star : ∀ᵐ ω ∂Q, 0 < Estar ω)
    (hint_star : Integrable (fun ω ↦ Real.log (Estar ω)) Q)
    (hnum : ∀ E : Ω → ℝ, IsEVariableFor E P0 →
      (0 ≤ᵐ[Q] E) ∧ Integrable (fun ω ↦ E ω / Estar ω) Q ∧ ∫ ω, E ω / Estar ω ∂Q ≤ 1) :
    IsGROFor Q P0 Estar := by
  refine ⟨hEstar, fun E hE ↦ ?_⟩
  by_cases hposE : ∀ᵐ ω ∂Q, 0 < E ω
  · obtain ⟨_, hint_ratio, hle_one⟩ := hnum E hE
    rw [ePower_eq_coe_realEPower hpos_star hint_star]
    let U : Ω → ℝ := fun ω ↦ Real.log (Estar ω) + (E ω / Estar ω - 1)
    have hint_sub : Integrable (fun ω ↦ E ω / Estar ω - 1) Q := hint_ratio.sub (integrable_const 1)
    have hint_U : Integrable U Q := hint_star.add hint_sub
    have hint_Up : Integrable (fun ω ↦ max (U ω) 0) Q := hint_U.pos_part
    have hint_Un : Integrable (fun ω ↦ max (-U ω) 0) Q := hint_U.neg_part
    have hlog_le_U : ∀ᵐ ω ∂Q, Real.log (E ω) ≤ U ω := by
      filter_upwards [hposE, hpos_star] with ω hEω hSω
      have hdiv_pos : 0 < E ω / Estar ω := div_pos hEω hSω
      rw [(mul_div_cancel₀ (E ω) hSω.ne').symm, Real.log_mul hSω.ne' hdiv_pos.ne']
      linarith [Real.log_le_sub_one_of_pos hdiv_pos]
    have hU_int_le : ∫ ω, U ω ∂Q ≤ realEPower Q Estar := by
      dsimp only [U]
      rw [integral_add hint_star hint_sub, integral_sub hint_ratio (integrable_const 1),
        integral_const, probReal_univ, one_smul, realEPower_def]
      linarith
    let lpE : Ω → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (Real.log (max (E ω) 1))
    let lnE : Ω → ℝ≥0∞ := fun ω ↦ if 0 < E ω then ENNReal.ofReal (max (-Real.log (E ω)) 0) else ⊤
    by_cases hln_top : ∫⁻ ω, lnE ω ∂Q = ⊤
    · rw [ePower_of_ae_pos hposE, hln_top, EReal.coe_ennreal_top, EReal.sub_top]; exact bot_le
    · have hpw : ∀ᵐ ω ∂Q,
          lpE ω + ENNReal.ofReal (max (-U ω) 0) ≤ ENNReal.ofReal (max (U ω) 0) + lnE ω := by
        filter_upwards [hposE, hlog_le_U] with ω hEω hleω
        simp only [lpE, lnE, log_max_one_eq_max_log_zero hEω, ite_eq_left hEω]
        rw [← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _),
          ← ENNReal.ofReal_add (le_max_right _ _) (le_max_right _ _)]
        refine ENNReal.ofReal_le_ofReal ?_
        linarith [eq_max_zero_sub_max_neg_zero (Real.log (E ω)),
          eq_max_zero_sub_max_neg_zero (U ω)]
      have hmS : AEMeasurable Estar Q :=
        (Real.continuous_exp.measurable.comp_aemeasurable
          hint_star.aestronglyMeasurable.aemeasurable).congr
          (by filter_upwards [hpos_star] with ω hSω using Real.exp_log hSω)
      have hmeas_E : AEMeasurable E Q :=
        (hint_ratio.aestronglyMeasurable.aemeasurable.mul hmS).congr
          (by filter_upwards [hpos_star] with ω hSω using div_mul_cancel₀ (E ω) hSω.ne')
      have haemeas_lpE : AEMeasurable lpE Q :=
        ENNReal.measurable_ofReal.comp_aemeasurable
          (Real.measurable_log.comp_aemeasurable (hmeas_E.max aemeasurable_const))
      have hl_Up := (ofReal_integral_eq_lintegral_ofReal hint_Up
        (Eventually.of_forall fun _ ↦ le_max_right _ _)).symm
      have hl_Un := (ofReal_integral_eq_lintegral_ofReal hint_Un
        (Eventually.of_forall fun _ ↦ le_max_right _ _)).symm
      have hsum_le : (∫⁻ ω, lpE ω ∂Q) + ∫⁻ ω, ENNReal.ofReal (max (-U ω) 0) ∂Q ≤
          (∫⁻ ω, ENNReal.ofReal (max (U ω) 0) ∂Q) + ∫⁻ ω, lnE ω ∂Q := by
        rw [← lintegral_add_left' haemeas_lpE,
          ← lintegral_add_left' hint_Up.aestronglyMeasurable.aemeasurable.ennreal_ofReal]
        exact lintegral_mono_ae hpw
      have hlp_lt_top : ∫⁻ ω, lpE ω ∂Q < ⊤ :=
        le_self_add.trans_lt (hsum_le.trans_lt (by
          rw [hl_Up]
          exact ENNReal.add_lt_top.mpr ⟨ENNReal.ofReal_lt_top, lt_top_iff_ne_top.mpr hln_top⟩))
      rw [hl_Up, hl_Un] at hsum_le
      have hnn_Up : 0 ≤ ∫ ω, max (U ω) 0 ∂Q := integral_nonneg fun _ ↦ le_max_right _ _
      have hnn_Un : 0 ≤ ∫ ω, max (-U ω) 0 ∂Q := integral_nonneg fun _ ↦ le_max_right _ _
      have htoReal := ENNReal.toReal_mono
        (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hln_top⟩) hsum_le
      rw [ENNReal.toReal_add hlp_lt_top.ne ENNReal.ofReal_ne_top,
        ENNReal.toReal_add ENNReal.ofReal_ne_top hln_top,
        ENNReal.toReal_ofReal hnn_Un, ENNReal.toReal_ofReal hnn_Up] at htoReal
      have hU_decomp : ∫ ω, U ω ∂Q = ∫ ω, max (U ω) 0 ∂Q - ∫ ω, max (-U ω) 0 ∂Q := by
        rw [← integral_sub hint_Up hint_Un]
        exact integral_congr_ae (Eventually.of_forall fun ω ↦ eq_max_zero_sub_max_neg_zero (U ω))
      rw [ePower_of_ae_pos hposE, ← EReal.coe_ennreal_toReal hlp_lt_top.ne,
        ← EReal.coe_ennreal_toReal hln_top, ← EReal.coe_sub, EReal.coe_le_coe_iff]
      linarith
  · rw [ePower_eq_bot_of_not_ae_pos hposE]; exact bot_le

/-- Real-valued corollary of the numeraire GRO bound: for any `Q`-a.e. positive valid e-variable
`E` with integrable log-wealth, `realEPower Q E ≤ realEPower Q Estar`. -/
theorem realEPower_le_of_numeraire {Q : Measure Ω} [IsProbabilityMeasure Q] {P0 : Set (Measure Ω)}
    {Estar E : Ω → ℝ} (hEstar : IsEVariableFor Estar P0) (hpos_star : ∀ᵐ ω ∂Q, 0 < Estar ω)
    (hint_star : Integrable (fun ω ↦ Real.log (Estar ω)) Q)
    (hnum : ∀ E' : Ω → ℝ, IsEVariableFor E' P0 →
      (0 ≤ᵐ[Q] E') ∧ Integrable (fun ω ↦ E' ω / Estar ω) Q ∧ ∫ ω, E' ω / Estar ω ∂Q ≤ 1)
    (hE : IsEVariableFor E P0) (hposE : ∀ᵐ ω ∂Q, 0 < E ω)
    (hintE : Integrable (fun ω ↦ Real.log (E ω)) Q) :
    realEPower Q E ≤ realEPower Q Estar := by
  have hgro := (isGROFor_of_numeraire hEstar hpos_star hint_star hnum).2 E hE
  rwa [ePower_eq_coe_realEPower hposE hintE, ePower_eq_coe_realEPower hpos_star hint_star,
    EReal.coe_le_coe_iff] at hgro

end ExtendedLogPower

section RegretDecomposition

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Total *e-power regret* of `Ehat` relative to the target GRO e-variable `Estar` under `Q`. -/
noncomputable def ePowerRegret (Q : Measure Ω) (Estar Ehat : Ω → ℝ) : ℝ :=
  realEPower Q Estar - realEPower Q Ehat

/-- *Null enlargement error* incurred when replacing `Estar` with the GRO `Esharp` of an enlarged
null. -/
noncomputable def nullEnlargementError (Q : Measure Ω) (Estar Esharp : Ω → ℝ) : ℝ :=
  realEPower Q Estar - realEPower Q Esharp

/-- *Approximation error* incurred when restricting from `Esharp` to `Eclass` in a model class. -/
noncomputable def ePowerApproxError (Q : Measure Ω) (Esharp Eclass : Ω → ℝ) : ℝ :=
  realEPower Q Esharp - realEPower Q Eclass

/-- *Estimation error* incurred when estimating the in-class optimum `Eclass` by `Ehat`. -/
noncomputable def ePowerEstimationError (Q : Measure Ω) (Eclass Ehat : Ω → ℝ) : ℝ :=
  realEPower Q Eclass - realEPower Q Ehat

/-- Definitional expansion of `ePowerRegret`. -/
lemma ePowerRegret_def (Q : Measure Ω) (Estar Ehat : Ω → ℝ) :
    ePowerRegret Q Estar Ehat = realEPower Q Estar - realEPower Q Ehat := rfl

/-- Definitional expansion of `nullEnlargementError`. -/
lemma nullEnlargementError_def (Q : Measure Ω) (Estar Esharp : Ω → ℝ) :
    nullEnlargementError Q Estar Esharp = realEPower Q Estar - realEPower Q Esharp := rfl

/-- Definitional expansion of `ePowerApproxError`. -/
lemma ePowerApproxError_def (Q : Measure Ω) (Esharp Eclass : Ω → ℝ) :
    ePowerApproxError Q Esharp Eclass = realEPower Q Esharp - realEPower Q Eclass := rfl

/-- Definitional expansion of `ePowerEstimationError`. -/
lemma ePowerEstimationError_def (Q : Measure Ω) (Eclass Ehat : Ω → ℝ) :
    ePowerEstimationError Q Eclass Ehat = realEPower Q Eclass - realEPower Q Ehat := rfl

/-- **Three-term e-power regret decomposition** into null enlargement, approximation, and
estimation errors. -/
theorem ePowerRegret_eq_add_errors (Q : Measure Ω) (Estar Esharp Eclass Ehat : Ω → ℝ) :
    ePowerRegret Q Estar Ehat =
      nullEnlargementError Q Estar Esharp + ePowerApproxError Q Esharp Eclass +
        ePowerEstimationError Q Eclass Ehat := by
  simp only [ePowerRegret_def, nullEnlargementError_def, ePowerApproxError_def,
    ePowerEstimationError_def]; ring

/-- Enlarging the null hypothesis from `P1` to `P2` (`P1 ⊆ P2`) yields a nonnegative null
enlargement error. -/
theorem nullEnlargementError_nonneg {Q : Measure Ω} {P1 P2 : Set (Measure Ω)}
    {Estar Esharp : Ω → ℝ} (hsub : P1 ⊆ P2) (hgro₁ : IsGROFor Q P1 Estar)
    (hsharp : IsEVariableFor Esharp P2)
    (hpos₁ : ∀ᵐ ω ∂Q, 0 < Estar ω) (hint₁ : Integrable (fun ω ↦ Real.log (Estar ω)) Q)
    (hpos₂ : ∀ᵐ ω ∂Q, 0 < Esharp ω) (hint₂ : Integrable (fun ω ↦ Real.log (Esharp ω)) Q) :
    0 ≤ nullEnlargementError Q Estar Esharp := by
  have hle := hgro₁.2 Esharp (hsharp.anti hsub)
  rw [ePower_eq_coe_realEPower hpos₁ hint₁, ePower_eq_coe_realEPower hpos₂ hint₂,
    EReal.coe_le_coe_iff] at hle
  rw [nullEnlargementError_def]; linarith

/-- Restricting from the GRO `Esharp` of `P2` to `Efamily ⊆ {E | IsEVariableFor E P2}` yields a
nonnegative approximation error. -/
theorem ePowerApproxError_nonneg {Q : Measure Ω} {P2 : Set (Measure Ω)}
    {Efamily : Set (Ω → ℝ)} {Esharp Eclass : Ω → ℝ}
    (hgro₂ : IsGROFor Q P2 Esharp) (hsub : Efamily ⊆ {E | IsEVariableFor E P2})
    (hmem : Eclass ∈ Efamily)
    (hpos_sharp : ∀ᵐ ω ∂Q, 0 < Esharp ω) (hint_sharp : Integrable (fun ω ↦ Real.log (Esharp ω)) Q)
    (hpos_cls : ∀ᵐ ω ∂Q, 0 < Eclass ω) (hint_cls : Integrable (fun ω ↦ Real.log (Eclass ω)) Q) :
    0 ≤ ePowerApproxError Q Esharp Eclass := by
  have hle := hgro₂.2 Eclass (hsub hmem)
  rw [ePower_eq_coe_realEPower hpos_sharp hint_sharp, ePower_eq_coe_realEPower hpos_cls hint_cls,
    EReal.coe_le_coe_iff] at hle
  rw [ePowerApproxError_def]; linarith

/-- Estimating an in-class e-power maximizer `Eclass ∈ Efamily` by `Ehat ∈ Efamily` yields a
nonnegative estimation error. -/
theorem ePowerEstimationError_nonneg {Q : Measure Ω} {Efamily : Set (Ω → ℝ)}
    {Eclass Ehat : Ω → ℝ}
    (hopt : ∀ E ∈ Efamily, ePower Q E ≤ ePower Q Eclass) (hhat : Ehat ∈ Efamily)
    (hpos_cls : ∀ᵐ ω ∂Q, 0 < Eclass ω) (hint_cls : Integrable (fun ω ↦ Real.log (Eclass ω)) Q)
    (hpos_hat : ∀ᵐ ω ∂Q, 0 < Ehat ω) (hint_hat : Integrable (fun ω ↦ Real.log (Ehat ω)) Q) :
    0 ≤ ePowerEstimationError Q Eclass Ehat := by
  have hle := hopt Ehat hhat
  rw [ePower_eq_coe_realEPower hpos_cls hint_cls, ePower_eq_coe_realEPower hpos_hat hint_hat,
    EReal.coe_le_coe_iff] at hle
  rw [ePowerEstimationError_def]; linarith

end RegretDecomposition

/-! ### 2. Machine-learning e-variable families and feature predictiveness signal -/

section MLEVariables

section Antisymmetric

/-- **Antisymmetric e-variable** (`1 + v * g p.1 p.2`) of Shaer et al. (2023) on `𝓣 × 𝓣`. -/
def antisymEVal {𝓣 : Type*} (v : ℝ) (g : 𝓣 → 𝓣 → ℝ) (p : 𝓣 × 𝓣) : ℝ := 1 + v * g p.1 p.2

/-- Definitional expansion of `antisymEVal`. -/
lemma antisymEVal_def {𝓣 : Type*} (v : ℝ) (g : 𝓣 → 𝓣 → ℝ) (p : 𝓣 × 𝓣) :
    antisymEVal v g p = 1 + v * g p.1 p.2 := rfl

/-- Pointwise evaluation of `antisymEVal` on `(a, b)`. -/
@[simp, grind =]
lemma antisymEVal_apply {𝓣 : Type*} (v : ℝ) (g : 𝓣 → 𝓣 → ℝ) (a b : 𝓣) :
    antisymEVal v g (a, b) = 1 + v * g a b := rfl

/-- When `g` is antisymmetric (`g b a = -g a b`) and `-1 ≤ v * g a b`, `antisymEVal v g p` lies in
`[0, 2]`. -/
theorem antisymEVal_mem_Icc {𝓣 : Type*} {v : ℝ} {g : 𝓣 → 𝓣 → ℝ}
    (hanti : ∀ a b, g b a = -g a b) (hlow : ∀ a b, -1 ≤ v * g a b) (p : 𝓣 × 𝓣) :
    antisymEVal v g p ∈ Icc (0 : ℝ) 2 := by
  have h1 := hlow p.1 p.2
  have hsym := hlow p.2 p.1
  rw [hanti p.1 p.2] at hsym
  rw [antisymEVal_def]; exact ⟨by linarith, by linarith⟩

/-- Under any `P ∈ exchNull`, an antisymmetric measurable kernel `g` with `-1 ≤ v * g a b` has
exact unit expectation `∫ p, antisymEVal v g p ∂P = 1`. -/
theorem integral_antisymEVal_eq_one {𝓣 : Type*} [MeasurableSpace 𝓣] {v : ℝ} {g : 𝓣 → 𝓣 → ℝ}
    (hg : Measurable (Function.uncurry g)) (hanti : ∀ a b, g b a = -g a b)
    (hlow : ∀ a b, -1 ≤ v * g a b) {P : Measure (𝓣 × 𝓣)} (hP : P ∈ exchNull) :
    ∫ p, antisymEVal v g p ∂P = 1 := by
  obtain ⟨hprob, hswap⟩ := hP
  have hvg_bdd : ∀ p : 𝓣 × 𝓣, ‖v * g p.1 p.2‖ ≤ 1 := fun p ↦ by
    have hmem := antisymEVal_mem_Icc hanti hlow p
    rw [antisymEVal_def, mem_Icc] at hmem
    rw [Real.norm_eq_abs, abs_le]; exact ⟨by linarith, by linarith⟩
  have hvg_m : Measurable (fun p : 𝓣 × 𝓣 ↦ v * g p.1 p.2) := hg.const_mul v
  have hint_vg : Integrable (fun p : 𝓣 × 𝓣 ↦ v * g p.1 p.2) P :=
    Integrable.of_bound hvg_m.aestronglyMeasurable 1 (Eventually.of_forall hvg_bdd)
  have hzero : ∫ p, v * g p.1 p.2 ∂P = 0 := by
    have hswap_int : ∫ p, v * g p.1 p.2 ∂P = ∫ p, v * g p.2 p.1 ∂P := by
      conv_lhs => rw [← hswap]
      exact integral_map measurable_swap.aemeasurable hvg_m.aestronglyMeasurable
    have hneg_int : ∫ p, v * g p.2 p.1 ∂P = -(∫ p, v * g p.1 p.2 ∂P) := by
      have heq : (fun p : 𝓣 × 𝓣 ↦ v * g p.2 p.1) = fun p ↦ -(v * g p.1 p.2) := by
        ext p; rw [hanti p.1 p.2]; ring
      rw [heq, integral_neg]
    linarith
  have heq : antisymEVal v g = fun p : 𝓣 × 𝓣 ↦ (1 : ℝ) + v * g p.1 p.2 := rfl
  rw [heq, integral_add (integrable_const 1) hint_vg, integral_const, probReal_univ, one_smul,
    hzero, add_zero]

/-- Any antisymmetric measurable function `g` with `-1 ≤ v * g a b` defines a valid e-variable for
`exchNull`. -/
theorem isEVariableFor_antisymEVal {𝓣 : Type*} [MeasurableSpace 𝓣] {v : ℝ} {g : 𝓣 → 𝓣 → ℝ}
    (hg : Measurable (Function.uncurry g)) (hanti : ∀ a b, g b a = -g a b)
    (hlow : ∀ a b, -1 ≤ v * g a b) : IsEVariableFor (antisymEVal v g) exchNull := fun P hP ↦ by
  have := hP.1
  have hm : Measurable (antisymEVal v g) := measurable_const.add (hg.const_mul v)
  have hint : Integrable (antisymEVal v g) P :=
    Integrable.of_bound hm.aestronglyMeasurable 2 (Eventually.of_forall fun p ↦ by
      have hmem := antisymEVal_mem_Icc hanti hlow p
      rw [Real.norm_eq_abs, abs_of_nonneg hmem.1]; exact hmem.2)
  exact ⟨hint, Eventually.of_forall fun p ↦ (antisymEVal_mem_Icc hanti hlow p).1,
    (integral_antisymEVal_eq_one hg hanti hlow hP).le⟩

end Antisymmetric

section PurePointwiseCB

/-- **Randomized coin-betting ML e-variable** (`E_{\mathrm{cb}}^\lambda`) on `𝓧 × 𝓧 × 𝓨 × 𝓩`
(coordinates `q = (x̃, x, y, z)`): `1 + lam * (l (m (x̃, z), y) - l (m (x, z), y))`. -/
def cbEVal {𝓧 𝓨 𝓨' 𝓩 : Type*} (m : 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ) (lam : ℝ)
    (q : 𝓧 × 𝓧 × 𝓨 × 𝓩) : ℝ :=
  1 + lam * (l (m (q.1, q.2.2.2), q.2.2.1) - l (m (q.2.1, q.2.2.2), q.2.2.1))

/-- Definitional expansion of `cbEVal`. -/
lemma cbEVal_def {𝓧 𝓨 𝓨' 𝓩 : Type*} (m : 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ) (lam : ℝ)
    (q : 𝓧 × 𝓧 × 𝓨 × 𝓩) :
    cbEVal m l lam q =
      1 + lam * (l (m (q.1, q.2.2.2), q.2.2.1) - l (m (q.2.1, q.2.2.2), q.2.2.1)) := rfl

/-- Pointwise evaluation of `cbEVal`. -/
@[simp, grind =]
lemma cbEVal_apply {𝓧 𝓨 𝓨' 𝓩 : Type*} (m : 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ) (lam : ℝ)
    (xtilde x : 𝓧) (y : 𝓨) (z : 𝓩) :
    cbEVal m l lam (xtilde, x, y, z) = 1 + lam * (l (m (xtilde, z), y) - l (m (x, z), y)) := rfl

/-- **Difference-clipped coin-betting ML e-variable**: clips the raw loss
difference `l (m (x̃, z), y) - l (m (x, z), y)` directly into `[-M, M]`. -/
noncomputable def cbClipEVal {𝓧 𝓨 𝓨' 𝓩 : Type*} (m : 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ)
    (lam M : ℝ) (q : 𝓧 × 𝓧 × 𝓨 × 𝓩) : ℝ :=
  1 + (lam / M) *
    max (min (l (m (q.1, q.2.2.2), q.2.2.1) - l (m (q.2.1, q.2.2.2), q.2.2.1)) M) (-M)

/-- Definitional expansion of `cbClipEVal`. -/
lemma cbClipEVal_def {𝓧 𝓨 𝓨' 𝓩 : Type*} (m : 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ) (lam M : ℝ)
    (q : 𝓧 × 𝓧 × 𝓨 × 𝓩) :
    cbClipEVal m l lam M q =
      1 + (lam / M) *
        max (min (l (m (q.1, q.2.2.2), q.2.2.1) - l (m (q.2.1, q.2.2.2), q.2.2.1)) M) (-M) := rfl

/-- Pointwise evaluation of `cbClipEVal`. -/
@[simp, grind =]
lemma cbClipEVal_apply {𝓧 𝓨 𝓨' 𝓩 : Type*} (m : 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ) (lam M : ℝ)
    (xtilde x : 𝓧) (y : 𝓨) (z : 𝓩) :
    cbClipEVal m l lam M (xtilde, x, y, z) =
      1 + (lam / M) * max (min (l (m (xtilde, z), y) - l (m (x, z), y)) M) (-M) := rfl

/-- **Small-threshold sign limit of `cbClipEVal`**: as `M → 0⁺`, `cbClipEVal m l lam M q` converges
to the sign e-variable `1 + lam * Real.sign d`. -/
theorem tendsto_cbClipEVal_sign {𝓧 𝓨 𝓨' 𝓩 : Type*} (m : 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ)
    (lam : ℝ) (q : 𝓧 × 𝓧 × 𝓨 × 𝓩) :
    Tendsto (fun M ↦ cbClipEVal m l lam M q) (𝓝[>] 0)
      (𝓝 (1 + lam * Real.sign
        (l (m (q.1, q.2.2.2), q.2.2.1) - l (m (q.2.1, q.2.2.2), q.2.2.1)))) := by
  let d := l (m (q.1, q.2.2.2), q.2.2.1) - l (m (q.2.1, q.2.2.2), q.2.2.1)
  rcases lt_trichotomy d 0 with hd | hd | hd
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT (neg_pos.mpr hd)] with M hM
    have hM_pos : 0 < M := hM.1
    have hM_lt : M < -d := hM.2
    change 1 + lam * Real.sign d = cbClipEVal m l lam M q
    rw [cbClipEVal_def, show l (m (q.1, q.2.2.2), q.2.2.1) - l (m (q.2.1, q.2.2.2), q.2.2.1) = d
      from rfl, Real.sign_of_neg hd, min_eq_left (by linarith), max_eq_right (by linarith)]
    field_simp [hM_pos.ne']
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with M (hM : 0 < M)
    change 1 + lam * Real.sign d = cbClipEVal m l lam M q
    rw [cbClipEVal_def, show l (m (q.1, q.2.2.2), q.2.2.1) - l (m (q.2.1, q.2.2.2), q.2.2.1) = d
      from rfl, hd, Real.sign_zero, min_eq_left hM.le, max_eq_left (by linarith)]; ring
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hd] with M hM
    have hM_pos : 0 < M := hM.1
    have hM_lt : M < d := hM.2
    change 1 + lam * Real.sign d = cbClipEVal m l lam M q
    rw [cbClipEVal_def, show l (m (q.1, q.2.2.2), q.2.2.1) - l (m (q.2.1, q.2.2.2), q.2.2.1) = d
      from rfl, Real.sign_of_pos hd, min_eq_right hM_lt.le, max_eq_left (by linarith),
      div_mul_cancel₀ lam hM_pos.ne', mul_one]

end PurePointwiseCB

section KernelDefinitions

variable {𝓧 𝓨 𝓨' 𝓩 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓩]

/-- **Exponential ML e-variable** (`E_{\mathrm{exp}}^\eta`): exponentiated negative loss normalized
under the model-X conditional kernel `K`. -/
noncomputable def expEVal (K : Kernel 𝓩 𝓧) (m : 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ) (η : ℝ)
    (p : 𝓧 × 𝓨 × 𝓩) : ℝ :=
  Real.exp (-η * l (m (p.1, p.2.2), p.2.1)) /
    ∫ x', Real.exp (-η * l (m (x', p.2.2), p.2.1)) ∂K p.2.2

/-- Definitional expansion of `expEVal`. -/
lemma expEVal_def (K : Kernel 𝓩 𝓧) (m : 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ) (η : ℝ)
    (p : 𝓧 × 𝓨 × 𝓩) :
    expEVal K m l η p =
      Real.exp (-η * l (m (p.1, p.2.2), p.2.1)) /
        ∫ x', Real.exp (-η * l (m (x', p.2.2), p.2.1)) ∂K p.2.2 := rfl

/-- **Derandomized (Rao–Blackwellized) coin-betting ML e-variable** (`E_{\mathrm{cb}}^\lambda`) on
`𝓧 × 𝓨 × 𝓩`. -/
noncomputable def cbRBEVal (K : Kernel 𝓩 𝓧) (m : 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ) (lam : ℝ)
    (p : 𝓧 × 𝓨 × 𝓩) : ℝ :=
  1 + lam * ((∫ x', l (m (x', p.2.2), p.2.1) ∂K p.2.2) - l (m (p.1, p.2.2), p.2.1))

/-- Definitional expansion of `cbRBEVal`. -/
lemma cbRBEVal_def (K : Kernel 𝓩 𝓧) (m : 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ) (lam : ℝ)
    (p : 𝓧 × 𝓨 × 𝓩) :
    cbRBEVal K m l lam p =
      1 + lam * ((∫ x', l (m (x', p.2.2), p.2.1) ∂K p.2.2) - l (m (p.1, p.2.2), p.2.1)) := rfl

/-- **Loss-capped coin-betting ML e-variable** (`E_{\mathrm{cb}}^{\lambda, M}`) for nonnegative
unbounded losses, capping `l` above at `M > 0` before derandomizing over `K`. -/
noncomputable def cbCapLossEVal (K : Kernel 𝓩 𝓧) (m : 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ) (lam M : ℝ)
    (p : 𝓧 × 𝓨 × 𝓩) : ℝ :=
  cbRBEVal K m (fun yp ↦ min (l yp) M) (lam / M) p

/-- Definitional expansion of `cbCapLossEVal`. -/
lemma cbCapLossEVal_def (K : Kernel 𝓩 𝓧) (m : 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ) (lam M : ℝ)
    (p : 𝓧 × 𝓨 × 𝓩) :
    cbCapLossEVal K m l lam M p =
      1 + (lam / M) *
        ((∫ x', min (l (m (x', p.2.2), p.2.1)) M ∂K p.2.2) -
          min (l (m (p.1, p.2.2), p.2.1)) M) := rfl

/-- **Feature predictiveness signal** (`\Delta`) on a dummy-augmented joint measure `P'` over
`(X̃, X, Y, Z)`. -/
noncomputable def predictivenessSignal [MeasurableSpace 𝓨] (m : 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ)
    (P' : Measure (𝓧 × 𝓧 × 𝓨 × 𝓩)) : ℝ :=
  (∫ q, l (m (q.1, q.2.2.2), q.2.2.1) ∂P') - ∫ q, l (m (q.2.1, q.2.2.2), q.2.2.1) ∂P'

/-- **Kernel feature predictiveness signal** (`\Delta`) for `K` and `P` over `(X, Y, Z)`. -/
noncomputable def kernelPredictivenessSignal [MeasurableSpace 𝓨] (K : Kernel 𝓩 𝓧)
    (m : 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ) (P : Measure (𝓧 × 𝓨 × 𝓩)) : ℝ :=
  (∫ p, (∫ x', l (m (x', p.2.2), p.2.1) ∂K p.2.2) ∂P) - ∫ p, l (m (p.1, p.2.2), p.2.1) ∂P

/-- Definitional expansion of `predictivenessSignal`. -/
lemma predictivenessSignal_def [MeasurableSpace 𝓨] (m : 𝓧 × 𝓩 → 𝓨') (l : 𝓨' × 𝓨 → ℝ)
    (P' : Measure (𝓧 × 𝓧 × 𝓨 × 𝓩)) :
    predictivenessSignal m l P' =
      (∫ q, l (m (q.1, q.2.2.2), q.2.2.1) ∂P') - ∫ q, l (m (q.2.1, q.2.2.2), q.2.2.1) ∂P' := rfl

/-- Definitional expansion of `kernelPredictivenessSignal`. -/
lemma kernelPredictivenessSignal_def [MeasurableSpace 𝓨] (K : Kernel 𝓩 𝓧) (m : 𝓧 × 𝓩 → 𝓨')
    (l : 𝓨' × 𝓨 → ℝ) (P : Measure (𝓧 × 𝓨 × 𝓩)) :
    kernelPredictivenessSignal K m l P =
      (∫ p, (∫ x', l (m (x', p.2.2), p.2.1) ∂K p.2.2) ∂P) - ∫ p, l (m (p.1, p.2.2), p.2.1) ∂P :=
  rfl

private lemma denom_expEVal_pos {K : Kernel 𝓩 𝓧} [IsMarkovKernel K] {m : 𝓧 × 𝓩 → 𝓨'}
    {l : 𝓨' × 𝓨 → ℝ} {η : ℝ} {y : 𝓨} {z : 𝓩}
    (hint : Integrable (fun x' ↦ Real.exp (-η * l (m (x', z), y))) (K z)) :
    0 < ∫ x', Real.exp (-η * l (m (x', z), y)) ∂K z := by
  rw [integral_pos_iff_support_of_nonneg (fun _ ↦ (Real.exp_pos _).le) hint]
  have hsupp : Function.support (fun x' ↦ Real.exp (-η * l (m (x', z), y))) = univ := by
    ext x'; simp [(Real.exp_pos _).ne']
  rw [hsupp, measure_univ]; exact zero_lt_one

/-- Strict positivity of `expEVal` when `K` is Markov and the tilted loss is `K z`-integrable. -/
theorem expEVal_pos {K : Kernel 𝓩 𝓧} [IsMarkovKernel K] {m : 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ}
    {η : ℝ} {p : 𝓧 × 𝓨 × 𝓩}
    (hint : Integrable (fun x' ↦ Real.exp (-η * l (m (x', p.2.2), p.2.1))) (K p.2.2)) :
    0 < expEVal K m l η p :=
  div_pos (Real.exp_pos _) (denom_expEVal_pos hint)

end KernelDefinitions

section ValidityAndSignalTheorems

variable {𝓧 𝓨 𝓨' 𝓩 : Type*} [MeasurableSpace 𝓧] [MeasurableSpace 𝓨] [MeasurableSpace 𝓨']
  [MeasurableSpace 𝓩]

/-- **Validity of `expEVal` under `modelXNull K`** whenever the tilted loss is `K z`-integrable for
all `(y, z)`. -/
theorem isEVariableFor_expEVal [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    [StandardBorelSpace 𝓨] [Nonempty 𝓨] [StandardBorelSpace 𝓩]
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K] {m : 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {η : ℝ}
    (hm : Measurable m) (hl : Measurable l)
    (hint : ∀ y z, Integrable (fun x' ↦ Real.exp (-η * l (m (x', z), y))) (K z)) :
    IsEVariableFor (expEVal K m l η) (modelXNull K) := fun P hP ↦ by
  have hprobP : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_modelXNull hP
  have hP_eq := eq_map_compProd_of_mem_modelXNull hP
  have hnum_m : Measurable (fun p : 𝓧 × 𝓨 × 𝓩 ↦ Real.exp (-η * l (m (p.1, p.2.2), p.2.1))) := by
    fun_prop
  have hden_sm : StronglyMeasurable
      (fun yz : 𝓨 × 𝓩 ↦ ∫ x', Real.exp (-η * l (m (x', yz.2), yz.1)) ∂K yz.2) := by
    have hg : StronglyMeasurable (fun q : (𝓨 × 𝓩) × 𝓧 ↦
        Real.exp (-η * l (m (q.2, q.1.2), q.1.1))) :=
      (by fun_prop : Measurable _).stronglyMeasurable
    exact hg.integral_kernel_prod_right' (κ := Kernel.prodMkLeft 𝓨 K)
  have hE_m : Measurable (expEVal K m l η) := hnum_m.div (hden_sm.measurable.comp measurable_snd)
  have hnn : ∀ p, 0 ≤ expEVal K m l η p := fun p ↦ (expEVal_pos (hint p.2.1 p.2.2)).le
  let α : (𝓨 × 𝓩) × 𝓧 → 𝓧 × 𝓨 × 𝓩 := fun q ↦ (q.2, q.1.1, q.1.2)
  have hα : Measurable α := by fun_prop
  have hlint_eq_one : ∫⁻ p, ENNReal.ofReal (expEVal K m l η p) ∂P = 1 := by
    have hgm : Measurable (fun p ↦ ENNReal.ofReal (expEVal K m l η p)) :=
      ENNReal.measurable_ofReal.comp hE_m
    conv_lhs => rw [hP_eq]
    rw [lintegral_map hgm hα,
      Measure.lintegral_compProd (f := fun q ↦ ENNReal.ofReal (expEVal K m l η (α q)))
        (hgm.comp hα)]
    have hinner : ∀ yz : 𝓨 × 𝓩,
        ∫⁻ x, ENNReal.ofReal (expEVal K m l η (α (yz, x))) ∂(Kernel.prodMkLeft 𝓨 K yz) = 1 :=
      fun yz ↦ by
        rw [Kernel.prodMkLeft_apply]
        have hint_div : Integrable (fun x ↦ expEVal K m l η (x, yz.1, yz.2)) (K yz.2) := by
          simp only [expEVal_def]; exact (hint yz.1 yz.2).div_const _
        change ∫⁻ x, ENNReal.ofReal (expEVal K m l η (x, yz.1, yz.2)) ∂K yz.2 = 1
        rw [← ofReal_integral_eq_lintegral_ofReal hint_div
          (Eventually.of_forall fun x ↦ hnn (x, yz.1, yz.2))]
        have hint_val : ∫ x, expEVal K m l η (x, yz.1, yz.2) ∂K yz.2 = 1 := by
          simp only [expEVal_def, integral_div]
          exact div_self (denom_expEVal_pos (hint yz.1 yz.2)).ne'
        rw [hint_val, ENNReal.ofReal_one]
    rw [lintegral_congr hinner, lintegral_one, measure_univ]
  have hint_P : Integrable (expEVal K m l η) P :=
    ⟨hE_m.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn), hlint_eq_one]
      exact ENNReal.one_lt_top⟩
  have hint_eq_one : ∫ p, expEVal K m l η p ∂P = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnn)
      hE_m.aestronglyMeasurable, hlint_eq_one, ENNReal.toReal_one]
  exact ⟨hint_P, Eventually.of_forall hnn, hint_eq_one.le⟩

/-- Specialization of `isEVariableFor_expEVal` for nonnegative losses (`0 ≤ l`) and `0 ≤ η`. -/
theorem isEVariableFor_expEVal_of_nonneg [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    [StandardBorelSpace 𝓨] [Nonempty 𝓨] [StandardBorelSpace 𝓩]
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K] {m : 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {η : ℝ}
    (hm : Measurable m) (hl : Measurable l) (hl_nn : ∀ yp, 0 ≤ l yp) (hη : 0 ≤ η) :
    IsEVariableFor (expEVal K m l η) (modelXNull K) := by
  refine isEVariableFor_expEVal hm hl fun y z ↦ ?_
  have hmeas : Measurable (fun x' ↦ Real.exp (-η * l (m (x', z), y))) := by fun_prop
  refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun x' ↦ ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  nlinarith [hl_nn (m (x', z), y)]

/-- Helper: any measurable function `d` on `𝓧 × 𝓧 × 𝓨 × 𝓩` bounded by `1` in absolute value and
negated under swapping `(q.1, q.2.1)` yields a valid e-variable `1 + d` for `modelXDummyNull K`. -/
private lemma isEVariableFor_one_add_of_swap_neg [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    {K : Kernel 𝓩 𝓧} {d : 𝓧 × 𝓧 × 𝓨 × 𝓩 → ℝ} (hd_m : Measurable d)
    (hd_bdd : ∀ q, |d q| ≤ 1) (hd_anti : ∀ q, d (q.2.1, q.1, q.2.2.1, q.2.2.2) = -d q) :
    IsEVariableFor (fun q ↦ 1 + d q) (modelXDummyNull K) := fun P' hP' ↦ by
  obtain ⟨hprobP', hswapP', _⟩ := hP'
  have hint_d : Integrable d P' :=
    Integrable.of_bound hd_m.aestronglyMeasurable 1 (Eventually.of_forall hd_bdd)
  have hswap_m : Measurable (fun q : 𝓧 × 𝓧 × 𝓨 × 𝓩 ↦ (q.2.1, q.1, q.2.2.1, q.2.2.2)) := by
    fun_prop
  have hzero : ∫ q, d q ∂P' = 0 := by
    have hswap_int : ∫ q, d q ∂P' = ∫ q, d (q.2.1, q.1, q.2.2.1, q.2.2.2) ∂P' := by
      conv_lhs => rw [← hswapP']
      exact integral_map hswap_m.aemeasurable hd_m.aestronglyMeasurable
    have hneg_int : ∫ q, d (q.2.1, q.1, q.2.2.1, q.2.2.2) ∂P' = -(∫ q, d q ∂P') := by
      rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall hd_anti)
    linarith
  refine ⟨(integrable_const 1).add hint_d, Eventually.of_forall fun q ↦ ?_, ?_⟩
  · change 0 ≤ 1 + d q; linarith [(abs_le.mp (hd_bdd q)).1]
  · rw [integral_add (integrable_const 1) hint_d, integral_const, probReal_univ, one_smul, hzero,
      add_zero]

/-- **Validity of `cbEVal` under `modelXDummyNull K`** when `0 ≤ l ≤ M` (`0 < M`) and
`|lam| ≤ 1 / M`. -/
theorem isEVariableFor_cbEVal [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    {K : Kernel 𝓩 𝓧} {m : 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {lam M : ℝ}
    (hm : Measurable m) (hl : Measurable l) (hM : 0 < M)
    (hl_bdd : ∀ yp, 0 ≤ l yp ∧ l yp ≤ M) (hlam : |lam| ≤ 1 / M) :
    IsEVariableFor (cbEVal m l lam) (modelXDummyNull K) := by
  refine isEVariableFor_one_add_of_swap_neg (by fun_prop) (fun q ↦ ?_) (fun q ↦ by ring)
  have h1 := hl_bdd (m (q.1, q.2.2.2), q.2.2.1)
  have h2 := hl_bdd (m (q.2.1, q.2.2.2), q.2.2.1)
  have habs : |l (m (q.1, q.2.2.2), q.2.2.1) - l (m (q.2.1, q.2.2.2), q.2.2.1)| ≤ M :=
    abs_le.mpr ⟨by linarith, by linarith⟩
  rw [abs_mul]
  exact (mul_le_mul hlam habs (abs_nonneg _) (by positivity)).trans_eq (one_div_mul_cancel hM.ne')

/-- **Validity of `cbRBEVal` under `modelXNull K`** when `0 ≤ l ≤ M` (`0 < M`) and `|lam| ≤ 1 / M`.
-/
theorem isEVariableFor_cbRBEVal [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    [StandardBorelSpace 𝓨] [Nonempty 𝓨] [StandardBorelSpace 𝓩]
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K] {m : 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {lam M : ℝ}
    (hm : Measurable m) (hl : Measurable l) (hM : 0 < M)
    (hl_bdd : ∀ yp, 0 ≤ l yp ∧ l yp ≤ M) (hlam : |lam| ≤ 1 / M) :
    IsEVariableFor (cbRBEVal K m l lam) (modelXNull K) := fun P hP ↦ by
  have hprobP : IsProbabilityMeasure P := isProbabilityMeasure_of_mem_modelXNull hP
  have hP_eq := eq_map_compProd_of_mem_modelXNull hP
  have hcond_bdd : ∀ y z, 0 ≤ ∫ x', l (m (x', z), y) ∂K z ∧ ∫ x', l (m (x', z), y) ∂K z ≤ M :=
    fun y z ↦ by
      have hmeas : Measurable (fun x' ↦ l (m (x', z), y)) := by fun_prop
      have hint_Kz : Integrable (fun x' ↦ l (m (x', z), y)) (K z) :=
        Integrable.of_bound hmeas.aestronglyMeasurable M (Eventually.of_forall fun x' ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hl_bdd _).1]; exact (hl_bdd _).2)
      exact ⟨integral_nonneg fun _ ↦ (hl_bdd _).1,
        (integral_mono hint_Kz (integrable_const M) fun _ ↦ (hl_bdd _).2).trans_eq (by simp)⟩
  have hd_bdd : ∀ p : 𝓧 × 𝓨 × 𝓩,
      |lam * ((∫ x', l (m (x', p.2.2), p.2.1) ∂K p.2.2) - l (m (p.1, p.2.2), p.2.1))| ≤ 1 :=
    fun p ↦ by
      have h1 := hcond_bdd p.2.1 p.2.2
      have h2 := hl_bdd (m (p.1, p.2.2), p.2.1)
      have habs : |(∫ x', l (m (x', p.2.2), p.2.1) ∂K p.2.2) - l (m (p.1, p.2.2), p.2.1)| ≤ M :=
        abs_le.mpr ⟨by linarith, by linarith⟩
      rw [abs_mul]
      exact (mul_le_mul hlam habs (abs_nonneg _) (by positivity)).trans_eq
        (one_div_mul_cancel hM.ne')
  have hcond_sm : StronglyMeasurable (fun yz : 𝓨 × 𝓩 ↦ ∫ x', l (m (x', yz.2), yz.1) ∂K yz.2) := by
    have hg : StronglyMeasurable (fun q : (𝓨 × 𝓩) × 𝓧 ↦ l (m (q.2, q.1.2), q.1.1)) :=
      (by fun_prop : Measurable _).stronglyMeasurable
    exact hg.integral_kernel_prod_right' (κ := Kernel.prodMkLeft 𝓨 K)
  have hd_m : Measurable (fun p : 𝓧 × 𝓨 × 𝓩 ↦
      lam * ((∫ x', l (m (x', p.2.2), p.2.1) ∂K p.2.2) - l (m (p.1, p.2.2), p.2.1))) :=
    measurable_const.mul ((hcond_sm.measurable.comp measurable_snd).sub (by fun_prop))
  have hint_d : Integrable (fun p : 𝓧 × 𝓨 × 𝓩 ↦
      lam * ((∫ x', l (m (x', p.2.2), p.2.1) ∂K p.2.2) - l (m (p.1, p.2.2), p.2.1))) P :=
    Integrable.of_bound hd_m.aestronglyMeasurable 1 (Eventually.of_forall hd_bdd)
  have hzero : ∫ p,
      lam * ((∫ x', l (m (x', p.2.2), p.2.1) ∂K p.2.2) - l (m (p.1, p.2.2), p.2.1)) ∂P = 0 := by
    let α : (𝓨 × 𝓩) × 𝓧 → 𝓧 × 𝓨 × 𝓩 := fun q ↦ (q.2, q.1.1, q.1.2)
    have hα : Measurable α := by fun_prop
    have hint_comp : Integrable (fun q : (𝓨 × 𝓩) × 𝓧 ↦
        lam * ((∫ x', l (m (x', q.1.2), q.1.1) ∂K q.1.2) - l (m (q.2, q.1.2), q.1.1)))
        ((P.map (fun p ↦ (p.2.1, p.2.2))) ⊗ₘ Kernel.prodMkLeft 𝓨 K) :=
      Integrable.of_bound (hd_m.comp hα).aestronglyMeasurable 1
        (Eventually.of_forall fun q ↦ hd_bdd (α q))
    conv_lhs => rw [hP_eq]
    rw [integral_map hα.aemeasurable hd_m.aestronglyMeasurable,
      Measure.integral_compProd hint_comp]
    have hinner : ∀ yz : 𝓨 × 𝓩,
        ∫ x, lam * ((∫ x', l (m (x', yz.2), yz.1) ∂K yz.2) - l (m (x, yz.2), yz.1)) ∂K yz.2 = 0 :=
      fun yz ↦ by
        have hmeas_x : Measurable (fun x ↦ l (m (x, yz.2), yz.1)) := by fun_prop
        have hint_x : Integrable (fun x ↦ l (m (x, yz.2), yz.1)) (K yz.2) :=
          Integrable.of_bound hmeas_x.aestronglyMeasurable M (Eventually.of_forall fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hl_bdd _).1]; exact (hl_bdd _).2)
        rw [integral_const_mul, integral_sub (integrable_const _) hint_x, integral_const,
          probReal_univ, one_smul, sub_self, mul_zero]
    simp_rw [Kernel.prodMkLeft_apply, hinner, integral_zero]
  have heq : cbRBEVal K m l lam = fun p : 𝓧 × 𝓨 × 𝓩 ↦
      (1 : ℝ) +
        lam * ((∫ x', l (m (x', p.2.2), p.2.1) ∂K p.2.2) - l (m (p.1, p.2.2), p.2.1)) := rfl
  refine ⟨(integrable_const 1).add hint_d, Eventually.of_forall fun p ↦ ?_, ?_⟩
  · change 0 ≤ cbRBEVal K m l lam p
    have h := abs_le.mp (hd_bdd p); rw [cbRBEVal_def]; linarith
  · rw [heq, integral_add (integrable_const 1) hint_d, integral_const, probReal_univ, one_smul,
      hzero, add_zero]

/-- **Validity of `cbCapLossEVal` under `modelXNull K`** for nonnegative losses (`0 ≤ l`), `0 < M`,
and `|lam| ≤ 1`. -/
theorem isEVariableFor_cbCapLossEVal [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    [StandardBorelSpace 𝓨] [Nonempty 𝓨] [StandardBorelSpace 𝓩]
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K] {m : 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {lam M : ℝ}
    (hm : Measurable m) (hl : Measurable l) (hl_nn : ∀ yp, 0 ≤ l yp)
    (hM : 0 < M) (hlam : |lam| ≤ 1) :
    IsEVariableFor (cbCapLossEVal K m l lam M) (modelXNull K) := by
  refine isEVariableFor_cbRBEVal hm (hl.min measurable_const) hM
    (fun yp ↦ ⟨le_min (hl_nn yp) hM.le, min_le_right _ _⟩) ?_
  rw [abs_div, abs_of_pos hM, div_le_div_iff_of_pos_right hM]; exact hlam

private lemma clip_neg {d M : ℝ} (hM : 0 ≤ M) :
    max (min (-d) M) (-M) = -max (min d M) (-M) := by
  rcases le_total d (-M) with h1 | h1
  · rw [min_eq_right (by linarith), max_eq_left (by linarith), min_eq_left (by linarith),
      max_eq_right h1, neg_neg]
  · rcases le_total d M with h2 | h2
    · rw [min_eq_left (by linarith), max_eq_left (by linarith), min_eq_left h2, max_eq_left h1]
    · rw [min_eq_left (by linarith), max_eq_right (by linarith), min_eq_right h2,
        max_eq_left (by linarith)]

private lemma abs_clip_le {d M : ℝ} (hM : 0 ≤ M) : |max (min d M) (-M)| ≤ M := by
  rw [abs_le]; exact ⟨le_max_right _ _, max_le (min_le_right _ _) (by linarith)⟩

/-- **Validity of `cbClipEVal` under `modelXDummyNull K`** for arbitrary measurable losses `l`,
`0 < M`, and `|lam| ≤ 1`. -/
theorem isEVariableFor_cbClipEVal [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    {K : Kernel 𝓩 𝓧} {m : 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {lam M : ℝ}
    (hm : Measurable m) (hl : Measurable l) (hM : 0 < M) (hlam : |lam| ≤ 1) :
    IsEVariableFor (cbClipEVal m l lam M) (modelXDummyNull K) := by
  refine isEVariableFor_one_add_of_swap_neg (by fun_prop) (fun q ↦ ?_) (fun q ↦ ?_)
  · rw [abs_mul, abs_div, abs_of_pos hM]
    exact (mul_le_mul (div_le_div_of_nonneg_right hlam hM.le) (abs_clip_le hM.le)
      (abs_nonneg _) (by positivity)).trans_eq (one_div_mul_cancel hM.ne')
  · have hsub : l (m (q.2.1, q.2.2.2), q.2.2.1) - l (m (q.1, q.2.2.2), q.2.2.1) =
        -(l (m (q.1, q.2.2.2), q.2.2.1) - l (m (q.2.1, q.2.2.2), q.2.2.1)) := by ring
    rw [hsub, clip_neg hM.le, mul_neg]

/-- On `extendModelXDummy K P` (when the dummy loss is integrable), `predictivenessSignal` agrees
with `kernelPredictivenessSignal K m l P`. -/
theorem predictivenessSignal_extendModelXDummy {K : Kernel 𝓩 𝓧} [IsMarkovKernel K]
    {m : 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {P : Measure (𝓧 × 𝓨 × 𝓩)} [SFinite P]
    (hm : Measurable m) (hl : Measurable l)
    (hint_dummy : Integrable (fun q : 𝓧 × 𝓧 × 𝓨 × 𝓩 ↦ l (m (q.1, q.2.2.2), q.2.2.1))
      (extendModelXDummy K P)) :
    predictivenessSignal m l (extendModelXDummy K P) = kernelPredictivenessSignal K m l P := by
  rw [predictivenessSignal_def, kernelPredictivenessSignal_def]
  congr 1
  · have hm_d : Measurable (fun q : 𝓧 × 𝓧 × 𝓨 × 𝓩 ↦ l (m (q.1, q.2.2.2), q.2.2.1)) := by fun_prop
    have hint_cp : Integrable (fun r : (𝓧 × 𝓨 × 𝓩) × 𝓧 ↦ l (m (r.2, r.1.2.2), r.1.2.1))
        (P ⊗ₘ Kernel.prodMkLeft 𝓧 (Kernel.prodMkLeft 𝓨 K)) := by
      rw [extendModelXDummy_def] at hint_dummy
      exact (integrable_map_measure hm_d.aestronglyMeasurable measurable_swap.aemeasurable).mp
        hint_dummy
    rw [extendModelXDummy_def, integral_map measurable_swap.aemeasurable hm_d.aestronglyMeasurable]
    exact Measure.integral_compProd hint_cp
  · have hm_obs : Measurable (fun p : 𝓧 × 𝓨 × 𝓩 ↦ l (m (p.1, p.2.2), p.2.1)) := by fun_prop
    conv_rhs => rw [← map_snd_extendModelXDummy K P]
    exact (integral_map measurable_snd.aemeasurable hm_obs.aestronglyMeasurable).symm

/-- Under any `P' ∈ modelXDummyNull K`, the feature predictiveness signal vanishes (`Δ = 0`). -/
theorem predictivenessSignal_eq_zero_of_mem_modelXDummyNull [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    {K : Kernel 𝓩 𝓧} {m : 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ} {P' : Measure (𝓧 × 𝓧 × 𝓨 × 𝓩)}
    (hP' : P' ∈ modelXDummyNull K) (hm : Measurable m) (hl : Measurable l) :
    predictivenessSignal m l P' = 0 := by
  obtain ⟨_, hswapP', _⟩ := hP'
  rw [predictivenessSignal_def, sub_eq_zero]
  have hm2 : Measurable (fun q : 𝓧 × 𝓧 × 𝓨 × 𝓩 ↦ l (m (q.2.1, q.2.2.2), q.2.2.1)) := by fun_prop
  have hswap_m : Measurable (fun q : 𝓧 × 𝓧 × 𝓨 × 𝓩 ↦ (q.2.1, q.1, q.2.2.1, q.2.2.2)) := by
    fun_prop
  conv_rhs => rw [← hswapP']
  exact (integral_map hswap_m.aemeasurable hm2.aestronglyMeasurable).symm

/-- Under any `P ∈ modelXNull K` (when the dummy loss is integrable on `extendModelXDummy K P`),
`kernelPredictivenessSignal K m l P = 0`. -/
theorem kernelPredictivenessSignal_eq_zero_of_mem_modelXNull [StandardBorelSpace 𝓧] [Nonempty 𝓧]
    [StandardBorelSpace 𝓨] [Nonempty 𝓨] [StandardBorelSpace 𝓩]
    {K : Kernel 𝓩 𝓧} [IsMarkovKernel K] {m : 𝓧 × 𝓩 → 𝓨'} {l : 𝓨' × 𝓨 → ℝ}
    {P : Measure (𝓧 × 𝓨 × 𝓩)} (hP : P ∈ modelXNull K) (hm : Measurable m) (hl : Measurable l)
    (hint_dummy : Integrable (fun q : 𝓧 × 𝓧 × 𝓨 × 𝓩 ↦ l (m (q.1, q.2.2.2), q.2.2.1))
      (extendModelXDummy K P)) :
    kernelPredictivenessSignal K m l P = 0 := by
  have := isProbabilityMeasure_of_mem_modelXNull hP
  rw [← predictivenessSignal_extendModelXDummy hm hl hint_dummy]
  exact predictivenessSignal_eq_zero_of_mem_modelXDummyNull
    (extendModelXDummy_mem_modelXDummyNull hP) hm hl

end ValidityAndSignalTheorems

end MLEVariables

end Papers.arxiv_2610_11388
