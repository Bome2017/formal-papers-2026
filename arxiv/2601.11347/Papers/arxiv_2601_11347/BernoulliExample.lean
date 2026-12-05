module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sebastian Arnold and Eugenio Clerico, "Optimal e-values for testing the mean of a bounded random
variable against a composite alternative", arXiv:2601.11347, https://arxiv.org/abs/2601.11347.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2601_11347/README.md. -/

public import PaperLib.Statistics.CoinBetting.BinaryInverse
public import Papers.arxiv_2601_11347.OptimalityCriteria

/-!
# Bernoulli Testing Example: GRO and GROW Analysis (arXiv:2601.11347)

Formalizes the Bernoulli model setup, AC domination, GRO characterization, and trivial GROW
solutions from Section 2 (`\label{sec:(RE)GRO(W)}`, Example 1 `\label{ex:bern}`) of Sebastian
Arnold and Eugenio Clerico, *"Optimal e-values for testing the mean of a bounded random variable
against a composite alternative"* (`arXiv:2601.11347` v2).

## Main declarations

- `bernProbMeas`, `bernNull`, `bernOneSidedAlt`, `bernAgnosticAlt`, `bernEVar`, `bernEpsOne`,
  `bernEpsTwo`, `isDominatedPair_bernOneSided`, `isDominatedPair_bernAgnostic`,
  `bernEVar_isEVariableFor`, `bern_eVariableFor_domination`, `bern_ePower_eq`,
  `bern_ePower_self_eq`, `bern_gro_eq`, `bern_ePower_sub_gro`, `bern_isGROEVar_iff`,
  `bern_grow_oneSided`, `bern_grow_agnostic`.

## Source correspondence

`arXiv.tex` (`arXiv:2601.11347` v2):
- **Section 2 (`\label{sec:(RE)GRO(W)}`, Example 1 `\label{ex:bern}`)**:
  `bernProbMeas`, `bernNull`, `bernOneSidedAlt`, `bernAgnosticAlt`, `bernEVar`,
  `isDominatedPair_bernOneSided`, `isDominatedPair_bernAgnostic`, `bernEVar_isEVariableFor`,
  `bern_eVariableFor_domination`, `bern_ePower_eq`, `bern_gro_eq`, `bern_grow_oneSided`,
  `bern_grow_agnostic`.
-/

@[expose] public section

namespace Papers.arxiv_2601_11347

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory unitInterval

/-- Bernoulli probability measure `Ber(μ)` on `Bool`. -/
noncomputable def bernProbMeas (μ : unitInterval) : ProbabilityMeasure Bool :=
  (bernoulliMeasure true false μ).toProbabilityMeasure

/-- Definitional expansion of `bernProbMeas`. -/
lemma bernProbMeas_def (μ : unitInterval) :
    bernProbMeas μ = (bernoulliMeasure true false μ).toProbabilityMeasure :=
  rfl

/-- Underlying measure of `bernProbMeas μ`. -/
@[simp, grind =]
lemma toMeasure_bernProbMeas (μ : unitInterval) :
    (bernProbMeas μ : Measure Bool) = bernoulliMeasure true false μ :=
  rfl

/-- Injectivity of `bernProbMeas`. -/
lemma bernProbMeas_injective : Function.Injective bernProbMeas := by
  intro μ₁ μ₂ h
  have hr := congrArg (fun P : ProbabilityMeasure Bool ↦ (P : Measure Bool).real {true}) h
  rw [toMeasure_bernProbMeas, toMeasure_bernProbMeas,
    bernoulliMeasure_real_apply_of_mem_of_notMem μ₁ (measurableSet_singleton true) rfl (by simp),
    bernoulliMeasure_real_apply_of_mem_of_notMem μ₂ (measurableSet_singleton true) rfl (by simp)]
    at hr
  exact Subtype.ext hr

private lemma bernProbMeas_eq_mixProbMeas (μ : unitInterval) :
    bernProbMeas μ = mixProbMeas (μ : ℝ) μ.2 (bernProbMeas 1) (bernProbMeas 0) := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [toMeasure_bernProbMeas, toMeasure_mixProbMeas, bernoulliMeasure_def]
  simp only [toMeasure_bernProbMeas, bernoulliMeasure_one, bernoulliMeasure_zero]
  congr 1
  · congr 1; apply Subtype.ext; simp [unitInterval.nonneg]
  · congr 1; apply Subtype.ext
    change 1 - (μ : ℝ) = max (1 - (μ : ℝ)) 0
    exact (max_eq_left (sub_nonneg.mpr (unitInterval.le_one μ))).symm

private lemma eExpectation_bern_endpoint {μ : unitInterval} {b₀ : Bool}
    (hb : (bernProbMeas μ : Measure Bool) = Measure.dirac b₀) (g : Bool → EReal) :
    eExpectation (bernProbMeas μ) g = g b₀ := by
  rw [eExpectation_def, hb, lintegral_dirac, lintegral_dirac]
  cases hg : g b₀ using EReal.rec with
  | bot => simp
  | top => simp
  | coe r =>
    have hneg : (-(r : EReal)).toENNReal ≠ ⊤ := by
      rw [← EReal.coe_neg, EReal.real_coe_toENNReal]; exact ENNReal.ofReal_ne_top
    rw [ite_eq_right hneg]
    simp only [← EReal.coe_neg, EReal.real_coe_toENNReal, EReal.coe_ennreal_ofReal]
    norm_cast
    rcases le_total r 0 with h | h <;> simp [h]

/-- E-power under `bernProbMeas μ` decomposes as the Bernoulli mixture of `erealLog (E true)` and
`erealLog (E false)`. -/
lemma ePower_bernProbMeas (μ : unitInterval) (E : Bool → ℝ) :
    ePower (bernProbMeas μ) E =
      ((μ : ℝ) : EReal) * erealLog (E true) +
        ((1 - (μ : ℝ) : ℝ) : EReal) * erealLog (E false) := by
  conv_lhs => rw [bernProbMeas_eq_mixProbMeas μ]
  rw [ePower_mixProbMeas μ.2 (bernProbMeas 1) (bernProbMeas 0) E, ePower_def, ePower_def,
    eExpectation_bern_endpoint (b₀ := true) (by simp),
    eExpectation_bern_endpoint (b₀ := false) (by simp)]

/-- Simple Bernoulli null hypothesis `{Ber(μ₀)}`. -/
noncomputable def bernNull (μ₀ : unitInterval) : Set (ProbabilityMeasure Bool) :=
  {bernProbMeas μ₀}

/-- Definitional expansion of `bernNull`. -/
lemma bernNull_def (μ₀ : unitInterval) : bernNull μ₀ = {bernProbMeas μ₀} := rfl

/-- Membership characterization for `bernNull`. -/
@[simp, grind =]
lemma mem_bernNull_iff {μ₀ : unitInterval} {P : ProbabilityMeasure Bool} :
    P ∈ bernNull μ₀ ↔ P = bernProbMeas μ₀ := Iff.rfl

/-- One-sided Bernoulli alternative `{Ber(μ) | μ₀ < μ}`. -/
noncomputable def bernOneSidedAlt (μ₀ : unitInterval) : Set (ProbabilityMeasure Bool) :=
  { Q | ∃ μ : unitInterval, (μ₀ : ℝ) < μ ∧ Q = bernProbMeas μ }

/-- Definitional expansion of `bernOneSidedAlt`. -/
lemma bernOneSidedAlt_def (μ₀ : unitInterval) :
    bernOneSidedAlt μ₀ = { Q | ∃ μ : unitInterval, (μ₀ : ℝ) < μ ∧ Q = bernProbMeas μ } := rfl

/-- Membership characterization for `bernOneSidedAlt`. -/
@[simp, grind =]
lemma mem_bernOneSidedAlt_iff {μ₀ : unitInterval} {Q : ProbabilityMeasure Bool} :
    Q ∈ bernOneSidedAlt μ₀ ↔ ∃ μ : unitInterval, (μ₀ : ℝ) < μ ∧ Q = bernProbMeas μ := Iff.rfl

/-- Agnostic Bernoulli alternative `{Ber(μ) | μ ≠ μ₀}`. -/
noncomputable def bernAgnosticAlt (μ₀ : unitInterval) : Set (ProbabilityMeasure Bool) :=
  { Q | ∃ μ : unitInterval, μ ≠ μ₀ ∧ Q = bernProbMeas μ }

/-- Definitional expansion of `bernAgnosticAlt`. -/
lemma bernAgnosticAlt_def (μ₀ : unitInterval) :
    bernAgnosticAlt μ₀ = { Q | ∃ μ : unitInterval, μ ≠ μ₀ ∧ Q = bernProbMeas μ } := rfl

/-- Membership characterization for `bernAgnosticAlt`. -/
@[simp, grind =]
lemma mem_bernAgnosticAlt_iff {μ₀ : unitInterval} {Q : ProbabilityMeasure Bool} :
    Q ∈ bernAgnosticAlt μ₀ ↔ ∃ μ : unitInterval, μ ≠ μ₀ ∧ Q = bernProbMeas μ := Iff.rfl

/-- Canonical Bernoulli likelihood-ratio e-variable `Z_ε(b)`. -/
noncomputable def bernEVar (μ₀ ε : unitInterval) (b : Bool) : ℝ :=
  if b then (ε : ℝ) / μ₀ else (1 - (ε : ℝ)) / (1 - (μ₀ : ℝ))

/-- Definitional expansion of `bernEVar`. -/
lemma bernEVar_def (μ₀ ε : unitInterval) (b : Bool) :
    bernEVar μ₀ ε b = if b then (ε : ℝ) / μ₀ else (1 - (ε : ℝ)) / (1 - (μ₀ : ℝ)) := rfl

/-- Evaluation of `bernEVar` at `true`. -/
@[simp, grind =]
lemma bernEVar_true (μ₀ ε : unitInterval) : bernEVar μ₀ ε true = (ε : ℝ) / μ₀ := rfl

/-- Evaluation of `bernEVar` at `false`. -/
@[simp, grind =]
lemma bernEVar_false (μ₀ ε : unitInterval) :
    bernEVar μ₀ ε false = (1 - (ε : ℝ)) / (1 - (μ₀ : ℝ)) := rfl

/-- `bernEVar μ₀ ε` is everywhere nonnegative. -/
lemma bernEVar_nonneg (μ₀ ε : unitInterval) (b : Bool) : 0 ≤ bernEVar μ₀ ε b := by
  cases b
  · exact div_nonneg (sub_nonneg.mpr (unitInterval.le_one ε))
      (sub_nonneg.mpr (unitInterval.le_one μ₀))
  · exact div_nonneg (unitInterval.nonneg ε) (unitInterval.nonneg μ₀)

/-- For `0 < μ₀ < 1`, `bernEVar μ₀ μ₀ = 1`. -/
lemma bernEVar_self {μ₀ : unitInterval} (hμ₀0 : 0 < (μ₀ : ℝ)) (hμ₀1 : (μ₀ : ℝ) < 1) :
    bernEVar μ₀ μ₀ = 1 := by
  ext b; cases b
  · simp [div_self (sub_pos.mpr hμ₀1).ne']
  · simp [div_self hμ₀0.ne']

/-- Closed-form REGROW parameter `ε₁* = 1 / (1 + (1 - μ₀) * μ₀^(μ₀ / (1 - μ₀)))`. -/
noncomputable def bernEpsOne (μ₀ : ℝ) : ℝ :=
  1 / (1 + (1 - μ₀) * μ₀ ^ (μ₀ / (1 - μ₀)))

/-- Definitional expansion of `bernEpsOne`. -/
lemma bernEpsOne_def (μ₀ : ℝ) :
    bernEpsOne μ₀ = 1 / (1 + (1 - μ₀) * μ₀ ^ (μ₀ / (1 - μ₀))) := rfl

/-- For `μ₀ ∈ (0, 1)`, `bernEpsOne μ₀` lies strictly in `(μ₀, 1)`. -/
theorem bernEpsOne_mem_Ioo {μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo (0 : ℝ) 1) :
    bernEpsOne μ₀ ∈ Set.Ioo μ₀ 1 := by
  have h1m : 0 < 1 - μ₀ := sub_pos.mpr hμ₀.2
  have hc_pos : 0 < (1 - μ₀) * μ₀ ^ (μ₀ / (1 - μ₀)) :=
    mul_pos h1m (Real.rpow_pos_of_pos hμ₀.1 _)
  have hden_pos : 0 < 1 + (1 - μ₀) * μ₀ ^ (μ₀ / (1 - μ₀)) := by linarith
  have hpow_lt : μ₀ ^ (μ₀ / (1 - μ₀)) < 1 :=
    Real.rpow_lt_one hμ₀.1.le hμ₀.2 (div_pos hμ₀.1 h1m)
  have hprod_lt : μ₀ * μ₀ ^ (μ₀ / (1 - μ₀)) < 1 :=
    (mul_le_mul_of_nonneg_left hpow_lt.le hμ₀.1.le).trans_lt (by linarith [hμ₀.2])
  have hmul_lt : μ₀ * ((1 - μ₀) * μ₀ ^ (μ₀ / (1 - μ₀))) < 1 - μ₀ := by
    calc
      μ₀ * ((1 - μ₀) * μ₀ ^ (μ₀ / (1 - μ₀)))
          = (1 - μ₀) * (μ₀ * μ₀ ^ (μ₀ / (1 - μ₀))) := by ring
      _ < (1 - μ₀) * 1 := mul_lt_mul_of_pos_left hprod_lt h1m
      _ = 1 - μ₀ := mul_one _
  refine ⟨?_, ?_⟩
  · rw [bernEpsOne_def, lt_div_iff₀ hden_pos]; linarith
  · rw [bernEpsOne_def, one_div_lt hden_pos zero_lt_one]; linarith

/-- For `μ₀ ∈ (0, 1)`, `bernEpsOne μ₀ ∈ [0, 1]`. -/
lemma bernEpsOne_mem_Icc {μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo (0 : ℝ) 1) :
    bernEpsOne μ₀ ∈ Set.Icc (0 : ℝ) 1 :=
  let h := bernEpsOne_mem_Ioo hμ₀
  ⟨hμ₀.1.le.trans h.1.le, h.2.le⟩

/-- Symmetric REGROW parameter `ε₂* = 1 / 2` for the agnostic Bernoulli alternative. -/
noncomputable def bernEpsTwo : ℝ := 1 / 2

/-- Definitional expansion of `bernEpsTwo`. -/
lemma bernEpsTwo_def : bernEpsTwo = 1 / 2 := rfl

/-- `bernEpsTwo ∈ [0, 1]`. -/
lemma bernEpsTwo_mem_Icc : bernEpsTwo ∈ Set.Icc (0 : ℝ) 1 := by
  rw [bernEpsTwo_def]; constructor <;> norm_num

private lemma isDominatedPair_bool (PSet QSet : Set (ProbabilityMeasure Bool)) :
    IsDominatedPair PSet QSet := by
  rw [isDominatedPair_iff]
  refine ⟨Measure.count, inferInstance, ?_, ?_⟩
  all_goals
    intro P _
    refine Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ ?_
    have hs0 : s = ∅ := by
      by_contra hne
      obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr hne
      exact (lt_of_lt_of_le (by simp)
        (measure_mono (Set.singleton_subset_iff.mpr hx))).ne' h0
    simp [hs0]

/-- The AC assumption holds for `(bernNull μ₀, bernOneSidedAlt μ₀)` via `Measure.count`. -/
theorem isDominatedPair_bernOneSided (μ₀ : unitInterval) :
    IsDominatedPair (bernNull μ₀) (bernOneSidedAlt μ₀) :=
  isDominatedPair_bool _ _

/-- The AC assumption holds for `(bernNull μ₀, bernAgnosticAlt μ₀)` via `Measure.count`. -/
theorem isDominatedPair_bernAgnostic (μ₀ : unitInterval) :
    IsDominatedPair (bernNull μ₀) (bernAgnosticAlt μ₀) :=
  isDominatedPair_bool _ _

/-- For `0 < μ₀ < 1` and `ε ∈ [0, 1]`, `bernEVar μ₀ ε` is an e-variable for `bernNull μ₀`. -/
theorem bernEVar_isEVariableFor {μ₀ : unitInterval} (hμ₀0 : 0 < (μ₀ : ℝ)) (hμ₀1 : (μ₀ : ℝ) < 1)
    (ε : unitInterval) :
    IsEVariableFor (bernNull μ₀) (bernEVar μ₀ ε) := by
  rw [isEVariableFor_iff]
  refine ⟨Measurable.of_discrete, bernEVar_nonneg μ₀ ε, fun P hP ↦ ?_⟩
  rw [mem_bernNull_iff.mp hP, isEVariable_iff]
  refine ⟨integrable_bernoulliMeasure true false μ₀ _,
    Eventually.of_forall (bernEVar_nonneg μ₀ ε), ?_⟩
  rw [toMeasure_bernProbMeas, integral_bernoulliMeasure]
  simp only [smul_eq_mul, bernEVar_true, bernEVar_false]
  have h1 : 1 - (μ₀ : ℝ) ≠ 0 := (sub_pos.mpr hμ₀1).ne'
  exact (by field_simp [hμ₀0.ne', h1]; ring :
    (μ₀ : ℝ) * ((ε : ℝ) / μ₀) + (1 - μ₀) * ((1 - (ε : ℝ)) / (1 - μ₀)) = 1).le

/-- Every e-variable for `bernNull μ₀` (`0 < μ₀ < 1`) is pointwise dominated by `bernEVar μ₀ ε`
for some `ε : unitInterval`. -/
theorem bern_eVariableFor_domination {μ₀ : unitInterval} (hμ₀0 : 0 < (μ₀ : ℝ))
    (hμ₀1 : (μ₀ : ℝ) < 1) {E : Bool → ℝ} (hE : IsEVariableFor (bernNull μ₀) E) :
    ∃ ε : unitInterval, ∀ b : Bool, E b ≤ bernEVar μ₀ ε b := by
  have hint := (hE.isEVariable (mem_bernNull_iff.mpr rfl)).integral_le_one
  rw [toMeasure_bernProbMeas, integral_bernoulliMeasure] at hint
  simp only [smul_eq_mul] at hint
  have h0_true : 0 ≤ (μ₀ : ℝ) * E true := mul_nonneg hμ₀0.le (hE.nonneg true)
  have h0_false : 0 ≤ (1 - (μ₀ : ℝ)) * E false :=
    mul_nonneg (sub_pos.mpr hμ₀1).le (hE.nonneg false)
  refine ⟨⟨(μ₀ : ℝ) * E true, h0_true, by linarith⟩, fun b ↦ ?_⟩
  cases b
  · simp only [bernEVar_false]; exact (le_div_iff₀ (sub_pos.mpr hμ₀1)).mpr (by linarith)
  · simp only [bernEVar_true]; rw [mul_div_cancel_left₀ _ hμ₀0.ne']

/-- Explicit `EReal` formula for `ePower (bernProbMeas μ) (bernEVar μ₀ ε)`. -/
theorem bern_ePower_eq (μ₀ ε μ : unitInterval) :
    ePower (bernProbMeas μ) (bernEVar μ₀ ε) =
      ((μ : ℝ) : EReal) * erealLog ((ε : ℝ) / μ₀) +
        ((1 - (μ : ℝ) : ℝ) : EReal) * erealLog ((1 - (ε : ℝ)) / (1 - μ₀)) := by
  rw [ePower_bernProbMeas, bernEVar_true, bernEVar_false]

private lemma binaryKL_coe_ereal_eq (p q : unitInterval) (hq0 : 0 < (q : ℝ))
    (hq1 : (q : ℝ) < 1) :
    (InformationTheory.binaryKL p q : EReal) =
      ((p : ℝ) : EReal) * erealLog ((p : ℝ) / q) +
        ((1 - (p : ℝ) : ℝ) : EReal) * erealLog ((1 - (p : ℝ)) / (1 - q)) := by
  have h1m_q : 0 < 1 - (q : ℝ) := sub_pos.mpr hq1
  rcases (unitInterval.nonneg p).eq_or_lt with hp0 | hp0
  · obtain rfl : p = 0 := Subtype.ext hp0.symm
    rw [InformationTheory.binaryKL_zero_left hq1, EReal.coe_ennreal_ofReal,
      max_eq_left (neg_nonneg.mpr (Real.log_nonpos h1m_q.le (by linarith))),
      Set.Icc.coe_zero, zero_div, erealLog_zero, EReal.coe_zero, zero_mul, zero_add, sub_zero,
      EReal.coe_one, one_mul, erealLog_of_pos (one_div_pos.mpr h1m_q), one_div, Real.log_inv]
  · rcases (unitInterval.le_one p).eq_or_lt with hp1 | hp1
    · obtain rfl : p = 1 := Subtype.ext hp1
      rw [InformationTheory.binaryKL_one_left hq0, EReal.coe_ennreal_ofReal,
        max_eq_left (neg_nonneg.mpr (Real.log_nonpos hq0.le (unitInterval.le_one q))),
        Set.Icc.coe_one, sub_self, zero_div, erealLog_zero, EReal.coe_zero, zero_mul, add_zero,
        EReal.coe_one, one_mul, erealLog_of_pos (one_div_pos.mpr hq0), one_div, Real.log_inv]
    · have h1m_p : 0 < 1 - (p : ℝ) := sub_pos.mpr hp1
      have hnn : 0 ≤ (p : ℝ) * Real.log ((p : ℝ) / q) +
          (1 - (p : ℝ)) * Real.log ((1 - (p : ℝ)) / (1 - q)) := by
        have h1 : (p : ℝ) * (-Real.log ((p : ℝ) / q)) ≤ (p : ℝ) * ((q : ℝ) / p - 1) := by
          rw [← Real.log_inv, inv_div]
          exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq0 hp0)) hp0.le
        have h2 : (1 - (p : ℝ)) * (-Real.log ((1 - (p : ℝ)) / (1 - q))) ≤
            (1 - (p : ℝ)) * ((1 - (q : ℝ)) / (1 - p) - 1) := by
          rw [← Real.log_inv, inv_div]
          exact mul_le_mul_of_nonneg_left
            (Real.log_le_sub_one_of_pos (div_pos h1m_q h1m_p)) h1m_p.le
        have ha : (p : ℝ) * ((q : ℝ) / p - 1) = (q : ℝ) - p := by field_simp [hp0.ne']
        have hb : (1 - (p : ℝ)) * ((1 - (q : ℝ)) / (1 - p) - 1) =
            (1 - (q : ℝ)) - (1 - p) := by field_simp [h1m_p.ne']
        linarith
      rw [InformationTheory.binaryKL_of_pos_of_lt_one p hq0 hq1, EReal.coe_ennreal_ofReal,
        max_eq_left hnn, erealLog_of_pos (div_pos hp0 hq0), erealLog_of_pos (div_pos h1m_p h1m_q)]
      norm_cast

/-- E-power of `bernEVar μ₀ μ` under `bernProbMeas μ` equals `(binaryKL μ μ₀ : EReal)`. -/
theorem bern_ePower_self_eq {μ₀ : unitInterval} (hμ₀0 : 0 < (μ₀ : ℝ)) (hμ₀1 : (μ₀ : ℝ) < 1)
    (μ : unitInterval) :
    ePower (bernProbMeas μ) (bernEVar μ₀ μ) = (InformationTheory.binaryKL μ μ₀ : EReal) := by
  rw [bern_ePower_eq, binaryKL_coe_ereal_eq μ μ₀ hμ₀0 hμ₀1]

private lemma bern_ePower_sub_binaryKL {μ₀ : unitInterval} (hμ₀0 : 0 < (μ₀ : ℝ))
    (hμ₀1 : (μ₀ : ℝ) < 1) (ε μ : unitInterval) :
    ePower (bernProbMeas μ) (bernEVar μ₀ ε) - (InformationTheory.binaryKL μ μ₀ : EReal) =
      -(InformationTheory.binaryKL μ ε : EReal) := by
  have h1m₀ : 0 < 1 - (μ₀ : ℝ) := sub_pos.mpr hμ₀1
  have hgro_fin : InformationTheory.binaryKL μ μ₀ ≠ ⊤ :=
    InformationTheory.binaryKL_ne_top_of_pos_of_lt_one μ hμ₀0 hμ₀1
  rcases (unitInterval.nonneg ε).eq_or_lt with hε0 | hε0
  · obtain rfl : ε = 0 := Subtype.ext hε0.symm
    rcases (unitInterval.nonneg μ).eq_or_lt with hμ0 | hμ0
    · obtain rfl : μ = 0 := Subtype.ext hμ0.symm
      rw [bern_ePower_self_eq hμ₀0 hμ₀1 0, InformationTheory.binaryKL_self,
        EReal.coe_ennreal_zero, neg_zero, EReal.sub_self
          (EReal.coe_ennreal_eq_top_iff.not.mpr hgro_fin) (EReal.coe_ennreal_ne_bot _)]
    · have hμ_ne : μ ≠ 0 := fun h ↦ by simp [h] at hμ0
      rw [bern_ePower_eq, Set.Icc.coe_zero, zero_div, erealLog_zero,
        EReal.coe_mul_bot_of_pos hμ0, EReal.bot_add, EReal.bot_sub,
        InformationTheory.binaryKL_zero_right μ, ite_eq_right_iff.mpr fun h ↦ (hμ_ne h).elim,
        EReal.coe_ennreal_top, EReal.neg_top]
  · rcases (unitInterval.le_one ε).eq_or_lt with hε1 | hε1
    · obtain rfl : ε = 1 := Subtype.ext hε1
      rcases (unitInterval.le_one μ).eq_or_lt with hμ1 | hμ1
      · obtain rfl : μ = 1 := Subtype.ext hμ1
        rw [bern_ePower_self_eq hμ₀0 hμ₀1 1, InformationTheory.binaryKL_self,
          EReal.coe_ennreal_zero, neg_zero, EReal.sub_self
            (EReal.coe_ennreal_eq_top_iff.not.mpr hgro_fin) (EReal.coe_ennreal_ne_bot _)]
      · have hμ_ne : μ ≠ 1 := fun h ↦ by simp [h] at hμ1
        rw [bern_ePower_eq, Set.Icc.coe_one, sub_self, zero_div, erealLog_zero,
          EReal.coe_mul_bot_of_pos (sub_pos.mpr hμ1), EReal.add_bot, EReal.bot_sub,
          InformationTheory.binaryKL_one_right μ, ite_eq_right_iff.mpr fun h ↦ (hμ_ne h).elim,
          EReal.coe_ennreal_top, EReal.neg_top]
    · have h1m_ε : 0 < 1 - (ε : ℝ) := sub_pos.mpr hε1
      rw [bern_ePower_eq, erealLog_of_pos (div_pos hε0 hμ₀0), erealLog_of_pos (div_pos h1m_ε h1m₀),
        binaryKL_coe_ereal_eq μ ε hε0 hε1, binaryKL_coe_ereal_eq μ μ₀ hμ₀0 hμ₀1]
      rcases (unitInterval.nonneg μ).eq_or_lt with hμ0 | hμ0
      · obtain rfl : μ = 0 := Subtype.ext hμ0.symm
        simp only [Set.Icc.coe_zero, EReal.coe_zero, zero_mul, zero_add, sub_zero, EReal.coe_one,
          one_mul, erealLog_of_pos (one_div_pos.mpr h1m₀), erealLog_of_pos (one_div_pos.mpr h1m_ε)]
        norm_cast
        rw [Real.log_div h1m_ε.ne' h1m₀.ne', Real.log_div one_ne_zero h1m₀.ne',
          Real.log_div one_ne_zero h1m_ε.ne', Real.log_one]; ring
      · rcases (unitInterval.le_one μ).eq_or_lt with hμ1 | hμ1
        · obtain rfl : μ = 1 := Subtype.ext hμ1
          simp only [Set.Icc.coe_one, sub_self, EReal.coe_zero, zero_mul, add_zero, EReal.coe_one,
            one_mul, erealLog_of_pos (one_div_pos.mpr hμ₀0), erealLog_of_pos (one_div_pos.mpr hε0)]
          norm_cast
          rw [Real.log_div hε0.ne' hμ₀0.ne', Real.log_div one_ne_zero hμ₀0.ne',
            Real.log_div one_ne_zero hε0.ne', Real.log_one]; ring
        · have h1m_μ : 0 < 1 - (μ : ℝ) := sub_pos.mpr hμ1
          rw [erealLog_of_pos (div_pos hμ0 hε0), erealLog_of_pos (div_pos h1m_μ h1m_ε),
            erealLog_of_pos (div_pos hμ0 hμ₀0), erealLog_of_pos (div_pos h1m_μ h1m₀)]
          norm_cast
          rw [Real.log_div hε0.ne' hμ₀0.ne', Real.log_div h1m_ε.ne' h1m₀.ne',
            Real.log_div hμ0.ne' hε0.ne', Real.log_div h1m_μ.ne' h1m_ε.ne',
            Real.log_div hμ0.ne' hμ₀0.ne', Real.log_div h1m_μ.ne' h1m₀.ne']
          ring

/-- Characterization of the simple-alternative GRO solution in the Bernoulli model (`0 < μ₀ < 1`):
`bernEVar μ₀ μ` is an `IsGROEVar (bernNull μ₀) (bernProbMeas μ)` e-variable, and
`gro (bernNull μ₀) (bernProbMeas μ) = (binaryKL μ μ₀ : EReal)`. -/
theorem bern_gro_eq {μ₀ : unitInterval} (hμ₀0 : 0 < (μ₀ : ℝ)) (hμ₀1 : (μ₀ : ℝ) < 1)
    (μ : unitInterval) :
    IsGROEVar (bernNull μ₀) (bernProbMeas μ) (bernEVar μ₀ μ) ∧
      gro (bernNull μ₀) (bernProbMeas μ) = (InformationTheory.binaryKL μ μ₀ : EReal) := by
  have hgro_is : IsGROEVar (bernNull μ₀) (bernProbMeas μ) (bernEVar μ₀ μ) := by
    refine isGROEVar_of_forall_le (bernEVar_isEVariableFor hμ₀0 hμ₀1 μ) fun E hE ↦ ?_
    obtain ⟨ε, hle⟩ := bern_eVariableFor_domination hμ₀0 hμ₀1 hE
    refine (ePower_mono (bernProbMeas μ) hle).trans ?_
    rw [bern_ePower_self_eq hμ₀0 hμ₀1 μ, ← EReal.sub_nonpos,
      bern_ePower_sub_binaryKL hμ₀0 hμ₀1 ε μ]
    exact EReal.neg_le_zero.mpr (EReal.coe_ennreal_nonneg _)
  exact ⟨hgro_is, hgro_is.2.symm.trans (bern_ePower_self_eq hμ₀0 hμ₀1 μ)⟩

/-- Relative e-power formula in the Bernoulli model (`0 < μ₀ < 1`):
`ePower (bernProbMeas μ) (bernEVar μ₀ ε) - gro (bernNull μ₀) (bernProbMeas μ)` equals
`-(binaryKL μ ε : EReal)`. -/
theorem bern_ePower_sub_gro {μ₀ : unitInterval} (hμ₀0 : 0 < (μ₀ : ℝ)) (hμ₀1 : (μ₀ : ℝ) < 1)
    (ε μ : unitInterval) :
    ePower (bernProbMeas μ) (bernEVar μ₀ ε) - gro (bernNull μ₀) (bernProbMeas μ) =
      -(InformationTheory.binaryKL μ ε : EReal) := by
  rw [(bern_gro_eq hμ₀0 hμ₀1 μ).2, bern_ePower_sub_binaryKL hμ₀0 hμ₀1 ε μ]

private lemma bern_eVariableFor_dichotomy {μ₀ : unitInterval} (hμ₀0 : 0 < (μ₀ : ℝ))
    (hμ₀1 : (μ₀ : ℝ) < 1) {E : Bool → ℝ} (hE : IsEVariableFor (bernNull μ₀) E) :
    E = 0 ∨ ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∃ ε : unitInterval,
      (∀ b, E b = s * bernEVar μ₀ ε b) ∧
      ∀ μ : unitInterval, ePower (bernProbMeas μ) E =
        (Real.log s : EReal) + ePower (bernProbMeas μ) (bernEVar μ₀ ε) := by
  have hint := (hE.isEVariable (mem_bernNull_iff.mpr rfl)).integral_le_one
  rw [toMeasure_bernProbMeas, integral_bernoulliMeasure] at hint
  simp only [smul_eq_mul] at hint
  let s : ℝ := (μ₀ : ℝ) * E true + (1 - (μ₀ : ℝ)) * E false
  have h1t : 0 ≤ (μ₀ : ℝ) * E true := mul_nonneg hμ₀0.le (hE.nonneg true)
  have h1f : 0 ≤ (1 - (μ₀ : ℝ)) * E false := mul_nonneg (sub_pos.mpr hμ₀1).le (hE.nonneg false)
  have hs0 : 0 ≤ s := add_nonneg h1t h1f
  rcases hs0.eq_or_lt with hs_zero | hs_pos
  · left
    have hEt : E true = 0 :=
      (mul_eq_zero.mp (by dsimp [s] at hs_zero; linarith)).resolve_left hμ₀0.ne'
    have hEf : E false = 0 :=
      (mul_eq_zero.mp (by dsimp [s] at hs_zero; linarith)).resolve_left (sub_pos.mpr hμ₀1).ne'
    exact funext fun b ↦ by cases b <;> assumption
  · right
    have hε_mem : (μ₀ : ℝ) * E true / s ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg h1t hs_pos.le, (div_le_one hs_pos).mpr (by dsimp [s]; linarith)⟩
    let ε : unitInterval := ⟨(μ₀ : ℝ) * E true / s, hε_mem⟩
    have hscale : ∀ b, E b = s * bernEVar μ₀ ε b := fun b ↦ by
      cases b
      · simp only [bernEVar_false, ε]
        have h1m : 1 - (μ₀ : ℝ) ≠ 0 := (sub_pos.mpr hμ₀1).ne'
        have hnum : 1 - (μ₀ : ℝ) * E true / s = (1 - (μ₀ : ℝ)) * E false / s := by
          field_simp [hs_pos.ne']; dsimp [s]; ring
        rw [hnum]; field_simp [hs_pos.ne', h1m]
      · simp only [bernEVar_true, ε]; field_simp [hs_pos.ne', hμ₀0.ne']
    refine ⟨s, hs_pos, hint, ε, hscale, fun μ ↦ ?_⟩
    rw [ePower_bernProbMeas, ePower_bernProbMeas]
    have ht : erealLog (E true) = (Real.log s : EReal) + erealLog (bernEVar μ₀ ε true) := by
      rw [hscale true, erealLog_mul hs_pos.le (bernEVar_nonneg μ₀ ε true), erealLog_of_pos hs_pos]
    have hf : erealLog (E false) = (Real.log s : EReal) + erealLog (bernEVar μ₀ ε false) := by
      rw [hscale false, erealLog_mul hs_pos.le (bernEVar_nonneg μ₀ ε false), erealLog_of_pos hs_pos]
    rw [ht, hf, bernEVar_true, bernEVar_false,
      EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr (unitInterval.nonneg μ))
        (EReal.coe_ne_top _),
      EReal.left_distrib_of_nonneg_of_ne_top
        (EReal.coe_nonneg.mpr (sub_nonneg.mpr (unitInterval.le_one μ))) (EReal.coe_ne_top _)]
    have hlog_sum : ((μ : ℝ) : EReal) * (Real.log s : EReal) +
        ((1 - (μ : ℝ) : ℝ) : EReal) * (Real.log s : EReal) = (Real.log s : EReal) := by
      norm_cast; ring
    calc
      (((μ : ℝ) : EReal) * (Real.log s : EReal) +
          ((μ : ℝ) : EReal) * erealLog ((ε : ℝ) / μ₀)) +
          (((1 - (μ : ℝ) : ℝ) : EReal) * (Real.log s : EReal) +
            ((1 - (μ : ℝ) : ℝ) : EReal) * erealLog ((1 - (ε : ℝ)) / (1 - μ₀)))
          = (((μ : ℝ) : EReal) * (Real.log s : EReal) +
              ((1 - (μ : ℝ) : ℝ) : EReal) * (Real.log s : EReal)) +
              (((μ : ℝ) : EReal) * erealLog ((ε : ℝ) / μ₀) +
                ((1 - (μ : ℝ) : ℝ) : EReal) * erealLog ((1 - (ε : ℝ)) / (1 - μ₀))) := by abel
      _ = (Real.log s : EReal) + (((μ : ℝ) : EReal) * erealLog ((ε : ℝ) / μ₀) +
            ((1 - (μ : ℝ) : ℝ) : EReal) * erealLog ((1 - (ε : ℝ)) / (1 - μ₀))) := by rw [hlog_sum]

private lemma ePower_bernProbMeas_zero_eq_bot (μ : unitInterval) :
    ePower (bernProbMeas μ) 0 = ⊥ := by
  rw [ePower_bernProbMeas]
  simp only [Pi.zero_apply, erealLog_zero]
  rcases (unitInterval.nonneg μ).eq_or_lt with hμ0 | hμ0
  · obtain rfl : μ = 0 := Subtype.ext hμ0.symm; simp
  · rw [EReal.coe_mul_bot_of_pos hμ0, EReal.bot_add]

private lemma coe_add_lt_of_neg {r : ℝ} (hr : r < 0) {a b : EReal} (hab : a ≤ b)
    (hb_top : b ≠ ⊤) (hb_bot : b ≠ ⊥) : (r : EReal) + a < b := by
  lift b to ℝ using ⟨hb_top, hb_bot⟩
  refine (add_le_add_right hab (r : EReal)).trans_lt ?_
  rw [← EReal.coe_add, EReal.coe_lt_coe_iff]; linarith

/-- Uniqueness of the GRO e-variable in the Bernoulli model (`0 < μ₀ < 1`). -/
theorem bern_isGROEVar_iff {μ₀ : unitInterval} (hμ₀0 : 0 < (μ₀ : ℝ)) (hμ₀1 : (μ₀ : ℝ) < 1)
    (μ : unitInterval) (E : Bool → ℝ) :
    IsGROEVar (bernNull μ₀) (bernProbMeas μ) E ↔ E = bernEVar μ₀ μ := by
  refine ⟨fun hE ↦ ?_, fun hEq ↦ hEq ▸ (bern_gro_eq hμ₀0 hμ₀1 μ).1⟩
  have hgro_val : ePower (bernProbMeas μ) E = (InformationTheory.binaryKL μ μ₀ : EReal) :=
    hE.2.trans (bern_gro_eq hμ₀0 hμ₀1 μ).2
  have hgro_fin : InformationTheory.binaryKL μ μ₀ ≠ ⊤ :=
    InformationTheory.binaryKL_ne_top_of_pos_of_lt_one μ hμ₀0 hμ₀1
  rcases bern_eVariableFor_dichotomy hμ₀0 hμ₀1 hE.1 with rfl | ⟨s, hs0, hs1, ε, hscale, heq⟩
  · rw [ePower_bernProbMeas_zero_eq_bot] at hgro_val
    exact (EReal.coe_ennreal_ne_bot _ hgro_val.symm).elim
  · rcases hs1.eq_or_lt with rfl | hs_lt
    · have hEeq : E = bernEVar μ₀ ε := funext fun b ↦ by rw [hscale b, one_mul]
      rw [hEeq] at hgro_val
      have hsub := congrArg (· - (InformationTheory.binaryKL μ μ₀ : EReal)) hgro_val
      rw [bern_ePower_sub_binaryKL hμ₀0 hμ₀1 ε μ,
        EReal.sub_self (EReal.coe_ennreal_eq_top_iff.not.mpr hgro_fin)
          (EReal.coe_ennreal_ne_bot _)] at hsub
      have hzero : (InformationTheory.binaryKL μ ε : EReal) = 0 := by
        simpa [EReal.neg_eq_zero_iff] using hsub
      rw [EReal.coe_ennreal_eq_zero, InformationTheory.binaryKL_eq_zero_iff] at hzero
      exact hzero ▸ hEeq
    · exfalso
      have hlt : ePower (bernProbMeas μ) E < (InformationTheory.binaryKL μ μ₀ : EReal) := by
        rw [heq μ]
        refine coe_add_lt_of_neg (Real.log_neg hs0 hs_lt) ?_
          (EReal.coe_ennreal_eq_top_iff.not.mpr hgro_fin) (EReal.coe_ennreal_ne_bot _)
        exact (bern_gro_eq hμ₀0 hμ₀1 μ).2 ▸ ePower_le_gro (bernEVar_isEVariableFor hμ₀0 hμ₀1 ε)
      exact hlt.ne hgro_val

/-- Shifting a set of `EReal` values by a finite real constant commutes with `sInf`. -/
theorem sInf_coe_add_eq {r : ℝ} (T : Set EReal) :
    sInf ((fun x ↦ (r : EReal) + x) '' T) = (r : EReal) + sInf T := by
  refine le_antisymm ?_ (le_sInf fun _ ⟨x, hx, h⟩ ↦ h ▸ add_le_add_right (sInf_le hx) _)
  have h1 : (-r : EReal) + sInf ((fun x ↦ (r : EReal) + x) '' T) ≤ sInf T := by
    refine le_sInf fun x hx ↦ ?_
    calc
      (-r : EReal) + sInf ((fun x ↦ (r : EReal) + x) '' T)
          ≤ (-r : EReal) + ((r : EReal) + x) :=
        add_le_add_right (sInf_le (s := (fun x ↦ (r : EReal) + x) '' T) ⟨x, hx, rfl⟩) _
      _ = ((-r : EReal) + (r : EReal)) + x := (add_assoc _ _ _).symm
      _ = x := by rw [← EReal.coe_neg, ← EReal.coe_add, neg_add_cancel, EReal.coe_zero, zero_add]
  calc
    sInf ((fun x ↦ (r : EReal) + x) '' T)
        = (r : EReal) + ((-r : EReal) + sInf ((fun x ↦ (r : EReal) + x) '' T)) := by
      rw [← add_assoc, ← EReal.coe_neg, ← EReal.coe_add, add_neg_cancel, EReal.coe_zero, zero_add]
    _ ≤ (r : EReal) + sInf T := add_le_add_right h1 _

private lemma bern_grow_of_worst_lt_zero {μ₀ : unitInterval} (hμ₀0 : 0 < (μ₀ : ℝ))
    (hμ₀1 : (μ₀ : ℝ) < 1) {QSet : Set (ProbabilityMeasure Bool)}
    (hQ1 : bernProbMeas 1 ∈ QSet)
    (hQ_bern : ∀ Q ∈ QSet, ∃ μ : unitInterval, Q = bernProbMeas μ)
    (hworst : ∀ ε : unitInterval, ε ≠ μ₀ →
      sInf { s : EReal | ∃ Q ∈ QSet, s = ePower Q (bernEVar μ₀ ε) } < 0) :
    grow (bernNull μ₀) QSet = 0 ∧
      bernEVar μ₀ μ₀ = 1 ∧
      IsGROWEVar (bernNull μ₀) QSet 1 ∧
      ∀ E : Bool → ℝ, IsGROWEVar (bernNull μ₀) QSet E ↔ E = 1 := by
  have hle0 : ∀ E : Bool → ℝ, IsEVariableFor (bernNull μ₀) E →
      sInf { s : EReal | ∃ Q ∈ QSet, s = ePower Q E } ≤ 0 := fun E hE ↦ by
    obtain ⟨ε, hle⟩ := bern_eVariableFor_domination hμ₀0 hμ₀1 hE
    by_cases hε : ε = μ₀
    · subst hε; rw [bernEVar_self hμ₀0 hμ₀1] at hle
      exact (sInf_le (s := { s : EReal | ∃ Q ∈ QSet, s = ePower Q E })
        ⟨bernProbMeas 1, hQ1, rfl⟩).trans
        ((ePower_mono (bernProbMeas 1) hle).trans_eq (ePower_one _))
    · have hinf_le : sInf { s : EReal | ∃ Q ∈ QSet, s = ePower Q E } ≤
          sInf { s : EReal | ∃ Q ∈ QSet, s = ePower Q (bernEVar μ₀ ε) } := by
        refine le_sInf ?_
        rintro _ ⟨Q, hQ, rfl⟩
        exact (sInf_le (s := { s : EReal | ∃ Q ∈ QSet, s = ePower Q E }) ⟨Q, hQ, rfl⟩).trans
          (ePower_mono Q hle)
      exact hinf_le.trans (hworst ε hε).le
  have hgrow0 : grow (bernNull μ₀) QSet = 0 :=
    le_antisymm (sSup_le fun _ ⟨E, hE, hr⟩ ↦ hr ▸ hle0 E hE) (grow_nonneg ⟨bernProbMeas 1, hQ1⟩)
  have h1_is : IsGROWEVar (bernNull μ₀) QSet 1 :=
    isGROWEVar_of_forall_le (isEVariableFor_one _) fun E' hE' ↦
      (hle0 E' hE').trans (le_sInf fun _ ⟨Q, _, hs⟩ ↦ hs ▸ (ePower_one Q).ge)
  have huniq : ∀ E : Bool → ℝ, IsGROWEVar (bernNull μ₀) QSet E ↔ E = 1 := by
    refine fun E ↦ ⟨fun hE ↦ ?_, fun hEq ↦ hEq ▸ h1_is⟩
    have hinf_eq : sInf { s : EReal | ∃ Q ∈ QSet, s = ePower Q E } = 0 := hE.2.trans hgrow0
    rcases bern_eVariableFor_dichotomy hμ₀0 hμ₀1 hE.1 with rfl | ⟨s, hs0, hs1, ε, hscale, heq⟩
    · exfalso
      have hmem := sInf_le (s := { s : EReal | ∃ Q ∈ QSet, s = ePower Q 0 })
        ⟨bernProbMeas 1, hQ1, rfl⟩
      rw [ePower_bernProbMeas_zero_eq_bot, hinf_eq] at hmem
      exact (EReal.bot_lt_coe 0).not_ge hmem
    · rcases hs1.eq_or_lt with rfl | hs_lt
      · have hEeq : E = bernEVar μ₀ ε := funext fun b ↦ by rw [hscale b, one_mul]
        by_cases hε : ε = μ₀
        · subst hε; rw [hEeq, bernEVar_self hμ₀0 hμ₀1]
        · exfalso; have hlt := hworst ε hε; rw [← hEeq, hinf_eq] at hlt; exact lt_irrefl _ hlt
      · exfalso
        have heq_set : { s : EReal | ∃ Q ∈ QSet, s = ePower Q E } =
            (fun x ↦ (Real.log s : EReal) + x) ''
              { x : EReal | ∃ Q ∈ QSet, x = ePower Q (bernEVar μ₀ ε) } := by
          ext y
          simp only [Set.mem_ofPred_eq, Set.mem_image]
          refine ⟨fun ⟨Q, hQ, hy⟩ ↦ ?_, fun ⟨x, ⟨Q, hQ, hx⟩, hy⟩ ↦ ?_⟩
          · obtain ⟨μ, rfl⟩ := hQ_bern Q hQ
            exact ⟨ePower (bernProbMeas μ) (bernEVar μ₀ ε), ⟨bernProbMeas μ, hQ, rfl⟩,
              by rw [hy, heq μ]⟩
          · obtain ⟨μ, rfl⟩ := hQ_bern Q hQ
            exact ⟨bernProbMeas μ, hQ, by rw [← hy, hx, heq μ]⟩
        rw [heq_set, sInf_coe_add_eq] at hinf_eq
        have hlt := coe_add_lt_of_neg (Real.log_neg hs0 hs_lt)
          (hle0 (bernEVar μ₀ ε) (bernEVar_isEVariableFor hμ₀0 hμ₀1 ε))
          (EReal.coe_ne_top 0) (EReal.coe_ne_bot 0)
        rw [hinf_eq] at hlt
        exact lt_irrefl _ hlt
  exact ⟨hgrow0, bernEVar_self hμ₀0 hμ₀1, h1_is, huniq⟩

/-- GROW solution for the one-sided Bernoulli testing problem (`0 < μ₀ < 1`):
`grow (bernNull μ₀) (bernOneSidedAlt μ₀) = 0`, uniquely achieved by `1 = bernEVar μ₀ μ₀`. -/
theorem bern_grow_oneSided {μ₀ : unitInterval} (hμ₀0 : 0 < (μ₀ : ℝ)) (hμ₀1 : (μ₀ : ℝ) < 1) :
    grow (bernNull μ₀) (bernOneSidedAlt μ₀) = 0 ∧
      bernEVar μ₀ μ₀ = 1 ∧
      IsGROWEVar (bernNull μ₀) (bernOneSidedAlt μ₀) 1 ∧
      ∀ E : Bool → ℝ, IsGROWEVar (bernNull μ₀) (bernOneSidedAlt μ₀) E ↔ E = 1 := by
  refine bern_grow_of_worst_lt_zero hμ₀0 hμ₀1 ⟨1, hμ₀1, rfl⟩
    (fun _ ⟨μ, _, h⟩ ↦ ⟨μ, h⟩) fun ε hε ↦ ?_
  have hmid : ((μ₀ : ℝ) + 1) / 2 ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hmid_gt : (μ₀ : ℝ) < ((μ₀ : ℝ) + 1) / 2 := by linarith
  have hmid_lt : ((μ₀ : ℝ) + 1) / 2 < 1 := by linarith
  rcases (unitInterval.nonneg ε).eq_or_lt with hε0 | hε0
  · obtain rfl : ε = 0 := Subtype.ext hε0.symm
    refine (sInf_le (s := { s : EReal | ∃ Q ∈ bernOneSidedAlt μ₀, s = ePower Q (bernEVar μ₀ 0) })
      ⟨bernProbMeas ⟨_, hmid⟩, ⟨⟨_, hmid⟩, hmid_gt, rfl⟩, rfl⟩).trans_lt ?_
    rw [bern_ePower_eq, Set.Icc.coe_zero, zero_div, erealLog_zero,
      EReal.coe_mul_bot_of_pos (hμ₀0.trans hmid_gt), EReal.bot_add]
    exact EReal.bot_lt_coe 0
  · rcases (unitInterval.le_one ε).eq_or_lt with hε1 | hε1
    · obtain rfl : ε = 1 := Subtype.ext hε1
      refine (sInf_le (s := { s : EReal | ∃ Q ∈ bernOneSidedAlt μ₀, s = ePower Q (bernEVar μ₀ 1) })
        ⟨bernProbMeas ⟨_, hmid⟩, ⟨⟨_, hmid⟩, hmid_gt, rfl⟩, rfl⟩).trans_lt ?_
      rw [bern_ePower_eq, Set.Icc.coe_one, sub_self, zero_div, erealLog_zero,
        EReal.coe_mul_bot_of_pos (sub_pos.mpr hmid_lt), EReal.add_bot]
      exact EReal.bot_lt_coe 0
    · have h1m₀ : 0 < 1 - (μ₀ : ℝ) := sub_pos.mpr hμ₀1
      have h1m_ε : 0 < 1 - (ε : ℝ) := sub_pos.mpr hε1
      set a : ℝ := Real.log ((ε : ℝ) / μ₀)
      set b : ℝ := Real.log ((1 - (ε : ℝ)) / (1 - μ₀))
      set k : ℝ := (μ₀ : ℝ) * a + (1 - μ₀) * b
      have hk_neg : k < 0 := by
        have hkl_pos : 0 < InformationTheory.binaryKL μ₀ ε :=
          pos_iff_ne_zero.mpr (mt InformationTheory.binaryKL_eq_zero_iff.mp hε.symm)
        have hkl_fin : InformationTheory.binaryKL μ₀ ε ≠ ⊤ :=
          InformationTheory.binaryKL_ne_top_of_pos_of_lt_one μ₀ hε0 hε1
        have hpow : ePower (bernProbMeas μ₀) (bernEVar μ₀ ε) = (k : EReal) := by
          rw [bern_ePower_eq, erealLog_of_pos (div_pos hε0 hμ₀0),
            erealLog_of_pos (div_pos h1m_ε h1m₀)]
          norm_cast
        have hsub : (k : EReal) = -(InformationTheory.binaryKL μ₀ ε : EReal) := by
          rw [← hpow, ← bern_ePower_sub_gro hμ₀0 hμ₀1 ε μ₀, (bern_gro_eq hμ₀0 hμ₀1 μ₀).2,
            InformationTheory.binaryKL_self, EReal.coe_ennreal_zero, sub_zero]
        rw [← EReal.coe_ennreal_toReal hkl_fin, ← EReal.coe_neg, EReal.coe_eq_coe_iff] at hsub
        linarith [ENNReal.toReal_pos hkl_pos.ne' hkl_fin]
      let t : ℝ := min ((1 - (μ₀ : ℝ)) / 2) ((-k) / (2 * (|a - b| + 1)))
      have ht_pos : 0 < t := lt_min (by linarith) (div_pos (neg_pos.mpr hk_neg) (by positivity))
      have ht_le1 : t ≤ (1 - (μ₀ : ℝ)) / 2 := min_le_left _ _
      have hμ_mem : (μ₀ : ℝ) + t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      refine (sInf_le (s := { s : EReal | ∃ Q ∈ bernOneSidedAlt μ₀, s = ePower Q (bernEVar μ₀ ε) })
        ⟨bernProbMeas ⟨_, hμ_mem⟩, ⟨⟨_, hμ_mem⟩, by dsimp; linarith, rfl⟩, rfl⟩).trans_lt ?_
      rw [bern_ePower_eq, erealLog_of_pos (div_pos hε0 hμ₀0),
        erealLog_of_pos (div_pos h1m_ε h1m₀), ← EReal.coe_mul, ← EReal.coe_mul,
        ← EReal.coe_add, ← EReal.coe_zero, EReal.coe_lt_coe_iff]
      have hden : 0 < |a - b| + 1 := by positivity
      have hbd : t * |a - b| ≤ (-k) / 2 := by
        calc
          t * |a - b| ≤ (-k) / (2 * (|a - b| + 1)) * |a - b| :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (abs_nonneg _)
          _ = (-k) / 2 * (|a - b| / (|a - b| + 1)) := by field_simp [hden.ne']
          _ ≤ (-k) / 2 * 1 := mul_le_mul_of_nonneg_left ((div_le_one hden).mpr (by linarith))
            (by linarith)
          _ = (-k) / 2 := mul_one _
      have hle_abs : t * (a - b) ≤ t * |a - b| :=
        mul_le_mul_of_nonneg_left (le_abs_self _) ht_pos.le
      have halg : ((μ₀ : ℝ) + t) * a + (1 - ((μ₀ : ℝ) + t)) * b = k + t * (a - b) := by
        dsimp [k]; ring
      dsimp only; linarith

/-- GROW solution for the agnostic Bernoulli testing problem (`0 < μ₀ < 1`):
`grow (bernNull μ₀) (bernAgnosticAlt μ₀) = 0`, uniquely achieved by `1 = bernEVar μ₀ μ₀`. -/
theorem bern_grow_agnostic {μ₀ : unitInterval} (hμ₀0 : 0 < (μ₀ : ℝ)) (hμ₀1 : (μ₀ : ℝ) < 1) :
    grow (bernNull μ₀) (bernAgnosticAlt μ₀) = 0 ∧
      bernEVar μ₀ μ₀ = 1 ∧
      IsGROWEVar (bernNull μ₀) (bernAgnosticAlt μ₀) 1 ∧
      ∀ E : Bool → ℝ, IsGROWEVar (bernNull μ₀) (bernAgnosticAlt μ₀) E ↔ E = 1 := by
  have h0_ne : (0 : unitInterval) ≠ μ₀ := fun h ↦ hμ₀0.ne' (congrArg Subtype.val h).symm
  have h1_ne : (1 : unitInterval) ≠ μ₀ := fun h ↦ hμ₀1.ne (congrArg Subtype.val h).symm
  refine bern_grow_of_worst_lt_zero hμ₀0 hμ₀1 ⟨1, h1_ne, rfl⟩
    (fun _ ⟨μ, _, h⟩ ↦ ⟨μ, h⟩) fun ε hε ↦ ?_
  have hval_ne : (ε : ℝ) ≠ (μ₀ : ℝ) := fun h ↦ hε (Subtype.ext h)
  rcases hval_ne.lt_or_gt with hlt | hgt
  · refine (sInf_le (s := { s : EReal | ∃ Q ∈ bernAgnosticAlt μ₀, s = ePower Q (bernEVar μ₀ ε) })
      ⟨bernProbMeas 1, ⟨1, h1_ne, rfl⟩, rfl⟩).trans_lt ?_
    rw [bern_ePower_eq, Set.Icc.coe_one, EReal.coe_one, one_mul, sub_self, EReal.coe_zero,
      zero_mul, add_zero]
    rcases (unitInterval.nonneg ε).eq_or_lt with hε0 | hε0
    · rw [← hε0, zero_div, erealLog_zero]; exact EReal.bot_lt_coe 0
    · rw [erealLog_of_pos (div_pos hε0 hμ₀0), ← EReal.coe_zero, EReal.coe_lt_coe_iff]
      exact Real.log_neg (div_pos hε0 hμ₀0) ((div_lt_one hμ₀0).mpr hlt)
  · refine (sInf_le (s := { s : EReal | ∃ Q ∈ bernAgnosticAlt μ₀, s = ePower Q (bernEVar μ₀ ε) })
      ⟨bernProbMeas 0, ⟨0, h0_ne, rfl⟩, rfl⟩).trans_lt ?_
    rw [bern_ePower_eq, Set.Icc.coe_zero, EReal.coe_zero, zero_mul, zero_add, sub_zero,
      EReal.coe_one, one_mul]
    rcases (unitInterval.le_one ε).eq_or_lt with hε1 | hε1
    · rw [hε1, sub_self, zero_div, erealLog_zero]; exact EReal.bot_lt_coe 0
    · have h1m₀ : 0 < 1 - (μ₀ : ℝ) := sub_pos.mpr hμ₀1
      have h1m_ε : 0 < 1 - (ε : ℝ) := sub_pos.mpr hε1
      rw [erealLog_of_pos (div_pos h1m_ε h1m₀), ← EReal.coe_zero, EReal.coe_lt_coe_iff]
      exact Real.log_neg (div_pos h1m_ε h1m₀) ((div_lt_one h1m₀).mpr (by linarith))


end Papers.arxiv_2601_11347
