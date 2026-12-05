module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sebastian Arnold and Eugenio Clerico, "Optimal e-values for testing the mean of a bounded random
variable against a composite alternative", arXiv:2601.11347, https://arxiv.org/abs/2601.11347.
Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2601_11347/README.md. -/

public import Papers.arxiv_2601_11347.Preliminaries

/-!
# Admissible Coin-Betting E-Variable Class (arXiv:2601.11347)

Formalizes Section 2 (`\label{sec:(RE)GRO(W)}`, `\label{eq:def_coin_betting_e-value}`,
`\label{eq:alphaminmax}`) and Appendix B (Proposition 1
`\label{prop:coin_betting_is_an_optimal_class}`
and Corollary 1 `\label{cor:onesided}`) from Sebastian Arnold and Eugenio Clerico, *"Optimal
e-values
for testing the mean of a bounded random variable against a composite alternative"*
(`arXiv:2601.11347` v2), on genuine Borel probability measures over the compact interval $[a, b]$.

## Main declarations

- **Allowable betting intervals and coin-betting e-variables**:
  `alphaMin`, `alphaMax`, `betInterval`, `posBetInterval`, `negBetInterval`, `coinBetEVar`,
  `alphaMin_neg`, `alphaMax_pos`, `alphaMin_lt_alphaMax`, `zero_mem_betInterval`,
  `posBetInterval_subset_betInterval`, `negBetInterval_subset_betInterval`, `coinBetEVar_zero`,
  `coinBetEVar_at_mean`, `coinBetEVar_left`, `coinBetEVar_right`, `measurable_coinBetEVar`,
  `continuous_coinBetEVar`, `coinBetEVar_nonneg`, `coinBetEVar_pos_of_Ioo_alpha`,
  `coinBetEVar_pos_of_Ioo_x`, `coinBetEVar_le_of_mem_betInterval`, `integral_coinBetEVar_eq`,
  `coinBetEVar_isEVariableFor_pointMean`, `coinBetEVar_isEVariableFor_leMean`,
  `coinBetEVar_isEVariableFor_geMean`.
- **Optimality and admissibility of the coin-betting class**:
  `prop_coin_betting_optimal_class`, `cor_onesided`, `cor_onesided_ge`,
  `exists_uniformBound_of_isEVariableFor_pointMean`.

## Source correspondence

`arXiv.tex` (`arXiv:2601.11347` v2):
- **Section 2 (`\label{sec:(RE)GRO(W)}`, `\label{eq:def_coin_betting_e-value}`,
  `\label{eq:alphaminmax}`)**:
  `alphaMin`, `alphaMax`, `betInterval`, `coinBetEVar`, `coinBetEVar_isEVariableFor_pointMean`.
- **Appendix B, Proposition 1 (`\label{prop:coin_betting_is_an_optimal_class}`)**:
  `prop_coin_betting_optimal_class`, `exists_uniformBound_of_isEVariableFor_pointMean`.
- **Appendix B, Corollary 1 (`\label{cor:onesided}`)**:
  `posBetInterval`, `negBetInterval`, `coinBetEVar_isEVariableFor_leMean`,
  `coinBetEVar_isEVariableFor_geMean`, `cor_onesided`, `cor_onesided_ge`.
-/

@[expose] public section

namespace Papers.arxiv_2601_11347

open Filter MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

/-! ### Allowable betting intervals -/

section BettingIntervals

/-- Left endpoint `α_min = (μ₀ - b)⁻¹` of the allowable coin-betting interval for testing mean
`μ₀` with right endpoint `b`. -/
noncomputable def alphaMin (b μ₀ : ℝ) : ℝ :=
  (μ₀ - b)⁻¹

/-- Definitional expansion of `alphaMin`. -/
lemma alphaMin_def (b μ₀ : ℝ) : alphaMin b μ₀ = (μ₀ - b)⁻¹ :=
  rfl

/-- Right endpoint `α_max = (μ₀ - a)⁻¹` of the allowable coin-betting interval for testing mean
`μ₀` with left endpoint `a`. -/
noncomputable def alphaMax (a μ₀ : ℝ) : ℝ :=
  (μ₀ - a)⁻¹

/-- Definitional expansion of `alphaMax`. -/
lemma alphaMax_def (a μ₀ : ℝ) : alphaMax a μ₀ = (μ₀ - a)⁻¹ :=
  rfl

/-- Allowable betting-parameter interval `I_{μ₀} = [alphaMin b μ₀, alphaMax a μ₀]`. -/
noncomputable def betInterval (a b μ₀ : ℝ) : Set ℝ :=
  Set.Icc (alphaMin b μ₀) (alphaMax a μ₀)

/-- Definitional expansion of `betInterval`. -/
lemma betInterval_def (a b μ₀ : ℝ) :
    betInterval a b μ₀ = Set.Icc (alphaMin b μ₀) (alphaMax a μ₀) :=
  rfl

/-- Membership characterization for `betInterval`. -/
@[simp, grind =]
lemma mem_betInterval_iff {a b μ₀ α : ℝ} :
    α ∈ betInterval a b μ₀ ↔ alphaMin b μ₀ ≤ α ∧ α ≤ alphaMax a μ₀ :=
  Iff.rfl

/-- Nonnegative allowable betting-parameter interval `[0, alphaMax a μ₀]` for upper-bounded
one-sided mean testing. -/
noncomputable def posBetInterval (a μ₀ : ℝ) : Set ℝ :=
  Set.Icc 0 (alphaMax a μ₀)

/-- Definitional expansion of `posBetInterval`. -/
lemma posBetInterval_def (a μ₀ : ℝ) :
    posBetInterval a μ₀ = Set.Icc 0 (alphaMax a μ₀) :=
  rfl

/-- Membership characterization for `posBetInterval`. -/
@[simp, grind =]
lemma mem_posBetInterval_iff {a μ₀ α : ℝ} :
    α ∈ posBetInterval a μ₀ ↔ 0 ≤ α ∧ α ≤ alphaMax a μ₀ :=
  Iff.rfl

/-- Nonpositive allowable betting-parameter interval `[alphaMin b μ₀, 0]` for lower-bounded
one-sided mean testing. -/
noncomputable def negBetInterval (b μ₀ : ℝ) : Set ℝ :=
  Set.Icc (alphaMin b μ₀) 0

/-- Definitional expansion of `negBetInterval`. -/
lemma negBetInterval_def (b μ₀ : ℝ) :
    negBetInterval b μ₀ = Set.Icc (alphaMin b μ₀) 0 :=
  rfl

/-- Membership characterization for `negBetInterval`. -/
@[simp, grind =]
lemma mem_negBetInterval_iff {b μ₀ α : ℝ} :
    α ∈ negBetInterval b μ₀ ↔ alphaMin b μ₀ ≤ α ∧ α ≤ 0 :=
  Iff.rfl

/-- For `μ₀ < b`, the lower betting bound `alphaMin b μ₀` is strictly negative. -/
theorem alphaMin_neg {b μ₀ : ℝ} (hμ₀ : μ₀ < b) : alphaMin b μ₀ < 0 := by
  rw [alphaMin_def]
  exact inv_lt_zero.mpr (sub_neg.mpr hμ₀)

/-- For `a < μ₀`, the upper betting bound `alphaMax a μ₀` is strictly positive. -/
theorem alphaMax_pos {a μ₀ : ℝ} (hμ₀ : a < μ₀) : 0 < alphaMax a μ₀ := by
  rw [alphaMax_def]
  exact inv_pos.mpr (sub_pos.mpr hμ₀)

/-- For `μ₀ ∈ (a, b)`, `alphaMin b μ₀ < alphaMax a μ₀`. -/
theorem alphaMin_lt_alphaMax {a b μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) :
    alphaMin b μ₀ < alphaMax a μ₀ :=
  (alphaMin_neg hμ₀.2).trans (alphaMax_pos hμ₀.1)

/-- For `μ₀ ∈ (a, b)`, `0` belongs to `betInterval a b μ₀`. -/
theorem zero_mem_betInterval {a b μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) :
    0 ∈ betInterval a b μ₀ :=
  ⟨(alphaMin_neg hμ₀.2).le, (alphaMax_pos hμ₀.1).le⟩

/-- For `μ₀ ∈ (a, b)`, `alphaMin b μ₀` belongs to `betInterval a b μ₀`. -/
theorem alphaMin_mem_betInterval {a b μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) :
    alphaMin b μ₀ ∈ betInterval a b μ₀ :=
  ⟨le_rfl, (alphaMin_lt_alphaMax hμ₀).le⟩

/-- For `μ₀ ∈ (a, b)`, `alphaMax a μ₀` belongs to `betInterval a b μ₀`. -/
theorem alphaMax_mem_betInterval {a b μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) :
    alphaMax a μ₀ ∈ betInterval a b μ₀ :=
  ⟨(alphaMin_lt_alphaMax hμ₀).le, le_rfl⟩

/-- For `a < μ₀`, `0` belongs to `posBetInterval a μ₀`. -/
theorem zero_mem_posBetInterval {a μ₀ : ℝ} (hμ₀ : a < μ₀) :
    0 ∈ posBetInterval a μ₀ :=
  ⟨le_rfl, (alphaMax_pos hμ₀).le⟩

/-- For `μ₀ < b`, `0` belongs to `negBetInterval b μ₀`. -/
theorem zero_mem_negBetInterval {b μ₀ : ℝ} (hμ₀ : μ₀ < b) :
    0 ∈ negBetInterval b μ₀ :=
  ⟨(alphaMin_neg hμ₀).le, le_rfl⟩

/-- For `μ₀ < b`, `posBetInterval a μ₀ ⊆ betInterval a b μ₀`. -/
theorem posBetInterval_subset_betInterval {a b μ₀ : ℝ} (hμ₀ : μ₀ < b) :
    posBetInterval a μ₀ ⊆ betInterval a b μ₀ :=
  Set.Icc_subset_Icc_left (alphaMin_neg hμ₀).le

/-- For `a < μ₀`, `negBetInterval b μ₀ ⊆ betInterval a b μ₀`. -/
theorem negBetInterval_subset_betInterval {a b μ₀ : ℝ} (hμ₀ : a < μ₀) :
    negBetInterval b μ₀ ⊆ betInterval a b μ₀ :=
  Set.Icc_subset_Icc_right (alphaMax_pos hμ₀).le

end BettingIntervals

/-! ### Coin-betting e-variables and validity -/

section CoinBetEVar

/-- Coin-betting e-variable `E_α(x) = 1 + α * (x - μ₀)` on `[a, b]`. -/
noncomputable def coinBetEVar {a b : ℝ} (μ₀ α : ℝ) (x : Set.Icc a b) : ℝ :=
  1 + α * ((x : ℝ) - μ₀)

/-- Definitional expansion of `coinBetEVar`. -/
lemma coinBetEVar_def {a b : ℝ} (μ₀ α : ℝ) (x : Set.Icc a b) :
    coinBetEVar μ₀ α x = 1 + α * ((x : ℝ) - μ₀) :=
  rfl

/-- Betting parameter `0` gives the constant e-variable `1`. -/
@[simp, grind =]
lemma coinBetEVar_zero {a b : ℝ} (μ₀ : ℝ) (x : Set.Icc a b) :
    coinBetEVar μ₀ 0 x = 1 := by
  simp [coinBetEVar_def]

/-- Evaluating `coinBetEVar μ₀ α` at the mean `μ₀` gives `1`. -/
@[simp, grind =]
lemma coinBetEVar_at_mean {a b : ℝ} (μ₀ α : ℝ) (hμ₀ : μ₀ ∈ Set.Icc a b) :
    coinBetEVar μ₀ α ⟨μ₀, hμ₀⟩ = 1 := by
  simp [coinBetEVar_def]

/-- Evaluating `coinBetEVar μ₀ α` at the left endpoint `a`. -/
@[simp, grind =]
lemma coinBetEVar_left {a b : ℝ} (μ₀ α : ℝ) (ha : a ∈ Set.Icc a b) :
    coinBetEVar μ₀ α ⟨a, ha⟩ = 1 + α * (a - μ₀) :=
  rfl

/-- Evaluating `coinBetEVar μ₀ α` at the right endpoint `b`. -/
@[simp, grind =]
lemma coinBetEVar_right {a b : ℝ} (μ₀ α : ℝ) (hb : b ∈ Set.Icc a b) :
    coinBetEVar μ₀ α ⟨b, hb⟩ = 1 + α * (b - μ₀) :=
  rfl

/-- At `α = alphaMax a μ₀`, the coin-betting e-variable vanishes at the left endpoint `a`. -/
theorem coinBetEVar_alphaMax_left {a b μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) :
    coinBetEVar μ₀ (alphaMax a μ₀)
        ⟨a, left_mem_Icc.mpr (hμ₀.1.trans hμ₀.2).le⟩ = 0 := by
  rw [coinBetEVar_left, alphaMax_def]
  have hne : μ₀ - a ≠ 0 := (sub_pos.mpr hμ₀.1).ne'
  rw [show a - μ₀ = -(μ₀ - a) by ring, mul_neg, inv_mul_cancel₀ hne, add_neg_cancel]

/-- At `α = alphaMin b μ₀`, the coin-betting e-variable vanishes at the right endpoint `b`. -/
theorem coinBetEVar_alphaMin_right {a b μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) :
    coinBetEVar μ₀ (alphaMin b μ₀)
        ⟨b, right_mem_Icc.mpr (hμ₀.1.trans hμ₀.2).le⟩ = 0 := by
  rw [coinBetEVar_right, alphaMin_def]
  have hne : μ₀ - b ≠ 0 := (sub_neg.mpr hμ₀.2).ne
  rw [show b - μ₀ = -(μ₀ - b) by ring, mul_neg, inv_mul_cancel₀ hne, add_neg_cancel]

/-- Continuity of `coinBetEVar μ₀ α` on `Set.Icc a b`. -/
@[fun_prop]
theorem continuous_coinBetEVar {a b : ℝ} (μ₀ α : ℝ) :
    Continuous (coinBetEVar (a := a) (b := b) μ₀ α) := by
  have hsub : Continuous (fun x : Set.Icc a b ↦ (x : ℝ) - μ₀) :=
    continuous_subtype_val.sub continuous_const
  have hmul : Continuous (fun x : Set.Icc a b ↦ α * ((x : ℝ) - μ₀)) :=
    continuous_const.mul hsub
  have hadd : Continuous (fun x : Set.Icc a b ↦ 1 + α * ((x : ℝ) - μ₀)) :=
    continuous_const.add hmul
  exact hadd

/-- Borel measurability of `coinBetEVar μ₀ α` on `Set.Icc a b`. -/
@[fun_prop]
theorem measurable_coinBetEVar {a b : ℝ} (μ₀ α : ℝ) :
    Measurable (coinBetEVar (a := a) (b := b) μ₀ α) :=
  (continuous_coinBetEVar μ₀ α).measurable

/-- Every `coinBetEVar μ₀ α` is integrable under any Borel probability measure on `[a, b]`. -/
theorem integrable_coinBetEVar {a b : ℝ} (P : ProbabilityMeasure (Set.Icc a b)) (μ₀ α : ℝ) :
    Integrable (coinBetEVar μ₀ α) (P : Measure (Set.Icc a b)) := by
  have hsub : Integrable (fun x : Set.Icc a b ↦ (x : ℝ) - μ₀) (P : Measure (Set.Icc a b)) :=
    (integrable_coe_Icc P).sub (integrable_const μ₀)
  have hmul : Integrable (fun x : Set.Icc a b ↦ α * ((x : ℝ) - μ₀))
      (P : Measure (Set.Icc a b)) :=
    hsub.const_mul α
  have hadd : Integrable (fun x : Set.Icc a b ↦ 1 + α * ((x : ℝ) - μ₀))
      (P : Measure (Set.Icc a b)) :=
    (integrable_const 1).add hmul
  exact hadd

/-- For `μ₀ ∈ (a, b)` and `α ∈ betInterval a b μ₀`, `coinBetEVar μ₀ α` is everywhere
nonnegative on `[a, b]`. -/
theorem coinBetEVar_nonneg {a b μ₀ α : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hα : α ∈ betInterval a b μ₀) (x : Set.Icc a b) :
    0 ≤ coinBetEVar μ₀ α x := by
  rw [coinBetEVar_def]
  rcases le_total 0 α with hα0 | hα0
  · have hle : α * (a - μ₀) ≤ α * ((x : ℝ) - μ₀) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right x.2.1 μ₀) hα0
    have h1 : α * (μ₀ - a) ≤ alphaMax a μ₀ * (μ₀ - a) :=
      mul_le_mul_of_nonneg_right (mem_betInterval_iff.mp hα).2 (sub_pos.mpr hμ₀.1).le
    rw [alphaMax_def, inv_mul_cancel₀ (sub_pos.mpr hμ₀.1).ne'] at h1
    linarith
  · have hle : α * (b - μ₀) ≤ α * ((x : ℝ) - μ₀) :=
      mul_le_mul_of_nonpos_left (sub_le_sub_right x.2.2 μ₀) hα0
    have h1 : alphaMin b μ₀ * (b - μ₀) ≤ α * (b - μ₀) :=
      mul_le_mul_of_nonneg_right (mem_betInterval_iff.mp hα).1 (sub_pos.mpr hμ₀.2).le
    rw [alphaMin_def, show b - μ₀ = -(μ₀ - b) by ring, mul_neg,
      inv_mul_cancel₀ (sub_neg.mpr hμ₀.2).ne] at h1
    linarith

/-- If `μ₀ ∈ (a, b)` and `α` lies in the open interval `(alphaMin b μ₀, alphaMax a μ₀)`,
then `coinBetEVar μ₀ α` is strictly positive everywhere on `[a, b]`. -/
theorem coinBetEVar_pos_of_Ioo_alpha {a b μ₀ α : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hα : α ∈ Set.Ioo (alphaMin b μ₀) (alphaMax a μ₀)) (x : Set.Icc a b) :
    0 < coinBetEVar μ₀ α x := by
  rw [coinBetEVar_def]
  rcases le_total 0 α with hα0 | hα0
  · have hle : α * (a - μ₀) ≤ α * ((x : ℝ) - μ₀) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right x.2.1 μ₀) hα0
    have h1 : α * (μ₀ - a) < alphaMax a μ₀ * (μ₀ - a) :=
      mul_lt_mul_of_pos_right hα.2 (sub_pos.mpr hμ₀.1)
    rw [alphaMax_def, inv_mul_cancel₀ (sub_pos.mpr hμ₀.1).ne'] at h1
    linarith
  · have hle : α * (b - μ₀) ≤ α * ((x : ℝ) - μ₀) :=
      mul_le_mul_of_nonpos_left (sub_le_sub_right x.2.2 μ₀) hα0
    have h1 : alphaMin b μ₀ * (b - μ₀) < α * (b - μ₀) :=
      mul_lt_mul_of_pos_right hα.1 (sub_pos.mpr hμ₀.2)
    rw [alphaMin_def, show b - μ₀ = -(μ₀ - b) by ring, mul_neg,
      inv_mul_cancel₀ (sub_neg.mpr hμ₀.2).ne] at h1
    linarith

/-- If `μ₀ ∈ (a, b)`, `α ∈ betInterval a b μ₀`, and `x ∈ (a, b)`, then
`coinBetEVar μ₀ α x` is strictly positive. -/
theorem coinBetEVar_pos_of_Ioo_x {a b μ₀ α : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hα : α ∈ betInterval a b μ₀) {x : Set.Icc a b} (hx : (x : ℝ) ∈ Set.Ioo a b) :
    0 < coinBetEVar μ₀ α x := by
  rw [coinBetEVar_def]
  rcases lt_trichotomy α 0 with hα_neg | rfl | hα_pos
  · have hlt : α * (b - μ₀) < α * ((x : ℝ) - μ₀) :=
      mul_lt_mul_of_neg_left (sub_lt_sub_right hx.2 μ₀) hα_neg
    have h1 : alphaMin b μ₀ * (b - μ₀) ≤ α * (b - μ₀) :=
      mul_le_mul_of_nonneg_right (mem_betInterval_iff.mp hα).1 (sub_pos.mpr hμ₀.2).le
    rw [alphaMin_def, show b - μ₀ = -(μ₀ - b) by ring, mul_neg,
      inv_mul_cancel₀ (sub_neg.mpr hμ₀.2).ne] at h1
    linarith
  · simp
  · have hlt : α * (a - μ₀) < α * ((x : ℝ) - μ₀) :=
      mul_lt_mul_of_pos_left (sub_lt_sub_right hx.1 μ₀) hα_pos
    have h1 : α * (μ₀ - a) ≤ alphaMax a μ₀ * (μ₀ - a) :=
      mul_le_mul_of_nonneg_right (mem_betInterval_iff.mp hα).2 (sub_pos.mpr hμ₀.1).le
    rw [alphaMax_def, inv_mul_cancel₀ (sub_pos.mpr hμ₀.1).ne'] at h1
    linarith

/-- Uniform upper bound on `coinBetEVar μ₀ α x` over all `α ∈ betInterval a b μ₀` and
`x : Set.Icc a b`. -/
theorem coinBetEVar_le_of_mem_betInterval {a b μ₀ α : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hα : α ∈ betInterval a b μ₀) (x : Set.Icc a b) :
    coinBetEVar μ₀ α x ≤
      max (1 + alphaMax a μ₀ * (b - μ₀)) (1 + alphaMin b μ₀ * (a - μ₀)) := by
  rw [coinBetEVar_def]
  rcases le_total 0 ((x : ℝ) - μ₀) with hdx | hdx
  · have h1 : α * ((x : ℝ) - μ₀) ≤ alphaMax a μ₀ * ((x : ℝ) - μ₀) :=
      mul_le_mul_of_nonneg_right (mem_betInterval_iff.mp hα).2 hdx
    have h2 : alphaMax a μ₀ * ((x : ℝ) - μ₀) ≤ alphaMax a μ₀ * (b - μ₀) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_right x.2.2 μ₀) (alphaMax_pos hμ₀.1).le
    exact le_max_of_le_left (by linarith)
  · have h1 : α * ((x : ℝ) - μ₀) ≤ alphaMin b μ₀ * ((x : ℝ) - μ₀) :=
      mul_le_mul_of_nonpos_right (mem_betInterval_iff.mp hα).1 hdx
    have h2 : alphaMin b μ₀ * ((x : ℝ) - μ₀) ≤ alphaMin b μ₀ * (a - μ₀) :=
      mul_le_mul_of_nonpos_left (sub_le_sub_right x.2.1 μ₀) (alphaMin_neg hμ₀.2).le
    exact le_max_of_le_right (by linarith)

/-- Exact expectation of `coinBetEVar μ₀ α` under any Borel probability measure on `[a, b]`. -/
@[grind =]
theorem integral_coinBetEVar_eq {a b : ℝ} (P : ProbabilityMeasure (Set.Icc a b)) (μ₀ α : ℝ) :
    ∫ x : Set.Icc a b, coinBetEVar μ₀ α x ∂(P : Measure (Set.Icc a b)) =
      1 + α * (probMean P - μ₀) := by
  have hsub : Integrable (fun x : Set.Icc a b ↦ (x : ℝ) - μ₀) (P : Measure (Set.Icc a b)) :=
    (integrable_coe_Icc P).sub (integrable_const μ₀)
  have hmul : Integrable (fun x : Set.Icc a b ↦ α * ((x : ℝ) - μ₀))
      (P : Measure (Set.Icc a b)) :=
    hsub.const_mul α
  simp_rw [coinBetEVar_def]
  rw [integral_add (integrable_const 1) hmul,
    integral_const_mul, integral_sub (integrable_coe_Icc P) (integrable_const μ₀),
    integral_const, integral_const, smul_eq_mul, smul_eq_mul, probReal_univ, one_mul, one_mul,
    ← probMean_def]

/-- Every `coinBetEVar μ₀ α` with `α ∈ betInterval a b μ₀` is an e-variable for
`pointMeanHyp a b μ₀`. -/
theorem coinBetEVar_isEVariableFor_pointMean {a b μ₀ α : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hα : α ∈ betInterval a b μ₀) :
    IsEVariableFor (pointMeanHyp a b μ₀) (coinBetEVar μ₀ α) := by
  refine ⟨measurable_coinBetEVar μ₀ α, coinBetEVar_nonneg hμ₀ hα, fun P hP ↦ ?_⟩
  refine ⟨integrable_coinBetEVar P μ₀ α, Eventually.of_forall (coinBetEVar_nonneg hμ₀ hα), ?_⟩
  rw [integral_coinBetEVar_eq, mem_pointMeanHyp_iff.mp hP, sub_self, mul_zero, add_zero]

/-- Every `coinBetEVar μ₀ α` with `α ∈ posBetInterval a μ₀` is an e-variable for
`leMeanHyp a b μ₀`. -/
theorem coinBetEVar_isEVariableFor_leMean {a b μ₀ α : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hα : α ∈ posBetInterval a μ₀) :
    IsEVariableFor (leMeanHyp a b μ₀) (coinBetEVar μ₀ α) := by
  have hbet : α ∈ betInterval a b μ₀ := posBetInterval_subset_betInterval hμ₀.2 hα
  refine ⟨measurable_coinBetEVar μ₀ α, coinBetEVar_nonneg hμ₀ hbet, fun P hP ↦ ?_⟩
  refine ⟨integrable_coinBetEVar P μ₀ α, Eventually.of_forall (coinBetEVar_nonneg hμ₀ hbet), ?_⟩
  rw [integral_coinBetEVar_eq]
  have hmul : α * (probMean P - μ₀) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mem_posBetInterval_iff.mp hα).1
      (sub_nonpos.mpr (mem_leMeanHyp_iff.mp hP))
  linarith

/-- Every `coinBetEVar μ₀ α` with `α ∈ negBetInterval b μ₀` is an e-variable for
`geMeanHyp a b μ₀`. -/
theorem coinBetEVar_isEVariableFor_geMean {a b μ₀ α : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    (hα : α ∈ negBetInterval b μ₀) :
    IsEVariableFor (geMeanHyp a b μ₀) (coinBetEVar μ₀ α) := by
  have hbet : α ∈ betInterval a b μ₀ := negBetInterval_subset_betInterval hμ₀.1 hα
  refine ⟨measurable_coinBetEVar μ₀ α, coinBetEVar_nonneg hμ₀ hbet, fun P hP ↦ ?_⟩
  refine ⟨integrable_coinBetEVar P μ₀ α, Eventually.of_forall (coinBetEVar_nonneg hμ₀ hbet), ?_⟩
  rw [integral_coinBetEVar_eq]
  have hmul : α * (probMean P - μ₀) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mem_negBetInterval_iff.mp hα).2
      (sub_nonneg.mpr (mem_geMeanHyp_iff.mp hP))
  linarith

end CoinBetEVar

/-! ### Admissibility and optimality of the coin-betting class -/

section Optimality

/-- **Optimality of the coin-betting e-class for point-mean testing**: for `μ₀ ∈ (a, b)`, every
e-variable `E` for `pointMeanHyp a b μ₀` is pointwise dominated on `[a, b]` by `coinBetEVar μ₀ α`
for some `α ∈ betInterval a b μ₀`. -/
theorem prop_coin_betting_optimal_class {a b μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    {E : Set.Icc a b → ℝ} (hE : IsEVariableFor (pointMeanHyp a b μ₀) E) :
    ∃ α ∈ betInterval a b μ₀, ∀ x : Set.Icc a b, E x ≤ coinBetEVar μ₀ α x := by
  have hab : a ≤ b := (hμ₀.1.trans hμ₀.2).le
  let x₀ : Set.Icc a b := ⟨a, left_mem_Icc.mpr hab⟩
  let y₀ : Set.Icc a b := ⟨b, right_mem_Icc.mpr hab⟩
  have two_point_slope_le : ∀ (x y : Set.Icc a b), (x : ℝ) < μ₀ → μ₀ < (y : ℝ) →
      (E y - 1) / ((y : ℝ) - μ₀) ≤ (1 - E x) / (μ₀ - (x : ℝ)) := by
    intro x y hx hy
    have hden : 0 < (y : ℝ) - (x : ℝ) := sub_pos.mpr (hx.trans hy)
    let w : ℝ := ((y : ℝ) - μ₀) / ((y : ℝ) - (x : ℝ))
    have hw : w ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(div_pos (sub_pos.mpr hy) hden).le, (div_lt_one hden).mpr (by linarith) |>.le⟩
    have hP : twoPointIcc w hw x y ∈ pointMeanHyp a b μ₀ := by
      rw [mem_pointMeanHyp_iff, probMean_twoPointIcc]
      dsimp only [w]
      field_simp [hden.ne']
      ring
    have hle := hE.integral_le_one hP
    rw [integral_twoPointIcc hw] at hle
    have hmul := mul_le_mul_of_nonneg_right hle hden.le
    dsimp only [w] at hmul
    field_simp [hden.ne'] at hmul
    rw [div_le_div_iff₀ (sub_pos.mpr hy) (sub_pos.mpr hx)]
    linarith
  let slope : Set.Icc a b → ℝ := fun y ↦ (E y - 1) / ((y : ℝ) - μ₀)
  let S : Set ℝ := slope '' {y : Set.Icc a b | μ₀ < (y : ℝ)}
  have hS_ne : S.Nonempty := ⟨slope y₀, y₀, hμ₀.2, rfl⟩
  have hS_le_max : ∀ r ∈ S, r ≤ alphaMax a μ₀ := by
    rintro r ⟨y, hy, rfl⟩
    have h1 : slope y ≤ (1 - E x₀) / (μ₀ - a) := two_point_slope_le x₀ y hμ₀.1 hy
    have h2 : (1 - E x₀) / (μ₀ - a) ≤ (μ₀ - a)⁻¹ := by
      rw [← one_div]
      exact div_le_div_of_nonneg_right (by linarith [hE.nonneg x₀]) (sub_pos.mpr hμ₀.1).le
    exact h1.trans (h2.trans_eq (alphaMax_def a μ₀).symm)
  have hS_bdd : BddAbove S := ⟨alphaMax a μ₀, hS_le_max⟩
  refine ⟨sSup S, ⟨?_, csSup_le hS_ne hS_le_max⟩, fun x ↦ ?_⟩
  · have hmin_le : alphaMin b μ₀ ≤ slope y₀ := by
      rw [alphaMin_def, ← neg_sub b μ₀, inv_neg, ← one_div, ← neg_div]
      exact (div_le_div_of_nonneg_right (by linarith [hE.nonneg y₀])
        (sub_pos.mpr hμ₀.2).le).trans_eq rfl
    exact hmin_le.trans (le_csSup hS_bdd ⟨y₀, hμ₀.2, rfl⟩)
  · rw [coinBetEVar_def]
    rcases lt_trichotomy (x : ℝ) μ₀ with hx | hx | hx
    · have hle : sSup S ≤ (1 - E x) / (μ₀ - (x : ℝ)) :=
        csSup_le hS_ne fun r ⟨y, hy, hr⟩ ↦ hr ▸ two_point_slope_le x y hx hy
      have hmul := mul_le_mul_of_nonneg_right hle (sub_pos.mpr hx).le
      rw [div_mul_cancel₀ _ (sub_pos.mpr hx).ne'] at hmul
      linarith
    · have hP : diracIcc x ∈ pointMeanHyp a b μ₀ := by
        rw [mem_pointMeanHyp_iff, probMean_diracIcc, hx]
      have hle := hE.integral_le_one hP
      rw [integral_diracIcc] at hle
      rw [hx, sub_self, mul_zero, add_zero]
      exact hle
    · have hle : slope x ≤ sSup S := le_csSup hS_bdd ⟨x, hx, rfl⟩
      have hmul := mul_le_mul_of_nonneg_right hle (sub_pos.mpr hx).le
      dsimp only [slope] at hmul
      rw [div_mul_cancel₀ _ (sub_pos.mpr hx).ne'] at hmul
      linarith

/-- **One-sided coin-betting optimality (upper-bounded mean null)**: for `μ₀ ∈ (a, b)`, every
e-variable `E` for `leMeanHyp a b μ₀` is pointwise dominated on `[a, b]` by `coinBetEVar μ₀ α`
for some `α ∈ posBetInterval a μ₀`. -/
theorem cor_onesided {a b μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) {E : Set.Icc a b → ℝ}
    (hE : IsEVariableFor (leMeanHyp a b μ₀) E) :
    ∃ α ∈ posBetInterval a μ₀, ∀ x : Set.Icc a b, E x ≤ coinBetEVar μ₀ α x := by
  obtain ⟨α, hα, hdom⟩ := prop_coin_betting_optimal_class hμ₀
    (isEVariableFor_anti (pointMeanHyp_subset_leMeanHyp a b μ₀) hE)
  rcases le_total 0 α with hα0 | hα0
  · exact ⟨α, ⟨hα0, (mem_betInterval_iff.mp hα).2⟩, hdom⟩
  · refine ⟨0, zero_mem_posBetInterval hμ₀.1, fun x ↦ ?_⟩
    rw [coinBetEVar_zero]
    rcases le_total (x : ℝ) μ₀ with hx | hx
    · have hP : diracIcc x ∈ leMeanHyp a b μ₀ := by
        rw [mem_leMeanHyp_iff, probMean_diracIcc]
        exact hx
      have hle := hE.integral_le_one hP
      rwa [integral_diracIcc] at hle
    · have hle := hdom x
      rw [coinBetEVar_def] at hle
      have hmul : α * ((x : ℝ) - μ₀) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hα0 (sub_nonneg.mpr hx)
      linarith

/-- **One-sided coin-betting optimality (lower-bounded mean null)**: for `μ₀ ∈ (a, b)`, every
e-variable `E` for `geMeanHyp a b μ₀` is pointwise dominated on `[a, b]` by `coinBetEVar μ₀ α`
for some `α ∈ negBetInterval b μ₀`. -/
theorem cor_onesided_ge {a b μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) {E : Set.Icc a b → ℝ}
    (hE : IsEVariableFor (geMeanHyp a b μ₀) E) :
    ∃ α ∈ negBetInterval b μ₀, ∀ x : Set.Icc a b, E x ≤ coinBetEVar μ₀ α x := by
  obtain ⟨α, hα, hdom⟩ := prop_coin_betting_optimal_class hμ₀
    (isEVariableFor_anti (pointMeanHyp_subset_geMeanHyp a b μ₀) hE)
  rcases le_total α 0 with hα0 | hα0
  · exact ⟨α, ⟨(mem_betInterval_iff.mp hα).1, hα0⟩, hdom⟩
  · refine ⟨0, zero_mem_negBetInterval hμ₀.2, fun x ↦ ?_⟩
    rw [coinBetEVar_zero]
    rcases le_total μ₀ (x : ℝ) with hx | hx
    · have hP : diracIcc x ∈ geMeanHyp a b μ₀ := by
        rw [mem_geMeanHyp_iff, probMean_diracIcc]
        exact hx
      have hle := hE.integral_le_one hP
      rwa [integral_diracIcc] at hle
    · have hle := hdom x
      rw [coinBetEVar_def] at hle
      have hmul : α * ((x : ℝ) - μ₀) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hα0 (sub_nonpos.mpr hx)
      linarith

/-- Explicit uniform upper bound valid for every e-variable in `pointMeanHyp a b μ₀`. -/
theorem isEVariableFor_pointMean_le {a b μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b)
    {E : Set.Icc a b → ℝ} (hE : IsEVariableFor (pointMeanHyp a b μ₀) E) (x : Set.Icc a b) :
    E x ≤ max (1 + alphaMax a μ₀ * (b - μ₀)) (1 + alphaMin b μ₀ * (a - μ₀)) := by
  obtain ⟨α, hα, hdom⟩ := prop_coin_betting_optimal_class hμ₀ hE
  exact (hdom x).trans (coinBetEVar_le_of_mem_betInterval hμ₀ hα x)

/-- Every e-variable for `pointMeanHyp a b μ₀` is bounded by a single uniform constant depending
only on `a`, `b`, and `μ₀`. -/
theorem exists_uniformBound_of_isEVariableFor_pointMean {a b μ₀ : ℝ} (hμ₀ : μ₀ ∈ Set.Ioo a b) :
    ∃ C : ℝ, ∀ E : Set.Icc a b → ℝ,
      IsEVariableFor (pointMeanHyp a b μ₀) E → ∀ x : Set.Icc a b, E x ≤ C :=
  ⟨max (1 + alphaMax a μ₀ * (b - μ₀)) (1 + alphaMin b μ₀ * (a - μ₀)),
    fun _ hE x ↦ isEVariableFor_pointMean_le hμ₀ hE x⟩

end Optimality


end Papers.arxiv_2601_11347
