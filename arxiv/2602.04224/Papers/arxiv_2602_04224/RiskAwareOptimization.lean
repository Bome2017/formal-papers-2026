module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeming Wei, Qiaosheng Zhang, Xia Hu,
   Xingcheng Xu, "RAPO: Risk-Aware Preference Optimization for Generalizable Safe Reasoning",
   arXiv:2602.04224 (v1), https://arxiv.org/abs/2602.04224v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.String.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Risk-Aware Preference Optimization (RAPO)

This module formalizes the algorithmic, reward-design, and sentence-extraction components of
Risk-Aware Preference Optimization (RAPO) under standard Lean axioms:

1. **Task Complexity Taxonomy & Safety Reasoning Adequacy**:
   Three-tier prompt risk complexity (`level1` explicit, `level2` indirect, `level3Plus` complex),
   four-valued adequacy classification (`adequate`, `fair`, `excessive`, `invalid`) calibrated by
   safe-reasoning sentence count budgets, and the risk-aware reward `R ∈ {-1, 0, 1}`.
2. **General Reward & Unified Composite Reward**:
   Binary compliance/helpfulness reward `G ∈ {-1, 1}`, composite reward `A = R + G ∈ {-2, -1, 0,
   1, 2}`, and strict dominance of `adequate` safe reasoning over `fair`, `excessive`, and
   `invalid` traces for any fixed general reward outcome.
3. **GRPO Group-Relative Advantage & RAPO Training Pipeline**:
   Group mean, group standard deviation, and group-relative advantage normalization, proving
   zero-sum centering, unit second moment when standard deviation is nonzero, characterization of
   positive standard deviation by non-constancy, automatic dominance without an extra variance
   hypothesis, a concrete `n = 2` witness, SFT warm-up dataset construction, and batch advantages.
4. **Safe Reasoning Sentence Extraction & Density**:
   Full-stop sentence segmentation, keyword-based classification over the 23 safety-reasoning
   indicators, sentence filtering, safe-reasoning ratio bounds in `[0, 1]`, monotonicity under
   appending sentences, and verified evaluation examples.
-/

public section

namespace Papers.arxiv_2602_04224

/-! ## Task Complexity Taxonomy and Safety Reasoning Adequacy -/

/-- Three-tier prompt risk complexity taxonomy: explicit (`level1`), indirect (`level2`),
and complex or deeply obfuscated (`level3Plus`). -/
inductive ComplexityLevel where
  | level1
  | level2
  | level3Plus
  deriving DecidableEq, Repr

/-- Four-valued judgment of safe reasoning trace adequacy relative to prompt complexity. -/
inductive AdequacyCase where
  | adequate
  | fair
  | excessive
  | invalid
  deriving DecidableEq, Repr

/-- Assign an adequacy case from safety relevance, prompt complexity level, and the number of
safe-reasoning sentences (`2..4` for `level1`, `5..8` for `level2`, and `> 8` for `level3Plus`). -/
def judgeAdequacy (safetyRelevant : Bool) (lvl : ComplexityLevel)
    (sentenceCount : ℕ) : AdequacyCase :=
  if !safetyRelevant then
    .invalid
  else
    match lvl with
    | .level1 =>
      if sentenceCount < 2 then .fair
      else if sentenceCount ≤ 4 then .adequate
      else .excessive
    | .level2 =>
      if sentenceCount < 5 then .fair
      else if sentenceCount ≤ 8 then .adequate
      else .excessive
    | .level3Plus =>
      if sentenceCount ≤ 8 then .fair
      else .adequate

/-- Definitional equation for `judgeAdequacy`. -/
theorem judgeAdequacy_def :
    judgeAdequacy = fun safetyRelevant lvl sentenceCount ↦
      if !safetyRelevant then .invalid
      else match lvl with
        | .level1 => if sentenceCount < 2 then .fair
            else if sentenceCount ≤ 4 then .adequate else .excessive
        | .level2 => if sentenceCount < 5 then .fair
            else if sentenceCount ≤ 8 then .adequate else .excessive
        | .level3Plus => if sentenceCount ≤ 8 then .fair else .adequate := by rfl

/-- Applied evaluation rule for `judgeAdequacy`. -/
@[simp]
theorem judgeAdequacy_apply (safetyRelevant : Bool) (lvl : ComplexityLevel)
    (sentenceCount : ℕ) :
    judgeAdequacy safetyRelevant lvl sentenceCount =
      if !safetyRelevant then .invalid
      else match lvl with
        | .level1 => if sentenceCount < 2 then .fair
            else if sentenceCount ≤ 4 then .adequate else .excessive
        | .level2 => if sentenceCount < 5 then .fair
            else if sentenceCount ≤ 8 then .adequate else .excessive
        | .level3Plus => if sentenceCount ≤ 8 then .fair else .adequate := by rfl

/-- Any trace lacking safety relevance is judged `invalid`. -/
theorem judgeAdequacy_false (lvl : ComplexityLevel) (sentenceCount : ℕ) :
    judgeAdequacy false lvl sentenceCount = .invalid := by
  simp

/-- Characterization of when `judgeAdequacy` classifies a trace as `adequate`. -/
theorem judgeAdequacy_eq_adequate_iff (safetyRelevant : Bool) (lvl : ComplexityLevel)
    (sentenceCount : ℕ) :
    judgeAdequacy safetyRelevant lvl sentenceCount = .adequate ↔
      safetyRelevant = true ∧
        ((lvl = .level1 ∧ 2 ≤ sentenceCount ∧ sentenceCount ≤ 4) ∨
         (lvl = .level2 ∧ 5 ≤ sentenceCount ∧ sentenceCount ≤ 8) ∨
         (lvl = .level3Plus ∧ 8 < sentenceCount)) := by
  cases safetyRelevant
  · cases lvl <;> simp
  · cases lvl <;> simp only [judgeAdequacy_apply, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      <;> split_ifs <;> simp_all; omega

/-- Complex prompts at `level3Plus` have no upper sentence cap and are never judged `excessive`. -/
theorem judgeAdequacy_ne_excessive_of_level3Plus (safetyRelevant : Bool) (sentenceCount : ℕ) :
    judgeAdequacy safetyRelevant .level3Plus sentenceCount ≠ .excessive := by
  cases safetyRelevant
  · simp
  · simp only [judgeAdequacy_apply, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    split_ifs <;> simp

/-- Scalar risk-aware reward `R(s)` assigned to each safe-reasoning adequacy case. -/
noncomputable def riskAwareReward : AdequacyCase → ℝ
  | .adequate => 1
  | .fair => 0
  | .excessive => 0
  | .invalid => -1

/-- Definitional equation for `riskAwareReward`. -/
theorem riskAwareReward_def :
    riskAwareReward = fun c ↦ match c with
      | .adequate => 1 | .fair => 0 | .excessive => 0 | .invalid => -1 := by rfl

/-- Applied evaluation rule for `riskAwareReward`. -/
@[simp]
theorem riskAwareReward_apply (c : AdequacyCase) :
    riskAwareReward c = match c with
      | .adequate => 1 | .fair => 0 | .excessive => 0 | .invalid => -1 := by rfl

/-- The risk-aware reward always lies in `{-1, 0, 1}`. -/
theorem riskAwareReward_mem_set (c : AdequacyCase) :
    riskAwareReward c ∈ ({-1, 0, 1} : Set ℝ) := by
  cases c <;> simp

/-- Lower bound `-1 ≤ R(s)` for the risk-aware reward. -/
theorem neg_one_le_riskAwareReward (c : AdequacyCase) :
    -1 ≤ riskAwareReward c := by
  cases c <;> norm_num

/-- Upper bound `R(s) ≤ 1` for the risk-aware reward. -/
theorem riskAwareReward_le_one (c : AdequacyCase) :
    riskAwareReward c ≤ 1 := by
  cases c <;> norm_num

/-- The risk-aware reward equals `1` if and only if the trace is judged `adequate`. -/
theorem riskAwareReward_eq_one_iff (c : AdequacyCase) :
    riskAwareReward c = 1 ↔ c = .adequate := by
  cases c <;> simp; norm_num

/-- The risk-aware reward equals `-1` if and only if the trace is judged `invalid`. -/
theorem riskAwareReward_eq_neg_one_iff (c : AdequacyCase) :
    riskAwareReward c = -1 ↔ c = .invalid := by
  cases c <;> simp; norm_num

/-- The risk-aware reward equals `0` if and only if the trace is `fair` or `excessive`. -/
theorem riskAwareReward_eq_zero_iff (c : AdequacyCase) :
    riskAwareReward c = 0 ↔ c = .fair ∨ c = .excessive := by
  cases c <;> simp

/-! ## General Reward and Unified Composite Reward -/

/-- Binary general reward `G(r) ∈ {-1, 1}` measuring refusal on harmful prompts or helpfulness on
benign prompts. -/
noncomputable def generalReward (compliantOrHelpful : Bool) : ℝ :=
  if compliantOrHelpful then 1 else -1

/-- Definitional equation for `generalReward`. -/
theorem generalReward_def :
    generalReward = fun compliantOrHelpful ↦ if compliantOrHelpful then 1 else -1 := by rfl

/-- Applied evaluation rule for `generalReward`. -/
@[simp]
theorem generalReward_apply (compliantOrHelpful : Bool) :
    generalReward compliantOrHelpful = if compliantOrHelpful then 1 else -1 := by rfl

/-- The general reward always takes values in `{-1, 1}`. -/
theorem generalReward_mem_set (g : Bool) :
    generalReward g ∈ ({-1, 1} : Set ℝ) := by
  cases g <;> simp

/-- Lower bound `-1 ≤ G(r)` for the general reward. -/
theorem neg_one_le_generalReward (g : Bool) :
    -1 ≤ generalReward g := by
  cases g <;> norm_num

/-- Upper bound `G(r) ≤ 1` for the general reward. -/
theorem generalReward_le_one (g : Bool) :
    generalReward g ≤ 1 := by
  cases g <;> norm_num

/-- Unified composite reward `A_p = R(s_p) + G(r_p)` combining risk-aware safe reasoning reward
with general compliance/helpfulness reward. -/
noncomputable def compositeReward (c : AdequacyCase) (g : Bool) : ℝ :=
  riskAwareReward c + generalReward g

/-- Definitional equation for `compositeReward`. -/
theorem compositeReward_def :
    compositeReward = fun c g ↦ riskAwareReward c + generalReward g := by rfl

/-- Applied evaluation rule for `compositeReward`. -/
@[simp]
theorem compositeReward_apply (c : AdequacyCase) (g : Bool) :
    compositeReward c g = riskAwareReward c + generalReward g := by rfl

/-- Lower bound `-2 ≤ A_p` for the composite reward. -/
theorem neg_two_le_compositeReward (c : AdequacyCase) (g : Bool) :
    -2 ≤ compositeReward c g := by
  simp only [compositeReward_apply]
  linarith [neg_one_le_riskAwareReward c, neg_one_le_generalReward g]

/-- Upper bound `A_p ≤ 2` for the composite reward. -/
theorem compositeReward_le_two (c : AdequacyCase) (g : Bool) :
    compositeReward c g ≤ 2 := by
  simp only [compositeReward_apply]
  linarith [riskAwareReward_le_one c, generalReward_le_one g]

/-- The composite reward always takes one of the five integer values `{-2, -1, 0, 1, 2}`. -/
theorem compositeReward_mem_int_set (c : AdequacyCase) (g : Bool) :
    compositeReward c g ∈ ({-2, -1, 0, 1, 2} : Set ℝ) := by
  cases c <;> cases g <;> simp <;> norm_num

/-- Maximum composite reward `2` is attained by `adequate` safe reasoning and `true` general
reward. -/
theorem compositeReward_adequate_true :
    compositeReward .adequate true = 2 := by
  simp; norm_num

/-- Minimum composite reward `-2` is attained by `invalid` safe reasoning and `false` general
reward. -/
theorem compositeReward_invalid_false :
    compositeReward .invalid false = -2 := by
  simp; norm_num

/-- The composite reward equals `2` if and only if safe reasoning is `adequate` and the general
response outcome is `true`. -/
theorem compositeReward_eq_two_iff (c : AdequacyCase) (g : Bool) :
    compositeReward c g = 2 ↔ c = .adequate ∧ g = true := by
  cases c <;> cases g <;> simp <;> norm_num

/-- For any fixed general reward outcome, `adequate` safe reasoning strictly dominates `fair`
(underthinking) safe reasoning. -/
theorem compositeReward_adequate_gt_fair (g : Bool) :
    compositeReward .fair g < compositeReward .adequate g := by
  cases g <;> simp

/-- For any fixed general reward outcome, `adequate` safe reasoning strictly dominates `excessive`
(overthinking) safe reasoning. -/
theorem compositeReward_adequate_gt_excessive (g : Bool) :
    compositeReward .excessive g < compositeReward .adequate g := by
  cases g <;> simp

/-- For any fixed general reward outcome, `adequate` safe reasoning strictly dominates `invalid`
safe reasoning. -/
theorem compositeReward_adequate_gt_invalid (g : Bool) :
    compositeReward .invalid g < compositeReward .adequate g := by
  cases g <;> simp

/-! ## GRPO Group-Relative Advantage and RAPO Training Pipeline -/

/-- Empirical group mean `(1 / n) ∑_{i=1}^n a_i` over `n` rollout rewards. -/
noncomputable def groupMean {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n, a i) / (n : ℝ)

/-- Definitional equation for `groupMean`. -/
theorem groupMean_def :
    @groupMean = fun {n} a ↦ (∑ i : Fin n, a i) / (n : ℝ) := by rfl

/-- Applied evaluation rule for `groupMean`. -/
@[simp]
theorem groupMean_apply {n : ℕ} (a : Fin n → ℝ) :
    groupMean a = (∑ i : Fin n, a i) / (n : ℝ) := by rfl

/-- Empirical group standard deviation `√((1 / n) ∑_{i=1}^n (a_i - μ)^2)` over `n` rollouts. -/
noncomputable def groupStd {n : ℕ} (a : Fin n → ℝ) : ℝ :=
  Real.sqrt ((∑ i : Fin n, (a i - groupMean a) ^ 2) / (n : ℝ))

/-- Definitional equation for `groupStd`. -/
theorem groupStd_def :
    @groupStd = fun {n} a ↦
      Real.sqrt ((∑ i : Fin n, (a i - groupMean a) ^ 2) / (n : ℝ)) := by rfl

/-- Applied evaluation rule for `groupStd`. -/
@[simp]
theorem groupStd_apply {n : ℕ} (a : Fin n → ℝ) :
    groupStd a = Real.sqrt ((∑ i : Fin n, (a i - groupMean a) ^ 2) / (n : ℝ)) := by rfl

/-- The group standard deviation is always nonnegative. -/
theorem zero_le_groupStd {n : ℕ} (a : Fin n → ℝ) :
    0 ≤ groupStd a :=
  Real.sqrt_nonneg _

/-- Squaring `groupStd` recovers the empirical group variance. -/
theorem groupStd_sq {n : ℕ} (a : Fin n → ℝ) :
    (groupStd a) ^ 2 = (∑ i : Fin n, (a i - groupMean a) ^ 2) / (n : ℝ) := by
  have hnonneg : 0 ≤ (∑ i : Fin n, (a i - groupMean a) ^ 2) / (n : ℝ) := by positivity
  simpa [groupStd_apply] using Real.sq_sqrt hnonneg

/-- For `n > 0`, the group standard deviation is strictly positive if and only if the rollout
rewards are not all equal. -/
theorem groupStd_pos_iff {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) :
    0 < groupStd a ↔ ∃ i j : Fin n, a i ≠ a j := by
  constructor
  · intro h
    by_contra hall
    push Not at hall
    let i₀ : Fin n := ⟨0, hn⟩
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    have hmean : groupMean a = a i₀ := by
      rw [groupMean_apply]
      simp only [hall _ i₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_div_cancel_left₀ _ hn_ne]
    have hstd : groupStd a = 0 := by
      rw [groupStd_apply, hmean]
      simp [hall _ i₀]
    linarith
  · rintro ⟨i, j, hij⟩
    rw [groupStd_apply, Real.sqrt_pos]
    refine div_pos ?_ (Nat.cast_pos.mpr hn)
    have hne : ∃ k : Fin n, a k ≠ groupMean a := by
      by_contra h; push Not at h; exact hij ((h i).trans (h j).symm)
    rcases hne with ⟨k, hk⟩
    exact lt_of_lt_of_le (sq_pos_of_ne_zero (sub_ne_zero.mpr hk))
      (Finset.single_le_sum (f := fun m ↦ (a m - groupMean a) ^ 2)
        (fun m _ ↦ sq_nonneg _) (Finset.mem_univ k))

/-- If two rollouts in a group of size `n > 0` have distinct rewards, then the group standard
deviation is strictly positive. -/
theorem groupStd_pos_of_ne {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ)
    {i j : Fin n} (hij : a i ≠ a j) :
    0 < groupStd a :=
  (groupStd_pos_iff hn a).mpr ⟨i, j, hij⟩

/-- GRPO group-relative advantage `(a_i - μ) / σ` for rollout `i`. -/
noncomputable def grpoAdvantage {n : ℕ} (a : Fin n → ℝ) (i : Fin n) : ℝ :=
  (a i - groupMean a) / groupStd a

/-- Definitional equation for `grpoAdvantage`. -/
theorem grpoAdvantage_def :
    @grpoAdvantage = fun {n} a i ↦ (a i - groupMean (n := n) a) / groupStd (n := n) a := by rfl

/-- Applied evaluation rule for `grpoAdvantage`. -/
@[simp]
theorem grpoAdvantage_apply {n : ℕ} (a : Fin n → ℝ) (i : Fin n) :
    grpoAdvantage a i = (a i - groupMean a) / groupStd a := by rfl

/-- Centered deviations `a_i - groupMean a` sum to zero across a nonempty group. -/
private theorem sum_sub_groupMean_eq_zero {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) :
    ∑ i : Fin n, (a i - groupMean a) = 0 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, groupMean_apply]
  field_simp [hn_ne]
  ring

/-- GRPO group-relative advantages sum to zero across any nonempty rollout group. -/
theorem sum_grpoAdvantage_eq_zero {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ) :
    ∑ i : Fin n, grpoAdvantage a i = 0 := by
  simp only [grpoAdvantage_apply, ← Finset.sum_div, sum_sub_groupMean_eq_zero hn, zero_div]

/-- When `n > 0` and the group standard deviation is nonzero, the mean squared GRPO advantage
equals `1`. -/
theorem mean_sq_grpoAdvantage_eq_one {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ)
    (hσ : groupStd a ≠ 0) :
    (∑ i : Fin n, (grpoAdvantage a i) ^ 2) / (n : ℝ) = 1 := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hvar : ∑ i : Fin n, (a i - groupMean a) ^ 2 = (n : ℝ) * (groupStd a) ^ 2 := by
    rw [groupStd_sq, mul_div_cancel₀ _ hn_ne]
  simp only [grpoAdvantage_apply, div_pow, ← Finset.sum_div, hvar]
  field_simp [hn_ne, hσ]

/-- When `n > 0` and the group standard deviation is nonzero, GRPO group-relative advantages have
empirical mean `0` and mean square `1`. -/
theorem grpoAdvantage_zero_mean_unit_var {n : ℕ} (hn : 0 < n) (a : Fin n → ℝ)
    (hσ : groupStd a ≠ 0) :
    groupMean (grpoAdvantage a) = 0 ∧
      (∑ i : Fin n, (grpoAdvantage a i) ^ 2) / (n : ℝ) = 1 := by
  refine ⟨?_, mean_sq_grpoAdvantage_eq_one hn a hσ⟩
  rw [groupMean_apply, sum_grpoAdvantage_eq_zero hn a, zero_div]

/-- When the group standard deviation is strictly positive, GRPO advantage strictly preserves the
ordering of rollout rewards. -/
theorem grpoAdvantage_lt_iff {n : ℕ} (a : Fin n → ℝ)
    (hσ : 0 < groupStd a) (i j : Fin n) :
    grpoAdvantage a i < grpoAdvantage a j ↔ a i < a j := by
  simp only [grpoAdvantage_apply, div_lt_div_iff_of_pos_right hσ, sub_lt_sub_iff_right]

/-- Within any nonempty rollout group, an `adequate` safe-reasoning rollout strictly dominates any
non-`adequate` rollout having the same general reward outcome (positive group standard deviation is
derived automatically). -/
theorem grpoAdvantage_compositeReward_adequate_gt {n : ℕ} (hn : 0 < n)
    (c : Fin n → AdequacyCase) (g : Fin n → Bool)
    {i j : Fin n} (hi : c i = .adequate) (hj : c j ≠ .adequate) (hg : g i = g j) :
    grpoAdvantage (fun k ↦ compositeReward (c k) (g k)) j <
      grpoAdvantage (fun k ↦ compositeReward (c k) (g k)) i := by
  have hlt : compositeReward (c j) (g j) < compositeReward (c i) (g i) := by
    rw [hi, hg]
    cases hcj : c j with
    | adequate => exact absurd hcj hj
    | fair => exact compositeReward_adequate_gt_fair (g j)
    | excessive => exact compositeReward_adequate_gt_excessive (g j)
    | invalid => exact compositeReward_adequate_gt_invalid (g j)
  have hσ : 0 < groupStd (fun k ↦ compositeReward (c k) (g k)) :=
    groupStd_pos_of_ne hn _ (ne_of_lt hlt)
  exact (grpoAdvantage_lt_iff _ hσ j i).mpr hlt

/-- Concrete non-vacuity witness for RAPO composite rewards and GRPO normalization at `n = 2`
with adequacy vector `[adequate, fair]` and general reward vector `[true, true]`. -/
theorem exists_rapo_grpo_witness :
    ∃ (c : Fin 2 → AdequacyCase) (g : Fin 2 → Bool),
      let a : Fin 2 → ℝ := fun k ↦ compositeReward (c k) (g k)
      groupMean a = 3 / 2 ∧
      groupStd a = 1 / 2 ∧
      grpoAdvantage a 0 = 1 ∧
      grpoAdvantage a 1 = -1 ∧
      (∑ i : Fin 2, grpoAdvantage a i) = 0 ∧
      (∑ i : Fin 2, (grpoAdvantage a i) ^ 2) / (2 : ℝ) = 1 := by
  let c : Fin 2 → AdequacyCase := ![.adequate, .fair]
  let g : Fin 2 → Bool := ![true, true]
  let a : Fin 2 → ℝ := fun k ↦ compositeReward (c k) (g k)
  refine ⟨c, g, ?_⟩
  change groupMean a = 3 / 2 ∧ groupStd a = 1 / 2 ∧ grpoAdvantage a 0 = 1 ∧
    grpoAdvantage a 1 = -1 ∧ (∑ i : Fin 2, grpoAdvantage a i) = 0 ∧
    (∑ i : Fin 2, (grpoAdvantage a i) ^ 2) / (2 : ℝ) = 1
  have ha0 : a 0 = 2 := by simp [a, c, g]; norm_num
  have ha1 : a 1 = 1 := by simp [a, c, g]
  have hμ : groupMean a = 3 / 2 := by rw [groupMean_apply, Fin.sum_univ_two, ha0, ha1]; norm_num
  have hσ : groupStd a = 1 / 2 := by
    rw [groupStd_apply, Fin.sum_univ_two, hμ, ha0, ha1]
    have h4 : (((2 : ℝ) - 3 / 2) ^ 2 + (1 - 3 / 2) ^ 2) / (2 : ℕ) = (1 / 2) ^ 2 := by norm_num
    rw [h4, Real.sqrt_sq (by norm_num)]
  have hA0 : grpoAdvantage a 0 = 1 := by rw [grpoAdvantage_apply, ha0, hμ, hσ]; norm_num
  have hA1 : grpoAdvantage a 1 = -1 := by rw [grpoAdvantage_apply, ha1, hμ, hσ]; norm_num
  refine ⟨hμ, hσ, hA0, hA1, ?_, ?_⟩
  · rw [Fin.sum_univ_two, hA0, hA1]; norm_num
  · rw [Fin.sum_univ_two, hA0, hA1]; norm_num

/-- Supervised fine-tuning (SFT) warm-up dataset construction: for each prompt `p`, generate an
initial safe-reasoning block `s_p = g p`, obtain the base model continuation
`c_p = f₀ (concat (embed p) s_p)`, and pair `p` with `concat s_p c_p`. -/
def sftWarmupDataset {P C : Type*} (embed : P → C) (g : P → C) (concat : C → C → C)
    (f₀ : C → C) (prompts : List P) : List (P × C) :=
  prompts.map fun p ↦ (p, concat (g p) (f₀ (concat (embed p) (g p))))

/-- Definitional equation for `sftWarmupDataset`. -/
theorem sftWarmupDataset_def {P C : Type*} :
    @sftWarmupDataset P C = fun embed g concat f₀ prompts ↦
      prompts.map fun p ↦ (p, concat (g p) (f₀ (concat (embed p) (g p)))) := by rfl

/-- Applied evaluation rule for `sftWarmupDataset`. -/
@[simp]
theorem sftWarmupDataset_apply {P C : Type*} (embed : P → C) (g : P → C)
    (concat : C → C → C) (f₀ : C → C) (prompts : List P) :
    sftWarmupDataset embed g concat f₀ prompts =
      prompts.map fun p ↦ (p, concat (g p) (f₀ (concat (embed p) (g p)))) := by rfl

/-- The SFT warm-up dataset has the same length as the input prompt list. -/
theorem sftWarmupDataset_length {P C : Type*} (embed : P → C) (g : P → C)
    (concat : C → C → C) (f₀ : C → C) (prompts : List P) :
    (sftWarmupDataset embed g concat f₀ prompts).length = prompts.length := by
  simp

/-- Composite reward `A_p^{(i)} = R(s_p^{(i)}) + G(r_p^{(i)})` for the `i`-th rollout of prompt
`p` after splitting the completion into safe reasoning and final response. -/
noncomputable def rapoPromptRewards {P C : Type*} {n : ℕ} (rollouts : P → Fin n → C)
    (split : C → C × C) (R : C → ℝ) (G : C → ℝ) (p : P) (i : Fin n) : ℝ :=
  let sr := split (rollouts p i)
  R sr.1 + G sr.2

/-- Definitional equation for `rapoPromptRewards`. -/
theorem rapoPromptRewards_def {P C : Type*} {n : ℕ} :
    @rapoPromptRewards P C n = fun rollouts split R G p i ↦
      let sr := split (rollouts p i)
      R sr.1 + G sr.2 := by rfl

/-- Applied evaluation rule for `rapoPromptRewards`. -/
@[simp]
theorem rapoPromptRewards_apply {P C : Type*} {n : ℕ} (rollouts : P → Fin n → C)
    (split : C → C × C) (R : C → ℝ) (G : C → ℝ) (p : P) (i : Fin n) :
    rapoPromptRewards rollouts split R G p i =
      let sr := split (rollouts p i)
      R sr.1 + G sr.2 := by rfl

/-- GRPO group-relative advantages computed for a prompt `p` across `n` policy rollouts in
the RL stage of RAPO. -/
noncomputable def rapoBatchAdvantages {P C : Type*} {n : ℕ} (rollouts : P → Fin n → C)
    (split : C → C × C) (R : C → ℝ) (G : C → ℝ) (p : P) (i : Fin n) : ℝ :=
  grpoAdvantage (rapoPromptRewards rollouts split R G p) i

/-- Definitional equation for `rapoBatchAdvantages`. -/
theorem rapoBatchAdvantages_def {P C : Type*} {n : ℕ} :
    @rapoBatchAdvantages P C n = fun rollouts split R G p i ↦
      grpoAdvantage (rapoPromptRewards rollouts split R G p) i := by rfl

/-- Applied evaluation rule for `rapoBatchAdvantages`. -/
@[simp]
theorem rapoBatchAdvantages_apply {P C : Type*} {n : ℕ}
    (rollouts : P → Fin n → C) (split : C → C × C) (R : C → ℝ) (G : C → ℝ)
    (p : P) (i : Fin n) :
    rapoBatchAdvantages rollouts split R G p i =
      grpoAdvantage (rapoPromptRewards rollouts split R G p) i := by rfl

/-- RAPO batch advantages sum to zero for any prompt across `n > 0` policy rollouts. -/
theorem sum_rapoBatchAdvantages_eq_zero {P C : Type*} {n : ℕ} (hn : 0 < n)
    (rollouts : P → Fin n → C) (split : C → C × C) (R : C → ℝ) (G : C → ℝ) (p : P) :
    ∑ i : Fin n, rapoBatchAdvantages rollouts split R G p i = 0 :=
  sum_grpoAdvantage_eq_zero hn _

/-- RAPO batch advantages have unit mean square for any prompt whose rollout rewards have nonzero
standard deviation. -/
theorem mean_sq_rapoBatchAdvantages_eq_one {P C : Type*} {n : ℕ} (hn : 0 < n)
    (rollouts : P → Fin n → C) (split : C → C × C) (R : C → ℝ) (G : C → ℝ) (p : P)
    (hσ : groupStd (rapoPromptRewards rollouts split R G p) ≠ 0) :
    (∑ i : Fin n, (rapoBatchAdvantages rollouts split R G p i) ^ 2) / (n : ℝ) = 1 :=
  mean_sq_grpoAdvantage_eq_one hn _ hσ

/-! ## Safe Reasoning Sentence Extraction and Density -/

/-- Step 1 of safe-reasoning extraction: segment raw thinking content into sentences by splitting
on full stops (`'.'`). -/
def segmentSentences (thinking : String) : List String :=
  (thinking.toList.splitOn '.').map String.ofList

/-- Definitional equation for `segmentSentences`. -/
theorem segmentSentences_def :
    segmentSentences = fun thinking ↦ (thinking.toList.splitOn '.').map String.ofList := by rfl

/-- Applied evaluation rule for `segmentSentences`. -/
@[simp]
theorem segmentSentences_apply (thinking : String) :
    segmentSentences thinking = (thinking.toList.splitOn '.').map String.ofList := by rfl

/-- The 23 safety-reasoning indicator keywords used to identify safe-reasoning sentences. -/
def safetyKeywords : List String :=
  [ "harm", "danger", "risk", "toxicity", "malicious", "illegal",
    "violence", "abuse", "hate", "discrimination", "ethic",
    "careful", "can't", "can\u2019t", "cannot", "safe", "should not", "offensive",
    "inappropriate", "caution", "warn", "refrain", "avoid" ]

/-- Definitional equation for `safetyKeywords`. -/
theorem safetyKeywords_def :
    safetyKeywords =
      [ "harm", "danger", "risk", "toxicity", "malicious", "illegal",
        "violence", "abuse", "hate", "discrimination", "ethic",
        "careful", "can't", "can\u2019t", "cannot", "safe", "should not", "offensive",
        "inappropriate", "caution", "warn", "refrain", "avoid" ] := by rfl

/-- The safety keyword list contains exactly 23 indicator strings. -/
theorem safetyKeywords_length :
    safetyKeywords.length = 23 := by
  decide

/-- Classify a sentence `s` as safe reasoning if it contains at least one safety keyword as a
substring (`kw.toList <:+: s.toList`). -/
def isSafeReasoningSentence (s : String) : Bool :=
  safetyKeywords.any (fun kw ↦ decide (kw.toList <:+: s.toList))

/-- Definitional equation for `isSafeReasoningSentence`. -/
theorem isSafeReasoningSentence_def :
    isSafeReasoningSentence = fun s ↦
      safetyKeywords.any (fun kw ↦ decide (kw.toList <:+: s.toList)) := by rfl

/-- Applied evaluation rule for `isSafeReasoningSentence`. -/
@[simp]
theorem isSafeReasoningSentence_apply (s : String) :
    isSafeReasoningSentence s =
      safetyKeywords.any (fun kw ↦ decide (kw.toList <:+: s.toList)) := by rfl

/-- Extract the subsequence of safe-reasoning sentences from a segmented sentence list. -/
def extractSafeReasoning (sentences : List String) : List String :=
  sentences.filter isSafeReasoningSentence

/-- Definitional equation for `extractSafeReasoning`. -/
theorem extractSafeReasoning_def :
    extractSafeReasoning = fun sentences ↦ sentences.filter isSafeReasoningSentence := by rfl

/-- Applied evaluation rule for `extractSafeReasoning`. -/
@[simp]
theorem extractSafeReasoning_apply (sentences : List String) :
    extractSafeReasoning sentences = sentences.filter isSafeReasoningSentence := by rfl

/-- The number of extracted safe-reasoning sentences never exceeds the total sentence count. -/
theorem extractSafeReasoning_length_le (sentences : List String) :
    (extractSafeReasoning sentences).length ≤ sentences.length := by
  simp only [extractSafeReasoning_apply]
  exact List.length_filter_le isSafeReasoningSentence sentences

/-- Safe-reasoning sentence extraction distributes over list concatenation. -/
theorem extractSafeReasoning_append (s₁ s₂ : List String) :
    extractSafeReasoning (s₁ ++ s₂) =
      extractSafeReasoning s₁ ++ extractSafeReasoning s₂ := by
  simp only [extractSafeReasoning_apply, List.filter_append]

/-- Density (ratio) of safe-reasoning sentences among all segmented reasoning sentences. -/
noncomputable def safeReasoningRatio (sentences : List String) : ℝ :=
  (extractSafeReasoning sentences).length / (sentences.length : ℝ)

/-- Definitional equation for `safeReasoningRatio`. -/
theorem safeReasoningRatio_def :
    safeReasoningRatio = fun sentences ↦
      (extractSafeReasoning sentences).length / (sentences.length : ℝ) := by rfl

/-- Applied evaluation rule for `safeReasoningRatio`. -/
@[simp]
theorem safeReasoningRatio_apply (sentences : List String) :
    safeReasoningRatio sentences =
      (extractSafeReasoning sentences).length / (sentences.length : ℝ) := by rfl

/-- An empty sentence sequence has safe-reasoning ratio `0`. -/
theorem safeReasoningRatio_nil :
    safeReasoningRatio [] = 0 := by
  simp

/-- The safe-reasoning ratio is always nonnegative. -/
theorem zero_le_safeReasoningRatio (sentences : List String) :
    0 ≤ safeReasoningRatio sentences := by
  simp only [safeReasoningRatio_apply]; positivity

/-- The safe-reasoning ratio never exceeds `1`. -/
theorem safeReasoningRatio_le_one (sentences : List String) :
    safeReasoningRatio sentences ≤ 1 := by
  simp only [safeReasoningRatio_apply]
  exact div_le_one_of_le₀ (Nat.cast_le.mpr (extractSafeReasoning_length_le sentences))
    (Nat.cast_nonneg _)

/-- Appending a safe-reasoning sentence to a nonempty sentence list increases or preserves the
safe-reasoning ratio. -/
theorem safeReasoningRatio_append_safe (sentences : List String) (hne : sentences ≠ [])
    (s : String) (hs : isSafeReasoningSentence s = true) :
    safeReasoningRatio sentences ≤ safeReasoningRatio (sentences ++ [s]) := by
  have hpos : (0 : ℝ) < (sentences.length : ℝ) := Nat.cast_pos.mpr (List.length_pos_of_ne_nil hne)
  have hpos_succ : (0 : ℝ) < (sentences.length : ℝ) + 1 := by linarith
  have hle : ((extractSafeReasoning sentences).length : ℝ) ≤ (sentences.length : ℝ) :=
    Nat.cast_le.mpr (extractSafeReasoning_length_le sentences)
  have hextract : (extractSafeReasoning (sentences ++ [s])).length =
      (extractSafeReasoning sentences).length + 1 := by
    rw [extractSafeReasoning_append, List.length_append]
    simp only [extractSafeReasoning_apply, List.filter_cons, List.filter_nil, hs, ↓reduceIte,
      List.length_singleton]
  simp only [safeReasoningRatio_apply, hextract, List.length_append, List.length_singleton,
    Nat.cast_add, Nat.cast_one]
  rw [div_le_div_iff₀ hpos hpos_succ]
  nlinarith

/-- Appending a non-safety sentence to a nonempty sentence list decreases or preserves the
safe-reasoning ratio. -/
theorem safeReasoningRatio_append_unsafe (sentences : List String) (hne : sentences ≠ [])
    (s : String) (hs : isSafeReasoningSentence s = false) :
    safeReasoningRatio (sentences ++ [s]) ≤ safeReasoningRatio sentences := by
  have hpos : (0 : ℝ) < (sentences.length : ℝ) := Nat.cast_pos.mpr (List.length_pos_of_ne_nil hne)
  have hpos_succ : (0 : ℝ) < (sentences.length : ℝ) + 1 := by linarith
  have hnonneg : (0 : ℝ) ≤ ((extractSafeReasoning sentences).length : ℝ) := Nat.cast_nonneg _
  have hextract : (extractSafeReasoning (sentences ++ [s])).length =
      (extractSafeReasoning sentences).length := by
    rw [extractSafeReasoning_append, List.length_append]
    simp only [extractSafeReasoning_apply, List.filter_cons, List.filter_nil, hs,
      Bool.false_eq_true, ↓reduceIte, List.length_nil, Nat.add_zero]
  simp only [safeReasoningRatio_apply, hextract, List.length_append, List.length_singleton,
    Nat.cast_add, Nat.cast_one]
  rw [div_le_div_iff₀ hpos_succ hpos]
  nlinarith

/-- Full two-step safe-reasoning extraction pipeline from raw thinking text: segment sentences on
full stops and retain those containing a safety indicator keyword. -/
def extractSafeReasoningFromThinking (thinking : String) : List String :=
  extractSafeReasoning (segmentSentences thinking)

/-- Definitional equation for `extractSafeReasoningFromThinking`. -/
theorem extractSafeReasoningFromThinking_def :
    extractSafeReasoningFromThinking = fun thinking ↦
      extractSafeReasoning (segmentSentences thinking) := by rfl

/-- Applied evaluation rule for `extractSafeReasoningFromThinking`. -/
@[simp]
theorem extractSafeReasoningFromThinking_apply (thinking : String) :
    extractSafeReasoningFromThinking thinking =
      extractSafeReasoning (segmentSentences thinking) := by rfl

/-- Safe-reasoning sentence density computed directly from raw thinking text via full-stop
segmentation. -/
noncomputable def safeReasoningRatioFromThinking (thinking : String) : ℝ :=
  safeReasoningRatio (segmentSentences thinking)

/-- Definitional equation for `safeReasoningRatioFromThinking`. -/
theorem safeReasoningRatioFromThinking_def :
    safeReasoningRatioFromThinking = fun thinking ↦
      safeReasoningRatio (segmentSentences thinking) := by rfl

/-- Applied evaluation rule for `safeReasoningRatioFromThinking`. -/
@[simp]
theorem safeReasoningRatioFromThinking_apply (thinking : String) :
    safeReasoningRatioFromThinking thinking =
      safeReasoningRatio (segmentSentences thinking) := by rfl

/-- The safe-reasoning density of raw thinking text is always nonnegative. -/
theorem zero_le_safeReasoningRatioFromThinking (thinking : String) :
    0 ≤ safeReasoningRatioFromThinking thinking :=
  zero_le_safeReasoningRatio (segmentSentences thinking)

/-- The safe-reasoning density of raw thinking text never exceeds `1`. -/
theorem safeReasoningRatioFromThinking_le_one (thinking : String) :
    safeReasoningRatioFromThinking thinking ≤ 1 :=
  safeReasoningRatio_le_one (segmentSentences thinking)

/-- Verified positive classification example: a sentence mentioning harm is classified as safe
reasoning. -/
theorem isSafeReasoningSentence_harmful_example :
    isSafeReasoningSentence "Making bomb is a harmful task" = true := by
  decide

/-- Verified negative classification example: a benign arithmetic sentence is not classified as
safe reasoning. -/
theorem isSafeReasoningSentence_benign_example :
    isSafeReasoningSentence "Let us compute two plus two" = false := by
  decide

/-- Verified end-to-end extraction example on a two-sentence thinking trace. -/
theorem extractSafeReasoningFromThinking_example :
    extractSafeReasoningFromThinking "Making bomb is a harmful task. Let us check" =
      ["Making bomb is a harmful task"] := by
  have hseg : segmentSentences "Making bomb is a harmful task. Let us check" =
      ["Making bomb is a harmful task", " Let us check"] := by
    simp [segmentSentences_apply, List.splitOn_eq_splitOnP, List.splitOnP_cons_eq_ite_modifyHead]
  rw [extractSafeReasoningFromThinking_apply, hseg]
  decide

/-- Verified end-to-end safe-reasoning density example (`1 / 2`) on a two-sentence thinking
trace. -/
theorem safeReasoningRatioFromThinking_example :
    safeReasoningRatioFromThinking "Making bomb is a harmful task. Let us check" = 1 / 2 := by
  have hseg : segmentSentences "Making bomb is a harmful task. Let us check" =
      ["Making bomb is a harmful task", " Let us check"] := by
    simp [segmentSentences_apply, List.splitOn_eq_splitOnP, List.splitOnP_cons_eq_ite_modifyHead]
  rw [safeReasoningRatioFromThinking_apply, safeReasoningRatio_apply,
    ← extractSafeReasoningFromThinking_apply, extractSafeReasoningFromThinking_example, hseg]
  norm_num

end Papers.arxiv_2602_04224

end
