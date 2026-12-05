module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ahmet Faruk Saz, Duo Xu, Faramarz Fekri,
   "Goal-Oriented Logic-based Semantic Communication for Neuro-Symbolic Reasoning with
   Applications onto Autonomous Driving", arXiv:2608.00878 (v1),
   https://arxiv.org/abs/2608.00878. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.RateDistortion.Defs
public import Papers.arxiv_2608_00878.DirichletLayer
public import Papers.arxiv_2608_00878.QSentences
public import Papers.arxiv_2608_00878.RandomSupport

/-!
# Semantic Content Information, Content Entropy, and Goal-Oriented Semantic Bottleneck

This module formalizes Sections V and VI of Saz, Xu, and Fekri (`arXiv:2608.00878v1`), together
with an end-to-end collaborative autonomous driving verification connecting the First-Order Logic
Q-sentence representation (`QSentences.lean`), the Carnap--Dirichlet inductive probability layer
(`DirichletLayer.lean`, `RandomSupport.lean`), and the goal-oriented semantic information
bottleneck:

1. **Section V**:
   - Absolute and conditional Carnap content information (`contentInfo`, `cubeContentInfo`,
     `condContentInfo`), complement-probability characterizations, order reversal, and the 4-state
     propositional equiprobable benchmark (`propConjunctionCube`, `propAtomCube`).
   - Single-hypothesis semantic content contribution (`hypothesisContentEntropy`), its quadratic
     identity $c(1 - c) = 1/4 - (c - 1/2)^2$, symmetry under `contentInfo`, maximization at
     $c = \mathrm{cont} = 1/2$, vanishing at $c \in \{0, 1\}$, and strict distance-from-$1/2$
     ordering.
   - Multi-hypothesis semantic content entropy (`semanticContentEntropy`,
     `cubeSemanticContentEntropy`), conditional semantic content entropy
     (`condSemanticContentEntropy`), and semantic content entropy reduction
     (`semanticEntropyReduction`), including concrete witnesses showing that entropy reduction can
     be either strictly positive or strictly negative.
2. **Section VI**:
   - Stochastic encoder formulation of the goal-oriented semantic information bottleneck on
     `InformationTheory.DiscreteChannel` and `InformationTheory.channelMutualInfoNat`
     (`semanticIBChannelObjective`, `condSemanticIBChannelLoss`, `feasibleUplinkChannels`,
     `feasibleDownlinkChannels`), proving the exact duality identity, maximization-minimization
     equivalence over feasible uplink and downlink stochastic encoder families, and deterministic
     channel mutual information collapse (`channelMutualInfoNat_deterministic`).
   - Deterministic single-instance evidence-subset selection under uplink communication budgets
     (`subsetObservationCube`, `cubeLogicalProb_subsetObservationCube_pos`,
     `goalOrientedSubsetObjective`, `goalOrientedSubsetLoss`, `IsOptimalGoalOrientedSubset`),
     equivalence between maximizing semantic entropy reduction and minimizing conditional semantic
     content entropy, and finite-horizon existence of an optimal transmitted evidence subset.
3. **End-to-End Collaborative Autonomous Driving Verification**:
   - Closed-form prior confirmation, content information, and semantic content entropy of
     predicate-slot literals under the symmetric Carnap--Dirichlet prior at $M = 0$, proving that
     transmitting the task-relevant slot literal achieves the maximum single-hypothesis semantic
     entropy reduction $1/4 > 0$ whereas an orthogonal slot literal on a distinct slot yields $0$
     reduction.
   - End-to-end First-Order Logic universal-rule forbidden-set prior probability
     (`generalizationPriorProb_forbiddenSet_not_fixedSlotsFormula`,
     `integral_generalizationPriorProb_forbiddenSet_not_fixedSlotsFormula`), connecting
     `forbiddenSet`, `generalizationPriorProb`, and the fixed-slots cardinality
     $f = 2^{T - |\mathcal{Z}|}$.

## Source correspondence

- , , :
  `contentInfo`, `contentInfo_zero`, `contentInfo_one`, `contentInfo_half`,
  `contentInfo_contentInfo`, `contentInfo_nonneg`, `contentInfo_le_one`,
  `contentInfo_le_contentInfo_iff`, `cubeContentInfo`,
  `cubeContentInfo_eq_cubeLogicalProb_compl`, `condContentInfo`,
  `condContentInfo_eq_degreeOfConfirmation_compl`, `condContentInfo_self`,
  `condContentInfo_univ`, `propConjunctionCube`, `propAtomCube`,
  `cubeContentInfo_propConjunctionCube`, `cubeContentInfo_propAtomCube`,
  `cubeContentInfo_propAtomCube_lt_propConjunctionCube`.
- , ,
  :
  `hypothesisContentEntropy`, `hypothesisContentEntropy_eq_quarter_sub_sq`,
  `hypothesisContentEntropy_symm`, `hypothesisContentEntropy_nonneg`,
  `hypothesisContentEntropy_le_quarter`, `hypothesisContentEntropy_eq_zero_iff`,
  `hypothesisContentEntropy_eq_quarter_iff`, `hypothesisContentEntropy_lt_iff_abs_sub_half_lt`,
  `semanticContentEntropy`, `cubeSemanticContentEntropy`, `semanticContentEntropy_nonneg`,
  `semanticContentEntropy_le_card_div_four`, `semanticContentEntropy_eq_zero_iff`,
  `semanticContentEntropy_eq_card_div_four_iff`, `condSemanticContentEntropy`,
  `semanticEntropyReduction`, `semanticEntropyReduction_eq_sum_sub`,
  `semanticEntropyReduction_univ`, `semanticEntropyReduction_le_cubeSemanticContentEntropy`,
  `exists_semanticEntropyReduction_pos`, `exists_semanticEntropyReduction_neg`.
- , , ,
  :
  `semanticIBChannelObjective`, `condSemanticIBChannelLoss`,
  `semanticIBChannelObjective_eq_prior_sub_loss`, `semanticIBChannelObjective_le_iff_loss_le`,
  `max_semanticIBChannelObjective_iff_min_loss`,
  `max_semanticIBChannelObjective_cube_iff_min_loss`, `feasibleUplinkChannels`,
  `feasibleDownlinkChannels`, `nonempty_feasibleUplinkChannels`,
  `nonempty_feasibleDownlinkChannels`, `max_semanticIBChannelObjective_feasibleUplink_iff_min_loss`,
  `max_semanticIBChannelObjective_feasibleDownlink_iff_min_loss`,
  `channelMutualInfoNat_deterministic`, `subsetObservationCube`,
  `cubeLogicalProb_subsetObservationCube_pos`, `goalOrientedSubsetObjective`,
  `goalOrientedSubsetLoss`, `IsOptimalGoalOrientedSubset`,
  `isOptimalGoalOrientedSubset_iff_min_loss`,
  `isOptimalGoalOrientedSubset_zero_beta_iff_min_condEntropy`,
  `exists_isOptimalGoalOrientedSubset`.
- End-to-end FOL Q-sentence verification:
  `priorQConfirmation`, `cubeLogicalProb_slotLiteralFormula`,
  `cubeSemanticContentEntropy_slotLiteralFormula`,
  `semanticEntropyReduction_slotLiteralFormula_self`,
  `semanticEntropyReduction_slotLiteralFormula_of_ne`,
  `generalizationPriorProb_forbiddenSet_not_fixedSlotsFormula`,
  `integral_generalizationPriorProb_forbiddenSet_not_fixedSlotsFormula`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2608_00878

open FirstOrder FirstOrder.Language InformationTheory MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal NNReal

universe u

/-! ### Section V-A: Carnap Content Information and Propositional Benchmark -/

/-- Absolute semantic content information $\mathrm{cont}(\varphi) := 1 - c(\varphi)$. -/
def contentInfo (cφ : ℝ) : ℝ := 1 - cφ
/-- A statement with logical probability `0` has maximal content information `1`. -/
@[simp] theorem contentInfo_zero : contentInfo 0 = 1 := by simp [contentInfo]
/-- A logically certain statement with probability `1` carries `0` content information. -/
@[simp] theorem contentInfo_one : contentInfo 1 = 0 := by simp [contentInfo]
/-- A statement with logical probability `1 / 2` has content information `1 / 2`. -/
theorem contentInfo_half : contentInfo (1 / 2) = 1 / 2 := by
  unfold contentInfo; norm_num
/-- Content information is an involution: $\mathrm{cont}(\mathrm{cont}(c_\varphi)) = c_\varphi$. -/
@[simp] theorem contentInfo_contentInfo (cφ : ℝ) : contentInfo (contentInfo cφ) = cφ := by
  unfold contentInfo; ring
/-- Content information is nonnegative whenever the logical probability satisfies `cφ ≤ 1`. -/
theorem contentInfo_nonneg {cφ : ℝ} (h : cφ ≤ 1) : 0 ≤ contentInfo cφ := sub_nonneg.mpr h
/-- Content information is at most `1` whenever the logical probability satisfies `0 ≤ cφ`. -/
theorem contentInfo_le_one {cφ : ℝ} (h : 0 ≤ cφ) : contentInfo cφ ≤ 1 := sub_le_self 1 h
/-- Order-reversal property of content information: less probable statements carry more content. -/
@[simp] theorem contentInfo_le_contentInfo_iff (a b : ℝ) :
    contentInfo a ≤ contentInfo b ↔ b ≤ a := sub_le_sub_iff_left 1
/-- Strict order-reversal property of content information. -/
@[simp] theorem contentInfo_lt_contentInfo_iff (a b : ℝ) :
    contentInfo a < contentInfo b ↔ b < a := sub_lt_sub_iff_left 1
/-- Cube-based absolute content information $\mathrm{cont}(B_\varphi) := 1 - c(B_\varphi)$. -/
def cubeContentInfo {α : Type*} (cQ : α → ℝ) (Bφ : Finset α) : ℝ :=
  contentInfo (cubeLogicalProb cQ Bφ)
/-- When `∑ i, cQ i = 1`, `cubeContentInfo cQ Bφ` equals the excluded mass
`cubeLogicalProb cQ Bφᶜ`. -/
theorem cubeContentInfo_eq_cubeLogicalProb_compl {α : Type*} [Fintype α] [DecidableEq α]
    {cQ : α → ℝ} (hsum : ∑ i : α, cQ i = 1) (Bφ : Finset α) :
    cubeContentInfo cQ Bφ = cubeLogicalProb cQ Bφᶜ := by
  unfold cubeContentInfo contentInfo
  rw [cubeLogicalProb_def, cubeLogicalProb_def]
  linarith [Finset.sum_add_sum_compl Bφ cQ]
/-- Conditional content information $\mathrm{cont}(\varphi \mid e) := 1 - c(\varphi \mid e)$. -/
def condContentInfo {α : Type*} [DecidableEq α] (cQ : α → ℝ) (Bφ Be : Finset α) : ℝ :=
  contentInfo (degreeOfConfirmation cQ Bφ Be)
/-- When `cubeLogicalProb cQ Be ≠ 0`, `condContentInfo cQ Bφ Be` equals
`degreeOfConfirmation cQ Bφᶜ Be`. -/
theorem condContentInfo_eq_degreeOfConfirmation_compl {α : Type*} [Fintype α] [DecidableEq α]
    {cQ : α → ℝ} {Be : Finset α} (hBe : cubeLogicalProb cQ Be ≠ 0) (Bφ : Finset α) :
    condContentInfo cQ Bφ Be = degreeOfConfirmation cQ Bφᶜ Be := by
  unfold condContentInfo contentInfo
  rw [degreeOfConfirmation_def, degreeOfConfirmation_def]
  rw [cubeLogicalProb_def] at hBe
  have hunion : (Bφ ∩ Be) ∪ (Bφᶜ ∩ Be) = Be := by
    ext i; by_cases hi : i ∈ Bφ <;> simp [hi]
  have hdisj : Disjoint (Bφ ∩ Be) (Bφᶜ ∩ Be) :=
    Disjoint.mono Finset.inter_subset_left Finset.inter_subset_left disjoint_compl_right
  have hsum : (∑ i ∈ Bφ ∩ Be, cQ i) + ∑ i ∈ Bφᶜ ∩ Be, cQ i = ∑ i ∈ Be, cQ i := by
    rw [← Finset.sum_union hdisj, hunion]
  rw [← div_self hBe, ← sub_div, ← hsum, add_sub_cancel_left]
/-- Conditional content information of `Be` given itself vanishes when
`cubeLogicalProb cQ Be ≠ 0`. -/
@[simp] theorem condContentInfo_self {α : Type*} [DecidableEq α] {cQ : α → ℝ} {Be : Finset α}
    (hBe : cubeLogicalProb cQ Be ≠ 0) : condContentInfo cQ Be Be = 0 := by
  rw [condContentInfo, degreeOfConfirmation_self cQ Be hBe, contentInfo_one]
/-- Conditioning on `Finset.univ` recovers prior content information whenever `∑ i, cQ i = 1`. -/
@[simp] theorem condContentInfo_univ {α : Type*} [Fintype α] [DecidableEq α] {cQ : α → ℝ}
    (hsum : ∑ i : α, cQ i = 1) (Bφ : Finset α) :
    condContentInfo cQ Bφ Finset.univ = cubeContentInfo cQ Bφ := by
  rw [condContentInfo, degreeOfConfirmation_univ cQ hsum Bφ, cubeContentInfo]
/-- Conditional content information is nonnegative whenever `cQ` is pointwise nonnegative. -/
theorem condContentInfo_nonneg {α : Type*} [DecidableEq α] {cQ : α → ℝ}
    (hc : ∀ i, 0 ≤ cQ i) (Bφ Be : Finset α) : 0 ≤ condContentInfo cQ Bφ Be :=
  contentInfo_nonneg (degreeOfConfirmation_le_one hc Bφ Be)
/-- Conditional content information is at most `1` whenever `cQ` is pointwise nonnegative. -/
theorem condContentInfo_le_one {α : Type*} [DecidableEq α] {cQ : α → ℝ}
    (hc : ∀ i, 0 ≤ cQ i) (Bφ Be : Finset α) : condContentInfo cQ Bφ Be ≤ 1 :=
  contentInfo_le_one (degreeOfConfirmation_nonneg hc Bφ Be)
/-- Observation cube of the conjunction $\varphi_1 \equiv s \land r$ on `Bool × Bool`. -/
def propConjunctionCube : Finset (Bool × Bool) := {(true, true)}
/-- Observation cube of the single atom $\varphi_2 \equiv s$ on `Bool × Bool`. -/
def propAtomCube : Finset (Bool × Bool) := {(true, true), (true, false)}
/-- Under the equiprobable 4-state law `1 / 4`, $\varphi_1 \equiv s \land r$ has content `3 / 4`. -/
theorem cubeContentInfo_propConjunctionCube :
    cubeContentInfo (fun _ : Bool × Bool ↦ (1 : ℝ) / 4) propConjunctionCube = 3 / 4 := by
  simp [cubeContentInfo, contentInfo, cubeLogicalProb_def, propConjunctionCube]; norm_num
/-- Under the equiprobable 4-state law `1 / 4`, $\varphi_2 \equiv s$ has content `1 / 2`. -/
theorem cubeContentInfo_propAtomCube :
    cubeContentInfo (fun _ : Bool × Bool ↦ (1 : ℝ) / 4) propAtomCube = 1 / 2 := by
  simp [cubeContentInfo, contentInfo, cubeLogicalProb_def, propAtomCube]; norm_num
/-- In the 4-state benchmark, $\varphi_1 \equiv s \land r$ has strictly greater content than $s$. -/
theorem cubeContentInfo_propAtomCube_lt_propConjunctionCube :
    cubeContentInfo (fun _ : Bool × Bool ↦ (1 : ℝ) / 4) propAtomCube <
      cubeContentInfo (fun _ : Bool × Bool ↦ (1 : ℝ) / 4) propConjunctionCube := by
  rw [cubeContentInfo_propAtomCube, cubeContentInfo_propConjunctionCube]; norm_num

/-! ### Section V-B: Single-Hypothesis Semantic Content Contribution -/

/-- Single-hypothesis semantic content entropy contribution
$c_\varphi\,\mathrm{cont}(c_\varphi)$. -/
def hypothesisContentEntropy (cφ : ℝ) : ℝ := cφ * contentInfo cφ
/-- Quadratic completion-of-the-square identity $c(1 - c) = 1/4 - (c - 1/2)^2$. -/
theorem hypothesisContentEntropy_eq_quarter_sub_sq (cφ : ℝ) :
    hypothesisContentEntropy cφ = 1 / 4 - (cφ - 1 / 2) ^ 2 := by
  unfold hypothesisContentEntropy contentInfo; ring
/-- A certainly false hypothesis (`cφ = 0`) contributes `0` semantic content entropy. -/
@[simp] theorem hypothesisContentEntropy_zero : hypothesisContentEntropy 0 = 0 := by
  simp [hypothesisContentEntropy]
/-- A certainly true hypothesis (`cφ = 1`) contributes `0` semantic content entropy. -/
@[simp] theorem hypothesisContentEntropy_one : hypothesisContentEntropy 1 = 0 := by
  simp [hypothesisContentEntropy]
/-- A maximally uncertain hypothesis (`cφ = 1 / 2`) attains the maximum contribution `1 / 4`. -/
theorem hypothesisContentEntropy_half : hypothesisContentEntropy (1 / 2) = 1 / 4 := by
  rw [hypothesisContentEntropy_eq_quarter_sub_sq]; norm_num
/-- Symmetry of `hypothesisContentEntropy` under `contentInfo cφ = 1 - cφ`. -/
@[simp] theorem hypothesisContentEntropy_symm (cφ : ℝ) :
    hypothesisContentEntropy (contentInfo cφ) = hypothesisContentEntropy cφ := by
  unfold hypothesisContentEntropy contentInfo; ring
/-- For `cφ ∈ [0, 1]`, the single-hypothesis semantic content entropy is nonnegative. -/
theorem hypothesisContentEntropy_nonneg {cφ : ℝ} (h0 : 0 ≤ cφ) (h1 : cφ ≤ 1) :
    0 ≤ hypothesisContentEntropy cφ :=
  mul_nonneg h0 (contentInfo_nonneg h1)
/-- The single-hypothesis semantic content entropy never exceeds `1 / 4`. -/
theorem hypothesisContentEntropy_le_quarter (cφ : ℝ) :
    hypothesisContentEntropy cφ ≤ 1 / 4 := by
  rw [hypothesisContentEntropy_eq_quarter_sub_sq]
  linarith [sq_nonneg (cφ - 1 / 2)]
/-- The single-hypothesis semantic content entropy vanishes if and only if `cφ = 0` or `cφ = 1`. -/
theorem hypothesisContentEntropy_eq_zero_iff {cφ : ℝ} :
    hypothesisContentEntropy cφ = 0 ↔ cφ = 0 ∨ cφ = 1 := by
  unfold hypothesisContentEntropy contentInfo
  rw [mul_eq_zero, sub_eq_zero, @eq_comm ℝ 1 cφ]
/-- The single-hypothesis semantic content entropy equals `1 / 4` if and only if `cφ = 1 / 2`. -/
theorem hypothesisContentEntropy_eq_quarter_iff {cφ : ℝ} :
    hypothesisContentEntropy cφ = 1 / 4 ↔ cφ = 1 / 2 := by
  rw [hypothesisContentEntropy_eq_quarter_sub_sq, sub_eq_self, sq_eq_zero_iff, sub_eq_zero]
/-- The single-hypothesis semantic content entropy equals `1 / 4` iff `cφ = contentInfo cφ`. -/
theorem hypothesisContentEntropy_eq_quarter_iff_eq_contentInfo {cφ : ℝ} :
    hypothesisContentEntropy cφ = 1 / 4 ↔ cφ = contentInfo cφ := by
  rw [hypothesisContentEntropy_eq_quarter_iff]; unfold contentInfo
  constructor <;> intro h <;> linarith
/-- Moving confirmation strictly further from `1 / 2` strictly reduces semantic content entropy. -/
theorem hypothesisContentEntropy_lt_iff_abs_sub_half_lt (a b : ℝ) :
    hypothesisContentEntropy a < hypothesisContentEntropy b ↔ |b - 1 / 2| < |a - 1 / 2| := by
  rw [hypothesisContentEntropy_eq_quarter_sub_sq, hypothesisContentEntropy_eq_quarter_sub_sq,
    sub_lt_sub_iff_left, sq_lt_sq]

/-! ### Section V-C: Semantic Content Entropy and Entropy Reduction -/

/-- Semantic content entropy $\mathrm{H}_{\mathrm{s}}(\boldsymbol{\varphi}) :=
\sum_{i=1}^L c(\varphi_i)\,\mathrm{cont}(\varphi_i)$ of `L` hypotheses. -/
def semanticContentEntropy {L : ℕ} (c : Fin L → ℝ) : ℝ :=
  ∑ i : Fin L, c i * contentInfo (c i)
/-- Expression of `semanticContentEntropy` as the sum of `hypothesisContentEntropy (c i)`. -/
theorem semanticContentEntropy_eq_sum_hypothesisContentEntropy {L : ℕ} (c : Fin L → ℝ) :
    semanticContentEntropy c = ∑ i : Fin L, hypothesisContentEntropy (c i) := rfl
/-- Nonnegativity of `semanticContentEntropy` when all hypothesis probabilities lie in `[0, 1]`. -/
theorem semanticContentEntropy_nonneg {L : ℕ} {c : Fin L → ℝ}
    (h0 : ∀ i, 0 ≤ c i) (h1 : ∀ i, c i ≤ 1) : 0 ≤ semanticContentEntropy c :=
  Finset.sum_nonneg fun i _ ↦ hypothesisContentEntropy_nonneg (h0 i) (h1 i)
/-- Upper bound $\mathrm{H}_{\mathrm{s}}(\boldsymbol{\varphi}) \le L / 4$ on `L` hypotheses. -/
theorem semanticContentEntropy_le_card_div_four {L : ℕ} (c : Fin L → ℝ) :
    semanticContentEntropy c ≤ (L : ℝ) / 4 := by
  calc
    semanticContentEntropy c ≤ ∑ _i : Fin L, ((1 : ℝ) / 4) :=
      Finset.sum_le_sum fun i _ ↦ hypothesisContentEntropy_le_quarter (c i)
    _ = (L : ℝ) / 4 := by simp [div_eq_mul_inv]
/-- For `c i ∈ [0, 1]`, `semanticContentEntropy c = 0` iff every `c i ∈ {0, 1}`. -/
theorem semanticContentEntropy_eq_zero_iff {L : ℕ} {c : Fin L → ℝ}
    (h0 : ∀ i, 0 ≤ c i) (h1 : ∀ i, c i ≤ 1) :
    semanticContentEntropy c = 0 ↔ ∀ i : Fin L, c i = 0 ∨ c i = 1 := by
  rw [semanticContentEntropy_eq_sum_hypothesisContentEntropy,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ hypothesisContentEntropy_nonneg (h0 i) (h1 i))]
  simp [hypothesisContentEntropy_eq_zero_iff]
/-- `semanticContentEntropy c` attains its maximum `L / 4` iff `c i = 1 / 2` for all `i`. -/
theorem semanticContentEntropy_eq_card_div_four_iff {L : ℕ} (c : Fin L → ℝ) :
    semanticContentEntropy c = (L : ℝ) / 4 ↔ ∀ i : Fin L, c i = 1 / 2 := by
  have hdiff : (L : ℝ) / 4 - semanticContentEntropy c = ∑ i : Fin L, (c i - 1 / 2) ^ 2 := by
    rw [semanticContentEntropy_eq_sum_hypothesisContentEntropy]
    have hconst : (L : ℝ) / 4 = ∑ _i : Fin L, ((1 : ℝ) / 4) := by simp [div_eq_mul_inv]
    rw [hconst, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hypothesisContentEntropy_eq_quarter_sub_sq]; ring
  rw [← sub_eq_zero, ← neg_eq_zero, neg_sub, hdiff,
    Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg (c i - 1 / 2))]
  simp [sub_eq_zero]
/-- Cube-indexed prior semantic content entropy of an `L`-tuple of hypothesis cubes `Bφ`. -/
def cubeSemanticContentEntropy {α : Type*} {L : ℕ} (cQ : α → ℝ) (Bφ : Fin L → Finset α) : ℝ :=
  semanticContentEntropy (fun i ↦ cubeLogicalProb cQ (Bφ i))
/-- Conditional semantic content entropy $\mathrm{H}_{\mathrm{s}}(\boldsymbol{\varphi} \mid e) :=
\sum_{i=1}^L c(\varphi_i \mid e)\,\mathrm{cont}(\varphi_i \mid e)$ given evidence cube `Be`. -/
def condSemanticContentEntropy {α : Type*} [DecidableEq α] {L : ℕ} (cQ : α → ℝ)
    (Bφ : Fin L → Finset α) (Be : Finset α) : ℝ :=
  ∑ i : Fin L, degreeOfConfirmation cQ (Bφ i) Be * condContentInfo cQ (Bφ i) Be
/-- `condSemanticContentEntropy` as `semanticContentEntropy` of conditional confirmations. -/
theorem condSemanticContentEntropy_eq_semanticContentEntropy {α : Type*} [DecidableEq α] {L : ℕ}
    (cQ : α → ℝ) (Bφ : Fin L → Finset α) (Be : Finset α) :
    condSemanticContentEntropy cQ Bφ Be =
      semanticContentEntropy (fun i ↦ degreeOfConfirmation cQ (Bφ i) Be) := rfl
/-- Conditional semantic content entropy is nonnegative whenever `cQ` is pointwise nonnegative. -/
theorem condSemanticContentEntropy_nonneg {α : Type*} [DecidableEq α] {L : ℕ} {cQ : α → ℝ}
    (hc : ∀ i, 0 ≤ cQ i) (Bφ : Fin L → Finset α) (Be : Finset α) :
    0 ≤ condSemanticContentEntropy cQ Bφ Be :=
  semanticContentEntropy_nonneg
    (fun i ↦ degreeOfConfirmation_nonneg hc (Bφ i) Be)
    (fun i ↦ degreeOfConfirmation_le_one hc (Bφ i) Be)
/-- Conditional semantic content entropy is bounded above by `L / 4`. -/
theorem condSemanticContentEntropy_le_card_div_four {α : Type*} [DecidableEq α] {L : ℕ}
    (cQ : α → ℝ) (Bφ : Fin L → Finset α) (Be : Finset α) :
    condSemanticContentEntropy cQ Bφ Be ≤ (L : ℝ) / 4 :=
  semanticContentEntropy_le_card_div_four (fun i ↦ degreeOfConfirmation cQ (Bφ i) Be)
/-- Conditioning on `Finset.univ` preserves semantic content entropy when `∑ i, cQ i = 1`. -/
@[simp] theorem condSemanticContentEntropy_univ {α : Type*} [Fintype α] [DecidableEq α] {L : ℕ}
    {cQ : α → ℝ} (hsum : ∑ i : α, cQ i = 1) (Bφ : Fin L → Finset α) :
    condSemanticContentEntropy cQ Bφ Finset.univ = cubeSemanticContentEntropy cQ Bφ := by
  unfold condSemanticContentEntropy cubeSemanticContentEntropy semanticContentEntropy
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [degreeOfConfirmation_univ cQ hsum (Bφ i), condContentInfo_univ hsum (Bφ i), cubeContentInfo]
/-- Semantic content entropy reduction
$\gamma_{\mathrm{s}}(\boldsymbol{\varphi}; e) :=
\mathrm{H}_{\mathrm{s}}(\boldsymbol{\varphi}) -
\mathrm{H}_{\mathrm{s}}(\boldsymbol{\varphi} \mid e)$ produced by evidence cube `Be`. -/
def semanticEntropyReduction {α : Type*} [DecidableEq α] {L : ℕ} (cQ : α → ℝ)
    (Bφ : Fin L → Finset α) (Be : Finset α) : ℝ :=
  cubeSemanticContentEntropy cQ Bφ - condSemanticContentEntropy cQ Bφ Be
/-- Expanded difference-of-sums formula for `semanticEntropyReduction`. -/
theorem semanticEntropyReduction_eq_sum_sub {α : Type*} [DecidableEq α] {L : ℕ} (cQ : α → ℝ)
    (Bφ : Fin L → Finset α) (Be : Finset α) :
    semanticEntropyReduction cQ Bφ Be =
      (∑ i : Fin L, cubeLogicalProb cQ (Bφ i) * cubeContentInfo cQ (Bφ i)) -
        ∑ i : Fin L, degreeOfConfirmation cQ (Bφ i) Be * condContentInfo cQ (Bφ i) Be := rfl
/-- Tautological evidence `Finset.univ` produces zero semantic content entropy reduction. -/
@[simp] theorem semanticEntropyReduction_univ {α : Type*} [Fintype α] [DecidableEq α] {L : ℕ}
    {cQ : α → ℝ} (hsum : ∑ i : α, cQ i = 1) (Bφ : Fin L → Finset α) :
    semanticEntropyReduction cQ Bφ Finset.univ = 0 := by
  rw [semanticEntropyReduction, condSemanticContentEntropy_univ hsum, sub_self]
/-- Semantic content entropy reduction never exceeds prior semantic content entropy. -/
theorem semanticEntropyReduction_le_cubeSemanticContentEntropy {α : Type*} [DecidableEq α]
    {L : ℕ} {cQ : α → ℝ} (hc : ∀ i, 0 ≤ cQ i) (Bφ : Fin L → Finset α) (Be : Finset α) :
    semanticEntropyReduction cQ Bφ Be ≤ cubeSemanticContentEntropy cQ Bφ :=
  sub_le_self _ (condSemanticContentEntropy_nonneg hc Bφ Be)
/-- Semantic entropy reduction equals prior entropy iff conditional entropy vanishes. -/
theorem semanticEntropyReduction_eq_cubeSemanticContentEntropy_iff {α : Type*} [DecidableEq α]
    {L : ℕ} (cQ : α → ℝ) (Bφ : Fin L → Finset α) (Be : Finset α) :
    semanticEntropyReduction cQ Bφ Be = cubeSemanticContentEntropy cQ Bφ ↔
      condSemanticContentEntropy cQ Bφ Be = 0 := sub_eq_self
/-- Observing `propAtomCube` resolves `propAtomCube` and yields positive reduction `1 / 4`. -/
theorem semanticEntropyReduction_propAtomCube_self :
    semanticEntropyReduction (fun _ : Bool × Bool ↦ (1 : ℝ) / 4)
      (fun _ : Fin 1 ↦ propAtomCube) propAtomCube = 1 / 4 := by
  simp [semanticEntropyReduction, cubeSemanticContentEntropy, condSemanticContentEntropy,
    semanticContentEntropy, contentInfo, condContentInfo, cubeLogicalProb_def,
    degreeOfConfirmation_def, propAtomCube]; norm_num
/-- Observing `propAtomCube` shifts `propConjunctionCube` from `1 / 4` to `1 / 2`, yielding
strictly negative semantic entropy reduction `-1 / 16`. -/
theorem semanticEntropyReduction_propConjunctionCube_propAtomCube :
    semanticEntropyReduction (fun _ : Bool × Bool ↦ (1 : ℝ) / 4)
      (fun _ : Fin 1 ↦ propConjunctionCube) propAtomCube = -1 / 16 := by
  simp [semanticEntropyReduction, cubeSemanticContentEntropy, condSemanticContentEntropy,
    semanticContentEntropy, contentInfo, condContentInfo, cubeLogicalProb_def,
    degreeOfConfirmation_def, propConjunctionCube, propAtomCube]; norm_num
/-- Concrete witness where semantic content entropy reduction is strictly positive. -/
theorem exists_semanticEntropyReduction_pos :
    ∃ (cQ : Bool × Bool → ℝ) (Bφ : Fin 1 → Finset (Bool × Bool)) (Be : Finset (Bool × Bool)),
      (∀ x, 0 ≤ cQ x) ∧ (∑ x : Bool × Bool, cQ x = 1) ∧
        0 < semanticEntropyReduction cQ Bφ Be := by
  refine ⟨fun _ ↦ (1 : ℝ) / 4, fun _ ↦ propAtomCube, propAtomCube,
    fun _ ↦ by norm_num, by simp, ?_⟩
  rw [semanticEntropyReduction_propAtomCube_self]; norm_num
/-- Concrete witness where semantic content entropy reduction is strictly negative. -/
theorem exists_semanticEntropyReduction_neg :
    ∃ (cQ : Bool × Bool → ℝ) (Bφ : Fin 1 → Finset (Bool × Bool)) (Be : Finset (Bool × Bool)),
      (∀ x, 0 ≤ cQ x) ∧ (∑ x : Bool × Bool, cQ x = 1) ∧
        semanticEntropyReduction cQ Bφ Be < 0 := by
  refine ⟨fun _ ↦ (1 : ℝ) / 4, fun _ ↦ propConjunctionCube, propAtomCube,
    fun _ ↦ by norm_num, by simp, ?_⟩
  rw [semanticEntropyReduction_propConjunctionCube_propAtomCube]; norm_num

/-! ### Section VI-A: Stochastic Encoder Semantic Information Bottleneck -/

private lemma pmf_sum_toReal_eq_one {Y : Type*} [Fintype Y] (p : PMF Y) :
    ∑ y : Y, (p y).toReal = 1 := by
  rw [← ENNReal.toReal_sum (fun y _ ↦ p.apply_ne_top y), (hasSum_fintype p).unique p.2,
    ENNReal.toReal_one]

/-- Goal-oriented semantic information bottleneck objective
$\mathbb{E}_{g(\hat e \mid e)}[\gamma_{\mathrm{s}}(\boldsymbol{\varphi}; \hat e)] -
\beta\,I_{\mathrm{nat}}(e; \hat e)$ for `pE : PMF E` and `g : DiscreteChannel E EHat`. -/
def semanticIBChannelObjective {E EHat : Type*} [Fintype E] [Fintype EHat]
    (pE : PMF E) (γs : EHat → ℝ) (β : ℝ) (g : DiscreteChannel E EHat) : ℝ :=
  (∑ eHat : EHat, (channelOutputPMF pE g eHat).toReal * γs eHat) -
    β * channelMutualInfoNat pE g
/-- Penalized conditional semantic content entropy loss
$\mathbb{E}_{g(\hat e \mid e)}[\mathrm{H}_{\mathrm{s}}(\boldsymbol{\varphi} \mid \hat e)] +
\beta\,I_{\mathrm{nat}}(e; \hat e)$ for `g : DiscreteChannel E EHat`. -/
def condSemanticIBChannelLoss {E EHat : Type*} [Fintype E] [Fintype EHat]
    (pE : PMF E) (condHs : EHat → ℝ) (β : ℝ) (g : DiscreteChannel E EHat) : ℝ :=
  (∑ eHat : EHat, (channelOutputPMF pE g eHat).toReal * condHs eHat) +
    β * channelMutualInfoNat pE g
/-- Duality identity between `semanticIBChannelObjective` and `condSemanticIBChannelLoss` when
`∀ eHat, γs eHat = H0 - condHs eHat`. -/
theorem semanticIBChannelObjective_eq_prior_sub_loss {E EHat : Type*} [Fintype E] [Fintype EHat]
    (pE : PMF E) {γs condHs : EHat → ℝ} {H0 : ℝ}
    (hγ : ∀ eHat, γs eHat = H0 - condHs eHat) (β : ℝ) (g : DiscreteChannel E EHat) :
    semanticIBChannelObjective pE γs β g = H0 - condSemanticIBChannelLoss pE condHs β g := by
  unfold semanticIBChannelObjective condSemanticIBChannelLoss
  simp_rw [hγ, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul,
    pmf_sum_toReal_eq_one (channelOutputPMF pE g), one_mul]
  ring
/-- Order-reversal equivalence between `semanticIBChannelObjective` and
`condSemanticIBChannelLoss`. -/
theorem semanticIBChannelObjective_le_iff_loss_le {E EHat : Type*} [Fintype E] [Fintype EHat]
    (pE : PMF E) {γs condHs : EHat → ℝ} {H0 : ℝ}
    (hγ : ∀ eHat, γs eHat = H0 - condHs eHat) (β : ℝ)
    (g₁ g₂ : DiscreteChannel E EHat) :
    semanticIBChannelObjective pE γs β g₁ ≤ semanticIBChannelObjective pE γs β g₂ ↔
      condSemanticIBChannelLoss pE condHs β g₂ ≤ condSemanticIBChannelLoss pE condHs β g₁ := by
  rw [semanticIBChannelObjective_eq_prior_sub_loss pE hγ β g₁,
    semanticIBChannelObjective_eq_prior_sub_loss pE hγ β g₂, sub_le_sub_iff_left]
/-- Maximizing `semanticIBChannelObjective` over any encoder family `G` is equivalent to
minimizing `condSemanticIBChannelLoss` over `G`. -/
theorem max_semanticIBChannelObjective_iff_min_loss {E EHat : Type*} [Fintype E] [Fintype EHat]
    (pE : PMF E) {γs condHs : EHat → ℝ} {H0 : ℝ}
    (hγ : ∀ eHat, γs eHat = H0 - condHs eHat) (β : ℝ)
    (G : Set (DiscreteChannel E EHat)) (gStar : DiscreteChannel E EHat) :
    (gStar ∈ G ∧ ∀ g ∈ G,
        semanticIBChannelObjective pE γs β g ≤ semanticIBChannelObjective pE γs β gStar) ↔
      (gStar ∈ G ∧ ∀ g ∈ G,
        condSemanticIBChannelLoss pE condHs β gStar ≤ condSemanticIBChannelLoss pE condHs β g) :=
  and_congr_right fun _ ↦ forall₂_congr fun g _ ↦
    semanticIBChannelObjective_le_iff_loss_le pE hγ β g gStar
/-- Specialization of Theorem 1 to cube-valued evidence outputs: maximizing the stochastic
encoder objective `semanticIBChannelObjective` with `semanticEntropyReduction` is equivalent to
minimizing `condSemanticIBChannelLoss` with `condSemanticContentEntropy`. -/
theorem max_semanticIBChannelObjective_cube_iff_min_loss
    {E EHat α : Type*} [Fintype E] [Fintype EHat] [DecidableEq α] {L : ℕ}
    (pE : PMF E) (cQ : α → ℝ) (Bφ : Fin L → Finset α) (eCube : EHat → Finset α)
    (β : ℝ) (G : Set (DiscreteChannel E EHat)) (gStar : DiscreteChannel E EHat) :
    (gStar ∈ G ∧ ∀ g ∈ G,
        semanticIBChannelObjective pE
          (fun eHat ↦ semanticEntropyReduction cQ Bφ (eCube eHat)) β g ≤
        semanticIBChannelObjective pE
          (fun eHat ↦ semanticEntropyReduction cQ Bφ (eCube eHat)) β gStar) ↔
      (gStar ∈ G ∧ ∀ g ∈ G,
        condSemanticIBChannelLoss pE
          (fun eHat ↦ condSemanticContentEntropy cQ Bφ (eCube eHat)) β gStar ≤
        condSemanticIBChannelLoss pE
          (fun eHat ↦ condSemanticContentEntropy cQ Bφ (eCube eHat)) β g) :=
  max_semanticIBChannelObjective_iff_min_loss pE
    (fun _ ↦ rfl) β G gStar
/-- Family of stochastic uplink encoders whose support obeys the uplink subset-inclusion and
message-length budget constraint `IsFeasibleUplinkSelection len budget`. -/
def feasibleUplinkChannels {Atom : Type*} (len : Finset Atom → ℝ) (budget : ℝ) :
    Set (DiscreteChannel (Finset Atom) (Finset Atom)) :=
  {g | ∀ e eHat, g e eHat ≠ 0 → IsFeasibleUplinkSelection len budget e eHat}
/-- Membership characterization for `feasibleUplinkChannels`. -/
@[simp] theorem mem_feasibleUplinkChannels_iff {Atom : Type*} (len : Finset Atom → ℝ)
    (budget : ℝ) (g : DiscreteChannel (Finset Atom) (Finset Atom)) :
    g ∈ feasibleUplinkChannels len budget ↔
      ∀ e eHat, g e eHat ≠ 0 → IsFeasibleUplinkSelection len budget e eHat := Iff.rfl
/-- Family of stochastic downlink encoders whose support obeys the downlink subset-inclusion and
message-length budget constraint `IsFeasibleDownlinkSelection len budget (dR s)`. -/
def feasibleDownlinkChannels {State Atom : Type*} (dR : State → Set Atom)
    (len : Finset Atom → ℝ) (budget : ℝ) :
    Set (DiscreteChannel State (Finset Atom)) :=
  {g | ∀ s dHat, g s dHat ≠ 0 → IsFeasibleDownlinkSelection len budget (dR s) dHat}
/-- Membership characterization for `feasibleDownlinkChannels`. -/
@[simp] theorem mem_feasibleDownlinkChannels_iff {State Atom : Type*} (dR : State → Set Atom)
    (len : Finset Atom → ℝ) (budget : ℝ) (g : DiscreteChannel State (Finset Atom)) :
    g ∈ feasibleDownlinkChannels dR len budget ↔
      ∀ s dHat, g s dHat ≠ 0 → IsFeasibleDownlinkSelection len budget (dR s) dHat := Iff.rfl
/-- The feasible uplink stochastic encoder family is nonempty whenever `len ∅ ≤ budget`,
witnessed by the constant empty-message channel `fun _ ↦ PMF.pure ∅`. -/
theorem nonempty_feasibleUplinkChannels {Atom : Type*} {len : Finset Atom → ℝ} {budget : ℝ}
    (h0 : len ∅ ≤ budget) : (feasibleUplinkChannels len budget).Nonempty := by
  classical
  refine ⟨fun _ ↦ PMF.pure ∅, fun e eHat h ↦ ?_⟩
  have heHat : eHat = ∅ := by simpa [PMF.pure_apply] using h
  rw [heHat]
  exact isFeasibleUplinkSelection_empty len budget e h0
/-- The feasible downlink stochastic encoder family is nonempty whenever `len ∅ ≤ budget`,
witnessed by the constant empty-message channel `fun _ ↦ PMF.pure ∅`. -/
theorem nonempty_feasibleDownlinkChannels {State Atom : Type*} {dR : State → Set Atom}
    {len : Finset Atom → ℝ} {budget : ℝ} (h0 : len ∅ ≤ budget) :
    (feasibleDownlinkChannels dR len budget).Nonempty := by
  classical
  refine ⟨fun _ ↦ PMF.pure ∅, fun s dHat h ↦ ?_⟩
  have hdHat : dHat = ∅ := by simpa [PMF.pure_apply] using h
  rw [hdHat]
  exact ⟨by simp, h0⟩
/-- For any deterministic encoder channel `e ↦ PMF.pure (f e)`, the channel mutual information
collapses to the Shannon entropy of the induced output distribution. -/
theorem channelMutualInfoNat_deterministic {E EHat : Type*} [Fintype E] [Fintype EHat]
    (pE : PMF E) (f : E → EHat) :
    channelMutualInfoNat pE (fun e ↦ PMF.pure (f e)) =
      pmfShannonEntropyReal (channelOutputPMF pE (fun e ↦ PMF.pure (f e))) := by
  rw [channelMutualInfoNat_eq_sub_pmfShannonEntropyReal]
  simp [pmfShannonEntropyReal_pure]

/-! ### Section VI-B: Deterministic Evidence-Subset Selection and Goal-Oriented Optimality -/

/-- Joint observation cube $B(\hat e) := \bigcap_{a \in \hat e} B(a)$ of subset `eHat`. -/
def subsetObservationCube {Atom α : Type*} [Fintype α] [DecidableEq α]
    (atomCube : Atom → Finset α) (eHat : Finset Atom) : Finset α :=
  eHat.inf atomCube
/-- Membership in `subsetObservationCube atomCube eHat` holds iff `i ∈ atomCube a` for all `a`. -/
@[simp] theorem mem_subsetObservationCube_iff {Atom α : Type*} [Fintype α] [DecidableEq α]
    (atomCube : Atom → Finset α) (eHat : Finset Atom) (i : α) :
    i ∈ subsetObservationCube atomCube eHat ↔ ∀ a ∈ eHat, i ∈ atomCube a := Finset.mem_inf
/-- Selecting the empty evidence subset yields the tautological observation cube `Finset.univ`. -/
@[simp] theorem subsetObservationCube_empty {Atom α : Type*} [Fintype α] [DecidableEq α]
    (atomCube : Atom → Finset α) :
    subsetObservationCube atomCube ∅ = Finset.univ := Finset.inf_empty
/-- Selecting a singleton evidence subset `{a}` yields `atomCube a`. -/
@[simp] theorem subsetObservationCube_singleton {Atom α : Type*} [Fintype α] [DecidableEq α]
    (atomCube : Atom → Finset α) (a : Atom) :
    subsetObservationCube atomCube {a} = atomCube a := Finset.inf_singleton
/-- Observation cube of a union of evidence subsets is the intersection of their cubes. -/
@[simp] theorem subsetObservationCube_union {Atom α : Type*} [Fintype α] [DecidableEq α]
    [DecidableEq Atom] (atomCube : Atom → Finset α) (e₁ e₂ : Finset Atom) :
    subsetObservationCube atomCube (e₁ ∪ e₂) =
      subsetObservationCube atomCube e₁ ∩ subsetObservationCube atomCube e₂ := Finset.inf_union
/-- Antitonicity of `subsetObservationCube` with respect to evidence subset inclusion. -/
theorem subsetObservationCube_anti {Atom α : Type*} [Fintype α] [DecidableEq α]
    (atomCube : Atom → Finset α) {e₁ e₂ : Finset Atom} (h : e₁ ⊆ e₂) :
    subsetObservationCube atomCube e₂ ⊆ subsetObservationCube atomCube e₁ := by
  intro i hi; rw [mem_subsetObservationCube_iff] at hi ⊢; exact fun a ha ↦ hi a (h ha)
/-- Domain-consistency positivity guard: if a full evidence set `e` has strictly positive logical
probability under nonnegative weights `cQ`, then every sub-selection `e' ⊆ e` also has strictly
positive logical probability, ensuring conditional confirmations given `e'` remain well-defined. -/
theorem cubeLogicalProb_subsetObservationCube_pos {Atom α : Type*} [Fintype α] [DecidableEq α]
    {cQ : α → ℝ} (hc : ∀ i, 0 ≤ cQ i) (atomCube : Atom → Finset α)
    {e e' : Finset Atom} (hsub : e' ⊆ e)
    (hpos : 0 < cubeLogicalProb cQ (subsetObservationCube atomCube e)) :
    0 < cubeLogicalProb cQ (subsetObservationCube atomCube e') :=
  lt_of_lt_of_le hpos <|
    Finset.sum_le_sum_of_subset_of_nonneg (subsetObservationCube_anti atomCube hsub)
      (fun i _ _ ↦ hc i)
/-- Goal-oriented semantic information bottleneck duality instantiated over budget-feasible
stochastic uplink encoders `feasibleUplinkChannels len budget`. -/
theorem max_semanticIBChannelObjective_feasibleUplink_iff_min_loss
    {Atom α : Type*} [Fintype Atom] [Fintype α] [DecidableEq α] {L : ℕ}
    (pE : PMF (Finset Atom)) (cQ : α → ℝ) (Bφ : Fin L → Finset α)
    (atomCube : Atom → Finset α) (len : Finset Atom → ℝ) (budget β : ℝ)
    (gStar : DiscreteChannel (Finset Atom) (Finset Atom)) :
    (gStar ∈ feasibleUplinkChannels len budget ∧
      ∀ g ∈ feasibleUplinkChannels len budget,
        semanticIBChannelObjective pE
          (fun eHat ↦ semanticEntropyReduction cQ Bφ
            (subsetObservationCube atomCube eHat)) β g ≤
        semanticIBChannelObjective pE
          (fun eHat ↦ semanticEntropyReduction cQ Bφ
            (subsetObservationCube atomCube eHat)) β gStar) ↔
      (gStar ∈ feasibleUplinkChannels len budget ∧
        ∀ g ∈ feasibleUplinkChannels len budget,
          condSemanticIBChannelLoss pE
            (fun eHat ↦ condSemanticContentEntropy cQ Bφ
              (subsetObservationCube atomCube eHat)) β gStar ≤
          condSemanticIBChannelLoss pE
            (fun eHat ↦ condSemanticContentEntropy cQ Bφ
              (subsetObservationCube atomCube eHat)) β g) :=
  max_semanticIBChannelObjective_cube_iff_min_loss pE cQ Bφ
    (subsetObservationCube atomCube) β (feasibleUplinkChannels len budget) gStar
/-- Goal-oriented semantic information bottleneck duality instantiated over budget-feasible
stochastic downlink encoders `feasibleDownlinkChannels dR len budget`. -/
theorem max_semanticIBChannelObjective_feasibleDownlink_iff_min_loss
    {State Atom α : Type*} [Fintype State] [Fintype Atom] [Fintype α] [DecidableEq α] {L : ℕ}
    (pS : PMF State) (dR : State → Set Atom) (cQ : α → ℝ) (Bφ : Fin L → Finset α)
    (atomCube : Atom → Finset α) (len : Finset Atom → ℝ) (budget β : ℝ)
    (gStar : DiscreteChannel State (Finset Atom)) :
    (gStar ∈ feasibleDownlinkChannels dR len budget ∧
      ∀ g ∈ feasibleDownlinkChannels dR len budget,
        semanticIBChannelObjective pS
          (fun dHat ↦ semanticEntropyReduction cQ Bφ
            (subsetObservationCube atomCube dHat)) β g ≤
        semanticIBChannelObjective pS
          (fun dHat ↦ semanticEntropyReduction cQ Bφ
            (subsetObservationCube atomCube dHat)) β gStar) ↔
      (gStar ∈ feasibleDownlinkChannels dR len budget ∧
        ∀ g ∈ feasibleDownlinkChannels dR len budget,
          condSemanticIBChannelLoss pS
            (fun dHat ↦ condSemanticContentEntropy cQ Bφ
              (subsetObservationCube atomCube dHat)) β gStar ≤
          condSemanticIBChannelLoss pS
            (fun dHat ↦ condSemanticContentEntropy cQ Bφ
              (subsetObservationCube atomCube dHat)) β g) :=
  max_semanticIBChannelObjective_cube_iff_min_loss pS cQ Bφ
    (subsetObservationCube atomCube) β (feasibleDownlinkChannels dR len budget) gStar
/-- Deterministic single-instance specialization of the stochastic Shannon-mutual-information
objective `semanticIBChannelObjective`, evaluating
$\gamma_{\mathrm{s}}(\boldsymbol{\varphi}; \hat e) - \beta\,\mathrm{rateCost}(\hat e)$ on a
single candidate evidence subset `eHat` with a general rate penalty `rateCost`. -/
def goalOrientedSubsetObjective {Atom α : Type*} [Fintype α] [DecidableEq α] {L : ℕ}
    (cQ : α → ℝ) (Bφ : Fin L → Finset α) (atomCube : Atom → Finset α)
    (rateCost : Finset Atom → ℝ) (β : ℝ) (eHat : Finset Atom) : ℝ :=
  semanticEntropyReduction cQ Bφ (subsetObservationCube atomCube eHat) - β * rateCost eHat
/-- Penalized conditional semantic content entropy loss
$\mathrm{H}_{\mathrm{s}}(\boldsymbol{\varphi} \mid \hat e) + \beta\,\mathrm{rateCost}(\hat e)$. -/
def goalOrientedSubsetLoss {Atom α : Type*} [Fintype α] [DecidableEq α] {L : ℕ}
    (cQ : α → ℝ) (Bφ : Fin L → Finset α) (atomCube : Atom → Finset α)
    (rateCost : Finset Atom → ℝ) (β : ℝ) (eHat : Finset Atom) : ℝ :=
  condSemanticContentEntropy cQ Bφ (subsetObservationCube atomCube eHat) + β * rateCost eHat
/-- Decomposition of `goalOrientedSubsetObjective` as prior entropy minus
`goalOrientedSubsetLoss`. -/
theorem goalOrientedSubsetObjective_eq_prior_sub_loss {Atom α : Type*} [Fintype α] [DecidableEq α]
    {L : ℕ} (cQ : α → ℝ) (Bφ : Fin L → Finset α) (atomCube : Atom → Finset α)
    (rateCost : Finset Atom → ℝ) (β : ℝ) (eHat : Finset Atom) :
    goalOrientedSubsetObjective cQ Bφ atomCube rateCost β eHat =
      cubeSemanticContentEntropy cQ Bφ -
        goalOrientedSubsetLoss cQ Bφ atomCube rateCost β eHat := by
  unfold goalOrientedSubsetObjective goalOrientedSubsetLoss semanticEntropyReduction; ring
/-- Optimality predicate for a transmitted evidence subset `eHat ⊆ e` maximizing the goal-oriented
semantic information bottleneck objective subject to
`IsFeasibleUplinkSelection len budget e eHat`. -/
def IsOptimalGoalOrientedSubset {Atom α : Type*} [Fintype α] [DecidableEq α] {L : ℕ}
    (cQ : α → ℝ) (Bφ : Fin L → Finset α) (atomCube : Atom → Finset α)
    (len rateCost : Finset Atom → ℝ) (budget β : ℝ) (e eHat : Finset Atom) : Prop :=
  IsFeasibleUplinkSelection len budget e eHat ∧
    ∀ e' : Finset Atom, IsFeasibleUplinkSelection len budget e e' →
      goalOrientedSubsetObjective cQ Bφ atomCube rateCost β e' ≤
        goalOrientedSubsetObjective cQ Bφ atomCube rateCost β eHat
/-- Equivalence between maximizing `goalOrientedSubsetObjective` and minimizing
`goalOrientedSubsetLoss` over all budget-feasible subsets `e' ⊆ e`. -/
theorem isOptimalGoalOrientedSubset_iff_min_loss {Atom α : Type*} [Fintype α] [DecidableEq α]
    {L : ℕ} (cQ : α → ℝ) (Bφ : Fin L → Finset α) (atomCube : Atom → Finset α)
    (len rateCost : Finset Atom → ℝ) (budget β : ℝ) (e eHat : Finset Atom) :
    IsOptimalGoalOrientedSubset cQ Bφ atomCube len rateCost budget β e eHat ↔
      IsFeasibleUplinkSelection len budget e eHat ∧
        ∀ e' : Finset Atom, IsFeasibleUplinkSelection len budget e e' →
          goalOrientedSubsetLoss cQ Bφ atomCube rateCost β eHat ≤
            goalOrientedSubsetLoss cQ Bφ atomCube rateCost β e' := by
  unfold IsOptimalGoalOrientedSubset
  refine and_congr_right fun _ ↦ forall₂_congr fun e' _ ↦ ?_
  rw [goalOrientedSubsetObjective_eq_prior_sub_loss cQ Bφ atomCube rateCost β e',
    goalOrientedSubsetObjective_eq_prior_sub_loss cQ Bφ atomCube rateCost β eHat,
    sub_le_sub_iff_left]
/-- Under `β = 0`, `eHat` is goal-oriented optimal iff it maximizes `semanticEntropyReduction`. -/
theorem isOptimalGoalOrientedSubset_zero_beta_iff_max_reduction {Atom α : Type*}
    [Fintype α] [DecidableEq α] {L : ℕ} (cQ : α → ℝ) (Bφ : Fin L → Finset α)
    (atomCube : Atom → Finset α) (len rateCost : Finset Atom → ℝ) (budget : ℝ)
    (e eHat : Finset Atom) :
    IsOptimalGoalOrientedSubset cQ Bφ atomCube len rateCost budget 0 e eHat ↔
      IsFeasibleUplinkSelection len budget e eHat ∧
        ∀ e' : Finset Atom, IsFeasibleUplinkSelection len budget e e' →
          semanticEntropyReduction cQ Bφ (subsetObservationCube atomCube e') ≤
            semanticEntropyReduction cQ Bφ (subsetObservationCube atomCube eHat) := by
  simp [IsOptimalGoalOrientedSubset, goalOrientedSubsetObjective]
/-- Under `β = 0`, `eHat` is goal-oriented optimal iff it minimizes `condSemanticContentEntropy`. -/
theorem isOptimalGoalOrientedSubset_zero_beta_iff_min_condEntropy {Atom α : Type*}
    [Fintype α] [DecidableEq α] {L : ℕ} (cQ : α → ℝ) (Bφ : Fin L → Finset α)
    (atomCube : Atom → Finset α) (len rateCost : Finset Atom → ℝ) (budget : ℝ)
    (e eHat : Finset Atom) :
    IsOptimalGoalOrientedSubset cQ Bφ atomCube len rateCost budget 0 e eHat ↔
      IsFeasibleUplinkSelection len budget e eHat ∧
        ∀ e' : Finset Atom, IsFeasibleUplinkSelection len budget e e' →
          condSemanticContentEntropy cQ Bφ (subsetObservationCube atomCube eHat) ≤
            condSemanticContentEntropy cQ Bφ (subsetObservationCube atomCube e') := by
  rw [isOptimalGoalOrientedSubset_iff_min_loss]; simp [goalOrientedSubsetLoss]
/-- Existence of an optimal transmitted evidence subset `eHat ⊆ e` whenever `len ∅ ≤ budget`. -/
theorem exists_isOptimalGoalOrientedSubset {Atom α : Type*} [Fintype α] [DecidableEq α] {L : ℕ}
    (cQ : α → ℝ) (Bφ : Fin L → Finset α) (atomCube : Atom → Finset α)
    (len rateCost : Finset Atom → ℝ) (budget β : ℝ) (e : Finset Atom)
    (h0 : len ∅ ≤ budget) :
    ∃ eHat : Finset Atom,
      IsOptimalGoalOrientedSubset cQ Bφ atomCube len rateCost budget β e eHat := by
  classical
  let feas : Finset (Finset Atom) := e.powerset.filter fun e' ↦ len e' ≤ budget
  have hempty : ∅ ∈ feas := by simp [feas, h0]
  obtain ⟨eHat, heHat, hmax⟩ :=
    Finset.exists_max_image feas (goalOrientedSubsetObjective cQ Bφ atomCube rateCost β)
      ⟨∅, hempty⟩
  rw [Finset.mem_filter, Finset.mem_powerset] at heHat
  refine ⟨eHat, heHat, fun e' he' ↦ hmax e' ?_⟩
  rw [Finset.mem_filter, Finset.mem_powerset]; exact he'

/-! ### Section VI-C: End-to-End First-Order Logic Collaborative Driving Verification -/

/-- Prior Carnap--Dirichlet Q-sentence confirmation measure at $M = 0$ prior observations. -/
def priorQConfirmation (P₁ P₂ : Type u) [Fintype P₁] [Fintype P₂] (lam : ℝ)
    (_δ : QConfig P₁ P₂) : ℝ :=
  carnapPredictiveProb (Fintype.card (QConfig P₁ P₂)) lam 0 0
/-- For `0 < lam`, `priorQConfirmation P₁ P₂ lam δ = 1 / Fintype.card (QConfig P₁ P₂)`. -/
@[simp] theorem priorQConfirmation_apply {P₁ P₂ : Type u} [Fintype P₁] [Fintype P₂] {lam : ℝ}
    (hlam : 0 < lam) (δ : QConfig P₁ P₂) :
    priorQConfirmation P₁ P₂ lam δ = 1 / (Fintype.card (QConfig P₁ P₂) : ℝ) := by
  have : Nonempty (QConfig P₁ P₂) := ⟨fun _ ↦ false⟩
  have hne : lam ≠ 0 := hlam.ne'
  have hsum0 : ∑ _j : QConfig P₁ P₂, (0 : ℕ) = 0 := by simp
  rw [priorQConfirmation,
    ← integral_eval_posteriorDirichletMeasure_eq_carnapPredictiveProb hlam
      (fun _ : QConfig P₁ P₂ ↦ 0) hsum0 δ,
    integral_eval_posteriorDirichletMeasure hlam (fun _ : QConfig P₁ P₂ ↦ 0) hsum0 δ]
  push_cast; field_simp; ring
/-- The prior Carnap--Dirichlet Q-sentence confirmation probabilities are nonnegative. -/
theorem priorQConfirmation_nonneg {P₁ P₂ : Type u} [Fintype P₁] [Fintype P₂] {lam : ℝ}
    (hlam : 0 < lam) (δ : QConfig P₁ P₂) :
    0 ≤ priorQConfirmation P₁ P₂ lam δ := by
  rw [priorQConfirmation_apply hlam]; positivity
/-- The prior Carnap--Dirichlet Q-sentence confirmation probabilities sum to `1`. -/
theorem sum_priorQConfirmation {P₁ P₂ : Type u} [Fintype P₁] [Fintype P₂] {lam : ℝ}
    (hlam : 0 < lam) :
    ∑ δ : QConfig P₁ P₂, priorQConfirmation P₁ P₂ lam δ = 1 := by
  have : Nonempty (QConfig P₁ P₂) := ⟨fun _ ↦ false⟩
  simpa [priorQConfirmation] using sum_carnapPredictiveProb hlam (fun _ : QConfig P₁ P₂ ↦ 0)
/-- Membership in `observationCube (slotLiteralFormula A b)` holds iff `δ A = b`. -/
theorem mem_observationCube_slotLiteralFormula {P₁ P₂ : Type u} [Fintype P₁] [Fintype P₂]
    (A : PredicateSlot P₁ P₂) (b : Bool) (δ : QConfig P₁ P₂) :
    δ ∈ observationCube (slotLiteralFormula A b) ↔ δ A = b := by
  have hSlot : IsSlotDetermined (slotLiteralFormula A b) := fun M₁ M₂ _ _ v₁ v₂ h ↦ by
    simp only [realize_slotLiteralFormula, ← instantiatedQConfig_eq_true_iff, h]
  rw [mem_observationCube_iff_realize_canonicalTwoEntityStructure hSlot]
  let _ : (folLanguage P₁ P₂).Structure (Fin 2) := canonicalTwoEntityStructure δ
  simp only [realize_slotLiteralFormula, ← instantiatedQConfig_eq_true_iff,
    instantiatedQConfig_canonicalTwoEntityStructure, ← Bool.eq_iff_iff]
/-- Under `priorQConfirmation P₁ P₂ lam`, `cubeLogicalProb` equals relative cube cardinality. -/
theorem cubeLogicalProb_priorQConfirmation {P₁ P₂ : Type u} [Fintype P₁] [Fintype P₂]
    {lam : ℝ} (hlam : 0 < lam) (B : Finset (QConfig P₁ P₂)) :
    cubeLogicalProb (priorQConfirmation P₁ P₂ lam) B =
      (B.card : ℝ) / (Fintype.card (QConfig P₁ P₂) : ℝ) := by
  rw [cubeLogicalProb_def]; simp [priorQConfirmation_apply hlam, div_eq_mul_inv]
/-- Under `priorQConfirmation P₁ P₂ lam`, every literal `slotLiteralFormula A b` has prior
logical probability `1 / 2`. -/
@[simp] theorem cubeLogicalProb_slotLiteralFormula {P₁ P₂ : Type u} [Fintype P₁] [Fintype P₂]
    {lam : ℝ} (hlam : 0 < lam) (A : PredicateSlot P₁ P₂) (b : Bool) :
    cubeLogicalProb (priorQConfirmation P₁ P₂ lam)
      (observationCube (slotLiteralFormula A b)) = 1 / 2 := by
  have : Nonempty (PredicateSlot P₁ P₂) := ⟨A⟩
  have hpos : 1 ≤ Fintype.card (PredicateSlot P₁ P₂) := Fintype.card_pos
  rw [cubeLogicalProb_priorQConfirmation hlam, card_observationCube_slotLiteralFormula,
    card_qConfig]
  have hpow : (2 : ℝ) ^ Fintype.card (PredicateSlot P₁ P₂) =
      (2 : ℝ) ^ (Fintype.card (PredicateSlot P₁ P₂) - 1) * 2 := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ]
  have hne : (2 : ℝ) ^ (Fintype.card (PredicateSlot P₁ P₂) - 1) ≠ 0 := by positivity
  push_cast; rw [hpow, div_mul_eq_div_div, div_self hne]
/-- Under `priorQConfirmation P₁ P₂ lam`, every `slotLiteralFormula A b` has prior content
`1 / 2`. -/
@[simp] theorem cubeContentInfo_slotLiteralFormula {P₁ P₂ : Type u} [Fintype P₁] [Fintype P₂]
    {lam : ℝ} (hlam : 0 < lam) (A : PredicateSlot P₁ P₂) (b : Bool) :
    cubeContentInfo (priorQConfirmation P₁ P₂ lam)
      (observationCube (slotLiteralFormula A b)) = 1 / 2 := by
  rw [cubeContentInfo, cubeLogicalProb_slotLiteralFormula hlam, contentInfo_half]
/-- Under `priorQConfirmation P₁ P₂ lam`, every `slotLiteralFormula A b` has prior semantic
content entropy `1 / 4`. -/
@[simp] theorem cubeSemanticContentEntropy_slotLiteralFormula {P₁ P₂ : Type u}
    [Fintype P₁] [Fintype P₂] {lam : ℝ} (hlam : 0 < lam)
    (A : PredicateSlot P₁ P₂) (b : Bool) :
    cubeSemanticContentEntropy (priorQConfirmation P₁ P₂ lam)
      (fun _ : Fin 1 ↦ observationCube (slotLiteralFormula A b)) = 1 / 4 := by
  simp [cubeSemanticContentEntropy, semanticContentEntropy, hlam]; norm_num [contentInfo]
/-- Transmitting `slotLiteralFormula A b` resolves `slotLiteralFormula A b` to conditional
semantic content entropy `0` and achieves maximum semantic entropy reduction `1 / 4`. -/
theorem semanticEntropyReduction_slotLiteralFormula_self {P₁ P₂ : Type u}
    [Fintype P₁] [Fintype P₂] {lam : ℝ} (hlam : 0 < lam)
    (A : PredicateSlot P₁ P₂) (b : Bool) :
    condSemanticContentEntropy (priorQConfirmation P₁ P₂ lam)
        (fun _ : Fin 1 ↦ observationCube (slotLiteralFormula A b))
        (observationCube (slotLiteralFormula A b)) = 0 ∧
      semanticEntropyReduction (priorQConfirmation P₁ P₂ lam)
        (fun _ : Fin 1 ↦ observationCube (slotLiteralFormula A b))
        (observationCube (slotLiteralFormula A b)) = 1 / 4 := by
  have hne : cubeLogicalProb (priorQConfirmation P₁ P₂ lam)
      (observationCube (slotLiteralFormula A b)) ≠ 0 := by
    rw [cubeLogicalProb_slotLiteralFormula hlam]; norm_num
  have hcond : condSemanticContentEntropy (priorQConfirmation P₁ P₂ lam)
      (fun _ : Fin 1 ↦ observationCube (slotLiteralFormula A b))
      (observationCube (slotLiteralFormula A b)) = 0 := by
    simp [condSemanticContentEntropy, degreeOfConfirmation_self _ _ hne, condContentInfo_self hne]
  refine ⟨hcond, ?_⟩
  rw [semanticEntropyReduction, cubeSemanticContentEntropy_slotLiteralFormula hlam, hcond, sub_zero]
/-- For `A ≠ A'`, the intersection of `observationCube (slotLiteralFormula A b)` and
`observationCube (slotLiteralFormula A' b')` has cardinality $2^{T - 2}$. -/
theorem card_inter_observationCube_slotLiteralFormula_of_ne {P₁ P₂ : Type u}
    [Fintype P₁] [Fintype P₂] {A A' : PredicateSlot P₁ P₂} (hne : A ≠ A') (b b' : Bool) :
    (observationCube (slotLiteralFormula A b) ∩
      observationCube (slotLiteralFormula A' b')).card =
        2 ^ (Fintype.card (PredicateSlot P₁ P₂) - 2) := by
  classical
  have heq :
      observationCube (slotLiteralFormula A b) ∩
        observationCube (slotLiteralFormula A' b') =
          observationCube (fixedSlotsFormula {A, A'} (fun S ↦ if S = A then b else b')) := by
    ext δ
    rw [Finset.mem_inter, mem_observationCube_slotLiteralFormula,
      mem_observationCube_slotLiteralFormula, mem_observationCube_fixedSlotsFormula]
    simp [hne.symm]
  rw [heq, card_observationCube_fixedSlots, Finset.card_pair hne]
/-- Transmitting an orthogonal literal on a distinct predicate slot `A' ≠ A` leaves confirmation at
`1 / 2` and yields `0` semantic entropy reduction, strictly less than the `1 / 4` reduction from
transmitting the relevant literal `slotLiteralFormula A b`. -/
theorem semanticEntropyReduction_slotLiteralFormula_of_ne {P₁ P₂ : Type u}
    [Fintype P₁] [Fintype P₂] {lam : ℝ} (hlam : 0 < lam)
    {A A' : PredicateSlot P₁ P₂} (hne : A ≠ A') (b b' : Bool) :
    degreeOfConfirmation (priorQConfirmation P₁ P₂ lam)
        (observationCube (slotLiteralFormula A b))
        (observationCube (slotLiteralFormula A' b')) = 1 / 2 ∧
      semanticEntropyReduction (priorQConfirmation P₁ P₂ lam)
        (fun _ : Fin 1 ↦ observationCube (slotLiteralFormula A b))
        (observationCube (slotLiteralFormula A' b')) = 0 ∧
      semanticEntropyReduction (priorQConfirmation P₁ P₂ lam)
        (fun _ : Fin 1 ↦ observationCube (slotLiteralFormula A b))
        (observationCube (slotLiteralFormula A' b')) <
      semanticEntropyReduction (priorQConfirmation P₁ P₂ lam)
        (fun _ : Fin 1 ↦ observationCube (slotLiteralFormula A b))
        (observationCube (slotLiteralFormula A b)) := by
  classical
  have hcard2 : 2 ≤ Fintype.card (PredicateSlot P₁ P₂) := by
    rw [← Finset.card_pair hne]
    exact Finset.card_le_univ ({A, A'} : Finset (PredicateSlot P₁ P₂))
  have hKne : (Fintype.card (QConfig P₁ P₂) : ℝ) ≠ 0 := by rw [card_qConfig]; positivity
  have hdeg :
      degreeOfConfirmation (priorQConfirmation P₁ P₂ lam)
        (observationCube (slotLiteralFormula A b))
        (observationCube (slotLiteralFormula A' b')) = 1 / 2 := by
    rw [degreeOfConfirmation_eq_condLogicalProb, condLogicalProb_def,
      cubeLogicalProb_priorQConfirmation hlam, cubeLogicalProb_priorQConfirmation hlam,
      div_div_div_cancel_right₀ hKne,
      card_inter_observationCube_slotLiteralFormula_of_ne hne b b',
      card_observationCube_slotLiteralFormula]
    have hpow : (2 : ℝ) ^ (Fintype.card (PredicateSlot P₁ P₂) - 1) =
        (2 : ℝ) ^ (Fintype.card (PredicateSlot P₁ P₂) - 2) * 2 := by
      have hsub : Fintype.card (PredicateSlot P₁ P₂) - 1 =
          (Fintype.card (PredicateSlot P₁ P₂) - 2) + 1 := by omega
      rw [hsub, pow_succ]
    have hnePow : (2 : ℝ) ^ (Fintype.card (PredicateSlot P₁ P₂) - 2) ≠ 0 := by positivity
    push_cast; rw [hpow, div_mul_eq_div_div, div_self hnePow]
  have hcond :
      condSemanticContentEntropy (priorQConfirmation P₁ P₂ lam)
        (fun _ : Fin 1 ↦ observationCube (slotLiteralFormula A b))
        (observationCube (slotLiteralFormula A' b')) = 1 / 4 := by
    simp [condSemanticContentEntropy, condContentInfo, hdeg]; norm_num [contentInfo]
  have hred0 :
      semanticEntropyReduction (priorQConfirmation P₁ P₂ lam)
        (fun _ : Fin 1 ↦ observationCube (slotLiteralFormula A b))
        (observationCube (slotLiteralFormula A' b')) = 0 := by
    rw [semanticEntropyReduction, cubeSemanticContentEntropy_slotLiteralFormula hlam, hcond,
      sub_self]
  refine ⟨hdeg, hred0, ?_⟩
  rw [hred0, (semanticEntropyReduction_slotLiteralFormula_self hlam A b).2]; norm_num
/-- Under homogeneous existence dials `r`, the prior probability of a First-Order Logic universal
rule forbidding a fixed-slots pattern on `Z` equals $(1 - r)^{2^{T - |\mathcal{Z}|}}$. -/
theorem generalizationPriorProb_forbiddenSet_not_fixedSlotsFormula {P₁ P₂ : Type u}
    [Fintype P₁] [Fintype P₂] (Z : Finset (PredicateSlot P₁ P₂))
    (pattern : PredicateSlot P₁ P₂ → Bool) (r : ℝ) :
    generalizationPriorProb (fun _ : QConfig P₁ P₂ ↦ r)
      (forbiddenSet (fixedSlotsFormula Z pattern).not) =
        (1 - r) ^ (2 ^ (Fintype.card (PredicateSlot P₁ P₂) - Z.card)) := by
  rw [generalizationPriorProb_const, card_forbiddenSet_not_fixedSlotsFormula]
/-- Averaging the homogeneous prior probability of a First-Order Logic universal rule forbidding a
fixed-slots pattern on `Z` against a `Beta(a, b)` prior on `r` yields the Beta-function ratio
$B(a, b + 2^{T - |\mathcal{Z}|}) / B(a, b)$. -/
theorem integral_generalizationPriorProb_forbiddenSet_not_fixedSlotsFormula {P₁ P₂ : Type u}
    [Fintype P₁] [Fintype P₂] (Z : Finset (PredicateSlot P₁ P₂))
    (pattern : PredicateSlot P₁ P₂ → Bool) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ r, generalizationPriorProb (fun _ : QConfig P₁ P₂ ↦ r)
      (forbiddenSet (fixedSlotsFormula Z pattern).not) ∂betaMeasure a b =
        beta a (b + (2 ^ (Fintype.card (PredicateSlot P₁ P₂) - Z.card) : ℕ)) / beta a b := by
  rw [integral_generalizationPriorProb_const_beta ha hb, card_forbiddenSet_not_fixedSlotsFormula]

end Papers.arxiv_2608_00878

end
