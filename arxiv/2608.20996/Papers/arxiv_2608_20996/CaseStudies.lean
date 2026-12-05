module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Blekanov I., Gubar E., Fan X., "Bridging
   Semantics and Behavior: An Agent-Based Evolutionary Model of Topic Competition with
   BERTopic", arXiv:2608.20996 (v1), https://arxiv.org/abs/2608.20996v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.GameTheory.EvolutionaryGame.ImitationDynamics
public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2608_20996.MovingAverage
public import Papers.arxiv_2608_20996.PostPayoff
public import Papers.arxiv_2608_20996.TopicDynamics

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Empirical Climate-Discourse Case Studies and Corpus-to-Markov Instantiations

Formalization of the experimental parameter regimes, partitioned finite-agent initial populations,
exact post-decile corpus realizations, payoff matrix identities, crossover sensitivity thresholds,
and 52-step evolutionary Markov trajectory instantiations for the October 2024 and December 2024
climate-discourse case studies in Blekanov, Gubar, and Fan, *Bridging Semantics and Behavior: An
Agent-Based Evolutionary Model of Topic Competition with BERTopic* (`arXiv:2608.20996v1`).

Specifically, this module establishes:

1. **Experimental behavioral parameters and 3-topic partitioned populations**: bounded-rationality
   exploration noise `defaultNoise = 4 / 10`, tested strategy revision rates `revLow = 3 / 100`,
   `revMid = 6 / 100`, `revHigh = 12 / 100`, analytical headcount identities for arbitrary
   three-block initial configurations `threeTopicInitConfig N n₀ n₁` with `n₀ + n₁ + n₂ = N`, and
   exact specializations to the 310-agent October profile `octInitConfig` (`[249, 34, 27]`) and the
   340-agent December profile `decInitConfig` (`[250, 58, 32]`).
2. **Case Study 1 (October 2024 dataset, 20,556 posts, 310 agents)**: base payoffs `octPayoff1`,
   exact identity between `additiveTopicMatrix octPayoff1` and the published $3 \times 3$ baseline
   matrix `octBaselineMatrixEq6`, repost-heavy weighted payoffs `octPayoff2` with strict universal
   increase and persistent minimality of Topic 1, an explicit 20,556-post `PostRanks` corpus
   `octCorpus` matching both unweighted and repost-heavy reported payoffs within $5 \times 10^{-7}$
   (6-decimal rounding accuracy), evaluation of the mixed-encounter crossover threshold
   `crossoverAlpha octPayoff1 0 2 2 1 = 591987 / 616698 ∈ (0.95, 0.96)` and open-chamber Markov
   constancy across `[3 / 10, 4 / 10]`, non-symmetry at `α ∈ {3 / 10, 4 / 10}`, and the 310-agent
   52-step expected trajectory `octSimulatedShareTrajectory` together with Moving Average simplex
   preservation (`W ∈ {4, 5, 7}`), one-step positivity, and exact equivalence between
   `octBaselineMatrixEq6` and `weightedTopicMatrix (1 / 2) octPayoff1`.
3. **Case Study 2 (December 2024 dataset, 11,459 posts, 340 agents)**: base payoffs `decPayoff`,
   seasonal top-topic reversal (`octPayoff1 0 < octPayoff1 2` versus `decPayoff 2 < decPayoff 0`)
   with persistent minimality of Topic 1 across both seasons, an explicit 11,459-post `PostRanks`
   corpus `decCorpus` matching reported payoffs within $5 \times 10^{-7}$, and the 340-agent
   evolutionary trajectory `decSimulatedShareTrajectory` proving one-step positivity, raw and
   smoothed simplex preservation, and exact transition-kernel and multi-step trajectory coincidence
   between the December empirical optimum `α = 1 / 2` and the additive baseline
   `additiveTopicMatrix decPayoff`.

## Main declarations

* **Experimental parameters and partitioned initial populations**:
  `Papers.arxiv_2608_20996.defaultNoise`, `Papers.arxiv_2608_20996.revLow`,
  `Papers.arxiv_2608_20996.revMid`, `Papers.arxiv_2608_20996.revHigh`,
  `Papers.arxiv_2608_20996.threeTopicInitConfig`,
  `Papers.arxiv_2608_20996.strategyCount_threeTopicInitConfig_zero`,
  `Papers.arxiv_2608_20996.strategyCount_threeTopicInitConfig_one`,
  `Papers.arxiv_2608_20996.strategyCount_threeTopicInitConfig_two`,
  `Papers.arxiv_2608_20996.octInitConfig`,
  `Papers.arxiv_2608_20996.strategyCount_octInitConfig`,
  `Papers.arxiv_2608_20996.populationShare_octInitConfig`,
  `Papers.arxiv_2608_20996.not_isSymmetricProfile_octInitConfig`,
  `Papers.arxiv_2608_20996.decInitConfig`,
  `Papers.arxiv_2608_20996.strategyCount_decInitConfig`,
  `Papers.arxiv_2608_20996.populationShare_decInitConfig`,
  `Papers.arxiv_2608_20996.not_isSymmetricProfile_decInitConfig`.
* **Case Study 1 (October 2024 dataset)**:
  `Papers.arxiv_2608_20996.octTopicCount`, `Papers.arxiv_2608_20996.octPayoff1`,
  `Papers.arxiv_2608_20996.octBaselineMatrixEq6`,
  `Papers.arxiv_2608_20996.additiveTopicMatrix_octPayoff1_eq_eq6`,
  `Papers.arxiv_2608_20996.octPayoff2`,
  `Papers.arxiv_2608_20996.octPayoff1_lt_octPayoff2`,
  `Papers.arxiv_2608_20996.octPayoff2_strict_order`,
  `Papers.arxiv_2608_20996.octTopicFinset`, `Papers.arxiv_2608_20996.octCorpus`,
  `Papers.arxiv_2608_20996.abs_topicPayoff_octCorpus_sub_octPayoff1_lt`,
  `Papers.arxiv_2608_20996.abs_weightedTopicPayoff_octCorpus_sub_octPayoff2_lt`,
  `Papers.arxiv_2608_20996.topicPayoff_octCorpus_lt_repost_heavy`,
  `Papers.arxiv_2608_20996.weightedTopicPayoff_octCorpus_strict_order`,
  `Papers.arxiv_2608_20996.crossoverAlpha_octPayoff1_zero_two_two_one`,
  `Papers.arxiv_2608_20996.octPayoff1_encounter_reversal`,
  `Papers.arxiv_2608_20996.imitationStepPMF_octPayoff1_three_tenths_eq_four_tenths`,
  `Papers.arxiv_2608_20996.octSimulatedShareTrajectory`,
  `Papers.arxiv_2608_20996.octSimulatedShareTrajectory_weighted_half_eq_baseline`,
  `Papers.arxiv_2608_20996.smoothed_octSimulatedShareTrajectory_weighted_half_eq_baseline`.
* **Case Study 2 (December 2024 dataset)**:
  `Papers.arxiv_2608_20996.decTopicCount`, `Papers.arxiv_2608_20996.decPayoff`,
  `Papers.arxiv_2608_20996.decPayoff_strict_order`,
  `Papers.arxiv_2608_20996.seasonal_top_topic_reversal`,
  `Papers.arxiv_2608_20996.decTopicFinset`, `Papers.arxiv_2608_20996.decCorpus`,
  `Papers.arxiv_2608_20996.abs_topicPayoff_decCorpus_sub_decPayoff_lt`,
  `Papers.arxiv_2608_20996.decSimulatedShareTrajectory`,
  `Papers.arxiv_2608_20996.imitationStepPMF_decPayoff_weighted_half_eq_additive`,
  `Papers.arxiv_2608_20996.imitationTrajectoryPMF_decPayoff_weighted_half_eq_additive`,
  `Papers.arxiv_2608_20996.decSimulatedShareTrajectory_weighted_half_eq_additive`,
  `Papers.arxiv_2608_20996.smoothed_decSimulatedShareTrajectory_weighted_half_eq_additive`.

## Source correspondence

Source file: `cas-sc-template.tex`:

* Section 3.5 (`\label{Method}`, lines 383–390) and Section 4.1 (`\label{Experiments}`,
  lines 404–412, noise `0.4`, revision rates `{0.03, 0.06, 0.12}`, 310-agent `[249, 34, 27]` and
  340-agent `[250, 58, 32]` initializations): `defaultNoise`, `revLow`, `revMid`, `revHigh`,
  `threeTopicInitConfig`, `octInitConfig`, `decInitConfig`, `strategyCount_octInitConfig`,
  `populationShare_octInitConfig`, `strategyCount_decInitConfig`, `populationShare_decInitConfig`.
* Section 4.2.1 (`\label{tab:subtopic_summary}`, lines 420–458) and Section 4.2.2
  (`\label{eq:baseline_payoff_matrix}`, lines 460–516): `octTopicCount`, `octPayoff1`,
  `octBaselineMatrixEq6`, `additiveTopicMatrix_octPayoff1_eq_eq6`, `octTopicFinset`, `octCorpus`,
  `abs_topicPayoff_octCorpus_sub_octPayoff1_lt`, `octSimulatedShareTrajectory`,
  `isProbDist_octSimulatedShareTrajectory`, `isProbDist_smoothed_octSimulatedShareTrajectory`.
* Section 4.2.3 (`\label{tab:alpha_original_results}`,
  lines 518–610) and Section 4.4 (`\label{tab:payoff_weighting_comparison}`, lines 768–820):
  `octPayoff2`, `octPayoff1_lt_octPayoff2`, `octPayoff2_strict_order`,
  `abs_weightedTopicPayoff_octCorpus_sub_octPayoff2_lt`, `topicPayoff_octCorpus_lt_repost_heavy`,
  `weightedTopicPayoff_octCorpus_strict_order`, `crossoverAlpha_octPayoff1_zero_two_two_one`,
  `octPayoff1_encounter_reversal`, `not_isSymm_weightedTopicMatrix_octPayoff1_three_tenths`,
  `not_isSymm_weightedTopicMatrix_octPayoff1_four_tenths`,
  `imitationStepPMF_octPayoff1_three_tenths_eq_four_tenths`,
  `octSimulatedShareTrajectory_weighted_half_eq_baseline`,
  `smoothed_octSimulatedShareTrajectory_weighted_half_eq_baseline`.
* Section 4.3 (`\label{tab:subtopic_summary_december}`, lines 612–767): `decTopicCount`,
  `decPayoff`,
  `decPayoff_strict_order`, `seasonal_top_topic_reversal`, `decTopicFinset`, `decCorpus`,
  `abs_topicPayoff_decCorpus_sub_decPayoff_lt`, `decSimulatedShareTrajectory`,
  `imitationStepPMF_decPayoff_weighted_half_eq_additive`,
  `imitationTrajectoryPMF_decPayoff_weighted_half_eq_additive`,
  `decSimulatedShareTrajectory_weighted_half_eq_additive`,
  `smoothed_decSimulatedShareTrajectory_weighted_half_eq_additive`.

## Formalization Notes

None.
-/

@[expose] public section

open PaperLib
open scoped BigOperators Matrix

namespace Papers.arxiv_2608_20996

/-! ### 1. Experimental behavioral parameters and 3-topic partitioned agent populations -/

section ExperimentalParameters

/-- Standard bounded-rationality behavioral noise parameter $\eta = 4 / 10$ (`0.4`). -/
noncomputable def defaultNoise : ℝ := 4 / 10

/-- Definitional unfolding of `defaultNoise`. -/
theorem defaultNoise_def : defaultNoise = 4 / 10 := rfl

/-- `defaultNoise` is strictly positive. -/
theorem defaultNoise_pos : 0 < defaultNoise := by
  rw [defaultNoise_def]
  norm_num

/-- `defaultNoise` is strictly less than $1$. -/
theorem defaultNoise_lt_one : defaultNoise < 1 := by
  rw [defaultNoise_def]
  norm_num

/-- `defaultNoise` lies in the closed probability interval $[0, 1]$. -/
theorem defaultNoise_mem_Icc : defaultNoise ∈ Set.Icc 0 1 :=
  ⟨defaultNoise_pos.le, defaultNoise_lt_one.le⟩

/-- Low-frequency strategy revision probability $\rho_{\mathrm{low}} = 3 / 100$ (`0.03`). -/
noncomputable def revLow : ℝ := 3 / 100

/-- Definitional unfolding of `revLow`. -/
theorem revLow_def : revLow = 3 / 100 := rfl

/-- `revLow` is strictly positive. -/
theorem revLow_pos : 0 < revLow := by
  rw [revLow_def]
  norm_num

/-- `revLow` lies in the closed probability interval $[0, 1]$. -/
theorem revLow_mem_Icc : revLow ∈ Set.Icc 0 1 := by
  rw [revLow_def, Set.mem_Icc]
  norm_num

/-- Mid-frequency strategy revision probability $\rho_{\mathrm{mid}} = 6 / 100$ (`0.06`). -/
noncomputable def revMid : ℝ := 6 / 100

/-- Definitional unfolding of `revMid`. -/
theorem revMid_def : revMid = 6 / 100 := rfl

/-- `revMid` is strictly positive. -/
theorem revMid_pos : 0 < revMid := by
  rw [revMid_def]
  norm_num

/-- `revMid` lies in the closed probability interval $[0, 1]$. -/
theorem revMid_mem_Icc : revMid ∈ Set.Icc 0 1 := by
  rw [revMid_def, Set.mem_Icc]
  norm_num

/-- High-frequency strategy revision probability $\rho_{\mathrm{high}} = 12 / 100$ (`0.12`). -/
noncomputable def revHigh : ℝ := 12 / 100

/-- Definitional unfolding of `revHigh`. -/
theorem revHigh_def : revHigh = 12 / 100 := rfl

/-- `revHigh` is strictly positive. -/
theorem revHigh_pos : 0 < revHigh := by
  rw [revHigh_def]
  norm_num

/-- `revHigh` lies in the closed probability interval $[0, 1]$. -/
theorem revHigh_mem_Icc : revHigh ∈ Set.Icc 0 1 := by
  rw [revHigh_def, Set.mem_Icc]
  norm_num

/-- Strict ordering $0 < \rho_{\mathrm{low}} < \rho_{\mathrm{mid}} < \rho_{\mathrm{high}}$ across
the three tested revision probabilities. -/
theorem revLow_lt_revMid_lt_revHigh :
    0 < revLow ∧ revLow < revMid ∧ revMid < revHigh := by
  rw [revLow_def, revMid_def, revHigh_def]
  norm_num

end ExperimentalParameters

section PartitionedPopulations

/-- Contiguous three-topic initial agent assignment on `Fin N`, assigning topic `0` to indices
`[0, n₀)`, topic `1` to `[n₀, n₀ + n₁)`, and topic `2` to `[n₀ + n₁, N)`. -/
def threeTopicInitConfig (N n₀ n₁ : ℕ) (i : Fin N) : Fin 3 :=
  if i.val < n₀ then 0 else if i.val < n₀ + n₁ then 1 else 2

/-- Function-level definitional expansion of `threeTopicInitConfig`. -/
theorem threeTopicInitConfig_def (N n₀ n₁ : ℕ) :
    threeTopicInitConfig N n₀ n₁ =
      fun i : Fin N ↦ if i.val < n₀ then 0 else if i.val < n₀ + n₁ then 1 else 2 :=
  rfl

@[simp, grind =]
theorem threeTopicInitConfig_apply (N n₀ n₁ : ℕ) (i : Fin N) :
    threeTopicInitConfig N n₀ n₁ i =
      if i.val < n₀ then 0 else if i.val < n₀ + n₁ then 1 else 2 :=
  rfl

private lemma card_filter_val_lt {N m : ℕ} (hm : m ≤ N) :
    (Finset.univ.filter fun i : Fin N ↦ i.val < m).card = m := by
  rw [← Fintype.card_coe]
  let e : {i : Fin N // i ∈ Finset.univ.filter fun i : Fin N ↦ i.val < m} ≃ Fin m :=
    { toFun := fun x ↦ ⟨x.1.val, (Finset.mem_filter.mp x.2).2⟩
      invFun := fun j ↦ ⟨⟨j.val, lt_of_lt_of_le j.isLt hm⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩⟩
      left_inv := fun x ↦ by ext; rfl
      right_inv := fun j ↦ by ext; rfl }
  exact (Fintype.card_congr e).trans (Fintype.card_fin m)

private lemma card_filter_val_Ico {N a b : ℕ} (hab : a + b ≤ N) :
    (Finset.univ.filter fun i : Fin N ↦ a ≤ i.val ∧ i.val < a + b).card = b := by
  rw [← Fintype.card_coe]
  let e : {i : Fin N // i ∈ Finset.univ.filter fun i : Fin N ↦ a ≤ i.val ∧ i.val < a + b} ≃
      Fin b :=
    { toFun := fun x ↦ ⟨x.1.val - a, by
        have hx := (Finset.mem_filter.mp x.2).2
        omega⟩
      invFun := fun j ↦ ⟨⟨a + j.val, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩⟩
      left_inv := fun x ↦ by
        ext
        have hx := (Finset.mem_filter.mp x.2).2
        dsimp
        omega
      right_inv := fun j ↦ by
        ext
        dsimp
        omega }
  exact (Fintype.card_congr e).trans (Fintype.card_fin b)

/-- Analytical headcount of topic `0` under `threeTopicInitConfig N n₀ n₁` whenever
`n₀ + n₁ + n₂ = N`. -/
theorem strategyCount_threeTopicInitConfig_zero {N n₀ n₁ n₂ : ℕ} (hN : n₀ + n₁ + n₂ = N) :
    GameTheory.strategyCount (threeTopicInitConfig N n₀ n₁) 0 = n₀ := by
  rw [GameTheory.strategyCount_def]
  have hcongr :
      (Finset.univ.filter fun i : Fin N ↦ threeTopicInitConfig N n₀ n₁ i = 0) =
        Finset.univ.filter fun i : Fin N ↦ i.val < n₀ := by
    refine Finset.filter_congr fun i _ ↦ ?_
    rw [threeTopicInitConfig_apply]
    split_ifs with h0
    · exact iff_of_true rfl h0
    · exact iff_of_false (fun h ↦ nomatch h) h0
    · exact iff_of_false (fun h ↦ nomatch h) h0
  rw [hcongr]
  exact card_filter_val_lt (by omega)

/-- Analytical headcount of topic `1` under `threeTopicInitConfig N n₀ n₁` whenever
`n₀ + n₁ + n₂ = N`. -/
theorem strategyCount_threeTopicInitConfig_one {N n₀ n₁ n₂ : ℕ} (hN : n₀ + n₁ + n₂ = N) :
    GameTheory.strategyCount (threeTopicInitConfig N n₀ n₁) 1 = n₁ := by
  rw [GameTheory.strategyCount_def]
  have hcongr :
      (Finset.univ.filter fun i : Fin N ↦ threeTopicInitConfig N n₀ n₁ i = 1) =
        Finset.univ.filter fun i : Fin N ↦ n₀ ≤ i.val ∧ i.val < n₀ + n₁ := by
    refine Finset.filter_congr fun i _ ↦ ?_
    rw [threeTopicInitConfig_apply]
    split_ifs with h0 h1
    · exact iff_of_false (fun h ↦ nomatch h) (by omega)
    · exact iff_of_true rfl ⟨by omega, h1⟩
    · exact iff_of_false (fun h ↦ nomatch h) (by omega)
  rw [hcongr]
  exact card_filter_val_Ico (by omega)

/-- Analytical headcount of topic `2` under `threeTopicInitConfig N n₀ n₁` whenever
`n₀ + n₁ + n₂ = N`. -/
theorem strategyCount_threeTopicInitConfig_two {N n₀ n₁ n₂ : ℕ} (hN : n₀ + n₁ + n₂ = N) :
    GameTheory.strategyCount (threeTopicInitConfig N n₀ n₁) 2 = n₂ := by
  rw [GameTheory.strategyCount_def]
  have hcongr :
      (Finset.univ.filter fun i : Fin N ↦ threeTopicInitConfig N n₀ n₁ i = 2) =
        Finset.univ.filter fun i : Fin N ↦ n₀ + n₁ ≤ i.val ∧ i.val < (n₀ + n₁) + n₂ := by
    refine Finset.filter_congr fun i _ ↦ ?_
    have hi := i.isLt
    rw [threeTopicInitConfig_apply]
    split_ifs with h0 h1
    · exact iff_of_false (fun h ↦ nomatch h) (by omega)
    · exact iff_of_false (fun h ↦ nomatch h) (by omega)
    · exact iff_of_true rfl ⟨by omega, by omega⟩
  rw [hcongr]
  exact card_filter_val_Ico (by omega)

/-- Whenever both `n₀` and `n₁ + n₂` are positive (`n₀ + n₁ + n₂ = N`), `threeTopicInitConfig` is
not a symmetric (monomorphic) strategy profile. -/
theorem not_isSymmetricProfile_threeTopicInitConfig {N n₀ n₁ n₂ : ℕ} (hN : n₀ + n₁ + n₂ = N)
    (hn₀ : 0 < n₀) (hrest : 0 < n₁ + n₂) :
    ¬ GameTheory.IsSymmetricProfile (threeTopicInitConfig N n₀ n₁) := by
  rw [GameTheory.isSymmetricProfile_iff]
  intro hsym
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨n₀, by omega⟩
  have h := hsym i₀ i₁
  simp only [threeTopicInitConfig_apply, i₀, i₁, hn₀, ↓reduceIte, lt_self_iff_false] at h
  split_ifs at h with hlt
  · exact nomatch h
  · exact nomatch h

/-- Initial 310-agent population profile `[249, 34, 27]` for the October 2024 climate-change
dataset. -/
def octInitConfig : Fin 310 → Fin 3 :=
  threeTopicInitConfig 310 249 34

/-- Definitional unfolding of `octInitConfig`. -/
theorem octInitConfig_def : octInitConfig = threeTopicInitConfig 310 249 34 := rfl

@[simp, grind =]
theorem octInitConfig_apply (i : Fin 310) :
    octInitConfig i = threeTopicInitConfig 310 249 34 i := rfl

/-- Exact strategy headcounts `(249, 34, 27)` of the 310-agent October initial configuration. -/
theorem strategyCount_octInitConfig :
    GameTheory.strategyCount octInitConfig 0 = 249 ∧
      GameTheory.strategyCount octInitConfig 1 = 34 ∧
      GameTheory.strategyCount octInitConfig 2 = 27 := by
  rw [octInitConfig_def]
  exact ⟨strategyCount_threeTopicInitConfig_zero (n₂ := 27) (by omega),
    strategyCount_threeTopicInitConfig_one (n₂ := 27) (by omega),
    strategyCount_threeTopicInitConfig_two (n₂ := 27) (by omega)⟩

/-- Exact initial empirical topic shares `(249 / 310, 34 / 310, 27 / 310)` for the 310-agent
October population. -/
theorem populationShare_octInitConfig :
    GameTheory.populationShare octInitConfig 0 = 249 / 310 ∧
      GameTheory.populationShare octInitConfig 1 = 34 / 310 ∧
      GameTheory.populationShare octInitConfig 2 = 27 / 310 := by
  obtain ⟨h0, h1, h2⟩ := strategyCount_octInitConfig
  simp only [GameTheory.populationShare_def, h0, h1, h2, Fintype.card_fin]
  norm_num

/-- The initial empirical topic share vector of `octInitConfig` is a probability distribution on
`Fin 3`. -/
theorem isProbDist_populationShare_octInitConfig :
    ProbabilityTheory.IsProbDist (GameTheory.populationShare octInitConfig) :=
  GameTheory.isProbDist_populationShare octInitConfig

/-- The 310-agent October initial profile `octInitConfig` is heterogeneous (not symmetric). -/
theorem not_isSymmetricProfile_octInitConfig :
    ¬ GameTheory.IsSymmetricProfile octInitConfig := by
  rw [octInitConfig_def]
  exact not_isSymmetricProfile_threeTopicInitConfig (n₂ := 27) (by omega) (by omega) (by omega)

/-- Initial 340-agent population profile `[250, 58, 32]` for the December 2024 climate-change
dataset. -/
def decInitConfig : Fin 340 → Fin 3 :=
  threeTopicInitConfig 340 250 58

/-- Definitional unfolding of `decInitConfig`. -/
theorem decInitConfig_def : decInitConfig = threeTopicInitConfig 340 250 58 := rfl

@[simp, grind =]
theorem decInitConfig_apply (i : Fin 340) :
    decInitConfig i = threeTopicInitConfig 340 250 58 i := rfl

/-- Exact strategy headcounts `(250, 58, 32)` of the 340-agent December initial configuration. -/
theorem strategyCount_decInitConfig :
    GameTheory.strategyCount decInitConfig 0 = 250 ∧
      GameTheory.strategyCount decInitConfig 1 = 58 ∧
      GameTheory.strategyCount decInitConfig 2 = 32 := by
  rw [decInitConfig_def]
  exact ⟨strategyCount_threeTopicInitConfig_zero (n₂ := 32) (by omega),
    strategyCount_threeTopicInitConfig_one (n₂ := 32) (by omega),
    strategyCount_threeTopicInitConfig_two (n₂ := 32) (by omega)⟩

/-- Exact initial empirical topic shares `(250 / 340, 58 / 340, 32 / 340)` for the 340-agent
December population. -/
theorem populationShare_decInitConfig :
    GameTheory.populationShare decInitConfig 0 = 250 / 340 ∧
      GameTheory.populationShare decInitConfig 1 = 58 / 340 ∧
      GameTheory.populationShare decInitConfig 2 = 32 / 340 := by
  obtain ⟨h0, h1, h2⟩ := strategyCount_decInitConfig
  simp only [GameTheory.populationShare_def, h0, h1, h2, Fintype.card_fin]
  norm_num

/-- The initial empirical topic share vector of `decInitConfig` is a probability distribution on
`Fin 3`. -/
theorem isProbDist_populationShare_decInitConfig :
    ProbabilityTheory.IsProbDist (GameTheory.populationShare decInitConfig) :=
  GameTheory.isProbDist_populationShare decInitConfig

/-- The 340-agent December initial profile `decInitConfig` is heterogeneous (not symmetric). -/
theorem not_isSymmetricProfile_decInitConfig :
    ¬ GameTheory.IsSymmetricProfile decInitConfig := by
  rw [decInitConfig_def]
  exact not_isSymmetricProfile_threeTopicInitConfig (n₂ := 32) (by omega) (by omega) (by omega)

end PartitionedPopulations

/-! ### Private helpers for disjoint Sigma-indexed post corpora -/

section SigmaCorpusHelpers

private lemma card_map_sigmaMk {S : Type*} (counts : S → ℕ) (i : S) :
    (Finset.univ.map (Function.Embedding.sigmaMk i) : Finset (Σ j : S, Fin (counts j))).card =
      counts i := by
  rw [Finset.card_map, Finset.card_univ, Fintype.card_fin]

private lemma nonempty_map_sigmaMk {S : Type*} {counts : S → ℕ} {i : S} (hi : 0 < counts i) :
    (Finset.univ.map (Function.Embedding.sigmaMk i) :
      Finset (Σ j : S, Fin (counts j))).Nonempty := by
  rw [← Finset.card_pos, card_map_sigmaMk]
  exact hi

private lemma disjoint_map_sigmaMk {S : Type*} (counts : S → ℕ) {i j : S} (hij : i ≠ j) :
    Disjoint
      (Finset.univ.map (Function.Embedding.sigmaMk i) : Finset (Σ k : S, Fin (counts k)))
      (Finset.univ.map (Function.Embedding.sigmaMk j)) := by
  rw [Finset.disjoint_left]
  intro p hp₁ hp₂
  rcases Finset.mem_map.mp hp₁ with ⟨_, _, rfl⟩
  rcases Finset.mem_map.mp hp₂ with ⟨_, _, heq⟩
  exact hij (congrArg Sigma.fst heq).symm

private lemma biUnion_map_sigmaMk {S : Type*} [Fintype S] [DecidableEq S] (counts : S → ℕ) :
    Finset.univ.biUnion
      (fun i : S ↦
        (Finset.univ.map (Function.Embedding.sigmaMk i) : Finset (Σ j : S, Fin (counts j)))) =
      Finset.univ := by
  ext ⟨i, k⟩
  simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_map,
    Function.Embedding.sigmaMk_apply, true_and, iff_true]
  exact ⟨i, k, rfl⟩

private lemma topicPayoff_map_sigmaMk {S : Type*} (counts : S → ℕ)
    (slices : ∀ i : S, Fin (counts i) → PostRanks) (i : S) :
    topicPayoff (Finset.univ.map (Function.Embedding.sigmaMk i))
        (fun p : Σ j : S, Fin (counts j) ↦ slices p.1 p.2) =
      topicPayoff Finset.univ (slices i) := by
  rw [topicPayoff_def, topicPayoff_def, Finset.sum_map, Finset.card_map]
  rfl

private lemma weightedTopicPayoff_map_sigmaMk {S : Type*} (β γ δ : ℝ) (counts : S → ℕ)
    (slices : ∀ i : S, Fin (counts i) → PostRanks) (i : S) :
    weightedTopicPayoff β γ δ (Finset.univ.map (Function.Embedding.sigmaMk i))
        (fun p : Σ j : S, Fin (counts j) ↦ slices p.1 p.2) =
      weightedTopicPayoff β γ δ Finset.univ (slices i) := by
  rw [weightedTopicPayoff_def, weightedTopicPayoff_def, Finset.sum_map, Finset.card_map]
  rfl

end SigmaCorpusHelpers

/-! ### 2. Case Study 1: October 2024 Climate Change Dataset -/

section OctoberCaseStudy

/-- Topic post counts `![12413, 4191, 3952]` across Temperature changes (`0`), Air pollution (`1`),
and Extreme weather (`2`) in the October 2024 dataset. -/
def octTopicCount : Fin 3 → ℕ := ![12413, 4191, 3952]

/-- Definitional unfolding of `octTopicCount`. -/
theorem octTopicCount_def : octTopicCount = ![12413, 4191, 3952] := rfl

@[simp, grind =]
theorem octTopicCount_zero : octTopicCount 0 = 12413 := rfl

@[simp, grind =]
theorem octTopicCount_one : octTopicCount 1 = 4191 := rfl

@[simp, grind =]
theorem octTopicCount_two : octTopicCount 2 = 3952 := rfl

/-- Every topic in the October 2024 dataset contains strictly more than zero posts. -/
theorem octTopicCount_pos (i : Fin 3) : 0 < octTopicCount i := by
  fin_cases i <;> simp

/-- Total number of classified posts in the October 2024 corpus equals `20556`. -/
theorem sum_octTopicCount : ∑ i : Fin 3, octTopicCount i = 20556 := by
  rw [Fin.sum_univ_three]
  simp

/-- Equal-weight base topic payoffs `(2.085529, 1.518253, 2.110240)` reported for the October 2024
climate-change dataset. -/
noncomputable def octPayoff1 : Fin 3 → ℝ :=
  ![2085529 / 1000000, 1518253 / 1000000, 2110240 / 1000000]

/-- Definitional unfolding of `octPayoff1`. -/
theorem octPayoff1_def :
    octPayoff1 = ![2085529 / 1000000, 1518253 / 1000000, 2110240 / 1000000] := rfl

/-- Every reported October base payoff `octPayoff1 i` lies in $[1, 10]$. -/
theorem octPayoff1_mem_Icc_one_ten (i : Fin 3) : octPayoff1 i ∈ Set.Icc 1 10 := by
  fin_cases i <;> norm_num [octPayoff1_def, Set.mem_Icc]

/-- Strict base-payoff ordering `octPayoff1 1 < octPayoff1 0 < octPayoff1 2`: Air pollution (`1`)
is least influential and Extreme weather (`2`) is most influential in October 2024. -/
theorem octPayoff1_strict_order :
    octPayoff1 1 < octPayoff1 0 ∧ octPayoff1 0 < octPayoff1 2 := by
  norm_num [octPayoff1_def]

/-- Topic `2` strictly dominates every other topic in intrinsic base payoff during October 2024. -/
theorem octPayoff1_dominant_two (s : Fin 3) (hs : s ≠ 2) : octPayoff1 s < octPayoff1 2 := by
  obtain ⟨h10, h02⟩ := octPayoff1_strict_order
  fin_cases s
  · exact h02
  · exact h10.trans h02
  · exact absurd rfl hs

/-- Explicit $3 \times 3$ additive baseline payoff matrix reported for the October 2024 dataset. -/
noncomputable def octBaselineMatrixEq6 : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of
    ![![4171058 / 1000000, 3603782 / 1000000, 4195769 / 1000000],
      ![3603782 / 1000000, 3036506 / 1000000, 3628493 / 1000000],
      ![4195769 / 1000000, 3628493 / 1000000, 4220480 / 1000000]]

/-- Definitional unfolding of `octBaselineMatrixEq6`. -/
theorem octBaselineMatrixEq6_def :
    octBaselineMatrixEq6 =
      Matrix.of
        ![![4171058 / 1000000, 3603782 / 1000000, 4195769 / 1000000],
          ![3603782 / 1000000, 3036506 / 1000000, 3628493 / 1000000],
          ![4195769 / 1000000, 3628493 / 1000000, 4220480 / 1000000]] :=
  rfl

/-- Exact matrix identity between `additiveTopicMatrix octPayoff1` and `octBaselineMatrixEq6`. -/
theorem additiveTopicMatrix_octPayoff1_eq_eq6 :
    additiveTopicMatrix octPayoff1 = octBaselineMatrixEq6 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [additiveTopicMatrix_apply, octPayoff1_def, octBaselineMatrixEq6_def]

/-- `octBaselineMatrixEq6` is symmetric. -/
theorem isSymm_octBaselineMatrixEq6 : octBaselineMatrixEq6.IsSymm := by
  rw [← additiveTopicMatrix_octPayoff1_eq_eq6]
  exact isSymm_additiveTopicMatrix octPayoff1

/-- Every entry of `octBaselineMatrixEq6` lies in $[2, 20]$. -/
theorem octBaselineMatrixEq6_mem_Icc_two_twenty (i j : Fin 3) :
    octBaselineMatrixEq6 i j ∈ Set.Icc 2 20 := by
  rw [← additiveTopicMatrix_octPayoff1_eq_eq6]
  have h := additiveTopicMatrix_mem_Icc
    (octPayoff1_mem_Icc_one_ten i) (octPayoff1_mem_Icc_one_ten j)
  rw [Set.mem_Icc] at h ⊢
  exact ⟨by linarith, by linarith⟩

/-- Repost-heavy interaction-weighted topic payoffs `(3.254209, 2.425714, 3.327851)` under
$(\beta, \gamma, \delta) = (1, 3 / 2, 5 / 2)$ for the October 2024 dataset. -/
noncomputable def octPayoff2 : Fin 3 → ℝ :=
  ![3254209 / 1000000, 2425714 / 1000000, 3327851 / 1000000]

/-- Definitional unfolding of `octPayoff2`. -/
theorem octPayoff2_def :
    octPayoff2 = ![3254209 / 1000000, 2425714 / 1000000, 3327851 / 1000000] := rfl

/-- Every repost-heavy October payoff `octPayoff2 i` lies in $[1, 30]$. -/
theorem octPayoff2_mem_Icc_one_thirty (i : Fin 3) : octPayoff2 i ∈ Set.Icc 1 30 := by
  fin_cases i <;> norm_num [octPayoff2_def, Set.mem_Icc]

/-- Repost-heavy interaction weighting strictly increases the payoff of every October topic:
`∀ i, octPayoff1 i < octPayoff2 i`. -/
theorem octPayoff1_lt_octPayoff2 (i : Fin 3) : octPayoff1 i < octPayoff2 i := by
  fin_cases i <;> norm_num [octPayoff1_def, octPayoff2_def]

/-- Strict payoff ordering `octPayoff2 1 < octPayoff2 0 < octPayoff2 2` under repost-heavy
interaction weighting, preserving Topic `1` (Air pollution) as strictly least influential. -/
theorem octPayoff2_strict_order :
    octPayoff2 1 < octPayoff2 0 ∧ octPayoff2 0 < octPayoff2 2 := by
  norm_num [octPayoff2_def]

/-! #### Exact 20,556-post integer decile-rank corpus realization (`octCorpus`) -/

/-- The disjoint-union October post index carrier `Σ j : Fin 3, Fin (octTopicCount j)` has
cardinality `20556`. -/
theorem card_octCorpusIndex :
    Fintype.card (Σ j : Fin 3, Fin (octTopicCount j)) = 20556 := by
  simp [Fintype.card_sigma, sum_octTopicCount]

/-- Disjoint post subset `octTopicFinset i` of the 20,556-post October index carrier belonging to
topic `i : Fin 3`. -/
def octTopicFinset (i : Fin 3) : Finset (Σ j : Fin 3, Fin (octTopicCount j)) :=
  Finset.univ.map (Function.Embedding.sigmaMk i)

/-- Definitional unfolding of `octTopicFinset`. -/
theorem octTopicFinset_def (i : Fin 3) :
    octTopicFinset i = Finset.univ.map (Function.Embedding.sigmaMk i) := rfl

/-- `octTopicFinset i` has exact cardinality `octTopicCount i`. -/
@[simp, grind =]
theorem card_octTopicFinset (i : Fin 3) :
    (octTopicFinset i).card = octTopicCount i :=
  card_map_sigmaMk octTopicCount i

/-- Every October topic slice `octTopicFinset i` is nonempty. -/
theorem octTopicFinset_nonempty (i : Fin 3) : (octTopicFinset i).Nonempty :=
  nonempty_map_sigmaMk (octTopicCount_pos i)

/-- Distinct October topic slices `octTopicFinset i` and `octTopicFinset j` are disjoint. -/
theorem disjoint_octTopicFinset {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (octTopicFinset i) (octTopicFinset j) :=
  disjoint_map_sigmaMk octTopicCount hij

/-- The three October topic slices `octTopicFinset 0`, `octTopicFinset 1`, `octTopicFinset 2`
partition the entire 20,556-post corpus carrier. -/
theorem biUnion_octTopicFinset :
    Finset.univ.biUnion octTopicFinset = Finset.univ :=
  biUnion_map_sigmaMk octTopicCount

/-- Explicit 20,556-post integer decile-rank corpus `octCorpus` constructed via
`canonicalTopicCorpus` on each topic slice `Fin (octTopicCount i)` with decile sums
`(15448, 49802, 12413)` on Topic `0`, `(4652, 10246, 4191)` on Topic `1`, and `(4051, 17016, 3952)`
on Topic `2`. -/
def octCorpus : (Σ j : Fin 3, Fin (octTopicCount j)) → PostRanks
  | ⟨j, k⟩ =>
    canonicalTopicCorpus (octTopicCount j) (![15448, 4652, 4051] j)
      (![49802, 10246, 17016] j) (octTopicCount j) (octTopicCount_pos j)
      (by fin_cases j <;> simp) (by fin_cases j <;> simp) (by fin_cases j <;> simp) k

/-- Definitional unfolding of `octCorpus`. -/
theorem octCorpus_def (j : Fin 3) (k : Fin (octTopicCount j)) :
    octCorpus ⟨j, k⟩ =
      canonicalTopicCorpus (octTopicCount j) (![15448, 4652, 4051] j)
        (![49802, 10246, 17016] j) (octTopicCount j) (octTopicCount_pos j)
        (by fin_cases j <;> simp) (by fin_cases j <;> simp) (by fin_cases j <;> simp) k :=
  rfl

private lemma topicPayoff_octCorpus_eq (i : Fin 3) :
    topicPayoff (octTopicFinset i) octCorpus =
      (((![15448, 4652, 4051] : Fin 3 → ℕ) i : ℝ) +
          ((![49802, 10246, 17016] : Fin 3 → ℕ) i : ℝ) + (octTopicCount i : ℝ)) /
        (3 * (octTopicCount i : ℝ)) := by
  let slices : ∀ j : Fin 3, Fin (octTopicCount j) → PostRanks := fun j ↦
    canonicalTopicCorpus (octTopicCount j) (![15448, 4652, 4051] j)
      (![49802, 10246, 17016] j) (octTopicCount j) (octTopicCount_pos j)
      (by fin_cases j <;> simp) (by fin_cases j <;> simp) (by fin_cases j <;> simp)
  have hcorpus : octCorpus = fun p ↦ slices p.1 p.2 := funext fun ⟨j, k⟩ ↦ octCorpus_def j k
  rw [octTopicFinset_def, hcorpus, topicPayoff_map_sigmaMk octTopicCount slices i]
  exact topicPayoff_canonicalTopicCorpus _ _ _ _ (octTopicCount_pos i)
    (by fin_cases i <;> simp) (by fin_cases i <;> simp) (by fin_cases i <;> simp)

private lemma weightedTopicPayoff_octCorpus_eq (β γ δ : ℝ) (i : Fin 3) :
    weightedTopicPayoff β γ δ (octTopicFinset i) octCorpus =
      (β * ((![15448, 4652, 4051] : Fin 3 → ℕ) i : ℝ) +
          γ * ((![49802, 10246, 17016] : Fin 3 → ℕ) i : ℝ) + δ * (octTopicCount i : ℝ)) /
        (3 * (octTopicCount i : ℝ)) := by
  let slices : ∀ j : Fin 3, Fin (octTopicCount j) → PostRanks := fun j ↦
    canonicalTopicCorpus (octTopicCount j) (![15448, 4652, 4051] j)
      (![49802, 10246, 17016] j) (octTopicCount j) (octTopicCount_pos j)
      (by fin_cases j <;> simp) (by fin_cases j <;> simp) (by fin_cases j <;> simp)
  have hcorpus : octCorpus = fun p ↦ slices p.1 p.2 := funext fun ⟨j, k⟩ ↦ octCorpus_def j k
  rw [octTopicFinset_def, hcorpus, weightedTopicPayoff_map_sigmaMk β γ δ octTopicCount slices i]
  exact weightedTopicPayoff_canonicalTopicCorpus β γ δ _ _ _ _ (octTopicCount_pos i)
    (by fin_cases i <;> simp) (by fin_cases i <;> simp) (by fin_cases i <;> simp)

/-- Six-decimal rounding match for unweighted payoffs on the 20,556-post corpus `octCorpus`: every
topic's empirical unweighted payoff agrees with `octPayoff1 i` to within $5 \times 10^{-7}$. -/
theorem abs_topicPayoff_octCorpus_sub_octPayoff1_lt (i : Fin 3) :
    |topicPayoff (octTopicFinset i) octCorpus - octPayoff1 i| < 5 / 10000000 := by
  rw [topicPayoff_octCorpus_eq]
  fin_cases i <;> norm_num [octTopicCount_def, octPayoff1_def]

/-- Six-decimal rounding match for repost-heavy weighted payoffs on the 20,556-post corpus
`octCorpus`: under $(\beta, \gamma, \delta) = (1, 3 / 2, 5 / 2)$, every topic's empirical weighted
payoff agrees with `octPayoff2 i` to within $5 \times 10^{-7}$. -/
theorem abs_weightedTopicPayoff_octCorpus_sub_octPayoff2_lt (i : Fin 3) :
    |weightedTopicPayoff 1 (3 / 2) (5 / 2) (octTopicFinset i) octCorpus - octPayoff2 i| <
      5 / 10000000 := by
  rw [weightedTopicPayoff_octCorpus_eq]
  fin_cases i <;> norm_num [octTopicCount_def, octPayoff2_def]

/-- Every entry of the corpus-induced additive payoff matrix on `octCorpus` agrees with
`octBaselineMatrixEq6` to within $10^{-6}$. -/
theorem abs_corpusAdditiveMatrix_octCorpus_sub_eq6_lt (i j : Fin 3) :
    |corpusAdditiveMatrix octTopicFinset octCorpus i j - octBaselineMatrixEq6 i j| <
      1 / 1000000 := by
  rw [← additiveTopicMatrix_octPayoff1_eq_eq6, corpusAdditiveMatrix_apply,
    additiveTopicMatrix_apply]
  have hi := abs_topicPayoff_octCorpus_sub_octPayoff1_lt i
  have hj := abs_topicPayoff_octCorpus_sub_octPayoff1_lt j
  have htri :
      |(topicPayoff (octTopicFinset i) octCorpus + topicPayoff (octTopicFinset j) octCorpus) -
          (octPayoff1 i + octPayoff1 j)| ≤
        |topicPayoff (octTopicFinset i) octCorpus - octPayoff1 i| +
          |topicPayoff (octTopicFinset j) octCorpus - octPayoff1 j| := by
    simpa [add_sub_add_comm] using
      abs_add_le (topicPayoff (octTopicFinset i) octCorpus - octPayoff1 i)
        (topicPayoff (octTopicFinset j) octCorpus - octPayoff1 j)
  linarith

/-- Directly on `octCorpus`, repost-heavy weighting $(\beta, \gamma, \delta) = (1, 3 / 2, 5 / 2)$
strictly increases every topic's empirical payoff. -/
theorem topicPayoff_octCorpus_lt_repost_heavy (i : Fin 3) :
    topicPayoff (octTopicFinset i) octCorpus <
      weightedTopicPayoff 1 (3 / 2) (5 / 2) (octTopicFinset i) octCorpus :=
  topicPayoff_lt_repost_heavy (octTopicFinset_nonempty i) octCorpus

/-- Directly on `octCorpus`, Topic `1` is strictly least influential and Topic `2` is strictly most
influential under both unweighted and repost-heavy $(\beta, \gamma, \delta) = (1, 3 / 2, 5 / 2)$
topic payoffs. -/
theorem weightedTopicPayoff_octCorpus_strict_order :
    topicPayoff (octTopicFinset 1) octCorpus < topicPayoff (octTopicFinset 0) octCorpus ∧
      topicPayoff (octTopicFinset 0) octCorpus < topicPayoff (octTopicFinset 2) octCorpus ∧
      weightedTopicPayoff 1 (3 / 2) (5 / 2) (octTopicFinset 1) octCorpus <
        weightedTopicPayoff 1 (3 / 2) (5 / 2) (octTopicFinset 0) octCorpus ∧
      weightedTopicPayoff 1 (3 / 2) (5 / 2) (octTopicFinset 0) octCorpus <
        weightedTopicPayoff 1 (3 / 2) (5 / 2) (octTopicFinset 2) octCorpus := by
  norm_num [topicPayoff_octCorpus_eq, weightedTopicPayoff_octCorpus_eq, octTopicCount_def]

/-! #### October crossover threshold, chamber constancy, and 310-agent Markov trajectory -/

/-- Exact mixed-encounter crossover threshold `crossoverAlpha octPayoff1 0 2 2 1 = 591987 / 616698`
between `(Topic 0, Topic 2)` and `(Topic 2, Topic 1)` in October 2024. -/
theorem crossoverAlpha_octPayoff1_zero_two_two_one :
    crossoverAlpha octPayoff1 0 2 2 1 = 591987 / 616698 := by
  norm_num [crossoverAlpha_def, octPayoff1_def]

/-- The October crossover threshold `crossoverAlpha octPayoff1 0 2 2 1` lies strictly in
$(95 / 100, 96 / 100)$. -/
theorem crossoverAlpha_octPayoff1_mem_Ioo :
    crossoverAlpha octPayoff1 0 2 2 1 ∈ Set.Ioo (95 / 100) (96 / 100) := by
  rw [crossoverAlpha_octPayoff1_zero_two_two_one, Set.mem_Ioo]
  norm_num

/-- Opponent-payoff synergy vs. self-payoff dominance on `octPayoff1`: at both empirically optimal
weights `α = 3 / 10` and `α = 4 / 10`, encounter `(0, 2)` strictly beats `(2, 1)`, whereas at
`α = 97 / 100` above the crossover threshold `591987 / 616698`, self-payoff dominance reverses the
inequality so `(2, 1)` strictly beats `(0, 2)`. -/
theorem octPayoff1_encounter_reversal :
    weightedTopicMatrix (3 / 10) octPayoff1 2 1 < weightedTopicMatrix (3 / 10) octPayoff1 0 2 ∧
      weightedTopicMatrix (4 / 10) octPayoff1 2 1 < weightedTopicMatrix (4 / 10) octPayoff1 0 2 ∧
      weightedTopicMatrix (97 / 100) octPayoff1 0 2 <
        weightedTopicMatrix (97 / 100) octPayoff1 2 1 := by
  obtain ⟨h10, h02⟩ := octPayoff1_strict_order
  have h12 : octPayoff1 1 < octPayoff1 2 := h10.trans h02
  rw [weightedTopicMatrix_lt_iff_lt_crossoverAlpha h02 h12 (3 / 10),
    weightedTopicMatrix_lt_iff_lt_crossoverAlpha h02 h12 (4 / 10),
    weightedTopicMatrix_gt_iff_crossoverAlpha_lt h02 h12 (97 / 100),
    crossoverAlpha_octPayoff1_zero_two_two_one]
  norm_num

/-- Non-symmetry of `weightedTopicMatrix (3 / 10) octPayoff1` at the raw-data optimal parameter
`α = 3 / 10`. -/
theorem not_isSymm_weightedTopicMatrix_octPayoff1_three_tenths :
    ¬ (weightedTopicMatrix (3 / 10) octPayoff1).IsSymm :=
  not_isSymm_weightedTopicMatrix (by norm_num) ⟨1, 0, octPayoff1_strict_order.1.ne⟩

/-- Non-symmetry of `weightedTopicMatrix (4 / 10) octPayoff1` at the smoothed-data optimal
parameter `α = 4 / 10`. -/
theorem not_isSymm_weightedTopicMatrix_octPayoff1_four_tenths :
    ¬ (weightedTopicMatrix (4 / 10) octPayoff1).IsSymm :=
  not_isSymm_weightedTopicMatrix (by norm_num) ⟨1, 0, octPayoff1_strict_order.1.ne⟩

private lemma octPayoff1_lt_cases {a b : Fin 3} (h : octPayoff1 a < octPayoff1 b) :
    (a = 1 ∧ b = 0) ∨ (a = 1 ∧ b = 2) ∨ (a = 0 ∧ b = 2) := by
  obtain ⟨h10, h02⟩ := octPayoff1_strict_order
  fin_cases a <;> fin_cases b
  · exact absurd h (lt_irrefl _)
  · exact absurd h (not_lt.mpr h10.le)
  · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  · exact Or.inl ⟨rfl, rfl⟩
  · exact absurd h (lt_irrefl _)
  · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
  · exact absurd h (not_lt.mpr h02.le)
  · exact absurd h (not_lt.mpr (h10.trans h02).le)
  · exact absurd h (lt_irrefl _)

/-- Every crossover threshold of `octPayoff1` avoids `[1 / 10, 4 / 10]`, so `α = 3 / 10` and
`α = 4 / 10` lie inside the same open encounter-order chamber and induce identical synchronous and
partner-imitation Markov kernels across any finite agent population `ι`. -/
theorem imitationStepPMF_octPayoff1_three_tenths_eq_four_tenths {ι : Type*} [Fintype ι]
    (ρ η : ℝ) (hρ : ρ ∈ Set.Icc 0 1) (hη : η ∈ Set.Icc 0 1) (hcard : 2 ≤ Fintype.card ι) :
    GameTheory.imitationStepPMF (weightedTopicMatrix (3 / 10) octPayoff1) ρ η hρ hη hcard =
        GameTheory.imitationStepPMF (weightedTopicMatrix (4 / 10) octPayoff1) ρ η hρ hη hcard ∧
      GameTheory.partnerImitationStepPMF
          (weightedTopicMatrix (3 / 10) octPayoff1) ρ η hρ hη hcard =
        GameTheory.partnerImitationStepPMF
          (weightedTopicMatrix (4 / 10) octPayoff1) ρ η hρ hη hcard := by
  apply imitationStepPMF_eq_of_disjoint_crossoverAlpha_Icc (by norm_num) (by norm_num)
    (by norm_num)
  intro i₁ j₁ i₂ j₂ hi hj
  rcases octPayoff1_lt_cases hi with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases octPayoff1_lt_cases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    norm_num [crossoverAlpha_def, octPayoff1_def, Set.mem_Icc]

/-- The 310-agent October population has at least two agents (`2 ≤ Fintype.card (Fin 310)`). -/
theorem two_le_card_fin310 : 2 ≤ Fintype.card (Fin 310) := by
  rw [Fintype.card_fin]
  omega

/-- Expected 52-step empirical topic share trajectory for the 310-agent October population starting
from `octInitConfig` under behavioral noise `defaultNoise = 4 / 10`. -/
noncomputable def octSimulatedShareTrajectory (A : Matrix (Fin 3) (Fin 3) ℝ) (ρ : ℝ)
    (hρ : ρ ∈ Set.Icc 0 1) (t : Fin 52) : Fin 3 → ℝ :=
  GameTheory.expectedPopulationShare
    (GameTheory.imitationTrajectoryPMF A ρ defaultNoise hρ defaultNoise_mem_Icc
      two_le_card_fin310 octInitConfig t.val)

/-- Function-level definitional expansion of `octSimulatedShareTrajectory`. -/
theorem octSimulatedShareTrajectory_def (A : Matrix (Fin 3) (Fin 3) ℝ) (ρ : ℝ)
    (hρ : ρ ∈ Set.Icc 0 1) :
    octSimulatedShareTrajectory A ρ hρ =
      fun t : Fin 52 ↦
        GameTheory.expectedPopulationShare
          (GameTheory.imitationTrajectoryPMF A ρ defaultNoise hρ defaultNoise_mem_Icc
            two_le_card_fin310 octInitConfig t.val) :=
  rfl

@[simp, grind =]
theorem octSimulatedShareTrajectory_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (ρ : ℝ)
    (hρ : ρ ∈ Set.Icc 0 1) (t : Fin 52) (s : Fin 3) :
    octSimulatedShareTrajectory A ρ hρ t s =
      GameTheory.expectedPopulationShare
        (GameTheory.imitationTrajectoryPMF A ρ defaultNoise hρ defaultNoise_mem_Icc
          two_le_card_fin310 octInitConfig t.val) s :=
  rfl

/-- At initial step `t = 0`, `octSimulatedShareTrajectory` equals the empirical share vector
`GameTheory.populationShare octInitConfig` (`249 / 310`, `34 / 310`, `27 / 310`). -/
@[simp]
theorem octSimulatedShareTrajectory_zero (A : Matrix (Fin 3) (Fin 3) ℝ) (ρ : ℝ)
    (hρ : ρ ∈ Set.Icc 0 1) :
    octSimulatedShareTrajectory A ρ hρ 0 = GameTheory.populationShare octInitConfig := by
  ext s
  simp [octSimulatedShareTrajectory_apply]

/-- At every raw 12-hour time point `t : Fin 52`, `octSimulatedShareTrajectory A ρ hρ t` is a
probability distribution on `Fin 3`. -/
theorem isProbDist_octSimulatedShareTrajectory (A : Matrix (Fin 3) (Fin 3) ℝ) (ρ : ℝ)
    (hρ : ρ ∈ Set.Icc 0 1) (t : Fin 52) :
    ProbabilityTheory.IsProbDist (octSimulatedShareTrajectory A ρ hρ t) :=
  GameTheory.isProbDist_expectedPopulationShare_imitationTrajectoryPMF A ρ defaultNoise hρ
    defaultNoise_mem_Icc (by rw [Fintype.card_fin]; omega) octInitConfig t.val

/-- Moving Average smoothing preserves simplex membership on `octSimulatedShareTrajectory` across
all `49` Window-4 windows, `48` Window-5 windows, and `46` Window-7 windows. -/
theorem isProbDist_smoothed_octSimulatedShareTrajectory (A : Matrix (Fin 3) (Fin 3) ℝ) (ρ : ℝ)
    (hρ : ρ ∈ Set.Icc 0 1) :
    (∀ t : Fin 49,
      ProbabilityTheory.IsProbDist
        (smoothedShareTrajectory 4 (L := 48) (octSimulatedShareTrajectory A ρ hρ) t)) ∧
      (∀ t : Fin 48,
        ProbabilityTheory.IsProbDist
          (smoothedShareTrajectory 5 (L := 47) (octSimulatedShareTrajectory A ρ hρ) t)) ∧
      (∀ t : Fin 46,
        ProbabilityTheory.IsProbDist
          (smoothedShareTrajectory 7 (L := 45) (octSimulatedShareTrajectory A ρ hρ) t)) :=
  ⟨isProbDist_smoothedShareTrajectory (by omega) (isProbDist_octSimulatedShareTrajectory A ρ hρ),
    isProbDist_smoothedShareTrajectory (by omega) (isProbDist_octSimulatedShareTrajectory A ρ hρ),
    isProbDist_smoothedShareTrajectory (by omega) (isProbDist_octSimulatedShareTrajectory A ρ hρ)⟩

/-- Strict one-step Markov positivity from `octInitConfig` at all three tested revision
probabilities `revLow` (`0.03`), `revMid` (`0.06`), and `revHigh` (`0.12`). -/
theorem imitationStepPMF_octInitConfig_pos (A : Matrix (Fin 3) (Fin 3) ℝ)
    (cfg' : Fin 310 → Fin 3) :
    0 < GameTheory.imitationStepPMF A revLow defaultNoise revLow_mem_Icc defaultNoise_mem_Icc
          two_le_card_fin310 octInitConfig cfg' ∧
      0 < GameTheory.imitationStepPMF A revMid defaultNoise revMid_mem_Icc defaultNoise_mem_Icc
            two_le_card_fin310 octInitConfig cfg' ∧
      0 < GameTheory.imitationStepPMF A revHigh defaultNoise revHigh_mem_Icc defaultNoise_mem_Icc
            two_le_card_fin310 octInitConfig cfg' :=
  ⟨GameTheory.imitationStepPMF_apply_pos A revLow_mem_Icc defaultNoise_mem_Icc revLow_pos
      defaultNoise_pos two_le_card_fin310 octInitConfig cfg',
    GameTheory.imitationStepPMF_apply_pos A revMid_mem_Icc defaultNoise_mem_Icc revMid_pos
      defaultNoise_pos two_le_card_fin310 octInitConfig cfg',
    GameTheory.imitationStepPMF_apply_pos A revHigh_mem_Icc defaultNoise_mem_Icc revHigh_pos
      defaultNoise_pos two_le_card_fin310 octInitConfig cfg'⟩

/-- Exact equality of the 52-step expected share trajectory between the midpoint weighted game
`weightedTopicMatrix (1 / 2) octPayoff1` and the published October baseline matrix
`octBaselineMatrixEq6`. -/
theorem octSimulatedShareTrajectory_weighted_half_eq_baseline (ρ : ℝ) (hρ : ρ ∈ Set.Icc 0 1) :
    octSimulatedShareTrajectory (weightedTopicMatrix (1 / 2) octPayoff1) ρ hρ =
      octSimulatedShareTrajectory octBaselineMatrixEq6 ρ hρ := by
  ext t s
  rw [← additiveTopicMatrix_octPayoff1_eq_eq6, octSimulatedShareTrajectory_apply,
    octSimulatedShareTrajectory_apply]
  exact expectedPopulationShare_weighted_half_eq_additive octPayoff1 ρ defaultNoise hρ
    defaultNoise_mem_Icc (by rw [Fintype.card_fin]; omega) octInitConfig t.val s

/-- Exact equality of the 46-window (`W = 7`) Moving Average smoothed expected trajectory between
`weightedTopicMatrix (1 / 2) octPayoff1` and `octBaselineMatrixEq6`. -/
theorem smoothed_octSimulatedShareTrajectory_weighted_half_eq_baseline (ρ : ℝ)
    (hρ : ρ ∈ Set.Icc 0 1) :
    smoothedShareTrajectory 7 (L := 45)
        (octSimulatedShareTrajectory (weightedTopicMatrix (1 / 2) octPayoff1) ρ hρ) =
      smoothedShareTrajectory 7 (L := 45)
        (octSimulatedShareTrajectory octBaselineMatrixEq6 ρ hρ) := by
  rw [octSimulatedShareTrajectory_weighted_half_eq_baseline]

end OctoberCaseStudy

/-! ### 3. Case Study 2: December 2024 Climate Change Dataset -/

section DecemberCaseStudy

/-- Topic post counts `![6111, 3392, 1956]` across Temperature changes (`0`), Air pollution (`1`),
and Extreme weather (`2`) in the December 2024 dataset. -/
def decTopicCount : Fin 3 → ℕ := ![6111, 3392, 1956]

/-- Definitional unfolding of `decTopicCount`. -/
theorem decTopicCount_def : decTopicCount = ![6111, 3392, 1956] := rfl

@[simp, grind =]
theorem decTopicCount_zero : decTopicCount 0 = 6111 := rfl

@[simp, grind =]
theorem decTopicCount_one : decTopicCount 1 = 3392 := rfl

@[simp, grind =]
theorem decTopicCount_two : decTopicCount 2 = 1956 := rfl

/-- Every topic in the December 2024 dataset contains strictly more than zero posts. -/
theorem decTopicCount_pos (i : Fin 3) : 0 < decTopicCount i := by
  fin_cases i <;> simp

/-- Total number of classified posts in the December 2024 corpus equals `11459`. -/
theorem sum_decTopicCount : ∑ i : Fin 3, decTopicCount i = 11459 := by
  rw [Fin.sum_univ_three]
  simp

/-- Equal-weight base topic payoffs `(2.341679, 1.549528, 2.293286)` reported for the December 2024
climate-change dataset. -/
noncomputable def decPayoff : Fin 3 → ℝ :=
  ![2341679 / 1000000, 1549528 / 1000000, 2293286 / 1000000]

/-- Definitional unfolding of `decPayoff`. -/
theorem decPayoff_def :
    decPayoff = ![2341679 / 1000000, 1549528 / 1000000, 2293286 / 1000000] := rfl

/-- Every reported December base payoff `decPayoff i` lies in $[1, 10]$. -/
theorem decPayoff_mem_Icc_one_ten (i : Fin 3) : decPayoff i ∈ Set.Icc 1 10 := by
  fin_cases i <;> norm_num [decPayoff_def, Set.mem_Icc]

/-- Strict base-payoff ordering `decPayoff 1 < decPayoff 2 < decPayoff 0` in the December 2024
dataset: Air pollution (`1`) is least influential and Temperature changes (`0`) is most
influential. -/
theorem decPayoff_strict_order :
    decPayoff 1 < decPayoff 2 ∧ decPayoff 2 < decPayoff 0 := by
  norm_num [decPayoff_def]

/-- Seasonal top-topic reversal with persistent Topic-1 minimality: between October and December
2024, the top-ranked topic flips from Extreme weather (`octPayoff1 0 < octPayoff1 2`) to
Temperature changes (`decPayoff 2 < decPayoff 0`), while Air pollution (`1`) remains strictly least
influential in both seasons. -/
theorem seasonal_top_topic_reversal :
    octPayoff1 0 < octPayoff1 2 ∧
      decPayoff 2 < decPayoff 0 ∧
      (∀ s : Fin 3, s ≠ 1 → octPayoff1 1 < octPayoff1 s ∧ decPayoff 1 < decPayoff s) := by
  obtain ⟨ho10, ho02⟩ := octPayoff1_strict_order
  obtain ⟨hd12, hd20⟩ := decPayoff_strict_order
  refine ⟨ho02, hd20, fun s hs ↦ ?_⟩
  fin_cases s
  · exact ⟨ho10, hd12.trans hd20⟩
  · exact absurd rfl hs
  · exact ⟨ho10.trans ho02, hd12⟩

/-- Topic `0` strictly dominates every other topic in intrinsic base payoff during December
2024. -/
theorem decPayoff_dominant_zero (s : Fin 3) (hs : s ≠ 0) : decPayoff s < decPayoff 0 := by
  obtain ⟨h12, h20⟩ := decPayoff_strict_order
  fin_cases s
  · exact absurd rfl hs
  · exact h12.trans h20
  · exact h20

/-! #### Exact 11,459-post integer decile-rank corpus realization (`decCorpus`) -/

/-- The disjoint-union December post index carrier `Σ j : Fin 3, Fin (decTopicCount j)` has
cardinality `11459`. -/
theorem card_decCorpusIndex :
    Fintype.card (Σ j : Fin 3, Fin (decTopicCount j)) = 11459 := by
  simp [Fintype.card_sigma, sum_decTopicCount]

/-- Disjoint post subset `decTopicFinset i` of the 11,459-post December index carrier belonging to
topic `i : Fin 3`. -/
def decTopicFinset (i : Fin 3) : Finset (Σ j : Fin 3, Fin (decTopicCount j)) :=
  Finset.univ.map (Function.Embedding.sigmaMk i)

/-- Definitional unfolding of `decTopicFinset`. -/
theorem decTopicFinset_def (i : Fin 3) :
    decTopicFinset i = Finset.univ.map (Function.Embedding.sigmaMk i) := rfl

/-- `decTopicFinset i` has exact cardinality `decTopicCount i`. -/
@[simp, grind =]
theorem card_decTopicFinset (i : Fin 3) :
    (decTopicFinset i).card = decTopicCount i :=
  card_map_sigmaMk decTopicCount i

/-- Every December topic slice `decTopicFinset i` is nonempty. -/
theorem decTopicFinset_nonempty (i : Fin 3) : (decTopicFinset i).Nonempty :=
  nonempty_map_sigmaMk (decTopicCount_pos i)

/-- Distinct December topic slices `decTopicFinset i` and `decTopicFinset j` are disjoint. -/
theorem disjoint_decTopicFinset {i j : Fin 3} (hij : i ≠ j) :
    Disjoint (decTopicFinset i) (decTopicFinset j) :=
  disjoint_map_sigmaMk decTopicCount hij

/-- The three December topic slices `decTopicFinset 0`, `decTopicFinset 1`, `decTopicFinset 2`
partition the entire 11,459-post corpus carrier. -/
theorem biUnion_decTopicFinset :
    Finset.univ.biUnion decTopicFinset = Finset.univ :=
  biUnion_map_sigmaMk decTopicCount

/-- Explicit 11,459-post integer decile-rank corpus `decCorpus` constructed via
`canonicalTopicCorpus` on each December topic slice `Fin (decTopicCount i)` with decile sums
`(14310, 14310, 14310)` on Topic `0`, `(5256, 5256, 5256)` on Topic `1`, and `(4486, 4486, 4485)`
on Topic `2`. -/
def decCorpus : (Σ j : Fin 3, Fin (decTopicCount j)) → PostRanks
  | ⟨j, k⟩ =>
    canonicalTopicCorpus (decTopicCount j) (![14310, 5256, 4486] j)
      (![14310, 5256, 4486] j) (![14310, 5256, 4485] j) (decTopicCount_pos j)
      (by fin_cases j <;> simp) (by fin_cases j <;> simp) (by fin_cases j <;> simp) k

/-- Definitional unfolding of `decCorpus`. -/
theorem decCorpus_def (j : Fin 3) (k : Fin (decTopicCount j)) :
    decCorpus ⟨j, k⟩ =
      canonicalTopicCorpus (decTopicCount j) (![14310, 5256, 4486] j)
        (![14310, 5256, 4486] j) (![14310, 5256, 4485] j) (decTopicCount_pos j)
        (by fin_cases j <;> simp) (by fin_cases j <;> simp) (by fin_cases j <;> simp) k :=
  rfl

private lemma topicPayoff_decCorpus_eq (i : Fin 3) :
    topicPayoff (decTopicFinset i) decCorpus =
      (((![14310, 5256, 4486] : Fin 3 → ℕ) i : ℝ) +
          ((![14310, 5256, 4486] : Fin 3 → ℕ) i : ℝ) +
          ((![14310, 5256, 4485] : Fin 3 → ℕ) i : ℝ)) /
        (3 * (decTopicCount i : ℝ)) := by
  let slices : ∀ j : Fin 3, Fin (decTopicCount j) → PostRanks := fun j ↦
    canonicalTopicCorpus (decTopicCount j) (![14310, 5256, 4486] j)
      (![14310, 5256, 4486] j) (![14310, 5256, 4485] j) (decTopicCount_pos j)
      (by fin_cases j <;> simp) (by fin_cases j <;> simp) (by fin_cases j <;> simp)
  have hcorpus : decCorpus = fun p ↦ slices p.1 p.2 := funext fun ⟨j, k⟩ ↦ decCorpus_def j k
  rw [decTopicFinset_def, hcorpus, topicPayoff_map_sigmaMk decTopicCount slices i]
  exact topicPayoff_canonicalTopicCorpus _ _ _ _ (decTopicCount_pos i)
    (by fin_cases i <;> simp) (by fin_cases i <;> simp) (by fin_cases i <;> simp)

/-- Six-decimal rounding match for unweighted payoffs on the 11,459-post corpus `decCorpus`: every
topic's empirical payoff agrees with `decPayoff i` to within $5 \times 10^{-7}$. -/
theorem abs_topicPayoff_decCorpus_sub_decPayoff_lt (i : Fin 3) :
    |topicPayoff (decTopicFinset i) decCorpus - decPayoff i| < 5 / 10000000 := by
  rw [topicPayoff_decCorpus_eq]
  fin_cases i <;> norm_num [decTopicCount_def, decPayoff_def]

/-- Directly on `decCorpus`, empirical topic payoffs satisfy the strict December ordering
`topicPayoff 1 < topicPayoff 2 < topicPayoff 0`. -/
theorem topicPayoff_decCorpus_strict_order :
    topicPayoff (decTopicFinset 1) decCorpus < topicPayoff (decTopicFinset 2) decCorpus ∧
      topicPayoff (decTopicFinset 2) decCorpus < topicPayoff (decTopicFinset 0) decCorpus := by
  norm_num [topicPayoff_decCorpus_eq, decTopicCount_def]

/-! #### December 340-agent evolutionary Markov instantiation and optimal `α = 1 / 2` equivalence -/

/-- The 340-agent December population has at least two agents (`2 ≤ Fintype.card (Fin 340)`). -/
theorem two_le_card_fin340 : 2 ≤ Fintype.card (Fin 340) := by
  rw [Fintype.card_fin]
  omega

/-- Expected 52-step empirical topic share trajectory for the 340-agent December population
starting from `decInitConfig` under behavioral noise `defaultNoise = 4 / 10`. -/
noncomputable def decSimulatedShareTrajectory (A : Matrix (Fin 3) (Fin 3) ℝ) (ρ : ℝ)
    (hρ : ρ ∈ Set.Icc 0 1) (t : Fin 52) : Fin 3 → ℝ :=
  GameTheory.expectedPopulationShare
    (GameTheory.imitationTrajectoryPMF A ρ defaultNoise hρ defaultNoise_mem_Icc
      two_le_card_fin340 decInitConfig t.val)

/-- Function-level definitional expansion of `decSimulatedShareTrajectory`. -/
theorem decSimulatedShareTrajectory_def (A : Matrix (Fin 3) (Fin 3) ℝ) (ρ : ℝ)
    (hρ : ρ ∈ Set.Icc 0 1) :
    decSimulatedShareTrajectory A ρ hρ =
      fun t : Fin 52 ↦
        GameTheory.expectedPopulationShare
          (GameTheory.imitationTrajectoryPMF A ρ defaultNoise hρ defaultNoise_mem_Icc
            two_le_card_fin340 decInitConfig t.val) :=
  rfl

@[simp, grind =]
theorem decSimulatedShareTrajectory_apply (A : Matrix (Fin 3) (Fin 3) ℝ) (ρ : ℝ)
    (hρ : ρ ∈ Set.Icc 0 1) (t : Fin 52) (s : Fin 3) :
    decSimulatedShareTrajectory A ρ hρ t s =
      GameTheory.expectedPopulationShare
        (GameTheory.imitationTrajectoryPMF A ρ defaultNoise hρ defaultNoise_mem_Icc
          two_le_card_fin340 decInitConfig t.val) s :=
  rfl

/-- At initial step `t = 0`, `decSimulatedShareTrajectory` equals the empirical share vector
`GameTheory.populationShare decInitConfig` (`250 / 340`, `58 / 340`, `32 / 340`). -/
@[simp]
theorem decSimulatedShareTrajectory_zero (A : Matrix (Fin 3) (Fin 3) ℝ) (ρ : ℝ)
    (hρ : ρ ∈ Set.Icc 0 1) :
    decSimulatedShareTrajectory A ρ hρ 0 = GameTheory.populationShare decInitConfig := by
  ext s
  simp [decSimulatedShareTrajectory_apply]

/-- Full one-step Markov positivity from `decInitConfig` at the December optimal revision rate
`revMid` (`0.06`), as well as `revLow` (`0.03`) and `revHigh` (`0.12`). -/
theorem imitationStepPMF_decInitConfig_pos (A : Matrix (Fin 3) (Fin 3) ℝ)
    (cfg' : Fin 340 → Fin 3) :
    0 < GameTheory.imitationStepPMF A revMid defaultNoise revMid_mem_Icc defaultNoise_mem_Icc
          two_le_card_fin340 decInitConfig cfg' ∧
      0 < GameTheory.imitationStepPMF A revLow defaultNoise revLow_mem_Icc defaultNoise_mem_Icc
            two_le_card_fin340 decInitConfig cfg' ∧
      0 < GameTheory.imitationStepPMF A revHigh defaultNoise revHigh_mem_Icc defaultNoise_mem_Icc
            two_le_card_fin340 decInitConfig cfg' :=
  ⟨GameTheory.imitationStepPMF_apply_pos A revMid_mem_Icc defaultNoise_mem_Icc revMid_pos
      defaultNoise_pos two_le_card_fin340 decInitConfig cfg',
    GameTheory.imitationStepPMF_apply_pos A revLow_mem_Icc defaultNoise_mem_Icc revLow_pos
      defaultNoise_pos two_le_card_fin340 decInitConfig cfg',
    GameTheory.imitationStepPMF_apply_pos A revHigh_mem_Icc defaultNoise_mem_Icc revHigh_pos
      defaultNoise_pos two_le_card_fin340 decInitConfig cfg'⟩

/-- At every raw 12-hour time point `t : Fin 52`, `decSimulatedShareTrajectory A ρ hρ t` is a
probability distribution on `Fin 3`. -/
theorem isProbDist_decSimulatedShareTrajectory (A : Matrix (Fin 3) (Fin 3) ℝ) (ρ : ℝ)
    (hρ : ρ ∈ Set.Icc 0 1) (t : Fin 52) :
    ProbabilityTheory.IsProbDist (decSimulatedShareTrajectory A ρ hρ t) :=
  GameTheory.isProbDist_expectedPopulationShare_imitationTrajectoryPMF A ρ defaultNoise hρ
    defaultNoise_mem_Icc two_le_card_fin340 decInitConfig t.val

/-- Moving Average smoothing preserves simplex membership on `decSimulatedShareTrajectory` across
all `49` Window-4 windows, `48` Window-5 windows, and `46` Window-7 windows. -/
theorem isProbDist_smoothed_decSimulatedShareTrajectory (A : Matrix (Fin 3) (Fin 3) ℝ) (ρ : ℝ)
    (hρ : ρ ∈ Set.Icc 0 1) :
    (∀ t : Fin 49,
      ProbabilityTheory.IsProbDist
        (smoothedShareTrajectory 4 (L := 48) (decSimulatedShareTrajectory A ρ hρ) t)) ∧
      (∀ t : Fin 48,
        ProbabilityTheory.IsProbDist
          (smoothedShareTrajectory 5 (L := 47) (decSimulatedShareTrajectory A ρ hρ) t)) ∧
      (∀ t : Fin 46,
        ProbabilityTheory.IsProbDist
          (smoothedShareTrajectory 7 (L := 45) (decSimulatedShareTrajectory A ρ hρ) t)) :=
  ⟨isProbDist_smoothedShareTrajectory (by omega) (isProbDist_decSimulatedShareTrajectory A ρ hρ),
    isProbDist_smoothedShareTrajectory (by omega) (isProbDist_decSimulatedShareTrajectory A ρ hρ),
    isProbDist_smoothedShareTrajectory (by omega) (isProbDist_decSimulatedShareTrajectory A ρ hρ)⟩

/-- Exact synchronous Markov transition-kernel coincidence on `Fin 340` between the December
empirical optimum `α = 1 / 2` (`weightedTopicMatrix (1 / 2) decPayoff`) and the December additive
baseline (`additiveTopicMatrix decPayoff`). -/
theorem imitationStepPMF_decPayoff_weighted_half_eq_additive (ρ : ℝ) (hρ : ρ ∈ Set.Icc 0 1)
    (cfg : Fin 340 → Fin 3) :
    GameTheory.imitationStepPMF (weightedTopicMatrix (1 / 2) decPayoff) ρ defaultNoise hρ
        defaultNoise_mem_Icc two_le_card_fin340 cfg =
      GameTheory.imitationStepPMF (additiveTopicMatrix decPayoff) ρ defaultNoise hρ
        defaultNoise_mem_Icc two_le_card_fin340 cfg :=
  imitationStepPMF_weighted_half_eq_additive decPayoff ρ defaultNoise hρ defaultNoise_mem_Icc
    two_le_card_fin340 cfg

/-- Exact multi-step trajectory distribution coincidence from `decInitConfig` between the December
empirical optimum `α = 1 / 2` (`weightedTopicMatrix (1 / 2) decPayoff`) and the December additive
baseline (`additiveTopicMatrix decPayoff`), instantiated in particular at `revMid` (`0.06`). -/
theorem imitationTrajectoryPMF_decPayoff_weighted_half_eq_additive (ρ : ℝ) (hρ : ρ ∈ Set.Icc 0 1)
    (t : ℕ) :
    GameTheory.imitationTrajectoryPMF (weightedTopicMatrix (1 / 2) decPayoff) ρ defaultNoise hρ
        defaultNoise_mem_Icc two_le_card_fin340 decInitConfig t =
      GameTheory.imitationTrajectoryPMF (additiveTopicMatrix decPayoff) ρ defaultNoise hρ
        defaultNoise_mem_Icc two_le_card_fin340 decInitConfig t :=
  imitationTrajectoryPMF_weighted_half_eq_additive decPayoff ρ defaultNoise hρ defaultNoise_mem_Icc
    two_le_card_fin340 decInitConfig t

/-- Exact 52-step expected share trajectory coincidence on `decInitConfig` between the December
optimum `weightedTopicMatrix (1 / 2) decPayoff` and `additiveTopicMatrix decPayoff` (including at
`ρ = revMid = 6 / 100`). -/
theorem decSimulatedShareTrajectory_weighted_half_eq_additive (ρ : ℝ) (hρ : ρ ∈ Set.Icc 0 1) :
    decSimulatedShareTrajectory (weightedTopicMatrix (1 / 2) decPayoff) ρ hρ =
      decSimulatedShareTrajectory (additiveTopicMatrix decPayoff) ρ hρ := by
  ext t s
  rw [decSimulatedShareTrajectory_apply, decSimulatedShareTrajectory_apply]
  exact expectedPopulationShare_weighted_half_eq_additive decPayoff ρ defaultNoise hρ
    defaultNoise_mem_Icc (by rw [Fintype.card_fin]; omega) decInitConfig t.val s

/-- Exact Window-7 (`46`-window) Moving Average smoothed trajectory coincidence between the
December optimum `weightedTopicMatrix (1 / 2) decPayoff` and `additiveTopicMatrix decPayoff`. -/
theorem smoothed_decSimulatedShareTrajectory_weighted_half_eq_additive (ρ : ℝ)
    (hρ : ρ ∈ Set.Icc 0 1) :
    smoothedShareTrajectory 7 (L := 45)
        (decSimulatedShareTrajectory (weightedTopicMatrix (1 / 2) decPayoff) ρ hρ) =
      smoothedShareTrajectory 7 (L := 45)
        (decSimulatedShareTrajectory (additiveTopicMatrix decPayoff) ρ hρ) := by
  rw [decSimulatedShareTrajectory_weighted_half_eq_additive]

/-- Non-symmetry of `weightedTopicMatrix (6 / 10) decPayoff` at the high-error self-reinforcing
parameter `α = 6 / 10`. -/
theorem not_isSymm_weightedTopicMatrix_decPayoff_six_tenths :
    ¬ (weightedTopicMatrix (6 / 10) decPayoff).IsSymm :=
  not_isSymm_weightedTopicMatrix (by norm_num) ⟨1, 2, decPayoff_strict_order.1.ne⟩

end DecemberCaseStudy

end Papers.arxiv_2608_20996

end
