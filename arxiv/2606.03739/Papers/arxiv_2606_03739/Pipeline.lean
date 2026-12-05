module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justice Owusu Agyemang, Jerry John Kponyo,
   Kwame Opuni-Boachie Obour Agyekum, Francisca Adoma Acheampong, Kwame Agyeman-Prempeh Agyekum,
   James Dzisi Gadze, "Entropy Gate: Entropy Quenching for Near-Lossless Token Compression in
   LLM Pipelines", arXiv:2606.03739 (v1), https://arxiv.org/abs/2606.03739v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_03739.Quenching
public import Papers.arxiv_2606_03739.Bounds

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Entropy Gate Pipeline, Deployment Profiles, and Multi-Turn Agentic Guarantees

Formalization of the end-to-end Entropy Gate quenching pipeline (`alg:entropy-gate`), pre-configured
deployment profiles, 49-token cooling schedule values, combined memory-compression composition
bounds, agentic tool-use fidelity requirements, structural multi-turn protection and turn-decayed
initial temperatures, and an end-to-end security-audit prompt witness from Agyemang, Kponyo, Obour
Agyekum, Acheampong, Agyekum, and Gadze, *Entropy Gate: Entropy Quenching for Near-Lossless Token
Compression in LLM Pipelines* (`arXiv:2606.03739v1`).

## Main declarations

* **Algorithm 1 and pipeline monotonicity**: `EntropyGateConfig`, `frozenBoostedEnergy`,
  `entropyGateBaseEnergy`, `entropyGateExtendedEnergy`, `entropyGateStepSet`,
  `entropyGateOptimalStep`, `entropyGateSurvivingSet`, `entropyGateStepSet_zero`,
  `entropyGateStepSet_preserves_frozen`, `entropyGateStepSet_antitone`,
  `entropyGateStepSet_rate_antitone`, `entropyGateSurvivingSet_preserves_frozen`,
  `entropyGateSurvivingSet_fidelity`, `entropyGateSurvivingSet_maximal_step`,
  `entropyGateSurvivingSet_threshold_mono`, `entropyGate_passthrough_short`,
  `subsetEnergySimilarity_of_const_eq_one_sub_cr`, `entropyGate_squaring_improves_compression`.
* **Deployment profiles and 49-token cooling curve**: `defaultEvalProfile`, `bestDeployProfile`,
  `maximumProfile`, `mildProfile`, `codeProfile`, `systemProfile`, `outputProfile`, `mcpProfile`,
  `noSquaringProfile`, `profile_thresholds_ordered`, `coolingCurve_fin49_values`.
* **Combined memory-compression composition**: `combinedReductionDisjoint`,
  `combinedReductionMultiplicative`, `combinedReductionDisjoint_from_tokens`,
  `combinedReduction_sub_eq`, `combinedReduction_range_and_point`.
* **Agentic tool-use fidelity**: `expectedIncorrectToolCalls`,
  `expectedIncorrectToolCalls_eq_shift`, `expectedIncorrectToolCalls_eq`,
  `expectedIncorrectToolCalls_le_one_iff`, `agentic_fidelity_at_most_one_error`,
  `agentic_fidelity_eps_bound`, `agentic_fidelity_thirty_tools`.
* **Structural multi-turn compression**: `TurnRole`, `ConversationTurn`, `isFrozenTurn`,
  `isFrozenTurn_live_user`, `isFrozenTurn_tool_block`, `isFrozenTurn_system`,
  `isFrozenTurn_short`, `turnInitialTemp`, `turnInitialTemp_recent_eq`, `turnInitialTemp_floor`,
  `turnInitialTemp_pos`, `turnInitialTemp_mono`, `turnInitialTemp_seven_turn_session`,
  `sevenTurnAgenticSession`, `sevenTurnAgenticSession_spec`.
* **End-to-end pipeline witness**: `exists_entropyGate_endToEnd_witness`.

## Source correspondence

In `arXiv:2606.03739v1`:
* Algorithm 1 (`\mathrm{alg:entropy-gate}`), squaring ablation (`\mathrm{fig:ablation}`), and
  parameter sweeps (`\mathrm{fig:param-sweep}`, `\mathrm{fig:theoretical-vs-empirical}`,
  `\mathrm{fig:theta-sensitivity}`): `EntropyGateConfig`, `frozenBoostedEnergy`,
  `entropyGateBaseEnergy`, `entropyGateExtendedEnergy`, `entropyGateStepSet`,
  `entropyGateOptimalStep`, `entropyGateSurvivingSet`,
  `subsetEnergySimilarity_of_const_eq_one_sub_cr`, `entropyGate_squaring_improves_compression`,
  and associated monotonicity/fidelity theorems.
* Deployment profiles and 49-token cooling curve (Sections 4.1, 4.5, 5.2, 6.2, 7.2;
  `\mathrm{fig:cooling-curve}`, `\mathrm{tab:baseline}`, `\mathrm{tab:by-prompt-type}`,
  `\mathrm{tab:profile-comparison}`): `defaultEvalProfile`, `bestDeployProfile`,
  `maximumProfile`, `mildProfile`, `codeProfile`, `systemProfile`, `outputProfile`, `mcpProfile`,
  `noSquaringProfile`, `profile_thresholds_ordered`, `coolingCurve_fin49_values`.
* Combined Memory-Compression Bound (`\mathrm{thm:combined-bound}`): `combinedReductionDisjoint`,
  `combinedReductionMultiplicative`, `combinedReductionDisjoint_from_tokens`,
  `combinedReduction_sub_eq`, `combinedReduction_range_and_point`.
* Agentic Fidelity Requirement (`\mathrm{thm:agentic-fidelity}`): `expectedIncorrectToolCalls`,
  `expectedIncorrectToolCalls_eq_shift`, `expectedIncorrectToolCalls_eq`,
  `expectedIncorrectToolCalls_le_one_iff`, `agentic_fidelity_at_most_one_error`,
  `agentic_fidelity_eps_bound`, `agentic_fidelity_thirty_tools`.
* Structural Multi-Turn Compression (`\mathrm{thm:structural-multi-turn}`): `TurnRole`,
  `ConversationTurn`, `isFrozenTurn`, `turnInitialTemp`, `sevenTurnAgenticSession`,
  `sevenTurnAgenticSession_spec`, and protection/schedule theorems.
* End-to-End Intended-Domain Pipeline Witness: `exists_entropyGate_endToEnd_witness`.

## Formalization Notes

* In `\mathrm{fig:cooling-curve}`, the 49-token deterministic schedule
  `detSurvivalCount 49 1 (quenchingTemp 1 0.3 τ)` evaluates to `10` at `τ = 13` and `7` at
  `τ = 20` (verified in `coolingCurve_fin49_values`), whereas the plotted curve lists `8` and `5`.
* Discrepancies in `\mathrm{thm:combined-bound}`, `\mathrm{thm:agentic-fidelity}`, and
  `\mathrm{thm:structural-multi-turn}` are formalized in `Papers.arxiv_2606_03739.Errata` and
  repaired in `combinedReduction_sub_eq`, `combinedReduction_range_and_point`,
  `agentic_fidelity_eps_bound`, and `turnInitialTemp`.
-/

@[expose] public section

open scoped BigOperators
open MeasureTheory Filter Set

namespace Papers.arxiv_2606_03739

/-! ### 1. Algorithm 1 and Full Quenching Pipeline -/

/-- Configuration parameters for the Entropy Gate quenching compression pipeline. -/
@[ext]
structure EntropyGateConfig where
  /-- Normalized convex combination weights `(wStat, wStruct, wPos)`. -/
  weights : EnergyWeights
  /-- Initial quenching temperature `T₀`. -/
  initTemp : ℝ
  /-- Inverse-linear quenching rate `α`. -/
  quenchRate : ℝ
  /-- Minimum energy-weighted similarity threshold `θ`. -/
  fidelityThreshold : ℝ
  /-- Self-calibrating domain proximity window `ω`. -/
  domainWindow : ℝ
  /-- Whether to apply energy-squared amplification `E ↦ E ^ 2`. -/
  useSquaring : Bool
  /-- Maximum quenching step horizon `τ_max`. -/
  maxSteps : ℕ
  /-- Minimum prompt token length below which prompts pass through uncompressed. -/
  minTokens : ℕ

/-- Real-valued energy assignment boosting frozen tokens to `(∑ j, E j) + 1` so every frozen
token strictly dominates every non-frozen token under nonnegative energies. -/
noncomputable def frozenBoostedEnergy {n : ℕ} (E : Fin n → ℝ) (frozen : Finset (Fin n))
    (i : Fin n) : ℝ :=
  if i ∈ frozen then (∑ j : Fin n, E j) + 1 else E i

/-- Definitional unfolding of `frozenBoostedEnergy`. -/
theorem frozenBoostedEnergy_def {n : ℕ} (E : Fin n → ℝ) (frozen : Finset (Fin n))
    (i : Fin n) :
    frozenBoostedEnergy E frozen i =
      if i ∈ frozen then (∑ j : Fin n, E j) + 1 else E i :=
  rfl

/-- Boosted energies remain nonnegative whenever all base energies are nonnegative. -/
theorem frozenBoostedEnergy_nonneg {n : ℕ} (E : Fin n → ℝ) (frozen : Finset (Fin n))
    (hE : ∀ j, 0 ≤ E j) (i : Fin n) : 0 ≤ frozenBoostedEnergy E frozen i := by
  rw [frozenBoostedEnergy_def]
  split_ifs
  · linarith [Finset.sum_nonneg (s := Finset.univ) fun j _ ↦ hE j]
  · exact hE i

/-- Under nonnegative base energies, every frozen token strictly exceeds every non-frozen token
under `frozenBoostedEnergy`. -/
theorem frozenBoostedEnergy_strict_lt {n : ℕ} (E : Fin n → ℝ) (frozen : Finset (Fin n))
    (hE : ∀ k, 0 ≤ E k) {i j : Fin n} (hi : i ∈ frozen) (hj : j ∉ frozen) :
    frozenBoostedEnergy E frozen j < frozenBoostedEnergy E frozen i := by
  rw [frozenBoostedEnergy_def, frozenBoostedEnergy_def,
    ite_eq_left_iff.mpr (fun h ↦ absurd hi h), ite_eq_right_iff.mpr (fun h ↦ absurd h hj)]
  have hle : E j ≤ ∑ k : Fin n, E k :=
    Finset.single_le_sum (fun k _ ↦ hE k) (Finset.mem_univ j)
  linarith

/-- Base multi-factor token energy combining multi-chunk TF-IDF, effective structural-domain
energy, and exponential positional decay, with optional energy squaring. -/
noncomputable def entropyGateBaseEnergy {n K : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (p : Fin n → V) (chunks : Fin K → Finset V) (roles : Fin n → SyntacticRole)
    (taskVerbs : Finset (Fin n)) (cfg : EntropyGateConfig) (i : Fin n) : ℝ :=
  let base := multiFactorEnergy cfg.weights
    (statEnergy p chunks (p i))
    (effectiveStructEnergy (roles i) (domainEnergy taskVerbs cfg.domainWindow i))
    (posEnergy n i.1)
  if cfg.useSquaring then base ^ 2 else base

/-- Definitional unfolding of `entropyGateBaseEnergy`. -/
theorem entropyGateBaseEnergy_def {n K : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (p : Fin n → V) (chunks : Fin K → Finset V) (roles : Fin n → SyntacticRole)
    (taskVerbs : Finset (Fin n)) (cfg : EntropyGateConfig) (i : Fin n) :
    entropyGateBaseEnergy p chunks roles taskVerbs cfg i =
      let base := multiFactorEnergy cfg.weights
        (statEnergy p chunks (p i))
        (effectiveStructEnergy (roles i) (domainEnergy taskVerbs cfg.domainWindow i))
        (posEnergy n i.1)
      if cfg.useSquaring then base ^ 2 else base :=
  rfl

/-- Base pipeline energy is always nonnegative. -/
theorem entropyGateBaseEnergy_nonneg {n K : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (p : Fin n → V) (chunks : Fin K → Finset V) (roles : Fin n → SyntacticRole)
    (taskVerbs : Finset (Fin n)) (cfg : EntropyGateConfig) (i : Fin n) :
    0 ≤ entropyGateBaseEnergy p chunks roles taskVerbs cfg i := by
  rw [entropyGateBaseEnergy_def]
  have hstat : 0 ≤ statEnergy p chunks (p i) := (statEnergy_pos p chunks (p i)).le
  have hstruct : 0 ≤ effectiveStructEnergy (roles i)
      (domainEnergy taskVerbs cfg.domainWindow i) :=
    (structEnergy_nonneg (roles i)).trans (le_effectiveStructEnergy_left _ _)
  have hpos : 0 ≤ posEnergy n i.1 := by linarith [posEnergy_gt_tenth n i.1]
  have hbase : 0 ≤ multiFactorEnergy cfg.weights (statEnergy p chunks (p i))
      (effectiveStructEnergy (roles i) (domainEnergy taskVerbs cfg.domainWindow i))
      (posEnergy n i.1) :=
    multiFactorEnergy_nonneg cfg.weights hstat hstruct hpos
  split_ifs
  · exact sq_nonneg _
  · exact hbase

/-- Extended pipeline energy in `WithTop ℝ` assigning `⊤` to frozen tokens and base energy
otherwise. -/
noncomputable def entropyGateExtendedEnergy {n K : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (p : Fin n → V) (chunks : Fin K → Finset V) (roles : Fin n → SyntacticRole)
    (taskVerbs : Finset (Fin n)) (cfg : EntropyGateConfig) (frozen : Finset (Fin n))
    (i : Fin n) : WithTop ℝ :=
  extendedEnergy (entropyGateBaseEnergy p chunks roles taskVerbs cfg) frozen i

/-- Definitional unfolding of `entropyGateExtendedEnergy`. -/
theorem entropyGateExtendedEnergy_def {n K : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    (p : Fin n → V) (chunks : Fin K → Finset V) (roles : Fin n → SyntacticRole)
    (taskVerbs : Finset (Fin n)) (cfg : EntropyGateConfig) (frozen : Finset (Fin n))
    (i : Fin n) :
    entropyGateExtendedEnergy p chunks roles taskVerbs cfg frozen i =
      extendedEnergy (entropyGateBaseEnergy p chunks roles taskVerbs cfg) frozen i :=
  rfl

/-- Every frozen token strictly dominates every non-frozen token under
`entropyGateExtendedEnergy`. -/
theorem entropyGateExtendedEnergy_frozen_gt_nonfrozen {n K : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] (p : Fin n → V) (chunks : Fin K → Finset V) (roles : Fin n → SyntacticRole)
    (taskVerbs : Finset (Fin n)) (cfg : EntropyGateConfig) {frozen : Finset (Fin n)}
    {i j : Fin n} (hi : i ∈ frozen) (hj : j ∉ frozen) :
    entropyGateExtendedEnergy p chunks roles taskVerbs cfg frozen j <
      entropyGateExtendedEnergy p chunks roles taskVerbs cfg frozen i :=
  extendedEnergy_frozen_gt_nonfrozen _ hi hj

/-- Candidate surviving token index set at quenching step `τ`, passing through all tokens when
`n < cfg.minTokens` and otherwise uniting `frozen` with deterministic top-`k` selection on
`frozenBoostedEnergy`. -/
noncomputable def entropyGateStepSet {n : ℕ} (E : Fin n → ℝ) (frozen : Finset (Fin n))
    (cfg : EntropyGateConfig) (τ : ℕ) : Finset (Fin n) :=
  if n < cfg.minTokens then Finset.univ
  else frozen ∪ detSurvivalSet (frozenBoostedEnergy E frozen) cfg.initTemp
    (quenchingTemp cfg.initTemp cfg.quenchRate τ)

/-- Definitional unfolding of `entropyGateStepSet`. -/
theorem entropyGateStepSet_def {n : ℕ} (E : Fin n → ℝ) (frozen : Finset (Fin n))
    (cfg : EntropyGateConfig) (τ : ℕ) :
    entropyGateStepSet E frozen cfg τ =
      if n < cfg.minTokens then Finset.univ
      else frozen ∪ detSurvivalSet (frozenBoostedEnergy E frozen) cfg.initTemp
        (quenchingTemp cfg.initTemp cfg.quenchRate τ) :=
  rfl

/-- Optimal quenching step selected by the fidelity gate: the largest `τ ≤ cfg.maxSteps` whose
step set achieves `cfg.fidelityThreshold ≤ subsetEnergySimilarity E`, defaulting to `0`. -/
noncomputable def entropyGateOptimalStep {n : ℕ} (E : Fin n → ℝ) (frozen : Finset (Fin n))
    (cfg : EntropyGateConfig) : ℕ :=
  let valid := (Finset.range (cfg.maxSteps + 1)).filter fun τ ↦
    cfg.fidelityThreshold ≤ subsetEnergySimilarity E (entropyGateStepSet E frozen cfg τ)
  if h : valid.Nonempty then valid.max' h else 0

/-- Definitional unfolding of `entropyGateOptimalStep`. -/
theorem entropyGateOptimalStep_def {n : ℕ} (E : Fin n → ℝ) (frozen : Finset (Fin n))
    (cfg : EntropyGateConfig) :
    entropyGateOptimalStep E frozen cfg =
      let valid := (Finset.range (cfg.maxSteps + 1)).filter fun τ ↦
        cfg.fidelityThreshold ≤ subsetEnergySimilarity E (entropyGateStepSet E frozen cfg τ)
      if h : valid.Nonempty then valid.max' h else 0 :=
  rfl

/-- Surviving token index set returned by the Entropy Gate pipeline at `entropyGateOptimalStep`. -/
noncomputable def entropyGateSurvivingSet {n : ℕ} (E : Fin n → ℝ) (frozen : Finset (Fin n))
    (cfg : EntropyGateConfig) : Finset (Fin n) :=
  entropyGateStepSet E frozen cfg (entropyGateOptimalStep E frozen cfg)

/-- Definitional unfolding of `entropyGateSurvivingSet`. -/
theorem entropyGateSurvivingSet_def {n : ℕ} (E : Fin n → ℝ) (frozen : Finset (Fin n))
    (cfg : EntropyGateConfig) :
    entropyGateSurvivingSet E frozen cfg =
      entropyGateStepSet E frozen cfg (entropyGateOptimalStep E frozen cfg) :=
  rfl

/-- At quenching step `τ = 0` with `cfg.initTemp ≠ 0`, all tokens survive. -/
@[simp, grind =]
theorem entropyGateStepSet_zero {n : ℕ} (E : Fin n → ℝ) (frozen : Finset (Fin n))
    (cfg : EntropyGateConfig) (hT₀ : cfg.initTemp ≠ 0) :
    entropyGateStepSet E frozen cfg 0 = Finset.univ := by
  rw [entropyGateStepSet_def]
  split_ifs
  · rfl
  · rw [detSurvivalSet_zero_step _ cfg.quenchRate hT₀,
      Finset.union_eq_right.mpr (Finset.subset_univ frozen)]

/-- Every step set `entropyGateStepSet E frozen cfg τ` preserves all frozen tokens. -/
theorem entropyGateStepSet_preserves_frozen {n : ℕ} (E : Fin n → ℝ) (frozen : Finset (Fin n))
    (cfg : EntropyGateConfig) (τ : ℕ) :
    frozen ⊆ entropyGateStepSet E frozen cfg τ := by
  rw [entropyGateStepSet_def]
  split_ifs
  · exact Finset.subset_univ frozen
  · exact Finset.subset_union_left

private lemma quenchingTemp_antitone_step {T₀ α : ℝ} (hT₀ : 0 ≤ T₀) (hα : 0 ≤ α) :
    Antitone (quenchingTemp T₀ α) := by
  intro τ₁ τ₂ hτ
  rw [quenchingTemp_def, quenchingTemp_def]
  exact div_le_div_of_nonneg_left hT₀ (by positivity)
    (add_le_add_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hτ) hα) 1)

/-- For `0 < cfg.initTemp` and `0 ≤ cfg.quenchRate`, the step survival set is antitone in `τ`. -/
theorem entropyGateStepSet_antitone {n : ℕ} (E : Fin n → ℝ) (frozen : Finset (Fin n))
    (cfg : EntropyGateConfig) (hT₀ : 0 < cfg.initTemp) (hα : 0 ≤ cfg.quenchRate) :
    Antitone (entropyGateStepSet E frozen cfg) := by
  intro τ₁ τ₂ hτ
  rw [entropyGateStepSet_def, entropyGateStepSet_def]
  split_ifs
  · exact Subset.rfl
  · refine Finset.union_subset_union_right (topKIndices_mono _ ?_)
    exact detSurvivalCount_mono_temp n hT₀ (quenchingTemp_antitone_step hT₀.le hα hτ)

/-- At any fixed step `τ` with `0 < cfg.initTemp`, increasing the quenching rate `0 ≤ α₁ ≤ α₂`
shrinks `entropyGateStepSet` and non-decreases `tokenCompressionRatio`. -/
theorem entropyGateStepSet_rate_antitone {n : ℕ} (E : Fin n → ℝ) (frozen : Finset (Fin n))
    (cfg : EntropyGateConfig) (hT₀ : 0 < cfg.initTemp) (τ : ℕ) {α₁ α₂ : ℝ}
    (hα₁ : 0 ≤ α₁) (hα : α₁ ≤ α₂) :
    entropyGateStepSet E frozen { cfg with quenchRate := α₂ } τ ⊆
      entropyGateStepSet E frozen { cfg with quenchRate := α₁ } τ ∧
      tokenCompressionRatio n
        (entropyGateStepSet E frozen { cfg with quenchRate := α₁ } τ).card ≤
        tokenCompressionRatio n
          (entropyGateStepSet E frozen { cfg with quenchRate := α₂ } τ).card := by
  have hsub : entropyGateStepSet E frozen { cfg with quenchRate := α₂ } τ ⊆
      entropyGateStepSet E frozen { cfg with quenchRate := α₁ } τ := by
    rw [entropyGateStepSet_def, entropyGateStepSet_def]
    dsimp only
    split_ifs
    · exact Subset.rfl
    · refine Finset.union_subset_union_right (topKIndices_mono _ ?_)
      refine detSurvivalCount_mono_temp n hT₀ ?_
      rw [quenchingTemp_def, quenchingTemp_def]
      exact div_le_div_of_nonneg_left hT₀.le (by positivity)
        (add_le_add_right (mul_le_mul_of_nonneg_right hα (Nat.cast_nonneg τ)) 1)
  refine ⟨hsub, ?_⟩
  rw [tokenCompressionRatio_def, tokenCompressionRatio_def]
  have hcard : ((entropyGateStepSet E frozen { cfg with quenchRate := α₂ } τ).card : ℝ) ≤
      ((entropyGateStepSet E frozen { cfg with quenchRate := α₁ } τ).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hsub)
  exact sub_le_sub_left (div_le_div_of_nonneg_right hcard (Nat.cast_nonneg n)) 1

/-- The final surviving set returned by the pipeline preserves all frozen tokens. -/
theorem entropyGateSurvivingSet_preserves_frozen {n : ℕ} (E : Fin n → ℝ)
    (frozen : Finset (Fin n)) (cfg : EntropyGateConfig) :
    frozen ⊆ entropyGateSurvivingSet E frozen cfg :=
  entropyGateStepSet_preserves_frozen E frozen cfg (entropyGateOptimalStep E frozen cfg)

private lemma entropyGateValid_nonempty {n : ℕ} (E : Fin n → ℝ) (frozen : Finset (Fin n))
    (cfg : EntropyGateConfig) (hsum : ∑ i : Fin n, E i ≠ 0) (hT₀ : cfg.initTemp ≠ 0)
    (hθ : cfg.fidelityThreshold ≤ 1) :
    ((Finset.range (cfg.maxSteps + 1)).filter fun τ ↦ cfg.fidelityThreshold ≤
      subsetEnergySimilarity E (entropyGateStepSet E frozen cfg τ)).Nonempty :=
  ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.zero_lt_succ cfg.maxSteps), by
    rwa [entropyGateStepSet_zero E frozen cfg hT₀, subsetEnergySimilarity_univ E hsum]⟩⟩

/-- **Fidelity Gate Guarantee**: when total energy is nonzero, `cfg.initTemp ≠ 0`, and
`cfg.fidelityThreshold ≤ 1`, the pipeline surviving set satisfies
`cfg.fidelityThreshold ≤ subsetEnergySimilarity E (entropyGateSurvivingSet E frozen cfg)`. -/
theorem entropyGateSurvivingSet_fidelity {n : ℕ} (E : Fin n → ℝ) (frozen : Finset (Fin n))
    (cfg : EntropyGateConfig) (hsum : ∑ i : Fin n, E i ≠ 0) (hT₀ : cfg.initTemp ≠ 0)
    (hθ : cfg.fidelityThreshold ≤ 1) :
    cfg.fidelityThreshold ≤
      subsetEnergySimilarity E (entropyGateSurvivingSet E frozen cfg) := by
  have hne := entropyGateValid_nonempty E frozen cfg hsum hT₀ hθ
  rw [entropyGateSurvivingSet_def, entropyGateOptimalStep_def]
  dsimp only
  split_ifs
  exact (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2

/-- `entropyGateOptimalStep` is bounded by `cfg.maxSteps` and maximizes `τ ≤ cfg.maxSteps` among
all steps satisfying the fidelity gate. -/
theorem entropyGateSurvivingSet_maximal_step {n : ℕ} (E : Fin n → ℝ) (frozen : Finset (Fin n))
    (cfg : EntropyGateConfig) :
    entropyGateOptimalStep E frozen cfg ≤ cfg.maxSteps ∧
      ∀ τ : ℕ, τ ≤ cfg.maxSteps →
        cfg.fidelityThreshold ≤ subsetEnergySimilarity E (entropyGateStepSet E frozen cfg τ) →
        τ ≤ entropyGateOptimalStep E frozen cfg := by
  rw [entropyGateOptimalStep_def]
  dsimp only
  split_ifs with hne
  · refine ⟨?_, fun τ hτ hsim ↦ ?_⟩
    · exact Nat.lt_succ_iff.mp
        (Finset.mem_range.mp (Finset.mem_filter.mp (Finset.max'_mem _ hne)).1)
    · exact Finset.le_max' _ τ
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hτ), hsim⟩)
  · refine ⟨Nat.zero_le cfg.maxSteps, fun τ hτ hsim ↦ ?_⟩
    exact absurd ⟨τ, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hτ), hsim⟩⟩ hne

/-- **Threshold Monotonicity (`fig:param-sweep` right, `fig:theta-sensitivity`)**: raising the
fidelity threshold `θ₁ ≤ θ₂ ≤ 1` decreases `entropyGateOptimalStep`, enlarges the surviving token
set, and decreases the token compression ratio. -/
theorem entropyGateSurvivingSet_threshold_mono {n : ℕ} (E : Fin n → ℝ) (frozen : Finset (Fin n))
    (cfg : EntropyGateConfig) (hsum : ∑ i : Fin n, E i ≠ 0) (hT₀ : 0 < cfg.initTemp)
    (hα : 0 ≤ cfg.quenchRate) {θ₁ θ₂ : ℝ} (hθ : θ₁ ≤ θ₂) (hθ₂ : θ₂ ≤ 1) :
    let cfg₁ := { cfg with fidelityThreshold := θ₁ }
    let cfg₂ := { cfg with fidelityThreshold := θ₂ }
    entropyGateOptimalStep E frozen cfg₂ ≤ entropyGateOptimalStep E frozen cfg₁ ∧
      entropyGateSurvivingSet E frozen cfg₁ ⊆ entropyGateSurvivingSet E frozen cfg₂ ∧
      tokenCompressionRatio n (entropyGateSurvivingSet E frozen cfg₂).card ≤
        tokenCompressionRatio n (entropyGateSurvivingSet E frozen cfg₁).card := by
  intro cfg₁ cfg₂
  have hstep_eq : ∀ τ, entropyGateStepSet E frozen cfg₁ τ = entropyGateStepSet E frozen cfg₂ τ :=
    fun τ ↦ rfl
  have hne₂ := entropyGateValid_nonempty E frozen cfg₂ hsum hT₀.ne' hθ₂
  have hne₁ := entropyGateValid_nonempty E frozen cfg₁ hsum hT₀.ne' (hθ.trans hθ₂)
  have hsub_valid : ((Finset.range (cfg₂.maxSteps + 1)).filter fun τ ↦
      cfg₂.fidelityThreshold ≤ subsetEnergySimilarity E (entropyGateStepSet E frozen cfg₂ τ)) ⊆
      ((Finset.range (cfg₁.maxSteps + 1)).filter fun τ ↦
      cfg₁.fidelityThreshold ≤ subsetEnergySimilarity E (entropyGateStepSet E frozen cfg₁ τ)) := by
    intro τ hτ
    rw [Finset.mem_filter] at hτ ⊢
    refine ⟨hτ.1, ?_⟩
    rw [hstep_eq τ]
    exact hθ.trans hτ.2
  have hopt_le : entropyGateOptimalStep E frozen cfg₂ ≤ entropyGateOptimalStep E frozen cfg₁ := by
    rw [entropyGateOptimalStep_def, entropyGateOptimalStep_def]
    dsimp only
    split_ifs
    exact Finset.max'_subset hne₂ hsub_valid
  have hset_sub : entropyGateSurvivingSet E frozen cfg₁ ⊆
      entropyGateSurvivingSet E frozen cfg₂ := by
    rw [entropyGateSurvivingSet_def, entropyGateSurvivingSet_def, hstep_eq]
    exact entropyGateStepSet_antitone E frozen cfg₂ hT₀ hα hopt_le
  refine ⟨hopt_le, hset_sub, ?_⟩
  rw [tokenCompressionRatio_def, tokenCompressionRatio_def]
  have hcard : ((entropyGateSurvivingSet E frozen cfg₁).card : ℝ) ≤
      ((entropyGateSurvivingSet E frozen cfg₂).card : ℝ) :=
    Nat.cast_le.mpr (Finset.card_le_card hset_sub)
  exact sub_le_sub_left (div_le_div_of_nonneg_right hcard (Nat.cast_nonneg n)) 1

/-- **Short-Prompt Pass-Through**: prompts strictly shorter than `cfg.minTokens` pass through
uncompressed (`Finset.univ` and `tokenCompressionRatio = 0` when `0 < n`). -/
theorem entropyGate_passthrough_short {n : ℕ} (E : Fin n → ℝ) (frozen : Finset (Fin n))
    (cfg : EntropyGateConfig) (hshort : n < cfg.minTokens) :
    entropyGateSurvivingSet E frozen cfg = Finset.univ ∧
      (0 < n → tokenCompressionRatio n (entropyGateSurvivingSet E frozen cfg).card = 0) := by
  have huniv : entropyGateSurvivingSet E frozen cfg = Finset.univ := by
    rw [entropyGateSurvivingSet_def, entropyGateStepSet_def,
      ite_eq_left_iff.mpr fun h ↦ absurd hshort h]
  refine ⟨huniv, fun hn ↦ ?_⟩
  rw [huniv, Finset.card_fin, tokenCompressionRatio_def, div_self (Nat.cast_pos.mpr hn).ne',
    sub_self]

/-- Under uniform nonzero token energies, `subsetEnergySimilarity E S` equals
`1 - tokenCompressionRatio n S.card` (the naive linear baseline in
`fig:theoretical-vs-empirical`). -/
theorem subsetEnergySimilarity_of_const_eq_one_sub_cr {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (S : Finset (Fin n)) :
    subsetEnergySimilarity (fun _ : Fin n ↦ c) S = 1 - tokenCompressionRatio n S.card := by
  rw [subsetEnergySimilarity_of_const hc S, tokenCompressionRatio_def]
  ring

private lemma sortedEnergyList_frozenBoosted_sq {n : ℕ} (E : Fin n → ℝ)
    (hE : ∀ i, 0 ≤ E i) (frozen : Finset (Fin n)) :
    sortedEnergyList (frozenBoostedEnergy (fun i ↦ E i ^ 2) frozen) =
      sortedEnergyList (frozenBoostedEnergy E frozen) := by
  rw [sortedEnergyList_def, sortedEnergyList_def]
  congr 1
  ext i j
  simp only [decide_eq_decide]
  by_cases hi : i ∈ frozen <;> by_cases hj : j ∈ frozen
  · simp [frozenBoostedEnergy_def, hi, hj]
  · simp only [frozenBoostedEnergy_def, hi, ↓reduceIte, hj]
    have h1 : E j ^ 2 ≤ (∑ k : Fin n, E k ^ 2) + 1 :=
      (Finset.single_le_sum (fun k _ ↦ sq_nonneg (E k)) (Finset.mem_univ j)).trans (by linarith)
    have h2 : E j ≤ (∑ k : Fin n, E k) + 1 :=
      (Finset.single_le_sum (fun k _ ↦ hE k) (Finset.mem_univ j)).trans (by linarith)
    exact iff_of_true h1 h2
  · simp only [frozenBoostedEnergy_def, hi, ↓reduceIte, hj]
    have h1 : ¬ (∑ k : Fin n, E k ^ 2) + 1 ≤ E i ^ 2 := by
      linarith [Finset.single_le_sum (fun k _ ↦ sq_nonneg (E k)) (Finset.mem_univ i)]
    have h2 : ¬ (∑ k : Fin n, E k) + 1 ≤ E i := by
      linarith [Finset.single_le_sum (fun k _ ↦ hE k) (Finset.mem_univ i)]
    exact iff_of_false h1 h2
  · simp only [frozenBoostedEnergy_def, hi, ↓reduceIte, hj]
    exact sq_le_sq₀ (hE j) (hE i)

/-- **Squaring Compression-Efficiency Theorem (`lem:squaring`, `fig:ablation`)**: for nonnegative
energies `E` where frozen tokens dominate non-frozen tokens, squaring `E ↦ E ^ 2` preserves every
`entropyGateStepSet`, weakly increases `subsetEnergySimilarity` at every step, and for
`0 < initTemp`, `0 ≤ quenchRate`, nonzero total energy, and `fidelityThreshold ≤ 1`, yields a
larger-or-equal optimal quenching step, smaller-or-equal surviving token set, and higher-or-equal
compression ratio. -/
theorem entropyGate_squaring_improves_compression {n : ℕ} (E : Fin n → ℝ) (hE : ∀ i, 0 ≤ E i)
    (frozen : Finset (Fin n)) (hfrozen : ∀ i ∈ frozen, ∀ j ∉ frozen, E j ≤ E i)
    (cfg : EntropyGateConfig) :
    let E₂ : Fin n → ℝ := fun i ↦ E i ^ 2
    (∀ τ : ℕ, entropyGateStepSet E₂ frozen cfg τ = entropyGateStepSet E frozen cfg τ) ∧
      (∀ τ : ℕ, subsetEnergySimilarity E (entropyGateStepSet E frozen cfg τ) ≤
        subsetEnergySimilarity E₂ (entropyGateStepSet E₂ frozen cfg τ)) ∧
      (0 < cfg.initTemp → 0 ≤ cfg.quenchRate → ∑ i : Fin n, E i ≠ 0 →
        cfg.fidelityThreshold ≤ 1 →
        entropyGateOptimalStep E frozen cfg ≤ entropyGateOptimalStep E₂ frozen cfg ∧
          entropyGateSurvivingSet E₂ frozen cfg ⊆ entropyGateSurvivingSet E frozen cfg ∧
          tokenCompressionRatio n (entropyGateSurvivingSet E frozen cfg).card ≤
            tokenCompressionRatio n (entropyGateSurvivingSet E₂ frozen cfg).card) := by
  intro E₂
  have hstep_eq : ∀ τ : ℕ,
      entropyGateStepSet E₂ frozen cfg τ = entropyGateStepSet E frozen cfg τ := fun τ ↦ by
    rw [entropyGateStepSet_def, entropyGateStepSet_def]
    split_ifs
    · rfl
    · rw [detSurvivalSet_def, detSurvivalSet_def, topKIndices_def, topKIndices_def,
        sortedEnergyList_frozenBoosted_sq E hE frozen]
  have hcut : ∀ τ : ℕ, ∀ i ∈ entropyGateStepSet E frozen cfg τ,
      ∀ j ∉ entropyGateStepSet E frozen cfg τ, E j ≤ E i := by
    intro τ i hi j hj
    rw [entropyGateStepSet_def] at hi hj
    split_ifs at hi hj with hshort
    · exact absurd (Finset.mem_univ j) hj
    · rw [Finset.mem_union] at hi hj
      push Not at hj
      rcases hi with hi_f | hi_top
      · exact hfrozen i hi_f j hj.1
      · have hle := topKIndices_ge_of_notMem (frozenBoostedEnergy E frozen) _ hi_top hj.2
        by_cases hif : i ∈ frozen
        · exact hfrozen i hif j hj.1
        · rw [frozenBoostedEnergy_def, frozenBoostedEnergy_def,
            ite_eq_right_iff.mpr (fun h ↦ absurd h hif),
            ite_eq_right_iff.mpr (fun h ↦ absurd h hj.1)] at hle
          exact hle
  have hsim_le : ∀ τ : ℕ, subsetEnergySimilarity E (entropyGateStepSet E frozen cfg τ) ≤
      subsetEnergySimilarity E₂ (entropyGateStepSet E₂ frozen cfg τ) := fun τ ↦ by
    rw [hstep_eq τ]
    rcases eq_or_ne (∑ j : Fin n, E j ^ 2) 0 with hsq0 | hsq_ne
    · have hpt2 : ∀ j ∈ (Finset.univ : Finset (Fin n)), E j ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (E j)).mp hsq0
      have hpt : ∀ j : Fin n, E j = 0 := fun j ↦ sq_eq_zero_iff.mp (hpt2 j (Finset.mem_univ j))
      simp [subsetEnergySimilarity_def, E₂, hpt]
    · have hsq_pos : 0 < ∑ j : Fin n, E j ^ 2 :=
        lt_of_le_of_ne (Finset.sum_nonneg fun j _ ↦ sq_nonneg (E j)) hsq_ne.symm
      exact energy_squaring_preserved_ratio_le E (entropyGateStepSet E frozen cfg τ) hE
        (hcut τ) hsq_pos
  refine ⟨hstep_eq, hsim_le, fun hT₀ hα hsum hθ ↦ ?_⟩
  have hsum₂ : ∑ j : Fin n, E₂ j ≠ 0 := by
    intro hsq0
    have hpt2 : ∀ j ∈ (Finset.univ : Finset (Fin n)), E j ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg (E j)).mp hsq0
    have hpt : ∀ j : Fin n, E j = 0 := fun j ↦ sq_eq_zero_iff.mp (hpt2 j (Finset.mem_univ j))
    exact hsum (Finset.sum_eq_zero fun j _ ↦ hpt j)
  have hne₁ := entropyGateValid_nonempty E frozen cfg hsum hT₀.ne' hθ
  have hne₂ := entropyGateValid_nonempty E₂ frozen cfg hsum₂ hT₀.ne' hθ
  have hopt_le : entropyGateOptimalStep E frozen cfg ≤ entropyGateOptimalStep E₂ frozen cfg := by
    rw [entropyGateOptimalStep_def, entropyGateOptimalStep_def]
    dsimp only
    split_ifs
    exact Finset.max'_subset hne₁ fun τ hτ ↦ Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hτ).1, (Finset.mem_filter.mp hτ).2.trans (hsim_le τ)⟩
  have hsub : entropyGateSurvivingSet E₂ frozen cfg ⊆ entropyGateSurvivingSet E frozen cfg := by
    rw [entropyGateSurvivingSet_def, entropyGateSurvivingSet_def,
      hstep_eq (entropyGateOptimalStep E₂ frozen cfg)]
    exact entropyGateStepSet_antitone E frozen cfg hT₀ hα hopt_le
  exact ⟨hopt_le, hsub, by
    rw [tokenCompressionRatio_def, tokenCompressionRatio_def]
    exact sub_le_sub_left (div_le_div_of_nonneg_right
      (Nat.cast_le.mpr (Finset.card_le_card hsub)) (Nat.cast_nonneg n)) 1⟩

/-! ### 2. Pre-Configured Deployment Profiles and 49-Token Cooling Schedule -/

/-- Default evaluation profile (`α = 0.3, θ = 0.80`) with energy squaring enabled. -/
def defaultEvalProfile : EntropyGateConfig :=
  { weights := defaultEnergyWeights
    initTemp := 1
    quenchRate := 0.3
    fidelityThreshold := 0.80
    domainWindow := 5
    useSquaring := true
    maxSteps := 20
    minTokens := 50 }

/-- Definitional unfolding of `defaultEvalProfile`. -/
theorem defaultEvalProfile_def :
    defaultEvalProfile =
      { weights := defaultEnergyWeights, initTemp := 1, quenchRate := 0.3,
        fidelityThreshold := 0.80, domainWindow := 5, useSquaring := true,
        maxSteps := 20, minTokens := 50 } :=
  rfl

/-- General-purpose deployment profile `best` (`α = 0.3, θ = 0.85`). -/
def bestDeployProfile : EntropyGateConfig :=
  { defaultEvalProfile with fidelityThreshold := 0.85 }

/-- Definitional unfolding of `bestDeployProfile`. -/
theorem bestDeployProfile_def :
    bestDeployProfile = { defaultEvalProfile with fidelityThreshold := 0.85 } :=
  rfl

/-- Aggressive batch profile `maximum` (`α = 0.3, θ = 0.72`). -/
def maximumProfile : EntropyGateConfig :=
  { defaultEvalProfile with fidelityThreshold := 0.72 }

/-- Definitional unfolding of `maximumProfile`. -/
theorem maximumProfile_def :
    maximumProfile = { defaultEvalProfile with fidelityThreshold := 0.72 } :=
  rfl

/-- High-fidelity agentic profile `mild` (`α = 0.15, θ = 0.90`). -/
def mildProfile : EntropyGateConfig :=
  { defaultEvalProfile with quenchRate := 0.15, fidelityThreshold := 0.90 }

/-- Definitional unfolding of `mildProfile`. -/
theorem mildProfile_def :
    mildProfile = { defaultEvalProfile with quenchRate := 0.15, fidelityThreshold := 0.90 } :=
  rfl

/-- Code-heavy prompt profile `code` (`α = 0.3, θ = 0.85`). -/
def codeProfile : EntropyGateConfig :=
  { defaultEvalProfile with fidelityThreshold := 0.85 }

/-- Definitional unfolding of `codeProfile`. -/
theorem codeProfile_def :
    codeProfile = { defaultEvalProfile with fidelityThreshold := 0.85 } :=
  rfl

/-- System-prompt compression profile `system` (`α = 0.6, θ = 0.72`). -/
def systemProfile : EntropyGateConfig :=
  { defaultEvalProfile with quenchRate := 0.6, fidelityThreshold := 0.72 }

/-- Definitional unfolding of `systemProfile`. -/
theorem systemProfile_def :
    systemProfile = { defaultEvalProfile with quenchRate := 0.6, fidelityThreshold := 0.72 } :=
  rfl

/-- Upstream response profile `output` (`α = 0.8, θ = 0.68`). -/
def outputProfile : EntropyGateConfig :=
  { defaultEvalProfile with quenchRate := 0.8, fidelityThreshold := 0.68 }

/-- Definitional unfolding of `outputProfile`. -/
theorem outputProfile_def :
    outputProfile = { defaultEvalProfile with quenchRate := 0.8, fidelityThreshold := 0.68 } :=
  rfl

/-- Tool-use MCP profile `mcp` (`α = 0.15, θ = 0.88`). -/
def mcpProfile : EntropyGateConfig :=
  { defaultEvalProfile with quenchRate := 0.15, fidelityThreshold := 0.88 }

/-- Definitional unfolding of `mcpProfile`. -/
theorem mcpProfile_def :
    mcpProfile = { defaultEvalProfile with quenchRate := 0.15, fidelityThreshold := 0.88 } :=
  rfl

/-- Ablation profile without energy squaring (`α = 0.3, θ = 0.80, useSquaring = false`). -/
def noSquaringProfile : EntropyGateConfig :=
  { defaultEvalProfile with useSquaring := false }

/-- Definitional unfolding of `noSquaringProfile`. -/
theorem noSquaringProfile_def :
    noSquaringProfile = { defaultEvalProfile with useSquaring := false } :=
  rfl

/-- Exact ordering of fidelity thresholds across all pre-configured deployment profiles. -/
theorem profile_thresholds_ordered :
    outputProfile.fidelityThreshold < maximumProfile.fidelityThreshold ∧
      maximumProfile.fidelityThreshold = systemProfile.fidelityThreshold ∧
      systemProfile.fidelityThreshold < defaultEvalProfile.fidelityThreshold ∧
      defaultEvalProfile.fidelityThreshold = noSquaringProfile.fidelityThreshold ∧
      noSquaringProfile.fidelityThreshold < bestDeployProfile.fidelityThreshold ∧
      bestDeployProfile.fidelityThreshold = codeProfile.fidelityThreshold ∧
      codeProfile.fidelityThreshold < mcpProfile.fidelityThreshold ∧
      mcpProfile.fidelityThreshold < mildProfile.fidelityThreshold := by
  rw [outputProfile_def, maximumProfile_def, systemProfile_def, noSquaringProfile_def,
    bestDeployProfile_def, codeProfile_def, mcpProfile_def, mildProfile_def,
    defaultEvalProfile_def]
  dsimp only
  norm_num

private lemma detSurvivalCount_fin49_step (τ k : ℕ) (hk : 0 < k)
    (hlo : (k : ℝ) - 1 < (49 : ℝ) * ((1 / (1 + (0.3 : ℝ) * (τ : ℝ))) / 1))
    (hhi : (49 : ℝ) * ((1 / (1 + (0.3 : ℝ) * (τ : ℝ))) / 1) ≤ k) :
    detSurvivalCount 49 1 (quenchingTemp 1 0.3 τ) = k := by
  rw [detSurvivalCount_def, quenchingTemp_def, Nat.ceil_eq_iff (R := ℝ) hk.ne']
  rw [Nat.cast_sub hk, Nat.cast_one]
  exact ⟨hlo, hhi⟩

/-- Exact deterministic survival counts `49, 23, 20, 10, 7` at steps `τ = 0, 4, 5, 13, 20` for
a 49-token prompt with `T₀ = 1` and `α = 0.3`, together with the step-4 compression ratio
`26 / 49 ≈ 0.531`. -/
theorem coolingCurve_fin49_values :
    detSurvivalCount 49 1 (quenchingTemp 1 0.3 0) = 49 ∧
      detSurvivalCount 49 1 (quenchingTemp 1 0.3 4) = 23 ∧
      detSurvivalCount 49 1 (quenchingTemp 1 0.3 5) = 20 ∧
      detSurvivalCount 49 1 (quenchingTemp 1 0.3 13) = 10 ∧
      detSurvivalCount 49 1 (quenchingTemp 1 0.3 20) = 7 ∧
      tokenCompressionRatio 49 23 = 26 / 49 ∧
      |tokenCompressionRatio 49 23 - 0.531| < 0.0005 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact detSurvivalCount_fin49_step 0 49 (by decide) (by norm_num) (by norm_num)
  · exact detSurvivalCount_fin49_step 4 23 (by decide) (by norm_num) (by norm_num)
  · exact detSurvivalCount_fin49_step 5 20 (by decide) (by norm_num) (by norm_num)
  · exact detSurvivalCount_fin49_step 13 10 (by decide) (by norm_num) (by norm_num)
  · exact detSurvivalCount_fin49_step 20 7 (by decide) (by norm_num) (by norm_num)
  · rw [tokenCompressionRatio_def]
    norm_num
  · rw [tokenCompressionRatio_def]
    norm_num

/-! ### 3. Combined Memory-Compression Composition Bound -/

/-- Exact disjoint-partition combined token reduction `p * (1 - r) + (1 - p) * cr` when fraction
`p` of tokens is replaced by references of relative cost `r` and fraction `1 - p` is compressed
at ratio `cr`. -/
def combinedReductionDisjoint (p r cr : ℝ) : ℝ :=
  p * (1 - r) + (1 - p) * cr

/-- Definitional unfolding of `combinedReductionDisjoint`. -/
theorem combinedReductionDisjoint_def (p r cr : ℝ) :
    combinedReductionDisjoint p r cr = p * (1 - r) + (1 - p) * cr :=
  rfl

/-- Multiplicative composition `1 - (1 - rMem) * (1 - rQuench)` of independent reduction rates
`rMem` and `rQuench`. -/
def combinedReductionMultiplicative (rMem rQuench : ℝ) : ℝ :=
  1 - (1 - rMem) * (1 - rQuench)

/-- Definitional unfolding of `combinedReductionMultiplicative`. -/
theorem combinedReductionMultiplicative_def (rMem rQuench : ℝ) :
    combinedReductionMultiplicative rMem rQuench = 1 - (1 - rMem) * (1 - rQuench) :=
  rfl

/-- Exact derivation of `combinedReductionDisjoint p r cr` from total session token count
`T ≠ 0`. -/
theorem combinedReductionDisjoint_from_tokens {T : ℝ} (hT : T ≠ 0) (p r cr : ℝ) :
    (T - (r * (p * T) + (1 - cr) * ((1 - p) * T))) / T =
      combinedReductionDisjoint p r cr := by
  rw [combinedReductionDisjoint_def]
  field_simp
  ring

/-- Exact algebraic discrepancy `p * r * cr` between multiplicative composition
`combinedReductionMultiplicative (p * (1 - r)) cr` and `combinedReductionDisjoint p r cr`,
together with the exact equality characterization `p * r * cr = 0`. -/
theorem combinedReduction_sub_eq (p r cr : ℝ) :
    combinedReductionMultiplicative (p * (1 - r)) cr - combinedReductionDisjoint p r cr =
        p * r * cr ∧
      (combinedReductionMultiplicative (p * (1 - r)) cr = combinedReductionDisjoint p r cr ↔
        p * r * cr = 0) := by
  have hsub : combinedReductionMultiplicative (p * (1 - r)) cr -
      combinedReductionDisjoint p r cr = p * r * cr := by
    rw [combinedReductionMultiplicative_def, combinedReductionDisjoint_def]
    ring
  exact ⟨hsub, by rw [← sub_eq_zero, hsub]⟩

/-- Exact range bounds and operating-point evaluations for combined memory-compression reduction
across agentic workload intervals (`thm:combined-bound`). -/
theorem combinedReduction_range_and_point :
    combinedReductionDisjoint 0.9 0.01 0.6 = 0.951 ∧
      combinedReductionDisjoint 0.7 0.01 0.4 = 0.813 ∧
      (∀ p cr : ℝ, p ∈ Set.Icc (0.7 : ℝ) 0.9 → cr ∈ Set.Icc (0.4 : ℝ) 0.6 →
        combinedReductionDisjoint p 0.01 cr ∈ Set.Icc (0.813 : ℝ) 0.951 ∧
          combinedReductionDisjoint p 0.01 cr ≤ 0.96 ∧
          combinedReductionMultiplicative (p * (1 - 0.01)) cr ≤ 0.96) ∧
      (∀ p cr : ℝ, p ∈ Set.Icc (0.8 : ℝ) 0.9 → cr ∈ Set.Icc (0.45 : ℝ) 0.6 →
        combinedReductionDisjoint p 0.01 cr ∈ Set.Icc (0.88 : ℝ) 0.96) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [combinedReductionDisjoint_def]
    norm_num
  · rw [combinedReductionDisjoint_def]
    norm_num
  · intro p cr ⟨hp_lo, hp_hi⟩ ⟨hcr_lo, hcr_hi⟩
    rw [combinedReductionDisjoint_def, combinedReductionMultiplicative_def]
    refine ⟨⟨by nlinarith, by nlinarith⟩, by nlinarith, by nlinarith⟩
  · intro p cr ⟨hp_lo, hp_hi⟩ ⟨hcr_lo, hcr_hi⟩
    rw [combinedReductionDisjoint_def]
    exact ⟨by nlinarith, by nlinarith⟩

/-! ### 4. Agentic Fidelity Requirement -/

/-- Expected number of incorrect tool calls `∑' n : ℕ, (n : ℝ) * δ ^ n * (1 - δ)` before
convergence when each call errs independently with probability `δ`. -/
noncomputable def expectedIncorrectToolCalls (δ : ℝ) : ℝ :=
  ∑' n : ℕ, (n : ℝ) * δ ^ n * (1 - δ)

/-- Definitional unfolding of `expectedIncorrectToolCalls`. -/
theorem expectedIncorrectToolCalls_def (δ : ℝ) :
    expectedIncorrectToolCalls δ = ∑' n : ℕ, (n : ℝ) * δ ^ n * (1 - δ) :=
  rfl

/-- Shifting the index of `expectedIncorrectToolCalls` to start at `k + 1 ≥ 1`. -/
theorem expectedIncorrectToolCalls_eq_shift (δ : ℝ) :
    expectedIncorrectToolCalls δ = ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * δ ^ (k + 1) * (1 - δ) := by
  rw [expectedIncorrectToolCalls_def]
  by_cases hsum : Summable (fun n : ℕ ↦ (n : ℝ) * δ ^ n * (1 - δ))
  · rw [hsum.tsum_eq_zero_add]
    simp
  · have hsum' : ¬ Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) * δ ^ (k + 1) * (1 - δ)) :=
      fun h ↦ hsum ((summable_nat_add_iff 1).mp h)
    rw [tsum_eq_zero_of_not_summable hsum, tsum_eq_zero_of_not_summable hsum']

/-- Closed-form evaluation `expectedIncorrectToolCalls δ = δ / (1 - δ)` for `0 ≤ δ < 1`. -/
theorem expectedIncorrectToolCalls_eq {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    expectedIncorrectToolCalls δ = δ / (1 - δ) := by
  have hnorm : ‖δ‖ < 1 := by
    rw [Real.norm_of_nonneg hδ0]
    exact hδ1
  have hhas : HasSum (fun n : ℕ ↦ (n : ℝ) * δ ^ n) (δ / (1 - δ) ^ 2) :=
    hasSum_coe_mul_geometric_of_norm_lt_one hnorm
  have hmul : HasSum (fun n : ℕ ↦ (n : ℝ) * δ ^ n * (1 - δ))
      ((δ / (1 - δ) ^ 2) * (1 - δ)) :=
    hhas.mul_right (1 - δ)
  rw [expectedIncorrectToolCalls_def, hmul.tsum_eq]
  have h1δ : 1 - δ ≠ 0 := sub_ne_zero.mpr hδ1.ne'
  field_simp

/-- For `0 ≤ δ < 1`, at most one expected incorrect tool call occurs iff `δ ≤ 1 / 2`. -/
theorem expectedIncorrectToolCalls_le_one_iff {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1) :
    expectedIncorrectToolCalls δ ≤ 1 ↔ δ ≤ 1 / 2 := by
  rw [expectedIncorrectToolCalls_eq hδ0 hδ1, div_le_one (sub_pos.mpr hδ1)]
  constructor <;> intro h <;> linarith

private lemma agentic_threshold_iff {L : ℝ} (hL : 0 < L) (θ x : ℝ) :
    (1 - θ) * L ≤ x ↔ 1 - x / L ≤ θ := by
  rw [sub_le_comm, le_div_iff₀ hL]

/-- **Agentic Single-Error Fidelity Threshold**: for `M > 1` tools and per-call error probability
`0 ≤ δ ≤ (1 - θ) * Real.log M`, requiring `1 - (1 / 2) / Real.log M ≤ θ` ensures `δ ≤ 1 / 2`
and `expectedIncorrectToolCalls δ ≤ 1`. -/
theorem agentic_fidelity_at_most_one_error {M : ℕ} {θ δ : ℝ} (hM : 1 < M) (hδ0 : 0 ≤ δ)
    (hδ_bound : δ ≤ (1 - θ) * Real.log (M : ℝ)) :
    ((1 - θ) * Real.log (M : ℝ) ≤ 1 / 2 ↔ 1 - (1 / 2) / Real.log (M : ℝ) ≤ θ) ∧
      (1 - (1 / 2) / Real.log (M : ℝ) ≤ θ → δ ≤ 1 / 2 ∧ expectedIncorrectToolCalls δ ≤ 1) := by
  have hlog : 0 < Real.log (M : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hM)
  have hiff := agentic_threshold_iff hlog θ (1 / 2)
  refine ⟨hiff, fun hθ ↦ ?_⟩
  have hδ_half : δ ≤ 1 / 2 := hδ_bound.trans (hiff.mpr hθ)
  have hδ1 : δ < 1 := by linarith
  exact ⟨hδ_half, (expectedIncorrectToolCalls_le_one_iff hδ0 hδ1).mpr hδ_half⟩

/-- **General Agentic Error Fidelity Threshold**: for `M > 1` tools, tolerance `0 ≤ ε`, and
`0 ≤ δ ≤ (1 - θ) * Real.log M`:
(1) `(1 - θ) * Real.log M ≤ ε ↔ 1 - ε / Real.log M ≤ θ` (hence `δ ≤ ε`);
(2) under the exact threshold `1 - (ε / (1 + ε)) / Real.log M ≤ θ`, the expected incorrect tool
call count satisfies `expectedIncorrectToolCalls δ ≤ ε`. -/
theorem agentic_fidelity_eps_bound {M : ℕ} {ε θ δ : ℝ} (hM : 1 < M) (hε : 0 ≤ ε) (hδ0 : 0 ≤ δ)
    (hδ_bound : δ ≤ (1 - θ) * Real.log (M : ℝ)) :
    ((1 - θ) * Real.log (M : ℝ) ≤ ε ↔ 1 - ε / Real.log (M : ℝ) ≤ θ) ∧
      (1 - ε / Real.log (M : ℝ) ≤ θ → δ ≤ ε) ∧
      (1 - (ε / (1 + ε)) / Real.log (M : ℝ) ≤ θ → expectedIncorrectToolCalls δ ≤ ε) := by
  have hlog : 0 < Real.log (M : ℝ) := Real.log_pos (Nat.one_lt_cast.mpr hM)
  have hiff := agentic_threshold_iff hlog θ ε
  refine ⟨hiff, fun hθ ↦ hδ_bound.trans (hiff.mpr hθ), fun hθ_exact ↦ ?_⟩
  have h1ε : 0 < 1 + ε := by linarith
  have hmul_le : (1 - θ) * Real.log (M : ℝ) ≤ ε / (1 + ε) :=
    (agentic_threshold_iff hlog θ (ε / (1 + ε))).mpr hθ_exact
  have hδ_le : δ ≤ ε / (1 + ε) := hδ_bound.trans hmul_le
  have hfrac_lt : ε / (1 + ε) < 1 := (div_lt_one h1ε).mpr (by linarith)
  have hδ1 : δ < 1 := hδ_le.trans_lt hfrac_lt
  rw [expectedIncorrectToolCalls_eq hδ0 hδ1, div_le_iff₀ (sub_pos.mpr hδ1)]
  have hprod : δ * (1 + ε) ≤ ε := (le_div_iff₀ h1ε).mp hδ_le
  linarith

/-- Operating-point comparison for `M = 30` tools:
`0.85 < 1 - (1 / 2) / Real.log 30 < 0.88` and `0.90 < 1 - 0.05 / Real.log 30`. -/
theorem agentic_fidelity_thirty_tools :
    bestDeployProfile.fidelityThreshold < 1 - (1 / 2) / Real.log (30 : ℕ) ∧
      1 - (1 / 2) / Real.log (30 : ℕ) < mcpProfile.fidelityThreshold ∧
      mildProfile.fidelityThreshold < 1 - (0.05 : ℝ) / Real.log (30 : ℕ) := by
  set L : ℝ := Real.log (30 : ℕ)
  have hL_gt : (3.4 : ℝ) < L := by
    have hexp3 : Real.exp 3 < (20.086 : ℝ) := by
      have hlt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      calc
        Real.exp 3 = (Real.exp 1) ^ 3 := by rw [← Real.exp_nat_mul]; norm_num
        _ < (2.7182818286 : ℝ) ^ 3 := by gcongr
        _ < 20.086 := by norm_num
    have hexp04 : Real.exp 0.4 ≤ (1.492 : ℝ) := by
      have h := Real.exp_bound (x := (0.4 : ℝ)) (by norm_num) (n := 4)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero] at h
      norm_num at h
      linarith [(abs_sub_le_iff.mp h).1]
    have hmul : Real.exp 3.4 < (30 : ℝ) := by
      rw [show (3.4 : ℝ) = 3 + 0.4 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 3, Real.exp_pos 0.4]
    simpa [L] using Real.log_lt_log (Real.exp_pos 3.4) hmul
  have hL_lt : L < (3.41 : ℝ) := by
    have hexp3 : (20.085 : ℝ) < Real.exp 3 := by
      have hgt : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
      calc
        (20.085 : ℝ) < (2.7182818283 : ℝ) ^ 3 := by norm_num
        _ < (Real.exp 1) ^ 3 := by gcongr
        _ = Real.exp 3 := by rw [← Real.exp_nat_mul]; norm_num
    have hexp041 : (1.4938 : ℝ) ≤ Real.exp 0.41 := by
      have h := Real.exp_bound (x := (0.41 : ℝ)) (by norm_num) (n := 4)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, Finset.sum_range_zero] at h
      norm_num at h
      linarith [(abs_sub_le_iff.mp h).2]
    have hmul : (30 : ℝ) < Real.exp 3.41 := by
      rw [show (3.41 : ℝ) = 3 + 0.41 by norm_num, Real.exp_add]
      nlinarith
    simpa [L] using Real.log_lt_log (by norm_num) hmul
  have hL_pos : 0 < L := by linarith
  have h1 : (0.12 : ℝ) < (1 / 2 : ℝ) / L := by
    rw [lt_div_iff₀ hL_pos]; linarith
  have h2 : (1 / 2 : ℝ) / L < (0.15 : ℝ) := by
    rw [div_lt_iff₀ hL_pos]; linarith
  have h3 : (0.05 : ℝ) / L < (0.10 : ℝ) := by
    rw [div_lt_iff₀ hL_pos]; linarith
  rw [bestDeployProfile_def, mcpProfile_def, mildProfile_def, defaultEvalProfile_def]
  dsimp only
  exact ⟨by linarith, by linarith, by linarith⟩

/-! ### 5. Structural Multi-Turn Compression -/

/-- Message role within a multi-turn agentic conversation. -/
inductive TurnRole
  | system
  | user
  | assistant
  deriving DecidableEq, Repr

/-- Metadata for a single conversation turn in structural multi-turn compression. -/
@[ext]
structure ConversationTurn where
  /-- Role of the turn (`system`, `user`, or `assistant`). -/
  role : TurnRole
  /-- Whether the turn contains `tool_use` or `tool_result` blocks. -/
  hasToolBlock : Bool
  /-- Character length of the turn's text content. -/
  charLen : ℕ

/-- Structural protection predicate for turn `i` in a `T`-turn conversation with minimum
compressible length `Lmin`: freezes (1) the live user query at `i + 1 = T`, (2) turns with tool
blocks, (3) system messages, and (4) turns shorter than `Lmin` characters. -/
def isFrozenTurn (T Lmin : ℕ) (turn : ConversationTurn) (i : ℕ) : Bool :=
  (turn.role == .user && i + 1 == T) ||
    turn.hasToolBlock ||
    (turn.role == .system) ||
    (turn.charLen < Lmin)

/-- Definitional unfolding of `isFrozenTurn`. -/
theorem isFrozenTurn_def (T Lmin : ℕ) (turn : ConversationTurn) (i : ℕ) :
    isFrozenTurn T Lmin turn i =
      ((turn.role == .user && i + 1 == T) ||
        turn.hasToolBlock ||
        (turn.role == .system) ||
        (turn.charLen < Lmin)) :=
  rfl

/-- Protection rule (1): the live user message at the final turn `i + 1 = T` is frozen. -/
theorem isFrozenTurn_live_user (T Lmin : ℕ) (turn : ConversationTurn) (i : ℕ)
    (hrole : turn.role = .user) (hi : i + 1 = T) :
    isFrozenTurn T Lmin turn i = true := by
  simp [isFrozenTurn_def, hrole, hi]

/-- Protection rule (2): any message containing `tool_use` or `tool_result` blocks is frozen. -/
theorem isFrozenTurn_tool_block (T Lmin : ℕ) (turn : ConversationTurn) (i : ℕ)
    (htool : turn.hasToolBlock = true) :
    isFrozenTurn T Lmin turn i = true := by
  simp [isFrozenTurn_def, htool]

/-- Protection rule (3): all system messages are frozen. -/
theorem isFrozenTurn_system (T Lmin : ℕ) (turn : ConversationTurn) (i : ℕ)
    (hsys : turn.role = .system) :
    isFrozenTurn T Lmin turn i = true := by
  simp [isFrozenTurn_def, hsys]

/-- Protection rule (4): text blocks shorter than `Lmin` characters are frozen. -/
theorem isFrozenTurn_short (T Lmin : ℕ) (turn : ConversationTurn) (i : ℕ)
    (hshort : turn.charLen < Lmin) :
    isFrozenTurn T Lmin turn i = true := by
  simp [isFrozenTurn_def, hshort]

/-- Turn-decayed initial temperature `T₀ * max 0.05 (γ ^ ((T - P) - i))` for turn `i` in a
`T`-turn conversation with `P` protected recent turns and decay factor `γ ∈ (0, 1]`. -/
def turnInitialTemp (T₀ γ : ℝ) (T P i : ℕ) : ℝ :=
  T₀ * max 0.05 (γ ^ ((T - P) - i))

/-- Definitional unfolding of `turnInitialTemp`. -/
theorem turnInitialTemp_def (T₀ γ : ℝ) (T P i : ℕ) :
    turnInitialTemp T₀ γ T P i = T₀ * max 0.05 (γ ^ ((T - P) - i)) :=
  rfl

/-- Recent turns `T - P ≤ i` receive the full unattenuated initial temperature `T₀`. -/
theorem turnInitialTemp_recent_eq (T₀ γ : ℝ) (T P i : ℕ) (hi : T - P ≤ i) :
    turnInitialTemp T₀ γ T P i = T₀ := by
  rw [turnInitialTemp_def, Nat.sub_eq_zero_of_le hi, pow_zero]
  norm_num

/-- Turn-decayed initial temperature never falls below the floor `0.05 * T₀` when `0 ≤ T₀`. -/
theorem turnInitialTemp_floor (T₀ γ : ℝ) (T P i : ℕ) (hT₀ : 0 ≤ T₀) :
    0.05 * T₀ ≤ turnInitialTemp T₀ γ T P i := by
  rw [turnInitialTemp_def]
  nlinarith [le_max_left (0.05 : ℝ) (γ ^ ((T - P) - i))]

/-- Turn-decayed initial temperature is strictly positive whenever `0 < T₀`. -/
theorem turnInitialTemp_pos (T₀ γ : ℝ) (T P i : ℕ) (hT₀ : 0 < T₀) :
    0 < turnInitialTemp T₀ γ T P i := by
  linarith [turnInitialTemp_floor T₀ γ T P i hT₀.le]

/-- For `0 ≤ T₀` and `γ ∈ [0, 1]`, `turnInitialTemp` is monotone in turn index `i` (older turns
receive lower initial temperature and more aggressive quenching). -/
theorem turnInitialTemp_mono {T₀ γ : ℝ} (hT₀ : 0 ≤ T₀) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (T P : ℕ) {i j : ℕ} (hij : i ≤ j) :
    turnInitialTemp T₀ γ T P i ≤ turnInitialTemp T₀ γ T P j := by
  rw [turnInitialTemp_def, turnInitialTemp_def]
  refine mul_le_mul_of_nonneg_left (max_le_max_left 0.05 ?_) hT₀
  exact pow_le_pow_of_le_one hγ0 hγ1 (by omega)

/-- Exact verification of the 7-turn agentic session temperatures (`T = 7, P = 2, γ = 0.7, T₀ = 1`)
at turns `0, 1, 5, 6` (`0.16807, 0.2401, 1, 1`). -/
theorem turnInitialTemp_seven_turn_session :
    turnInitialTemp 1 0.7 7 2 0 = 0.16807 ∧
      turnInitialTemp 1 0.7 7 2 1 = 0.2401 ∧
      turnInitialTemp 1 0.7 7 2 5 = 1 ∧
      turnInitialTemp 1 0.7 7 2 6 = 1 := by
  rw [turnInitialTemp_def, turnInitialTemp_def, turnInitialTemp_def, turnInitialTemp_def]
  norm_num

/-- Concrete 7-turn agentic conversation session from `sec:agentic-loops`: turns `0, 1, 5` are
compressible spans, turns `2, 3` contain tool blocks, turn `4` is a short follow-up (`< 50` chars),
and turn `6` is the live user query. -/
def sevenTurnAgenticSession : Fin 7 → ConversationTurn
  | ⟨0, _⟩ => ⟨.user, false, 120⟩
  | ⟨1, _⟩ => ⟨.assistant, false, 140⟩
  | ⟨2, _⟩ => ⟨.assistant, true, 90⟩
  | ⟨3, _⟩ => ⟨.user, true, 110⟩
  | ⟨4, _⟩ => ⟨.user, false, 20⟩
  | ⟨5, _⟩ => ⟨.assistant, false, 100⟩
  | ⟨6, _⟩ => ⟨.user, false, 80⟩

/-- Verification of structural protection and turn-decayed initial temperatures across all 7 turns
of `sevenTurnAgenticSession` (`T = 7, P = 2, γ = 0.7, T₀ = 1, Lmin = 50`). -/
theorem sevenTurnAgenticSession_spec :
    isFrozenTurn 7 50 (sevenTurnAgenticSession 0) 0 = false ∧
      isFrozenTurn 7 50 (sevenTurnAgenticSession 1) 1 = false ∧
      isFrozenTurn 7 50 (sevenTurnAgenticSession 2) 2 = true ∧
      isFrozenTurn 7 50 (sevenTurnAgenticSession 3) 3 = true ∧
      isFrozenTurn 7 50 (sevenTurnAgenticSession 4) 4 = true ∧
      isFrozenTurn 7 50 (sevenTurnAgenticSession 5) 5 = false ∧
      isFrozenTurn 7 50 (sevenTurnAgenticSession 6) 6 = true ∧
      turnInitialTemp 1 0.7 7 2 0 = 0.16807 ∧
      turnInitialTemp 1 0.7 7 2 1 = 0.2401 ∧
      turnInitialTemp 1 0.7 7 2 5 = 1 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    turnInitialTemp_seven_turn_session.1, turnInitialTemp_seven_turn_session.2.1,
    turnInitialTemp_seven_turn_session.2.2.1⟩

/-! ### 6. End-to-End Intended-Domain Pipeline Witness -/

private lemma exp_neg_le_inv_pow {x : ℝ} (m : ℕ) (hm : 0 < m) (hx : 0 ≤ x) :
    Real.exp (-x) ≤ 1 / (1 + x / (m : ℝ)) ^ m := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1 : 1 + x / (m : ℝ) ≤ Real.exp (x / (m : ℝ)) := by
    simpa [add_comm] using Real.add_one_le_exp (x / (m : ℝ))
  have hpos : 0 < 1 + x / (m : ℝ) := by positivity
  have hpow : (1 + x / (m : ℝ)) ^ m ≤ Real.exp x := by
    calc
      (1 + x / (m : ℝ)) ^ m ≤ (Real.exp (x / (m : ℝ))) ^ m := pow_le_pow_left₀ hpos.le h1 m
      _ = Real.exp x := by rw [← Real.exp_nat_mul]; field_simp
  rw [Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (pow_pos hpos m) hpow

private lemma pow_one_sub_le_exp_neg {x : ℝ} (m : ℕ) (hm : 0 < m) (hxm : x ≤ m) :
    (1 - x / (m : ℝ)) ^ m ≤ Real.exp (-x) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have h1 : 1 - x / (m : ℝ) ≤ Real.exp (-x / (m : ℝ)) := by
    rw [sub_eq_add_neg, add_comm, neg_div]
    exact Real.add_one_le_exp (-(x / (m : ℝ)))
  have hnn : 0 ≤ 1 - x / (m : ℝ) := sub_nonneg.mpr ((div_le_one hm_pos).mpr hxm)
  calc
    (1 - x / (m : ℝ)) ^ m ≤ (Real.exp (-x / (m : ℝ))) ^ m := pow_le_pow_left₀ hnn h1 m
    _ = Real.exp (-x) := by rw [← Real.exp_nat_mul]; field_simp

private lemma topKIndices_eq_of_strict_gt {n : ℕ} (E : Fin n → ℝ) (S : Finset (Fin n)) (k : ℕ)
    (hk : S.card = k) (hkn : k ≤ n) (hgt : ∀ i ∈ S, ∀ j ∉ S, E j < E i) :
    topKIndices E k = S := by
  have hsub : S ⊆ topKIndices E k := topKIndices_preserves_frozen E S hgt hk.le
  have hcard : (topKIndices E k).card ≤ S.card := by
    rw [topKIndices_card, min_eq_left hkn, hk]
  exact (Finset.eq_of_subset_of_card_le hsub hcard).symm

private lemma witness_mid_bounds {s s_hi lo e hi a b : ℝ} (hs_lo : (2 / 265 : ℝ) ≤ s)
    (hs_hi : s ≤ s_hi) (hlo : lo ≤ e) (hhi : e ≤ hi) (hlo_nn : 0 ≤ lo)
    (ha : a < (0.5 * (2 / 265) + 0.3 * 0.85 + 0.2 * (0.1 + 0.8 * lo)) ^ 2)
    (hb : (0.5 * s_hi + 0.3 * 0.85 + 0.2 * (0.1 + 0.8 * hi)) ^ 2 < b) :
    a < (0.5 * s + 0.3 * 0.85 + 0.2 * (0.1 + 0.8 * e)) ^ 2 ∧
      (0.5 * s + 0.3 * 0.85 + 0.2 * (0.1 + 0.8 * e)) ^ 2 < b := by
  have hnn1 : 0 ≤ 0.5 * (2 / 265 : ℝ) + 0.3 * 0.85 + 0.2 * (0.1 + 0.8 * lo) := by positivity
  have hnn2 : 0 ≤ 0.5 * s + 0.3 * 0.85 + 0.2 * (0.1 + 0.8 * e) := by linarith [hlo_nn]
  exact ⟨ha.trans_le (pow_le_pow_left₀ hnn1 (by linarith) 2),
    (pow_le_pow_left₀ hnn2 (by linarith) 2).trans_lt hb⟩

private lemma finset_sum_four_eq {α : Type*} [AddCommMonoid α] (f : Fin 9 → α)
    (a b c d : Fin 9) (hab : a ∉ ({b, c, d} : Finset (Fin 9)))
    (hbc : b ∉ ({c, d} : Finset (Fin 9))) (hcd : c ∉ ({d} : Finset (Fin 9))) :
    ∑ i ∈ ({a, b, c, d} : Finset (Fin 9)), f i = f a + (f b + (f c + f d)) := by
  rw [Finset.sum_insert hab, Finset.sum_insert hbc, Finset.sum_insert hcd, Finset.sum_singleton]

private lemma witness_step_eq (E : Fin 9 → ℝ) (frozen : Finset (Fin 9)) (cfg : EntropyGateConfig)
    (hmin : cfg.minTokens ≤ 9) (τ k : ℕ) (S : Finset (Fin 9)) (hk : S.card = k) (hk9 : k ≤ 9)
    (hsub : frozen ⊆ S)
    (hcnt : detSurvivalCount 9 cfg.initTemp (quenchingTemp cfg.initTemp cfg.quenchRate τ) = k)
    (hsep : ∀ i ∈ S, ∀ j ∉ S, frozenBoostedEnergy E frozen j < frozenBoostedEnergy E frozen i) :
    entropyGateStepSet E frozen cfg τ = S := by
  have htop : detSurvivalSet (frozenBoostedEnergy E frozen) cfg.initTemp
      (quenchingTemp cfg.initTemp cfg.quenchRate τ) = S := by
    rw [detSurvivalSet_def, hcnt]
    exact topKIndices_eq_of_strict_gt _ S k hk hk9 hsep
  rw [entropyGateStepSet_def, ite_eq_right_iff.mpr (by omega), htop,
    Finset.union_eq_right.mpr hsub]

/-- End-to-end intended-domain witness running the full Entropy Gate pipeline on a 9-token
security-audit prompt (`audit`, `sql`, `injection`, `login`, `query`, plus four repeated filler
tokens) with overlapping multi-chunk TF-IDF, syntactic roles, task-defining verb proximity,
energy squaring, and a frozen token, proving strict compression, frozen-token preservation,
domain energy boost, and fidelity gate satisfaction. -/
theorem exists_entropyGate_endToEnd_witness :
    ∃ (n K : ℕ) (p : Fin n → Fin 256) (chunks : Fin K → Finset (Fin 256))
      (roles : Fin n → SyntacticRole) (taskVerbs frozen : Finset (Fin n))
      (cfg : EntropyGateConfig),
      0 < n ∧
        let E := entropyGateBaseEnergy p chunks roles taskVerbs cfg
        let S := entropyGateSurvivingSet E frozen cfg
        0 < tokenCompressionRatio n S.card ∧
          frozen ⊆ S ∧
          (∀ i ∈ S, (0.3 : ℝ) < domainEnergy taskVerbs cfg.domainWindow i) ∧
          cfg.fidelityThreshold ≤ subsetEnergySimilarity E S := by
  let p : Fin 9 → Fin 256 := fun i ↦ if i.1 < 5 then ⟨i.1, by omega⟩ else 5
  let chunks : Fin 2 → Finset (Fin 256) := fun k ↦ overlappingChunk p 7 2 k.1
  let roles : Fin 9 → SyntacticRole := fun i ↦
    if i.1 = 0 then .comment else if i.1 < 5 then .keyword else .whitespace
  let taskVerbs : Finset (Fin 9) := {0}
  let frozen : Finset (Fin 9) := {0}
  let cfg : EntropyGateConfig := { bestDeployProfile with minTokens := 4 }
  let E := entropyGateBaseEnergy p chunks roles taskVerbs cfg
  let S₄ : Finset (Fin 9) := Finset.univ.filter fun i : Fin 9 ↦ i.1 < 5
  let S₅ : Finset (Fin 9) := Finset.univ.filter fun i : Fin 9 ↦ i.1 < 4
  have hE_nn : ∀ i, 0 ≤ E i := entropyGateBaseEnergy_nonneg p chunks roles taskVerbs cfg
  have hfreq_lt5 : ∀ i : Fin 9, i.1 < 5 → tokenFreq p (p i) = 1 := by
    intro i hi
    have hfilt : Finset.univ.filter (fun k : Fin 9 ↦ p k = p i) = {i} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, p]
      by_cases hk : k.1 < 5
      · rw [ite_eq_left_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
        simp only [Fin.ext_iff]
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk), ite_eq_left_iff.mpr (by omega)]
        simp only [Fin.ext_iff]
        omega
    rw [tokenFreq_def, hfilt, Finset.card_singleton]
  have hstat_lo : ∀ i : Fin 9, (2 / 265 : ℝ) ≤ statEnergy p chunks (p i) := by
    intro i
    have h1 : 1 ≤ tokenFreq p (p i) := by
      rw [tokenFreq_def]
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩⟩
    have h1r : (1 : ℝ) ≤ tokenFreq p (p i) := Nat.one_le_cast.mpr h1
    rw [statEnergy_def, termFreq_def]
    simp only [Fintype.card_fin]
    have htf : (2 / 265 : ℝ) ≤ ((tokenFreq p (p i) : ℝ) + 1) / ((9 : ℝ) + 256) := by
      rw [div_le_div_iff₀ (by norm_num) (by norm_num)]
      linarith
    have hidf : 1 ≤ inverseDocFreq chunks (p i) := inverseDocFreq_ge_one chunks (p i)
    have htf_nn : (0 : ℝ) ≤ ((tokenFreq p (p i) : ℝ) + 1) / ((9 : ℝ) + 256) := by positivity
    simpa using mul_le_mul htf hidf zero_le_one htf_nn
  have hstat_hi : ∀ i : Fin 9, i.1 < 5 → statEnergy p chunks (p i) ≤ (5 / 265 : ℝ) := by
    intro i hi
    have hidf : inverseDocFreq chunks (p i) ≤ (5 / 2 : ℝ) := by
      rw [inverseDocFreq_def]
      have hdiv : ((2 : ℝ) + 1) / ((chunkDocFreq chunks (p i) : ℝ) + 1) ≤ 3 := by
        rw [div_le_iff₀ (by positivity)]
        linarith [Nat.cast_nonneg (α := ℝ) (chunkDocFreq chunks (p i))]
      have hlog3 : Real.log 3 ≤ (3 / 2 : ℝ) := by
        have h3 : (3 : ℝ) = (3 / 2 : ℝ) * 2 := by norm_num
        rw [h3, Real.log_mul (by norm_num) (by norm_num)]
        linarith [Real.log_le_sub_one_of_pos (x := (3 / 2 : ℝ)) (by norm_num),
          Real.log_le_sub_one_of_pos (x := (2 : ℝ)) (by norm_num)]
      linarith [(Real.log_le_log (by positivity) hdiv).trans hlog3]
    rw [statEnergy_def, termFreq_def, hfreq_lt5 i hi]
    simp only [Fintype.card_fin, Nat.cast_one, Nat.cast_ofNat]
    linarith
  have hstat_24 : ∀ i : Fin 9, 2 ≤ i.1 → i.1 ≤ 4 →
      statEnergy p chunks (p i) = (2 / 265 : ℝ) := by
    intro i hi2 hi4
    have hdoc : chunkDocFreq chunks (p i) = 2 := by
      have hall : ∀ k : Fin 2, p i ∈ chunks k := by
        intro k
        fin_cases k
        · exact (mem_overlappingChunk p 7 2 0 (p i)).mpr ⟨i, by omega, by omega, rfl⟩
        · exact (mem_overlappingChunk p 7 2 1 (p i)).mpr ⟨i, by omega, by omega, rfl⟩
      rw [chunkDocFreq_def, Finset.filter_true_of_mem fun k _ ↦ hall k, Finset.card_fin]
    rw [statEnergy_def, termFreq_def, inverseDocFreq_def, hfreq_lt5 i (by omega), hdoc]
    simp only [Fintype.card_fin]
    norm_num
  have h5_doc : chunkDocFreq chunks (5 : Fin 256) = 2 := by
    have hall : ∀ k : Fin 2, (5 : Fin 256) ∈ chunks k := by
      intro k
      fin_cases k
      · exact (mem_overlappingChunk p 7 2 0 5).mpr ⟨5, by decide, by decide, rfl⟩
      · exact (mem_overlappingChunk p 7 2 1 5).mpr ⟨5, by decide, by decide, rfl⟩
    rw [chunkDocFreq_def, Finset.filter_true_of_mem fun k _ ↦ hall k, Finset.card_fin]
  have hstat_5 : ∀ j : Fin 9, 5 ≤ j.1 → statEnergy p chunks (p j) = (1 / 53 : ℝ) := by
    intro j hj
    have hpj : p j = 5 := ite_eq_right_iff.mpr (by omega)
    have hfreq5 : tokenFreq p (5 : Fin 256) = 4 := by
      have hfilt : Finset.univ.filter (fun k : Fin 9 ↦ p k = (5 : Fin 256)) = {5, 6, 7, 8} := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton, p]
        by_cases hk : k.1 < 5
        · rw [ite_eq_left_iff.mpr (by omega)]
          simp only [Fin.ext_iff]
          omega
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk)]
          simp only [true_iff, Fin.ext_iff]
          omega
      rw [tokenFreq_def, hfilt]
      decide
    rw [hpj, statEnergy_def, termFreq_def, inverseDocFreq_def, hfreq5, h5_doc]
    simp only [Fintype.card_fin]
    norm_num
  have hdom_eq : ∀ i : Fin 9,
      domainEnergy taskVerbs cfg.domainWindow i = Real.exp (-(i.1 : ℝ) / 5) := by
    intro i
    have hcw : cfg.domainWindow = 5 := rfl
    rw [hcw, domainEnergy_def]
    dsimp only [taskVerbs]
    split_ifs with h
    · rw [Finset.sup'_singleton]
      simp [posDist_def]
    · exact absurd (Finset.singleton_nonempty 0) h
  have hbase_eq : ∀ i : Fin 9, E i = (0.5 * statEnergy p chunks (p i) +
      0.3 * max (structEnergy (roles i)) (Real.exp (-(i.1 : ℝ) / 5)) +
      0.2 * (0.1 + 0.8 * Real.exp (-(20 * (i.1 : ℝ) / 27)))) ^ 2 := by
    intro i
    have hc_w : cfg.weights = defaultEnergyWeights := rfl
    have hc_sq : cfg.useSquaring = true := rfl
    have hdiv : -(i.1 : ℝ) / (0.15 * ((9 : ℕ) : ℝ)) = -(20 * (i.1 : ℝ) / 27) := by
      norm_num
      ring
    rw [show E i = entropyGateBaseEnergy p chunks roles taskVerbs cfg i from rfl,
      entropyGateBaseEnergy_def, hc_sq, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h),
      multiFactorEnergy_def, hc_w, defaultEnergyWeights_wStat, defaultEnergyWeights_wStruct,
      defaultEnergyWeights_wPos, effectiveStructEnergy_def, hdom_eq i, posEnergy_def,
      rawPosEnergy_def, hdiv]
  have hE0_bounds : (0.233 : ℝ) < E 0 ∧ E 0 < (0.240 : ℝ) := by
    rw [hbase_eq 0]
    have hs_lo := hstat_lo 0
    have hs_hi := hstat_hi 0 (by decide)
    have hr0 : structEnergy (roles 0) = 0.20 := by
      rw [show roles 0 = .comment from rfl, structEnergy_comment]
    have h0a : -((0 : Fin 9).1 : ℝ) / 5 = 0 := by norm_num
    have h0b : -(20 * ((0 : Fin 9).1 : ℝ) / 27) = 0 := by norm_num
    rw [hr0, h0a, h0b, Real.exp_zero, max_eq_right (by norm_num)]
    have hlo1 : (0.4837 : ℝ) ≤ 0.5 * statEnergy p chunks (p 0) + 0.3 * 1 +
        0.2 * (0.1 + 0.8 * 1) := by linarith
    have hhi1 : 0.5 * statEnergy p chunks (p 0) + 0.3 * 1 +
        0.2 * (0.1 + 0.8 * 1) ≤ (0.4895 : ℝ) := by linarith
    exact ⟨(by norm_num : (0.233 : ℝ) < (0.4837 : ℝ) ^ 2).trans_le
      (pow_le_pow_left₀ (by norm_num) hlo1 2),
      (pow_le_pow_left₀ (by linarith) hhi1 2).trans_lt (by norm_num)⟩
  have hE14_struct : ∀ i : Fin 9, 1 ≤ i.1 → i.1 ≤ 4 →
      max (structEnergy (roles i)) (Real.exp (-(i.1 : ℝ) / 5)) = 0.85 := by
    intro i hi1 hi4
    have hri : roles i = .keyword := by
      dsimp only [roles]
      rw [ite_eq_right_iff.mpr (by omega), ite_eq_left_iff.mpr (by omega)]
    have hrole : structEnergy (roles i) = 0.85 := by rw [hri, structEnergy_keyword]
    have hexp_le : Real.exp (-(i.1 : ℝ) / 5) ≤ 0.85 := by
      have h1 : (1 / 5 : ℝ) ≤ (i.1 : ℝ) / 5 := by
        have h1r : (1 : ℝ) ≤ i.1 := Nat.one_le_cast.mpr hi1
        linarith
      have h2 : Real.exp (-(i.1 : ℝ) / 5) ≤ Real.exp (-(1 / 5 : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)
      linarith [exp_neg_le_inv_pow (x := (1 / 5 : ℝ)) 2 (by decide) (by norm_num)]
    rw [hrole, max_eq_left hexp_le]
  have hE1_bounds : (0.11408 : ℝ) < E 1 ∧ E 1 < (0.1316 : ℝ) := by
    rw [hbase_eq 1, hE14_struct 1 (by decide) (by decide),
      show (20 * ((1 : Fin 9).1 : ℝ) / 27) = 20 / 27 by norm_num]
    exact witness_mid_bounds (hstat_lo 1) (hstat_hi 1 (by decide))
      (pow_one_sub_le_exp_neg (x := (20 / 27 : ℝ)) 4 (by decide) (by norm_num))
      (exp_neg_le_inv_pow (x := (20 / 27 : ℝ)) 10 (by decide) (by norm_num)) (by norm_num)
      (by norm_num) (by norm_num)
  have hE2_bounds : (0.0923 : ℝ) < E 2 ∧ E 2 < (0.1018 : ℝ) := by
    rw [hbase_eq 2, hE14_struct 2 (by decide) (by decide), hstat_24 2 (by decide) (by decide),
      show (20 * ((2 : Fin 9).1 : ℝ) / 27) = 40 / 27 by norm_num]
    exact witness_mid_bounds le_rfl (le_rfl (a := (2 / 265 : ℝ)))
      (pow_one_sub_le_exp_neg (x := (40 / 27 : ℝ)) 4 (by decide) (by norm_num))
      (exp_neg_le_inv_pow (x := (40 / 27 : ℝ)) 10 (by decide) (by norm_num)) (by norm_num)
      (by norm_num) (by norm_num)
  have hE3_bounds : (0.0812 : ℝ) < E 3 ∧ E 3 < (0.0902 : ℝ) := by
    rw [hbase_eq 3, hE14_struct 3 (by decide) (by decide), hstat_24 3 (by decide) (by decide),
      show (20 * ((3 : Fin 9).1 : ℝ) / 27) = 20 / 9 by norm_num]
    exact witness_mid_bounds le_rfl (le_rfl (a := (2 / 265 : ℝ)))
      (pow_one_sub_le_exp_neg (x := (20 / 9 : ℝ)) 4 (by decide) (by norm_num))
      (exp_neg_le_inv_pow (x := (20 / 9 : ℝ)) 10 (by decide) (by norm_num)) (by norm_num)
      (by norm_num) (by norm_num)
  have hE4_bounds : (0.0780 : ℝ) < E 4 := by
    rw [hbase_eq 4, hE14_struct 4 (by decide) (by decide), hstat_24 4 (by decide) (by decide),
      show (20 * ((4 : Fin 9).1 : ℝ) / 27) = 80 / 27 by norm_num]
    have hlo : (1 - (80 / 27 : ℝ) / 4) ^ 4 ≤ Real.exp (-(80 / 27 : ℝ)) :=
      pow_one_sub_le_exp_neg (x := (80 / 27 : ℝ)) 4 (by decide) (by norm_num)
    have hsum : (0.2794 : ℝ) ≤ 0.5 * (2 / 265) + 0.3 * 0.85 +
        0.2 * (0.1 + 0.8 * Real.exp (-(80 / 27 : ℝ))) := by linarith
    exact (by norm_num : (0.0780 : ℝ) < (0.2794 : ℝ) ^ 2).trans_le
      (pow_le_pow_left₀ (by norm_num) hsum 2)
  have hE_step_lt : ∀ (i : Fin 9) (hi2 : 2 ≤ i.1) (hi4 : i.1 < 4),
      E ⟨i.1 + 1, by omega⟩ < E i := by
    intro i hi2 hi4
    let j : Fin 9 := ⟨i.1 + 1, by omega⟩
    have hj1 : j.1 = i.1 + 1 := rfl
    change E j < E i
    rw [hbase_eq j, hbase_eq i, hE14_struct j (by omega) (by omega),
      hE14_struct i (by omega) (by omega), hstat_24 j (by omega) (by omega),
      hstat_24 i hi2 (by omega)]
    have hexp : Real.exp (-(20 * (j.1 : ℝ) / 27)) < Real.exp (-(20 * (i.1 : ℝ) / 27)) := by
      apply Real.exp_lt_exp.mpr
      rw [hj1]
      push_cast
      linarith
    have hnn : 0 ≤ 0.5 * (2 / 265 : ℝ) + 0.3 * 0.85 +
        0.2 * (0.1 + 0.8 * Real.exp (-(20 * (j.1 : ℝ) / 27))) := by
      linarith [Real.exp_pos (-(20 * (j.1 : ℝ) / 27))]
    exact pow_lt_pow_left₀ (by linarith) hnn (by decide)
  have hEj_bounds : ∀ j : Fin 9, 5 ≤ j.1 → (0.00670 : ℝ) < E j ∧ E j < (0.0232 : ℝ) := by
    intro j hj
    rw [hbase_eq j, hstat_5 j hj]
    have hrj : roles j = .whitespace := by
      dsimp only [roles]
      rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
    have hrole : structEnergy (roles j) = 0 := by rw [hrj, structEnergy_whitespace]
    have hj_ge5 : (5 : ℝ) ≤ j.1 := Nat.ofNat_le_cast.mpr hj
    have hj_le8 : (j.1 : ℝ) ≤ 8 := Nat.cast_le.mpr (Nat.lt_succ_iff.mp j.2)
    have hdom_lo : (0.1749 : ℝ) ≤ Real.exp (-(j.1 : ℝ) / 5) := by
      have h1 : Real.exp (-(8 / 5 : ℝ)) ≤ Real.exp (-(j.1 : ℝ) / 5) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 := pow_one_sub_le_exp_neg (x := (8 / 5 : ℝ)) 10 (by decide) (by norm_num)
      exact (by norm_num : (0.1749 : ℝ) ≤ (1 - (8 / 5 : ℝ) / 10) ^ 10).trans (h2.trans h1)
    have hdom_hi : Real.exp (-(j.1 : ℝ) / 5) ≤ (0.386 : ℝ) := by
      have h1 : Real.exp (-(j.1 : ℝ) / 5) ≤ Real.exp (-(1 : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 := exp_neg_le_inv_pow (x := (1 : ℝ)) 10 (by decide) (by norm_num)
      exact h1.trans (h2.trans (by norm_num : (1 / (1 + (1 : ℝ) / 10) ^ 10 : ℝ) ≤ 0.386))
    have hmax_lo : (0.1749 : ℝ) ≤ max (structEnergy (roles j)) (Real.exp (-(j.1 : ℝ) / 5)) :=
      hdom_lo.trans (le_max_right _ _)
    have hmax_hi : max (structEnergy (roles j)) (Real.exp (-(j.1 : ℝ) / 5)) ≤ (0.386 : ℝ) :=
      max_le (by rw [hrole]; norm_num) hdom_hi
    have hpos_lo : (0 : ℝ) < Real.exp (-(20 * (j.1 : ℝ) / 27)) := Real.exp_pos _
    have hpos_hi : Real.exp (-(20 * (j.1 : ℝ) / 27)) ≤ (0.044 : ℝ) := by
      have h1 : Real.exp (-(20 * (j.1 : ℝ) / 27)) ≤ Real.exp (-(100 / 27 : ℝ)) :=
        Real.exp_le_exp.mpr (by linarith)
      have h2 := exp_neg_le_inv_pow (x := (100 / 27 : ℝ)) 10 (by decide) (by norm_num)
      exact h1.trans (h2.trans (by norm_num : (1 / (1 + (100 / 27 : ℝ) / 10) ^ 10 : ℝ) ≤ 0.044))
    have hmid_lo : (0.08190 : ℝ) ≤ 0.5 * (1 / 53 : ℝ) +
        0.3 * max (structEnergy (roles j)) (Real.exp (-(j.1 : ℝ) / 5)) +
        0.2 * (0.1 + 0.8 * Real.exp (-(20 * (j.1 : ℝ) / 27))) := by linarith
    have hmid_hi : 0.5 * (1 / 53 : ℝ) +
        0.3 * max (structEnergy (roles j)) (Real.exp (-(j.1 : ℝ) / 5)) +
        0.2 * (0.1 + 0.8 * Real.exp (-(20 * (j.1 : ℝ) / 27))) ≤ (0.1523 : ℝ) := by linarith
    exact ⟨(by norm_num : (0.00670 : ℝ) < (0.08190 : ℝ) ^ 2).trans_le
      (pow_le_pow_left₀ (by norm_num) hmid_lo 2),
      (pow_le_pow_left₀ (by linarith) hmid_hi 2).trans_lt (by norm_num)⟩
  have hboost_sep : ∀ S : Finset (Fin 9), frozen ⊆ S →
      (∀ i ∈ S, ∀ j ∉ S, E j < E i) →
      ∀ i ∈ S, ∀ j ∉ S, frozenBoostedEnergy E frozen j < frozenBoostedEnergy E frozen i := by
    intro S hsub hlt i hi j hj
    have hjf : j ∉ frozen := fun h ↦ hj (hsub h)
    by_cases hif : i ∈ frozen
    · exact frozenBoostedEnergy_strict_lt E frozen hE_nn hif hjf
    · rw [frozenBoostedEnergy_def, frozenBoostedEnergy_def,
        ite_eq_right_iff.mpr (fun h ↦ absurd h hif),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hjf)]
      exact hlt i hi j hj
  have hEi_gt_0780 : ∀ i : Fin 9, i.1 < 5 → (0.0780 : ℝ) < E i := by
    intro i hi5
    fin_cases i <;> first | exact absurd hi5 (by decide) | dsimp only
    · exact hE0_bounds.1.trans_le' (by norm_num)
    · exact hE1_bounds.1.trans_le' (by norm_num)
    · exact hE2_bounds.1.trans_le' (by norm_num)
    · exact hE3_bounds.1.trans_le' (by norm_num)
    · exact hE4_bounds
  have hS4_sep : ∀ i ∈ S₄, ∀ j ∉ S₄,
      frozenBoostedEnergy E frozen j < frozenBoostedEnergy E frozen i := by
    refine hboost_sep S₄ (by decide) fun i hi j hj ↦ ?_
    have hi5 : i.1 < 5 := (Finset.mem_filter.mp hi).2
    have hj5 : 5 ≤ j.1 := Nat.not_lt.mp fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
    exact ((hEj_bounds j hj5).2.trans (by norm_num)).trans (hEi_gt_0780 i hi5)
  have hE4_lt_E3 : E 4 < E 3 := hE_step_lt 3 (by decide) (by decide)
  have hE3_lt_E2 : E 3 < E 2 := hE_step_lt 2 (by decide) (by decide)
  have hS5_sep : ∀ i ∈ S₅, ∀ j ∉ S₅,
      frozenBoostedEnergy E frozen j < frozenBoostedEnergy E frozen i := by
    refine hboost_sep S₅ (by decide) fun i hi j hj ↦ ?_
    have hi4 : i.1 < 4 := (Finset.mem_filter.mp hi).2
    have hj4 : 4 ≤ j.1 := Nat.not_lt.mp fun h ↦ hj (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
    rcases eq_or_lt_of_le hj4 with hj4_eq | hj5
    · rw [show j = 4 from Fin.ext hj4_eq.symm]
      fin_cases i <;> first | exact absurd hi4 (by decide) | dsimp only
      · exact hE4_lt_E3.trans (hE3_bounds.2.trans (hE0_bounds.1.trans_le' (by norm_num)))
      · exact hE4_lt_E3.trans (hE3_bounds.2.trans (hE1_bounds.1.trans_le' (by norm_num)))
      · exact hE4_lt_E3.trans hE3_lt_E2
      · exact hE4_lt_E3
    · exact ((hEj_bounds j hj5).2.trans (by norm_num)).trans (hEi_gt_0780 i (by omega))
  have hstep4 : entropyGateStepSet E frozen cfg 4 = S₄ := by
    refine witness_step_eq E frozen cfg (by decide) 4 5 S₄ (by decide) (by decide) (by decide)
      ?_ hS4_sep
    rw [detSurvivalCount_def, quenchingTemp_def, Nat.ceil_eq_iff (R := ℝ) (by decide)]
    dsimp [cfg, bestDeployProfile, defaultEvalProfile]
    norm_num
  have hstep5 : entropyGateStepSet E frozen cfg 5 = S₅ := by
    refine witness_step_eq E frozen cfg (by decide) 5 4 S₅ (by decide) (by decide) (by decide)
      ?_ hS5_sep
    rw [detSurvivalCount_def, quenchingTemp_def, Nat.ceil_eq_iff (R := ℝ) (by decide)]
    dsimp [cfg, bestDeployProfile, defaultEvalProfile]
    norm_num
  have hS5_sum : ∑ i ∈ S₅, E i = E 0 + (E 1 + (E 2 + E 3)) := by
    rw [show S₅ = {0, 1, 2, 3} by decide]
    exact finset_sum_four_eq E 0 1 2 3 (by decide) (by decide) (by decide)
  have hdrop_sum : ∑ j ∈ Finset.univ \ S₄, E j = E 5 + (E 6 + (E 7 + E 8)) := by
    rw [show Finset.univ \ S₄ = ({5, 6, 7, 8} : Finset (Fin 9)) by decide]
    exact finset_sum_four_eq E 5 6 7 8 (by decide) (by decide) (by decide)
  have hsum_S5_lo : (0.52058 : ℝ) < ∑ i ∈ S₅, E i := by
    linarith [hS5_sum, hE0_bounds.1, hE1_bounds.1, hE2_bounds.1, hE3_bounds.1]
  have hsum_S5_hi : ∑ i ∈ S₅, E i < (0.57495 : ℝ) := by
    linarith [hS5_sum, hE0_bounds.2, hE1_bounds.2, hE2_bounds.2, hE3_bounds.2]
  have hS4_split : ∑ i ∈ S₄, E i = (∑ i ∈ S₅, E i) + E 4 := by
    have h4 : insert (4 : Fin 9) S₅ = S₄ := by decide
    rw [← h4, Finset.sum_insert (by decide), add_comm]
  have hsum_S4_lo : (0.59858 : ℝ) < ∑ i ∈ S₄, E i := by linarith [hE4_bounds]
  have hsum_drop_lo : (0.02680 : ℝ) < ∑ j ∈ Finset.univ \ S₄, E j := by
    linarith [hdrop_sum, (hEj_bounds 5 (by decide)).1, (hEj_bounds 6 (by decide)).1,
      (hEj_bounds 7 (by decide)).1, (hEj_bounds 8 (by decide)).1]
  have hsum_drop_hi : ∑ j ∈ Finset.univ \ S₄, E j < (0.0928 : ℝ) := by
    linarith [hdrop_sum, (hEj_bounds 5 (by decide)).2, (hEj_bounds 6 (by decide)).2,
      (hEj_bounds 7 (by decide)).2, (hEj_bounds 8 (by decide)).2]
  have htot_eq : ∑ i : Fin 9, E i = (∑ i ∈ S₄, E i) + ∑ j ∈ Finset.univ \ S₄, E j := by
    rw [← Finset.sum_sdiff (Finset.subset_univ S₄), add_comm]
  have htot_pos : 0 < ∑ i : Fin 9, E i := by linarith
  have hcT₀ : cfg.initTemp = 1 := rfl
  have hcα : cfg.quenchRate = 0.3 := rfl
  have hcθ : cfg.fidelityThreshold = 0.85 := rfl
  have hsim4 : cfg.fidelityThreshold ≤ subsetEnergySimilarity E S₄ := by
    rw [subsetEnergySimilarity_def, htot_eq, le_div_iff₀ (by linarith), hcθ]
    linarith
  have hsim5 : subsetEnergySimilarity E S₅ < cfg.fidelityThreshold := by
    rw [subsetEnergySimilarity_def, htot_eq, div_lt_iff₀ (by linarith), hcθ]
    linarith [hE4_bounds]
  have hopt_eq : entropyGateOptimalStep E frozen cfg = 4 := by
    have hge4 : 4 ≤ entropyGateOptimalStep E frozen cfg :=
      (entropyGateSurvivingSet_maximal_step E frozen cfg).2 4 (by decide) (hstep4 ▸ hsim4)
    have hle4 : entropyGateOptimalStep E frozen cfg ≤ 4 := by
      by_contra hgt4
      push Not at hgt4
      have hfid := entropyGateSurvivingSet_fidelity E frozen cfg htot_pos.ne'
        (by rw [hcT₀]; norm_num) (by rw [hcθ]; norm_num)
      have hanti : subsetEnergySimilarity E (entropyGateSurvivingSet E frozen cfg) ≤
          subsetEnergySimilarity E (entropyGateStepSet E frozen cfg 5) :=
        subsetEnergySimilarity_mono E hE_nn
          (entropyGateStepSet_antitone E frozen cfg (by rw [hcT₀]; norm_num)
            (by rw [hcα]; norm_num) hgt4)
      rw [hstep5] at hanti
      linarith
    exact le_antisymm hle4 hge4
  have hS_eq : entropyGateSurvivingSet E frozen cfg = S₄ := by
    rw [entropyGateSurvivingSet_def, hopt_eq, hstep4]
  refine ⟨9, 2, p, chunks, roles, taskVerbs, frozen, cfg, by decide, ?_, ?_, ?_, ?_⟩
  · rw [hS_eq, show S₄.card = 5 by decide, tokenCompressionRatio_def]
    norm_num
  · rw [hS_eq]
    decide
  · intro i hi
    rw [hS_eq] at hi
    refine domainEnergy_gt_three_tenths taskVerbs i ⟨0, Finset.mem_singleton_self 0, ?_⟩
    have hi5 : i.1 < 5 := (Finset.mem_filter.mp hi).2
    rw [posDist_def]
    dsimp
    omega
  · rw [hS_eq]
    exact hsim4

end Papers.arxiv_2606_03739
