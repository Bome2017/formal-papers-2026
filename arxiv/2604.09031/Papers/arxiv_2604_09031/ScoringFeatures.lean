module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tim Donkiewicz, "Adaptive Subproblem
   Selection in Benders Decomposition for Survivable Network Design Problems", arXiv:2604.09031,
   https://arxiv.org/abs/2604.09031, DOI: https://doi.org/10.4230/LIPIcs.SEA.2026.17. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import Papers.arxiv_2604_09031.LogisticRegressionAndMetrics
public import Papers.arxiv_2604_09031.OracleAndSelection
public import Papers.arxiv_2604_09031.ProblemFormulation

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Adaptive Scoring Features, Betweenness Centrality, and Stabilization Reset

This module formalizes the eight-dimensional scenario feature map used for online logistic
regression scoring in Donkiewicz's adaptive subproblem selection framework, together with its
bounds, stabilization reset semantics, and end-to-end integration with the SNDP formulation and
selection order:

1. **Historical cut-generation metrics**:
   - `reliability` (`ρ_s = |C_s| / |I_s|`), bounded in `[0, 1]` when `C_s ⊆ I_s`.
   - `totalShare` (`τ_s = |C_s| / ∑_{s'} |C_{s'}|`), bounded in `[0, 1]` and forming a partition
     of unity whenever at least one scenario has generated cuts.
   - `avgViolation` (`ν̄_s = (1 / |C_s|) * ∑_{t' ∈ C_s} ν_s^{t'}`), with nonnegativity and
     min/max enclosing bounds.
   - `staleness` (`ζ_s = t - max {t' : t' ∈ I_s}`), guarded on empty histories, bounded by `t`,
     vanishing when examined at `t`, and monotone in `t`.
   - `ScenarioHistory` record bundling `examinedIters`, `cutIters ⊆ examinedIters`, and
     `violation`.
2. **Failed-edge topological and solution features**:
   - `failedEdgeCap` (`κ_e`), `failedEdgeFlow` (`ψ_e`), and `failedEdgeUtil` (`μ_e`), including
     the feasibility theorem `failedEdgeUtil_le_one_of_base_feasible` showing `μ_e ∈ [0, 1]`
     whenever the master base-case flow is feasible.
   - `shortestPaths`, `shortestPathsThroughEdge`, `pairEdgeBetweenness`,
     `totalDemandBetweenness`, and `demandBetweennessCentrality` (`β_e`) built directly on
     `SimpleGraph.Path`, `SimpleGraph.dist`, and `SimpleGraph.Walk.edges`, with `[0, 1]` bounds
     and exact evaluation on both `triangleSNDP` and a length-2 path network obtained by deleting
     the direct edge.
3. **Assembled `8`-dimensional feature vector, stabilization reset, and end-to-end pipeline**:
   - `scenarioFeatureVec` mapping `(inst, y, f₀, e, hist, t, s)` into `FeatureSpace`.
   - `resetHistory` clearing `examinedIters` and `cutIters` at stabilization rounds, proving
     reset of historical score components while preserving topological and base-solution features.
   - `triangleSNDP_adaptive_pipeline_witness` connecting `triangleSNDP`, `scenarioFeatureVec`,
     `logisticProb`, `sgdUpdateWeights`, `exists_isDecreasingScoreOrder`, and `selectByOrder`.

## Main declarations

- **Historical metrics**: `ScenarioHistory`, `reliability`, `reliability_nonneg`,
  `reliability_le_one`, `reliability_mem_Icc`, `reliability_empty`, `reliability_self`,
  `totalShare`, `totalShare_nonneg`, `totalShare_le_one`, `totalShare_mem_Icc`,
  `sum_totalShare_eq_one`, `avgViolation`, `avgViolation_nonneg`, `avgViolation_empty`,
  `avgViolation_le_of_le`, `le_avgViolation_of_le`, `staleness`, `staleness_empty`,
  `staleness_le`, `staleness_eq_zero_of_mem`, `staleness_mono_time`.
- **Failed-edge and centrality features**: `failedEdgeCap`, `failedEdgeFlow`,
  `failedEdgeFlow_eq_sum_add_symm`, `failedEdgeFlow_eq_sum_edgeFlow`, `failedEdgeUtil`,
  `failedEdgeUtil_nonneg`, `failedEdgeUtil_le_one_of_base_feasible`, `shortestPaths`,
  `shortestPathsThroughEdge`, `shortestPathsThroughEdge_card_le`, `pairEdgeBetweenness`,
  `pairEdgeBetweenness_mem_Icc`, `totalDemandBetweenness`, `demandBetweennessCentrality`,
  `demandBetweennessCentrality_mem_Icc`.
- **Feature vector, reset, and pipeline**: `scenarioFeatureVec`, `scenarioFeatureVec_0` through
  `scenarioFeatureVec_7`, `resetHistory`, `resetHistory_invariance`,
  `triangleSNDP_centrality_direct`, `triangleSNDP_centrality_02`,
  `triangleSNDP_centrality_12`, `triangleSNDP_adaptive_pipeline_witness`.

## Source correspondence

- `sections/4-adaptive-filtering.tex` (Section 4.2.1 Table `tab:score-components`, Section 4.2.2
  `8`-dimensional feature vector `φ(s) ∈ ℝ^8`, and Section 4.3 stabilization reset).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_09031

open Finset SimpleGraph

/-! ### 1. Historical cut-generation metrics -/

section HistoricalMetrics

/-- Per-scenario historical cut-generation record tracking examined iterations `I_s`,
cut-generating iterations `C_s ⊆ I_s`, and observed cut violation magnitudes `ν_s^{t'}`. -/
@[ext]
structure ScenarioHistory where
  /-- Iterations `I_s` in which the subproblem for scenario `s` was examined. -/
  examinedIters : Finset ℕ
  /-- Iterations `C_s` in which scenario `s` generated a feasibility cut. -/
  cutIters : Finset ℕ
  /-- Every cut-generating iteration is an examined iteration (`C_s ⊆ I_s`). -/
  cut_subset_examined : cutIters ⊆ examinedIters
  /-- Cut violation magnitude `ν_s^{t'}` at iteration `t'`. -/
  violation : ℕ → ℝ

/-- Historical cut-generation reliability `ρ_s = |C_s| / |I_s|`, guarded to `0` when `I_s` is
empty. -/
noncomputable def reliability (cutIters examinedIters : Finset ℕ) : ℝ :=
  (cutIters.card : ℝ) / (examinedIters.card : ℝ)

/-- Definitional expansion of `reliability`. -/
theorem reliability_def (cutIters examinedIters : Finset ℕ) :
    reliability cutIters examinedIters = (cutIters.card : ℝ) / (examinedIters.card : ℝ) :=
  rfl

/-- Historical reliability is always nonnegative. -/
theorem reliability_nonneg (cutIters examinedIters : Finset ℕ) :
    0 ≤ reliability cutIters examinedIters := by
  rw [reliability_def]
  positivity

/-- Historical reliability is at most `1` whenever `cutIters ⊆ examinedIters`. -/
theorem reliability_le_one {cutIters examinedIters : Finset ℕ}
    (hSub : cutIters ⊆ examinedIters) :
    reliability cutIters examinedIters ≤ 1 := by
  rw [reliability_def]
  by_cases hEmpty : examinedIters.card = 0
  · simp [hEmpty]
  · have hPos : (0 : ℝ) < (examinedIters.card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hEmpty)
    rw [div_le_one hPos]
    exact_mod_cast Finset.card_le_card hSub

/-- Historical reliability takes values in `[0, 1]` whenever `cutIters ⊆ examinedIters`. -/
theorem reliability_mem_Icc {cutIters examinedIters : Finset ℕ}
    (hSub : cutIters ⊆ examinedIters) :
    reliability cutIters examinedIters ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨reliability_nonneg cutIters examinedIters, reliability_le_one hSub⟩

/-- When no iterations have been examined (`I_s = ∅`), `reliability` evaluates to `0`. -/
@[simp, grind =]
theorem reliability_empty (cutIters : Finset ℕ) :
    reliability cutIters ∅ = 0 := by
  simp [reliability_def]

/-- When a scenario generated a cut in every examined iteration (`C_s = I_s ≠ ∅`), its
`reliability` equals `1`. -/
theorem reliability_self {examinedIters : Finset ℕ} (hNe : examinedIters.Nonempty) :
    reliability examinedIters examinedIters = 1 := by
  rw [reliability_def]
  have hNeZero : (examinedIters.card : ℝ) ≠ 0 := by
    exact_mod_cast hNe.card_pos.ne'
  exact div_self hNeZero

/-- Scenario share of all generated cuts `τ_s = |C_s| / ∑_{s'} |C_{s'}|`, guarded to `0` when
no scenario has generated any cut. -/
noncomputable def totalShare {S : Type*} [Fintype S] (cuts : S → Finset ℕ) (s : S) : ℝ :=
  ((cuts s).card : ℝ) / (∑ s' : S, ((cuts s').card : ℝ))

/-- Definitional expansion of `totalShare`. -/
theorem totalShare_def {S : Type*} [Fintype S] (cuts : S → Finset ℕ) (s : S) :
    totalShare cuts s = ((cuts s).card : ℝ) / (∑ s' : S, ((cuts s').card : ℝ)) :=
  rfl

/-- Total cut share `τ_s` is always nonnegative. -/
theorem totalShare_nonneg {S : Type*} [Fintype S] (cuts : S → Finset ℕ) (s : S) :
    0 ≤ totalShare cuts s := by
  rw [totalShare_def]
  positivity

/-- Total cut share `τ_s` is at most `1`. -/
theorem totalShare_le_one {S : Type*} [Fintype S] (cuts : S → Finset ℕ) (s : S) :
    totalShare cuts s ≤ 1 := by
  rw [totalShare_def]
  by_cases hZero : (∑ s' : S, ((cuts s').card : ℝ)) = 0
  · simp [hZero]
  · have hNonneg : 0 ≤ ∑ s' : S, ((cuts s').card : ℝ) :=
      Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
    have hPos : 0 < ∑ s' : S, ((cuts s').card : ℝ) := lt_of_le_of_ne hNonneg (Ne.symm hZero)
    rw [div_le_one hPos]
    exact Finset.single_le_sum (f := fun s' ↦ ((cuts s').card : ℝ))
      (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ s)

/-- Total cut share `τ_s` takes values in `[0, 1]`. -/
theorem totalShare_mem_Icc {S : Type*} [Fintype S] (cuts : S → Finset ℕ) (s : S) :
    totalShare cuts s ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨totalShare_nonneg cuts s, totalShare_le_one cuts s⟩

/-- When no scenario has generated any cut (`cuts s' = ∅` for all `s'`), `totalShare` vanishes. -/
@[simp]
theorem totalShare_of_all_empty {S : Type*} [Fintype S] {cuts : S → Finset ℕ}
    (hEmpty : ∀ s', cuts s' = ∅) (s : S) :
    totalShare cuts s = 0 := by
  simp [totalShare_def, hEmpty]

/-- Partition-of-unity property: whenever at least one scenario has generated a cut, the shares
`totalShare cuts s` sum to `1` across all scenarios. -/
theorem sum_totalShare_eq_one {S : Type*} [Fintype S] {cuts : S → Finset ℕ}
    (hNe : ∃ s₀ : S, (cuts s₀).Nonempty) :
    ∑ s : S, totalShare cuts s = 1 := by
  rcases hNe with ⟨s₀, hs₀⟩
  have hSinglePos : (0 : ℝ) < ((cuts s₀).card : ℝ) := Nat.cast_pos.mpr hs₀.card_pos
  have hSumPos : 0 < ∑ s' : S, ((cuts s').card : ℝ) :=
    lt_of_lt_of_le hSinglePos
      (Finset.single_le_sum (f := fun s' ↦ ((cuts s').card : ℝ))
        (fun _ _ ↦ Nat.cast_nonneg _) (Finset.mem_univ s₀))
  simp_rw [totalShare_def, ← Finset.sum_div]
  exact div_self hSumPos.ne'

/-- Average cut violation magnitude `ν̄_s = (∑_{t' ∈ C_s} ν t') / |C_s|`, guarded to `0` when
`C_s` is empty. -/
noncomputable def avgViolation (cutIters : Finset ℕ) (ν : ℕ → ℝ) : ℝ :=
  (∑ t' ∈ cutIters, ν t') / (cutIters.card : ℝ)

/-- Definitional expansion of `avgViolation`. -/
theorem avgViolation_def (cutIters : Finset ℕ) (ν : ℕ → ℝ) :
    avgViolation cutIters ν = (∑ t' ∈ cutIters, ν t') / (cutIters.card : ℝ) :=
  rfl

/-- Average violation vanishes on an empty cut-iteration set `∅`. -/
@[simp, grind =]
theorem avgViolation_empty (ν : ℕ → ℝ) : avgViolation ∅ ν = 0 := by
  simp [avgViolation_def]

/-- Average violation is nonnegative whenever all recorded violations on `cutIters` are
nonnegative. -/
theorem avgViolation_nonneg {cutIters : Finset ℕ} {ν : ℕ → ℝ}
    (hν : ∀ t' ∈ cutIters, 0 ≤ ν t') :
    0 ≤ avgViolation cutIters ν := by
  rw [avgViolation_def]
  exact div_nonneg (Finset.sum_nonneg hν) (Nat.cast_nonneg _)

/-- Upper enclosing bound on `avgViolation`: if `cutIters` is nonempty and every violation is at
most `M`, then `avgViolation cutIters ν ≤ M`. -/
theorem avgViolation_le_of_le {cutIters : Finset ℕ} {ν : ℕ → ℝ} (hNe : cutIters.Nonempty)
    {M : ℝ} (hM : ∀ t' ∈ cutIters, ν t' ≤ M) :
    avgViolation cutIters ν ≤ M := by
  rw [avgViolation_def]
  have hPos : (0 : ℝ) < (cutIters.card : ℝ) := Nat.cast_pos.mpr hNe.card_pos
  rw [div_le_iff₀ hPos]
  calc ∑ t' ∈ cutIters, ν t'
      ≤ ∑ _t' ∈ cutIters, M := Finset.sum_le_sum hM
    _ = M * (cutIters.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- Lower enclosing bound on `avgViolation`: if `cutIters` is nonempty and every violation is at
least `m`, then `m ≤ avgViolation cutIters ν`. -/
theorem le_avgViolation_of_le {cutIters : Finset ℕ} {ν : ℕ → ℝ} (hNe : cutIters.Nonempty)
    {m : ℝ} (hm : ∀ t' ∈ cutIters, m ≤ ν t') :
    m ≤ avgViolation cutIters ν := by
  rw [avgViolation_def]
  have hPos : (0 : ℝ) < (cutIters.card : ℝ) := Nat.cast_pos.mpr hNe.card_pos
  rw [le_div_iff₀ hPos]
  calc m * (cutIters.card : ℝ)
      = ∑ _t' ∈ cutIters, m := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ t' ∈ cutIters, ν t' := Finset.sum_le_sum hm

/-- Staleness `ζ_s = t - max {t' : t' ∈ I_s}` measuring iterations elapsed since scenario `s`
was last examined, defaulting to `t` when `I_s` is empty. -/
def staleness (t : ℕ) (examinedIters : Finset ℕ) : ℕ :=
  if h : examinedIters.Nonempty then t - examinedIters.max' h else t

/-- Definitional expansion of `staleness`. -/
theorem staleness_def (t : ℕ) (examinedIters : Finset ℕ) :
    staleness t examinedIters =
      if h : examinedIters.Nonempty then t - examinedIters.max' h else t :=
  rfl

/-- Staleness on an empty examined-iteration set equals `t`. -/
@[simp, grind =]
theorem staleness_empty (t : ℕ) : staleness t ∅ = t := by
  simp [staleness_def]

/-- Staleness at iteration `t` never exceeds `t`. -/
theorem staleness_le (t : ℕ) (I : Finset ℕ) : staleness t I ≤ t := by
  rw [staleness_def]
  split_ifs
  · exact Nat.sub_le t _
  · exact le_rfl

/-- Real-cast staleness is always nonnegative. -/
theorem staleness_nonneg_cast (t : ℕ) (I : Finset ℕ) : (0 : ℝ) ≤ (staleness t I : ℝ) :=
  Nat.cast_nonneg _

/-- If scenario `s` was examined at iteration `t` (with no later iteration recorded in `I`),
its staleness at `t` equals `0`. -/
theorem staleness_eq_zero_of_mem {t : ℕ} {I : Finset ℕ} (ht : t ∈ I) (hle : ∀ t' ∈ I, t' ≤ t) :
    staleness t I = 0 := by
  have hNe : I.Nonempty := ⟨t, ht⟩
  have hMax : I.max' hNe = t :=
    le_antisymm (Finset.max'_le I hNe t hle) (Finset.le_max' I t ht)
  simp [staleness_def, hNe, hMax]

/-- Staleness is monotone nondecreasing in the iteration index `t`. -/
theorem staleness_mono_time {t₁ t₂ : ℕ} (I : Finset ℕ) (ht : t₁ ≤ t₂) :
    staleness t₁ I ≤ staleness t₂ I := by
  rw [staleness_def, staleness_def]
  split_ifs
  · exact Nat.sub_le_sub_right ht _
  · exact ht

/-- Advancing `k` iterations without re-examining `s` increases staleness by `k` once `I` is
nonempty and bounded by `t`. -/
theorem staleness_add_of_le {t k : ℕ} {I : Finset ℕ} (hNe : I.Nonempty)
    (hle : ∀ t' ∈ I, t' ≤ t) :
    staleness (t + k) I = staleness t I + k := by
  have hMax : I.max' hNe ≤ t := Finset.max'_le I hNe t hle
  simp only [staleness_def, hNe, ↓reduceDIte]
  omega

end HistoricalMetrics

/-! ### 2. Failed-edge topological and solution features -/

section FailedEdgeFeatures

variable {V D S : Type*} {M : Sym2 V → Type*}
  [Fintype V] [DecidableEq V] [Fintype D] [Fintype S] [∀ e, Fintype (M e)]

/-- Failed edge installed capacity `κ_e = ∑_{m ∈ M_e} u_{e,m} y_{e,m}`. -/
def failedEdgeCap (inst : SNDPInstance V D S M)
    (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) (e : inst.graph.edgeSet) : ℝ :=
  inst.installedCap y e

/-- Definitional expansion of `failedEdgeCap`. -/
theorem failedEdgeCap_def (inst : SNDPInstance V D S M)
    (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) :
    failedEdgeCap inst y = inst.installedCap y :=
  rfl

/-- Pointwise evaluation of `failedEdgeCap`. -/
@[simp, grind =]
theorem failedEdgeCap_apply (inst : SNDPInstance V D S M)
    (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) (e : inst.graph.edgeSet) :
    failedEdgeCap inst y e = inst.installedCap y e :=
  rfl

/-- Failed edge capacity is always nonnegative. -/
theorem failedEdgeCap_nonneg (inst : SNDPInstance V D S M)
    (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) (e : inst.graph.edgeSet) :
    0 ≤ failedEdgeCap inst y e :=
  inst.installedCap_nonneg y e

/-- Base-case flow magnitude on edge `e`: `ψ_e = ∑_{d ∈ D} ∑_{a ∈ A(e)} |f₀ d a|`. -/
def failedEdgeFlow (G : SimpleGraph V) [DecidableRel G.Adj]
    (f₀ : D → G.Dart → ℝ) (e : G.edgeSet) : ℝ :=
  ∑ d : D, ∑ a ∈ edgeDarts G e, |f₀ d a|

/-- Definitional expansion of `failedEdgeFlow`. -/
theorem failedEdgeFlow_def (G : SimpleGraph V) [DecidableRel G.Adj]
    (f₀ : D → G.Dart → ℝ) (e : G.edgeSet) :
    failedEdgeFlow G f₀ e = ∑ d : D, ∑ a ∈ edgeDarts G e, |f₀ d a| :=
  rfl

/-- Failed edge flow is always nonnegative. -/
theorem failedEdgeFlow_nonneg (G : SimpleGraph V) [DecidableRel G.Adj]
    (f₀ : D → G.Dart → ℝ) (e : G.edgeSet) :
    0 ≤ failedEdgeFlow G f₀ e := by
  rw [failedEdgeFlow_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Express `failedEdgeFlow` explicitly as `∑ d, (|f₀ d a| + |f₀ d a.symm|)` for any directed dart
`a` lying over `e`. -/
theorem failedEdgeFlow_eq_sum_add_symm (G : SimpleGraph V) [DecidableRel G.Adj]
    (f₀ : D → G.Dart → ℝ) {e : G.edgeSet} {a : G.Dart} (ha : a.edge = e.1) :
    failedEdgeFlow G f₀ e = ∑ d : D, (|f₀ d a| + |f₀ d a.symm|) := by
  rw [failedEdgeFlow_def]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [edgeDarts_eq_pair G ha, Finset.sum_pair a.symm_ne.symm]

/-- For nonnegative base-case flows `f₀`, `failedEdgeFlow` coincides with the total edge flow
`∑ d : D, edgeFlow G (f₀ d) e`. -/
theorem failedEdgeFlow_eq_sum_edgeFlow (G : SimpleGraph V) [DecidableRel G.Adj]
    {f₀ : D → G.Dart → ℝ} (hf₀ : ∀ d a, 0 ≤ f₀ d a) (e : G.edgeSet) :
    failedEdgeFlow G f₀ e = ∑ d : D, edgeFlow G (f₀ d) e := by
  rw [failedEdgeFlow_def]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [edgeFlow_eq_sum_edgeDarts]
  exact Finset.sum_congr rfl fun a _ ↦ abs_of_nonneg (hf₀ d a)

/-- Failed edge utilization `μ_e = ψ_e / κ_e` when `κ_e > 0`, and `0` when `κ_e = 0`. -/
noncomputable def failedEdgeUtil (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) (f₀ : D → inst.graph.Dart → ℝ)
    (e : inst.graph.edgeSet) : ℝ :=
  if 0 < inst.installedCap y e then
    failedEdgeFlow inst.graph f₀ e / inst.installedCap y e
  else 0

/-- Definitional expansion of `failedEdgeUtil`. -/
theorem failedEdgeUtil_def (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) (f₀ : D → inst.graph.Dart → ℝ)
    (e : inst.graph.edgeSet) :
    failedEdgeUtil inst y f₀ e =
      if 0 < inst.installedCap y e then
        failedEdgeFlow inst.graph f₀ e / inst.installedCap y e
      else 0 :=
  rfl

/-- Failed edge utilization is always nonnegative. -/
theorem failedEdgeUtil_nonneg (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ) (f₀ : D → inst.graph.Dart → ℝ)
    (e : inst.graph.edgeSet) :
    0 ≤ failedEdgeUtil inst y f₀ e := by
  rw [failedEdgeUtil_def]
  split_ifs with hPos
  · exact div_nonneg (failedEdgeFlow_nonneg inst.graph f₀ e) hPos.le
  · exact le_rfl

/-- Unfolding `failedEdgeUtil` when installed edge capacity is strictly positive. -/
theorem failedEdgeUtil_of_pos (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    {y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ} (f₀ : D → inst.graph.Dart → ℝ)
    {e : inst.graph.edgeSet} (hCap : 0 < inst.installedCap y e) :
    failedEdgeUtil inst y f₀ e = failedEdgeFlow inst.graph f₀ e / inst.installedCap y e := by
  rw [failedEdgeUtil_def, ite_eq_left_iff.mpr fun h ↦ absurd hCap h]

/-- Unfolding `failedEdgeUtil` when installed edge capacity vanishes. -/
theorem failedEdgeUtil_of_cap_eq_zero (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    {y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ} (f₀ : D → inst.graph.Dart → ℝ)
    {e : inst.graph.edgeSet} (hCap : inst.installedCap y e = 0) :
    failedEdgeUtil inst y f₀ e = 0 := by
  rw [failedEdgeUtil_def, hCap, ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl 0)]

/-- Feasibility bound on utilization: whenever `f₀` is a feasible base-scenario flow under
capacity installation `y` (`F = ∅`), every edge has utilization `μ_e ≤ 1`. -/
theorem failedEdgeUtil_le_one_of_base_feasible (inst : SNDPInstance V D S M)
    [DecidableRel inst.graph.Adj] {y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ}
    {f₀ : D → inst.graph.Dart → ℝ} (hf : inst.IsScenarioFlowFeasible ∅ y f₀)
    (e : inst.graph.edgeSet) :
    failedEdgeUtil inst y f₀ e ≤ 1 := by
  rw [failedEdgeUtil_def]
  split_ifs with hCap
  · rw [div_le_one hCap, failedEdgeFlow_eq_sum_edgeFlow inst.graph hf.nonneg e]
    exact hf.cap_le e (Finset.notMem_empty e)
  · exact zero_le_one

/-- Whenever `f₀` is feasible in the base scenario under `y`, `failedEdgeUtil inst y f₀ e ∈ [0, 1]`
for every edge `e`. -/
theorem failedEdgeUtil_mem_Icc_of_base_feasible (inst : SNDPInstance V D S M)
    [DecidableRel inst.graph.Adj] {y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ}
    {f₀ : D → inst.graph.Dart → ℝ} (hf : inst.IsScenarioFlowFeasible ∅ y f₀)
    (e : inst.graph.edgeSet) :
    failedEdgeUtil inst y f₀ e ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨failedEdgeUtil_nonneg inst y f₀ e, failedEdgeUtil_le_one_of_base_feasible inst hf e⟩

end FailedEdgeFeatures

/-! ### 3. Betweenness centrality on shortest graph paths -/

section BetweennessCentrality

/-- Finite set of all shortest simple paths between `u` and `v` in `G` (paths whose length equals
`G.dist u v`). -/
noncomputable def shortestPaths {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) : Finset (G.Path u v) :=
  Finset.univ.filter fun p ↦ p.1.length = G.dist u v

/-- Definitional expansion of `shortestPaths`. -/
theorem shortestPaths_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) :
    shortestPaths G u v = Finset.univ.filter fun p ↦ p.1.length = G.dist u v :=
  rfl

/-- Membership characterization for `shortestPaths`. -/
@[simp, grind =]
theorem mem_shortestPaths {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} {p : G.Path u v} :
    p ∈ shortestPaths G u v ↔ p.1.length = G.dist u v := by
  simp [shortestPaths_def]

/-- Whenever `v` is reachable from `u` in `G`, `shortestPaths G u v` is nonempty. -/
theorem shortestPaths_nonempty_of_reachable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (hr : G.Reachable u v) :
    (shortestPaths G u v).Nonempty := by
  obtain ⟨w, hwPath, hwLen⟩ := hr.exists_path_of_dist
  exact ⟨⟨w, hwPath⟩, mem_shortestPaths G |>.mpr hwLen⟩

/-- Whenever `v` is unreachable from `u` in `G`, `shortestPaths G u v` is empty. -/
theorem shortestPaths_empty_of_not_reachable {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} (hnr : ¬ G.Reachable u v) :
    shortestPaths G u v = ∅ := by
  ext p
  simp only [Finset.notMem_empty, iff_false]
  intro _
  exact hnr p.1.reachable

/-- Finite set of shortest simple paths from `u` to `v` in `G` that traverse edge `e`. -/
noncomputable def shortestPathsThroughEdge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (e : G.edgeSet) : Finset (G.Path u v) :=
  (shortestPaths G u v).filter fun p ↦ e.1 ∈ p.1.edges

/-- Definitional expansion of `shortestPathsThroughEdge`. -/
theorem shortestPathsThroughEdge_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (e : G.edgeSet) :
    shortestPathsThroughEdge G u v e =
      (shortestPaths G u v).filter fun p ↦ e.1 ∈ p.1.edges :=
  rfl

/-- Membership characterization for `shortestPathsThroughEdge`. -/
@[simp, grind =]
theorem mem_shortestPathsThroughEdge {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {u v : V} {e : G.edgeSet} {p : G.Path u v} :
    p ∈ shortestPathsThroughEdge G u v e ↔ p.1.length = G.dist u v ∧ e.1 ∈ p.1.edges := by
  simp [shortestPathsThroughEdge_def]

/-- `shortestPathsThroughEdge G u v e` is a subset of `shortestPaths G u v`. -/
theorem shortestPathsThroughEdge_subset {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (e : G.edgeSet) :
    shortestPathsThroughEdge G u v e ⊆ shortestPaths G u v :=
  Finset.filter_subset _ _

/-- The number of shortest paths through `e` never exceeds the total number of shortest paths
between `u` and `v`. -/
theorem shortestPathsThroughEdge_card_le {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (e : G.edgeSet) :
    (shortestPathsThroughEdge G u v e).card ≤ (shortestPaths G u v).card :=
  Finset.card_le_card (shortestPathsThroughEdge_subset G u v e)

/-- Fraction of shortest `(u, v)`-paths in `G` that contain edge `e`, guarded to `0` if `u` and
`v` are disconnected. -/
noncomputable def pairEdgeBetweenness {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (e : G.edgeSet) : ℝ :=
  ((shortestPathsThroughEdge G u v e).card : ℝ) / ((shortestPaths G u v).card : ℝ)

/-- Definitional expansion of `pairEdgeBetweenness`. -/
theorem pairEdgeBetweenness_def {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (e : G.edgeSet) :
    pairEdgeBetweenness G u v e =
      ((shortestPathsThroughEdge G u v e).card : ℝ) / ((shortestPaths G u v).card : ℝ) :=
  rfl

/-- Pairwise edge betweenness is always nonnegative. -/
theorem pairEdgeBetweenness_nonneg {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (e : G.edgeSet) :
    0 ≤ pairEdgeBetweenness G u v e := by
  rw [pairEdgeBetweenness_def]
  positivity

/-- Pairwise edge betweenness is at most `1`. -/
theorem pairEdgeBetweenness_le_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (e : G.edgeSet) :
    pairEdgeBetweenness G u v e ≤ 1 := by
  rw [pairEdgeBetweenness_def]
  by_cases hEmpty : (shortestPaths G u v).card = 0
  · simp [hEmpty]
  · have hPos : (0 : ℝ) < ((shortestPaths G u v).card : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_ne_zero hEmpty)
    rw [div_le_one hPos]
    exact_mod_cast shortestPathsThroughEdge_card_le G u v e

/-- Pairwise edge betweenness lies in `[0, 1]`. -/
theorem pairEdgeBetweenness_mem_Icc {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (u v : V) (e : G.edgeSet) :
    pairEdgeBetweenness G u v e ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨pairEdgeBetweenness_nonneg G u v e, pairEdgeBetweenness_le_one G u v e⟩

/-- Sum of shortest-path edge betweenness fractions across all demands `d : D`. -/
noncomputable def totalDemandBetweenness {V D S : Type*} {M : Sym2 V → Type*}
    [Fintype V] [DecidableEq V] [Fintype D] [Fintype S] [∀ e, Fintype (M e)]
    (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (e : inst.graph.edgeSet) : ℝ :=
  ∑ d : D, pairEdgeBetweenness inst.graph (inst.orig d) (inst.dest d) e

/-- Definitional expansion of `totalDemandBetweenness`. -/
theorem totalDemandBetweenness_def {V D S : Type*} {M : Sym2 V → Type*}
    [Fintype V] [DecidableEq V] [Fintype D] [Fintype S] [∀ e, Fintype (M e)]
    (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (e : inst.graph.edgeSet) :
    totalDemandBetweenness inst e =
      ∑ d : D, pairEdgeBetweenness inst.graph (inst.orig d) (inst.dest d) e :=
  rfl

/-- Normalized demand-pair betweenness centrality `β_e` of edge `e`, obtained as the mean of
`pairEdgeBetweenness` over all demand pairs `(o_d, t_d)` (guarded to `0` if `D` is empty). -/
noncomputable def demandBetweennessCentrality {V D S : Type*} {M : Sym2 V → Type*}
    [Fintype V] [DecidableEq V] [Fintype D] [Fintype S] [∀ e, Fintype (M e)]
    (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (e : inst.graph.edgeSet) : ℝ :=
  totalDemandBetweenness inst e / (Fintype.card D : ℝ)

/-- Definitional expansion of `demandBetweennessCentrality`. -/
theorem demandBetweennessCentrality_def {V D S : Type*} {M : Sym2 V → Type*}
    [Fintype V] [DecidableEq V] [Fintype D] [Fintype S] [∀ e, Fintype (M e)]
    (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (e : inst.graph.edgeSet) :
    demandBetweennessCentrality inst e =
      (∑ d : D, pairEdgeBetweenness inst.graph (inst.orig d) (inst.dest d) e) /
        (Fintype.card D : ℝ) :=
  rfl

/-- Demand betweenness centrality `β_e` is always nonnegative. -/
theorem demandBetweennessCentrality_nonneg {V D S : Type*} {M : Sym2 V → Type*}
    [Fintype V] [DecidableEq V] [Fintype D] [Fintype S] [∀ e, Fintype (M e)]
    (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (e : inst.graph.edgeSet) :
    0 ≤ demandBetweennessCentrality inst e := by
  rw [demandBetweennessCentrality_def]
  exact div_nonneg (Finset.sum_nonneg fun d _ ↦ pairEdgeBetweenness_nonneg _ _ _ _)
    (Nat.cast_nonneg _)

/-- Demand betweenness centrality `β_e` is at most `1`. -/
theorem demandBetweennessCentrality_le_one {V D S : Type*} {M : Sym2 V → Type*}
    [Fintype V] [DecidableEq V] [Fintype D] [Fintype S] [∀ e, Fintype (M e)]
    (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (e : inst.graph.edgeSet) :
    demandBetweennessCentrality inst e ≤ 1 := by
  rw [demandBetweennessCentrality_def]
  by_cases hEmpty : Fintype.card D = 0
  · simp [hEmpty]
  · have hPos : (0 : ℝ) < (Fintype.card D : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hEmpty)
    rw [div_le_one hPos]
    calc ∑ d : D, pairEdgeBetweenness inst.graph (inst.orig d) (inst.dest d) e
        ≤ ∑ _d : D, (1 : ℝ) :=
          Finset.sum_le_sum fun d _ ↦ pairEdgeBetweenness_le_one _ _ _ _
      _ = (Fintype.card D : ℝ) := by simp

/-- Demand betweenness centrality `β_e` lies in `[0, 1]`. -/
theorem demandBetweennessCentrality_mem_Icc {V D S : Type*} {M : Sym2 V → Type*}
    [Fintype V] [DecidableEq V] [Fintype D] [Fintype S] [∀ e, Fintype (M e)]
    (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (e : inst.graph.edgeSet) :
    demandBetweennessCentrality inst e ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨demandBetweennessCentrality_nonneg inst e, demandBetweennessCentrality_le_one inst e⟩

end BetweennessCentrality

/-! ### 4. Assembled 8-dimensional feature vector and stabilization reset -/

section FeatureVectorAndReset

/-- Assembled `8`-dimensional scenario feature vector
`φ(s) = (κ_e, ψ_e, μ_e, β_e, ν̄_s, ρ_s, τ_s, ζ_s) ∈ ℝ^8`. -/
noncomputable def scenarioFeatureVec
    {V D S : Type*} {M : Sym2 V → Type*}
    [Fintype V] [DecidableEq V] [Fintype D] [Fintype S] [∀ e, Fintype (M e)]
    (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ)
    (f₀ : D → inst.graph.Dart → ℝ)
    (e : inst.graph.edgeSet)
    (hist : S → ScenarioHistory) (t : ℕ) (s : S) : FeatureSpace :=
  WithLp.toLp 2 ![
    failedEdgeCap inst y e,
    failedEdgeFlow inst.graph f₀ e,
    failedEdgeUtil inst y f₀ e,
    demandBetweennessCentrality inst e,
    avgViolation (hist s).cutIters (hist s).violation,
    reliability (hist s).cutIters (hist s).examinedIters,
    totalShare (fun s' ↦ (hist s').cutIters) s,
    (staleness t (hist s).examinedIters : ℝ)
  ]

/-- Definitional expansion of `scenarioFeatureVec`. -/
theorem scenarioFeatureVec_def
    {V D S : Type*} {M : Sym2 V → Type*}
    [Fintype V] [DecidableEq V] [Fintype D] [Fintype S] [∀ e, Fintype (M e)]
    (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ)
    (f₀ : D → inst.graph.Dart → ℝ)
    (e : inst.graph.edgeSet)
    (hist : S → ScenarioHistory) (t : ℕ) (s : S) :
    scenarioFeatureVec inst y f₀ e hist t s =
      WithLp.toLp 2 ![
        failedEdgeCap inst y e,
        failedEdgeFlow inst.graph f₀ e,
        failedEdgeUtil inst y f₀ e,
        demandBetweennessCentrality inst e,
        avgViolation (hist s).cutIters (hist s).violation,
        reliability (hist s).cutIters (hist s).examinedIters,
        totalShare (fun s' ↦ (hist s').cutIters) s,
        (staleness t (hist s).examinedIters : ℝ)
      ] :=
  rfl

section CoordinateEvaluations

variable {V D S : Type*} {M : Sym2 V → Type*}
  [Fintype V] [DecidableEq V] [Fintype D] [Fintype S] [∀ e, Fintype (M e)]
  (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
  (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ)
  (f₀ : D → inst.graph.Dart → ℝ)
  (e : inst.graph.edgeSet)
  (hist : S → ScenarioHistory) (t : ℕ) (s : S)

/-- Coordinate `0` of `scenarioFeatureVec` is failed edge capacity `κ_e`. -/
@[simp] theorem scenarioFeatureVec_0 :
    scenarioFeatureVec inst y f₀ e hist t s 0 = failedEdgeCap inst y e := rfl

/-- Coordinate `1` of `scenarioFeatureVec` is failed edge flow `ψ_e`. -/
@[simp] theorem scenarioFeatureVec_1 :
    scenarioFeatureVec inst y f₀ e hist t s 1 = failedEdgeFlow inst.graph f₀ e := rfl

/-- Coordinate `2` of `scenarioFeatureVec` is failed edge utilization `μ_e`. -/
@[simp] theorem scenarioFeatureVec_2 :
    scenarioFeatureVec inst y f₀ e hist t s 2 = failedEdgeUtil inst y f₀ e := rfl

/-- Coordinate `3` of `scenarioFeatureVec` is betweenness centrality `β_e`. -/
@[simp] theorem scenarioFeatureVec_3 :
    scenarioFeatureVec inst y f₀ e hist t s 3 = demandBetweennessCentrality inst e := rfl

/-- Coordinate `4` of `scenarioFeatureVec` is average violation `ν̄_s`. -/
@[simp] theorem scenarioFeatureVec_4 :
    scenarioFeatureVec inst y f₀ e hist t s 4 =
      avgViolation (hist s).cutIters (hist s).violation := rfl

/-- Coordinate `5` of `scenarioFeatureVec` is reliability `ρ_s`. -/
@[simp] theorem scenarioFeatureVec_5 :
    scenarioFeatureVec inst y f₀ e hist t s 5 =
      reliability (hist s).cutIters (hist s).examinedIters := rfl

/-- Coordinate `6` of `scenarioFeatureVec` is total cut share `τ_s`. -/
@[simp] theorem scenarioFeatureVec_6 :
    scenarioFeatureVec inst y f₀ e hist t s 6 =
      totalShare (fun s' ↦ (hist s').cutIters) s := rfl

/-- Coordinate `7` of `scenarioFeatureVec` is staleness `ζ_s`. -/
@[simp] theorem scenarioFeatureVec_7 :
    scenarioFeatureVec inst y f₀ e hist t s 7 =
      (staleness t (hist s).examinedIters : ℝ) := rfl

end CoordinateEvaluations

/-- Stabilization-round history reset clearing `examinedIters` and `cutIters` for every scenario
while preserving the violation function signature. -/
def resetHistory {S : Type*} (hist : S → ScenarioHistory) : S → ScenarioHistory :=
  fun s ↦
    { examinedIters := ∅
      cutIters := ∅
      cut_subset_examined := Finset.Subset.refl ∅
      violation := (hist s).violation }

/-- Definitional expansion of `resetHistory`. -/
theorem resetHistory_def {S : Type*} (hist : S → ScenarioHistory) (s : S) :
    resetHistory hist s =
      { examinedIters := ∅
        cutIters := ∅
        cut_subset_examined := Finset.Subset.refl ∅
        violation := (hist s).violation } :=
  rfl

/-- After `resetHistory`, every scenario's `examinedIters` is empty. -/
@[simp] theorem resetHistory_examinedIters {S : Type*} (hist : S → ScenarioHistory) (s : S) :
    (resetHistory hist s).examinedIters = ∅ := rfl

/-- After `resetHistory`, every scenario's `cutIters` is empty. -/
@[simp] theorem resetHistory_cutIters {S : Type*} (hist : S → ScenarioHistory) (s : S) :
    (resetHistory hist s).cutIters = ∅ := rfl

/-- At stabilization rounds, `resetHistory` zeroes out `ν̄_s`, `ρ_s`, and `τ_s`, resets
staleness to `t` (hence `0` at round `0`), and preserves `κ_e`, `ψ_e`, `μ_e`, and topological
betweenness centrality `β_e`. -/
theorem resetHistory_invariance
    {V D S : Type*} {M : Sym2 V → Type*}
    [Fintype V] [DecidableEq V] [Fintype D] [Fintype S] [∀ e, Fintype (M e)]
    (inst : SNDPInstance V D S M) [DecidableRel inst.graph.Adj]
    (y : ∀ e : inst.graph.edgeSet, M e.1 → ℕ)
    (f₀ : D → inst.graph.Dart → ℝ)
    (e : inst.graph.edgeSet)
    (hist : S → ScenarioHistory) (t : ℕ) (s : S) :
    scenarioFeatureVec inst y f₀ e (resetHistory hist) t s 0 =
        scenarioFeatureVec inst y f₀ e hist t s 0 ∧
      scenarioFeatureVec inst y f₀ e (resetHistory hist) t s 1 =
        scenarioFeatureVec inst y f₀ e hist t s 1 ∧
      scenarioFeatureVec inst y f₀ e (resetHistory hist) t s 2 =
        scenarioFeatureVec inst y f₀ e hist t s 2 ∧
      scenarioFeatureVec inst y f₀ e (resetHistory hist) t s 3 =
        scenarioFeatureVec inst y f₀ e hist t s 3 ∧
      scenarioFeatureVec inst y f₀ e (resetHistory hist) t s 4 = 0 ∧
      scenarioFeatureVec inst y f₀ e (resetHistory hist) t s 5 = 0 ∧
      scenarioFeatureVec inst y f₀ e (resetHistory hist) t s 6 = 0 ∧
      scenarioFeatureVec inst y f₀ e (resetHistory hist) t s 7 = (t : ℝ) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [scenarioFeatureVec_0, scenarioFeatureVec_0]
  · rw [scenarioFeatureVec_1, scenarioFeatureVec_1]
  · rw [scenarioFeatureVec_2, scenarioFeatureVec_2]
  · rw [scenarioFeatureVec_3, scenarioFeatureVec_3]
  · rw [scenarioFeatureVec_4, resetHistory_cutIters, avgViolation_empty]
  · rw [scenarioFeatureVec_5, resetHistory_cutIters, resetHistory_examinedIters,
      reliability_empty]
  · rw [scenarioFeatureVec_6]
    exact totalShare_of_all_empty (fun s' ↦ resetHistory_cutIters hist s') s
  · rw [scenarioFeatureVec_7, resetHistory_examinedIters, staleness_empty]

end FeatureVectorAndReset

/-! ### 5. Non-vacuity witnesses and end-to-end pipeline -/

section TriangleAndPathWitnesses

private def triEdge01 : triangleSNDP.graph.edgeSet := ⟨s((0 : Fin 3), 1), by decide⟩
private def triEdge02 : triangleSNDP.graph.edgeSet := ⟨s((0 : Fin 3), 2), by decide⟩
private def triEdge12 : triangleSNDP.graph.edgeSet := ⟨s((1 : Fin 3), 2), by decide⟩
private def triDart01 : triangleSNDP.graph.Dart := ⟨(0, 1), by decide⟩

private def triDirectPath : triangleSNDP.graph.Path 0 1 :=
  ⟨Walk.cons (by decide) Walk.nil, by simp [Walk.isPath_def]⟩

private lemma shortestPaths_triangle_01 :
    shortestPaths triangleSNDP.graph 0 1 = {triDirectPath} := by
  have hDist : triangleSNDP.graph.dist 0 1 = 1 :=
    SimpleGraph.dist_top_of_ne (by decide)
  ext p
  rw [mem_shortestPaths, Finset.mem_singleton, hDist]
  constructor
  · intro hp
    rcases p with ⟨w, hw⟩
    cases w with
    | cons h1 w1 =>
      simp only [Walk.length_cons, Nat.add_eq_right] at hp
      cases w1 with
      | nil =>
        ext1
        rfl
      | cons _ _ =>
        simp at hp
  · rintro rfl
    rfl

/-- In `triangleSNDP` (`K_3` with demand `0 → 1`), the direct edge `s(0, 1)` lies on the unique
shortest path and hence has betweenness centrality `1`. -/
theorem triangleSNDP_centrality_direct :
    demandBetweennessCentrality triangleSNDP ⟨s((0 : Fin 3), 1), by decide⟩ = 1 := by
  rw [demandBetweennessCentrality_def]
  have hCardD : Fintype.card (Fin 1) = 1 := by decide
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hCardD, Nat.cast_one,
    div_one]
  change pairEdgeBetweenness triangleSNDP.graph 0 1 triEdge01 = 1
  rw [pairEdgeBetweenness_def]
  have hThrough : shortestPathsThroughEdge triangleSNDP.graph 0 1 triEdge01 = {triDirectPath} := by
    rw [shortestPathsThroughEdge_def, shortestPaths_triangle_01]
    ext p
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨rfl, _⟩
      rfl
    · rintro rfl
      refine ⟨rfl, ?_⟩
      simp [triDirectPath, triEdge01]
  rw [hThrough, shortestPaths_triangle_01, Finset.card_singleton, Nat.cast_one, div_one]

/-- In `triangleSNDP` (`K_3` with demand `0 → 1`), the off-path edge `s(0, 2)` lies on zero
shortest paths and hence has betweenness centrality `0`. -/
theorem triangleSNDP_centrality_02 :
    demandBetweennessCentrality triangleSNDP ⟨s((0 : Fin 3), 2), by decide⟩ = 0 := by
  rw [demandBetweennessCentrality_def]
  have hCardD : Fintype.card (Fin 1) = 1 := by decide
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hCardD, Nat.cast_one,
    div_one]
  change pairEdgeBetweenness triangleSNDP.graph 0 1 triEdge02 = 0
  rw [pairEdgeBetweenness_def]
  have hThrough : shortestPathsThroughEdge triangleSNDP.graph 0 1 triEdge02 = ∅ := by
    rw [shortestPathsThroughEdge_def, shortestPaths_triangle_01]
    ext p
    simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro rfl
    simp [triDirectPath, triEdge02]
  rw [hThrough, Finset.card_empty, Nat.cast_zero, zero_div]

/-- In `triangleSNDP` (`K_3` with demand `0 → 1`), the off-path edge `s(1, 2)` lies on zero
shortest paths and hence has betweenness centrality `0`. -/
theorem triangleSNDP_centrality_12 :
    demandBetweennessCentrality triangleSNDP ⟨s((1 : Fin 3), 2), by decide⟩ = 0 := by
  rw [demandBetweennessCentrality_def]
  have hCardD : Fintype.card (Fin 1) = 1 := by decide
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hCardD, Nat.cast_one,
    div_one]
  change pairEdgeBetweenness triangleSNDP.graph 0 1 triEdge12 = 0
  rw [pairEdgeBetweenness_def]
  have hThrough : shortestPathsThroughEdge triangleSNDP.graph 0 1 triEdge12 = ∅ := by
    rw [shortestPathsThroughEdge_def, shortestPaths_triangle_01]
    ext p
    simp only [Finset.mem_filter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro rfl
    simp [triDirectPath, triEdge12]
  rw [hThrough, Finset.card_empty, Nat.cast_zero, zero_div]

/-- Deleting the direct edge `s(0, 1)` from `K_3` leaves the two-edge path `0 - 2 - 1`: both
edges `s(0, 2)` and `s(2, 1)` have pairwise betweenness centrality `1` on shortest paths of
length `2`. -/
theorem path3_shortestPaths_betweenness :
    let G : SimpleGraph (Fin 3) := (⊤ : SimpleGraph (Fin 3)).deleteEdges {s(0, 1)}
    pairEdgeBetweenness G 0 1 ⟨s(0, 2), by decide⟩ = 1 ∧
      pairEdgeBetweenness G 0 1 ⟨s(2, 1), by decide⟩ = 1 := by
  intro G
  let p021 : G.Path 0 1 :=
    ⟨Walk.cons (by decide : G.Adj 0 2) (Walk.cons (by decide : G.Adj 2 1) Walk.nil),
      by
        rw [Walk.isPath_def]
        simp only [Walk.support_cons, Walk.support_nil]
        decide⟩
  have hAdj01 : ¬ G.Adj 0 1 := by decide
  have hWalk021 : G.Reachable 0 1 := p021.1.reachable
  have hDistGe : 1 < G.dist 0 1 := hWalk021.one_lt_dist_of_ne_of_not_adj (by decide) hAdj01
  have hDistLe : G.dist 0 1 ≤ 2 := SimpleGraph.dist_le p021.1
  have hDist : G.dist 0 1 = 2 := by omega
  have hSP : shortestPaths G 0 1 = {p021} := by
    ext p
    rw [mem_shortestPaths, Finset.mem_singleton, hDist]
    constructor
    · intro hp
      rcases p with ⟨w, hw⟩
      cases w with
      | cons h1 w1 =>
        rename_i v1
        fin_cases v1
        · exact absurd rfl (G.ne_of_adj h1)
        · exact absurd h1 hAdj01
        · cases w1 with
          | cons h2 w2 =>
            rename_i v2
            fin_cases v2
            · simp [Walk.isPath_def] at hw
            · cases w2 with
              | nil =>
                ext1
                rfl
              | cons _ _ =>
                simp at hp
            · exact absurd rfl (G.ne_of_adj h2)
    · rintro rfl
      rfl
  constructor
  · rw [pairEdgeBetweenness_def]
    have hThrough : shortestPathsThroughEdge G 0 1 ⟨s(0, 2), by decide⟩ = {p021} := by
      rw [shortestPathsThroughEdge_def, hSP]
      ext p
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl, _⟩; rfl
      · rintro rfl; exact ⟨rfl, by simp [p021]⟩
    rw [hThrough, hSP, Finset.card_singleton, Nat.cast_one, div_one]
  · rw [pairEdgeBetweenness_def]
    have hThrough : shortestPathsThroughEdge G 0 1 ⟨s(2, 1), by decide⟩ = {p021} := by
      rw [shortestPathsThroughEdge_def, hSP]
      ext p
      simp only [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨rfl, _⟩; rfl
      · rintro rfl; exact ⟨rfl, by simp [p021]⟩
    rw [hThrough, hSP, Finset.card_singleton, Nat.cast_one, div_one]

/-- Base-scenario unit routing on `triangleSNDP` sending `1` unit of demand `0 → 1` along
the direct dart `(0, 1)`. -/
noncomputable def triangleBaseFlow : Fin 1 → triangleSNDP.graph.Dart → ℝ :=
  fun _ a ↦ if a = ⟨((0 : Fin 3), 1), by decide⟩ then 1 else 0

/-- Definitional expansion of `triangleBaseFlow`. -/
theorem triangleBaseFlow_def (d : Fin 1) (a : triangleSNDP.graph.Dart) :
    triangleBaseFlow d a = if a = ⟨((0 : Fin 3), 1), by decide⟩ then 1 else 0 :=
  rfl

private lemma tri_sum_ind_fst {v : Fin 3} :
    (∑ a : triangleSNDP.graph.Dart with a.fst = v, if a = triDart01 then (1 : ℝ) else 0) =
      if triDart01.fst = v then 1 else 0 := by
  rw [Finset.sum_ite_eq']
  simp

private lemma tri_sum_ind_snd {v : Fin 3} :
    (∑ a : triangleSNDP.graph.Dart with a.snd = v, if a = triDart01 then (1 : ℝ) else 0) =
      if triDart01.snd = v then 1 else 0 := by
  rw [Finset.sum_ite_eq']
  simp

private lemma tri_sum_ind_edge (e : triangleSNDP.graph.edgeSet) :
    (∑ a : triangleSNDP.graph.Dart with a.edge = e.1, if a = triDart01 then (1 : ℝ) else 0) =
      if triDart01.edge = e.1 then 1 else 0 := by
  rw [Finset.sum_ite_eq']
  simp

/-- `triangleBaseFlow` is feasible in the base scenario `∅` under `y_nonSurvivable`. -/
theorem triangleBaseFlow_isScenarioFlowFeasible :
    triangleSNDP.IsScenarioFlowFeasible ∅ y_nonSurvivable triangleBaseFlow := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d v
    rw [outflow_def, inflow_def]
    change (∑ a : triangleSNDP.graph.Dart with a.fst = v,
        if a = triDart01 then (1 : ℝ) else 0) -
      (∑ a : triangleSNDP.graph.Dart with a.snd = v,
        if a = triDart01 then (1 : ℝ) else 0) = triangleSNDP.netDemand d v
    rw [tri_sum_ind_fst, tri_sum_ind_snd, SNDPInstance.netDemand_def]
    change (if triDart01.fst = v then (1 : ℝ) else 0) - (if triDart01.snd = v then 1 else 0) =
      if v = 0 then 1 else if v = 1 then -1 else 0
    fin_cases v
    · have hf : triDart01.fst = 0 := rfl
      have hs : triDart01.snd = 1 := rfl
      rw [hf, hs]
      norm_num
    · have hf : triDart01.fst = 0 := rfl
      have hs : triDart01.snd = 1 := rfl
      rw [hf, hs]
      norm_num
    · have hf : triDart01.fst = 0 := rfl
      have hs : triDart01.snd = 1 := rfl
      rw [hf, hs]
      norm_num
  · intro e _
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, edgeFlow_def]
    change (∑ a : triangleSNDP.graph.Dart with a.edge = e.1,
        if a = triDart01 then (1 : ℝ) else 0) ≤ triangleSNDP.installedCap y_nonSurvivable e
    rw [tri_sum_ind_edge]
    have hCap : triangleSNDP.installedCap y_nonSurvivable e =
        if e.1 = s((0 : Fin 3), 1) then 1 else 0 := by
      simp only [SNDPInstance.installedCap_apply, Fintype.univ_punit, Finset.sum_singleton]
      have hC : triangleSNDP.cap e () = 1 := rfl
      have hY : y_nonSurvivable e () = if e.1 = s((0 : Fin 3), 1) then 1 else 0 := rfl
      rw [hC, hY]
      split_ifs <;> norm_num
    rw [hCap]
    have heq : (triDart01.edge = e.1) ↔ (e.1 = s((0 : Fin 3), 1)) := by
      simp [triDart01, eq_comm]
    split_ifs with h1 h2
    · exact le_rfl
    · exact False.elim (h2 (heq.mp h1))
    · norm_num
    · exact le_rfl
  · intro d e he
    exact False.elim (Finset.notMem_empty e he)
  · intro d a
    change (0 : ℝ) ≤ if a = triDart01 then 1 else 0
    split_ifs <;> norm_num

private lemma tri_failedEdgeFlow_direct :
    failedEdgeFlow triangleSNDP.graph triangleBaseFlow triEdge01 = 1 := by
  rw [failedEdgeFlow_eq_sum_add_symm triangleSNDP.graph triangleBaseFlow
    (show triDart01.edge = triEdge01.1 from rfl)]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
  change |if triDart01 = triDart01 then (1 : ℝ) else 0| +
    |if triDart01.symm = triDart01 then (1 : ℝ) else 0| = 1
  simp [triDart01.symm_ne]

/-- Concrete end-to-end adaptive Benders pipeline witness on `triangleSNDP` connecting
`ProblemFormulation` (`y_nonSurvivable`, `IsScenarioFlowFeasible`), `ScoringFeatures`
(`scenarioFeatureVec`, `failedEdgeUtil ≤ 1`, `demandBetweennessCentrality`),
`LogisticRegressionAndMetrics` (`logisticProb ∈ (0, 1)`, `sgdUpdateWeights`), and
`OracleAndSelection` (`exists_isDecreasingScoreOrder`, `selectByOrder`, `propBudget`). -/
theorem triangleSNDP_adaptive_pipeline_witness
    (hist : (⊤ : SimpleGraph (Fin 3)).edgeSet → ScenarioHistory) (t : ℕ)
    (w : FeatureSpace) (b α reg : ℝ) :
    let S := (⊤ : SimpleGraph (Fin 3)).edgeSet
    let φ : S → FeatureSpace :=
      fun s ↦ scenarioFeatureVec triangleSNDP y_nonSurvivable triangleBaseFlow s hist t s
    let score : S → ℝ := fun s ↦ logisticProb w b (φ s)
    let budget : ℕ := propBudget (Fintype.card S) (0.5 : ℝ)
    (∀ s : S,
        failedEdgeUtil triangleSNDP y_nonSurvivable triangleBaseFlow s ∈ Set.Icc (0 : ℝ) 1) ∧
      (φ ⟨s((0 : Fin 3), 1), by decide⟩ 0 = 1 ∧
        φ ⟨s((0 : Fin 3), 1), by decide⟩ 1 = 1 ∧
        φ ⟨s((0 : Fin 3), 1), by decide⟩ 2 = 1 ∧
        φ ⟨s((0 : Fin 3), 1), by decide⟩ 3 = 1) ∧
      (∀ s : S, score s ∈ Set.Ioo (0 : ℝ) 1) ∧
      budget = 2 ∧
      (∃ order : Fin (Fintype.card S) ≃ S,
        IsDecreasingScoreOrder score order ∧
        (selectByOrder order budget).card = 2 ∧
        (∀ s₁ ∈ selectByOrder order budget, ∀ s₂ ∉ selectByOrder order budget,
          score s₂ ≤ score s₁)) ∧
      (∀ s : S, ∀ z : Bool,
        sgdUpdateWeights α reg z w (φ s) b =
          w - α • gradient (fun w' ↦ regLogisticLoss reg z w' b (φ s)) w) := by
  intro S φ score budget
  have hUtil : ∀ s : S,
      failedEdgeUtil triangleSNDP y_nonSurvivable triangleBaseFlow s ∈ Set.Icc (0 : ℝ) 1 :=
    fun s ↦ failedEdgeUtil_mem_Icc_of_base_feasible triangleSNDP
      triangleBaseFlow_isScenarioFlowFeasible s
  have hCap01 : failedEdgeCap triangleSNDP y_nonSurvivable triEdge01 = 1 := by
    simp only [failedEdgeCap_apply, SNDPInstance.installedCap_apply, Fintype.univ_punit,
      Finset.sum_singleton]
    have hC : triangleSNDP.cap triEdge01 () = 1 := rfl
    have hY : y_nonSurvivable triEdge01 () = 1 := by
      have h0 : y_nonSurvivable triEdge01 () =
          if triEdge01.1 = s((0 : Fin 3), 1) then 1 else 0 := rfl
      rw [h0]
      rfl
    rw [hC, hY]
    norm_num
  have hUtil01 : failedEdgeUtil triangleSNDP y_nonSurvivable triangleBaseFlow triEdge01 = 1 := by
    rw [failedEdgeUtil_of_pos triangleSNDP triangleBaseFlow]
    · rw [tri_failedEdgeFlow_direct]
      have hInst : triangleSNDP.installedCap y_nonSurvivable triEdge01 = 1 := by
        simpa only [failedEdgeCap_apply] using hCap01
      rw [hInst, div_one]
    · have hInst : triangleSNDP.installedCap y_nonSurvivable triEdge01 = 1 := by
        simpa only [failedEdgeCap_apply] using hCap01
      exact hInst.symm ▸ zero_lt_one
  have hCent01 : demandBetweennessCentrality triangleSNDP triEdge01 = 1 :=
    triangleSNDP_centrality_direct
  have hCardS : Fintype.card S = 3 := by
    change Fintype.card (⊤ : SimpleGraph (Fin 3)).edgeSet = 3
    rw [SimpleGraph.card_edgeSet, SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
    decide
  have hBudget : budget = 2 := by
    dsimp only [budget]
    rw [propBudget_apply, hCardS, Nat.ceil_eq_iff (by norm_num : (2 : ℕ) ≠ 0)]
    norm_num
  obtain ⟨order, hOrd⟩ := exists_isDecreasingScoreOrder score
  refine ⟨hUtil, ⟨?_, ?_, ?_, ?_⟩, fun s ↦ logisticProb_mem_Ioo w b (φ s), hBudget,
    ⟨order, hOrd, ?_, fun s₁ hs₁ s₂ hs₂ ↦ selectByOrder_threshold_optimal hOrd budget hs₁ hs₂⟩,
    fun s z ↦ sgdUpdateWeights_eq_sub_smul_gradient α reg z w (φ s) b⟩
  · have hEq : φ ⟨s((0 : Fin 3), 1), by decide⟩ =
        scenarioFeatureVec triangleSNDP y_nonSurvivable triangleBaseFlow
          triEdge01 hist t ⟨s((0 : Fin 3), 1), by decide⟩ := rfl
    rw [hEq, scenarioFeatureVec_0]
    exact hCap01
  · have hEq : φ ⟨s((0 : Fin 3), 1), by decide⟩ =
        scenarioFeatureVec triangleSNDP y_nonSurvivable triangleBaseFlow
          triEdge01 hist t ⟨s((0 : Fin 3), 1), by decide⟩ := rfl
    rw [hEq, scenarioFeatureVec_1]
    exact tri_failedEdgeFlow_direct
  · have hEq : φ ⟨s((0 : Fin 3), 1), by decide⟩ =
        scenarioFeatureVec triangleSNDP y_nonSurvivable triangleBaseFlow
          triEdge01 hist t ⟨s((0 : Fin 3), 1), by decide⟩ := rfl
    rw [hEq, scenarioFeatureVec_2]
    exact hUtil01
  · have hEq : φ ⟨s((0 : Fin 3), 1), by decide⟩ =
        scenarioFeatureVec triangleSNDP y_nonSurvivable triangleBaseFlow
          triEdge01 hist t ⟨s((0 : Fin 3), 1), by decide⟩ := rfl
    rw [hEq, scenarioFeatureVec_3]
    exact hCent01
  · rw [card_selectByOrder, hBudget, hCardS]
    decide

end TriangleAndPathWitnesses

end Papers.arxiv_2604_09031
