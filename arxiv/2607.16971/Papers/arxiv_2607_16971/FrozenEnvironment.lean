module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bon A Koo, Edward Ju,
   "Occupation-condensation transition of a sublinearly vertex-reinforced random walk on regular
   tree", arXiv:2607.16971 (v1), https://arxiv.org/abs/2607.16971v1. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.BranchingNumber.TreeStructure
public import PaperLib.Probability.RandomWalk.BiasedTreeWalk.Conductance
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Sum

/-!
# Frozen-Environment Stationary Law, Complete-Graph Limit, and Backbone Recursion

This module formalizes the frozen-environment reversible Markov chain, complete-graph mean-field
degeneration, and three-term nonlinear backbone occupation recursion from Section 1 and Section 4
(`sec:theory`, Eqs. (4)–(9), and Remark 1) of Koo and Ju (`arXiv:2607.16971v1`), in Lean with
standard axioms:

1. **Frozen-environment walk and electrical network**: `frozenVertexWeight`,
   `frozenEdgeConductance`, `frozenWeightSum`, `frozenStationaryWeight`, and `frozenWalkKernel`,
   together with detailed balance (`detailed_balance_frozenWalk`,
   `detailed_balance_frozenWalk_real`), reversibility (`isReversible_frozenWalk`), stationarity
   (`invariant_frozenWalk`), identification with `conductanceKernel` on finite graphs
   (`frozenWalkKernel_eq_conductanceKernel`), and convergence of empirical transition weights on a
   positive-occupation core (`tendsto_vrrwStepProb_frozen_core`).
2. **Complete-graph mean-field degeneration**: vertex-independence of transition laws and
   invariance of the unnormalized vertex-weight measure on the looped complete graph
   (`completeGraph_frozen_stationary_proportional`), and cancellation of the reinforcement strength
   `β` from the limiting replicator weights (`tendsto_completeGraph_replicator_weight`) and
   replicator vector field (`tendsto_completeGraph_replicator_field`).
3. **Backbone recursion and neighbour-coupling ratio**: `IsBackboneSolution`, exact neighbor
   decomposition along any geodesic downray in `SimpleGraph.homogeneousTree b` into parent,
   backbone child, and `b - 1` off-backbone children (`backbone_neighborFinset_decomposition`),
   reduction of `weightedStationaryWeight` to the `b`-independent three-term recursion when
   off-backbone children vanish (`backbone_stationary_reduction`), and constancy of the
   neighbour-coupling ratio `neighbourCouplingRatio` (`neighbourCouplingRatio_eq`).
4. **Marginal exponent `a = 1 / 2` classification**: exact geometric-ansatz identity
   (`geometric_backbone_equation_identity`), uniqueness of `a = 1 / 2` and the parameter curve
   `1 = C * (Λ ^ (-1 / 2) + Λ ^ (1 / 2))` for non-constant geometric solutions
   (`eq_half_of_geometric_isBackboneSolution`), existence and normalizability of geometric
   solutions at `a = 1 / 2` (`geometric_isBackboneSolution_at_half`), non-vanishing lower bounds and
   non-summability for `0 < a < 1 / 2` (`lower_bound_of_isBackboneSolution_of_lt_half`,
   `eventually_lower_bound_of_isBackboneSolution_of_lt_half`,
   `not_tendsto_zero_of_isBackboneSolution_of_lt_half`,
   `not_summable_of_isBackboneSolution_of_lt_half`), and super-geometric decay of consecutive
   ratios for `1 / 2 < a < 1` (`tendsto_ratio_zero_of_isBackboneSolution_of_half_lt`).

## Main declarations

- **Frozen-environment chain**: `Papers.arxiv_2607_16971.frozenVertexWeight`,
  `Papers.arxiv_2607_16971.frozenEdgeConductance`,
  `Papers.arxiv_2607_16971.frozenWeightSum`,
  `Papers.arxiv_2607_16971.frozenStationaryWeight`,
  `Papers.arxiv_2607_16971.frozenWalkKernel`,
  `Papers.arxiv_2607_16971.detailed_balance_frozenWalk`,
  `Papers.arxiv_2607_16971.isReversible_frozenWalk`,
  `Papers.arxiv_2607_16971.invariant_frozenWalk`,
  `Papers.arxiv_2607_16971.frozenWalkKernel_eq_conductanceKernel`,
  `Papers.arxiv_2607_16971.tendsto_vrrwStepProb_frozen_core`.
- **Complete-graph mean-field limit**:
  `Papers.arxiv_2607_16971.completeGraph_frozen_stationary_proportional`,
  `Papers.arxiv_2607_16971.frozenWalk_invariant_of_weightSum_const`,
  `Papers.arxiv_2607_16971.tendsto_completeGraph_replicator_weight`,
  `Papers.arxiv_2607_16971.tendsto_completeGraph_replicator_field`.
- **Backbone recursion**: `Papers.arxiv_2607_16971.IsBackboneSolution`,
  `Papers.arxiv_2607_16971.backbone_neighborFinset_decomposition`,
  `Papers.arxiv_2607_16971.backbone_stationary_reduction`,
  `Papers.arxiv_2607_16971.neighbourCouplingRatio`,
  `Papers.arxiv_2607_16971.neighbourCouplingRatio_eq`.
- **Marginal exponent `a = 1 / 2` analysis**:
  `Papers.arxiv_2607_16971.geometric_backbone_equation_identity`,
  `Papers.arxiv_2607_16971.eq_half_of_geometric_isBackboneSolution`,
  `Papers.arxiv_2607_16971.geometric_isBackboneSolution_at_half`,
  `Papers.arxiv_2607_16971.lower_bound_of_isBackboneSolution_of_lt_half`,
  `Papers.arxiv_2607_16971.eventually_lower_bound_of_isBackboneSolution_of_lt_half`,
  `Papers.arxiv_2607_16971.not_tendsto_zero_of_isBackboneSolution_of_lt_half`,
  `Papers.arxiv_2607_16971.not_summable_of_isBackboneSolution_of_lt_half`,
  `Papers.arxiv_2607_16971.tendsto_ratio_zero_of_isBackboneSolution_of_half_lt`,
  `Papers.arxiv_2607_16971.benchmark_binaryTree_backbone`,
  `Papers.arxiv_2607_16971.benchmark_geometric_half`.

## Source correspondence

Corresponds to `arXiv:2607.16971v1` (`main.tex`), Section 1
(mean-field replicator limit) and Section 4 (`\label{sec:theory}`, Eqs. (4)–(9), and Remark 1):
- Frozen-environment stationary law `\label{eq:pi}` and conductances `\label{eq:cond}`:
  `frozenVertexWeight`, `frozenEdgeConductance`, `frozenWeightSum`, `frozenStationaryWeight`,
  `frozenWalkKernel`, `detailed_balance_frozenWalk`, `isReversible_frozenWalk`,
  `invariant_frozenWalk`, `frozenWalkKernel_eq_conductanceKernel`,
  `tendsto_vrrwStepProb_frozen_core`.
- Backbone three-term nonlinear recursion `\label{eq:recursion}` and neighbour-coupling ratio
  `\label{eq:Qd}`: `IsBackboneSolution`, `backbone_neighborFinset_decomposition`,
  `backbone_stationary_reduction`, `neighbourCouplingRatio`, `neighbourCouplingRatio_eq`.
- Geometric tail ansatz and marginal exponent `\label{eq:marginal}` (Remark 1):
  `geometric_backbone_equation_identity`, `eq_half_of_geometric_isBackboneSolution`,
  `geometric_isBackboneSolution_at_half`, `lower_bound_of_isBackboneSolution_of_lt_half`,
  `eventually_lower_bound_of_isBackboneSolution_of_lt_half`,
  `not_tendsto_zero_of_isBackboneSolution_of_lt_half`,
  `not_summable_of_isBackboneSolution_of_lt_half`,
  `tendsto_ratio_zero_of_isBackboneSolution_of_half_lt`.
- Complete-graph mean-field degeneration (Section 1 and Section 4):
  `completeGraph_frozen_stationary_proportional`, `frozenWalk_invariant_of_weightSum_const`,
  `tendsto_completeGraph_replicator_weight`, `tendsto_completeGraph_replicator_field`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory PaperLib ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2607_16971

/-! ### 1. Frozen-Environment Reversible Markov Chain and Electrical Network -/

section FrozenWalk

variable {V : Type*}

/-- Sublinear vertex-reinforcement weight `1 + β * n ^ a` after `n` visits. -/
noncomputable def frozenVertexWeight (β a : ℝ) (n : ℕ) : ℝ :=
  1 + β * (n : ℝ) ^ a

/-- Definitional expansion of `frozenVertexWeight`. -/
theorem frozenVertexWeight_def (β a : ℝ) (n : ℕ) :
    frozenVertexWeight β a n = 1 + β * (n : ℝ) ^ a := rfl

/-- At `n = 0` with nonzero exponent `a ≠ 0`, `frozenVertexWeight β a 0` equals `1`. -/
@[simp, grind =]
theorem frozenVertexWeight_zero (β : ℝ) {a : ℝ} (ha : a ≠ 0) :
    frozenVertexWeight β a 0 = 1 := by
  rw [frozenVertexWeight_def, Nat.cast_zero, Real.zero_rpow ha, mul_zero, add_zero]

/-- Strict positivity of `frozenVertexWeight β a n` whenever `0 ≤ β`. -/
theorem frozenVertexWeight_pos {β : ℝ} (hβ : 0 ≤ β) (a : ℝ) (n : ℕ) :
    0 < frozenVertexWeight β a n :=
  add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg hβ (Real.rpow_nonneg (Nat.cast_nonneg n) a))

/-- Edge conductance `c_{uv} = w_u * w_v` on adjacent vertices of `G` in a frozen environment. -/
noncomputable def frozenEdgeConductance (G : SimpleGraph V) (w : V → ℝ) (u v : V) : ℝ :=
  ProbabilityTheory.weightedEdgeConductance G w u v

/-- Definitional expansion of `frozenEdgeConductance`. -/
theorem frozenEdgeConductance_def (G : SimpleGraph V) (w : V → ℝ) (u v : V) :
    frozenEdgeConductance G w u v = ProbabilityTheory.weightedEdgeConductance G w u v := rfl

/-- On an edge `G.Adj u v`, `frozenEdgeConductance G w u v` equals `w u * w v`. -/
@[simp, grind =]
theorem frozenEdgeConductance_of_adj {G : SimpleGraph V} (w : V → ℝ) {u v : V}
    (h : G.Adj u v) :
    frozenEdgeConductance G w u v = w u * w v :=
  ProbabilityTheory.weightedEdgeConductance_of_adj w h

/-- On a non-edge `¬ G.Adj u v`, `frozenEdgeConductance G w u v` vanishes. -/
@[simp, grind =]
theorem frozenEdgeConductance_of_not_adj {G : SimpleGraph V} (w : V → ℝ) {u v : V}
    (h : ¬ G.Adj u v) :
    frozenEdgeConductance G w u v = 0 :=
  ProbabilityTheory.weightedEdgeConductance_of_not_adj w h

/-- Symmetry of `frozenEdgeConductance` in its vertex arguments. -/
theorem frozenEdgeConductance_symm (G : SimpleGraph V) (w : V → ℝ) (u v : V) :
    frozenEdgeConductance G w u v = frozenEdgeConductance G w v u :=
  ProbabilityTheory.weightedEdgeConductance_symm G w u v

/-- Local neighbor weight sum `W_v = ∑ u ∈ G.neighborFinset v, w u` in a frozen environment. -/
noncomputable def frozenWeightSum (G : SimpleGraph V) [G.LocallyFinite] (w : V → ℝ)
    (v : V) : ℝ :=
  ProbabilityTheory.neighborWeightSum G w v

/-- Definitional expansion of `frozenWeightSum`. -/
theorem frozenWeightSum_def (G : SimpleGraph V) [G.LocallyFinite] (w : V → ℝ) (v : V) :
    frozenWeightSum G w v = ProbabilityTheory.neighborWeightSum G w v := rfl

/-- Strict positivity of `frozenWeightSum G w v` when `w` is positive and `v` has a neighbor. -/
theorem frozenWeightSum_pos (G : SimpleGraph V) [G.LocallyFinite] {w : V → ℝ}
    (hw : ∀ u, 0 < w u) {v : V} (hv : (G.neighborFinset v).Nonempty) :
    0 < frozenWeightSum G w v :=
  ProbabilityTheory.neighborWeightSum_pos hw hv

/-- Unnormalized stationary weight `π_v = w_v * W_v` for the frozen-environment walk on `G`. -/
noncomputable def frozenStationaryWeight (G : SimpleGraph V) [G.LocallyFinite] (w : V → ℝ)
    (v : V) : ℝ :=
  ProbabilityTheory.weightedStationaryWeight G w v

/-- Definitional expansion of `frozenStationaryWeight`. -/
theorem frozenStationaryWeight_def (G : SimpleGraph V) [G.LocallyFinite] (w : V → ℝ) (v : V) :
    frozenStationaryWeight G w v = ProbabilityTheory.weightedStationaryWeight G w v := rfl

/-- `frozenStationaryWeight G w v` equals the sum of incident edge conductances `c_{vu}`. -/
theorem frozenStationaryWeight_eq_sum_conductance (G : SimpleGraph V) [G.LocallyFinite]
    (w : V → ℝ) (v : V) :
    frozenStationaryWeight G w v =
      ∑ u ∈ G.neighborFinset v, frozenEdgeConductance G w v u :=
  ProbabilityTheory.weightedStationaryWeight_eq_sum_conductance G w v

/-- Markov transition kernel for the random walk in a frozen environment with weights `w`. -/
noncomputable def frozenWalkKernel (G : SimpleGraph V) [G.LocallyFinite]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (hdeg : ∀ v, 0 < G.degree v) : Kernel V V :=
  ProbabilityTheory.weightedNeighborKernel G w hw hdeg

/-- Definitional expansion of `frozenWalkKernel`. -/
theorem frozenWalkKernel_def (G : SimpleGraph V) [G.LocallyFinite] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (w : V → ℝ) (hw : ∀ v, 0 < w v) (hdeg : ∀ v, 0 < G.degree v) :
    frozenWalkKernel G w hw hdeg = ProbabilityTheory.weightedNeighborKernel G w hw hdeg := rfl

/-- `frozenWalkKernel G w hw hdeg` is a Markov kernel. -/
instance instIsMarkovKernelFrozenWalkKernel (G : SimpleGraph V) [G.LocallyFinite]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (hdeg : ∀ v, 0 < G.degree v) :
    IsMarkovKernel (frozenWalkKernel G w hw hdeg) :=
  ProbabilityTheory.instIsMarkovKernelWeightedNeighborKernel G w hw hdeg

/-- Singleton transition probability of `frozenWalkKernel` along an edge `G.Adj v u`. -/
@[simp, grind =]
theorem frozenWalkKernel_apply_singleton_of_adj {G : SimpleGraph V} [G.LocallyFinite]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (hdeg : ∀ v, 0 < G.degree v) {v u : V} (h : G.Adj v u) :
    frozenWalkKernel G w hw hdeg v {u} = ENNReal.ofReal (w u / frozenWeightSum G w v) :=
  ProbabilityTheory.weightedNeighborKernel_apply_singleton_of_adj w hw hdeg h

/-- Real-valued singleton transition probability of `frozenWalkKernel` along an edge `G.Adj v u`. -/
theorem frozenWalkKernel_real_singleton_of_adj {G : SimpleGraph V} [G.LocallyFinite]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (hdeg : ∀ v, 0 < G.degree v) {v u : V} (h : G.Adj v u) :
    (frozenWalkKernel G w hw hdeg v).real {u} = w u / frozenWeightSum G w v :=
  ProbabilityTheory.weightedNeighborKernel_real_singleton_of_adj w hw hdeg h

/-- Real-valued detailed balance `π_u * P(u, v) = π_v * P(v, u)` for `frozenWalkKernel`. -/
theorem detailed_balance_frozenWalk_real (G : SimpleGraph V) [G.LocallyFinite]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (hdeg : ∀ v, 0 < G.degree v) (u v : V) :
    frozenStationaryWeight G w u * (frozenWalkKernel G w hw hdeg u).real {v} =
      frozenStationaryWeight G w v * (frozenWalkKernel G w hw hdeg v).real {u} :=
  ProbabilityTheory.detailed_balance_weightedNeighborKernel_real G w hw hdeg u v

/-- `ℝ≥0∞`-valued detailed balance for `frozenWalkKernel` and `frozenStationaryWeight`. -/
theorem detailed_balance_frozenWalk (G : SimpleGraph V) [G.LocallyFinite]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (hdeg : ∀ v, 0 < G.degree v) (u v : V) :
    ENNReal.ofReal (frozenStationaryWeight G w u) * frozenWalkKernel G w hw hdeg u {v} =
      ENNReal.ofReal (frozenStationaryWeight G w v) * frozenWalkKernel G w hw hdeg v {u} :=
  ProbabilityTheory.detailed_balance_weightedNeighborKernel G w hw hdeg u v

/-- `frozenWalkKernel` is reversible with respect to `weightedStationaryMeasure G w`. -/
theorem isReversible_frozenWalk (G : SimpleGraph V) [G.LocallyFinite] [Countable V]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (hdeg : ∀ v, 0 < G.degree v) :
    (frozenWalkKernel G w hw hdeg).IsReversible
      (ProbabilityTheory.weightedStationaryMeasure G w) :=
  ProbabilityTheory.isReversible_weightedNeighborKernel G w hw hdeg

/-- `weightedStationaryMeasure G w` is an invariant measure for `frozenWalkKernel`. -/
theorem invariant_frozenWalk (G : SimpleGraph V) [G.LocallyFinite] [Countable V]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (hdeg : ∀ v, 0 < G.degree v) :
    (frozenWalkKernel G w hw hdeg).Invariant
      (ProbabilityTheory.weightedStationaryMeasure G w) :=
  ProbabilityTheory.invariant_weightedNeighborKernel G w hw hdeg

/-- On a finite graph, `frozenWalkKernel` coincides with the electrical-network
`conductanceKernel` for edge conductances `c_{uv} = w_u * w_v`. -/
theorem frozenWalkKernel_eq_conductanceKernel [Fintype V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (G : SimpleGraph V) [G.LocallyFinite] (w : V → ℝ)
    (hw : ∀ v, 0 < w v) (hdeg : ∀ v, 0 < G.degree v) :
    frozenWalkKernel G w hw hdeg =
      ProbabilityTheory.conductanceKernel
        (ProbabilityTheory.weightedNNRealConductance G w hw) :=
  ProbabilityTheory.weightedNeighborKernel_eq_conductanceKernel G w hw hdeg

private lemma tendsto_sum_of_forall {ι α : Type*} (s : Finset ι) (f : ι → α → ℝ)
    (l : ι → ℝ) (F : Filter α) (hf : ∀ j ∈ s, Filter.Tendsto (f j) F (nhds (l j))) :
    Filter.Tendsto (fun x ↦ ∑ j ∈ s, f j x) F (nhds (∑ j ∈ s, l j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s' ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s')).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_frozenWeight_ratio_finset {ι : Type*} (s : Finset ι) {β a : ℝ}
    (hβ : 0 < β) (ha : 0 < a) (n : ℕ → ι → ℕ) (μ : ι → ℝ)
    (hμ_pos : ∀ j ∈ s, 0 < μ j)
    (hμ_lim : ∀ j ∈ s,
      Filter.Tendsto (fun t : ℕ ↦ (n t j : ℝ) / (t : ℝ)) Filter.atTop (nhds (μ j)))
    {i : ι} (hi : i ∈ s) :
    Filter.Tendsto
      (fun t : ℕ ↦ (1 + β * (n t i : ℝ) ^ a) / ∑ j ∈ s, (1 + β * (n t j : ℝ) ^ a))
      Filter.atTop
      (nhds ((μ i) ^ a / ∑ j ∈ s, (μ j) ^ a)) := by
  have hscale_top : Filter.Tendsto (fun t : ℕ ↦ β * (t : ℝ) ^ a) Filter.atTop Filter.atTop :=
    Filter.Tendsto.const_mul_atTop hβ
      ((tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop)
  have hinv_zero : Filter.Tendsto (fun t : ℕ ↦ (β * (t : ℝ) ^ a)⁻¹) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp hscale_top
  have hterm : ∀ j ∈ s,
      Filter.Tendsto (fun t : ℕ ↦ (1 + β * (n t j : ℝ) ^ a) / (β * (t : ℝ) ^ a))
        Filter.atTop (nhds ((μ j) ^ a)) := by
    intro j hj
    have hrpow : Filter.Tendsto (fun t : ℕ ↦ ((n t j : ℝ) / (t : ℝ)) ^ a)
        Filter.atTop (nhds ((μ j) ^ a)) :=
      (hμ_lim j hj).rpow_const (Or.inl (hμ_pos j hj).ne')
    have hadd : Filter.Tendsto (fun t : ℕ ↦ (β * (t : ℝ) ^ a)⁻¹ + ((n t j : ℝ) / (t : ℝ)) ^ a)
        Filter.atTop (nhds (0 + (μ j) ^ a)) :=
      hinv_zero.add hrpow
    rw [zero_add] at hadd
    refine hadd.congr' (Filter.eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
    have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
    have hta_pos : (0 : ℝ) < (t : ℝ) ^ a := Real.rpow_pos_of_pos ht_pos a
    rw [Real.div_rpow (Nat.cast_nonneg _) ht_pos.le]
    field_simp [hβ.ne', hta_pos.ne']
  have hden : Filter.Tendsto
      (fun t : ℕ ↦ (∑ j ∈ s, (1 + β * (n t j : ℝ) ^ a)) / (β * (t : ℝ) ^ a))
      Filter.atTop (nhds (∑ j ∈ s, (μ j) ^ a)) := by
    simpa [Finset.sum_div] using
      tendsto_sum_of_forall s (fun j t ↦ (1 + β * (n t j : ℝ) ^ a) / (β * (t : ℝ) ^ a))
        (fun j ↦ (μ j) ^ a) Filter.atTop hterm
  have hden_pos : 0 < ∑ j ∈ s, (μ j) ^ a :=
    Finset.sum_pos (fun j hj ↦ Real.rpow_pos_of_pos (hμ_pos j hj) a) ⟨i, hi⟩
  refine ((hterm i hi).div hden hden_pos.ne').congr'
    (Filter.eventually_atTop.mpr ⟨1, fun t ht ↦ ?_⟩)
  have ht_pos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast ht
  have hscale_ne : β * (t : ℝ) ^ a ≠ 0 :=
    mul_ne_zero hβ.ne' (Real.rpow_pos_of_pos ht_pos a).ne'
  rw [Pi.div_apply, div_div_div_cancel_right₀ hscale_ne]

/-- On a core where empirical occupation fractions `(n t u : ℝ) / t` converge to positive limits
`μ u > 0` across all neighbors of `v`, the VRRW transition weights `(1 + β * n_u(t)^a) / W_v(t)`
converge to the frozen-environment step probabilities `μ u ^ a / ∑ u', μ u' ^ a`. -/
theorem tendsto_vrrwStepProb_frozen_core {V : Type*} (G : SimpleGraph V) [G.LocallyFinite]
    (v : V) {β a : ℝ} (hβ : 0 < β) (ha : 0 < a) (n : ℕ → V → ℕ) (μ : V → ℝ)
    (hμ_pos : ∀ u ∈ G.neighborFinset v, 0 < μ u)
    (hμ_tendsto : ∀ u ∈ G.neighborFinset v,
      Filter.Tendsto (fun t : ℕ ↦ (n t u : ℝ) / (t : ℝ)) Filter.atTop (nhds (μ u)))
    {u : V} (hu : u ∈ G.neighborFinset v) :
    Filter.Tendsto
      (fun t : ℕ ↦
        (1 + β * (n t u : ℝ) ^ a) / ∑ u' ∈ G.neighborFinset v, (1 + β * (n t u' : ℝ) ^ a))
      Filter.atTop
      (nhds ((μ u) ^ a / ∑ u' ∈ G.neighborFinset v, (μ u') ^ a)) :=
  tendsto_frozenWeight_ratio_finset (G.neighborFinset v) hβ ha n μ hμ_pos hμ_tendsto hu

/-! ### 2. Complete-Graph Mean-Field Degeneration -/

/-- On the looped complete graph (`ProbabilityTheory.completeLoopKernel`), the transition law
`completeLoopKernel w hw v {u}` is independent of the starting vertex `v`, and the unnormalized
vertex-weight measure `Measure.sum (fun u ↦ ENNReal.ofReal (w u) • Measure.dirac u)` is
invariant (the neighbor weight sum `W_v` collapses to a constant). -/
theorem completeGraph_frozen_stationary_proportional {V : Type*} [Fintype V] [Nonempty V]
    [MeasurableSpace V] [DiscreteMeasurableSpace V] (w : V → ℝ) (hw : ∀ v, 0 < w v) :
    (∀ v₁ v₂ u : V,
      ProbabilityTheory.completeLoopKernel w hw v₁ {u} =
        ProbabilityTheory.completeLoopKernel w hw v₂ {u}) ∧
      (ProbabilityTheory.completeLoopKernel w hw).Invariant
        (Measure.sum fun u : V ↦ ENNReal.ofReal (w u) • Measure.dirac u) :=
  ⟨fun v₁ v₂ u ↦ by rw [ProbabilityTheory.completeLoopKernel_apply_eq w hw v₁ v₂],
    ProbabilityTheory.invariant_completeLoopKernel w hw⟩

/-- Whenever `frozenWeightSum G w` takes a constant value `W` across all vertices,
`frozenStationaryWeight G w v = W * w v` is proportional to `w v` and the unnormalized vertex-weight
measure `Measure.sum (fun v ↦ ENNReal.ofReal (w v) • Measure.dirac v)` is invariant under
`frozenWalkKernel`. -/
theorem frozenWalk_invariant_of_weightSum_const {V : Type*} (G : SimpleGraph V)
    [G.LocallyFinite] [Nonempty V] [Countable V] [MeasurableSpace V]
    [DiscreteMeasurableSpace V] (w : V → ℝ) (hw : ∀ v, 0 < w v)
    (hdeg : ∀ v, 0 < G.degree v) {W : ℝ} (hconst : ∀ v, frozenWeightSum G w v = W) :
    (∀ v, frozenStationaryWeight G w v = W * w v) ∧
      (frozenWalkKernel G w hw hdeg).Invariant
        (Measure.sum fun v : V ↦ ENNReal.ofReal (w v) • Measure.dirac v) := by
  refine ⟨fun v ↦ ?_,
    ProbabilityTheory.invariant_measure_of_neighborWeightSum_const G w hw hdeg hconst⟩
  rw [frozenStationaryWeight_def, ProbabilityTheory.weightedStationaryWeight_def,
    ← frozenWeightSum_def, hconst v, mul_comm]

/-- On the complete graph over `Fin N`, when empirical visit fractions `(n t i : ℝ) / t` converge
to positive limits `x i > 0`, the reinforcement parameter `β > 0` scales out of the limiting
transition weights `x i ^ a / ∑ j, x j ^ a`. -/
theorem tendsto_completeGraph_replicator_weight {N : ℕ} {β a : ℝ} (hβ : 0 < β) (ha : 0 < a)
    (n : ℕ → Fin N → ℕ) (x : Fin N → ℝ) (hx_pos : ∀ i : Fin N, 0 < x i)
    (hx_tendsto : ∀ i : Fin N,
      Filter.Tendsto (fun t : ℕ ↦ (n t i : ℝ) / (t : ℝ)) Filter.atTop (nhds (x i)))
    (i : Fin N) :
    Filter.Tendsto
      (fun t : ℕ ↦
        (1 + β * (n t i : ℝ) ^ a) / ∑ j : Fin N, (1 + β * (n t j : ℝ) ^ a))
      Filter.atTop
      (nhds (x i ^ a / ∑ j : Fin N, x j ^ a)) :=
  tendsto_frozenWeight_ratio_finset Finset.univ hβ ha n x
    (fun j _ ↦ hx_pos j) (fun j _ ↦ hx_tendsto j) (Finset.mem_univ i)

/-- On the complete graph over `Fin N`, the empirical drift converges to the `β`-independent
replicator vector field `x i ^ a / ∑ j, x j ^ a - x i`. -/
theorem tendsto_completeGraph_replicator_field {N : ℕ} {β a : ℝ} (hβ : 0 < β) (ha : 0 < a)
    (n : ℕ → Fin N → ℕ) (x : Fin N → ℝ) (hx_pos : ∀ i : Fin N, 0 < x i)
    (hx_tendsto : ∀ i : Fin N,
      Filter.Tendsto (fun t : ℕ ↦ (n t i : ℝ) / (t : ℝ)) Filter.atTop (nhds (x i)))
    (i : Fin N) :
    Filter.Tendsto
      (fun t : ℕ ↦
        (1 + β * (n t i : ℝ) ^ a) / ∑ j : Fin N, (1 + β * (n t j : ℝ) ^ a) -
          (n t i : ℝ) / (t : ℝ))
      Filter.atTop
      (nhds (x i ^ a / ∑ j : Fin N, x j ^ a - x i)) :=
  (tendsto_completeGraph_replicator_weight hβ ha n x hx_pos hx_tendsto i).sub (hx_tendsto i)

end FrozenWalk

/-! ### 3. Backbone Three-Term Nonlinear Recursion and Neighbour-Coupling Ratio -/

section BackboneRecursion

/-- Three-term nonlinear recursion satisfied by the backbone occupation profile `μ : ℕ → ℝ`
with reinforcement exponent `a` and normalization constant `C`:
`μ d = C * (μ d) ^ a * ((μ (d - 1)) ^ a + (μ (d + 1)) ^ a)` for all `1 ≤ d`. -/
def IsBackboneSolution (μ : ℕ → ℝ) (a C : ℝ) : Prop :=
  ∀ d : ℕ, 1 ≤ d → μ d = C * (μ d) ^ a * ((μ (d - 1)) ^ a + (μ (d + 1)) ^ a)

/-- Definitional expansion of `IsBackboneSolution`. -/
theorem isBackboneSolution_def (μ : ℕ → ℝ) (a C : ℝ) :
    IsBackboneSolution μ a C ↔
      ∀ d : ℕ, 1 ≤ d → μ d = C * (μ d) ^ a * ((μ (d - 1)) ^ a + (μ (d + 1)) ^ a) :=
  Iff.rfl

/-- Logical characterization of `IsBackboneSolution`. -/
@[simp, grind =]
theorem isBackboneSolution_iff (μ : ℕ → ℝ) (a C : ℝ) :
    IsBackboneSolution μ a C ↔
      ∀ d : ℕ, 1 ≤ d → μ d = C * (μ d) ^ a * ((μ (d - 1)) ^ a + (μ (d + 1)) ^ a) :=
  Iff.rfl

/-- Along any geodesic downray `r` from the root in `SimpleGraph.homogeneousTree b` (`1 ≤ b`),
at any depth `1 ≤ d`, the neighbor finset `(SimpleGraph.homogeneousTree b).neighborFinset (r d)`
decomposes disjointly into `{r (d - 1), r (d + 1)}` and the `b - 1` off-backbone children of
`r d`. -/
theorem backbone_neighborFinset_decomposition {b : ℕ} (hb : 1 ≤ b)
    (r : ℕ → SimpleGraph.SphericallySymmetricVertex (fun _ : ℕ ↦ b))
    (hr : (SimpleGraph.isTree_homogeneousTree b).IsDownray (.root _) r)
    {d : ℕ} (hd : 1 ≤ d) :
    let off := ((SimpleGraph.isTree_homogeneousTree b).childrenFinset
      (.root _) (r d)).erase (r (d + 1))
    (SimpleGraph.homogeneousTree b).neighborFinset (r d) =
        ({r (d - 1), r (d + 1)} : Finset _) ∪ off ∧
      Disjoint ({r (d - 1), r (d + 1)} : Finset _) off ∧
      r (d - 1) ≠ r (d + 1) ∧
      off.card = b - 1 := by
  classical
  have hb_pos : 0 < b := hb
  let hT := SimpleGraph.isTree_homogeneousTree b
  let o := SimpleGraph.SphericallySymmetricVertex.root (fun _ : ℕ ↦ b)
  change (SimpleGraph.homogeneousTree b).neighborFinset (r d) =
      ({r (d - 1), r (d + 1)} : Finset _) ∪
        ((hT.childrenFinset o (r d)).erase (r (d + 1))) ∧
    Disjoint ({r (d - 1), r (d + 1)} : Finset _)
      ((hT.childrenFinset o (r d)).erase (r (d + 1))) ∧
    r (d - 1) ≠ r (d + 1) ∧
    ((hT.childrenFinset o (r d)).erase (r (d + 1))).card = b - 1
  rw [SimpleGraph.IsTree.isDownray_def, SimpleGraph.IsTree.isDownrayFrom_def] at hr
  have hk_succ : d - 1 + 1 = d := Nat.sub_add_cancel hd
  have hchild_up : hT.IsChild o (r (d - 1)) (r d) := hk_succ ▸ hr.2 (d - 1)
  have hchild_down : hT.IsChild o (r d) (r (d + 1)) := hr.2 d
  have hrd_ne : r d ≠ o := hchild_up.ne_root
  have hpar : hT.treeParent o (r d) = r (d - 1) :=
    hT.isAncestor_treeParent_of_isChild hchild_up
  have hdown_mem : r (d + 1) ∈ hT.childrenFinset o (r d) :=
    (hT.mem_childrenFinset_iff).mpr hchild_down
  have hup_not_mem : r (d - 1) ∉ hT.childrenFinset o (r d) := by
    intro hmem
    have hc : hT.IsChild o (r d) (r (d - 1)) := (hT.mem_childrenFinset_iff).mp hmem
    have h1 : (SimpleGraph.homogeneousTree b).dist o (r (d - 1)) =
        (SimpleGraph.homogeneousTree b).dist o (r d) + 1 := hc.vertexLength_eq
    have h2 : (SimpleGraph.homogeneousTree b).dist o (r d) =
        (SimpleGraph.homogeneousTree b).dist o (r (d - 1)) + 1 := hchild_up.vertexLength_eq
    omega
  have hne_up_down : r (d - 1) ≠ r (d + 1) := fun h ↦ hup_not_mem (h ▸ hdown_mem)
  let off := (hT.childrenFinset o (r d)).erase (r (d + 1))
  have hchildren_eq : insert (r (d + 1)) off = hT.childrenFinset o (r d) :=
    Finset.insert_erase hdown_mem
  have hnbr_eq : (SimpleGraph.homogeneousTree b).neighborFinset (r d) =
      ({r (d - 1), r (d + 1)} : Finset _) ∪ off := by
    have h1 : insert (r (d - 1)) (hT.childrenFinset o (r d)) =
        (SimpleGraph.homogeneousTree b).neighborFinset (r d) := by
      rw [← hpar]
      ext v
      rw [Finset.mem_insert, SimpleGraph.IsTree.mem_childrenFinset_iff,
        SimpleGraph.mem_neighborFinset, hT.adj_iff_isChild_or_isChild (o := o),
        ← hT.treeParent_eq_iff hrd_ne, eq_comm (a := v), or_comm]
    rw [← h1, ← hchildren_eq]
    ext v
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]
    tauto
  have hdisj : Disjoint ({r (d - 1), r (d + 1)} : Finset _) off := by
    rw [Finset.disjoint_left]
    intro v hv hoff
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hup_not_mem (Finset.erase_subset _ _ hoff)
    · exact Finset.notMem_erase _ _ hoff
  have hcard : off.card = b - 1 := by
    rw [Finset.card_erase_of_mem hdown_mem, SimpleGraph.card_childrenFinset_homogeneousTree]
  exact ⟨hnbr_eq, hdisj, hne_up_down, hcard⟩

/-- Whenever vertex weights `w` vanish on all `b - 1` off-backbone children of `r d` (`1 ≤ d`)
along a geodesic downray `r` in `SimpleGraph.homogeneousTree b`, the stationary weight
`weightedStationaryWeight (SimpleGraph.homogeneousTree b) w (r d)` reduces to
`w (r d) * (w (r (d - 1)) + w (r (d + 1)))`, independent of the branching number `b`. -/
theorem backbone_stationary_reduction {b : ℕ} (hb : 1 ≤ b)
    (r : ℕ → SimpleGraph.SphericallySymmetricVertex (fun _ : ℕ ↦ b))
    (hr : (SimpleGraph.isTree_homogeneousTree b).IsDownray (.root _) r)
    {d : ℕ} (hd : 1 ≤ d)
    (w : SimpleGraph.SphericallySymmetricVertex (fun _ : ℕ ↦ b) → ℝ)
    (hoff : ∀ u ∈ ((SimpleGraph.isTree_homogeneousTree b).childrenFinset
      (.root _) (r d)).erase (r (d + 1)), w u = 0) :
    ProbabilityTheory.weightedStationaryWeight (SimpleGraph.homogeneousTree b) w (r d) =
      w (r d) * (w (r (d - 1)) + w (r (d + 1))) := by
  classical
  obtain ⟨hnbr_eq, hdisj, hne, _⟩ := backbone_neighborFinset_decomposition hb r hr hd
  rw [ProbabilityTheory.weightedStationaryWeight_def,
    ProbabilityTheory.neighborWeightSum_def, hnbr_eq, Finset.sum_union hdisj,
    Finset.sum_pair hne, Finset.sum_eq_zero hoff, add_zero]

/-- If vertex occupations `μ` vanish on off-backbone children along a downray `r` and satisfy
`μ (r d) = C * weightedStationaryWeight (SimpleGraph.homogeneousTree b) (fun v ↦ (μ v) ^ a) (r d)`
for all `1 ≤ d` with `a ≠ 0`, then `d ↦ μ (r d)` solves `IsBackboneSolution`. -/
theorem isBackboneSolution_of_stationary_backbone {b : ℕ} (hb : 1 ≤ b)
    (r : ℕ → SimpleGraph.SphericallySymmetricVertex (fun _ : ℕ ↦ b))
    (hr : (SimpleGraph.isTree_homogeneousTree b).IsDownray (.root _) r)
    {a C : ℝ} (ha : a ≠ 0)
    (μ : SimpleGraph.SphericallySymmetricVertex (fun _ : ℕ ↦ b) → ℝ)
    (hoff : ∀ d : ℕ, 1 ≤ d →
      ∀ u ∈ ((SimpleGraph.isTree_homogeneousTree b).childrenFinset
        (.root _) (r d)).erase (r (d + 1)), μ u = 0)
    (hstat : ∀ d : ℕ, 1 ≤ d →
      μ (r d) = C * ProbabilityTheory.weightedStationaryWeight
        (SimpleGraph.homogeneousTree b) (fun v ↦ (μ v) ^ a) (r d)) :
    IsBackboneSolution (fun d ↦ μ (r d)) a C := by
  intro d hd
  dsimp only
  have hoff_pow : ∀ u ∈ ((SimpleGraph.isTree_homogeneousTree b).childrenFinset
      (.root _) (r d)).erase (r (d + 1)), (μ u) ^ a = 0 := fun u hu ↦ by
    rw [hoff d hd u hu, Real.zero_rpow ha]
  nth_rw 1 [hstat d hd]
  rw [backbone_stationary_reduction hb r hr hd (fun v ↦ (μ v) ^ a) hoff_pow, mul_assoc]

/-- Neighbour-coupling ratio `Q(d) = μ(d) ^ (1 - a) / (μ(d - 1) ^ a + μ(d + 1) ^ a)` testing
the backbone coupling directly across depths `d`. -/
noncomputable def neighbourCouplingRatio (μ : ℕ → ℝ) (a : ℝ) (d : ℕ) : ℝ :=
  (μ d) ^ (1 - a) / ((μ (d - 1)) ^ a + (μ (d + 1)) ^ a)

/-- Definitional expansion of `neighbourCouplingRatio`. -/
theorem neighbourCouplingRatio_def (μ : ℕ → ℝ) (a : ℝ) (d : ℕ) :
    neighbourCouplingRatio μ a d =
      (μ d) ^ (1 - a) / ((μ (d - 1)) ^ a + (μ (d + 1)) ^ a) := rfl

/-- Along any positive solution `μ` of `IsBackboneSolution μ a C`, the neighbour-coupling ratio
`neighbourCouplingRatio μ a d` is identically equal to `C` for all `1 ≤ d`. -/
theorem neighbourCouplingRatio_eq {μ : ℕ → ℝ} {a C : ℝ} (hsol : IsBackboneSolution μ a C)
    (hμ : ∀ d, 0 < μ d) {d : ℕ} (hd : 1 ≤ d) :
    neighbourCouplingRatio μ a d = C := by
  rw [neighbourCouplingRatio_def]
  have hrec := hsol d hd
  have hda_ne : (μ d) ^ a ≠ 0 := (Real.rpow_pos_of_pos (hμ d) a).ne'
  have hsum_pos : 0 < (μ (d - 1)) ^ a + (μ (d + 1)) ^ a :=
    add_pos (Real.rpow_pos_of_pos (hμ (d - 1)) a) (Real.rpow_pos_of_pos (hμ (d + 1)) a)
  have hsub : (μ d) ^ (1 - a) = μ d / (μ d) ^ a := by
    rw [Real.rpow_sub (hμ d) 1 a, Real.rpow_one]
  rw [hsub]
  nth_rw 1 [hrec]
  field_simp [hda_ne, hsum_pos.ne']

/-- Along any positive solution `μ` of `IsBackboneSolution μ a C`, the neighbour-coupling ratio
`neighbourCouplingRatio μ a d` is constant across all depths `1 ≤ d`. -/
theorem neighbourCouplingRatio_const {μ : ℕ → ℝ} {a C : ℝ} (hsol : IsBackboneSolution μ a C)
    (hμ : ∀ d, 0 < μ d) {d₁ d₂ : ℕ} (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) :
    neighbourCouplingRatio μ a d₁ = neighbourCouplingRatio μ a d₂ := by
  rw [neighbourCouplingRatio_eq hsol hμ hd₁, neighbourCouplingRatio_eq hsol hμ hd₂]

end BackboneRecursion

/-! ### 4. Marginal Exponent `a = 1 / 2` Classification -/

section MarginalExponent

/-- Exact algebraic identities obtained by substituting a geometric profile `μ d = A * Λ ^ d`
(`A > 0`, `Λ > 0`, `1 ≤ d`) into the backbone recursion. -/
theorem geometric_backbone_equation_identity {A Λ : ℝ} (hA : 0 < A) (hΛ : 0 < Λ)
    (a C : ℝ) {d : ℕ} (hd : 1 ≤ d) :
    (A * Λ ^ d) ^ (1 - a) = A ^ (1 - a) * Λ ^ ((1 - a) * (d : ℝ)) ∧
      C * (A * Λ ^ d) ^ a * ((A * Λ ^ (d - 1)) ^ a + (A * Λ ^ (d + 1)) ^ a) =
        C * A ^ (2 * a) * (Λ ^ (-a) + Λ ^ a) * Λ ^ ((2 * a) * (d : ℝ)) := by
  have hL : (A * Λ ^ d) ^ (1 - a) = A ^ (1 - a) * Λ ^ ((1 - a) * (d : ℝ)) := by
    rw [Real.mul_rpow hA.le (pow_nonneg hΛ.le d), ← Real.rpow_natCast Λ d,
      ← Real.rpow_mul hΛ.le (d : ℝ) (1 - a), mul_comm (d : ℝ) (1 - a)]
  have hR : C * (A * Λ ^ d) ^ a * ((A * Λ ^ (d - 1)) ^ a + (A * Λ ^ (d + 1)) ^ a) =
      C * A ^ (2 * a) * (Λ ^ (-a) + Λ ^ a) * Λ ^ ((2 * a) * (d : ℝ)) := by
    have hd_pow : (A * Λ ^ d) ^ a = A ^ a * Λ ^ (a * (d : ℝ)) := by
      rw [Real.mul_rpow hA.le (pow_nonneg hΛ.le d), ← Real.rpow_natCast Λ d,
        ← Real.rpow_mul hΛ.le (d : ℝ) a, mul_comm (d : ℝ) a]
    have hpred_pow : (A * Λ ^ (d - 1)) ^ a = A ^ a * (Λ ^ (a * (d : ℝ)) * Λ ^ (-a)) := by
      rw [Real.mul_rpow hA.le (pow_nonneg hΛ.le (d - 1)), ← Real.rpow_natCast Λ (d - 1),
        Nat.cast_sub hd, Nat.cast_one, ← Real.rpow_mul hΛ.le ((d : ℝ) - 1) a]
      have hexp : ((d : ℝ) - 1) * a = a * (d : ℝ) + -a := by ring
      rw [hexp, Real.rpow_add hΛ]
    have hsucc_pow : (A * Λ ^ (d + 1)) ^ a = A ^ a * (Λ ^ (a * (d : ℝ)) * Λ ^ a) := by
      rw [Real.mul_rpow hA.le (pow_nonneg hΛ.le (d + 1)), ← Real.rpow_natCast Λ (d + 1),
        Nat.cast_add, Nat.cast_one, ← Real.rpow_mul hΛ.le ((d : ℝ) + 1) a]
      have hexp : ((d : ℝ) + 1) * a = a * (d : ℝ) + a := by ring
      rw [hexp, Real.rpow_add hΛ]
    have hA2 : A ^ a * A ^ a = A ^ (2 * a) := by
      rw [← Real.rpow_add hA, two_mul]
    have hΛ2 : Λ ^ (a * (d : ℝ)) * Λ ^ (a * (d : ℝ)) = Λ ^ ((2 * a) * (d : ℝ)) := by
      rw [← Real.rpow_add hΛ]
      congr 1
      ring
    rw [hd_pow, hpred_pow, hsucc_pow]
    calc
      C * (A ^ a * Λ ^ (a * (d : ℝ))) *
          (A ^ a * (Λ ^ (a * (d : ℝ)) * Λ ^ (-a)) + A ^ a * (Λ ^ (a * (d : ℝ)) * Λ ^ a))
        = C * (A ^ a * A ^ a) * (Λ ^ (-a) + Λ ^ a) *
            (Λ ^ (a * (d : ℝ)) * Λ ^ (a * (d : ℝ))) := by ring
      _ = C * A ^ (2 * a) * (Λ ^ (-a) + Λ ^ a) * Λ ^ ((2 * a) * (d : ℝ)) := by
        rw [hA2, hΛ2]
  exact ⟨hL, hR⟩

/-- If a non-constant geometric profile `d ↦ A * Λ ^ d` (`A > 0`, `0 < Λ`, `Λ ≠ 1`, `0 < C`)
satisfies the backbone equation even at the two depths `d = 1` and `d = 2`, then necessarily
`a = 1 / 2` and `1 = C * (Λ ^ (-(1 / 2 : ℝ)) + Λ ^ (1 / 2 : ℝ))`. -/
theorem eq_half_of_geometric_backbone_two_points {A Λ a C : ℝ} (hA : 0 < A) (hΛ : 0 < Λ)
    (hΛ_ne : Λ ≠ 1) (hC : 0 < C)
    (h1 : A * Λ ^ 1 = C * (A * Λ ^ 1) ^ a * ((A * Λ ^ (1 - 1)) ^ a + (A * Λ ^ (1 + 1)) ^ a))
    (h2 : A * Λ ^ 2 = C * (A * Λ ^ 2) ^ a * ((A * Λ ^ (2 - 1)) ^ a + (A * Λ ^ (2 + 1)) ^ a)) :
    a = 1 / 2 ∧ 1 = C * (Λ ^ (-(1 / 2 : ℝ)) + Λ ^ (1 / 2 : ℝ)) := by
  have id1 := (geometric_backbone_equation_identity hA hΛ a C (d := 1) le_rfl).2
  have id2 := (geometric_backbone_equation_identity hA hΛ a C (d := 2) (by decide)).2
  rw [id1] at h1
  rw [id2] at h2
  let K : ℝ := C * A ^ (2 * a) * (Λ ^ (-a) + Λ ^ a)
  have hK_pos : 0 < K :=
    mul_pos (mul_pos hC (Real.rpow_pos_of_pos hA (2 * a)))
      (add_pos (Real.rpow_pos_of_pos hΛ (-a)) (Real.rpow_pos_of_pos hΛ a))
  have h1' : A * Λ = K * Λ ^ (2 * a) := by
    simpa [K] using h1
  have h2' : A * Λ ^ 2 = K * Λ ^ (4 * a) := by
    have hexp2 : (2 * a) * ((2 : ℕ) : ℝ) = 4 * a := by norm_num; ring
    rw [hexp2] at h2
    exact h2
  have hpow_eq : Λ ^ (2 * a + 1) = Λ ^ (2 * a + 2 * a) := by
    have hmul : K * Λ ^ (2 * a + 1) = K * Λ ^ (2 * a + 2 * a) := by
      calc
        K * Λ ^ (2 * a + 1) = K * (Λ ^ (2 * a) * Λ ^ (1 : ℝ)) := by
          rw [Real.rpow_add hΛ]
        _ = (K * Λ ^ (2 * a)) * Λ := by rw [Real.rpow_one, (mul_assoc K _ Λ).symm]
        _ = (A * Λ) * Λ := by rw [← h1']
        _ = A * Λ ^ 2 := by ring
        _ = K * Λ ^ (4 * a) := h2'
        _ = K * Λ ^ (2 * a + 2 * a) := by congr 2; ring
    exact mul_left_cancel₀ hK_pos.ne' hmul
  have h1_eq_2a : Λ ^ (1 : ℝ) = Λ ^ (2 * a) := by
    have h2a_ne : Λ ^ (2 * a) ≠ 0 := (Real.rpow_pos_of_pos hΛ (2 * a)).ne'
    rw [Real.rpow_add hΛ, Real.rpow_add hΛ] at hpow_eq
    exact mul_left_cancel₀ h2a_ne hpow_eq
  have ha_eq : a = 1 / 2 := by
    have hexp : (1 : ℝ) = 2 * a := (Real.rpow_right_inj hΛ hΛ_ne).mp h1_eq_2a
    linarith
  refine ⟨ha_eq, ?_⟩
  subst ha_eq
  have h2half : (2 * (1 / 2 : ℝ)) = 1 := by norm_num
  have h1'' : A * Λ = C * A ^ (2 * (1 / 2 : ℝ)) *
      (Λ ^ (-(1 / 2 : ℝ)) + Λ ^ (1 / 2 : ℝ)) * Λ ^ (2 * (1 / 2 : ℝ)) := h1'
  rw [h2half, Real.rpow_one, Real.rpow_one] at h1''
  have hAL_ne : A * Λ ≠ 0 := mul_ne_zero hA.ne' hΛ.ne'
  have hmul1 : (A * Λ) * 1 = (A * Λ) * (C * (Λ ^ (-(1 / 2 : ℝ)) + Λ ^ (1 / 2 : ℝ))) := by
    calc
      (A * Λ) * 1 = A * Λ := mul_one _
      _ = C * A * (Λ ^ (-(1 / 2 : ℝ)) + Λ ^ (1 / 2 : ℝ)) * Λ := h1''
      _ = (A * Λ) * (C * (Λ ^ (-(1 / 2 : ℝ)) + Λ ^ (1 / 2 : ℝ))) := by ring
  exact mul_left_cancel₀ hAL_ne hmul1

/-- Any non-constant geometric solution `IsBackboneSolution (fun d ↦ A * Λ ^ d) a C` (`A > 0`,
`0 < Λ`, `Λ ≠ 1`, `0 < C`) forces the marginal exponent `a = 1 / 2` and the parameter relation
`1 = C * (Λ ^ (-(1 / 2 : ℝ)) + Λ ^ (1 / 2 : ℝ))`. -/
theorem eq_half_of_geometric_isBackboneSolution {A Λ a C : ℝ} (hA : 0 < A) (hΛ : 0 < Λ)
    (hΛ_ne : Λ ≠ 1) (hC : 0 < C)
    (hsol : IsBackboneSolution (fun d ↦ A * Λ ^ d) a C) :
    a = 1 / 2 ∧ 1 = C * (Λ ^ (-(1 / 2 : ℝ)) + Λ ^ (1 / 2 : ℝ)) :=
  eq_half_of_geometric_backbone_two_points hA hΛ hΛ_ne hC
    (hsol 1 le_rfl) (hsol 2 (by decide))

/-- Conversely, at `a = 1 / 2`, for any `A > 0` and `0 < Λ`, setting
`C = (Λ ^ (-(1 / 2 : ℝ)) + Λ ^ (1 / 2 : ℝ))⁻¹` yields an exact geometric solution
`IsBackboneSolution (fun d ↦ A * Λ ^ d) (1 / 2) C`; moreover, when `Λ < 1`, we have
`0 < C < 1 / 2` and `HasSum (fun d : ℕ ↦ (1 - Λ) * Λ ^ d) 1`. -/
theorem geometric_isBackboneSolution_at_half {A Λ : ℝ} (hA : 0 < A) (hΛ : 0 < Λ) :
    IsBackboneSolution (fun d ↦ A * Λ ^ d) (1 / 2)
        (Λ ^ (-(1 / 2 : ℝ)) + Λ ^ (1 / 2 : ℝ))⁻¹ ∧
      (Λ < 1 →
        0 < (Λ ^ (-(1 / 2 : ℝ)) + Λ ^ (1 / 2 : ℝ))⁻¹ ∧
        (Λ ^ (-(1 / 2 : ℝ)) + Λ ^ (1 / 2 : ℝ))⁻¹ < 1 / 2 ∧
        HasSum (fun d : ℕ ↦ (1 - Λ) * Λ ^ d) 1) := by
  let S : ℝ := Λ ^ (-(1 / 2 : ℝ)) + Λ ^ (1 / 2 : ℝ)
  have hS_pos : 0 < S :=
    add_pos (Real.rpow_pos_of_pos hΛ (-(1 / 2))) (Real.rpow_pos_of_pos hΛ (1 / 2))
  refine ⟨fun d hd ↦ ?_, fun hΛ1 ↦ ?_⟩
  · rw [(geometric_backbone_equation_identity hA hΛ (1 / 2) S⁻¹ hd).2]
    have h2half : (2 * (1 / 2 : ℝ)) = 1 := by norm_num
    rw [h2half, Real.rpow_one, one_mul, Real.rpow_natCast]
    calc
      A * Λ ^ d = 1 * A * Λ ^ d := by rw [one_mul]
      _ = (S⁻¹ * S) * A * Λ ^ d := by rw [inv_mul_cancel₀ hS_pos.ne']
      _ = S⁻¹ * A * S * Λ ^ d := by ring
  · have hC_pos : 0 < S⁻¹ := inv_pos.mpr hS_pos
    have hx_pos : 0 < Λ ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hΛ (1 / 2)
    have hx_lt_one : Λ ^ (1 / 2 : ℝ) < 1 :=
      Real.rpow_lt_one hΛ.le hΛ1 (by norm_num)
    have hx_ne : Λ ^ (1 / 2 : ℝ) ≠ 1 := hx_lt_one.ne
    have hS_gt_two : 2 < S := by
      have hneg : Λ ^ (-(1 / 2 : ℝ)) = (Λ ^ (1 / 2 : ℝ))⁻¹ :=
        Real.rpow_neg hΛ.le (1 / 2)
      have hdiff : S - 2 = (Λ ^ (1 / 2 : ℝ) - 1) ^ 2 / Λ ^ (1 / 2 : ℝ) := by
        dsimp only [S]
        rw [hneg]
        field_simp [hx_pos.ne']
        ring
      have hsq_pos : 0 < (Λ ^ (1 / 2 : ℝ) - 1) ^ 2 / Λ ^ (1 / 2 : ℝ) :=
        div_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hx_ne)) hx_pos
      linarith
    have hC_lt_half : S⁻¹ < 1 / 2 := by
      simpa using inv_strictAnti₀ zero_lt_two hS_gt_two
    have hgeom : HasSum (fun d : ℕ ↦ (1 - Λ) * Λ ^ d) 1 := by
      have hbase : HasSum (fun d : ℕ ↦ Λ ^ d) (1 - Λ)⁻¹ :=
        hasSum_geometric_of_lt_one hΛ.le hΛ1
      have hne1 : 1 - Λ ≠ 0 := sub_ne_zero.mpr hΛ1.ne'
      simpa [mul_inv_cancel₀ hne1] using hbase.mul_left (1 - Λ)
    exact ⟨hC_pos, hC_lt_half, hgeom⟩

/-- Quantitative lower bound for any positive solution `μ` of `IsBackboneSolution μ a C` in the
sub-marginal regime `0 < a < 1 / 2` (`0 < C`): for every `d : ℕ`,
`C ^ ((1 - (a / (1 - a)) ^ d) / (1 - 2 * a)) * (μ 0) ^ ((a / (1 - a)) ^ d) ≤ μ d`. -/
theorem lower_bound_of_isBackboneSolution_of_lt_half {μ : ℕ → ℝ} {a C : ℝ}
    (ha₀ : 0 < a) (ha₁ : a < 1 / 2) (hC : 0 < C) (hμ : ∀ d, 0 < μ d)
    (hsol : IsBackboneSolution μ a C) (d : ℕ) :
    C ^ ((1 - (a / (1 - a)) ^ d) / (1 - 2 * a)) * (μ 0) ^ ((a / (1 - a)) ^ d) ≤ μ d := by
  have h1a_pos : 0 < 1 - a := by linarith
  have h12a_pos : 0 < 1 - 2 * a := by linarith
  let r : ℝ := a / (1 - a)
  have hr_pos : 0 < r := div_pos ha₀ h1a_pos
  induction d with
  | zero =>
    simp
  | succ k ih =>
    have hrec := hsol (k + 1) (Nat.le_add_left 1 k)
    have hnext_pos : 0 < (μ (k + 2)) ^ a := Real.rpow_pos_of_pos (hμ (k + 2)) a
    have hka_pos : 0 < (μ (k + 1)) ^ a := Real.rpow_pos_of_pos (hμ (k + 1)) a
    have hstep1 : C * (μ (k + 1)) ^ a * (μ k) ^ a ≤ μ (k + 1) := by
      have hrec' : μ (k + 1) =
          C * (μ (k + 1)) ^ a * (μ k) ^ a + C * (μ (k + 1)) ^ a * (μ (k + 2)) ^ a := by
        simpa [mul_add] using hrec
      have hnonneg : 0 ≤ C * (μ (k + 1)) ^ a * (μ (k + 2)) ^ a :=
        mul_nonneg (mul_pos hC hka_pos).le hnext_pos.le
      linarith
    have hstep2 : C * (μ k) ^ a ≤ (μ (k + 1)) ^ (1 - a) := by
      rw [Real.rpow_sub (hμ (k + 1)) 1 a, Real.rpow_one, le_div_iff₀ hka_pos]
      linarith
    have hstep3 : (C * (μ k) ^ a) ^ (1 - a)⁻¹ ≤ μ (k + 1) := by
      have hpow := Real.rpow_le_rpow
        (mul_nonneg hC.le (Real.rpow_nonneg (hμ k).le a)) hstep2 (inv_nonneg.mpr h1a_pos.le)
      have hlhs : ((μ (k + 1)) ^ (1 - a)) ^ (1 - a)⁻¹ = μ (k + 1) := by
        rw [← Real.rpow_mul (hμ (k + 1)).le, mul_inv_cancel₀ h1a_pos.ne', Real.rpow_one]
      exact hlhs ▸ hpow
    have hrhs_split : (C * (μ k) ^ a) ^ (1 - a)⁻¹ = C ^ (1 - a)⁻¹ * (μ k) ^ r := by
      rw [Real.mul_rpow hC.le (Real.rpow_nonneg (hμ k).le a),
        ← Real.rpow_mul (hμ k).le]
      rfl
    have hih_pow : C ^ (((1 - r ^ k) / (1 - 2 * a)) * r) * (μ 0) ^ (r ^ (k + 1)) ≤
        (μ k) ^ r := by
      have hbase_nonneg : 0 ≤ C ^ ((1 - r ^ k) / (1 - 2 * a)) * (μ 0) ^ (r ^ k) :=
        mul_nonneg (Real.rpow_nonneg hC.le _) (Real.rpow_nonneg (hμ 0).le _)
      have hpow := Real.rpow_le_rpow hbase_nonneg ih hr_pos.le
      rw [Real.mul_rpow (Real.rpow_nonneg hC.le _) (Real.rpow_nonneg (hμ 0).le _),
        ← Real.rpow_mul hC.le, ← Real.rpow_mul (hμ 0).le, ← pow_succ] at hpow
      exact hpow
    have hexp_eq : (1 - a)⁻¹ + ((1 - r ^ k) / (1 - 2 * a)) * r =
        (1 - r ^ (k + 1)) / (1 - 2 * a) := by
      rw [pow_succ]
      dsimp only [r]
      have h12a_ne' : 1 - a * 2 ≠ 0 := by linarith
      have h1 : (1 - a)⁻¹ = (1 - 2 * a) / ((1 - a) * (1 - 2 * a)) := by
        field_simp [h1a_pos.ne', h12a_pos.ne', h12a_ne']
      rw [h1]
      field_simp [h1a_pos.ne', h12a_pos.ne', h12a_ne']
      ring
    calc
      C ^ ((1 - r ^ (k + 1)) / (1 - 2 * a)) * (μ 0) ^ (r ^ (k + 1))
        = C ^ ((1 - a)⁻¹ + ((1 - r ^ k) / (1 - 2 * a)) * r) * (μ 0) ^ (r ^ (k + 1)) := by
          rw [hexp_eq]
      _ = C ^ (1 - a)⁻¹ *
            (C ^ (((1 - r ^ k) / (1 - 2 * a)) * r) * (μ 0) ^ (r ^ (k + 1))) := by
          rw [Real.rpow_add hC, mul_assoc]
      _ ≤ C ^ (1 - a)⁻¹ * (μ k) ^ r :=
          mul_le_mul_of_nonneg_left hih_pow (Real.rpow_nonneg hC.le _)
      _ = (C * (μ k) ^ a) ^ (1 - a)⁻¹ := hrhs_split.symm
      _ ≤ μ (k + 1) := hstep3

/-- In the sub-marginal regime `0 < a < 1 / 2` (`0 < C`), any positive solution `μ` of
`IsBackboneSolution μ a C` eventually exceeds `C ^ (1 / (1 - 2 * a)) - ε` for every `ε > 0`. -/
theorem eventually_lower_bound_of_isBackboneSolution_of_lt_half {μ : ℕ → ℝ} {a C : ℝ}
    (ha₀ : 0 < a) (ha₁ : a < 1 / 2) (hC : 0 < C) (hμ : ∀ d, 0 < μ d)
    (hsol : IsBackboneSolution μ a C) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ d ≥ N, C ^ (1 / (1 - 2 * a)) - ε ≤ μ d := by
  have h1a_pos : 0 < 1 - a := by linarith
  have hr_nonneg : 0 ≤ a / (1 - a) := div_nonneg ha₀.le h1a_pos.le
  have hr_lt_one : a / (1 - a) < 1 := (div_lt_one h1a_pos).mpr (by linarith)
  have hr_lim : Filter.Tendsto (fun d : ℕ ↦ (a / (1 - a)) ^ d) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hr_nonneg hr_lt_one
  have hC_lim : Filter.Tendsto
      (fun d : ℕ ↦ C ^ ((1 - (a / (1 - a)) ^ d) / (1 - 2 * a)))
      Filter.atTop (nhds (C ^ (1 / (1 - 2 * a)))) := by
    have hexp : Filter.Tendsto (fun d : ℕ ↦ (1 - (a / (1 - a)) ^ d) / (1 - 2 * a))
        Filter.atTop (nhds ((1 - 0) / (1 - 2 * a))) :=
      (tendsto_const_nhds.sub hr_lim).div_const (1 - 2 * a)
    rw [sub_zero] at hexp
    exact (tendsto_const_nhds (x := C)).rpow hexp (Or.inl hC.ne')
  have h0_lim : Filter.Tendsto (fun d : ℕ ↦ (μ 0) ^ ((a / (1 - a)) ^ d))
      Filter.atTop (nhds 1) := by
    have hpow := (tendsto_const_nhds (x := μ 0)).rpow hr_lim (Or.inl (hμ 0).ne')
    simpa using hpow
  have hprod_lim : Filter.Tendsto
      (fun d : ℕ ↦
        C ^ ((1 - (a / (1 - a)) ^ d) / (1 - 2 * a)) * (μ 0) ^ ((a / (1 - a)) ^ d))
      Filter.atTop (nhds (C ^ (1 / (1 - 2 * a)))) := by
    simpa using hC_lim.mul h0_lim
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (hprod_lim.eventually (le_mem_nhds (sub_lt_self (C ^ (1 / (1 - 2 * a))) hε)))
  exact ⟨N, fun d hd ↦
    (hN d hd).trans (lower_bound_of_isBackboneSolution_of_lt_half ha₀ ha₁ hC hμ hsol d)⟩

/-- In the sub-marginal regime `0 < a < 1 / 2` (`0 < C`), no positive solution `μ` of
`IsBackboneSolution μ a C` can converge to `0`. -/
theorem not_tendsto_zero_of_isBackboneSolution_of_lt_half {μ : ℕ → ℝ} {a C : ℝ}
    (ha₀ : 0 < a) (ha₁ : a < 1 / 2) (hC : 0 < C) (hμ : ∀ d, 0 < μ d)
    (hsol : IsBackboneSolution μ a C) :
    ¬ Filter.Tendsto μ Filter.atTop (nhds 0) := by
  intro hlim
  let L : ℝ := C ^ (1 / (1 - 2 * a))
  have hL_pos : 0 < L := Real.rpow_pos_of_pos hC _
  obtain ⟨N₁, hN₁⟩ := eventually_lower_bound_of_isBackboneSolution_of_lt_half
    ha₀ ha₁ hC hμ hsol (half_pos hL_pos)
  obtain ⟨N₂, hN₂⟩ := Filter.eventually_atTop.mp
    (hlim.eventually (gt_mem_nhds (half_pos hL_pos)))
  have hge := hN₁ (max N₁ N₂) (le_max_left N₁ N₂)
  have hlt := hN₂ (max N₁ N₂) (le_max_right N₁ N₂)
  linarith

/-- In the sub-marginal regime `0 < a < 1 / 2` (`0 < C`), no positive solution `μ` of
`IsBackboneSolution μ a C` is summable (normalizable). -/
theorem not_summable_of_isBackboneSolution_of_lt_half {μ : ℕ → ℝ} {a C : ℝ}
    (ha₀ : 0 < a) (ha₁ : a < 1 / 2) (hC : 0 < C) (hμ : ∀ d, 0 < μ d)
    (hsol : IsBackboneSolution μ a C) :
    ¬ Summable μ := fun hsum ↦
  not_tendsto_zero_of_isBackboneSolution_of_lt_half ha₀ ha₁ hC hμ hsol
    hsum.tendsto_atTop_zero

/-- In the super-marginal regime `1 / 2 < a < 1` (`0 < C`), any positive, nonincreasing,
vanishing solution `μ` of `IsBackboneSolution μ a C` decays faster than any geometric progression:
the consecutive ratio `μ (d + 1) / μ d` converges to `0` as `d → ∞`. -/
theorem tendsto_ratio_zero_of_isBackboneSolution_of_half_lt {μ : ℕ → ℝ} {a C : ℝ}
    (ha₀ : 1 / 2 < a) (ha₁ : a < 1) (hC : 0 < C) (hμ_pos : ∀ d, 0 < μ d)
    (hμ_mono : ∀ d, μ (d + 1) ≤ μ d)
    (hμ_tendsto : Filter.Tendsto μ Filter.atTop (nhds 0))
    (hsol : IsBackboneSolution μ a C) :
    Filter.Tendsto (fun d ↦ μ (d + 1) / μ d) Filter.atTop (nhds 0) := by
  have ha_pos : 0 < a := by linarith
  have h1a_pos : 0 < 1 - a := sub_pos.mpr ha₁
  let p : ℝ := (2 * a - 1) / (1 - a)
  have hp_pos : 0 < p := div_pos (by linarith) h1a_pos
  have hupper_lim : Filter.Tendsto
      (fun d ↦ (2 * C) ^ (1 - a)⁻¹ * (μ d) ^ p) Filter.atTop (nhds 0) := by
    have hrpow : Filter.Tendsto (fun d ↦ (μ d) ^ p) Filter.atTop (nhds 0) :=
      hμ_tendsto.rpow_const_nhds_zero hp_pos
    simpa using tendsto_const_nhds.mul hrpow
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hupper_lim
    (fun d ↦ div_nonneg (hμ_pos (d + 1)).le (hμ_pos d).le) (fun d ↦ ?_)
  have hrec := hsol (d + 1) (Nat.le_add_left 1 d)
  have hda_pos : 0 < (μ (d + 1)) ^ a := Real.rpow_pos_of_pos (hμ_pos (d + 1)) a
  have hsub_eq : (μ (d + 1)) ^ (1 - a) = C * ((μ d) ^ a + (μ (d + 2)) ^ a) := by
    rw [Real.rpow_sub (hμ_pos (d + 1)) 1 a, Real.rpow_one]
    nth_rw 1 [hrec]
    simp only [Nat.add_sub_cancel]
    field_simp [hda_pos.ne']
  have hpow_mono : (μ (d + 2)) ^ a ≤ (μ d) ^ a :=
    Real.rpow_le_rpow (hμ_pos (d + 2)).le ((hμ_mono (d + 1)).trans (hμ_mono d)) ha_pos.le
  have hbound1 : (μ (d + 1)) ^ (1 - a) ≤ (2 * C) * (μ d) ^ a := by
    have hadd : (μ d) ^ a + (μ (d + 2)) ^ a ≤ 2 * (μ d) ^ a := by linarith
    rw [hsub_eq]
    calc
      C * ((μ d) ^ a + (μ (d + 2)) ^ a) ≤ C * (2 * (μ d) ^ a) :=
        mul_le_mul_of_nonneg_left hadd hC.le
      _ = (2 * C) * (μ d) ^ a := by ring
  have hbound2 : μ (d + 1) ≤ (2 * C) ^ (1 - a)⁻¹ * (μ d) ^ (a * (1 - a)⁻¹) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (hμ_pos (d + 1)).le (1 - a))
      hbound1 (inv_nonneg.mpr h1a_pos.le)
    have hlhs : ((μ (d + 1)) ^ (1 - a)) ^ (1 - a)⁻¹ = μ (d + 1) := by
      rw [← Real.rpow_mul (hμ_pos (d + 1)).le, mul_inv_cancel₀ h1a_pos.ne', Real.rpow_one]
    have hrhs : ((2 * C) * (μ d) ^ a) ^ (1 - a)⁻¹ =
        (2 * C) ^ (1 - a)⁻¹ * (μ d) ^ (a * (1 - a)⁻¹) := by
      rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg (hμ_pos d).le a),
        ← Real.rpow_mul (hμ_pos d).le]
    exact hlhs ▸ hrhs ▸ hpow
  have hexp_p : a * (1 - a)⁻¹ - 1 = p := by
    dsimp only [p]
    field_simp [h1a_pos.ne']
    ring
  calc
    μ (d + 1) / μ d
      ≤ ((2 * C) ^ (1 - a)⁻¹ * (μ d) ^ (a * (1 - a)⁻¹)) / μ d :=
        div_le_div_of_nonneg_right hbound2 (hμ_pos d).le
    _ = (2 * C) ^ (1 - a)⁻¹ * ((μ d) ^ (a * (1 - a)⁻¹) / μ d) := by rw [mul_div_assoc]
    _ = (2 * C) ^ (1 - a)⁻¹ * (μ d) ^ p := by
        nth_rw 2 [← Real.rpow_one (μ d)]
        rw [← Real.rpow_sub (hμ_pos d) (a * (1 - a)⁻¹) 1, hexp_p]

end MarginalExponent

/-! ### 5. Non-Vacuity Benchmarks on Binary Trees and Geometric Profiles -/

section Benchmarks

/-- Concrete benchmark on `SimpleGraph.homogeneousTree 2`: along the all-`0` geodesic downray
`r`, vertex weights supported on `r` with geometric decay `2⁻¹ ^ depth` vanish on the off-backbone
child at depth `1` and satisfy `weightedStationaryWeight (homogeneousTree 2) w (r 1) = 5 / 8`. -/
theorem benchmark_binaryTree_backbone :
    let r : ℕ → SimpleGraph.SphericallySymmetricVertex (fun _ : ℕ ↦ 2) := fun n ↦
      ⟨List.replicate n 0, fun i hi ↦ by rw [List.getElem_replicate]; exact Nat.zero_lt_two⟩
    let w : SimpleGraph.SphericallySymmetricVertex (fun _ : ℕ ↦ 2) → ℝ := fun v ↦
      if v.1.all (· == 0) then (1 / 2 : ℝ) ^ v.1.length else 0
    (SimpleGraph.isTree_homogeneousTree 2).IsDownray (.root _) r ∧
      ProbabilityTheory.weightedStationaryWeight (SimpleGraph.homogeneousTree 2) w (r 1) =
        5 / 8 := by
  intro r w
  have hr_succ : ∀ n : ℕ, r (n + 1) = (r n).snoc 0 (by decide) := fun n ↦
    Subtype.ext (by simp [r, List.replicate_succ'])
  have hr : (SimpleGraph.isTree_homogeneousTree 2).IsDownray (.root _) r := by
    rw [SimpleGraph.IsTree.isDownray_def, SimpleGraph.IsTree.isDownrayFrom_def]
    refine ⟨rfl, fun n ↦ (SimpleGraph.isChild_sphericallySymmetricTree_iff _).mpr
      ⟨0, by decide, hr_succ n⟩⟩
  have hoff : ∀ u ∈ ((SimpleGraph.isTree_homogeneousTree 2).childrenFinset
      (.root _) (r 1)).erase (r 2), w u = 0 := by
    intro u hu
    rw [Finset.mem_erase, SimpleGraph.IsTree.mem_childrenFinset_iff] at hu
    change u ≠ r 2 ∧
      (SimpleGraph.isTree_sphericallySymmetricTree (fun _ : ℕ ↦ 2)).IsChild (.root _) (r 1) u at hu
    rw [SimpleGraph.isChild_sphericallySymmetricTree_iff] at hu
    rcases hu with ⟨hne, k, hk, rfl⟩
    have hk_eq : k = 1 := by
      rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
      · exact absurd (hr_succ 1).symm hne
      · rfl
    subst hk_eq
    simp [w, r]
  have hred := backbone_stationary_reduction (by decide) r hr (by decide) w hoff
  have hw0 : w (r 0) = 1 := by simp [w, r]
  have hw1 : w (r 1) = 1 / 2 := by simp [w, r]
  have hw2 : w (r 2) = 1 / 4 := by simp [w, r]; norm_num
  refine ⟨hr, ?_⟩
  rw [hred, hw0, hw1, hw2]
  norm_num

/-- Concrete normalized geometric benchmark at the marginal exponent `a = 1 / 2` with `Λ = 1 / 4`
and `A = 3 / 4`: `μ d = (3 / 4) * (1 / 4) ^ d` solves `IsBackboneSolution μ (1 / 2) (2 / 5)`,
sums to `1`, and has neighbour-coupling ratio `neighbourCouplingRatio μ (1 / 2) 1 = 2 / 5`. -/
theorem benchmark_geometric_half :
    let μ : ℕ → ℝ := fun d ↦ (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ d
    IsBackboneSolution μ (1 / 2) (2 / 5) ∧
      HasSum μ 1 ∧
      neighbourCouplingRatio μ (1 / 2) 1 = 2 / 5 := by
  intro μ
  have hA : (0 : ℝ) < 3 / 4 := by norm_num
  have hΛ : (0 : ℝ) < 1 / 4 := by norm_num
  have hΛ1 : (1 / 4 : ℝ) < 1 := by norm_num
  have hhalf : (1 / 4 : ℝ) ^ (1 / 2 : ℝ) = 1 / 2 := by
    rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num)]
    norm_num
  have hneg : (1 / 4 : ℝ) ^ (-(1 / 2 : ℝ)) = 2 := by
    rw [Real.rpow_neg (by norm_num), hhalf]
    norm_num
  have hC_eq : ((1 / 4 : ℝ) ^ (-(1 / 2 : ℝ)) + (1 / 4 : ℝ) ^ (1 / 2 : ℝ))⁻¹ = 2 / 5 := by
    rw [hneg, hhalf]
    norm_num
  obtain ⟨hsol, htail⟩ := geometric_isBackboneSolution_at_half hA hΛ
  rw [hC_eq] at hsol
  have hsum : HasSum μ 1 := by
    have hsum_raw := (htail hΛ1).2.2
    have h34 : (1 - (1 / 4 : ℝ)) = 3 / 4 := by norm_num
    rwa [h34] at hsum_raw
  have hratio : neighbourCouplingRatio μ (1 / 2) 1 = 2 / 5 :=
    neighbourCouplingRatio_eq hsol (fun d ↦ by positivity) le_rfl
  exact ⟨hsol, hsum, hratio⟩

end Benchmarks

end Papers.arxiv_2607_16971

end

