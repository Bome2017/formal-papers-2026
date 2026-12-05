module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yasmine Beck, Francesca Giancola, Ivana
   Ljubić, Sara Mattia, "Modeling Network Congestion under Demand Uncertainty Using Wardrop
   Principles", arXiv:2608.18708, https://arxiv.org/abs/2608.18708. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18708.Tightening

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Slope


/-!
# Cycle-Elimination Valid Inequalities, Counterexamples, and Joint Tightening Witness

This module formalizes Section 4.3 of `arXiv:2608.18708`,
together with compiling counterexamples to the literal variable-fixing statements in Section 4.1
and a non-degenerate joint intended-domain witness instantiating the strengthened formulations:

1. **Cycle-elimination valid inequalities (`eq:cycle-constraint`, `eq:cycle-set`,
   `eq:cycle-constraint-partitioned`)**: `cycleArcs`, `IsPartitionedCycle`, and validity of
   `∑ a ∈ cycleArcs N.graph c, y s a ≤ (cycleArcs N.graph c).card - 1` (`cycle_elimination_ueMinlp`,
   `cycle_elimination_soMinlp`, `cycle_elimination_partitioned_ueMinlp`,
   `cycle_elimination_partitioned_soMinlp`).
2. **Compiling counterexamples for `README.md#formalization-notes`**:
   `counterexample_fix_y_outside_blocks_path`
   (`Fin 3`), `counterexample_lem_fix_vars_unreachable` (`Fin 4`), and
   `counterexample_fix_y_unreachable` (`Fin 4`).
3. **Non-degenerate joint intended-domain witness (`tightening_joint_witness`)**: a 4-node network
   with a `2`-connected triangle block `{0, 1, 2}` and bridge block `{2, 3}`, compact interval
   demand `[1, 2]`, and strictly increasing affine costs `1 + z`.

## Main declarations

- `Papers.arxiv_2608_18708.cycleArcs`, `Papers.arxiv_2608_18708.IsPartitionedCycle`,
  `Papers.arxiv_2608_18708.cycle_elimination_ueMinlp`,
  `Papers.arxiv_2608_18708.cycle_elimination_soMinlp`,
  `Papers.arxiv_2608_18708.cycle_elimination_partitioned_ueMinlp`,
  `Papers.arxiv_2608_18708.cycle_elimination_partitioned_soMinlp`.
- `Papers.arxiv_2608_18708.counterexample_fix_y_outside_blocks_path`,
  `Papers.arxiv_2608_18708.counterexample_lem_fix_vars_unreachable`,
  `Papers.arxiv_2608_18708.counterexample_fix_y_unreachable`,
  `Papers.arxiv_2608_18708.tightening_joint_witness`.

## Source correspondence

Corresponds to `arXiv:2608.18708` (`tightening.tex`):
`\label{sec:no-cycles}`, plus counterexamples for
`\label{cor:fix-vars-outside-blocks-path}`, and
`\label{cor:fix-vars-unreachable}`.

## Formalization Notes

Provides the compiling counterexamples referenced in `Papers.arxiv_2608_18708.Tightening` and
`README.md#formalization-notes` for `cor:fix-vars-outside-blocks-path` (`tightening.tex:201`),
`lem:fix-vars-unreachable` (`tightening.tex:218-221`), and `cor:fix-vars-unreachable`
(`tightening.tex:240-241`).
-/

public section

namespace Papers.arxiv_2608_18708

open Finset Relation Set TauCeti
open scoped Topology

section CycleElimination

section CycleDefs
variable {V : Type*}

/-- Map a directed arrow `⟨u, v, e⟩` of `G` to the corresponding `Arc G`. -/
def sigmaAdjHomToArc (G : Digraph V) (e : Σ u v : V, G.AdjHom u v) : Arc G :=
  ⟨(e.1, e.2.1), e.2.2.down⟩

@[simp] lemma sigmaAdjHomToArc_coe (G : Digraph V) (e : Σ u v : V, G.AdjHom u v) :
    (sigmaAdjHomToArc G e).1 = (e.1, e.2.1) := by rw [sigmaAdjHomToArc]

/-- Injectivity of `sigmaAdjHomToArc G`. -/
theorem sigmaAdjHomToArc_injective (G : Digraph V) : Function.Injective (sigmaAdjHomToArc G) := by
  rintro ⟨u₁, v₁, e₁⟩ ⟨u₂, v₂, e₂⟩ h
  have hu : u₁ = u₂ := by simpa using congrArg (fun a : Arc G ↦ a.1.1) h
  have hv : v₁ = v₂ := by simpa using congrArg (fun a : Arc G ↦ a.1.2) h
  subst hu hv; cases e₁; cases e₂; rfl

/-- The finite set of directed arcs traversed by a closed directed walk `c`
(`r \in \mathcal{R}` in `tightening.tex:310-318`). -/
noncomputable def cycleArcs (G : Digraph V) (c : Σ v : V, ArrowWalk G.AdjHom v v) :
    Finset (Arc G) :=
  by classical exact (c.2.arrows.map (sigmaAdjHomToArc G)).toFinset

lemma cycleArcs_def (G : Digraph V) (c : Σ v : V, ArrowWalk G.AdjHom v v) :
    cycleArcs G c = by classical exact (c.2.arrows.map (sigmaAdjHomToArc G)).toFinset := by
  rw [cycleArcs]

@[simp, grind =] lemma mem_cycleArcs_iff {G : Digraph V} {c : Σ v : V, ArrowWalk G.AdjHom v v}
    {a : Arc G} :
    a ∈ cycleArcs G c ↔ (⟨a.1.1, a.1.2, ⟨a.2⟩⟩ : Σ u v, G.AdjHom u v) ∈ c.2.arrows := by
  classical
  rw [cycleArcs_def, List.mem_toFinset, List.mem_map]
  refine ⟨?_, fun ha ↦ ⟨⟨a.1.1, a.1.2, ⟨a.2⟩⟩, ha, Subtype.ext (sigmaAdjHomToArc_coe G _)⟩⟩
  rintro ⟨⟨u, v, e⟩, he, h⟩
  have hu : u = a.1.1 := by simpa using congrArg (fun b : Arc G ↦ b.1.1) h
  have hv : v = a.1.2 := by simpa using congrArg (fun b : Arc G ↦ b.1.2) h
  subst hu hv; cases e; exact he

/-- For a simple directed cycle `c.2.IsCycle`, `(cycleArcs G c).card` equals
`c.2.arrows.length ≥ 1`. -/
theorem card_cycleArcs_eq_length {G : Digraph V} {c : Σ v : V, ArrowWalk G.AdjHom v v}
    (hc : c.2.IsCycle) :
    (cycleArcs G c).card = c.2.arrows.length ∧ 1 ≤ (cycleArcs G c).card := by
  classical
  have hnd : (c.2.arrows.map (sigmaAdjHomToArc G)).Nodup :=
    hc.nodup_arrows.map (sigmaAdjHomToArc_injective G)
  have hcard : (cycleArcs G c).card = c.2.arrows.length := by
    rw [cycleArcs_def, List.toFinset_card_of_nodup hnd, List.length_map]
  exact ⟨hcard, hcard ▸ List.length_pos_iff.mpr hc.arrows_ne_nil⟩

/-- A simple directed cycle `c` belongs to the block-partitioned cycle family `\mathcal{R}_s`
(`eq:cycle-set`, `tightening.tex:336-339`) if its visited vertices lie in some
`B ∈ originBlocks N s Bs Bt`. -/
def IsPartitionedCycle (N : TrafficNetwork V) (s : ↥N.origins)
    (Bs : N.graph.toSimpleGraphInclusive.BlockVertex)
    (Bt : ↥N.commodities → N.graph.toSimpleGraphInclusive.BlockVertex)
    (c : Σ v : V, ArrowWalk N.graph.AdjHom v v) : Prop :=
  c.2.IsCycle ∧ ∃ B ∈ originBlocks N s Bs Bt, ∀ w ∈ c.2.vertices, w ∈ (B : Set V)

lemma isPartitionedCycle_def (N : TrafficNetwork V) (s : ↥N.origins)
    (Bs : N.graph.toSimpleGraphInclusive.BlockVertex)
    (Bt : ↥N.commodities → N.graph.toSimpleGraphInclusive.BlockVertex)
    (c : Σ v : V, ArrowWalk N.graph.AdjHom v v) : IsPartitionedCycle N s Bs Bt c =
      (c.2.IsCycle ∧ ∃ B ∈ originBlocks N s Bs Bt, ∀ w ∈ c.2.vertices, w ∈ (B : Set V)) := by
  rw [IsPartitionedCycle]

@[simp, grind =] lemma isPartitionedCycle_iff {N : TrafficNetwork V} {s : ↥N.origins}
    {Bs : N.graph.toSimpleGraphInclusive.BlockVertex}
    {Bt : ↥N.commodities → N.graph.toSimpleGraphInclusive.BlockVertex}
    {c : Σ v : V, ArrowWalk N.graph.AdjHom v v} : IsPartitionedCycle N s Bs Bt c ↔
      c.2.IsCycle ∧ ∃ B ∈ originBlocks N s Bs Bt, ∀ w ∈ c.2.vertices, w ∈ (B : Set V) := by
  rw [isPartitionedCycle_def]

end CycleDefs

section CycleProofs

private lemma derivWithin_cost_nonneg' {V : Type*} {N : TrafficNetwork V}
    (hreg : HasRegularCosts N) (a : Arc N.graph) {z : ℝ} (hz : 0 ≤ z) :
    0 ≤ derivWithin (N.cost a) (Set.Ici 0) z := by
  have hdiff : DifferentiableOn ℝ (N.cost a) (Set.Ici 0) :=
    ((contDiffOn_one_iff_derivWithin (uniqueDiffOn_Ici 0)).mp (hreg.contDiffOn a)).1
  have hd : HasDerivWithinAt (N.cost a) (derivWithin (N.cost a) (Set.Ici 0) z) (Set.Ioi z) z :=
    ((hdiff z hz).hasDerivWithinAt).mono fun _ ht ↦ hz.trans ht.le
  have htend := (hasDerivWithinAt_iff_tendsto_slope' Set.self_notMem_Ioi).mp hd
  have : (𝓝[Set.Ioi z] z).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioi]; exact Set.self_mem_Ici)
  refine ge_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  rw [slope_def_field]
  exact div_nonneg (sub_nonneg.mpr (hreg.monotoneOn a hz (hz.trans ht.le) ht.le))
    (sub_nonneg.mpr ht.le)

private lemma sum_weights_along_walk {V : Type*} {G : Digraph V}
    (w : Arc G → ℝ) (τ₀ : V → ℝ) {u v : V} (q : ArrowWalk G.AdjHom u v)
    (hq : ∀ e ∈ q.arrows, w (sigmaAdjHomToArc G e) + τ₀ e.1 - τ₀ e.2.1 = 0) :
    τ₀ v - τ₀ u = (q.arrows.map fun e ↦ w (sigmaAdjHomToArc G e)).sum := by
  induction q with
  | nil => simp
  | @cons x z q e ih =>
    change ArrowWalk G.AdjHom u x at q; change G.AdjHom x z at e
    have hcons : (q.cons e).arrows = q.arrows ++ [⟨x, z, e⟩] := ArrowWalk.arrows_cons q e
    rw [hcons, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
    have hq_sub : ∀ e' ∈ q.arrows, w (sigmaAdjHomToArc G e') + τ₀ e'.1 - τ₀ e'.2.1 = 0 :=
      fun e' he' ↦ hq e' (by rw [hcons]; exact List.mem_append_left _ he')
    have he_eq : w (sigmaAdjHomToArc G ⟨x, z, e⟩) + τ₀ x - τ₀ z = 0 :=
      hq ⟨x, z, e⟩ (by rw [hcons]; exact List.mem_append_right _ (by simp))
    linarith [ih hq_sub, he_eq]

private lemma sum_binary_cycleArcs_le_of_pos_weight {V : Type*} {G : Digraph V}
    {w : Arc G → ℝ} {τ₀ : V → ℝ} {y₀ : Arc G → ℝ} {M₀ : Arc G → ℝ}
    (hbin : ∀ a, Optimization.IsBinary (y₀ a)) (hrc0 : ∀ a, 0 ≤ w a + τ₀ a.1.1 - τ₀ a.1.2)
    (hrcM : ∀ a, w a + τ₀ a.1.1 - τ₀ a.1.2 ≤ M₀ a * (1 - y₀ a)) (hw_pos : ∀ a, 0 < w a)
    {c : Σ v : V, ArrowWalk G.AdjHom v v} (hc : c.2.IsCycle) :
    ∑ a ∈ cycleArcs G c, y₀ a ≤ ((cycleArcs G c).card : ℝ) - 1 := by
  classical
  have hall_not_one : ¬ ∀ a ∈ cycleArcs G c, y₀ a = 1 := by
    intro hall
    have htele : ∀ e ∈ c.2.arrows, w (sigmaAdjHomToArc G e) + τ₀ e.1 - τ₀ e.2.1 = 0 := fun e he ↦ by
      let a := sigmaAdjHomToArc G e
      have ha_mem : a ∈ cycleArcs G c := by
        rw [mem_cycleArcs_iff]; rcases e with ⟨u, v, e'⟩; cases e'; exact he
      have hle := hrcM a; rw [hall a ha_mem, sub_self, mul_zero] at hle
      exact le_antisymm hle (hrc0 a)
    have hsum0 : (c.2.arrows.map fun e ↦ w (sigmaAdjHomToArc G e)).sum = 0 := by
      linarith [sum_weights_along_walk w τ₀ c.2 htele]
    obtain ⟨e₀, he₀⟩ := List.exists_mem_of_ne_nil c.2.arrows hc.arrows_ne_nil
    have hle_sum : w (sigmaAdjHomToArc G e₀) ≤
        (c.2.arrows.map fun e ↦ w (sigmaAdjHomToArc G e)).sum :=
      List.single_le_sum (fun r hr ↦ by
        obtain ⟨_, _, rfl⟩ := List.mem_map.mp hr; exact (hw_pos _).le) _ (List.mem_map_of_mem he₀)
    linarith [hw_pos (sigmaAdjHomToArc G e₀)]
  push Not at hall_not_one
  obtain ⟨a₀, ha₀_mem, ha₀_ne⟩ := hall_not_one
  have hy₀_zero : y₀ a₀ = 0 := (hbin a₀).eq_zero_of_ne_one ha₀_ne
  have hsplit := Finset.add_sum_erase (cycleArcs G c) y₀ ha₀_mem
  have herase_le :
      ∑ a ∈ (cycleArcs G c).erase a₀, y₀ a ≤ (((cycleArcs G c).erase a₀).card : ℝ) :=
    (Finset.sum_le_sum fun a _ ↦ (hbin a).le_one).trans_eq (by simp)
  have hcard_pos : 1 ≤ (cycleArcs G c).card := (card_cycleArcs_eq_length hc).2
  have hcard_erase : (((cycleArcs G c).erase a₀).card : ℝ) = ((cycleArcs G c).card : ℝ) - 1 := by
    rw [Finset.card_erase_of_mem ha₀_mem, Nat.cast_sub hcard_pos, Nat.cast_one]
  linarith

variable {V : Type*} [Fintype V] [DecidableEq V] {N : TrafficNetwork V}
  {Mval Nval : ↥N.origins → Arc N.graph → ℝ}
  {d : ↥N.commodities → ℝ} {f : Arc N.graph → ℝ} {x : ↥N.origins → Arc N.graph → ℝ}
  {τ : ↥N.origins → V → ℝ} {y : ↥N.origins → Arc N.graph → ℝ}

/-- **Cycle-elimination inequality (`eq:cycle-constraint`) for UE MINLP**: under `HasRegularCosts`,
every feasible UE Big-$M$ MINLP tuple satisfies `∑ a ∈ cycleArcs N.graph c, y s a ≤ |c| - 1` on
every simple directed cycle `c`. -/
theorem cycle_elimination_ueMinlp (hreg : HasRegularCosts N)
    (h : IsUeMinlp N Mval Nval d f x τ y) (s : ↥N.origins)
    {c : Σ v : V, ArrowWalk N.graph.AdjHom v v} (hc : c.2.IsCycle) :
    ∑ a ∈ cycleArcs N.graph c, y s a ≤ ((cycleArcs N.graph c).card : ℝ) - 1 :=
  sum_binary_cycleArcs_le_of_pos_weight (h.binary s)
    (fun a ↦ by simpa [ueReducedCost_def] using h.reducedCost_nonneg s a)
    (fun a ↦ by simpa [ueReducedCost_def] using h.reducedCost_le s a)
    (fun a ↦ hreg.pos a (h.feasible.arcFlow_nonneg a)) hc

/-- **Cycle-elimination inequality (`eq:cycle-constraint`) for SO MINLP**: under `HasRegularCosts`,
every feasible SO Big-$M$ MINLP tuple satisfies `∑ a ∈ cycleArcs N.graph c, y s a ≤ |c| - 1` on
every simple directed cycle `c`. -/
theorem cycle_elimination_soMinlp (hreg : HasRegularCosts N)
    (h : IsSoMinlp N Mval Nval d f x τ y) (s : ↥N.origins)
    {c : Σ v : V, ArrowWalk N.graph.AdjHom v v} (hc : c.2.IsCycle) :
    ∑ a ∈ cycleArcs N.graph c, y s a ≤ ((cycleArcs N.graph c).card : ℝ) - 1 :=
  sum_binary_cycleArcs_le_of_pos_weight (h.binary s)
    (fun a ↦ by simpa [soReducedCost_def] using h.reducedCost_nonneg s a)
    (fun a ↦ by simpa [soReducedCost_def] using h.reducedCost_le s a)
    (fun a ↦ add_pos_of_pos_of_nonneg (hreg.pos a (h.feasible.arcFlow_nonneg a))
      (mul_nonneg (h.feasible.arcFlow_nonneg a)
        (derivWithin_cost_nonneg' hreg a (h.feasible.arcFlow_nonneg a)))) hc

/-- **Block-partitioned cycle-elimination proposition (`eq:cycle-constraint-partitioned`, UE)**:
for any `c` satisfying `IsPartitionedCycle N s Bs Bt c`, every feasible UE Big-$M$ MINLP tuple
satisfies `∑ a ∈ cycleArcs N.graph c, y s a ≤ |c| - 1`. -/
theorem cycle_elimination_partitioned_ueMinlp (hreg : HasRegularCosts N)
    (h : IsUeMinlp N Mval Nval d f x τ y) (s : ↥N.origins)
    {Bs : N.graph.toSimpleGraphInclusive.BlockVertex}
    {Bt : ↥N.commodities → N.graph.toSimpleGraphInclusive.BlockVertex}
    {c : Σ v : V, ArrowWalk N.graph.AdjHom v v} (hc : IsPartitionedCycle N s Bs Bt c) :
    ∑ a ∈ cycleArcs N.graph c, y s a ≤ ((cycleArcs N.graph c).card : ℝ) - 1 :=
  cycle_elimination_ueMinlp hreg h s (isPartitionedCycle_iff.mp hc).1

/-- **Block-partitioned cycle-elimination proposition (`eq:cycle-constraint-partitioned`, SO)**:
for any `c` satisfying `IsPartitionedCycle N s Bs Bt c`, every feasible SO Big-$M$ MINLP tuple
satisfies `∑ a ∈ cycleArcs N.graph c, y s a ≤ |c| - 1`. -/
theorem cycle_elimination_partitioned_soMinlp (hreg : HasRegularCosts N)
    (h : IsSoMinlp N Mval Nval d f x τ y) (s : ↥N.origins)
    {Bs : N.graph.toSimpleGraphInclusive.BlockVertex}
    {Bt : ↥N.commodities → N.graph.toSimpleGraphInclusive.BlockVertex}
    {c : Σ v : V, ArrowWalk N.graph.AdjHom v v} (hc : IsPartitionedCycle N s Bs Bt c) :
    ∑ a ∈ cycleArcs N.graph c, y s a ≤ ((cycleArcs N.graph c).card : ℝ) - 1 :=
  cycle_elimination_soMinlp hreg h s (isPartitionedCycle_iff.mp hc).1

end CycleProofs

end CycleElimination

section CounterexamplesAndWitness

private lemma hasContinuousLatency_sumArc {V : Type*} [Fintype V] (N : TrafficNetwork V)
    [DecidableRel N.graph.Adj] (hL : N.latency = fun f ↦ ∑ a : Arc N.graph, f a) :
    HasContinuousLatency N := by
  rw [hasContinuousLatency_iff, hL]
  exact ⟨(continuous_finsetSum Finset.univ fun a _ ↦ continuous_apply a).continuousOn,
    fun _ hf ↦ Finset.sum_nonneg fun a _ ↦ hf a⟩

private lemma hasRegularCosts_affine {V : Type*} (N : TrafficNetwork V) {c₀ c₁ : ℝ}
    (hc₀ : 0 < c₀) (hc₁ : 0 ≤ c₁) (hcost : ∀ a z, N.cost a z = c₀ + c₁ * z) :
    HasRegularCosts N := by
  have hfun : ∀ a, N.cost a = fun z ↦ c₀ + c₁ * z := fun a ↦ funext (hcost a)
  rw [hasRegularCosts_iff]
  refine ⟨fun a z hz ↦ by rw [hcost]; nlinarith, fun a ↦ ?_, fun a z₁ hz₁ z₂ _ h12 ↦ ?_, fun a ↦ ?_⟩
  · rw [hfun a]
    exact (convexOn_const c₀ (convex_Ici 0)).add ((convexOn_id (convex_Ici 0)).smul hc₁)
  · rw [hcost, hcost]; nlinarith [Set.mem_Ici.mp hz₁]
  · rw [hfun a]; exact contDiffOn_const.add (contDiffOn_const.mul contDiffOn_id)

private lemma hasUncertainty_singleton_one {V : Type*} (N : TrafficNetwork V)
    (hU : N.uncertainty = {fun _ ↦ 1}) : HasUncertaintyAssumptions N := by
  rw [hasUncertaintyAssumptions_iff, hU]
  exact ⟨Set.singleton_nonempty _, convex_singleton _, isCompact_singleton,
    fun d hd k ↦ by rw [Set.mem_singleton_iff.mp hd]; norm_num⟩

private lemma derivWithin_const_Ici (c z : ℝ) :
    derivWithin (fun _ : ℝ ↦ c) (Set.Ici 0) z = 0 :=
  congrFun (derivWithin_const (𝕜 := ℝ) (s := Set.Ici 0) (c := c)) z

private lemma one_le_originDemandBound_of_mem {V : Type*} [DecidableEq V] {N : TrafficNetwork V}
    (hunc : HasUncertaintyAssumptions N) {s : ↥N.origins} {k₀ : ↥N.commodities}
    (hk₀ : k₀.1.1 = s.1) {d : ↥N.commodities → ℝ} (hd : d ∈ N.uncertainty) (hd1 : 1 ≤ d k₀) :
    (1 : ℝ) ≤ originDemandBound N s := by
  have hnonneg : ∀ k ∈ (Finset.univ : Finset ↥N.commodities),
      0 ≤ (if k.1.1 = s.1 then d k else 0) :=
    fun k _ ↦ by split_ifs <;> [exact hunc.nonneg hd k; exact le_rfl]
  have hle : d k₀ ≤ ∑ k : ↥N.commodities, if k.1.1 = s.1 then d k else 0 := by
    simpa [hk₀] using Finset.single_le_sum hnonneg (Finset.mem_univ k₀)
  exact hd1.trans (hle.trans (sum_origin_demand_le_originDemandBound hunc s hd))

private lemma singleton_origin_eq {V : Type*} {N : TrafficNetwork V} {u₀ : V}
    (hO : N.origins = {u₀}) (s : ↥N.origins) : s = ⟨u₀, hO ▸ Finset.mem_singleton_self u₀⟩ :=
  Subtype.ext (Finset.mem_singleton.mp (hO ▸ s.2))

private lemma univ_singleton_origin {V : Type*} {N : TrafficNetwork V} [Fintype ↥N.origins]
    {u₀ : V} (hO : N.origins = {u₀}) :
    (Finset.univ : Finset ↥N.origins) = {⟨u₀, hO ▸ Finset.mem_singleton_self u₀⟩} := by
  ext s; exact ⟨fun _ ↦ Finset.mem_singleton.mpr (singleton_origin_eq hO s),
    fun _ ↦ Finset.mem_univ _⟩

private lemma univ_singleton_commodity {V : Type*} {N : TrafficNetwork V} [Fintype ↥N.commodities]
    {p : V × V} (hK : N.commodities = {p}) :
    (Finset.univ : Finset ↥N.commodities) = {⟨p, hK ▸ Finset.mem_singleton_self p⟩} := by
  ext ⟨_, hk⟩
  exact ⟨fun _ ↦ Finset.mem_singleton.mpr (Subtype.ext (Finset.mem_singleton.mp (hK ▸ hk))),
    fun _ ↦ Finset.mem_univ _⟩

private def ce3Graph : Digraph (Fin 3) := ⟨fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)⟩

private local instance instDecidableRelCe3Graph : DecidableRel ce3Graph.Adj := fun i j ↦
  inferInstanceAs (Decidable ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2)))

private noncomputable def ce3Net : TrafficNetwork (Fin 3) :=
  { graph := ce3Graph, origins := {0}, destinations := {1}, commodities := {(0, 1)},
    commodities_subset := by decide, uncertainty := {fun _ ↦ 1},
    latency := fun f ↦ ∑ a : Arc ce3Graph, f a, cost := fun _ _ ↦ 1 }

private local instance instDecidableRelCe3Net : DecidableRel ce3Net.graph.Adj :=
  instDecidableRelCe3Graph

private def ce4UnreachGraph : Digraph (Fin 4) :=
  ⟨fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)⟩

private local instance instDecidableRelCe4UnreachGraph : DecidableRel ce4UnreachGraph.Adj :=
  fun i j ↦ inferInstanceAs (Decidable ((i = 0 ∧ j = 1) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 2)))

private noncomputable def ce4UnreachNet : TrafficNetwork (Fin 4) :=
  { graph := ce4UnreachGraph, origins := {0}, destinations := {1}, commodities := {(0, 1)},
    commodities_subset := by decide, uncertainty := {fun _ ↦ 1},
    latency := fun f ↦ ∑ a : Arc ce4UnreachGraph, f a, cost := fun _ _ ↦ 1 }

private local instance instDecidableRelCe4UnreachNet : DecidableRel ce4UnreachNet.graph.Adj :=
  instDecidableRelCe4UnreachGraph

private lemma ce4_harcs (a : Arc ce4UnreachNet.graph) :
    a = ⟨(0, 1), by decide⟩ ∨ a = ⟨(2, 3), by decide⟩ ∨ a = ⟨(3, 2), by decide⟩ := by
  rcases a with ⟨⟨u, v⟩, huv⟩
  fin_cases u <;> fin_cases v <;> simp [ce4UnreachNet, ce4UnreachGraph] at huv
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma ce4_notReach {v : Fin 4} (hv : v = 2 ∨ v = 3) :
    v ∉ reachableNodes ce4UnreachNet.graph 0 := by
  rw [mem_reachableNodes_iff]; intro hrt
  have h01 : ∀ w : Fin 4, ReflTransGen ce4UnreachGraph.Adj 0 w → w = 0 ∨ w = 1 := fun w hw ↦ by
    induction hw with
    | refl => exact Or.inl rfl
    | @tail b c _ hbc ih =>
      rcases ih with rfl | rfl <;> fin_cases c <;> simp [ce4UnreachGraph] at hbc ⊢
  rcases hv with rfl | rfl <;> rcases h01 _ hrt with h | h <;> exact absurd h (by decide)

private def witnessGraph : Digraph (Fin 4) :=
  ⟨fun i j ↦ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 3)⟩

private local instance instDecidableRelWitnessGraph : DecidableRel witnessGraph.Adj := fun i j ↦
  inferInstanceAs
    (Decidable ((i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨ (i = 2 ∧ j = 3)))

private noncomputable def witnessNet : TrafficNetwork (Fin 4) :=
  { graph := witnessGraph, origins := {0}, destinations := {1}, commodities := {(0, 1)},
    commodities_subset := by decide, uncertainty := Set.univ.pi fun _ ↦ Set.Icc (1 : ℝ) 2,
    latency := fun f ↦ ∑ a : Arc witnessGraph, f a, cost := fun _ z ↦ 1 + z }

private local instance instDecidableRelWitnessNet : DecidableRel witnessNet.graph.Adj :=
  instDecidableRelWitnessGraph

/-- **Counterexample to literal `y^s_a = 0` in `cor:fix-vars-outside-blocks-path`
(`tightening.tex:201`)**: a 3-node network (`0 → 1 → 2`) satisfying all four standing assumptions
with commodity `(0, 1)`, block `B₀₁ = {0, 1}`, and optimal UE and SO Big-$M$ MINLP solutions under
`ueBigM`/`soBigM` and `comFlowBound` where `(1, 2) ∉ originBlockArcs` yet `y s (1, 2) = 1 ≠ 0`. -/
theorem counterexample_fix_y_outside_blocks_path :
    ∃ (N : TrafficNetwork (Fin 3)) (s : ↥N.origins)
      (Bs : N.graph.toSimpleGraphInclusive.BlockVertex)
      (Bt : ↥N.commodities → N.graph.toSimpleGraphInclusive.BlockVertex)
      (d : ↥N.commodities → ℝ) (f : Arc N.graph → ℝ)
      (x : ↥N.origins → Arc N.graph → ℝ) (τ : ↥N.origins → Fin 3 → ℝ)
      (y : ↥N.origins → Arc N.graph → ℝ) (a' : Arc N.graph),
      IsCommodityConnected N ∧ HasUncertaintyAssumptions N ∧
      HasContinuousLatency N ∧ HasRegularCosts N ∧
      s.1 ∈ (Bs : Set (Fin 3)) ∧ (∀ k : ↥N.commodities, k.1.2 ∈ (Bt k : Set (Fin 3))) ∧
      IsUeMinlpOptimal N (ueBigM N) (comFlowBound N) d f x τ y ∧
      IsSoMinlpOptimal N (soBigM N) (comFlowBound N) d f x τ y ∧
      a' ∉ originBlockArcs N s Bs Bt ∧ y s a' = 1 := by
  have hconn : IsCommodityConnected ce3Net := isCommodityConnected_iff.mpr fun k hk ↦ by
    rcases Finset.mem_singleton.mp hk with rfl; exact ReflTransGen.single (by decide)
  have hunc : HasUncertaintyAssumptions ce3Net := hasUncertainty_singleton_one ce3Net rfl
  have hlat : HasContinuousLatency ce3Net := hasContinuousLatency_sumArc ce3Net rfl
  have hreg : HasRegularCosts ce3Net :=
    hasRegularCosts_affine ce3Net zero_lt_one le_rfl fun _ _ ↦ by simp [ce3Net]
  have hadj01 : ce3Net.graph.toSimpleGraphInclusive.Adj 0 1 :=
    toSimpleGraphInclusive_adj_of_adj (G := ce3Graph) (by decide) (by decide)
  have hbridge01 : ce3Net.graph.toSimpleGraphInclusive.IsBridge s(0, 1) := by
    rw [SimpleGraph.isBridge_iff]; intro hreach; obtain ⟨p⟩ := hreach
    have hp : ∀ (u : Fin 3),
        (ce3Net.graph.toSimpleGraphInclusive.deleteEdges {s(0, 1)}).Walk u 1 → u ≠ 0 := by
      intro u q; cases q with
      | nil => decide
      | @cons _ b _ hab _ =>
        rintro rfl
        have hb : ((0 : Fin 3) ≠ b ∧ (ce3Graph.Adj 0 b ∨ ce3Graph.Adj b 0)) ∧ b ≠ 1 := by
          simpa [ce3Net, SimpleGraph.deleteEdges_adj, Digraph.toSimpleGraphInclusive,
            SimpleGraph.fromRel_adj] using hab
        fin_cases b <;> simp [ce3Graph] at hb
    exact hp 0 p rfl
  let B01 : ce3Net.graph.toSimpleGraphInclusive.BlockVertex :=
    ⟨{0, 1}, hbridge01.isBlock_pair hadj01⟩
  let s : ↥ce3Net.origins := ⟨0, by decide⟩; let k₀ : ↥ce3Net.commodities := ⟨(0, 1), by decide⟩
  let a01 : Arc ce3Net.graph := ⟨(0, 1), by decide⟩
  let a12 : Arc ce3Net.graph := ⟨(1, 2), by decide⟩
  have harcs : ∀ a : Arc ce3Net.graph, a = a01 ∨ a = a12 := by
    rintro ⟨⟨u, v⟩, huv⟩; fin_cases u <;> fin_cases v <;> simp [ce3Net, ce3Graph] at huv <;>
      [exact Or.inl rfl; exact Or.inr rfl]
  have hunivA : (Finset.univ : Finset (Arc ce3Net.graph)) = {a01, a12} := by ext a; simp [harcs a]
  let d : ↥ce3Net.commodities → ℝ := fun _ ↦ 1
  let f : Arc ce3Net.graph → ℝ := fun a ↦ if a = a01 then 1 else 0
  let x : ↥ce3Net.origins → Arc ce3Net.graph → ℝ := fun _ a ↦ f a
  let τ : ↥ce3Net.origins → Fin 3 → ℝ := fun _ i ↦ (i.1 : ℝ)
  let y : ↥ce3Net.origins → Arc ce3Net.graph → ℝ := fun _ _ ↦ 1
  have hfeas : IsFeasibleFlow ce3Net d f x := isFeasibleFlow_iff.mpr
    ⟨fun a ↦ by simp only [f]; split_ifs <;> norm_num,
      fun _ a ↦ by simp only [x, f]; split_ifs <;> norm_num,
      fun _ ↦ by rw [univ_singleton_origin (N := ce3Net) rfl, Finset.sum_singleton], fun s' v ↦ by
        rw [singleton_origin_eq (N := ce3Net) rfl s', outFlow_def, inFlow_def, netDemand_def,
          hunivA, univ_singleton_commodity (N := ce3Net) rfl, Finset.sum_singleton,
          Finset.sum_singleton]; fin_cases v <;> simp [x, f, d, a01, a12]⟩
  have hf_unique : ∀ d' f' x', d' ∈ ce3Net.uncertainty →
      IsFeasibleFlow ce3Net d' f' x' → f' = f := by
    intro d' f' x' hd' hf'; obtain rfl : d' = d := Set.mem_singleton_iff.mp hd'
    have hc0 := hf'.flow_conservation s 0; have hc2 := hf'.flow_conservation s 2
    rw [outFlow_def, inFlow_def, netDemand_def, hunivA, univ_singleton_commodity (N := ce3Net) rfl,
      Finset.sum_singleton, Finset.sum_singleton] at hc0 hc2; simp [d, s, a01, a12] at hc0 hc2
    ext a; rw [hf'.flow_eq_sum a, univ_singleton_origin (N := ce3Net) rfl, Finset.sum_singleton]
    rcases harcs a with rfl | rfl <;> simp [f, a01, a12] <;> linarith
  have hrc_ue : ∀ s' a, ueReducedCost ce3Net f τ s' a = 0 := fun _ a ↦ by
    rw [ueReducedCost_def]; (rcases harcs a with rfl | rfl <;> simp [ce3Net, τ, a01, a12]); ring
  have hrc_so : ∀ s' a, soReducedCost ce3Net f τ s' a = 0 := fun _ a ↦ by
    have hd0 : derivWithin (ce3Net.cost a) (Set.Ici 0) (f a) = 0 := derivWithin_const_Ici 1 (f a)
    rw [soReducedCost_def, hd0]
    (rcases harcs a with rfl | rfl <;> simp [ce3Net, τ, a01, a12]); ring
  have hNbound : ∀ s' a, x s' a ≤ comFlowBound ce3Net s' a * y s' a := fun s' a ↦ by
    rw [singleton_origin_eq (N := ce3Net) rfl s', comFlowBound_def]; rcases harcs a with rfl | rfl
    · simpa [x, f, y, s, a01] using
        one_le_originDemandBound_of_mem hunc (s := s) (k₀ := k₀) rfl (Set.mem_singleton d) le_rfl
    · simpa [x, f, y, s, a01, a12] using originDemandBound_nonneg hunc s
  have hue_minlp : IsUeMinlp ce3Net (ueBigM ce3Net) (comFlowBound ce3Net) d f x τ y :=
    isUeMinlp_iff.mpr ⟨Set.mem_singleton d, hfeas, fun _ _ ↦ Optimization.isBinary_one,
      fun s' a ↦ by rw [hrc_ue s' a, sub_self, mul_zero]; exact ⟨le_rfl, le_rfl⟩, hNbound⟩
  have hso_minlp : IsSoMinlp ce3Net (soBigM ce3Net) (comFlowBound ce3Net) d f x τ y :=
    isSoMinlp_iff.mpr ⟨Set.mem_singleton d, hfeas, fun _ _ ↦ Optimization.isBinary_one,
      fun s' a ↦ by rw [hrc_so s' a, sub_self, mul_zero]; exact ⟨le_rfl, le_rfl⟩, hNbound⟩
  have hnotMem : a12 ∉ originBlockArcs ce3Net s B01 (fun _ ↦ B01) := by
    rw [mem_originBlockArcs_iff]; rintro ⟨-, B, hB, _, ha2⟩
    obtain ⟨_, -, hBk⟩ := mem_originBlocks_iff.mp hB
    rw [blocksBetween_self, Set.mem_singleton_iff] at hBk; subst hBk; simp [B01, a12] at ha2
  refine ⟨ce3Net, s, B01, fun _ ↦ B01, d, f, x, τ, y, a12, hconn, hunc, hlat, hreg,
    by simp [s, B01], fun ⟨k, hk⟩ ↦ by rcases Finset.mem_singleton.mp hk with rfl; simp [B01],
    isUeMinlpOptimal_iff.mpr ⟨hue_minlp, fun d' f' x' _ _ h' ↦ by
      rw [hf_unique d' f' x' h'.mem_uncertainty h'.feasible]⟩,
    isSoMinlpOptimal_iff.mpr ⟨hso_minlp, fun d' f' x' _ _ h' ↦ by
      rw [hf_unique d' f' x' h'.mem_uncertainty h'.feasible]⟩, hnotMem, rfl⟩

/-- **Counterexample to literal `lem:fix-vars-unreachable` (`tightening.tex:218-221`)**: a 4-node
network (`0 → 1` plus unreachable cycle `2 ↔ 3`) satisfying all four standing assumptions with
`d ∈ N.uncertainty` and a nonnegative feasible flow `(f, x)` where `2 ∉ reachableNodes N.graph 0`
yet `x s (2, 3) = 1 ≠ 0`. -/
theorem counterexample_lem_fix_vars_unreachable :
    ∃ (N : TrafficNetwork (Fin 4))
      (d : ↥N.commodities → ℝ) (f : Arc N.graph → ℝ)
      (x : ↥N.origins → Arc N.graph → ℝ) (s : ↥N.origins) (a : Arc N.graph),
      IsCommodityConnected N ∧ HasUncertaintyAssumptions N ∧
      HasContinuousLatency N ∧ HasRegularCosts N ∧
      d ∈ N.uncertainty ∧ IsFeasibleFlow N d f x ∧
      a.1.1 ∉ reachableNodes N.graph s.1 ∧ x s a = 1 := by
  have hconn : IsCommodityConnected ce4UnreachNet := isCommodityConnected_iff.mpr fun k hk ↦ by
    rcases Finset.mem_singleton.mp hk with rfl; exact ReflTransGen.single (by decide)
  let s : ↥ce4UnreachNet.origins := ⟨0, by decide⟩
  let a01 : Arc ce4UnreachNet.graph := ⟨(0, 1), by decide⟩
  let a23 : Arc ce4UnreachNet.graph := ⟨(2, 3), by decide⟩
  let a32 : Arc ce4UnreachNet.graph := ⟨(3, 2), by decide⟩
  have hunivA : (Finset.univ : Finset (Arc ce4UnreachNet.graph)) = {a01, a23, a32} := by
    ext a; simp [ce4_harcs a, a01, a23, a32]
  let d : ↥ce4UnreachNet.commodities → ℝ := fun _ ↦ 1
  let f : Arc ce4UnreachNet.graph → ℝ := fun _ ↦ 1
  let x : ↥ce4UnreachNet.origins → Arc ce4UnreachNet.graph → ℝ := fun _ _ ↦ 1
  have hfeas : IsFeasibleFlow ce4UnreachNet d f x := isFeasibleFlow_iff.mpr
    ⟨fun _ ↦ zero_le_one, fun _ _ ↦ zero_le_one,
      fun _ ↦ by rw [univ_singleton_origin (N := ce4UnreachNet) rfl, Finset.sum_singleton],
      fun s' v ↦ by
        rw [singleton_origin_eq (N := ce4UnreachNet) rfl s', outFlow_def, inFlow_def, netDemand_def,
          hunivA, univ_singleton_commodity (N := ce4UnreachNet) rfl, Finset.sum_singleton,
          Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_pair (by decide),
          Finset.sum_insert (by decide), Finset.sum_pair (by decide)]; fin_cases v <;>
          simp [x, d, a01, a23, a32]⟩
  exact ⟨ce4UnreachNet, d, f, x, s, a23, hconn,
    hasUncertainty_singleton_one ce4UnreachNet rfl, hasContinuousLatency_sumArc ce4UnreachNet rfl,
    hasRegularCosts_affine ce4UnreachNet zero_lt_one le_rfl (fun _ _ ↦ by simp [ce4UnreachNet]),
    Set.mem_singleton d, hfeas, ce4_notReach (Or.inl rfl), rfl⟩

/-- **Counterexample to literal `y^s_a = 0` in `cor:fix-vars-unreachable`
(`tightening.tex:240-241`)**: the same 4-node network satisfying all four standing assumptions
admits optimal UE and SO Big-$M$ MINLP solutions under `ueBigM`/`soBigM` and `comFlowBound` where
`a.1.1 ∉ reachableNodes N.graph s.1` yet `y s a = 1 ≠ 0`. -/
theorem counterexample_fix_y_unreachable :
    ∃ (N : TrafficNetwork (Fin 4))
      (d : ↥N.commodities → ℝ) (f : Arc N.graph → ℝ)
      (x : ↥N.origins → Arc N.graph → ℝ) (τ : ↥N.origins → Fin 4 → ℝ)
      (y : ↥N.origins → Arc N.graph → ℝ) (s : ↥N.origins) (a : Arc N.graph),
      IsCommodityConnected N ∧ HasUncertaintyAssumptions N ∧
      HasContinuousLatency N ∧ HasRegularCosts N ∧
      IsUeMinlpOptimal N (ueBigM N) (comFlowBound N) d f x τ y ∧
      IsSoMinlpOptimal N (soBigM N) (comFlowBound N) d f x τ y ∧
      a.1.1 ∉ reachableNodes N.graph s.1 ∧ y s a = 1 := by
  have hconn : IsCommodityConnected ce4UnreachNet := isCommodityConnected_iff.mpr fun k hk ↦ by
    rcases Finset.mem_singleton.mp hk with rfl; exact ReflTransGen.single (by decide)
  have hunc : HasUncertaintyAssumptions ce4UnreachNet :=
    hasUncertainty_singleton_one ce4UnreachNet rfl
  have hlat : HasContinuousLatency ce4UnreachNet := hasContinuousLatency_sumArc ce4UnreachNet rfl
  have hreg : HasRegularCosts ce4UnreachNet :=
    hasRegularCosts_affine ce4UnreachNet zero_lt_one le_rfl fun _ _ ↦ by simp [ce4UnreachNet]
  let s : ↥ce4UnreachNet.origins := ⟨0, by decide⟩
  let k₀ : ↥ce4UnreachNet.commodities := ⟨(0, 1), by decide⟩
  let a01 : Arc ce4UnreachNet.graph := ⟨(0, 1), by decide⟩
  let a23 : Arc ce4UnreachNet.graph := ⟨(2, 3), by decide⟩
  let a32 : Arc ce4UnreachNet.graph := ⟨(3, 2), by decide⟩
  have hunivA : (Finset.univ : Finset (Arc ce4UnreachNet.graph)) = {a01, a23, a32} := by
    ext a; simp [ce4_harcs a, a01, a23, a32]
  let d : ↥ce4UnreachNet.commodities → ℝ := fun _ ↦ 1
  let f : Arc ce4UnreachNet.graph → ℝ := fun a ↦ if a = a01 then 1 else 0
  let x : ↥ce4UnreachNet.origins → Arc ce4UnreachNet.graph → ℝ := fun _ a ↦ f a
  let τ : ↥ce4UnreachNet.origins → Fin 4 → ℝ := fun _ i ↦ if i = 1 ∨ i = 3 then 1 else 0
  let y : ↥ce4UnreachNet.origins → Arc ce4UnreachNet.graph → ℝ :=
    fun _ a ↦ if a = a32 then 0 else 1
  have hfeas : IsFeasibleFlow ce4UnreachNet d f x := isFeasibleFlow_iff.mpr
    ⟨fun a ↦ by simp only [f]; split_ifs <;> norm_num,
      fun _ a ↦ by simp only [x, f]; split_ifs <;> norm_num,
      fun _ ↦ by rw [univ_singleton_origin (N := ce4UnreachNet) rfl, Finset.sum_singleton],
      fun s' v ↦ by
        rw [singleton_origin_eq (N := ce4UnreachNet) rfl s', outFlow_def, inFlow_def, netDemand_def,
          hunivA, univ_singleton_commodity (N := ce4UnreachNet) rfl, Finset.sum_singleton,
          Finset.sum_singleton]; fin_cases v <;> simp [x, f, d, a01, a23, a32]⟩
  have hf_unique : ∀ d' f' x', d' ∈ ce4UnreachNet.uncertainty →
      IsFeasibleFlow ce4UnreachNet d' f' x' →
      (toAssignment ce4UnreachNet.graph (x' s)).IsAcyclic → f' = f := by
    intro d' f' x' hd' hf' hacyc; obtain rfl : d' = d := Set.mem_singleton_iff.mp hd'
    have hx23 : x' s a23 = 0 := fix_comFlow_unreachable_of_isAcyclic (fun _ ↦ zero_le_one) hf'
      hacyc (ce4_notReach (Or.inl rfl))
    have hx32 : x' s a32 = 0 := fix_comFlow_unreachable_of_isAcyclic (fun _ ↦ zero_le_one) hf'
      hacyc (ce4_notReach (Or.inr rfl))
    have hc0 := hf'.flow_conservation s 0
    rw [outFlow_def, inFlow_def, netDemand_def, hunivA,
      univ_singleton_commodity (N := ce4UnreachNet) rfl, Finset.sum_singleton,
      Finset.sum_singleton] at hc0; simp [d, s, a01, a23, a32] at hc0
    ext a; rw [hf'.flow_eq_sum a, univ_singleton_origin (N := ce4UnreachNet) rfl,
      Finset.sum_singleton]; rcases ce4_harcs a with rfl | rfl | rfl <;> simp [f, a01] <;> linarith
  have h2_ueM : (2 : ℝ) ≤ ueBigM ce4UnreachNet s a32 := by
    have hc1 : (1 : ℝ) ≤ ueArcCostBound ce4UnreachNet a32 :=
      cost_le_ueArcCostBound hreg a32 le_rfl (totalDemandBound_nonneg hunc)
    have hτ1 : (1 : ℝ) ≤ ueTauBound ce4UnreachNet := by
      rw [ueTauBound_def]; exact hc1.trans (Finset.single_le_sum (fun a _ ↦
        (hreg.pos a le_rfl).le.trans (cost_le_ueArcCostBound hreg a le_rfl
          (totalDemandBound_nonneg hunc))) (Finset.mem_univ _))
    rw [ueBigM_def]; linarith
  have h2_soM : (2 : ℝ) ≤ soBigM ce4UnreachNet s a32 := by
    have hc1 : (1 : ℝ) ≤ soArcCostBound ce4UnreachNet a32 := by
      simpa [ce4UnreachNet] using
        soMarginalCost_le_soArcCostBound hreg a32 le_rfl (totalDemandBound_nonneg hunc)
    have hτ1 : (1 : ℝ) ≤ soTauBound ce4UnreachNet := by
      rw [soTauBound_def]; exact hc1.trans (Finset.single_le_sum (fun a _ ↦ by
        have hle := soMarginalCost_le_soArcCostBound hreg a le_rfl (totalDemandBound_nonneg hunc)
        linarith [hreg.pos a le_rfl, zero_mul (derivWithin (ce4UnreachNet.cost a) (Set.Ici 0) 0)])
        (Finset.mem_univ _))
    rw [soBigM_def]; linarith
  have hNbound : ∀ s' a, x s' a ≤ comFlowBound ce4UnreachNet s' a * y s' a := fun s' a ↦ by
    rw [singleton_origin_eq (N := ce4UnreachNet) rfl s', comFlowBound_def]
    rcases ce4_harcs a with rfl | rfl | rfl
    · have h1 := one_le_originDemandBound_of_mem hunc (s := s) (k₀ := k₀) rfl
        (Set.mem_singleton d) le_rfl
      simpa [x, f, y, s, a01, a32] using h1
    · simpa [x, f, y, s, a01, a23, a32] using originDemandBound_nonneg hunc s
    · simp [x, f, y, a01, a32]
  have hy_bin : ∀ s' a, Optimization.IsBinary (y s' a) := fun _ a ↦ by
    simp only [y]; split_ifs <;> [exact Optimization.isBinary_zero; exact Optimization.isBinary_one]
  have hrc0 : ∀ a, a = a01 ∨ a = a23 → 1 + τ s a.1.1 - τ s a.1.2 = 0 := by
    rintro a (rfl | rfl) <;> simp [τ, a01, a23]
  have hue_minlp : IsUeMinlp ce4UnreachNet (ueBigM ce4UnreachNet) (comFlowBound ce4UnreachNet)
      d f x τ y := by
    refine isUeMinlp_iff.mpr ⟨Set.mem_singleton d, hfeas, hy_bin, fun s' a ↦ ?_, hNbound⟩
    have hcost1 : ce4UnreachNet.cost a (f a) = 1 := rfl
    have hs' : s' = s := singleton_origin_eq (N := ce4UnreachNet) rfl s'
    subst hs'; rw [ueReducedCost_def, hcost1]; rcases ce4_harcs a with ha | ha | ha
    · rw [ha, hrc0 a01 (Or.inl rfl)]; simp [y, a32]
    · rw [ha, hrc0 a23 (Or.inr rfl)]; simp [y, a32]
    · subst ha; simp [τ, y, a32]; linarith
  have hso_minlp : IsSoMinlp ce4UnreachNet (soBigM ce4UnreachNet) (comFlowBound ce4UnreachNet)
      d f x τ y := by
    refine isSoMinlp_iff.mpr ⟨Set.mem_singleton d, hfeas, hy_bin, fun s' a ↦ ?_, hNbound⟩
    have hcost1 : ce4UnreachNet.cost a (f a) = 1 := rfl
    have hd0 : derivWithin (ce4UnreachNet.cost a) (Set.Ici 0) (f a) = 0 :=
      derivWithin_const_Ici 1 (f a)
    have hs' : s' = s := singleton_origin_eq (N := ce4UnreachNet) rfl s'; subst hs'
    rw [soReducedCost_def, hcost1, hd0, mul_zero, add_zero]
    rcases ce4_harcs a with ha | ha | ha
    · rw [ha, hrc0 a01 (Or.inl rfl)]; simp [y, a32]
    · rw [ha, hrc0 a23 (Or.inr rfl)]; simp [y, a32]
    · subst ha; simp [τ, y, a32]; linarith
  exact ⟨ce4UnreachNet, d, f, x, τ, y, s, a23, hconn, hunc, hlat, hreg,
    isUeMinlpOptimal_iff.mpr ⟨hue_minlp, fun d' f' x' _ _ h' ↦ by
      rw [hf_unique d' f' x' h'.mem_uncertainty h'.feasible (isAcyclic_of_isUeMinlp hreg h' s)]⟩,
    isSoMinlpOptimal_iff.mpr ⟨hso_minlp, fun d' f' x' _ _ h' ↦ by
      rw [hf_unique d' f' x' h'.mem_uncertainty h'.feasible (isAcyclic_of_isSoMinlp hreg h' s)]⟩,
    ce4_notReach (Or.inl rfl), by simp [y, a23, a32]⟩

private lemma witness_Btri_isBlock :
    witnessNet.graph.toSimpleGraphInclusive.IsBlock ({0, 1, 2} : Set (Fin 4)) := by
  let Bset : Set (Fin 4) := {0, 1, 2}
  have hadj_B : ∀ ⦃u v : Fin 4⦄, u ∈ Bset → v ∈ Bset → u ≠ v →
      witnessNet.graph.toSimpleGraphInclusive.Adj u v := by
    intro u v hu hv hne; fin_cases u <;> fin_cases v <;> simp [Bset] at hu hv hne
    all_goals
      rw [witnessNet, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
      exact ⟨by decide, by decide⟩
  rw [SimpleGraph.isBlock_iff]
  have hadj_ind : ∀ u v : ↥Bset, u ≠ v →
      (witnessNet.graph.toSimpleGraphInclusive.induce Bset).Adj u v :=
    fun u v hne ↦ SimpleGraph.induce_adj.mpr (hadj_B u.2 v.2 fun h ↦ hne (Subtype.ext h))
  have hconn_B : (witnessNet.graph.toSimpleGraphInclusive.induce Bset).Connected :=
    { preconnected := fun u v ↦ if h : u = v then h ▸ .rfl else (hadj_ind u v h).reachable
      nonempty := ⟨⟨0, Or.inl rfl⟩⟩ }
  have hnocut_B : ∀ w : ↥Bset,
      ¬(witnessNet.graph.toSimpleGraphInclusive.induce Bset).IsCutVertex w := fun w hcut ↦ by
    obtain ⟨u, v, huw, hvw, -, hall⟩ :=
      SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support.mp hcut
    by_cases huv : u = v
    · subst huv; have hwu : w = u := by simpa using hall (SimpleGraph.Walk.nil (u := u))
      exact huw hwu.symm
    · have hmem := hall ((hadj_ind u v huv).toWalk)
      simp only [SimpleGraph.Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at hmem
      exact hmem.elim huw.symm hvw.symm
  refine ⟨hconn_B, hnocut_B, fun C hC_conn hC_nocut hBC ↦ ?_⟩
  by_contra hne_BC
  have h3C : (3 : Fin 4) ∈ C := by
    by_contra h3; refine hne_BC (Set.Subset.antisymm hBC fun z hz ↦ ?_)
    fin_cases z <;> [simp; simp; simp; exact False.elim (h3 hz)]
  let w2 : ↥C := ⟨2, hBC (by simp)⟩; let w0 : ↥C := ⟨0, hBC (by simp)⟩; let w3 : ↥C := ⟨3, h3C⟩
  have hw02 : w0 ≠ w2 := fun h ↦ by simp [w0, w2] at h
  have hw32 : w3 ≠ w2 := fun h ↦ by simp [w3, w2] at h
  refine hC_nocut w2 (SimpleGraph.isCutVertex_iff_exists_forall_walk_mem_support.mpr
    ⟨w0, w3, hw02, hw32, hC_conn.preconnected w0 w3, fun p ↦ ?_⟩)
  have hp_rev : ∀ (y : ↥C) (q : (witnessNet.graph.toSimpleGraphInclusive.induce C).Walk y w0),
      y = w3 → w2 ∈ q.support := fun y q hy ↦ by
    cases q with
    | nil => simp [w0, w3] at hy
    | @cons _ x _ hadj3 _ =>
      subst hy
      have hx2 : x.1 = 2 := by
        have hrel : x.1 ≠ 3 ∧ (witnessGraph.Adj 3 x.1 ∨ witnessGraph.Adj x.1 3) := by
          simpa [witnessNet, Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, ne_comm]
            using SimpleGraph.induce_adj.mp hadj3
        rcases x with ⟨xval, _⟩; fin_cases xval <;> simp [witnessGraph] at hrel ⊢
      have hx_eq : x = w2 := Subtype.ext hx2
      exact List.mem_cons_of_mem _ (hx_eq ▸ SimpleGraph.Walk.start_mem_support _)
  simpa using hp_rev w3 p.reverse rfl

/-- **Non-degenerate joint intended-domain witness (`tightening_joint_witness`)**: a 4-node network
combining a `2`-connected triangle block `B_tri = {0, 1, 2}` (`0 → 1 → 2 → 0`) and a bridge block
`B_br = {2, 3}` (`2 → 3`), non-singleton compact convex demand interval `[1, 2]`, and strictly
increasing affine BPR-type arc travel costs `c_a(z) = 1 + z`, simultaneously instantiating
`tightened_flow_bounds_ue`, `fix_comFlow_outside_blocks_path`, `cycle_elimination_ueMinlp`, and
`cycle_elimination_partitioned_ueMinlp`. -/
theorem tightening_joint_witness :
    ∃ (N : TrafficNetwork (Fin 4))
      (s : ↥N.origins) (Bs : ↥N.origins → N.graph.toSimpleGraphInclusive.BlockVertex)
      (Bt : ↥N.commodities → N.graph.toSimpleGraphInclusive.BlockVertex)
      (d : ↥N.commodities → ℝ) (f : Arc N.graph → ℝ) (x : ↥N.origins → Arc N.graph → ℝ)
      (τ : ↥N.origins → Fin 4 → ℝ) (y : ↥N.origins → Arc N.graph → ℝ)
      (a_in a_out : Arc N.graph) (c : Σ v : Fin 4, ArrowWalk N.graph.AdjHom v v),
      IsCommodityConnected N ∧ HasUncertaintyAssumptions N ∧
      HasContinuousLatency N ∧ HasRegularCosts N ∧
      N.uncertainty.Nontrivial ∧ d ∈ N.uncertainty ∧
      (∀ s' : ↥N.origins, s'.1 ∈ (Bs s' : Set (Fin 4))) ∧
      (∀ k : ↥N.commodities, k.1.2 ∈ (Bt k : Set (Fin 4))) ∧
      IsUserEquilibrium N d f x ∧
      IsUeMinlp N (ueBigM N) (comFlowBound N) d f x τ y ∧
      0 < x s a_in ∧ x s a_in ≤ tightenedComFlowBound N (Bs s) Bt d s a_in ∧
      f a_in ≤ tightenedArcFlowBound N Bs Bt d a_in ∧
      a_out ∉ originBlockArcs N s (Bs s) Bt ∧ x s a_out = 0 ∧
      IsPartitionedCycle N s (Bs s) Bt c ∧ (cycleArcs N.graph c).card = 3 ∧
      ∑ a ∈ cycleArcs N.graph c, y s a ≤ ((cycleArcs N.graph c).card : ℝ) - 1 := by
  have hconn : IsCommodityConnected witnessNet := isCommodityConnected_iff.mpr fun k hk ↦ by
    rcases Finset.mem_singleton.mp hk with rfl; exact ReflTransGen.single (by decide)
  have hunc : HasUncertaintyAssumptions witnessNet :=
    hasUncertaintyAssumptions_iff.mpr ⟨⟨fun _ ↦ 1, fun _ _ ↦ ⟨le_rfl, by norm_num⟩⟩,
      convex_pi fun _ _ ↦ convex_Icc 1 2, isCompact_univ_pi fun _ ↦ isCompact_Icc,
      fun _ hd' k ↦ zero_le_one.trans (hd' k (Set.mem_univ k)).1⟩
  have hlat : HasContinuousLatency witnessNet := hasContinuousLatency_sumArc witnessNet rfl
  have hreg : HasRegularCosts witnessNet :=
    hasRegularCosts_affine witnessNet zero_lt_one zero_le_one fun _ z ↦ by simp [witnessNet]
  have hU_nt : witnessNet.uncertainty.Nontrivial :=
    ⟨fun _ ↦ 1, fun _ _ ↦ ⟨le_rfl, by norm_num⟩, fun _ ↦ 2, fun _ _ ↦ ⟨by norm_num, le_rfl⟩,
      fun heq ↦ by have hval := congrFun heq ⟨(0, 1), by decide⟩; norm_num at hval⟩
  let Btri : witnessNet.graph.toSimpleGraphInclusive.BlockVertex :=
    ⟨{0, 1, 2}, witness_Btri_isBlock⟩
  let s : ↥witnessNet.origins := ⟨0, by decide⟩
  let k₀ : ↥witnessNet.commodities := ⟨(0, 1), by decide⟩
  let a01 : Arc witnessNet.graph := ⟨(0, 1), by decide⟩
  let a12 : Arc witnessNet.graph := ⟨(1, 2), by decide⟩
  let a20 : Arc witnessNet.graph := ⟨(2, 0), by decide⟩
  let a23 : Arc witnessNet.graph := ⟨(2, 3), by decide⟩
  have harcs : ∀ a : Arc witnessNet.graph, a = a01 ∨ a = a12 ∨ a = a20 ∨ a = a23 := by
    rintro ⟨⟨u, v⟩, huv⟩; fin_cases u <;> fin_cases v <;> simp [witnessNet, witnessGraph] at huv
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  have hunivA : (Finset.univ : Finset (Arc witnessNet.graph)) = {a01, a12, a20, a23} := by
    ext a; simp [harcs a]
  let d : ↥witnessNet.commodities → ℝ := fun _ ↦ 2
  have hd_mem : d ∈ witnessNet.uncertainty := fun _ _ ↦ ⟨by norm_num, le_rfl⟩
  let f : Arc witnessNet.graph → ℝ := fun a ↦ if a = a01 then 2 else 0
  let x : ↥witnessNet.origins → Arc witnessNet.graph → ℝ := fun _ a ↦ f a
  let τ₀ : Fin 4 → ℝ := fun i ↦ if i = 0 then 0 else if i = 1 then 3 else if i = 2 then 2 else 3
  let τ : ↥witnessNet.origins → Fin 4 → ℝ := fun _ ↦ τ₀
  have hfeas : IsFeasibleFlow witnessNet d f x := isFeasibleFlow_iff.mpr
    ⟨fun a ↦ by simp only [f]; split_ifs <;> norm_num,
      fun _ a ↦ by simp only [x, f]; split_ifs <;> norm_num,
      fun _ ↦ by rw [univ_singleton_origin (N := witnessNet) rfl, Finset.sum_singleton],
      fun s' v ↦ by
        rw [singleton_origin_eq (N := witnessNet) rfl s', outFlow_def, inFlow_def, netDemand_def,
          hunivA, univ_singleton_commodity (N := witnessNet) rfl, Finset.sum_singleton,
          Finset.sum_singleton]; fin_cases v <;> simp [x, f, d, a01, a12, a20, a23]⟩
  have hkkt : IsUeKkt witnessNet d f x τ := isUeKkt_iff.mpr ⟨hfeas, fun _ a ↦ by
    have hcost_a : witnessNet.cost a (f a) = 1 + f a := rfl
    rw [ueReducedCost_def, hcost_a]; rcases harcs a with rfl | rfl | rfl | rfl <;>
      simp [f, x, τ, τ₀, a01, a12, a20, a23] <;> norm_num⟩
  have hue : IsUserEquilibrium witnessNet d f x := isUserEquilibrium_of_isUeKkt hreg hkkt
  obtain ⟨τM, yM, hminlp⟩ :=
    exists_isUeMinlp_of_isUserEquilibrium hunc hreg (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) hd_mem hue
  let Bs : ↥witnessNet.origins → witnessNet.graph.toSimpleGraphInclusive.BlockVertex := fun _ ↦ Btri
  let Bt : ↥witnessNet.commodities → witnessNet.graph.toSimpleGraphInclusive.BlockVertex :=
    fun _ ↦ Btri
  have hsB : ∀ s' : ↥witnessNet.origins, s'.1 ∈ (Bs s' : Set (Fin 4)) := fun s' ↦ by
    rw [singleton_origin_eq (N := witnessNet) rfl s']; simp [Bs, Btri]
  have htB : ∀ k : ↥witnessNet.commodities, k.1.2 ∈ (Bt k : Set (Fin 4)) := fun ⟨k, hk⟩ ↦ by
    rcases Finset.mem_singleton.mp hk with rfl; simp [Bt, Btri]
  have hbounds := tightened_flow_bounds_ue hunc hreg hd_mem hue hsB htB
  have ha23_notMem : a23 ∉ originBlockArcs witnessNet s (Bs s) Bt := by
    rw [mem_originBlockArcs_iff]; rintro ⟨-, B, hB, _, ha2⟩
    obtain ⟨_, -, hBk⟩ := mem_originBlocks_iff.mp hB
    rw [blocksBetween_self, Set.mem_singleton_iff] at hBk; subst hBk; simp [Bs, Btri, a23] at ha2
  have hx_out : x s a23 = 0 :=
    fix_comFlow_outside_blocks_path hunc hreg (Or.inl hminlp) (hsB s) (fun k _ ↦ htB k) ha23_notMem
  let e01 : witnessNet.graph.AdjHom 0 1 := ⟨by decide⟩
  let e12 : witnessNet.graph.AdjHom 1 2 := ⟨by decide⟩
  let e20 : witnessNet.graph.AdjHom 2 0 := ⟨by decide⟩
  let c : Σ v : Fin 4, ArrowWalk witnessNet.graph.AdjHom v v :=
    ⟨0, (((ArrowWalk.nil 0).cons e01).cons e12).cons e20⟩
  have hc_cycle : c.2.IsCycle := by rw [ArrowWalk.isCycle_def]; simp [c]
  have hc_part : IsPartitionedCycle witnessNet s (Bs s) Bt c := isPartitionedCycle_iff.mpr
    ⟨hc_cycle, Btri, mem_originBlocks_iff.mpr ⟨k₀, rfl, by simp [Bs, Bt]⟩, fun w hw ↦ by
      simp [c, Btri] at hw ⊢; tauto⟩
  have hc_card : (cycleArcs witnessNet.graph c).card = 3 := by
    rw [(card_cycleArcs_eq_length hc_cycle).1]
    simp [c, ArrowWalk.arrows_cons, ArrowWalk.arrows_nil]
  exact ⟨witnessNet, s, Bs, Bt, d, f, x, τM, yM, a01, a23, c, hconn, hunc, hlat,
    hreg, hU_nt, hd_mem, hsB, htB, hue, hminlp, by simp [x, f], (hbounds.1 s a01).2,
    (hbounds.2 a01).2, ha23_notMem, hx_out, hc_part, hc_card,
    cycle_elimination_partitioned_ueMinlp hreg hminlp s hc_part⟩

end CounterexamplesAndWitness

end Papers.arxiv_2608_18708
