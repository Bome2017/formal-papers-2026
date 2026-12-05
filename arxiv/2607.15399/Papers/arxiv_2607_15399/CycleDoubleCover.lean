/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jim Geelen, "OpenAI's proof of the Cycle
   Double Cover Theorem", arXiv:2607.15399 (v1), https://arxiv.org/abs/2607.15399v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_15399.CubicUncontraction
public import Papers.arxiv_2607_15399.LinearDuality

import TauCeti.Combinatorics.Graph.Connectivity.Bridge.OfSimpleGraph

/-!
# The Cycle Double Cover Theorem

This module completes the formalization of Jim Geelen's notes *OpenAI's proof of the Cycle
Double Cover Theorem* (`arXiv:2607.15399`, `v1`) by combining:

1. loop deletion (`looplessCore`) and geometric vertex-cycle uncontraction (`cubicBlowup`) from
   `Papers.arxiv_2607_15399.CubicUncontraction`,
2. Jaeger's `8`-flow theorem (`Graph.Orientation.exists_isNowhereZeroFlow_fin3_zmod2`) from
   `PaperLib.Combinatorics.NowhereZeroFlow.Jaeger`, and
3. the `𝔽₂`-linear duality construction of feasible vertex potentials and edge-bicolourings
   (`hasEdgeBicolouring_of_cubic_of_isNowhereZeroFlow`) from
   `Papers.arxiv_2607_15399.LinearDuality`,

to prove the **Cycle Double Cover Theorem** for all finite bridgeless multigraphs, deduce the
simple-graph versions (both edge-set bridgelessness without connectedness and
`SimpleGraph.IsEdgeConnected 2`), and inhabit `SimpleGraph.CycleDoubleCoverConjecture`.

## Main declarations

* `Papers.arxiv_2607_15399.forall_not_isBridge_of_hasCycleDoubleCover`,
  `Papers.arxiv_2607_15399.hasCycleDoubleCover_of_forall_not_isBridge`,
  `Papers.arxiv_2607_15399.hasCycleDoubleCover_iff_forall_not_isBridge`,
  `Papers.arxiv_2607_15399.hasEdgeBicolouring_of_forall_not_isBridge`,
  `Papers.arxiv_2607_15399.hasEdgeBicolouring_iff_forall_not_isBridge`.
* `Papers.arxiv_2607_15399.simpleGraph_hasCycleDoubleCover_of_forall_not_isBridge_edgeSet`,
  `Papers.arxiv_2607_15399.simpleGraph_hasCycleDoubleCover_iff_forall_not_isBridge_edgeSet`,
  `Papers.arxiv_2607_15399.simpleGraph_hasCycleDoubleCover_of_forall_not_isBridge`,
  `Papers.arxiv_2607_15399.simpleGraph_hasCycleDoubleCover_of_isEdgeConnected_two`,
  `Papers.arxiv_2607_15399.simpleHasEdgeBicolouring_of_forall_not_isBridge_edgeSet`,
  `Papers.arxiv_2607_15399.simpleHasEdgeBicolouring_iff_forall_not_isBridge_edgeSet`,
  `Papers.arxiv_2607_15399.simpleHasEdgeBicolouring_of_isEdgeConnected_two`,
  `Papers.arxiv_2607_15399.cycleDoubleCoverConjecture`.
* `Papers.arxiv_2607_15399.hasCycleDoubleCover_nonCubic_looped_disconnected`,
  `Papers.arxiv_2607_15399.hasCycleDoubleCover_completeGraph_fin5`,
  `Papers.arxiv_2607_15399.not_hasCycleDoubleCover_banana_one`.

## Source correspondence

Source file: `cycle_double_cover.tex`:

* Section 1, lines 70–79 (Theorem: "Every bridgeless graph has a cycle double cover",
  edge-bicolouring equivalence, and Jaeger's 8-flow theorem assembly):
  `hasCycleDoubleCover_of_forall_not_isBridge`, `hasCycleDoubleCover_iff_forall_not_isBridge`,
  `hasEdgeBicolouring_of_forall_not_isBridge`,
  `simpleGraph_hasCycleDoubleCover_of_isEdgeConnected_two`, `cycleDoubleCoverConjecture`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_15399

open Set
open scoped Graph

universe u v

/-! ### Cycle Double Cover Theorem for Multigraphs -/

section Multigraph

variable {α : Type u} {β : Type v} {G : Graph α β}

/-- A multigraph admitting a cycle double cover has no bridges, since every bridge lies on no
cycle. -/
theorem forall_not_isBridge_of_hasCycleDoubleCover (h : HasCycleDoubleCover G) :
    ∀ e, ¬ G.IsBridge e := by
  intro e hb
  obtain ⟨ι, _, base, cyc, hcyc, hcov⟩ := (hasCycleDoubleCover_iff G).mp h
  have hpos : 0 < Nat.card {i : ι // e ∈ (cyc i).edges} := by
    rw [hcov e hb.mem_edgeSet]
    omega
  obtain ⟨⟨i, hi⟩⟩ := Nat.card_pos_iff.mp hpos
  exact hb.notMem_edges_of_isCycle (hcyc i) hi

/-- **Cycle Double Cover Theorem (Multigraph Form)**: every finite bridgeless multigraph admits a
cycle double cover. -/
theorem hasCycleDoubleCover_of_forall_not_isBridge [Finite V(G)] [Finite E(G)]
    (hbr : ∀ e, ¬ G.IsBridge e) : HasCycleDoubleCover G := by
  let H := cubicBlowup (looplessCore G)
  have hbrCore : ∀ e, ¬ (looplessCore G).IsBridge e := looplessCore_not_isBridge hbr
  have hcub : ∀ x ∈ V(H), H.degree x = 3 :=
    cubicBlowup_degree_eq_three (looplessCore_loopless G) hbrCore
  have hbrH : ∀ e, ¬ H.IsBridge e := cubicBlowup_not_isBridge hbrCore
  let o : H.Orientation := Graph.Orientation.ofEdgeEnds H
  obtain ⟨f, hf⟩ := o.exists_isNowhereZeroFlow_fin3_zmod2 hbrH
  exact hasCycleDoubleCover_of_hasEdgeBicolouring_cubicBlowup_looplessCore <|
    hasEdgeBicolouring_of_cubic_of_isNowhereZeroFlow hcub hf

/-- A finite multigraph admits a cycle double cover if and only if it is bridgeless. -/
theorem hasCycleDoubleCover_iff_forall_not_isBridge [Finite V(G)] [Finite E(G)] :
    HasCycleDoubleCover G ↔ ∀ e, ¬ G.IsBridge e :=
  ⟨forall_not_isBridge_of_hasCycleDoubleCover, hasCycleDoubleCover_of_forall_not_isBridge⟩

/-- Every finite bridgeless multigraph admits an edge-bicolouring. -/
theorem hasEdgeBicolouring_of_forall_not_isBridge [Finite V(G)] [Finite E(G)]
    (hbr : ∀ e, ¬ G.IsBridge e) : HasEdgeBicolouring G :=
  (hasEdgeBicolouring_iff_hasCycleDoubleCover (G := G)).mpr
    (hasCycleDoubleCover_of_forall_not_isBridge hbr)

/-- A finite multigraph admits an edge-bicolouring if and only if it is bridgeless. -/
theorem hasEdgeBicolouring_iff_forall_not_isBridge [Finite V(G)] [Finite E(G)] :
    HasEdgeBicolouring G ↔ ∀ e, ¬ G.IsBridge e :=
  (hasEdgeBicolouring_iff_hasCycleDoubleCover (G := G)).trans
    hasCycleDoubleCover_iff_forall_not_isBridge

end Multigraph

/-! ### Cycle Double Cover Theorem for Simple Graphs -/

section SimpleGraph

variable {V : Type u}

/-- **Cycle Double Cover Theorem (Simple-Graph Actual-Bridge Form)**: every finite simple graph
whose actual edges are non-bridges admits a cycle double cover (even when disconnected). -/
theorem simpleGraph_hasCycleDoubleCover_of_forall_not_isBridge_edgeSet [Finite V]
    {G : SimpleGraph V} (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) :
    G.HasCycleDoubleCover := by
  rw [← hasCycleDoubleCover_ofSimpleGraph_iff]
  refine hasCycleDoubleCover_of_forall_not_isBridge fun e he ↦ ?_
  obtain ⟨he_mem, he_br⟩ := Graph.isBridge_ofSimpleGraph_iff.mp he
  exact hbr e he_mem he_br

/-- A finite simple graph admits a cycle double cover if and only if none of its actual edges is
a bridge. -/
theorem simpleGraph_hasCycleDoubleCover_iff_forall_not_isBridge_edgeSet [Finite V]
    (G : SimpleGraph V) :
    G.HasCycleDoubleCover ↔ ∀ e ∈ G.edgeSet, ¬ G.IsBridge e := by
  rw [← hasCycleDoubleCover_ofSimpleGraph_iff, hasCycleDoubleCover_iff_forall_not_isBridge]
  simp only [Graph.isBridge_ofSimpleGraph_iff, not_and]

/-- Every finite simple graph with no `SimpleGraph.IsBridge` admits a cycle double cover. -/
theorem simpleGraph_hasCycleDoubleCover_of_forall_not_isBridge [Finite V]
    {G : SimpleGraph V} (hbr : ∀ e, ¬ G.IsBridge e) : G.HasCycleDoubleCover :=
  simpleGraph_hasCycleDoubleCover_of_forall_not_isBridge_edgeSet fun e _ ↦ hbr e

/-- Every finite `2`-edge-connected simple graph admits a cycle double cover. -/
theorem simpleGraph_hasCycleDoubleCover_of_isEdgeConnected_two [Finite V]
    {G : SimpleGraph V} (hconn : G.IsEdgeConnected 2) : G.HasCycleDoubleCover :=
  simpleGraph_hasCycleDoubleCover_of_forall_not_isBridge
    (SimpleGraph.isEdgeConnected_two_iff_forall_not_isBridge.mp hconn)

/-- Every finite simple graph whose actual edges are non-bridges admits an edge-bicolouring. -/
theorem simpleHasEdgeBicolouring_of_forall_not_isBridge_edgeSet [Finite V]
    {G : SimpleGraph V} (hbr : ∀ e ∈ G.edgeSet, ¬ G.IsBridge e) :
    SimpleHasEdgeBicolouring G :=
  (simpleHasEdgeBicolouring_iff_hasCycleDoubleCover G).mpr
    (simpleGraph_hasCycleDoubleCover_of_forall_not_isBridge_edgeSet hbr)

/-- A finite simple graph admits an edge-bicolouring if and only if none of its actual edges is
a bridge. -/
theorem simpleHasEdgeBicolouring_iff_forall_not_isBridge_edgeSet [Finite V]
    (G : SimpleGraph V) :
    SimpleHasEdgeBicolouring G ↔ ∀ e ∈ G.edgeSet, ¬ G.IsBridge e :=
  (simpleHasEdgeBicolouring_iff_hasCycleDoubleCover G).trans
    (simpleGraph_hasCycleDoubleCover_iff_forall_not_isBridge_edgeSet G)

/-- Every finite `2`-edge-connected simple graph admits an edge-bicolouring. -/
theorem simpleHasEdgeBicolouring_of_isEdgeConnected_two [Finite V]
    {G : SimpleGraph V} (hconn : G.IsEdgeConnected 2) : SimpleHasEdgeBicolouring G :=
  (simpleHasEdgeBicolouring_iff_hasCycleDoubleCover G).mpr
    (simpleGraph_hasCycleDoubleCover_of_isEdgeConnected_two hconn)

/-- **Cycle Double Cover Theorem (`SimpleGraph.CycleDoubleCoverConjecture`)**: every finite
`2`-edge-connected simple graph admits a cycle double cover. -/
theorem cycleDoubleCoverConjecture : SimpleGraph.CycleDoubleCoverConjecture := by
  rw [SimpleGraph.cycleDoubleCoverConjecture_def]
  exact fun _ hconn ↦ simpleGraph_hasCycleDoubleCover_of_isEdgeConnected_two hconn

end SimpleGraph

/-! ### Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private def nonCubicLoopedMultigraph : Graph (Fin 3) (Fin 4) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u v := match e with
    | 0 => u = 0 ∧ v = 0
    | 1 => (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
    | 2 => (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0)
    | 3 => u = 2 ∧ v = 2
  isLink_symm e _ :=
    { symm := by
        intro u v h
        fin_cases e
        · exact ⟨h.2, h.1⟩
        · exact h.elim (fun h ↦ .inr ⟨h.2, h.1⟩) (fun h ↦ .inl ⟨h.2, h.1⟩)
        · exact h.elim (fun h ↦ .inr ⟨h.2, h.1⟩) (fun h ↦ .inl ⟨h.2, h.1⟩)
        · exact ⟨h.2, h.1⟩ }
  eq_or_eq_of_isLink_of_isLink e u v x y huv hxy := by
    fin_cases e
    · obtain ⟨rfl, rfl⟩ := huv; obtain ⟨rfl, rfl⟩ := hxy; exact .inl rfl
    · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp
    · rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp
    · obtain ⟨rfl, rfl⟩ := huv; obtain ⟨rfl, rfl⟩ := hxy; exact .inl rfl
  edge_mem_iff_exists_isLink e := by
    refine ⟨fun _ ↦ ?_, fun _ ↦ mem_univ e⟩
    fin_cases e
    · exact ⟨0, 0, rfl, rfl⟩
    · exact ⟨0, 1, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨0, 1, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨2, 2, rfl, rfl⟩
  left_mem_of_isLink _ _ _ _ := mem_univ _

private theorem nonCubicLoopedMultigraph_isLoopAt_zero :
    nonCubicLoopedMultigraph.IsLoopAt 0 0 :=
  ⟨rfl, rfl⟩

private theorem nonCubicLoopedMultigraph_isLoopAt_three :
    nonCubicLoopedMultigraph.IsLoopAt 3 2 :=
  ⟨rfl, rfl⟩

private theorem nonCubicLoopedMultigraph_isLink_mem {e : Fin 4} {u v : Fin 3}
    (h : nonCubicLoopedMultigraph.IsLink e u v) : (u = 2 ↔ v = 2) := by
  fin_cases e
  · obtain ⟨rfl, rfl⟩ := h; simp
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  · obtain ⟨rfl, rfl⟩ := h; simp

/-- Positive intended-domain witness on a disconnected, looped, non-cubic, bridgeless multigraph
(vertex `0` has a loop and two parallel links to `1`, so degree `4`; vertex `1` has degree `2`;
vertex `2` is an isolated component with a loop, so degree `2`): exhibits
`HasEdgeBicolouring` and `HasCycleDoubleCover` via the multigraph theorems. -/
theorem hasCycleDoubleCover_nonCubic_looped_disconnected :
    ∃ G : Graph (Fin 3) (Fin 4),
      V(G).Nonempty ∧ (∃ v e, G.IsLoopAt e v) ∧ (∃ u w : Fin 3, u ≠ w ∧ ¬ G.Reachable u w) ∧
        (∀ v ∈ V(G), G.degree v ≠ 3) ∧ (∀ e, ¬ G.IsBridge e) ∧
        HasEdgeBicolouring G ∧ HasCycleDoubleCover G := by
  let G := nonCubicLoopedMultigraph
  have hloop0 : G.IsLoopAt 0 0 := nonCubicLoopedMultigraph_isLoopAt_zero
  have hloop3 : G.IsLoopAt 3 2 := nonCubicLoopedMultigraph_isLoopAt_three
  have hreach : ¬ G.Reachable 0 2 := by
    intro hr
    obtain ⟨_, ⟨w⟩⟩ := Graph.reachable_def.mp hr
    have h2 : ∀ {x y : Fin 3}, G.Walk x y → (x = 2 ↔ y = 2) := by
      intro x y p
      induction p with
      | nil => rfl
      | cons _ hlink _ ih => exact (nonCubicLoopedMultigraph_isLink_mem hlink).trans ih
    have h02 := (h2 w).mpr rfl
    exact absurd h02 (by decide)
  have hdeg : ∀ v ∈ V(G), G.degree v ≠ 3 := by
    have hinc0 : G.incidenceSet 0 = {0, 1, 2} := by
      ext e; fin_cases e <;> simp [G, nonCubicLoopedMultigraph, Graph.Inc]
    have hloopSet0 : G.loopSet 0 = {0} := by
      ext e; fin_cases e <;> simp [G, nonCubicLoopedMultigraph, Graph.IsLoopAt]
    have hinc1 : G.incidenceSet 1 = {1, 2} := by
      ext e; fin_cases e <;> simp [G, nonCubicLoopedMultigraph, Graph.Inc]
    have hloopSet1 : G.loopSet 1 = ∅ := by
      ext e; fin_cases e <;> simp [G, nonCubicLoopedMultigraph, Graph.IsLoopAt]
    have hinc2 : G.incidenceSet 2 = {3} := by
      ext e; fin_cases e <;> simp [G, nonCubicLoopedMultigraph, Graph.Inc]
    have hloopSet2 : G.loopSet 2 = {3} := by
      ext e; fin_cases e <;> simp [G, nonCubicLoopedMultigraph, Graph.IsLoopAt]
    have hsdiff0 : ({0, 1, 2} : Set (Fin 4)) \ {0} = {1, 2} := by
      ext e; fin_cases e <;> simp
    have hsdiff1 : ({1, 2} : Set (Fin 4)) \ ∅ = {1, 2} := sdiff_empty
    have hsdiff2 : ({3} : Set (Fin 4)) \ {3} = ∅ := Set.sdiff_self
    have h0 : G.degree 0 ≠ 3 := by
      rw [G.degree_eq_nonloopIncidenceCount_add_two_mul (G.finite_incidenceSet 0),
        G.nonloopIncidenceCount_def, hinc0, hloopSet0, hsdiff0,
        Set.ncard_pair (by decide : (1 : Fin 4) ≠ 2), Set.ncard_singleton]
      decide
    have h1 : G.degree 1 ≠ 3 := by
      rw [G.degree_eq_nonloopIncidenceCount_add_two_mul (G.finite_incidenceSet 1),
        G.nonloopIncidenceCount_def, hinc1, hloopSet1, hsdiff1,
        Set.ncard_pair (by decide : (1 : Fin 4) ≠ 2), Set.ncard_empty]
      decide
    have h2 : G.degree 2 ≠ 3 := by
      rw [G.degree_eq_nonloopIncidenceCount_add_two_mul (G.finite_incidenceSet 2),
        G.nonloopIncidenceCount_def, hinc2, hloopSet2, hsdiff2,
        Set.ncard_empty, Set.ncard_singleton]
      decide
    intro v _
    fin_cases v
    · exact h0
    · exact h1
    · exact h2
  have hbr : ∀ e, ¬ G.IsBridge e := by
    intro e hb
    obtain ⟨S, hS⟩ := Graph.isEdgeCut_iff.mp hb.isEdgeCut_singleton
    fin_cases e
    · exact hloop0.notMem_edgeCut (hS ▸ mem_singleton 0)
    · have h1 : G.IsLink 1 0 1 := .inl ⟨rfl, rfl⟩
      have h2 : G.IsLink 2 0 1 := .inl ⟨rfl, rfl⟩
      exact h1.not_isBridge_of_isLink_of_ne h2 (by decide) hb
    · have h1 : G.IsLink 1 0 1 := .inl ⟨rfl, rfl⟩
      have h2 : G.IsLink 2 0 1 := .inl ⟨rfl, rfl⟩
      exact h2.not_isBridge_of_isLink_of_ne h1 (by decide) hb
    · exact hloop3.notMem_edgeCut (hS ▸ mem_singleton 3)
  exact ⟨G, ⟨0, mem_univ _⟩, ⟨0, 0, hloop0⟩, ⟨0, 2, by decide, hreach⟩, hdeg, hbr,
    hasEdgeBicolouring_of_forall_not_isBridge hbr,
    hasCycleDoubleCover_of_forall_not_isBridge hbr⟩

/-- Positive intended-domain witness on the non-planar 4-regular complete graph `K_5`:
`(⊤ : SimpleGraph (Fin 5))` is `2`-edge-connected and admits both a `SimpleHasEdgeBicolouring`
and a `SimpleGraph.HasCycleDoubleCover`. -/
theorem hasCycleDoubleCover_completeGraph_fin5 :
    let K5 : SimpleGraph (Fin 5) := ⊤
    K5.IsEdgeConnected 2 ∧ (∀ v : Fin 5, K5.degree v = 4) ∧
      SimpleHasEdgeBicolouring K5 ∧ K5.HasCycleDoubleCover := by
  dsimp only
  let K5 : SimpleGraph (Fin 5) := ⊤
  have h2 : K5.IsEdgeConnected 2 := by
    rw [SimpleGraph.isEdgeConnected_two_iff_forall_preconnected]
    intro e x y
    by_cases hxy : x = y
    · subst hxy; rfl
    · by_cases he : s(x, y) = e
      · have h3 : ∀ a b : Fin 5, ∃ c : Fin 5, c ≠ a ∧ c ≠ b := by decide
        obtain ⟨w, hwx, hwy⟩ := h3 x y
        have hxw_ne : s(x, w) ≠ e := fun h ↦ by
          have hsym := h.trans he.symm
          rcases Sym2.eq_iff.mp hsym with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hwy h2
          · exact hxy h1
        have hwy_ne : s(w, y) ≠ e := fun h ↦ by
          have hsym := h.trans he.symm
          rcases Sym2.eq_iff.mp hsym with ⟨h1, _⟩ | ⟨h1, _⟩
          · exact hwx h1
          · exact hwy h1
        have h1 : (K5.deleteEdges {e}).Adj x w :=
          SimpleGraph.deleteEdges_adj.mpr ⟨hwx.symm, hxw_ne⟩
        have h2' : (K5.deleteEdges {e}).Adj w y :=
          SimpleGraph.deleteEdges_adj.mpr ⟨hwy, hwy_ne⟩
        exact h1.reachable.trans h2'.reachable
      · exact SimpleGraph.Adj.reachable (SimpleGraph.deleteEdges_adj.mpr ⟨hxy, he⟩)
  have hdeg : ∀ v : Fin 5, K5.degree v = 4 := by
    intro v
    simp [K5]
  exact ⟨h2, hdeg, simpleHasEdgeBicolouring_of_isEdgeConnected_two h2,
    simpleGraph_hasCycleDoubleCover_of_isEdgeConnected_two h2⟩

/-- Negative sharpness witness on the single-edge bridge multigraph `B_1`: exhibits a bridge and
shows `B_1` admits neither an edge-bicolouring nor a cycle double cover. -/
theorem not_hasCycleDoubleCover_banana_one :
    let G := Graph.banana false true (Set.univ : Set (Fin 1))
    G.IsBridge (0 : Fin 1) ∧ ¬ HasEdgeBicolouring G ∧ ¬ HasCycleDoubleCover G := by
  dsimp only
  let G := Graph.banana false true (Set.univ : Set (Fin 1))
  have _ : Finite V(G) := inferInstance
  have _ : Finite E(G) := inferInstance
  have huniv : (Set.univ : Set (Fin 1)) = {0} := by ext i; fin_cases i; simp
  have hb : G.IsBridge 0 := by
    dsimp [G]
    rw [huniv]
    exact Graph.isBridge_banana_singleton Bool.false_ne_true 0
  have hnot_cdc : ¬ HasCycleDoubleCover G := fun h ↦
    forall_not_isBridge_of_hasCycleDoubleCover h 0 hb
  have hnot_bic : ¬ HasEdgeBicolouring G := fun h ↦
    hnot_cdc ((hasEdgeBicolouring_iff_hasCycleDoubleCover (G := G)).mp h)
  exact ⟨hb, hnot_bic, hnot_cdc⟩

end Witnesses

end Papers.arxiv_2607_15399
