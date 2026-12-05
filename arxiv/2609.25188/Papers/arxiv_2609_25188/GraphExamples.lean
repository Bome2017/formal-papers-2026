module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Arrighi, Marin Costes, Luidnel
   Maignan, "Causal graph rewriting", arXiv:2609.25188 (v1), https://arxiv.org/abs/2609.25188v1.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2609_25188.BlockDecomposition
public import Papers.arxiv_2609_25188.Graphs

/-!
# Concrete Causal Port Graphs, Non-Graph Counterexamples, and Infinite Line Families

This module formalizes the concrete graph examples, non-graph counterexamples, induced-subgraph
splitting, and closed family of one-dimensional line graphs from Section 3.1 of Pablo Arrighi,
Marin Costes, and Luidnel Maignan, *Causal graph rewriting* (`arXiv:2609.25188v1`), under standard
Lean axioms.

## Main declarations and source correspondence

* Two-port alphabet (`\pi = \{l, r\}`): `Port2`, `Port2.swap`, `Port2.swap_involutive`.
* Example 3.1 (`\label{ex:first graph}`, `main.tex` lines 1031–1044, `figs/first_graph.png`):
  `firstGraph`, `firstGraph_internal`, `firstGraph_border`, `firstGraph_edges`, `firstGraph_past`,
  `firstGraph_posSet_past`.
* Figure 6(a)(b)(c) (`\label{fig: not a graph}`, `main.tex` lines 1053–1087,
  `figs/not_a_graph_{0,1,3}.png`): `nonGraphPortOversaturated`, `nonGraphDuplicatePos`,
  `nonGraphBorderToBorder`, and their well-formedness/failure theorems.
* Example 3.2 (`\label{ex:splitting a graph}`, `main.tex` lines 1169–1180,
  `figs/split_graph_{1,2}.png`): `firstGraph_inducePos_compl_three_six`,
  `firstGraph_split_three_six`, `firstGraph_inducePos_three_six_internal`,
  `firstGraph_inducePos_three_six_border`.
* Example 3.3 (`\label{ex:PS---sshift}`, `main.tex` lines 1287–1290):
  `IsStandardLineGraph`, `infiniteLineGraphs`, `psClosedFamily`, `isClosedFamily_psClosedFamily`,
  `alternatingLineGraph`, `firstGraph_mem_psClosedFamily`, structural port/neighbour invariants,
  and local past-vertex rewriting `flipPastVertex` with `flipPastVertex_mem_psClosedFamily`.
-/

public section

namespace Papers.arxiv_2609_25188

open Digraph Digraph.PortGraph Function Relation

/-! ### 1. Two-Port Alphabet `Port2` -/

/-- Two-element spatial port alphabet `{l, r}` representing left and right ports at a vertex. -/
inductive Port2 : Type | l | r deriving DecidableEq

/-- Explicit finite-type enumeration `{.l, .r}` of `Port2`. -/
instance Port2.instFintype : Fintype Port2 := ⟨{.l, .r}, fun p ↦ by cases p <;> simp⟩

namespace Port2

/-- Involutive map exchanging the left port `.l` and right port `.r`. -/
def swap : Port2 → Port2 | .l => .r | .r => .l
theorem swap_def : swap = fun | .l => .r | .r => .l := by rfl
@[simp, grind =] theorem swap_l : swap .l = .r := by rfl
@[simp, grind =] theorem swap_r : swap .r = .l := by rfl
@[simp, grind =] theorem swap_swap (p : Port2) : swap (swap p) = p := by cases p <;> rfl
theorem swap_involutive : Involutive swap := swap_swap
@[simp] theorem swap_ne_self (p : Port2) : swap p ≠ p := by cases p <;> decide
@[simp] theorem self_ne_swap (p : Port2) : p ≠ swap p := (swap_ne_self p).symm
theorem ne_iff_eq_swap {p q : Port2} : p ≠ q ↔ p = swap q := by cases p <;> cases q <;> decide
@[simp] theorem card : Fintype.card Port2 = 2 := by decide

end Port2

private lemma state_mk_apply {X Pi Sigma : Type*} (P : PortGraph (Name X) Pi Sigma)
    (hP : IsCausalGraph P) (u : Name X) :
    CausalGraph.state ⟨P, hP⟩ u = P.state u :=
  congrFun (CausalGraph.state_def ⟨P, hP⟩) u

private lemma toNameEquiv_mk {X : Type*} (R : Renaming X) (t : ℤ) (x : X) :
    R.toNameEquiv ⟨t, x⟩ = ⟨t + R.timeOffset x, R.posEquiv x⟩ := by ext <;> simp

private lemma toNameEquiv_symm_mk {X : Type*} (R : Renaming X) (t : ℤ) (y : X) :
    R.toNameEquiv.symm ⟨t, y⟩ = ⟨t - R.timeOffset (R.posEquiv.symm y), R.posEquiv.symm y⟩ := by
  rw [Equiv.symm_apply_eq]; ext <;> simp

private lemma mapEquiv_portRef_mk {V W Pi : Type*} (e : V ≃ W) (v : V) (p : Pi) :
    PortRef.mapEquiv e ⟨v, p⟩ = ⟨e v, p⟩ := PortRef.mapEquiv_apply e ⟨v, p⟩

private lemma acyclic_and_chainFinite_of_bipartite {V : Type*} {D : Digraph V} (P : V → Prop)
    (hstep : ∀ u v, D.Adj u v → P u ∧ ¬ P v) : D.IsAcyclic ∧ D.IsChainFinite := by
  have hacyc : D.IsAcyclic := fun u hu ↦ by
    rcases TransGen.head'_iff.mp hu with ⟨b, hub, _⟩
    rcases TransGen.tail'_iff.mp hu with ⟨c, _, hcu⟩
    exact (hstep c u hcu).2 (hstep u b hub).1
  exact ⟨hacyc, (isChainFinite_iff_no_infinite_walk hacyc).mpr
    ⟨fun ⟨f, hf⟩ ↦ (hstep _ _ (hf 0)).2 (hstep _ _ (hf 1)).1,
     fun ⟨f, hf⟩ ↦ (hstep _ _ (hf 1)).2 (hstep _ _ (hf 0)).1⟩⟩

private lemma acyclic_and_chainFinite_of_rank {V : Type*} {D : Digraph V} (r : V → ℕ)
    (hmax : ∀ v, r v ≤ 3) (hstep : ∀ u v, D.Adj u v → r u < r v) :
    D.IsAcyclic ∧ D.IsChainFinite := by
  have htr : ∀ {u v : V}, TransGen D.Adj u v → r u < r v := fun huv ↦ by
    induction huv with | single h => exact hstep _ _ h | tail _ h ih => exact ih.trans (hstep _ _ h)
  have hacyc : D.IsAcyclic := fun u hu ↦ Nat.lt_irrefl _ (htr hu)
  refine ⟨hacyc, (isChainFinite_iff_no_infinite_walk hacyc).mpr ⟨?_, ?_⟩⟩ <;>
    · rintro ⟨f, hf⟩; have := hstep _ _ (hf 0); have := hstep _ _ (hf 1)
      have := hstep _ _ (hf 2); have := hstep _ _ (hf 3)
      have := hmax (f 4); have := hmax (f 0); simp only [Nat.reduceAdd] at *; omega

private lemma causalGraph_ext_of_internal_edges {X Pi Sigma : Type*}
    {G H : CausalGraph X Pi Sigma} (hI : G.internal = H.internal) (hE : G.edges = H.edges)
    (hS : ∀ z ∈ G.internal, G.state z = H.state z) : G = H :=
  CausalGraph.ext hI (Set.ext fun z ↦ by rw [G.mem_border_iff, H.mem_border_iff, hI, hE]) hE hS

private lemma induce_eq_of_inter_eq {X Pi Sigma : Type*} (G : CausalGraph X Pi Sigma)
    {U W : Set (Name X)} (hIW : G.internal ∩ U = G.internal ∩ W) : G.induce U = G.induce W :=
  causalGraph_ext_of_internal_edges (by rw [G.induce_internal, G.induce_internal, hIW])
    (by rw [G.induce_edges, G.induce_edges, hIW]) fun z hz ↦ by
      rw [G.induce_internal] at hz
      rw [G.induce_state_of_mem U hz, G.induce_state_of_mem W (hIW ▸ hz)]

/-! ### 2. Concrete Particle Causal Graph (`firstGraph`) -/

private def firstPortGraph : PortGraph (Name ℤ) Port2 ParticleState where
  internal := {⟨1, 2⟩, ⟨2, 3⟩, ⟨1, 4⟩, ⟨1, 5⟩, ⟨1, 6⟩}
  border := {⟨1, 1⟩, ⟨1, 7⟩}
  edges := {(⟨⟨1, 1⟩, .r⟩, ⟨⟨1, 2⟩, .l⟩), (⟨⟨1, 2⟩, .r⟩, ⟨⟨2, 3⟩, .l⟩),
    (⟨⟨1, 4⟩, .l⟩, ⟨⟨2, 3⟩, .r⟩), (⟨⟨1, 5⟩, .l⟩, ⟨⟨1, 4⟩, .r⟩),
    (⟨⟨1, 5⟩, .r⟩, ⟨⟨1, 6⟩, .l⟩), (⟨⟨1, 7⟩, .l⟩, ⟨⟨1, 6⟩, .r⟩)}
  state u :=
    if u = ⟨1, 2⟩ ∨ u = ⟨1, 4⟩ ∨ u = ⟨1, 5⟩ then some (false, false)
    else if u = ⟨1, 6⟩ then some (true, false)
    else if u = ⟨2, 3⟩ then some (false, true) else none

private lemma isCausalGraph_firstPortGraph : IsCausalGraph firstPortGraph := by
  have hb := acyclic_and_chainFinite_of_rank (D := firstPortGraph.toDigraph)
    (fun u : Name ℤ ↦ if u.pos = 3 then 2 else if u.pos % 2 = 0 then 1 else 0)
    (fun u ↦ by split_ifs <;> omega)
    fun u v h ↦ by
      rw [PortGraph.toDigraph_adj, PortGraph.adj_iff] at h
      rcases h with ⟨_, _, h | h | h | h | h | h⟩ <;> cases h <;> decide
  refine { state_none := fun u hu ↦ by
             simp only [firstPortGraph, Set.mem_insert_iff, Set.mem_singleton_iff] at hu ⊢
             split_ifs <;> tauto,
           disjoint_internal_border := Set.disjoint_left.mpr fun u hu hB ↦ by
             rcases hu with rfl | rfl | rfl | rfl | rfl <;> simp [firstPortGraph] at hB,
           edges_mem_verts := fun e he ↦ by
             rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;>
               simp [PortGraph.verts_def, firstPortGraph],
           edges_not_both_border := fun e he ↦ by
             rcases he with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [firstPortGraph],
           border_attached := fun u hu ↦ by
             rcases hu with rfl | rfl
             · exact ⟨(⟨⟨1, 1⟩, .r⟩, ⟨⟨1, 2⟩, .l⟩), by simp [firstPortGraph], Or.inl rfl⟩
             · exact ⟨(⟨⟨1, 7⟩, .l⟩, ⟨⟨1, 6⟩, .r⟩), by simp [firstPortGraph], Or.inl rfl⟩,
           port_saturated := fun e₁ he₁ e₂ he₂ ↦ by
             rcases he₁ with rfl | rfl | rfl | rfl | rfl | rfl <;>
               rcases he₂ with rfl | rfl | rfl | rfl | rfl | rfl <;> simp,
           acyclic := hb.1, unique_pos := fun u hu v hv hp ↦ ?_, chainFinite := hb.2 }
  simp only [PortGraph.verts_def, firstPortGraph, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hu hv
  rcases hu with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;>
    rcases hv with (rfl | rfl | rfl | rfl | rfl) | (rfl | rfl) <;>
    first | rfl | simp at hp

/-- Concrete seven-vertex particle-system causal graph on positions `1` through `7`, with internal
vertices `{1.2, 2.3, 1.4, 1.5, 1.6}` and border vertices `{1.1, 1.7}`. -/
def firstGraph : CausalGraph ℤ Port2 ParticleState := ⟨firstPortGraph, isCausalGraph_firstPortGraph⟩

@[simp, grind =] theorem firstGraph_internal :
    firstGraph.internal = {⟨1, 2⟩, ⟨2, 3⟩, ⟨1, 4⟩, ⟨1, 5⟩, ⟨1, 6⟩} := by
  rw [CausalGraph.internal_def]; rfl
@[simp, grind =] theorem firstGraph_border : firstGraph.border = {⟨1, 1⟩, ⟨1, 7⟩} := by
  rw [CausalGraph.border_def]; rfl
@[simp, grind =] theorem firstGraph_edges : firstGraph.edges =
    {(⟨⟨1, 1⟩, .r⟩, ⟨⟨1, 2⟩, .l⟩), (⟨⟨1, 2⟩, .r⟩, ⟨⟨2, 3⟩, .l⟩),
     (⟨⟨1, 4⟩, .l⟩, ⟨⟨2, 3⟩, .r⟩), (⟨⟨1, 5⟩, .l⟩, ⟨⟨1, 4⟩, .r⟩),
     (⟨⟨1, 5⟩, .r⟩, ⟨⟨1, 6⟩, .l⟩), (⟨⟨1, 7⟩, .l⟩, ⟨⟨1, 6⟩, .r⟩)} := by
  rw [CausalGraph.edges_def]; rfl

@[simp, grind =] theorem firstGraph_state_1_2 : firstGraph.state ⟨1, 2⟩ = some (false, false) := by
  rw [firstGraph, state_mk_apply]; simp [firstPortGraph]
@[simp, grind =] theorem firstGraph_state_2_3 : firstGraph.state ⟨2, 3⟩ = some (false, true) := by
  rw [firstGraph, state_mk_apply]; simp [firstPortGraph]
@[simp, grind =] theorem firstGraph_state_1_4 : firstGraph.state ⟨1, 4⟩ = some (false, false) := by
  rw [firstGraph, state_mk_apply]; simp [firstPortGraph]
@[simp, grind =] theorem firstGraph_state_1_5 : firstGraph.state ⟨1, 5⟩ = some (false, false) := by
  rw [firstGraph, state_mk_apply]; simp [firstPortGraph]
@[simp, grind =] theorem firstGraph_state_1_6 : firstGraph.state ⟨1, 6⟩ = some (true, false) := by
  rw [firstGraph, state_mk_apply]; simp [firstPortGraph]

theorem firstGraph_posSet_internal :
    Name.posSet firstGraph.internal = {2, 3, 4, 5, 6} := by simp [firstGraph_internal]

/-- Past (source-internal) vertex set `{1.5}` of `firstGraph`. -/
@[simp] theorem firstGraph_past : firstGraph.past = {⟨1, 5⟩} := by
  ext u; rw [CausalGraph.mem_past_iff, firstGraph_internal]
  simp only [CausalGraph.adj_iff, firstGraph_edges, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨rfl | rfl | rfl | rfl | rfl, hno⟩
    · exact absurd ⟨.r, .l, Or.inl rfl⟩ (hno ⟨1, 1⟩)
    · exact absurd ⟨.r, .l, Or.inr (Or.inl rfl)⟩ (hno ⟨1, 2⟩)
    · exact absurd ⟨.l, .r, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩ (hno ⟨1, 5⟩)
    · rfl
    · exact absurd ⟨.r, .l, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))⟩ (hno ⟨1, 5⟩)
  · rintro rfl
    exact ⟨Or.inr (Or.inr (Or.inr (Or.inl rfl))), fun _ ⟨_, _, h⟩ ↦ by
      rcases h with h | h | h | h | h | h <;> cases h⟩

/-- Spatial position `{5}` of the past vertices of `firstGraph`. -/
theorem firstGraph_posSet_past : Name.posSet firstGraph.past = {5} := by
  simp [firstGraph_past]

/-! ### 3. Non-Graph Counterexamples -/

/-- Raw port graph where port `.r` of vertex `⟨t, x⟩` is oversaturated by two outgoing edges to
`⟨⟨t, y⟩, .r⟩` and `⟨⟨t, z⟩, .l⟩`. -/
def nonGraphPortOversaturated (t x y z : ℤ) : PortGraph (Name ℤ) Port2 ParticleState where
  internal := {⟨t, x⟩, ⟨t, y⟩, ⟨t, z⟩}
  border := ∅
  edges := {(⟨⟨t, x⟩, .r⟩, ⟨⟨t, y⟩, .r⟩), (⟨⟨t, x⟩, .r⟩, ⟨⟨t, z⟩, .l⟩)}
  state u := if u = ⟨t, x⟩ ∨ u = ⟨t, y⟩ ∨ u = ⟨t, z⟩ then some (false, false) else none

theorem not_isBorderedPortGraph_nonGraphPortOversaturated (t x y z : ℤ) :
    ¬ IsBorderedPortGraph (nonGraphPortOversaturated t x y z) := fun h ↦ by
  have hEq := (h.port_saturated _ (Or.inl rfl) _ (Or.inr rfl)).2.mp rfl
  simp at hEq

theorem not_isCausalGraph_nonGraphPortOversaturated (t x y z : ℤ) :
    ¬ IsCausalGraph (nonGraphPortOversaturated t x y z) :=
  fun h ↦ not_isBorderedPortGraph_nonGraphPortOversaturated t x y z h.toIsBorderedPortGraph

/-- For distinct `x, y, z`, `nonGraphPortOversaturated t x y z` satisfies internal/border
disjointness, position uniqueness, acyclicity, and chain-finiteness. -/
theorem nonGraphPortOversaturated_other_conditions (t x y z : ℤ)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Disjoint (nonGraphPortOversaturated t x y z).internal
        (nonGraphPortOversaturated t x y z).border ∧
      (∀ u ∈ (nonGraphPortOversaturated t x y z).verts,
        ∀ v ∈ (nonGraphPortOversaturated t x y z).verts, u.pos = v.pos → u = v) ∧
      (nonGraphPortOversaturated t x y z).toDigraph.IsAcyclic ∧
      (nonGraphPortOversaturated t x y z).toDigraph.IsChainFinite := by
  have hb := acyclic_and_chainFinite_of_bipartite
    (D := (nonGraphPortOversaturated t x y z).toDigraph) (fun u ↦ u.pos = x) fun u v huv ↦ by
      rw [PortGraph.toDigraph_adj, PortGraph.adj_iff] at huv
      rcases huv with ⟨_, _, h | h⟩ <;> cases h <;> exact ⟨rfl, by simp [hxy.symm, hxz.symm]⟩
  refine ⟨by simp [nonGraphPortOversaturated], fun u hu v hv hp ↦ ?_, hb.1, hb.2⟩
  simp only [PortGraph.verts_def, nonGraphPortOversaturated, Set.union_empty,
    Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    first | rfl | (dsimp at hp; omega)

/-- Raw port graph containing both `⟨t, x⟩` and `⟨t + 1, x⟩` at the same spatial position `x`. -/
def nonGraphDuplicatePos (t x : ℤ) : PortGraph (Name ℤ) Port2 ParticleState where
  internal := {⟨t, x⟩, ⟨t, x + 1⟩, ⟨t + 1, x⟩}
  border := ∅
  edges := {(⟨⟨t, x⟩, .r⟩, ⟨⟨t + 1, x⟩, .l⟩), (⟨⟨t, x + 1⟩, .l⟩, ⟨⟨t + 1, x⟩, .r⟩)}
  state u := if u = ⟨t, x⟩ ∨ u = ⟨t, x + 1⟩ ∨ u = ⟨t + 1, x⟩ then some (false, false) else none

/-- `nonGraphDuplicatePos t x` satisfies all `IsBorderedPortGraph`, acyclicity, and
chain-finiteness axioms, failing only spatial position uniqueness. -/
theorem nonGraphDuplicatePos_bordered_acyclic_chainFinite (t x : ℤ) :
    IsBorderedPortGraph (nonGraphDuplicatePos t x) ∧
      (nonGraphDuplicatePos t x).toDigraph.IsAcyclic ∧
      (nonGraphDuplicatePos t x).toDigraph.IsChainFinite := by
  have hb := acyclic_and_chainFinite_of_bipartite
    (D := (nonGraphDuplicatePos t x).toDigraph) (fun u ↦ u.time = t) fun u v huv ↦ by
      rw [PortGraph.toDigraph_adj, PortGraph.adj_iff] at huv
      rcases huv with ⟨_, _, h | h⟩ <;> (cases h; exact ⟨rfl, by simp⟩)
  refine ⟨{ state_none := fun u hu ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hu,
            disjoint_internal_border := by simp [nonGraphDuplicatePos],
            edges_mem_verts := fun _ he ↦ by
              rcases he with rfl | rfl <;> simp [PortGraph.verts_def, nonGraphDuplicatePos],
            edges_not_both_border := fun _ he ↦ by
              rcases he with rfl | rfl <;> simp [nonGraphDuplicatePos],
            border_attached := fun _ hu ↦ hu.elim,
            port_saturated := fun _ he₁ _ he₂ ↦ by
              rcases he₁ with rfl | rfl <;> rcases he₂ with rfl | rfl <;>
                refine ⟨fun h ↦ ?_, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩ <;> (try rfl) <;> simp at h },
          hb.1, hb.2⟩

theorem not_isCausalGraph_nonGraphDuplicatePos (t x : ℤ) :
    ¬ IsCausalGraph (nonGraphDuplicatePos t x) := fun h ↦ by
  have hEq := h.unique_pos ⟨t, x⟩ (by simp [PortGraph.verts_def, nonGraphDuplicatePos])
    ⟨t + 1, x⟩ (by simp [PortGraph.verts_def, nonGraphDuplicatePos]) rfl
  simp at hEq

/-- Raw port graph containing an illegal edge `(⟨⟨t, w⟩, .r⟩, ⟨⟨t, y⟩, .l⟩)` between two border
vertices `⟨t, w⟩` and `⟨t, y⟩`. -/
def nonGraphBorderToBorder (t w x y z : ℤ) : PortGraph (Name ℤ) Port2 ParticleState where
  internal := {⟨t, x⟩, ⟨t, z⟩}
  border := {⟨t, w⟩, ⟨t, y⟩}
  edges := {(⟨⟨t, w⟩, .r⟩, ⟨⟨t, y⟩, .l⟩), (⟨⟨t, z⟩, .l⟩, ⟨⟨t, y⟩, .r⟩),
    (⟨⟨t, z⟩, .r⟩, ⟨⟨t, x⟩, .l⟩)}
  state u := if u = ⟨t, x⟩ ∨ u = ⟨t, z⟩ then some (false, false) else none

theorem not_isBorderedPortGraph_nonGraphBorderToBorder (t w x y z : ℤ) :
    ¬ IsBorderedPortGraph (nonGraphBorderToBorder t w x y z) := fun h ↦
  (h.edges_not_both_border _ (Or.inl rfl)).elim
    (fun hw ↦ Set.disjoint_left.mp h.disjoint_internal_border hw (Or.inl rfl))
    (fun hy ↦ Set.disjoint_left.mp h.disjoint_internal_border hy (Or.inr rfl))

theorem not_isCausalGraph_nonGraphBorderToBorder (t w x y z : ℤ) :
    ¬ IsCausalGraph (nonGraphBorderToBorder t w x y z) :=
  fun h ↦ not_isBorderedPortGraph_nonGraphBorderToBorder t w x y z h.toIsBorderedPortGraph

/-- For pairwise distinct positions `w, x, y, z`, `nonGraphBorderToBorder t w x y z` satisfies
internal/border disjointness, port saturation, acyclicity, chain-finiteness, and position
uniqueness, failing solely due to the border-to-border edge `(⟨⟨t, w⟩, .r⟩, ⟨⟨t, y⟩, .l⟩)`. -/
theorem nonGraphBorderToBorder_other_conditions (t w x y z : ℤ)
    (hnodup : ([w, x, y, z] : List ℤ).Nodup) :
    Disjoint (nonGraphBorderToBorder t w x y z).internal
        (nonGraphBorderToBorder t w x y z).border ∧
      (∀ e₁ ∈ (nonGraphBorderToBorder t w x y z).edges,
        ∀ e₂ ∈ (nonGraphBorderToBorder t w x y z).edges,
          e₁.1 ≠ e₂.2 ∧ (e₁.1 = e₂.1 ↔ e₁.2 = e₂.2)) ∧
      (nonGraphBorderToBorder t w x y z).toDigraph.IsAcyclic ∧
      (nonGraphBorderToBorder t w x y z).toDigraph.IsChainFinite ∧
      (∀ u ∈ (nonGraphBorderToBorder t w x y z).verts,
        ∀ v ∈ (nonGraphBorderToBorder t w x y z).verts, u.pos = v.pos → u = v) := by
  have hnd : (w ≠ x ∧ w ≠ y ∧ w ≠ z) ∧ (x ≠ y ∧ x ≠ z) ∧ y ≠ z := by simpa using hnodup
  rcases hnd with ⟨⟨hwx, hwy, hwz⟩, ⟨hxy, hxz⟩, hyz⟩
  have hb := acyclic_and_chainFinite_of_bipartite
    (D := (nonGraphBorderToBorder t w x y z).toDigraph) (fun u ↦ u.pos = w ∨ u.pos = z)
    fun u v huv ↦ by
      rw [PortGraph.toDigraph_adj, PortGraph.adj_iff] at huv
      rcases huv with ⟨_, _, h | h | h⟩ <;> cases h
      · exact ⟨Or.inl rfl, by dsimp; omega⟩
      · exact ⟨Or.inr rfl, by dsimp; omega⟩
      · exact ⟨Or.inr rfl, by dsimp; omega⟩
  refine ⟨Set.disjoint_left.mpr fun u huI huB ↦ ?_, fun _ he₁ _ he₂ ↦ ?_,
    hb.1, hb.2, fun u hu v hv hp ↦ ?_⟩
  · rcases huI with rfl | rfl <;> rcases huB with h | h <;>
      (have hp := congrArg Name.pos h; dsimp at hp; omega)
  · rcases he₁ with rfl | rfl | rfl <;> rcases he₂ with rfl | rfl | rfl <;>
      refine ⟨fun h ↦ ?_, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩ <;>
      first | rfl | (simp at h; done)
            | (have hp := congrArg (·.vertex.pos) h; dsimp at hp; omega)
  · simp only [PortGraph.verts_def, nonGraphBorderToBorder, Set.mem_union,
      Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
    rcases hu with (rfl | rfl) | (rfl | rfl) <;> rcases hv with (rfl | rfl) | (rfl | rfl) <;>
      first | rfl | (dsimp at hp; omega)

/-! ### 4. Splitting `firstGraph` into Complementary Induced Subgraphs -/

/-- Inducing `firstGraph` on `({3, 6})ᶜ` equals inducing on `{2, 4, 5}`. -/
theorem firstGraph_inducePos_compl_three_six :
    firstGraph.inducePos ({3, 6} : Set ℤ)ᶜ = firstGraph.inducePos {2, 4, 5} := by
  rw [CausalGraph.inducePos_def, CausalGraph.inducePos_def]
  apply induce_eq_of_inter_eq; ext u
  simp only [firstGraph_internal, Set.mem_inter_iff, Name.mem_liftPos_iff, Set.mem_compl_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor <;> (rintro ⟨rfl | rfl | rfl | rfl | rfl, hp⟩ <;> simp at hp ⊢)

/-- `firstGraph` splits into compatible subgraphs on `{3, 6}` and `{2, 4, 5}` joining to itself. -/
theorem firstGraph_split_three_six :
    CausalGraph.Compatible (firstGraph.inducePos {3, 6}) (firstGraph.inducePos {2, 4, 5}) ∧
      (firstGraph.inducePos {3, 6}).join (firstGraph.inducePos {2, 4, 5}) = firstGraph := by
  simpa only [firstGraph_inducePos_compl_three_six] using firstGraph.split_inducePos {3, 6}

theorem firstGraph_inducePos_three_six_internal :
    (firstGraph.inducePos {3, 6}).internal = {⟨2, 3⟩, ⟨1, 6⟩} := by
  ext u; simp only [CausalGraph.inducePos_internal, firstGraph_internal, Set.mem_inter_iff,
    Name.mem_liftPos_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨h, hp⟩ ↦ by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp at hp ⊢,
    fun h ↦ by rcases h with rfl | rfl <;> simp⟩

@[simp] theorem firstGraph_inducePos_three_six_border :
    (firstGraph.inducePos {3, 6}).border = {⟨1, 2⟩, ⟨1, 4⟩, ⟨1, 5⟩, ⟨1, 7⟩} := by
  ext w; rw [(firstGraph.inducePos {3, 6}).mem_border_iff, firstGraph_inducePos_three_six_internal,
    CausalGraph.inducePos_edges, ← CausalGraph.inducePos_internal,
    firstGraph_inducePos_three_six_internal, firstGraph_edges]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hnI, _, ⟨h, ht⟩, hEq⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hEq with rfl | rfl <;>
      simp at hnI ht ⊢
  · rcases h with rfl | rfl | rfl | rfl
    · exact ⟨by simp, (⟨⟨1, 2⟩, .r⟩, ⟨⟨2, 3⟩, .l⟩), by simp, Or.inl rfl⟩
    · exact ⟨by simp, (⟨⟨1, 4⟩, .l⟩, ⟨⟨2, 3⟩, .r⟩), by simp, Or.inl rfl⟩
    · exact ⟨by simp, (⟨⟨1, 5⟩, .r⟩, ⟨⟨1, 6⟩, .l⟩), by simp, Or.inl rfl⟩
    · exact ⟨by simp, (⟨⟨1, 7⟩, .l⟩, ⟨⟨1, 6⟩, .r⟩), by simp, Or.inl rfl⟩

theorem firstGraph_inducePos_two_four_five_internal :
    (firstGraph.inducePos {2, 4, 5}).internal = {⟨1, 2⟩, ⟨1, 4⟩, ⟨1, 5⟩} := by
  ext u; simp only [CausalGraph.inducePos_internal, firstGraph_internal, Set.mem_inter_iff,
    Name.mem_liftPos_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨h, hp⟩ ↦ by rcases h with rfl | rfl | rfl | rfl | rfl <;> simp at hp ⊢,
    fun h ↦ by rcases h with rfl | rfl | rfl <;> simp⟩

@[simp] theorem firstGraph_inducePos_two_four_five_border :
    (firstGraph.inducePos {2, 4, 5}).border = {⟨1, 1⟩, ⟨2, 3⟩, ⟨1, 6⟩} := by
  ext w; rw [(firstGraph.inducePos {2, 4, 5}).mem_border_iff,
    firstGraph_inducePos_two_four_five_internal, CausalGraph.inducePos_edges,
    ← CausalGraph.inducePos_internal, firstGraph_inducePos_two_four_five_internal, firstGraph_edges]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hnI, _, ⟨h, ht⟩, hEq⟩ ↦ ?_, fun h ↦ ?_⟩
  · rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rcases hEq with rfl | rfl <;>
      simp at hnI ht ⊢
  · rcases h with rfl | rfl | rfl
    · exact ⟨by simp, (⟨⟨1, 1⟩, .r⟩, ⟨⟨1, 2⟩, .l⟩), by simp, Or.inl rfl⟩
    · exact ⟨by simp, (⟨⟨1, 2⟩, .r⟩, ⟨⟨2, 3⟩, .l⟩), by simp, Or.inr rfl⟩
    · exact ⟨by simp, (⟨⟨1, 5⟩, .r⟩, ⟨⟨1, 6⟩, .l⟩), by simp, Or.inr rfl⟩

/-! ### 5. Bi-Infinite Line Graphs and `psClosedFamily` -/

/-- Predicate for a borderless bi-infinite 1D line causal graph: after some renaming `R`, internal
vertices are `{⟨0, k⟩ | k : ℤ}`, border is `∅`, states are `some (σ k)`, and each bond `(k, k + 1)`
carries one directed port link between `⟨⟨0, k⟩, .r⟩` and `⟨⟨0, k + 1⟩, .l⟩`. -/
def IsStandardLineGraph {Sigma : Type*} (G : CausalGraph ℤ Port2 Sigma) : Prop :=
  ∃ (R : Renaming ℤ) (dir : ℤ → Bool) (σ : ℤ → Sigma),
    (∀ u : Name ℤ, u ∈ (R.actGraph G).internal ↔ u.time = 0) ∧
    (R.actGraph G).border = ∅ ∧
    (∀ x : ℤ, (R.actGraph G).state ⟨0, x⟩ = some (σ x)) ∧
    (R.actGraph G).edges = {e | ∃ k : ℤ,
      if dir k then e = (⟨⟨0, k⟩, .r⟩, ⟨⟨0, k + 1⟩, .l⟩)
      else e = (⟨⟨0, k + 1⟩, .l⟩, ⟨⟨0, k⟩, .r⟩)}

theorem isStandardLineGraph_def {Sigma : Type*} (G : CausalGraph ℤ Port2 Sigma) :
    IsStandardLineGraph G = ∃ (R : Renaming ℤ) (dir : ℤ → Bool) (σ : ℤ → Sigma),
      (∀ u : Name ℤ, u ∈ (R.actGraph G).internal ↔ u.time = 0) ∧ (R.actGraph G).border = ∅ ∧
      (∀ x : ℤ, (R.actGraph G).state ⟨0, x⟩ = some (σ x)) ∧
      (R.actGraph G).edges = {e | ∃ k : ℤ,
        if dir k then e = (⟨⟨0, k⟩, .r⟩, ⟨⟨0, k + 1⟩, .l⟩)
        else e = (⟨⟨0, k + 1⟩, .l⟩, ⟨⟨0, k⟩, .r⟩)} := by rfl

/-- Generator set `L` of borderless bi-infinite 1D line causal graphs over `Sigma`. -/
def infiniteLineGraphs (Sigma : Type*) : Set (CausalGraph ℤ Port2 Sigma) :=
  {G | IsStandardLineGraph G}
theorem infiniteLineGraphs_def (Sigma : Type*) :
    infiniteLineGraphs Sigma = {G | IsStandardLineGraph G} := by rfl
@[simp, grind =] theorem mem_infiniteLineGraphs_iff {Sigma : Type*}
    {G : CausalGraph ℤ Port2 Sigma} : G ∈ infiniteLineGraphs Sigma ↔ IsStandardLineGraph G := by rfl

/-- Closed family `𝒮 = closedClosure (infiniteLineGraphs Sigma)` generated by bi-infinite line
graphs under renaming, induced subgraphs, and vertex-disjoint compatible joins. -/
def psClosedFamily (Sigma : Type*) : Set (CausalGraph ℤ Port2 Sigma) :=
  closedClosure (infiniteLineGraphs Sigma)
theorem psClosedFamily_def (Sigma : Type*) :
    psClosedFamily Sigma = closedClosure (infiniteLineGraphs Sigma) := by rfl
theorem infiniteLineGraphs_subset_psClosedFamily (Sigma : Type*) :
    infiniteLineGraphs Sigma ⊆ psClosedFamily Sigma := subset_closedClosure _
theorem isClosedFamily_psClosedFamily (Sigma : Type*) : IsClosedFamily (psClosedFamily Sigma) :=
  isClosedFamily_closedClosure (infiniteLineGraphs Sigma)

private def alternatingLinePortGraph {Sigma : Type*} (σ : ℤ → Sigma) :
    PortGraph (Name ℤ) Port2 Sigma where
  internal := {u | u.time = 0}
  border := ∅
  edges := {e | ∃ k : ℤ, if decide (Even k) then e = (⟨⟨0, k⟩, .r⟩, ⟨⟨0, k + 1⟩, .l⟩)
    else e = (⟨⟨0, k + 1⟩, .l⟩, ⟨⟨0, k⟩, .r⟩)}
  state u := if u.time = 0 then some (σ u.pos) else none

private lemma isCausalGraph_alternatingLinePortGraph {Sigma : Type*} (σ : ℤ → Sigma) :
    IsCausalGraph (alternatingLinePortGraph σ) := by
  have hb := acyclic_and_chainFinite_of_bipartite
    (D := (alternatingLinePortGraph σ).toDigraph) (fun u ↦ u.pos % 2 = 0) fun u v huv ↦ by
      rw [PortGraph.toDigraph_adj, PortGraph.adj_iff] at huv
      rcases huv with ⟨_, _, k, hk⟩
      by_cases he : Even k <;> simp only [he, decide_true, decide_false] at hk <;>
        rw [Int.even_iff] at he <;> cases hk <;> exact ⟨by simp; omega, by simp; omega⟩
  refine { state_none := fun u hu ↦ by simpa [alternatingLinePortGraph] using hu,
           disjoint_internal_border := by simp [alternatingLinePortGraph],
           edges_mem_verts := fun _ ⟨k, hk⟩ ↦ by
             split_ifs at hk <;> subst hk <;> simp [PortGraph.verts_def, alternatingLinePortGraph],
           edges_not_both_border := fun _ ⟨k, hk⟩ ↦ by
             split_ifs at hk <;> subst hk <;> simp [alternatingLinePortGraph],
           border_attached := fun _ hu ↦ hu.elim,
           port_saturated := fun _ ⟨k₁, hk₁⟩ _ ⟨k₂, hk₂⟩ ↦ ?_, acyclic := hb.1,
           unique_pos := fun u hu v hv hp ↦ by
             simp only [PortGraph.verts_def, alternatingLinePortGraph, Set.union_empty,
               Set.mem_ofPred] at hu hv
             exact Name.ext (hu.trans hv.symm) hp,
           chainFinite := hb.2 }
  by_cases h₁ : Even k₁ <;> by_cases h₂ : Even k₂ <;>
    simp only [h₁, h₂, decide_true, decide_false, Bool.false_eq_true, ↓reduceIte] at hk₁ hk₂ <;>
    subst hk₁ hk₂ <;> rw [Int.even_iff] at h₁ h₂ <;>
    refine ⟨fun h ↦ ?_, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩ <;>
    first | (simp at h; done)
          | (have hp := congrArg (·.vertex.pos) h; dsimp at hp; omega)
          | (have hp := congrArg (·.vertex.pos) h; dsimp at hp
             have hk : k₁ = k₂ := by omega
             subst hk; rfl)

/-- Canonical alternating bi-infinite line causal graph at time `0` with states `σ : ℤ → Sigma`,
where even positions act as sources (`dir k = decide (Even k)`) and odd positions act as sinks. -/
def alternatingLineGraph {Sigma : Type*} (σ : ℤ → Sigma) : CausalGraph ℤ Port2 Sigma :=
  ⟨alternatingLinePortGraph σ, isCausalGraph_alternatingLinePortGraph σ⟩

@[simp, grind =] theorem alternatingLineGraph_internal {Sigma : Type*} (σ : ℤ → Sigma) :
    (alternatingLineGraph σ).internal = {u | u.time = 0} := by rw [CausalGraph.internal_def]; rfl
@[simp, grind =] theorem alternatingLineGraph_border {Sigma : Type*} (σ : ℤ → Sigma) :
    (alternatingLineGraph σ).border = ∅ := by rw [CausalGraph.border_def]; rfl
@[simp, grind =] theorem alternatingLineGraph_state_zero {Sigma : Type*} (σ : ℤ → Sigma) (x : ℤ) :
    (alternatingLineGraph σ).state ⟨0, x⟩ = some (σ x) := by
  rw [alternatingLineGraph, state_mk_apply]; simp [alternatingLinePortGraph]
theorem alternatingLineGraph_edges {Sigma : Type*} (σ : ℤ → Sigma) :
    (alternatingLineGraph σ).edges = {e | ∃ k : ℤ,
      if decide (Even k) then e = (⟨⟨0, k⟩, .r⟩, ⟨⟨0, k + 1⟩, .l⟩)
      else e = (⟨⟨0, k + 1⟩, .l⟩, ⟨⟨0, k⟩, .r⟩)} := by rw [CausalGraph.edges_def]; rfl

theorem alternatingLineGraph_mem_infiniteLineGraphs {Sigma : Type*} (σ : ℤ → Sigma) :
    alternatingLineGraph σ ∈ infiniteLineGraphs Sigma :=
  ⟨Renaming.refl ℤ, fun k ↦ decide (Even k), σ, by simp, by simp, by simp,
    by simp [alternatingLineGraph_edges]⟩

theorem alternatingLineGraph_mem_psClosedFamily {Sigma : Type*} (σ : ℤ → Sigma) :
    alternatingLineGraph σ ∈ psClosedFamily Sigma :=
  infiniteLineGraphs_subset_psClosedFamily Sigma (alternatingLineGraph_mem_infiniteLineGraphs σ)

@[simp] theorem alternatingLineGraph_past {Sigma : Type*} (σ : ℤ → Sigma) :
    (alternatingLineGraph σ).past = {u | u.time = 0 ∧ Even u.pos} := by
  ext ⟨t, x⟩; rw [CausalGraph.mem_past_iff, alternatingLineGraph_internal]
  simp only [Set.mem_ofPred, CausalGraph.adj_iff, alternatingLineGraph_edges]
  refine ⟨fun ⟨ht, hno⟩ ↦ ⟨ht, by_contra fun hx ↦ ?_⟩,
    fun ⟨ht, hx⟩ ↦ ⟨ht, fun _ ⟨_, _, k, hk⟩ ↦ ?_⟩⟩
  · subst ht; exact hno ⟨0, x + 1⟩ ⟨.l, .r, x, by simp [hx]⟩
  · subst ht; rw [Int.even_iff] at hx
    by_cases hkE : Even k <;> simp only [hkE, decide_true, decide_false] at hk <;>
      rw [Int.even_iff] at hkE <;> (have hp := congrArg (·.2.vertex.pos) hk; dsimp at hp; omega)

/-- `firstGraph` belongs to `psClosedFamily ParticleState`, obtained by renaming a bi-infinite
1D line causal graph and inducing on `{2, 3, 4, 5, 6}`. -/
theorem firstGraph_mem_psClosedFamily : firstGraph ∈ psClosedFamily ParticleState := by
  let dirEx : ℤ → Bool := fun k ↦
    if k = 1 ∨ k = 2 ∨ k = 5 then true
    else if k = 3 ∨ k = 4 ∨ k = 6 then false else decide (Even k)
  let rEx : ℤ → ℕ := fun x ↦
    if x = 3 then 3
    else if x = 2 ∨ x = 6 then 2
    else if x = 1 ∨ x = 4 ∨ x = 7 ∨ ((x < 0 ∨ 7 < x) ∧ x % 2 ≠ 0) then 1 else 0
  have hrMax : ∀ x, rEx x ≤ 3 := fun x ↦ by dsimp only [rEx]; split_ifs <;> omega
  have hrStep : ∀ k : ℤ, if dirEx k then rEx k < rEx (k + 1) else rEx (k + 1) < rEx k := by
    intro k
    have hk : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
        k < 0 ∨ 7 < k := by omega
    rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | hk | hk
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    · decide
    all_goals
      have hdirK : dirEx k = decide (Even k) := by
        dsimp only [dirEx]; split_ifs <;> simp_all <;> omega
      rw [hdirK]
      by_cases he : Even k <;> simp only [he, decide_true, decide_false, Bool.false_eq_true,
        ↓reduceIte] <;> rw [Int.even_iff] at he <;> dsimp only [rEx] <;> split_ifs <;> omega
  let σ₀ : ℤ → ParticleState := fun k ↦
    if k = 3 then (false, true) else if k = 6 then (true, false) else (false, false)
  let LP : PortGraph (Name ℤ) Port2 ParticleState :=
    { internal := {u | u.time = 0}, border := ∅
      edges := {e | ∃ k : ℤ, if dirEx k then e = (⟨⟨0, k⟩, .r⟩, ⟨⟨0, k + 1⟩, .l⟩)
        else e = (⟨⟨0, k + 1⟩, .l⟩, ⟨⟨0, k⟩, .r⟩)}
      state := fun u ↦ if u.time = 0 then some (σ₀ u.pos) else none }
  have hb := acyclic_and_chainFinite_of_rank (D := LP.toDigraph) (fun u ↦ rEx u.pos)
    (fun u ↦ hrMax u.pos) fun u v huv ↦ by
      rw [PortGraph.toDigraph_adj, PortGraph.adj_iff] at huv; rcases huv with ⟨_, _, k, hk⟩
      have hk' := hrStep k
      by_cases hd : dirEx k <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hk hk' <;>
        cases hk <;> exact hk'
  have hLP : IsCausalGraph LP :=
    { state_none := fun u hu ↦ by simpa [LP] using hu
      disjoint_internal_border := by simp [LP]
      edges_mem_verts := fun _ ⟨k, hk⟩ ↦ by
        split_ifs at hk <;> subst hk <;> simp [LP, PortGraph.verts_def]
      edges_not_both_border := fun _ ⟨k, hk⟩ ↦ by split_ifs at hk <;> subst hk <;> simp [LP]
      border_attached := fun _ hu ↦ hu.elim
      port_saturated := fun _ ⟨k₁, hk₁⟩ _ ⟨k₂, hk₂⟩ ↦ by
        by_cases h₁ : dirEx k₁ <;> by_cases h₂ : dirEx k₂ <;>
          simp only [h₁, h₂, Bool.false_eq_true, ↓reduceIte] at hk₁ hk₂ <;>
          subst hk₁ hk₂ <;> refine ⟨fun h ↦ ?_, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
        all_goals simp at h
        all_goals obtain rfl : k₁ = k₂ := by omega
        all_goals simp_all
      acyclic := hb.1
      unique_pos := fun u hu v hv hp ↦ by
        simp only [LP, PortGraph.verts_def, Set.union_empty, Set.mem_ofPred_eq] at hu hv
        exact Name.ext (hu.trans hv.symm) hp
      chainFinite := hb.2 }
  let L : CausalGraph ℤ Port2 ParticleState := ⟨LP, hLP⟩
  have hLmem : L ∈ psClosedFamily ParticleState := by
    refine infiniteLineGraphs_subset_psClosedFamily ParticleState
      (mem_infiniteLineGraphs_iff.mpr ((isStandardLineGraph_def _).mpr ?_))
    refine ⟨Renaming.refl ℤ, dirEx, σ₀,
      fun u ↦ by rw [Renaming.actGraph_refl, CausalGraph.internal_def]; rfl,
      by rw [Renaming.actGraph_refl]; exact CausalGraph.border_def _,
      fun x ↦ by rw [Renaming.actGraph_refl]; exact (congrFun (CausalGraph.state_def _)
        ⟨0, x⟩).trans (by simp [L, LP]),
      by rw [Renaming.actGraph_refl]; exact CausalGraph.edges_def _⟩
  let R : Renaming ℤ := ⟨Equiv.refl ℤ, fun k ↦ if k = 3 then 2 else 1⟩
  have hmem : (R.actGraph L).inducePos {2, 3, 4, 5, 6} ∈ psClosedFamily ParticleState :=
    (isClosedFamily_psClosedFamily ParticleState).le_mem
      ((isClosedFamily_psClosedFamily ParticleState).renaming_mem hLmem R)
      (CausalGraph.inducePos_le _ _)
  suffices hEq : firstGraph = (R.actGraph L).inducePos {2, 3, 4, 5, 6} from hEq ▸ hmem
  have hRI : (R.actGraph L).internal ∩ Name.liftPos {2, 3, 4, 5, 6} = firstGraph.internal := by
    ext ⟨t, x⟩
    rw [Renaming.actGraph_internal, CausalGraph.internal_def, firstGraph_internal]
    dsimp only [L, LP]
    simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_ofPred, Name.mem_liftPos_iff,
      Set.mem_insert_iff, Set.mem_singleton_iff]
    refine ⟨fun ⟨⟨⟨_, k⟩, rfl, hRk⟩, hx⟩ ↦ ?_, fun h ↦ ?_⟩
    · simp only [toNameEquiv_mk, R, Equiv.refl_apply, zero_add, Name.mk.injEq] at hRk
      rcases hRk with ⟨rfl, rfl⟩
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp
    · rcases h with h | h | h | h | h <;> cases h
      · exact ⟨⟨⟨0, 2⟩, rfl, by simp [toNameEquiv_mk, R]⟩, by simp⟩
      · exact ⟨⟨⟨0, 3⟩, rfl, by simp [toNameEquiv_mk, R]⟩, by simp⟩
      · exact ⟨⟨⟨0, 4⟩, rfl, by simp [toNameEquiv_mk, R]⟩, by simp⟩
      · exact ⟨⟨⟨0, 5⟩, rfl, by simp [toNameEquiv_mk, R]⟩, by simp⟩
      · exact ⟨⟨⟨0, 6⟩, rfl, by simp [toNameEquiv_mk, R]⟩, by simp⟩
  refine causalGraph_ext_of_internal_edges (by rw [CausalGraph.inducePos_internal, hRI]) ?_
    fun u hu ↦ ?_
  · have hLE : L.edges = LP.edges := CausalGraph.edges_def L
    rw [CausalGraph.inducePos_edges, hRI, Renaming.actGraph_edges, hLE]
    dsimp only [LP]; ext e
    simp only [Set.mem_image, Set.mem_ofPred]
    refine ⟨?_, ?_⟩
    · rw [firstGraph_edges]; rintro (rfl | rfl | rfl | rfl | rfl | rfl)
      · exact ⟨⟨(⟨⟨0, 1⟩, .r⟩, ⟨⟨0, 2⟩, .l⟩), ⟨1, by simp [dirEx]⟩,
          by simp [toNameEquiv_mk, R]⟩, by simp [firstGraph_internal]⟩
      · exact ⟨⟨(⟨⟨0, 2⟩, .r⟩, ⟨⟨0, 3⟩, .l⟩), ⟨2, by simp [dirEx]⟩,
          by simp [toNameEquiv_mk, R]⟩, by simp [firstGraph_internal]⟩
      · exact ⟨⟨(⟨⟨0, 4⟩, .l⟩, ⟨⟨0, 3⟩, .r⟩), ⟨3, by simp [dirEx]⟩,
          by simp [toNameEquiv_mk, R]⟩, by simp [firstGraph_internal]⟩
      · exact ⟨⟨(⟨⟨0, 5⟩, .l⟩, ⟨⟨0, 4⟩, .r⟩), ⟨4, by simp [dirEx]⟩,
          by simp [toNameEquiv_mk, R]⟩, by simp [firstGraph_internal]⟩
      · exact ⟨⟨(⟨⟨0, 5⟩, .r⟩, ⟨⟨0, 6⟩, .l⟩), ⟨5, by simp [dirEx]⟩,
          by simp [toNameEquiv_mk, R]⟩, by simp [firstGraph_internal]⟩
      · exact ⟨⟨(⟨⟨0, 7⟩, .l⟩, ⟨⟨0, 6⟩, .r⟩), ⟨6, by simp [dirEx]⟩,
          by simp [toNameEquiv_mk, R]⟩, by simp [firstGraph_internal]⟩
    · rintro ⟨⟨e₀, ⟨k, hk⟩, rfl⟩, htouch⟩
      have hk_range : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by
        by_cases hd : dirEx k <;>
          simp only [hd, Bool.false_eq_true, ↓reduceIte] at hk <;>
          subst hk <;>
          simp only [Prod.map_apply, mapEquiv_portRef_mk, toNameEquiv_mk, R, Equiv.refl_apply,
            zero_add, firstGraph_internal, Set.mem_insert_iff, Set.mem_singleton_iff] at htouch <;>
          (rcases htouch with (h | h | h | h | h) | (h | h | h | h | h) <;>
            (have hp := congrArg Name.pos h; dsimp at hp; omega))
      rcases hk_range with rfl | rfl | rfl | rfl | rfl | rfl <;>
        (dsimp [dirEx] at hk; subst hk; dsimp only [R]; simp [toNameEquiv_mk, firstGraph_edges])
  · have hu' : u ∈ (R.actGraph L).internal ∩ Name.liftPos {2, 3, 4, 5, 6} := hRI.symm ▸ hu
    rw [CausalGraph.inducePos_state_of_mem _ _ hu'.1 (Name.mem_liftPos_iff.mp hu'.2),
      Renaming.actGraph_state]
    have hLstate : ∀ x : ℤ, L.state ⟨0, x⟩ = some (σ₀ x) := fun x ↦
      (congrFun (CausalGraph.state_def L) ⟨0, x⟩).trans (by simp [L, LP])
    rw [firstGraph_internal] at hu
    rcases hu with rfl | rfl | rfl | rfl | rfl <;>
      simp [toNameEquiv_symm_mk, R, hLstate, σ₀]

/-! ### 6. Structural Invariants and Past-Vertex Rewriting on `psClosedFamily` -/

private def HasLineStructure {Sigma : Type*} (G : CausalGraph ℤ Port2 Sigma) : Prop :=
  (∀ e ∈ G.edges, (e.1.port = .l ∧ e.2.port = .r) ∨ (e.1.port = .r ∧ e.2.port = .l)) ∧
  (∀ u ∈ G.internal, ∃ s : Sigma, G.state u = some s) ∧
  (∀ u ∈ G.internal,
    (∃ v : Name ℤ, (⟨u, .l⟩, ⟨v, .r⟩) ∈ G.edges ∨ (⟨v, .r⟩, ⟨u, .l⟩) ∈ G.edges) ∧
    (∃ w : Name ℤ, (⟨u, .r⟩, ⟨w, .l⟩) ∈ G.edges ∨ (⟨w, .l⟩, ⟨u, .r⟩) ∈ G.edges)) ∧
  (∀ {u v w : Name ℤ}, (⟨u, .l⟩, ⟨v, .r⟩) ∈ G.edges → (⟨u, .r⟩, ⟨w, .l⟩) ∈ G.edges → v ≠ w)

private lemma hasLineStructure_renaming {Sigma : Type*} {G : CausalGraph ℤ Port2 Sigma}
    (hG : HasLineStructure G) (R : Renaming ℤ) : HasLineStructure (R.actGraph G) := by
  rcases hG with ⟨hports, hst, hdeg, hne⟩
  refine ⟨fun _ he ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_, fun hel her hvw ↦ ?_⟩
  · rw [Renaming.actGraph_edges] at he; rcases he with ⟨⟨⟨u₀, p₀⟩, ⟨v₀, q₀⟩⟩, he₀, rfl⟩
    simpa using hports _ he₀
  · rw [Renaming.actGraph_internal] at hu; rcases hu with ⟨u₀, hu₀, rfl⟩
    rw [Renaming.actGraph_state, Equiv.symm_apply_apply]; exact hst u₀ hu₀
  · rw [Renaming.actGraph_internal] at hu; rcases hu with ⟨u₀, hu₀, rfl⟩
    rcases hdeg u₀ hu₀ with ⟨⟨v₀, hv₀⟩, ⟨w₀, hw₀⟩⟩; rw [Renaming.actGraph_edges]
    exact ⟨⟨R.toNameEquiv v₀, hv₀.imp (fun h ↦ ⟨_, h, by simp⟩) (fun h ↦ ⟨_, h, by simp⟩)⟩,
      ⟨R.toNameEquiv w₀, hw₀.imp (fun h ↦ ⟨_, h, by simp⟩) (fun h ↦ ⟨_, h, by simp⟩)⟩⟩
  · rw [Renaming.actGraph_edges] at hel her
    rcases hel with ⟨⟨⟨u₁, p₁⟩, ⟨v₁, q₁⟩⟩, he₁, h₁⟩; rcases her with ⟨⟨⟨u₂, p₂⟩, ⟨w₂, q₂⟩⟩, he₂, h₂⟩
    simp only [Prod.map_apply, PortRef.mapEquiv_apply, Prod.mk.injEq, PortRef.mk.injEq] at h₁ h₂
    rcases h₁ with ⟨⟨rfl, rfl⟩, ⟨hv₁, rfl⟩⟩; rcases h₂ with ⟨⟨hu₂, rfl⟩, ⟨hw₂, rfl⟩⟩
    subst hv₁; cases R.toNameEquiv.injective hu₂
    exact hne he₁ (R.toNameEquiv.injective (hvw.trans hw₂.symm) ▸ he₂) rfl

private lemma hasLineStructure_psClosedFamily {Sigma : Type*} {G : CausalGraph ℤ Port2 Sigma}
    (hG : G ∈ psClosedFamily Sigma) : HasLineStructure G := by
  refine closedClosure_minimal (S := {H | HasLineStructure H})
    ⟨fun hH R ↦ hasLineStructure_renaming hH R, fun {G₀ H₀} hG₀ hle ↦ ?_,
     fun {G₁ G₂} h₁ h₂ hdisj hcomp ↦ ?_⟩ (fun G₀ hG₀ ↦ ?_) hG
  · rcases hG₀ with ⟨hports, hst, hdeg, hne⟩
    have hH₀ := CausalGraph.le_iff_eq_induce_internal.mp hle
    refine ⟨fun e he ↦ hports e (CausalGraph.edges_subset_of_le hle he),
      fun u hu ↦ CausalGraph.state_eq_of_le hle hu ▸
        hst u (CausalGraph.internal_subset_of_le hle hu), fun u hu ↦ ?_,
      fun hel her ↦ hne (CausalGraph.edges_subset_of_le hle hel)
        (CausalGraph.edges_subset_of_le hle her)⟩
    have huG₀ := CausalGraph.internal_subset_of_le hle hu
    rcases hdeg u huG₀ with ⟨⟨v, hv⟩, ⟨w, hw⟩⟩
    refine ⟨⟨v, hv.imp (fun h ↦ ?_) (fun h ↦ ?_)⟩, ⟨w, hw.imp (fun h ↦ ?_) (fun h ↦ ?_)⟩⟩ <;>
      (rw [hH₀, CausalGraph.induce_edges]; exact ⟨h, by simp [hu, huG₀]⟩)
  · rcases h₁ with ⟨hp₁, hs₁, hd₁, hn₁⟩; rcases h₂ with ⟨hp₂, hs₂, hd₂, hn₂⟩
    refine ⟨fun e he ↦ ?_, fun u hu ↦ ?_, fun u hu ↦ ?_, fun hel her ↦ ?_⟩
    · rw [CausalGraph.join_edges hcomp] at he; exact he.elim (hp₁ e) (hp₂ e)
    · rw [CausalGraph.join_internal hcomp] at hu
      exact hu.elim (fun h ↦ CausalGraph.join_state_left hcomp h ▸ hs₁ u h)
        (fun h ↦ CausalGraph.join_state_right hcomp h ▸ hs₂ u h)
    · rw [CausalGraph.join_edges hcomp]; rw [CausalGraph.join_internal hcomp] at hu
      rcases hu with hu₁ | hu₂
      · rcases hd₁ u hu₁ with ⟨⟨v, hv⟩, ⟨w, hw⟩⟩
        exact ⟨⟨v, hv.imp Or.inl Or.inl⟩, ⟨w, hw.imp Or.inl Or.inl⟩⟩
      · rcases hd₂ u hu₂ with ⟨⟨v, hv⟩, ⟨w, hw⟩⟩
        exact ⟨⟨v, hv.imp Or.inr Or.inr⟩, ⟨w, hw.imp Or.inr Or.inr⟩⟩
    · rw [CausalGraph.join_edges hcomp] at hel her
      rcases hel with l₁ | l₂ <;> rcases her with r₁ | r₂
      · exact hn₁ l₁ r₁
      · exact absurd (G₂.edges_mem_verts r₂).1
          (Set.disjoint_left.mp hdisj (G₁.edges_mem_verts l₁).1)
      · exact absurd (G₂.edges_mem_verts l₂).1
          (Set.disjoint_left.mp hdisj (G₁.edges_mem_verts r₁).1)
      · exact hn₂ l₂ r₂
  · rcases hG₀ with ⟨R, dir, σ, hI, _, hS, hE⟩
    suffices hRG : HasLineStructure (R.actGraph G₀) by
      simpa [Renaming.symm_actGraph_actGraph] using hasLineStructure_renaming hRG R.symm
    refine ⟨fun e he ↦ ?_, fun ⟨t, x⟩ hu ↦ ?_, fun ⟨t, k⟩ hu ↦ ?_, fun {u v w} hel her ↦ ?_⟩
    · rw [hE] at he; rcases he with ⟨k, hk⟩; split_ifs at hk <;> subst hk <;> simp
    · have ht : t = 0 := (hI _).mp hu; subst ht; exact ⟨σ x, hS x⟩
    · have ht : t = 0 := (hI _).mp hu; subst ht; rw [hE]
      exact ⟨⟨⟨0, k - 1⟩, if hd : dir (k - 1) then Or.inr ⟨k - 1, by simp [hd]⟩
               else Or.inl ⟨k - 1, by simp [hd]⟩⟩,
             ⟨⟨0, k + 1⟩, if hd : dir k then Or.inl ⟨k, by simp [hd]⟩
               else Or.inr ⟨k, by simp [hd]⟩⟩⟩
    · rw [hE] at hel her; rcases hel with ⟨k₁, hk₁⟩; rcases her with ⟨k₂, hk₂⟩
      by_cases h₁ : dir k₁ <;> by_cases h₂ : dir k₂ <;>
        simp only [h₁, h₂, Bool.false_eq_true, ↓reduceIte] at hk₁ hk₂
      · exact nomatch congrArg (·.1.port) hk₁
      · exact nomatch congrArg (·.1.port) hk₁
      · intro hvw
        have h1 : k₁ + 1 = u.pos ∧ k₁ = v.pos :=
          ⟨congrArg (·.1.vertex.pos) hk₁.symm, congrArg (·.2.vertex.pos) hk₁.symm⟩
        have h2 : k₂ = u.pos ∧ k₂ + 1 = w.pos :=
          ⟨congrArg (·.1.vertex.pos) hk₂.symm, congrArg (·.2.vertex.pos) hk₂.symm⟩
        have hp : v.pos = w.pos := congrArg Name.pos hvw
        omega
      · exact nomatch congrArg (·.1.port) hk₂

theorem psClosedFamily_edge_ports {Sigma : Type*} {G : CausalGraph ℤ Port2 Sigma}
    (hG : G ∈ psClosedFamily Sigma) {e : PortName ℤ Port2 × PortName ℤ Port2} (he : e ∈ G.edges) :
    (e.1.port = .l ∧ e.2.port = .r) ∨ (e.1.port = .r ∧ e.2.port = .l) :=
  (hasLineStructure_psClosedFamily hG).1 e he

theorem psClosedFamily_state_isSome {Sigma : Type*} {G : CausalGraph ℤ Port2 Sigma}
    (hG : G ∈ psClosedFamily Sigma) {u : Name ℤ} (hu : u ∈ G.internal) :
    ∃ s : Sigma, G.state u = some s := (hasLineStructure_psClosedFamily hG).2.1 u hu

theorem psClosedFamily_internal_port_edges {Sigma : Type*} {G : CausalGraph ℤ Port2 Sigma}
    (hG : G ∈ psClosedFamily Sigma) {u : Name ℤ} (hu : u ∈ G.internal) :
    (∃ v : Name ℤ, (⟨u, .l⟩, ⟨v, .r⟩) ∈ G.edges ∨ (⟨v, .r⟩, ⟨u, .l⟩) ∈ G.edges) ∧
      (∃ w : Name ℤ, (⟨u, .r⟩, ⟨w, .l⟩) ∈ G.edges ∨ (⟨w, .l⟩, ⟨u, .r⟩) ∈ G.edges) :=
  (hasLineStructure_psClosedFamily hG).2.2.1 u hu

theorem psClosedFamily_past_out_edges {Sigma : Type*} {G : CausalGraph ℤ Port2 Sigma}
    (hG : G ∈ psClosedFamily Sigma) {u : Name ℤ} (hu : u ∈ G.past) :
    (∃ v : Name ℤ, (⟨u, .l⟩, ⟨v, .r⟩) ∈ G.edges) ∧
      (∃ w : Name ℤ, (⟨u, .r⟩, ⟨w, .l⟩) ∈ G.edges) := by
  rw [CausalGraph.mem_past_iff] at hu
  rcases psClosedFamily_internal_port_edges hG hu.1 with ⟨⟨v, hv⟩, ⟨w, hw⟩⟩
  exact ⟨⟨v, hv.resolve_right fun h ↦ hu.2 v (G.adj_iff.mpr ⟨.r, .l, h⟩)⟩,
    ⟨w, hw.resolve_right fun h ↦ hu.2 w (G.adj_iff.mpr ⟨.l, .r, h⟩)⟩⟩

theorem psClosedFamily_out_neighbors_ne {Sigma : Type*} {G : CausalGraph ℤ Port2 Sigma}
    (hG : G ∈ psClosedFamily Sigma) {u v w : Name ℤ}
    (hel : (⟨u, .l⟩, ⟨v, .r⟩) ∈ G.edges) (her : (⟨u, .r⟩, ⟨w, .l⟩) ∈ G.edges) : v ≠ w :=
  (hasLineStructure_psClosedFamily hG).2.2.2 hel her

private lemma edge_eq_of_touch_twoPort_source {X Sigma : Type*} (G : CausalGraph X Port2 Sigma)
    {u v w : Name X} (hel : (⟨u, .l⟩, ⟨v, .r⟩) ∈ G.edges) (her : (⟨u, .r⟩, ⟨w, .l⟩) ∈ G.edges)
    {e : PortName X Port2 × PortName X Port2} (he : e ∈ G.edges)
    (htouch : e.1.vertex = u ∨ e.2.vertex = u) :
    e = (⟨u, .l⟩, ⟨v, .r⟩) ∨ e = (⟨u, .r⟩, ⟨w, .l⟩) := by
  rcases e with ⟨⟨a, p⟩, ⟨b, q⟩⟩
  rcases htouch with rfl | rfl
  · cases p
    · exact Or.inl (Prod.ext rfl ((G.port_saturated he hel).2.mp rfl))
    · exact Or.inr (Prod.ext rfl ((G.port_saturated he her).2.mp rfl))
  · cases q
    · exact absurd rfl (G.port_saturated hel he).1
    · exact absurd rfl (G.port_saturated her he).1

private noncomputable def flipPastPortGraph {X Sigma : Type*} (G : CausalGraph X Port2 Sigma)
    (u v w : Name X) (su' sv' sw' : Sigma) : PortGraph (Name X) Port2 Sigma :=
  let u' : Name X := ⟨u.time + 1, u.pos⟩
  { internal := insert u' (G.internal \ {u})
    border := G.border
    edges := insert (⟨v, .r⟩, ⟨u', .l⟩) (insert (⟨w, .l⟩, ⟨u', .r⟩)
      (G.edges \ {(⟨u, .l⟩, ⟨v, .r⟩), (⟨u, .r⟩, ⟨w, .l⟩)}))
    state := fun z ↦
      @ite _ (z = u') (Classical.propDecidable _) (some su') <|
      @ite _ (z = v) (Classical.propDecidable _) (some sv') <|
      @ite _ (z = w) (Classical.propDecidable _) (some sw') <|
      @ite _ (z = u) (Classical.propDecidable _) none (G.state z) }

private lemma isCausalGraph_flipPastPortGraph {X Sigma : Type*} (G : CausalGraph X Port2 Sigma)
    {u v w : Name X} (hu : u ∈ G.internal) (hv : v ∈ G.internal) (hw : w ∈ G.internal)
    (hel : (⟨u, .l⟩, ⟨v, .r⟩) ∈ G.edges) (her : (⟨u, .r⟩, ⟨w, .l⟩) ∈ G.edges)
    (su' sv' sw' : Sigma) : IsCausalGraph (flipPastPortGraph G u v w su' sv' sw') := by
  classical
  let u' : Name X := ⟨u.time + 1, u.pos⟩
  have hu'u : u' ≠ u := fun h ↦ by have ht := congrArg Name.time h; simp [u'] at ht
  have hu'notV : u' ∉ G.verts := fun hV ↦
    hu'u (G.unique_pos hV (G.mem_verts_iff.mpr (Or.inl hu)) rfl)
  have hvu : v ≠ u := fun h ↦ G.acyclic u (.single ((G.toDigraph_adj u u).mpr
    (G.adj_iff.mpr ⟨.l, .r, h ▸ hel⟩)))
  have hwu : w ≠ u := fun h ↦ G.acyclic u (.single ((G.toDigraph_adj u u).mpr
    (G.adj_iff.mpr ⟨.r, .l, h ▸ her⟩)))
  have hvu' : v ≠ u' := fun h ↦ hu'notV (h ▸ G.mem_verts_iff.mpr (Or.inl hv))
  have hwu' : w ≠ u' := fun h ↦ hu'notV (h ▸ G.mem_verts_iff.mpr (Or.inl hw))
  have hrem_u : ∀ {e}, e ∈ G.edges \ {(⟨u, .l⟩, ⟨v, .r⟩), (⟨u, .r⟩, ⟨w, .l⟩)} →
      e.1.vertex ≠ u ∧ e.2.vertex ≠ u := fun ⟨he, hne⟩ ↦
    ⟨fun h ↦ hne (edge_eq_of_touch_twoPort_source G hel her he (Or.inl h)),
     fun h ↦ hne (edge_eq_of_touch_twoPort_source G hel her he (Or.inr h))⟩
  have hrem_u' : ∀ {e}, e ∈ G.edges → e.1.vertex ≠ u' ∧ e.2.vertex ≠ u' := fun he ↦
    ⟨fun h ↦ hu'notV (h ▸ (G.edges_mem_verts he).1),
     fun h ↦ hu'notV (h ▸ (G.edges_mem_verts he).2)⟩
  have hadj : ∀ {a b}, (flipPastPortGraph G u v w su' sv' sw').toDigraph.Adj a b →
      b ≠ u' → G.toDigraph.Adj a b := fun {a b} hab hbu' ↦ by
    rw [PortGraph.toDigraph_adj, PortGraph.adj_iff] at hab
    rcases hab with ⟨p, q, h1 | h2 | ⟨he, _⟩⟩
    · exact absurd (congrArg (·.2.vertex) h1) hbu'
    · exact absurd (congrArg (·.2.vertex) h2) hbu'
    · exact (G.toDigraph_adj a b).mpr (G.adj_iff.mpr ⟨p, q, he⟩)
  have hsink : ∀ c, ¬ (flipPastPortGraph G u v w su' sv' sw').toDigraph.Adj u' c := fun c hc ↦ by
    rw [PortGraph.toDigraph_adj, PortGraph.adj_iff] at hc
    rcases hc with ⟨_, _, h1 | h2 | ⟨he, _⟩⟩
    · exact hvu' (congrArg (·.1.vertex) h1).symm
    · exact hwu' (congrArg (·.1.vertex) h2).symm
    · exact (hrem_u' he).1 rfl
  have hacyc : (flipPastPortGraph G u v w su' sv' sw').toDigraph.IsAcyclic := fun a ha ↦ by
    have htr : ∀ {x y}, TransGen (flipPastPortGraph G u v w su' sv' sw').toDigraph.Adj x y →
        y ≠ u' → TransGen G.toDigraph.Adj x y := fun hab hy ↦ by
      induction hab with
      | single hac => exact .single (hadj hac hy)
      | @tail c d _ hcd ih => exact (ih fun h ↦ hsink d (h ▸ hcd)).tail (hadj hcd hy)
    rcases TransGen.head'_iff.mp ha with ⟨b, hab, _⟩
    exact G.acyclic a (htr ha fun h ↦ hsink b (h ▸ hab))
  refine { state_none := fun z hz ↦ ?_, disjoint_internal_border := Set.disjoint_left.mpr ?_,
           edges_mem_verts := fun e he ↦ ?_, edges_not_both_border := fun e he ↦ ?_,
           border_attached := fun b hb ↦ ?_, port_saturated := fun e₁ he₁ e₂ he₂ ↦ ?_,
           acyclic := hacyc, unique_pos := fun a ha b hb hp ↦ ?_,
           chainFinite := (isChainFinite_iff_no_infinite_walk hacyc).mpr
             ⟨fun ⟨f, hf⟩ ↦ G.acyclic.not_exists_infinite_forward_walk G.chainFinite
                ⟨f, fun n ↦ hadj (hf n) fun h ↦ hsink (f (n + 2)) (h ▸ hf (n + 1))⟩,
              fun ⟨f, hf⟩ ↦ G.acyclic.not_exists_infinite_backward_walk G.chainFinite
                ⟨fun n ↦ f (n + 1), fun n ↦ hadj (hf (n + 1)) fun h ↦ hsink (f n) (h ▸ hf n)⟩⟩ }
  · simp only [flipPastPortGraph, Set.mem_insert_iff, Set.mem_sdiff,
      Set.mem_singleton_iff] at hz ⊢
    by_cases hzu' : z = u'; · exact absurd (Or.inl hzu') hz
    by_cases hzv : z = v; · exact absurd (Or.inr ⟨hzv ▸ hv, hzv ▸ hvu⟩) hz
    by_cases hzw : z = w; · exact absurd (Or.inr ⟨hzw ▸ hw, hzw ▸ hwu⟩) hz
    by_cases hzu : z = u
    · simp [u', hzu, hu'u.symm, hvu.symm, hwu.symm]
    · simp only [u', hzu', hzv, hzw, hzu, ↓reduceIte]
      exact G.state_eq_none fun hzG ↦ hz (Or.inr ⟨hzG, hzu⟩)
  · rintro z (rfl | ⟨hzG, _⟩) hzB
    · exact hu'notV (G.mem_verts_iff.mpr (Or.inr hzB))
    · exact G.not_mem_border_of_mem_internal hzG hzB
  · simp only [PortGraph.verts_def, flipPastPortGraph, Set.mem_union, Set.mem_insert_iff,
      Set.mem_sdiff, Set.mem_singleton_iff] at he ⊢
    rcases he with rfl | rfl | he
    · exact ⟨Or.inl (Or.inr ⟨hv, hvu⟩), Or.inl (Or.inl rfl)⟩
    · exact ⟨Or.inl (Or.inr ⟨hw, hwu⟩), Or.inl (Or.inl rfl)⟩
    · rcases G.edges_mem_verts he.1 with ⟨h1, h2⟩; rcases hrem_u he with ⟨h1u, h2u⟩
      exact ⟨(G.mem_verts_iff.mp h1).imp (fun h ↦ Or.inr ⟨h, h1u⟩) id,
        (G.mem_verts_iff.mp h2).imp (fun h ↦ Or.inr ⟨h, h2u⟩) id⟩
  · simp only [flipPastPortGraph, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff] at he ⊢
    rcases he with rfl | rfl | he
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
    · rcases hrem_u he with ⟨h1u, h2u⟩
      exact (G.edges_not_both_border he.1).imp (fun h ↦ Or.inr ⟨h, h1u⟩) (fun h ↦ Or.inr ⟨h, h2u⟩)
  · obtain ⟨e, he, heb⟩ := G.border_attached hb
    refine ⟨e, Or.inr (Or.inr ⟨he, fun h ↦ ?_⟩), heb⟩
    rcases h with rfl | rfl <;> rcases heb with rfl | rfl <;>
      exact G.not_mem_border_of_mem_internal ‹_› hb
  · have hvr : ∀ {e}, e ∈ G.edges \ {(⟨u, .l⟩, ⟨v, .r⟩), (⟨u, .r⟩, ⟨w, .l⟩)} →
        e.1 ≠ ⟨v, .r⟩ ∧ e.2 ≠ ⟨v, .r⟩ := fun ⟨he, hne⟩ ↦
      ⟨(G.port_saturated he hel).1,
       fun h ↦ hne (Or.inl (Prod.ext ((G.port_saturated he hel).2.mpr h) h))⟩
    have hwl : ∀ {e}, e ∈ G.edges \ {(⟨u, .l⟩, ⟨v, .r⟩), (⟨u, .r⟩, ⟨w, .l⟩)} →
        e.1 ≠ ⟨w, .l⟩ ∧ e.2 ≠ ⟨w, .l⟩ := fun ⟨he, hne⟩ ↦
      ⟨(G.port_saturated he her).1,
       fun h ↦ hne (Or.inr (Prod.ext ((G.port_saturated he her).2.mpr h) h))⟩
    rcases he₁ with rfl | rfl | he₁ <;> rcases he₂ with rfl | rfl | he₂
    · exact ⟨fun h ↦ hvu' (congrArg PortRef.vertex h), by simp⟩
    · exact ⟨fun h ↦ hvu' (congrArg PortRef.vertex h),
        ⟨fun h ↦ by simp at h, fun h ↦ by simp at h⟩⟩
    · exact ⟨fun h ↦ (hvr he₂).2 h.symm, ⟨fun h ↦ False.elim ((hvr he₂).1 h.symm),
        fun h ↦ False.elim ((hrem_u' he₂.1).2 (congrArg PortRef.vertex h.symm))⟩⟩
    · exact ⟨fun h ↦ hwu' (congrArg PortRef.vertex h),
        ⟨fun h ↦ by simp at h, fun h ↦ by simp at h⟩⟩
    · exact ⟨fun h ↦ hwu' (congrArg PortRef.vertex h), by simp⟩
    · exact ⟨fun h ↦ (hwl he₂).2 h.symm, ⟨fun h ↦ False.elim ((hwl he₂).1 h.symm),
        fun h ↦ False.elim ((hrem_u' he₂.1).2 (congrArg PortRef.vertex h.symm))⟩⟩
    · exact ⟨fun h ↦ (hrem_u' he₁.1).1 (congrArg PortRef.vertex h),
        ⟨fun h ↦ False.elim ((hvr he₁).1 h),
         fun h ↦ False.elim ((hrem_u' he₁.1).2 (congrArg PortRef.vertex h))⟩⟩
    · exact ⟨fun h ↦ (hrem_u' he₁.1).1 (congrArg PortRef.vertex h),
        ⟨fun h ↦ False.elim ((hwl he₁).1 h),
         fun h ↦ False.elim ((hrem_u' he₁.1).2 (congrArg PortRef.vertex h))⟩⟩
    · exact G.port_saturated he₁.1 he₂.1
  · simp only [PortGraph.verts_def, flipPastPortGraph, Set.mem_union, Set.mem_insert_iff,
      Set.mem_sdiff, Set.mem_singleton_iff] at ha hb
    have hV : ∀ {z}, (z = u' ∨ z ∈ G.internal ∧ z ≠ u) ∨ z ∈ G.border →
        z = u' ∨ (z ∈ G.verts ∧ z ≠ u) := fun h ↦
      h.elim (fun h1 ↦ h1.imp id fun ⟨hI, hne⟩ ↦ ⟨G.mem_verts_iff.mpr (Or.inl hI), hne⟩)
        fun hB ↦ Or.inr ⟨G.mem_verts_iff.mpr (Or.inr hB),
          fun h ↦ G.not_mem_border_of_mem_internal hu (h ▸ hB)⟩
    rcases hV ha with rfl | ⟨haV, hau⟩ <;> rcases hV hb with rfl | ⟨hbV, hbu⟩
    · rfl
    · exact absurd (G.unique_pos hbV (G.mem_verts_iff.mpr (Or.inl hu)) hp.symm) hbu
    · exact absurd (G.unique_pos haV (G.mem_verts_iff.mpr (Or.inl hu)) hp) hau
    · exact G.unique_pos haV hbV hp

/-- Local past-vertex rewrite on a causal graph `G`: replaces source vertex `u` with
`u' = ⟨u.time + 1, u.pos⟩`, flips its two outgoing edges `(⟨u, .l⟩, ⟨v, .r⟩)` and
`(⟨u, .r⟩, ⟨w, .l⟩)` into incoming edges `(⟨v, .r⟩, ⟨u', .l⟩)` and `(⟨w, .l⟩, ⟨u', .r⟩)`, and
assigns updated states `su'`, `sv'`, `sw'` to `u'`, `v`, `w`. -/
noncomputable def flipPastVertex {X Sigma : Type*} (G : CausalGraph X Port2 Sigma) {u v w : Name X}
    (hu : u ∈ G.internal) (hv : v ∈ G.internal) (hw : w ∈ G.internal)
    (hel : (⟨u, .l⟩, ⟨v, .r⟩) ∈ G.edges) (her : (⟨u, .r⟩, ⟨w, .l⟩) ∈ G.edges)
    (su' sv' sw' : Sigma) : CausalGraph X Port2 Sigma :=
  ⟨flipPastPortGraph G u v w su' sv' sw',
    isCausalGraph_flipPastPortGraph G hu hv hw hel her su' sv' sw'⟩

@[simp, grind =] theorem flipPastVertex_internal {X Sigma : Type*} (G : CausalGraph X Port2 Sigma)
    {u v w : Name X} (hu : u ∈ G.internal) (hv : v ∈ G.internal) (hw : w ∈ G.internal)
    (hel : (⟨u, .l⟩, ⟨v, .r⟩) ∈ G.edges) (her : (⟨u, .r⟩, ⟨w, .l⟩) ∈ G.edges)
    (su' sv' sw' : Sigma) :
    (flipPastVertex G hu hv hw hel her su' sv' sw').internal =
      insert ⟨u.time + 1, u.pos⟩ (G.internal \ {u}) := by rw [CausalGraph.internal_def]; rfl

@[simp, grind =] theorem flipPastVertex_border {X Sigma : Type*} (G : CausalGraph X Port2 Sigma)
    {u v w : Name X} (hu : u ∈ G.internal) (hv : v ∈ G.internal) (hw : w ∈ G.internal)
    (hel : (⟨u, .l⟩, ⟨v, .r⟩) ∈ G.edges) (her : (⟨u, .r⟩, ⟨w, .l⟩) ∈ G.edges)
    (su' sv' sw' : Sigma) :
    (flipPastVertex G hu hv hw hel her su' sv' sw').border = G.border := by
  rw [CausalGraph.border_def]; rfl

@[simp, grind =] theorem flipPastVertex_edges {X Sigma : Type*} (G : CausalGraph X Port2 Sigma)
    {u v w : Name X} (hu : u ∈ G.internal) (hv : v ∈ G.internal) (hw : w ∈ G.internal)
    (hel : (⟨u, .l⟩, ⟨v, .r⟩) ∈ G.edges) (her : (⟨u, .r⟩, ⟨w, .l⟩) ∈ G.edges)
    (su' sv' sw' : Sigma) :
    (flipPastVertex G hu hv hw hel her su' sv' sw').edges =
      insert (⟨v, .r⟩, ⟨⟨u.time + 1, u.pos⟩, .l⟩) (insert (⟨w, .l⟩, ⟨⟨u.time + 1, u.pos⟩, .r⟩)
        (G.edges \ {(⟨u, .l⟩, ⟨v, .r⟩), (⟨u, .r⟩, ⟨w, .l⟩)})) := by
  rw [CausalGraph.edges_def]; rfl

theorem flipPastVertex_state {X Sigma : Type*} [DecidableEq X] (G : CausalGraph X Port2 Sigma)
    {u v w : Name X} (hu : u ∈ G.internal) (hv : v ∈ G.internal) (hw : w ∈ G.internal)
    (hel : (⟨u, .l⟩, ⟨v, .r⟩) ∈ G.edges) (her : (⟨u, .r⟩, ⟨w, .l⟩) ∈ G.edges)
    (su' sv' sw' : Sigma) (z : Name X) :
    (flipPastVertex G hu hv hw hel her su' sv' sw').state z =
      if z = ⟨u.time + 1, u.pos⟩ then some su' else if z = v then some sv'
      else if z = w then some sw' else if z = u then none else G.state z := by
  rw [flipPastVertex, state_mk_apply]; dsimp [flipPastPortGraph]; congr

@[simp] theorem flipPastVertex_verts {X Sigma : Type*} (G : CausalGraph X Port2 Sigma)
    {u v w : Name X} (hu : u ∈ G.internal) (hv : v ∈ G.internal) (hw : w ∈ G.internal)
    (hel : (⟨u, .l⟩, ⟨v, .r⟩) ∈ G.edges) (her : (⟨u, .r⟩, ⟨w, .l⟩) ∈ G.edges)
    (su' sv' sw' : Sigma) :
    (flipPastVertex G hu hv hw hel her su' sv' sw').verts =
      insert ⟨u.time + 1, u.pos⟩ (G.verts \ {u}) := by
  rw [CausalGraph.verts_def, flipPastVertex_internal, flipPastVertex_border, CausalGraph.verts_def]
  have huB : u ∉ G.border := G.not_mem_border_of_mem_internal hu
  ext z; simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.imp id fun ⟨hI, hne⟩ ↦ ⟨Or.inl hI, hne⟩)
      fun hB ↦ Or.inr ⟨Or.inr hB, fun e ↦ huB (e ▸ hB)⟩,
    fun h ↦ h.elim (Or.inl ∘ Or.inl) fun ⟨hIB, hne⟩ ↦
      hIB.elim (fun hI ↦ Or.inl (Or.inr ⟨hI, hne⟩)) Or.inr⟩

theorem flipPastVertex_posSet_verts {X Sigma : Type*} (G : CausalGraph X Port2 Sigma)
    {u v w : Name X} (hu : u ∈ G.internal) (hv : v ∈ G.internal) (hw : w ∈ G.internal)
    (hel : (⟨u, .l⟩, ⟨v, .r⟩) ∈ G.edges) (her : (⟨u, .r⟩, ⟨w, .l⟩) ∈ G.edges)
    (su' sv' sw' : Sigma) :
    Name.posSet (flipPastVertex G hu hv hw hel her su' sv' sw').verts = Name.posSet G.verts := by
  rw [flipPastVertex_verts]; ext x
  simp only [Name.mem_posSet_iff, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
  refine ⟨?_, fun ⟨t, htV⟩ ↦ ?_⟩
  · rintro ⟨t, h | ⟨htV, _⟩⟩
    · have hx : x = u.pos := congrArg Name.pos h
      exact hx ▸ ⟨u.time, G.mem_verts_iff.mpr (Or.inl hu)⟩
    · exact ⟨t, htV⟩
  · by_cases htu : (⟨t, x⟩ : Name X) = u
    · have hx : x = u.pos := congrArg Name.pos htu
      exact hx ▸ ⟨u.time + 1, Or.inl rfl⟩
    · exact ⟨t, Or.inr ⟨htV, htu⟩⟩

private lemma flipPastVertex_congr {X Sigma : Type*} {G H : CausalGraph X Port2 Sigma}
    (hGH : G = H) {u v w : Name X} {hu : u ∈ G.internal} {hv : v ∈ G.internal}
    {hw : w ∈ G.internal} {hel : (⟨u, .l⟩, ⟨v, .r⟩) ∈ G.edges}
    {her : (⟨u, .r⟩, ⟨w, .l⟩) ∈ G.edges} {hu' hv' hw' hel' her'} (su' sv' sw' : Sigma) :
    flipPastVertex G hu hv hw hel her su' sv' sw' =
      flipPastVertex H (u := u) (v := v) (w := w) hu' hv' hw' hel' her' su' sv' sw' := by
  subst hGH; rfl

/-- `flipPastVertex` commutes with any vertex renaming `R : Renaming X`. -/
theorem actGraph_flipPastVertex {X Sigma : Type*} (R : Renaming X) (G : CausalGraph X Port2 Sigma)
    {u v w : Name X} (hu : u ∈ G.internal) (hv : v ∈ G.internal) (hw : w ∈ G.internal)
    (hel : (⟨u, .l⟩, ⟨v, .r⟩) ∈ G.edges) (her : (⟨u, .r⟩, ⟨w, .l⟩) ∈ G.edges)
    (su' sv' sw' : Sigma) :
    R.actGraph (flipPastVertex G hu hv hw hel her su' sv' sw') =
      flipPastVertex (R.actGraph G) (u := R.toNameEquiv u) (v := R.toNameEquiv v)
        (w := R.toNameEquiv w) (by rw [Renaming.actGraph_internal]; exact ⟨u, hu, rfl⟩)
        (by rw [Renaming.actGraph_internal]; exact ⟨v, hv, rfl⟩)
        (by rw [Renaming.actGraph_internal]; exact ⟨w, hw, rfl⟩)
        (by rw [Renaming.actGraph_edges]; exact ⟨_, hel, by simp⟩)
        (by rw [Renaming.actGraph_edges]; exact ⟨_, her, by simp⟩) su' sv' sw' := by
  classical
  have hu' : R.toNameEquiv ⟨u.time + 1, u.pos⟩ =
      ⟨(R.toNameEquiv u).time + 1, (R.toNameEquiv u).pos⟩ := by ext <;> simp [Int.add_right_comm]
  let φ := Prod.map (PortRef.mapEquiv (Pi := Port2) R.toNameEquiv)
    (PortRef.mapEquiv (Pi := Port2) R.toNameEquiv)
  have hφ : Injective φ :=
    ((PortRef.mapEquiv _).injective).prodMap ((PortRef.mapEquiv _).injective)
  refine causalGraph_ext_of_internal_edges ?_ ?_ fun z _ ↦ ?_
  · ext z; simp only [Renaming.actGraph_internal, flipPastVertex_internal, Set.mem_image,
      Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff, ← hu']
    exact ⟨fun ⟨a, ha, hza⟩ ↦ hza ▸ ha.imp (congrArg R.toNameEquiv) fun ⟨hI, hne⟩ ↦
        ⟨⟨a, hI, rfl⟩, fun h ↦ hne (R.toNameEquiv.injective h)⟩,
      fun h ↦ h.elim (fun hz ↦ ⟨_, Or.inl rfl, hz.symm⟩) fun ⟨⟨a, hI, hza⟩, hne⟩ ↦
        ⟨a, Or.inr ⟨hI, fun e ↦ hne (hza ▸ congrArg R.toNameEquiv e)⟩, hza⟩⟩
  · ext e; simp only [Renaming.actGraph_edges, flipPastVertex_edges, Set.mem_image,
      Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    change (∃ a, (a = _ ∨ a = _ ∨ a ∈ G.edges ∧ _) ∧ φ a = e) ↔ _
    have h1 : φ (⟨v, .r⟩, ⟨⟨u.time + 1, u.pos⟩, .l⟩) =
        (⟨R.toNameEquiv v, .r⟩, ⟨⟨(R.toNameEquiv u).time + 1, (R.toNameEquiv u).pos⟩, .l⟩) := by
      simp [φ, hu']
    have h2 : φ (⟨w, .l⟩, ⟨⟨u.time + 1, u.pos⟩, .r⟩) =
        (⟨R.toNameEquiv w, .l⟩, ⟨⟨(R.toNameEquiv u).time + 1, (R.toNameEquiv u).pos⟩, .r⟩) := by
      simp [φ, hu']
    have h3 : φ (⟨u, .l⟩, ⟨v, .r⟩) = (⟨R.toNameEquiv u, .l⟩, ⟨R.toNameEquiv v, .r⟩) := by simp [φ]
    have h4 : φ (⟨u, .r⟩, ⟨w, .l⟩) = (⟨R.toNameEquiv u, .r⟩, ⟨R.toNameEquiv w, .l⟩) := by simp [φ]
    rw [← h1, ← h2, ← h3, ← h4]
    refine ⟨?_, ?_⟩
    · rintro ⟨a, rfl | rfl | ⟨ha, hne⟩, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨⟨a, ha, rfl⟩, fun h ↦ hne (h.imp (hφ ·) (hφ ·))⟩)
    · rintro (rfl | rfl | ⟨⟨a, ha, rfl⟩, hne⟩)
      · exact ⟨_, Or.inl rfl, rfl⟩
      · exact ⟨_, Or.inr (Or.inl rfl), rfl⟩
      · exact ⟨a, Or.inr (Or.inr ⟨ha, fun h ↦ hne (h.imp (congrArg φ) (congrArg φ))⟩), rfl⟩
  · rw [Renaming.actGraph_state, flipPastVertex_state, flipPastVertex_state]
    have eq_iff : ∀ a : Name X, R.toNameEquiv.symm z = a ↔ z = R.toNameEquiv a :=
      fun _ ↦ R.toNameEquiv.symm_apply_eq
    simp only [eq_iff, hu', Renaming.actGraph_state]

private lemma isStandardLineGraph_flip_timeZero {Sigma : Type*} {L : CausalGraph ℤ Port2 Sigma}
    {dir : ℤ → Bool} {σ : ℤ → Sigma} (hI : ∀ u : Name ℤ, u ∈ L.internal ↔ u.time = 0)
    (hB : L.border = ∅) (hS : ∀ x : ℤ, L.state ⟨0, x⟩ = some (σ x))
    (hE : L.edges = {e | ∃ k : ℤ, if dir k then e = (⟨⟨0, k⟩, .r⟩, ⟨⟨0, k + 1⟩, .l⟩)
      else e = (⟨⟨0, k + 1⟩, .l⟩, ⟨⟨0, k⟩, .r⟩)})
    {a b c : Name ℤ} (ha : a ∈ L.internal) (hb : b ∈ L.internal) (hc : c ∈ L.internal)
    (h_l : (⟨a, .l⟩, ⟨b, .r⟩) ∈ L.edges) (h_r : (⟨a, .r⟩, ⟨c, .l⟩) ∈ L.edges)
    (sa' sb' sc' : Sigma) :
    IsStandardLineGraph (flipPastVertex L ha hb hc h_l h_r sa' sb' sc') := by
  let k : ℤ := a.pos
  have ha₀ : a = ⟨0, k⟩ := Name.ext ((hI a).mp ha) rfl
  have hb₀ : b = ⟨0, k - 1⟩ ∧ dir (k - 1) = false := by
    have hl' := h_l; rw [ha₀, hE] at hl'; rcases hl' with ⟨m, hm⟩
    by_cases hd : dir m <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hm
    · exact nomatch congrArg (·.1.port) hm
    · have hmk : m = k - 1 := by have hp := congrArg (·.1.vertex.pos) hm.symm; dsimp at hp; omega
      subst hmk; exact ⟨congrArg (·.2.vertex) hm, Bool.eq_false_iff.mpr hd⟩
  have hc₀ : c = ⟨0, k + 1⟩ ∧ dir k = true := by
    have hr' := h_r; rw [ha₀, hE] at hr'; rcases hr' with ⟨m, hm⟩
    by_cases hd : dir m <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hm
    · have hmk : m = k := congrArg (·.1.vertex.pos) hm.symm
      subst hmk; exact ⟨congrArg (·.2.vertex) hm, hd⟩
    · exact nomatch congrArg (·.1.port) hm
  let R_s : Renaming ℤ := ⟨Equiv.refl ℤ, fun x ↦ if x = k then -1 else 0⟩
  let dir' : ℤ → Bool := fun m ↦ if m = k - 1 then true else if m = k then false else dir m
  let σ' : ℤ → Sigma := fun m ↦
    if m = k then sa' else if m = k - 1 then sb' else if m = k + 1 then sc' else σ m
  refine ⟨R_s, dir', σ', fun u ↦ ?_, ?_, fun x ↦ ?_, ?_⟩
  · rw [Renaming.actGraph_internal, flipPastVertex_internal]
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff]
    refine ⟨?_, fun htu ↦ ?_⟩
    · rintro ⟨w, rfl | ⟨hwI, hwa⟩, hzw⟩
      · have ht := congrArg Name.time hzw.symm; dsimp only [R_s] at ht; simpa [ha₀] using ht
      · have hwt : w.time = 0 := (hI w).mp hwI
        have hwk : w.pos ≠ k := fun hp ↦ hwa (Name.ext (hwt.trans ((hI a).mp ha).symm) hp)
        have ht := congrArg Name.time hzw.symm; dsimp only [R_s] at ht
        simpa [hwt, hwk] using ht
    · rw [show u = ⟨0, u.pos⟩ from Name.ext htu rfl]
      by_cases hxk : u.pos = k
      · exact ⟨⟨1, k⟩, Or.inl (by simp [ha₀]), by dsimp only [R_s]; simp [toNameEquiv_mk, hxk]⟩
      · exact ⟨⟨0, u.pos⟩,
          Or.inr ⟨(hI _).mpr rfl, fun h ↦ hxk (by simpa [ha₀] using congrArg Name.pos h)⟩,
          by dsimp only [R_s]; simp [toNameEquiv_mk, hxk]⟩
  · rw [Renaming.actGraph_border, flipPastVertex_border, hB, Set.image_empty]
  · rw [Renaming.actGraph_state, flipPastVertex_state]
    by_cases hxk : x = k
    · subst hxk
      rw [show R_s.toNameEquiv.symm ⟨0, k⟩ = ⟨1, k⟩ by dsimp only [R_s]; simp [toNameEquiv_symm_mk]]
      dsimp only [σ']; simp [ha₀]
    · rw [show R_s.toNameEquiv.symm ⟨0, x⟩ = ⟨0, x⟩ by
        dsimp only [R_s]; simp [toNameEquiv_symm_mk, hxk]]
      dsimp only [σ']
      simp only [ha₀, hb₀.1, hc₀.1, Name.mk.injEq, zero_add, show (0 : ℤ) ≠ 1 by decide,
        false_and, true_and, hxk, ↓reduceIte, hS x]
      by_cases hxb : x = k - 1; · simp [hxb]
      by_cases hxc : x = k + 1; · have h1 : k + 1 ≠ k - 1 := by omega
                                  simp [hxc, h1]
      simp [hxb, hxc]
  · rw [Renaming.actGraph_edges, flipPastVertex_edges]; ext e
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_sdiff, Set.mem_singleton_iff,
      Set.mem_ofPred]
    refine ⟨?_, ?_⟩
    · rintro ⟨e₀, rfl | rfl | ⟨he₀, hne₀⟩, rfl⟩
      · refine ⟨k - 1, ?_⟩; have hk1 : k - 1 ≠ k := by omega
        dsimp only [dir', R_s]; simp [toNameEquiv_mk, hb₀.1, ha₀, hk1]
      · refine ⟨k, ?_⟩
        have hk1 : k ≠ k - 1 := by omega
        have hk2 : k + 1 ≠ k := by omega
        dsimp only [dir', R_s]; simp [toNameEquiv_mk, hk1, hc₀.1, ha₀, hk2]
      · rw [hE] at he₀; rcases he₀ with ⟨m, hm⟩
        have hm1 : m ≠ k - 1 := fun h ↦ by
          subst h; simp only [hb₀.2, Bool.false_eq_true, ↓reduceIte] at hm
          exact hne₀ (Or.inl (by simpa [ha₀, hb₀.1, show k - 1 + 1 = k by omega] using hm))
        have hm2 : m ≠ k := fun h ↦ by
          subst h; simp only [hc₀.2, ↓reduceIte] at hm
          exact hne₀ (Or.inr (by simpa [ha₀, hc₀.1] using hm))
        have hm3 : m + 1 ≠ k := by omega
        refine ⟨m, ?_⟩; dsimp only [dir', R_s]; simp only [hm1, hm2, ↓reduceIte]
        by_cases hd : dir m <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hm ⊢ <;>
          subst hm <;> simp [toNameEquiv_mk, hm2, hm3]
    · rintro ⟨m, hm⟩
      by_cases hm1 : m = k - 1
      · cases hm1; dsimp only [dir'] at hm; simp only [↓reduceIte] at hm; subst hm
        refine ⟨_, Or.inl rfl, ?_⟩; have hk1 : k - 1 ≠ k := by omega
        dsimp only [R_s]; simp [toNameEquiv_mk, hb₀.1, ha₀, hk1, show k - 1 + 1 = k by omega]
      by_cases hm2 : m = k
      · cases hm2; dsimp only [dir'] at hm
        simp only [hm1, Bool.false_eq_true, ↓reduceIte] at hm; subst hm
        refine ⟨_, Or.inr (Or.inl rfl), ?_⟩; have hk2 : k + 1 ≠ k := by omega
        dsimp only [R_s]; simp [toNameEquiv_mk, hc₀.1, ha₀, hk2]
      dsimp only [dir'] at hm; simp only [hm1, hm2, ↓reduceIte] at hm
      have hm3 : m + 1 ≠ k := by omega
      refine ⟨e, Or.inr (Or.inr ⟨by rw [hE]; exact ⟨m, hm⟩, ?_⟩), ?_⟩
      · by_cases hd : dir m <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hm <;>
          subst hm <;> rintro (h | h) <;> rw [ha₀] at h <;>
          first | (simp at h; done)
                | (have hp := congrArg (·.1.vertex.pos) h; dsimp at hp; omega)
      · by_cases hd : dir m <;> simp only [hd, Bool.false_eq_true, ↓reduceIte] at hm <;>
          subst hm <;> (dsimp only [R_s]; simp [toNameEquiv_mk, hm2, hm3])

/-- `psClosedFamily Sigma` is closed under local past-vertex rewriting `flipPastVertex`: flipping
the two outgoing edges of any internal source vertex `u` with internal neighbours `v, w` yields a
graph remaining in `psClosedFamily Sigma`. -/
theorem flipPastVertex_mem_psClosedFamily {Sigma : Type*} {G : CausalGraph ℤ Port2 Sigma}
    (hG : G ∈ psClosedFamily Sigma) {u v w : Name ℤ}
    (hu : u ∈ G.internal) (hv : v ∈ G.internal) (hw : w ∈ G.internal)
    (hel : (⟨u, .l⟩, ⟨v, .r⟩) ∈ G.edges) (her : (⟨u, .r⟩, ⟨w, .l⟩) ∈ G.edges)
    (su' sv' sw' : Sigma) :
    flipPastVertex G hu hv hw hel her su' sv' sw' ∈ psClosedFamily Sigma := by
  let P : CausalGraph ℤ Port2 Sigma → Prop := fun H ↦
    H ∈ psClosedFamily Sigma ∧
    ∀ {a b c : Name ℤ} (ha : a ∈ H.internal) (hb : b ∈ H.internal) (hc : c ∈ H.internal)
      (h_l : (⟨a, .l⟩, ⟨b, .r⟩) ∈ H.edges) (h_r : (⟨a, .r⟩, ⟨c, .l⟩) ∈ H.edges)
      (sa' sb' sc' : Sigma), flipPastVertex H ha hb hc h_l h_r sa' sb' sc' ∈ psClosedFamily Sigma
  refine (closedClosure_minimal (S := {H | P H})
    ⟨fun {H} hH R ↦ ⟨(isClosedFamily_psClosedFamily Sigma).renaming_mem hH.1 R,
      fun {a b c} ha hb hc h_l h_r sa' sb' sc' ↦ ?_⟩,
     fun {G₀ H₀} hG₀ hle ↦ ⟨(isClosedFamily_psClosedFamily Sigma).le_mem hG₀.1 hle,
      fun {a b c} ha hb hc h_l h_r sa' sb' sc' ↦ ?_⟩,
     fun {G₁ G₂} h₁ h₂ hdisj hcomp ↦
      ⟨(isClosedFamily_psClosedFamily Sigma).disjoint_join_mem h₁.1 h₂.1 hdisj hcomp,
       fun {a b c} ha hb hc h_l h_r sa' sb' sc' ↦ ?_⟩⟩
    (fun G₀ hG₀ ↦ ⟨infiniteLineGraphs_subset_psClosedFamily Sigma hG₀,
      fun {a b c} ha hb hc h_l h_r sa' sb' sc' ↦ ?_⟩) hG).2 hu hv hw hel her su' sv' sw'
  · obtain ⟨a₀, ha₀, rfl⟩ := (Renaming.actGraph_internal R H ▸ ha : _ ∈ _ '' _)
    obtain ⟨b₀, hb₀, rfl⟩ := (Renaming.actGraph_internal R H ▸ hb : _ ∈ _ '' _)
    obtain ⟨c₀, hc₀, rfl⟩ := (Renaming.actGraph_internal R H ▸ hc : _ ∈ _ '' _)
    have hpre : ∀ {x y : Name ℤ} {p q : Port2},
        (⟨R.toNameEquiv x, p⟩, ⟨R.toNameEquiv y, q⟩) ∈ (R.actGraph H).edges →
          (⟨x, p⟩, ⟨y, q⟩) ∈ H.edges := fun heR ↦ by
      rw [Renaming.actGraph_edges] at heR; rcases heR with ⟨⟨⟨x₁, p₁⟩, ⟨y₁, q₁⟩⟩, he, hEq⟩
      simp only [Prod.map_apply, PortRef.mapEquiv_apply, Prod.mk.injEq, PortRef.mk.injEq] at hEq
      rcases hEq with ⟨⟨hx, rfl⟩, ⟨hy, rfl⟩⟩
      rwa [← R.toNameEquiv.injective hx, ← R.toNameEquiv.injective hy]
    have hmem := (isClosedFamily_psClosedFamily Sigma).renaming_mem
      (hH.2 ha₀ hb₀ hc₀ (hpre h_l) (hpre h_r) sa' sb' sc') R
    rwa [actGraph_flipPastVertex] at hmem
  · have haG := CausalGraph.internal_subset_of_le hle ha
    have hbG := CausalGraph.internal_subset_of_le hle hb
    have hcG := CausalGraph.internal_subset_of_le hle hc
    have hlG := CausalGraph.edges_subset_of_le hle h_l
    have hrG := CausalGraph.edges_subset_of_le hle h_r
    let G₀' := flipPastVertex G₀ haG hbG hcG hlG hrG sa' sb' sc'
    let U' : Set (Name ℤ) := insert ⟨a.time + 1, a.pos⟩ (H₀.internal \ {a})
    have hU'_sub : U' ⊆ G₀'.internal := flipPastVertex_internal .. ▸ Set.insert_subset_insert
      (Set.sdiff_subset_sdiff_left (CausalGraph.internal_subset_of_le hle))
    have ha'notV : (⟨a.time + 1, a.pos⟩ : Name ℤ) ∉ G₀.verts := fun hV ↦ by
      have ht := congrArg Name.time (G₀.unique_pos hV (G₀.mem_verts_iff.mpr (Or.inl haG)) rfl)
      simp at ht
    suffices hEq : flipPastVertex H₀ ha hb hc h_l h_r sa' sb' sc' = G₀'.induce U' from
      hEq ▸ (isClosedFamily_psClosedFamily Sigma).le_mem
        (hG₀.2 haG hbG hcG hlG hrG sa' sb' sc') (G₀'.induce_le U')
    refine causalGraph_ext_of_internal_edges
      (by rw [flipPastVertex_internal, G₀'.induce_internal, Set.inter_eq_right.mpr hU'_sub]) ?_
      fun z hz ↦ ?_
    · rw [flipPastVertex_edges, G₀'.induce_edges, Set.inter_eq_right.mpr hU'_sub]
      have hH₀_eq := CausalGraph.le_iff_eq_induce_internal.mp hle
      ext e; simp only [G₀', flipPastVertex_edges, Set.mem_insert_iff, Set.mem_sdiff,
        Set.mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro (rfl | rfl | ⟨heH, hne⟩)
        · exact ⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩
        · exact ⟨Or.inr (Or.inl rfl), Or.inr (Or.inl rfl)⟩
        · refine ⟨Or.inr (Or.inr ⟨CausalGraph.edges_subset_of_le hle heH, hne⟩), ?_⟩
          have hn1 : e.1.vertex ≠ a := fun h ↦
            hne (edge_eq_of_touch_twoPort_source H₀ h_l h_r heH (Or.inl h))
          have hn2 : e.2.vertex ≠ a := fun h ↦
            hne (edge_eq_of_touch_twoPort_source H₀ h_l h_r heH (Or.inr h))
          rw [hH₀_eq, CausalGraph.induce_edges,
            Set.inter_eq_right.mpr (CausalGraph.internal_subset_of_le hle)] at heH
          exact heH.2.imp (fun h ↦ Or.inr ⟨h, hn1⟩) (fun h ↦ Or.inr ⟨h, hn2⟩)
      · rintro ⟨rfl | rfl | ⟨heG, hne⟩, htouch⟩
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · refine Or.inr (Or.inr ⟨?_, hne⟩)
          rw [hH₀_eq, CausalGraph.induce_edges,
            Set.inter_eq_right.mpr (CausalGraph.internal_subset_of_le hle)]
          refine ⟨heG, ?_⟩
          rcases htouch with (h1 | ⟨h1, _⟩) | (h2 | ⟨h2, _⟩)
          · exact absurd (h1 ▸ (G₀.edges_mem_verts heG).1) ha'notV
          · exact Or.inl h1
          · exact absurd (h2 ▸ (G₀.edges_mem_verts heG).2) ha'notV
          · exact Or.inr h2
    · rw [flipPastVertex_internal] at hz
      rw [G₀'.induce_state_of_mem U' ⟨hU'_sub hz, hz⟩, flipPastVertex_state, flipPastVertex_state]
      by_cases hza' : z = ⟨a.time + 1, a.pos⟩; · simp [hza']
      by_cases hzb : z = b; · simp [hzb]
      by_cases hzc : z = c; · simp [hzc]
      rcases hz with rfl | ⟨hzH, _⟩
      · exact absurd rfl hza'
      · simp [hza', hzb, hzc, CausalGraph.state_eq_of_le hle hzH]
  · have hside : ∀ {A B : CausalGraph ℤ Port2 Sigma} (hAB_d : Disjoint A.verts B.verts)
        (hAB_c : CausalGraph.Compatible A B), P A → B ∈ psClosedFamily Sigma → a ∈ A.internal →
        ∀ (haI : a ∈ (A.join B).internal) (hbI : b ∈ (A.join B).internal)
          (hcI : c ∈ (A.join B).internal) (hlJ : (⟨a, .l⟩, ⟨b, .r⟩) ∈ (A.join B).edges)
          (hrJ : (⟨a, .r⟩, ⟨c, .l⟩) ∈ (A.join B).edges),
          flipPastVertex (A.join B) haI hbI hcI hlJ hrJ sa' sb' sc' ∈ psClosedFamily Sigma := by
      intro A B hAB_d hAB_c hPA hBm haA haI hbI hcI hlJ hrJ
      have haNotB : a ∉ B.verts := Set.disjoint_left.mp hAB_d (A.mem_verts_iff.mpr (Or.inl haA))
      have hlA : (⟨a, .l⟩, ⟨b, .r⟩) ∈ A.edges := by
        have h := hlJ; rw [CausalGraph.join_edges hAB_c] at h
        exact h.resolve_right fun hB ↦ haNotB (B.edges_mem_verts hB).1
      have hrA : (⟨a, .r⟩, ⟨c, .l⟩) ∈ A.edges := by
        have h := hrJ; rw [CausalGraph.join_edges hAB_c] at h
        exact h.resolve_right fun hB ↦ haNotB (B.edges_mem_verts hB).1
      have hbA : b ∈ A.internal := by
        have h := hbI; rw [CausalGraph.join_internal hAB_c] at h
        exact h.resolve_right fun hBI ↦
          Set.disjoint_left.mp hAB_d (A.edges_mem_verts hlA).2 (B.mem_verts_iff.mpr (Or.inl hBI))
      have hcA : c ∈ A.internal := by
        have h := hcI; rw [CausalGraph.join_internal hAB_c] at h
        exact h.resolve_right fun hBI ↦
          Set.disjoint_left.mp hAB_d (A.edges_mem_verts hrA).2 (B.mem_verts_iff.mpr (Or.inl hBI))
      let A' := flipPastVertex A haA hbA hcA hlA hrA sa' sb' sc'
      have hpos : Disjoint (Name.posSet A'.verts) (Name.posSet B.verts) := by
        rw [flipPastVertex_posSet_verts]
        exact (CausalGraph.compatible_iff_disjoint_posSet_of_disjoint_verts hAB_d).mp hAB_c
      have hA'B_c : CausalGraph.Compatible A' B :=
        CausalGraph.compatible_of_disjoint_posSet_verts hpos
      suffices hEq : flipPastVertex (A.join B) haI hbI hcI hlJ hrJ sa' sb' sc' = A'.join B from
        hEq ▸ (isClosedFamily_psClosedFamily Sigma).disjoint_posSet_join_mem
          (hPA.2 haA hbA hcA hlA hrA sa' sb' sc') hBm hpos
      refine causalGraph_ext_of_internal_edges ?_ ?_ fun z hz ↦ ?_
      · rw [flipPastVertex_internal, CausalGraph.join_internal hA'B_c, flipPastVertex_internal,
          CausalGraph.join_internal hAB_c]
        have haNotBI : a ∉ B.internal := fun h ↦ haNotB (B.mem_verts_iff.mpr (Or.inl h))
        ext x; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
        exact ⟨fun h ↦ h.elim (Or.inl ∘ Or.inl) fun ⟨hAB, hne⟩ ↦
            hAB.elim (fun hA ↦ Or.inl (Or.inr ⟨hA, hne⟩)) Or.inr,
          fun h ↦ h.elim (fun hA' ↦ hA'.imp id fun ⟨hA, hne⟩ ↦ ⟨Or.inl hA, hne⟩)
            fun hB ↦ Or.inr ⟨Or.inr hB, fun e ↦ haNotBI (e ▸ hB)⟩⟩
      · rw [flipPastVertex_edges, CausalGraph.join_edges hA'B_c, flipPastVertex_edges,
          CausalGraph.join_edges hAB_c]
        have hnelB : (⟨a, .l⟩, ⟨b, .r⟩) ∉ B.edges := fun h ↦ haNotB (B.edges_mem_verts h).1
        have hnerB : (⟨a, .r⟩, ⟨c, .l⟩) ∉ B.edges := fun h ↦ haNotB (B.edges_mem_verts h).1
        ext e; simp only [Set.mem_insert_iff, Set.mem_sdiff, Set.mem_union, Set.mem_singleton_iff]
        refine ⟨?_, ?_⟩
        · rintro (rfl | rfl | ⟨heA | heB, hne⟩)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr (Or.inl rfl))
          · exact Or.inl (Or.inr (Or.inr ⟨heA, hne⟩))
          · exact Or.inr heB
        · rintro ((rfl | rfl | ⟨heA, hne⟩) | heB)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr ⟨Or.inl heA, hne⟩)
          · exact Or.inr (Or.inr ⟨Or.inr heB,
              fun h ↦ h.elim (fun e ↦ hnelB (e ▸ heB)) (fun e ↦ hnerB (e ▸ heB))⟩)
      · have hz' : z ∈ A'.internal ∪ B.internal := by
          rw [flipPastVertex_internal]
          rw [flipPastVertex_internal, CausalGraph.join_internal hAB_c] at hz
          rcases hz with rfl | ⟨hzA | hzB, hza⟩
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr ⟨hzA, hza⟩)
          · exact Or.inr hzB
        rcases hz' with hzA' | hzB
        · rw [CausalGraph.join_state_left hA'B_c hzA', flipPastVertex_state, flipPastVertex_state]
          by_cases hza' : z = ⟨a.time + 1, a.pos⟩; · simp [hza']
          by_cases hzb : z = b; · simp [hzb]
          by_cases hzc : z = c; · simp [hzc]
          rw [flipPastVertex_internal] at hzA'
          rcases hzA' with rfl | ⟨hzA, _⟩
          · exact absurd rfl hza'
          · simp [hza', hzb, hzc, CausalGraph.join_state_left hAB_c hzA]
        · have hzV : z ∈ B.verts := B.mem_verts_iff.mpr (Or.inl hzB)
          have hzNotA' : z ∉ A'.verts :=
            Set.disjoint_left.mp (CausalGraph.disjoint_verts_of_disjoint_posSet hpos).symm hzV
          have hza' : z ≠ ⟨a.time + 1, a.pos⟩ := fun h ↦ hzNotA'
            (h ▸ (flipPastVertex_verts A haA hbA hcA hlA hrA sa' sb' sc' ▸ Set.mem_insert _ _))
          have hzNotA : z ∉ A.verts := Set.disjoint_left.mp hAB_d.symm hzV
          have hzb : z ≠ b := fun h ↦ hzNotA (h ▸ A.mem_verts_iff.mpr (Or.inl hbA))
          have hzc : z ≠ c := fun h ↦ hzNotA (h ▸ A.mem_verts_iff.mpr (Or.inl hcA))
          have hza : z ≠ a := fun h ↦ hzNotA (h ▸ A.mem_verts_iff.mpr (Or.inl haA))
          rw [CausalGraph.join_state_right hA'B_c hzB, flipPastVertex_state]
          simp [hza', hzb, hzc, hza, CausalGraph.join_state_right hAB_c hzB]
    have haU := ha; rw [CausalGraph.join_internal hcomp] at haU
    rcases haU with ha₁ | ha₂
    · exact hside hdisj hcomp h₁ h₂.1 ha₁ ha hb hc h_l h_r
    · have hcomm := CausalGraph.join_comm G₁ G₂
      exact (flipPastVertex_congr hcomm sa' sb' sc').symm ▸
        hside hdisj.symm hcomp.symm h₂ h₁.1 ha₂ (hcomm ▸ ha) (hcomm ▸ hb) (hcomm ▸ hc)
          (hcomm ▸ h_l) (hcomm ▸ h_r)
  · rcases hG₀ with ⟨R, dir, σ, hI, hB, hS, hE⟩
    have hL' := isStandardLineGraph_flip_timeZero hI hB hS hE
      (a := R.toNameEquiv a) (b := R.toNameEquiv b) (c := R.toNameEquiv c)
      (by rw [Renaming.actGraph_internal]; exact ⟨a, ha, rfl⟩)
      (by rw [Renaming.actGraph_internal]; exact ⟨b, hb, rfl⟩)
      (by rw [Renaming.actGraph_internal]; exact ⟨c, hc, rfl⟩)
      (by rw [Renaming.actGraph_edges]; exact ⟨_, h_l, by simp⟩)
      (by rw [Renaming.actGraph_edges]; exact ⟨_, h_r, by simp⟩) sa' sb' sc'
    rw [← actGraph_flipPastVertex R G₀ ha hb hc h_l h_r sa' sb' sc'] at hL'
    have hmem := (isClosedFamily_psClosedFamily Sigma).renaming_mem
      (infiniteLineGraphs_subset_psClosedFamily Sigma hL') R.symm
    rwa [Renaming.symm_actGraph_actGraph] at hmem

end Papers.arxiv_2609_25188
