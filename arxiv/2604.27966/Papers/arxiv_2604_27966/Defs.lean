module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bilò, Shiri Chechik, Keerti
   Choudhary, Sarel Cohen, Martin Schirneck, "Simpler and Improved Replacement Path Coverings",
   arXiv:2604.27966, https://arxiv.org/abs/2604.27966. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Prod

import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for Replacement Path Coverings (`arXiv:2604.27966`)

This module defines the foundational graph-theoretic, shortest-path, replacement-path-covering,
and sampling-tree abstractions for the formalization of Bilò, Chechik, Choudhary, Cohen, and
Schirneck, *"Simpler and Improved Replacement Path Coverings"* (`arXiv:2604.27966`).

## Main definitions

* `Papers.arxiv_2604_27966.WeightedDigraph`: positively edge-weighted directed graph on
  `Digraph V`.
* `Papers.arxiv_2604_27966.Walk`: directed walks in a `Digraph V`, with length, edge list,
  vertex support, path weight, and cycle-elimination shortening.
* `Papers.arxiv_2604_27966.ReplacementPathCovering`: `(L, f)`-replacement path covering
  (Definition 1, `def:RPC`, `main.tex:209-226`) and its covering value.
* `Papers.arxiv_2604_27966.VertexReplacementPathCovering`: vertex-failure `(L, f)`-replacement
  path covering (used in Theorem 5, `thm:rand-trees`, `main.tex:382`).
* `Papers.arxiv_2604_27966.DetSamplingTree`: rooted `α`-ary sampling tree of height `h` storing
  removed-element sets `A_x` (`main.tex:674-690`).
* `Papers.arxiv_2604_27966.queryTree`, `queryForest`, `queryForestCapped`: Algorithm 1
  (`alg:tree-exact`, `main.tex:702-719`) together with its exact operation count and early-stopping
  capped variant.

## Main results

* `Papers.arxiv_2604_27966.Walk.exists_path_le`: every walk in a positively weighted digraph
  shortens to a simple path of no greater weight and length.
* `Papers.arxiv_2604_27966.hasHopShortReplacementPath_min_card`: hop-short replacement path
  existence reduces to hop bound `min L (Fintype.card V - 1)`.
* `Papers.arxiv_2604_27966.queryForest_stepCount_le`: Algorithm 1 executes at most
  `F.card * α * h * K` edge-membership checks.
-/

public section

namespace Papers.arxiv_2604_27966

/-! ### Positively Edge-Weighted Directed Graphs -/

/-- A positively edge-weighted directed graph built on Mathlib's `Digraph V`.
Undirected graphs correspond to the symmetric special case. -/
@[ext]
structure WeightedDigraph (V : Type*) where
  /-- The underlying directed graph. -/
  graph : Digraph V
  /-- Edge weight function (strictly positive on edges of `graph`). -/
  weight : V → V → ℝ
  /-- Every edge in `graph` has strictly positive weight. -/
  weight_pos : ∀ ⦃u v : V⦄, graph.Adj u v → 0 < weight u v

namespace WeightedDigraph

variable {V : Type*}

/-- The spanning subgraph `G - F` obtained by deleting a set `F` of directed edges. -/
@[expose] def deleteEdges (W : WeightedDigraph V) (F : Set (V × V)) : WeightedDigraph V where
  graph := ⟨fun u v ↦ W.graph.Adj u v ∧ (u, v) ∉ F⟩
  weight := W.weight
  weight_pos := fun _ _ h ↦ W.weight_pos h.1

@[simp]
theorem deleteEdges_adj (W : WeightedDigraph V) (F : Set (V × V)) (u v : V) :
    (W.deleteEdges F).graph.Adj u v ↔ W.graph.Adj u v ∧ (u, v) ∉ F := by rfl

@[simp]
theorem deleteEdges_weight (W : WeightedDigraph V) (F : Set (V × V)) (u v : V) :
    (W.deleteEdges F).weight u v = W.weight u v :=
  rfl

theorem deleteEdges_le (W : WeightedDigraph V) (F : Set (V × V)) :
    (W.deleteEdges F).graph ≤ W.graph :=
  fun _ _ h ↦ (h.1 : W.graph.Adj _ _)

/-- The spanning subgraph `G - F` obtained by removing all edges incident to a set `F` of
vertices. -/
@[expose] def deleteVertices (W : WeightedDigraph V) (F : Set V) : WeightedDigraph V where
  graph := ⟨fun u v ↦ W.graph.Adj u v ∧ u ∉ F ∧ v ∉ F⟩
  weight := W.weight
  weight_pos := fun _ _ h ↦ W.weight_pos h.1

@[simp]
theorem deleteVertices_adj (W : WeightedDigraph V) (F : Set V) (u v : V) :
    (W.deleteVertices F).graph.Adj u v ↔ W.graph.Adj u v ∧ u ∉ F ∧ v ∉ F := by rfl

@[simp]
theorem deleteVertices_weight (W : WeightedDigraph V) (F : Set V) (u v : V) :
    (W.deleteVertices F).weight u v = W.weight u v :=
  rfl

theorem deleteVertices_le (W : WeightedDigraph V) (F : Set V) :
    (W.deleteVertices F).graph ≤ W.graph :=
  fun _ _ h ↦ (h.1 : W.graph.Adj _ _)

/-- The finite set of directed edges of `W` when `V` is finite and `W.graph.Adj` is decidable. -/
def edgeFinset [Fintype V] (W : WeightedDigraph V) [DecidableRel W.graph.Adj] :
    Finset (V × V) :=
  Finset.univ.filter (fun e ↦ W.graph.Adj e.1 e.2)

@[simp]
theorem mem_edgeFinset [Fintype V] (W : WeightedDigraph V) [DecidableRel W.graph.Adj]
    (e : V × V) : e ∈ W.edgeFinset ↔ W.graph.Adj e.1 e.2 := by
  rw [edgeFinset, Finset.mem_filter]
  exact ⟨fun h ↦ (h.2 : W.graph.Adj e.1 e.2), fun h ↦ ⟨Finset.mem_univ e, h⟩⟩

theorem card_edgeFinset_le [Fintype V] (W : WeightedDigraph V) [DecidableRel W.graph.Adj] :
    W.edgeFinset.card ≤ Fintype.card V * Fintype.card V := by
  calc W.edgeFinset.card ≤ (Finset.univ : Finset (V × V)).card := Finset.card_filter_le _ _
    _ = Fintype.card V * Fintype.card V := by simp

end WeightedDigraph

/-! ### Directed Walks and Shortest Paths -/

/-- A directed walk from `u` to `v` in a `Digraph V`. -/
inductive Walk {V : Type*} (G : Digraph V) : V → V → Type _ where
  /-- The empty walk from a vertex `u` to itself. -/
  | nil {u : V} : Walk G u u
  /-- Prepending a directed edge `u → v` to a walk from `v` to `w`. -/
  | cons {u v w : V} (h : G.Adj u v) (p : Walk G v w) : Walk G u w

namespace Walk

variable {V : Type*} {G H : Digraph V}

/-- The hop-length (number of edges) of a directed walk. -/
@[expose] def length : ∀ {u v : V}, Walk G u v → ℕ
  | _, _, .nil => 0
  | _, _, .cons _ p => p.length + 1

@[simp] theorem length_nil {u : V} : (Walk.nil (G := G) (u := u)).length = 0 := rfl

@[simp] theorem length_cons {u v w : V} (h : G.Adj u v) (p : Walk G v w) :
    (Walk.cons h p).length = p.length + 1 := rfl

/-- The list of directed edges traversed by a walk. -/
@[expose] def edges : ∀ {u v : V}, Walk G u v → List (V × V)
  | _, _, .nil => []
  | u, _, .cons (v := v) _ p => (u, v) :: p.edges

@[simp] theorem edges_nil {u : V} : (Walk.nil (G := G) (u := u)).edges = [] := rfl

@[simp] theorem edges_cons {u v w : V} (h : G.Adj u v) (p : Walk G v w) :
    (Walk.cons h p).edges = (u, v) :: p.edges := rfl

@[simp]
theorem length_edges {u v : V} (p : Walk G u v) : p.edges.length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem adj_of_mem_edges {u v : V} {p : Walk G u v} {e : V × V} (he : e ∈ p.edges) :
    G.Adj e.1 e.2 := by
  induction p with
  | nil => simp at he
  | cons h p ih =>
    rcases List.mem_cons.mp he with rfl | he'
    · exact h
    · exact ih he'

/-- The list of vertices visited by a walk, including both endpoints. -/
@[expose] def support : ∀ {u v : V}, Walk G u v → List V
  | u, _, .nil => [u]
  | u, _, .cons _ p => u :: p.support

@[simp] theorem support_nil {u : V} : (Walk.nil (G := G) (u := u)).support = [u] := rfl

@[simp] theorem support_cons {u v w : V} (h : G.Adj u v) (p : Walk G v w) :
    (Walk.cons h p).support = u :: p.support := rfl

@[simp]
theorem length_support {u v : V} (p : Walk G u v) : p.support.length = p.length + 1 := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem start_mem_support {u v : V} (p : Walk G u v) : u ∈ p.support := by
  cases p <;> simp

theorem end_mem_support {u v : V} (p : Walk G u v) : v ∈ p.support := by
  induction p with
  | nil => simp
  | cons _ _ ih => exact List.mem_cons_of_mem _ ih

theorem mem_support_of_mem_edges {u v : V} {p : Walk G u v} {e : V × V} (he : e ∈ p.edges) :
    e.1 ∈ p.support ∧ e.2 ∈ p.support := by
  induction p with
  | nil => simp at he
  | cons _ p ih =>
    rcases List.mem_cons.mp he with rfl | he'
    · exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ p.start_mem_support⟩
    · exact ⟨List.mem_cons_of_mem _ (ih he').1, List.mem_cons_of_mem _ (ih he').2⟩

/-- The finite set of directed edges traversed by a walk. -/
def edgeFinset [DecidableEq V] {u v : V} (p : Walk G u v) : Finset (V × V) :=
  p.edges.toFinset

@[simp]
theorem mem_edgeFinset [DecidableEq V] {u v : V} (p : Walk G u v) (e : V × V) :
    e ∈ p.edgeFinset ↔ e ∈ p.edges :=
  List.mem_toFinset

theorem card_edgeFinset_le_length [DecidableEq V] {u v : V} (p : Walk G u v) :
    p.edgeFinset.card ≤ p.length := by
  simpa [edgeFinset] using List.toFinset_card_le p.edges

/-- The finite set of vertices visited by a walk. -/
def vertexFinset [DecidableEq V] {u v : V} (p : Walk G u v) : Finset V :=
  p.support.toFinset

@[simp]
theorem mem_vertexFinset [DecidableEq V] {u v : V} (p : Walk G u v) (x : V) :
    x ∈ p.vertexFinset ↔ x ∈ p.support :=
  List.mem_toFinset

theorem card_vertexFinset_le_length_add_one [DecidableEq V] {u v : V} (p : Walk G u v) :
    p.vertexFinset.card ≤ p.length + 1 := by
  simpa [vertexFinset] using List.toFinset_card_le p.support

/-- Concatenation of two walks. -/
@[expose] def append : ∀ {u v w : V}, Walk G u v → Walk G v w → Walk G u w
  | _, _, _, .nil, q => q
  | _, _, _, .cons h p, q => .cons h (p.append q)

@[simp] theorem nil_append {u v : V} (q : Walk G u v) : Walk.nil.append q = q := rfl

@[simp] theorem cons_append {u v w z : V} (h : G.Adj u v) (p : Walk G v w) (q : Walk G w z) :
    (Walk.cons h p).append q = Walk.cons h (p.append q) := rfl

@[simp]
theorem length_append {u v w : V} (p : Walk G u v) (q : Walk G v w) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil => simp
  | cons _ _ ih => simp [ih]; omega

@[simp]
theorem edges_append {u v w : V} (p : Walk G u v) (q : Walk G v w) :
    (p.append q).edges = p.edges ++ q.edges := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Lifting a walk along a subgraph inclusion `G ≤ H`. -/
@[expose] def map (hGH : G ≤ H) : ∀ {u v : V}, Walk G u v → Walk H u v
  | _, _, .nil => .nil
  | _, _, .cons h p => .cons (hGH h) (p.map hGH)

@[simp] theorem length_map (hGH : G ≤ H) {u v : V} (p : Walk G u v) :
    (p.map hGH).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [map, ih]

@[simp] theorem edges_map (hGH : G ≤ H) {u v : V} (p : Walk G u v) :
    (p.map hGH).edges = p.edges := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [map, ih]

@[simp] theorem support_map (hGH : G ≤ H) {u v : V} (p : Walk G u v) :
    (p.map hGH).support = p.support := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [map, ih]

/-- Restricting a walk to another digraph `H` containing all of its edges. -/
@[expose] def ofSubgraph : ∀ {u v : V} (p : Walk G u v),
    (∀ e ∈ p.edges, H.Adj e.1 e.2) → Walk H u v
  | _, _, .nil, _ => .nil
  | _, _, .cons _ p, hH =>
    .cons (hH _ List.mem_cons_self) (p.ofSubgraph fun e he ↦ hH e (List.mem_cons_of_mem _ he))

@[simp] theorem length_ofSubgraph {u v : V} (p : Walk G u v) (hH : ∀ e ∈ p.edges, H.Adj e.1 e.2) :
    (p.ofSubgraph hH).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ofSubgraph, ih]

@[simp] theorem edges_ofSubgraph {u v : V} (p : Walk G u v) (hH : ∀ e ∈ p.edges, H.Adj e.1 e.2) :
    (p.ofSubgraph hH).edges = p.edges := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ofSubgraph, ih]

@[simp] theorem support_ofSubgraph {u v : V} (p : Walk G u v)
    (hH : ∀ e ∈ p.edges, H.Adj e.1 e.2) : (p.ofSubgraph hH).support = p.support := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ofSubgraph, ih]

/-- Total weight of a directed walk in a `WeightedDigraph`. -/
@[expose] def weight (W : WeightedDigraph V) : ∀ {u v : V}, Walk W.graph u v → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ p => W.weight u v + p.weight W

@[simp] theorem weight_nil (W : WeightedDigraph V) {u : V} :
    (Walk.nil (G := W.graph) (u := u)).weight W = 0 := rfl

@[simp] theorem weight_cons (W : WeightedDigraph V) {u v w : V} (h : W.graph.Adj u v)
    (p : Walk W.graph v w) : (Walk.cons h p).weight W = W.weight u v + p.weight W := rfl

theorem weight_nonneg (W : WeightedDigraph V) {u v : V} (p : Walk W.graph u v) :
    0 ≤ p.weight W := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have hw := W.weight_pos h
    simp only [weight_cons]
    linarith

theorem weight_append (W : WeightedDigraph V) {u v w : V}
    (p : Walk W.graph u v) (q : Walk W.graph v w) :
    (p.append q).weight W = p.weight W + q.weight W := by
  induction p with
  | nil => simp [weight_nil]
  | cons _ _ ih => simp [weight_cons, ih, add_assoc]

theorem weight_map_eq {W₁ W₂ : WeightedDigraph V} (hG : W₁.graph ≤ W₂.graph)
    (hwt : ∀ u v, W₁.graph.Adj u v → W₂.weight u v = W₁.weight u v)
    {u v : V} (p : Walk W₁.graph u v) : (p.map hG).weight W₂ = p.weight W₁ := by
  induction p with
  | nil => rfl
  | cons h p ih => simp [map, hwt _ _ h, ih]

theorem weight_ofSubgraph_eq {W₁ W₂ : WeightedDigraph V}
    {u v : V} (p : Walk W₁.graph u v) (hH : ∀ e ∈ p.edges, W₂.graph.Adj e.1 e.2)
    (hwt : ∀ e ∈ p.edges, W₂.weight e.1 e.2 = W₁.weight e.1 e.2) :
    (p.ofSubgraph hH).weight W₂ = p.weight W₁ := by
  induction p with
  | nil => rfl
  | cons h p ih =>
    simp only [ofSubgraph, weight_cons]
    rw [hwt _ List.mem_cons_self, ih _ (fun e he ↦ hwt e (List.mem_cons_of_mem _ he))]

/-- A walk is a simple path if its vertex support has no repeated vertices. -/
def IsPath {u v : V} (p : Walk G u v) : Prop :=
  p.support.Nodup

theorem IsPath.length_lt_card [Fintype V] {u v : V} {p : Walk G u v} (hp : p.IsPath) :
    p.length < Fintype.card V := by
  have hle : p.support.length ≤ Fintype.card V := List.Nodup.length_le_card hp
  rw [length_support] at hle
  omega

/-- Dropping the prefix of a walk up to an occurrence of a vertex `x ∈ p.support`. -/
private theorem exists_suffix_of_mem_support (W : WeightedDigraph V) :
    ∀ {u v x : V} (p : Walk W.graph u v), x ∈ p.support →
      ∃ q : Walk W.graph x v, q.length ≤ p.length ∧ q.weight W ≤ p.weight W ∧
        (∀ e ∈ q.edges, e ∈ p.edges) ∧ (∀ y ∈ q.support, y ∈ p.support)
  | u, _, x, .nil, hx => by
    simp only [support_nil, List.mem_singleton] at hx
    subst hx
    exact ⟨.nil, le_rfl, le_rfl, fun _ h ↦ h, fun _ h ↦ h⟩
  | u, v, x, .cons h p, hx => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact ⟨.cons h p, le_rfl, le_rfl, fun _ he ↦ he, fun _ hy ↦ hy⟩
    · obtain ⟨q, hlen, hwt, hedges, hsupp⟩ := exists_suffix_of_mem_support W p hx'
      refine ⟨q, by simp; omega, ?_, fun e he ↦ List.mem_cons_of_mem _ (hedges e he),
        fun y hy ↦ List.mem_cons_of_mem _ (hsupp y hy)⟩
      have hw := W.weight_pos h
      simp only [weight_cons]
      linarith

/-- Every walk in a positively edge-weighted digraph can be shortened to a simple path of no
greater weight and no greater hop-length, using a subset of the original edges and vertices. -/
theorem exists_path_le (W : WeightedDigraph V) {u v : V} (p : Walk W.graph u v) :
    ∃ q : Walk W.graph u v, q.IsPath ∧ q.length ≤ p.length ∧ q.weight W ≤ p.weight W ∧
      (∀ e ∈ q.edges, e ∈ p.edges) ∧ (∀ y ∈ q.support, y ∈ p.support) := by
  classical
  suffices h : ∀ n : ℕ, ∀ {u v : V} (p : Walk W.graph u v), p.length ≤ n →
      ∃ q : Walk W.graph u v, q.IsPath ∧ q.length ≤ p.length ∧ q.weight W ≤ p.weight W ∧
        (∀ e ∈ q.edges, e ∈ p.edges) ∧ (∀ y ∈ q.support, y ∈ p.support) from
    h p.length p le_rfl
  intro n
  induction n with
  | zero =>
    intro u v p hlen
    cases p with
    | nil =>
      exact ⟨.nil, List.nodup_singleton _, le_rfl, le_rfl, fun _ h ↦ h, fun _ h ↦ h⟩
    | cons _ _ =>
      simp at hlen
  | succ n ih =>
    intro u v p hlen
    cases p with
    | nil =>
      exact ⟨.nil, List.nodup_singleton _, le_rfl, le_rfl, fun _ h ↦ h, fun _ h ↦ h⟩
    | cons h p' =>
      have hp'len : p'.length ≤ n := by simp at hlen; omega
      by_cases hu : u ∈ p'.support
      · obtain ⟨q₁, hq₁_len, hq₁_wt, hq₁_e, hq₁_s⟩ := exists_suffix_of_mem_support W p' hu
        obtain ⟨q, hq_path, hq_len, hq_wt, hq_e, hq_s⟩ := ih q₁ (hq₁_len.trans hp'len)
        refine ⟨q, hq_path, by simp; omega, ?_,
          fun e he ↦ List.mem_cons_of_mem _ (hq₁_e e (hq_e e he)),
          fun y hy ↦ List.mem_cons_of_mem _ (hq₁_s y (hq_s y hy))⟩
        have hw := W.weight_pos h
        simp only [weight_cons]
        linarith
      · obtain ⟨q', hq'_path, hq'_len, hq'_wt, hq'_e, hq'_s⟩ := ih p' hp'len
        have hu' : u ∉ q'.support := fun hmem ↦ hu (hq'_s u hmem)
        refine ⟨.cons h q', List.nodup_cons.mpr ⟨hu', hq'_path⟩, by simp; omega, ?_, ?_, ?_⟩
        · simp only [weight_cons]
          linarith
        · intro e he
          rcases List.mem_cons.mp he with rfl | he'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hq'_e e he')
        · intro y hy
          rcases List.mem_cons.mp hy with rfl | hy'
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hq'_s y hy')

end Walk

/-! ### Replacement Path Coverings (Definition 1, `def:RPC`) -/

/-- A walk `p` from `s` to `t` is a shortest path in `W` if no `s`-`t` walk in `W` has strictly
smaller weight. -/
@[expose] def IsShortestPath {V : Type*} (W : WeightedDigraph V) {s t : V}
    (p : Walk W.graph s t) : Prop :=
  ∀ q : Walk W.graph s t, p.weight W ≤ q.weight W

/-- There exists a shortest `s`-`t` path in `W - F` with at most `L` edges. -/
@[expose] def HasHopShortReplacementPath {V : Type*} (W : WeightedDigraph V) (L : ℕ)
    (F : Set (V × V)) (s t : V) : Prop :=
  ∃ p : Walk (W.deleteEdges F).graph s t, IsShortestPath (W.deleteEdges F) p ∧ p.length ≤ L

/-- A spanning subgraph `H` of `W` retains a shortest `s`-`t` path in `W - F` with at most `L`
edges. -/
@[expose] def HasShortestReplacementPathIn {V : Type*} (W : WeightedDigraph V) (H : Digraph V)
    (L : ℕ) (F : Set (V × V)) (s t : V) : Prop :=
  ∃ p : Walk (W.deleteEdges F).graph s t,
    IsShortestPath (W.deleteEdges F) p ∧ p.length ≤ L ∧ ∀ e ∈ p.edges, H.Adj e.1 e.2

theorem hasHopShortReplacementPath_min_card {V : Type*} [Fintype V] (W : WeightedDigraph V)
    (L : ℕ) (F : Set (V × V)) (s t : V) :
    HasHopShortReplacementPath W L F s t ↔
      HasHopShortReplacementPath W (min L (Fintype.card V - 1)) F s t := by
  constructor
  · rintro ⟨p, hsp, hlen⟩
    obtain ⟨q, hq_path, hq_len, hq_wt, _, _⟩ := p.exists_path_le (W.deleteEdges F)
    refine ⟨q, fun r ↦ hq_wt.trans (hsp r), le_min (hq_len.trans hlen) ?_⟩
    have hlt := hq_path.length_lt_card
    omega
  · rintro ⟨p, hsp, hlen⟩
    exact ⟨p, hsp, hlen.trans (Nat.min_le_left _ _)⟩

/-- An `(L, f)`-replacement path covering for a positively edge-weighted digraph `W`
(Definition 1, `def:RPC`, `main.tex:209-226`). -/
@[ext]
structure ReplacementPathCovering {V : Type*} (W : WeightedDigraph V) (L f : ℕ) where
  /-- The family `𝒢` of spanning subgraphs of `W`. -/
  subgraphs : Finset (Digraph V)
  /-- Every graph in `𝒢` is a spanning subgraph of `W`. -/
  isSubgraph : ∀ H ∈ subgraphs, H ≤ W.graph
  /-- Query function assigning a subfamily `𝒢_F ⊆ 𝒢` to each fault set `F`. -/
  query : Finset (V × V) → Finset (Digraph V)
  /-- For every valid fault set `F ⊆ E` with `|F| ≤ f`, `𝒢_F ⊆ 𝒢`. -/
  query_subset : ∀ F : Finset (V × V),
    (∀ e ∈ F, W.graph.Adj e.1 e.2) → F.card ≤ f → query F ⊆ subgraphs
  /-- Property 1: no subgraph in `𝒢_F` contains any edge of `F`. -/
  avoids_faults : ∀ F : Finset (V × V),
    (∀ e ∈ F, W.graph.Adj e.1 e.2) → F.card ≤ f →
    ∀ H ∈ query F, ∀ e ∈ F, ¬ H.Adj e.1 e.2
  /-- Property 2: for all `s, t ∈ V` having a shortest path in `W - F` of at most `L` edges,
  some subgraph in `𝒢_F` also contains such a path. -/
  covers : ∀ F : Finset (V × V),
    (∀ e ∈ F, W.graph.Adj e.1 e.2) → F.card ≤ f →
    ∀ s t : V, HasHopShortReplacementPath W L (F : Set (V × V)) s t →
      ∃ H ∈ query F, HasShortestReplacementPathIn W H L (F : Set (V × V)) s t

/-- The covering value `|𝒢|` of an `(L, f)`-replacement path covering (`main.tex:224`). -/
@[expose] def ReplacementPathCovering.coveringValue {V : Type*} {W : WeightedDigraph V} {L f : ℕ}
    (C : ReplacementPathCovering W L f) : ℕ :=
  C.subgraphs.card

theorem ReplacementPathCovering.one_le_coveringValue {V : Type*} [Nonempty V]
    {W : WeightedDigraph V} {L f : ℕ} (C : ReplacementPathCovering W L f) :
    1 ≤ C.coveringValue := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hsp : HasHopShortReplacementPath W L ((∅ : Finset (V × V)) : Set (V × V)) v₀ v₀ := by
    refine ⟨.nil, fun q ↦ ?_, Nat.zero_le L⟩
    simpa using q.weight_nonneg (W.deleteEdges _)
  obtain ⟨H, hH, _⟩ := C.covers ∅ (by simp) (by simp) v₀ v₀ hsp
  have hH_sub : H ∈ C.subgraphs := C.query_subset ∅ (by simp) (by simp) hH
  exact Finset.card_pos.mpr ⟨H, hH_sub⟩

/-! ### Vertex-Failure Replacement Path Coverings (`thm:rand-trees`, `main.tex:382`) -/

/-- There exists a shortest `s`-`t` path in `W - F_V` (vertex deletion) with at most `L` edges,
where `s, t ∉ F_V`. -/
@[expose] def HasVertexHopShortReplacementPath {V : Type*} (W : WeightedDigraph V) (L : ℕ)
    (F : Set V) (s t : V) : Prop :=
  s ∉ F ∧ t ∉ F ∧
    ∃ p : Walk (W.deleteVertices F).graph s t,
      IsShortestPath (W.deleteVertices F) p ∧ p.length ≤ L

/-- A spanning subgraph `H` retains a shortest `s`-`t` path in `W - F_V` with at most `L` edges. -/
@[expose] def HasVertexShortestReplacementPathIn {V : Type*} (W : WeightedDigraph V) (H : Digraph V)
    (L : ℕ) (F : Set V) (s t : V) : Prop :=
  s ∉ F ∧ t ∉ F ∧
    ∃ p : Walk (W.deleteVertices F).graph s t,
      IsShortestPath (W.deleteVertices F) p ∧ p.length ≤ L ∧ ∀ e ∈ p.edges, H.Adj e.1 e.2

theorem hasVertexHopShortReplacementPath_min_card {V : Type*} [Fintype V] (W : WeightedDigraph V)
    (L : ℕ) (F : Set V) (s t : V) :
    HasVertexHopShortReplacementPath W L F s t ↔
      HasVertexHopShortReplacementPath W (min L (Fintype.card V - 1)) F s t := by
  constructor
  · rintro ⟨hs, ht, p, hsp, hlen⟩
    obtain ⟨q, hq_path, hq_len, hq_wt, _, _⟩ := p.exists_path_le (W.deleteVertices F)
    refine ⟨hs, ht, q, fun r ↦ hq_wt.trans (hsp r), le_min (hq_len.trans hlen) ?_⟩
    have hlt := hq_path.length_lt_card
    omega
  · rintro ⟨hs, ht, p, hsp, hlen⟩
    exact ⟨hs, ht, p, hsp, hlen.trans (Nat.min_le_left _ _)⟩

/-- A vertex-fault-tolerant `(L, f)`-replacement path covering (`main.tex:382`). -/
@[ext]
structure VertexReplacementPathCovering {V : Type*} (W : WeightedDigraph V) (L f : ℕ) where
  /-- The family `𝒢` of spanning subgraphs of `W`. -/
  subgraphs : Finset (Digraph V)
  /-- Every graph in `𝒢` is a spanning subgraph of `W`. -/
  isSubgraph : ∀ H ∈ subgraphs, H ≤ W.graph
  /-- Query function assigning a subfamily `𝒢_F ⊆ 𝒢` to each vertex fault set `F`. -/
  query : Finset V → Finset (Digraph V)
  /-- For every vertex fault set `F` with `|F| ≤ f`, `𝒢_F ⊆ 𝒢`. -/
  query_subset : ∀ F : Finset V, F.card ≤ f → query F ⊆ subgraphs
  /-- No subgraph in `𝒢_F` contains an edge incident to any vertex in `F`. -/
  avoids_faults : ∀ F : Finset V, F.card ≤ f →
    ∀ H ∈ query F, ∀ u v : V, H.Adj u v → u ∉ F ∧ v ∉ F
  /-- Every hop-short vertex-replacement path is retained in some subgraph of `𝒢_F`. -/
  covers : ∀ F : Finset V, F.card ≤ f →
    ∀ s t : V, HasVertexHopShortReplacementPath W L (F : Set V) s t →
      ∃ H ∈ query F, HasVertexShortestReplacementPathIn W H L (F : Set V) s t

/-- The covering value `|𝒢|` of a vertex-failure replacement path covering. -/
@[expose] def VertexReplacementPathCovering.coveringValue {V : Type*} {W : WeightedDigraph V}
    {L f : ℕ} (C : VertexReplacementPathCovering W L f) : ℕ :=
  C.subgraphs.card

theorem VertexReplacementPathCovering.one_le_coveringValue {V : Type*} [Nonempty V]
    {W : WeightedDigraph V} {L f : ℕ} (C : VertexReplacementPathCovering W L f) :
    1 ≤ C.coveringValue := by
  obtain ⟨v₀⟩ := ‹Nonempty V›
  have hsp : HasVertexHopShortReplacementPath W L ((∅ : Finset V) : Set V) v₀ v₀ := by
    refine ⟨by simp, by simp, .nil, fun q ↦ ?_, Nat.zero_le L⟩
    simpa using q.weight_nonneg (W.deleteVertices _)
  obtain ⟨H, hH, _⟩ := C.covers ∅ (by simp) v₀ v₀ hsp
  exact Finset.card_pos.mpr ⟨H, C.query_subset ∅ (by simp) hH⟩

/-! ### Sampling Trees and Algorithm 1 (`alg:tree-exact`, `main.tex:674-729`) -/

/-- A rooted complete `α`-ary sampling tree of height `h` whose nodes carry removed-element sets
`A_x ⊆ U` (`main.tex:674-689`). -/
inductive DetSamplingTree (U : Type*) (α : ℕ) : ℕ → Type _ where
  /-- A leaf node at depth `h` storing its removed-element set `A_x`. -/
  | leaf (removed : Finset U) : DetSamplingTree U α 0
  /-- An internal node storing `A_x` together with its `α` ordered child subtrees. -/
  | node {h : ℕ} (removed : Finset U) (children : Fin α → DetSamplingTree U α h) :
      DetSamplingTree U α (h + 1)

namespace DetSamplingTree

variable {U : Type*} {α : ℕ}

/-- The removed-element set `A_r` stored at the root of a sampling tree. -/
@[expose] def rootSet : {h : ℕ} → DetSamplingTree U α h → Finset U
  | 0, .leaf A => A
  | _ + 1, .node A _ => A

@[simp] theorem rootSet_leaf (A : Finset U) : (DetSamplingTree.leaf (α := α) A).rootSet = A := rfl

@[simp] theorem rootSet_node {h : ℕ} (A : Finset U) (c : Fin α → DetSamplingTree U α h) :
    (DetSamplingTree.node A c).rootSet = A := rfl

/-- The list of removed-element sets stored at all leaves of a sampling tree. -/
@[expose] def leafList : {h : ℕ} → DetSamplingTree U α h → List (Finset U)
  | 0, .leaf A => [A]
  | _ + 1, .node _ c => (List.finRange α).flatMap (fun j ↦ (c j).leafList)

theorem length_leafList : ∀ {h : ℕ} (T : DetSamplingTree U α h), T.leafList.length = α ^ h
  | 0, .leaf _ => by simp [leafList]
  | h + 1, .node _ c => by
    simp only [leafList, List.length_flatMap]
    have hmap : ((List.finRange α).map (fun j ↦ (c j).leafList.length)) =
        List.replicate α (α ^ h) := by
      refine List.ext_getElem (by simp) (fun i hi₁ hi₂ ↦ ?_)
      simp [length_leafList]
    rw [hmap, List.sum_replicate, smul_eq_mul, pow_succ']

/-- Algorithm 1 (`alg:tree-exact`, `main.tex:702-719`) on a single sampling tree:
starting from the root, repeatedly moves to the first child `y` satisfying `F ⊆ A_y`, returning
`some A_x` if a leaf `x` is reached and `none` otherwise. -/
@[expose] def queryTree [DecidableEq U] (F : Finset U) :
    {h : ℕ} → DetSamplingTree U α h → Option (Finset U)
  | 0, .leaf A => if F ⊆ A then some A else none
  | _ + 1, .node A c =>
    if F ⊆ A then
      match (List.finRange α).find? (fun j ↦ decide (F ⊆ (c j).rootSet)) with
      | some j => (c j).queryTree F
      | none => none
    else none

@[simp] theorem queryTree_leaf [DecidableEq U] (F A : Finset U) :
    (DetSamplingTree.leaf (α := α) A).queryTree F = if F ⊆ A then some A else none := rfl

theorem queryTree_node [DecidableEq U] {h : ℕ} (F A : Finset U)
    (c : Fin α → DetSamplingTree U α h) :
    (DetSamplingTree.node A c).queryTree F =
      if F ⊆ A then
        match (List.finRange α).find? (fun j ↦ decide (F ⊆ (c j).rootSet)) with
        | some j => (c j).queryTree F
        | none => none
      else none := by
  simp only [queryTree]

theorem queryTree_mem_leafList [DecidableEq U] (F : Finset U) :
    ∀ {h : ℕ} (T : DetSamplingTree U α h) {A : Finset U},
      T.queryTree F = some A → A ∈ T.leafList
  | 0, .leaf B, A, hq => by
    simp only [queryTree] at hq
    split_ifs at hq with hsub
    cases hq
    simp [leafList]
  | h + 1, .node B c, A, hq => by
    simp only [queryTree] at hq
    split_ifs at hq with hsub
    cases hfind : (List.finRange α).find? (fun j ↦ decide (F ⊆ (c j).rootSet)) with
    | none => rw [hfind] at hq; cases hq
    | some j =>
      rw [hfind] at hq
      simp only [leafList, List.mem_flatMap]
      exact ⟨j, List.mem_finRange j, queryTree_mem_leafList F (c j) hq⟩

theorem subset_of_queryTree_eq_some [DecidableEq U] (F : Finset U) :
    ∀ {h : ℕ} (T : DetSamplingTree U α h) {A : Finset U},
      T.queryTree F = some A → F ⊆ A
  | 0, .leaf B, A, hq => by
    simp only [queryTree] at hq
    split_ifs at hq with hsub
    cases hq
    exact hsub
  | h + 1, .node B c, A, hq => by
    simp only [queryTree] at hq
    split_ifs at hq with hsub
    cases hfind : (List.finRange α).find? (fun j ↦ decide (F ⊆ (c j).rootSet)) with
    | none => rw [hfind] at hq; cases hq
    | some j =>
      rw [hfind] at hq
      exact subset_of_queryTree_eq_some F (c j) hq

/-- Exact number of element-membership checks `e ∈ A_y` performed by Algorithm 1 when querying
a single tree of height `h` on input `F`: at each internal node, testing each inspected child
checks at most `F.card` elements. -/
@[expose] def queryTreeSteps [DecidableEq U] (F : Finset U) :
    {h : ℕ} → DetSamplingTree U α h → ℕ
  | 0, .leaf _ => 0
  | _ + 1, .node A c =>
    if F ⊆ A then
      match (List.finRange α).find? (fun j ↦ decide (F ⊆ (c j).rootSet)) with
      | some j => (j.val + 1) * F.card + (c j).queryTreeSteps F
      | none => α * F.card
    else 0

theorem queryTreeSteps_le [DecidableEq U] (F : Finset U) :
    ∀ {h : ℕ} (T : DetSamplingTree U α h), T.queryTreeSteps F ≤ F.card * α * h
  | 0, .leaf _ => by simp [queryTreeSteps]
  | h + 1, .node A c => by
    simp only [queryTreeSteps]
    split_ifs with hsub
    · cases hfind : (List.finRange α).find? (fun j ↦ decide (F ⊆ (c j).rootSet)) with
      | none =>
        calc α * F.card = F.card * α * 1 := by ring
          _ ≤ F.card * α * (h + 1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le h))
      | some j =>
        have hj : j.val + 1 ≤ α := j.isLt
        have hrec := queryTreeSteps_le F (c j)
        have hstep : (j.val + 1) * F.card ≤ F.card * α := by
          calc (j.val + 1) * F.card ≤ α * F.card := Nat.mul_le_mul_right _ hj
            _ = F.card * α := Nat.mul_comm _ _
        calc (j.val + 1) * F.card + (c j).queryTreeSteps F
            ≤ F.card * α + F.card * α * h := Nat.add_le_add hstep hrec
          _ = F.card * α * (h + 1) := by ring
    · exact Nat.zero_le _

/-- Algorithm 1 (`alg:tree-exact`) across a forest of `K` sampling trees: collects the removed
set `A_x` from every tree in which the search reaches a leaf. -/
def queryForest [DecidableEq U] {K h : ℕ}
    (forest : Fin K → DetSamplingTree U α h) (F : Finset U) : List (Finset U) :=
  (List.finRange K).filterMap (fun i ↦ (forest i).queryTree F)

/-- Early-stopping variant of Algorithm 1 across `K` trees that terminates once `M` leaf sets
have been collected, deterministically capping `|𝒢_F| ≤ M`. -/
def queryForestCapped [DecidableEq U] {K h : ℕ} (M : ℕ)
    (forest : Fin K → DetSamplingTree U α h) (F : Finset U) : List (Finset U) :=
  (queryForest forest F).take M

/-- Total number of element-membership checks executed by Algorithm 1 across a forest of `K`
sampling trees (`O(f K α h)`, `main.tex:728`). -/
def queryForestSteps [DecidableEq U] {K h : ℕ}
    (forest : Fin K → DetSamplingTree U α h) (F : Finset U) : ℕ :=
  ∑ i : Fin K, (forest i).queryTreeSteps F

theorem queryForestSteps_le [DecidableEq U] {K h : ℕ}
    (forest : Fin K → DetSamplingTree U α h) (F : Finset U) :
    queryForestSteps forest F ≤ F.card * α * h * K := by
  unfold queryForestSteps
  calc ∑ i : Fin K, (forest i).queryTreeSteps F
      ≤ ∑ _i : Fin K, F.card * α * h := Finset.sum_le_sum (fun i _ ↦ (forest i).queryTreeSteps_le F)
    _ = K * (F.card * α * h) := by simp
    _ = F.card * α * h * K := Nat.mul_comm _ _

theorem length_queryForest_le [DecidableEq U] {K h : ℕ}
    (forest : Fin K → DetSamplingTree U α h) (F : Finset U) :
    (queryForest forest F).length ≤ K := by
  calc (queryForest forest F).length
      ≤ (List.finRange K).length := List.length_filterMap_le _ _
    _ = K := List.length_finRange

theorem length_queryForestCapped_le [DecidableEq U] {K h : ℕ} (M : ℕ)
    (forest : Fin K → DetSamplingTree U α h) (F : Finset U) :
    (queryForestCapped M forest F).length ≤ min M K := by
  simp only [queryForestCapped, List.length_take]
  exact min_le_min_left M (length_queryForest_le forest F)

theorem mem_queryForest_iff [DecidableEq U] {K h : ℕ}
    (forest : Fin K → DetSamplingTree U α h) (F : Finset U) {A : Finset U} :
    A ∈ queryForest forest F ↔ ∃ i : Fin K, (forest i).queryTree F = some A := by
  simp only [queryForest, List.mem_filterMap, List.mem_finRange, true_and]

private theorem length_filterMap_eq_length_filter {α β : Type*} (f : α → Option β) :
    ∀ l : List α, (l.filterMap f).length = (l.filter (fun x ↦ (f x).isSome)).length
  | [] => rfl
  | x :: xs => by
    cases hfx : f x with
    | none =>
      simp only [List.filterMap_cons, hfx, List.filter_cons, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte]
      exact length_filterMap_eq_length_filter f xs
    | some y =>
      simp only [List.filterMap_cons, hfx, List.length_cons, List.filter_cons,
        Option.isSome_some, ↓reduceIte]
      exact congrArg (· + 1) (length_filterMap_eq_length_filter f xs)

private theorem mem_take_filterMap_of_mem_take_filter {α β : Type*} (f : α → Option β) :
    ∀ (l : List α) (M : ℕ) {a : α} {b : β},
      a ∈ (l.filter (fun x ↦ (f x).isSome)).take M → f a = some b →
      b ∈ (l.filterMap f).take M
  | [], _, _, _, h, _ => by simp at h
  | _ :: _, 0, _, _, h, _ => by simp at h
  | x :: xs, M + 1, a, b, hmem, hfa => by
    cases hfx : f x with
    | none =>
      simp only [List.filter_cons, hfx, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
        List.filterMap_cons] at hmem ⊢
      exact mem_take_filterMap_of_mem_take_filter f xs (M + 1) hmem hfa
    | some y =>
      simp only [List.filter_cons, hfx, Option.isSome_some, ↓reduceIte, List.take_succ_cons,
        List.mem_cons, List.filterMap_cons] at hmem ⊢
      rcases hmem with rfl | htail
      · left; rw [hfx] at hfa; exact (Option.some.inj hfa).symm
      · right; exact mem_take_filterMap_of_mem_take_filter f xs M htail hfa

theorem length_queryForest_eq_length_filter [DecidableEq U] {K h : ℕ}
    (forest : Fin K → DetSamplingTree U α h) (F : Finset U) :
    (queryForest forest F).length =
      ((List.finRange K).filter (fun i ↦ ((forest i).queryTree F).isSome)).length :=
  length_filterMap_eq_length_filter (fun i ↦ (forest i).queryTree F) (List.finRange K)

theorem length_queryForest_eq_of_all_some [DecidableEq U] {K h : ℕ}
    (forest : Fin K → DetSamplingTree U α h) (F : Finset U)
    (hall : ∀ i : Fin K, ((forest i).queryTree F).isSome = true) :
    (queryForest forest F).length = K := by
  rw [length_queryForest_eq_length_filter, List.filter_eq_self.mpr (fun i _ ↦ hall i),
    List.length_finRange]

theorem queryForestCapped_eq_queryForest_of_le [DecidableEq U] {K h : ℕ} (M : ℕ)
    (forest : Fin K → DetSamplingTree U α h) (F : Finset U)
    (hle : (queryForest forest F).length ≤ M) :
    queryForestCapped M forest F = queryForest forest F :=
  List.take_of_length_le hle

theorem mem_queryForestCapped_of_mem_take_filter [DecidableEq U] {K h : ℕ} (M : ℕ)
    (forest : Fin K → DetSamplingTree U α h) (F : Finset U) {i : Fin K} {A : Finset U}
    (hi : i ∈ ((List.finRange K).filter (fun j ↦ ((forest j).queryTree F).isSome)).take M)
    (hq : (forest i).queryTree F = some A) :
    A ∈ queryForestCapped M forest F :=
  mem_take_filterMap_of_mem_take_filter (fun j ↦ (forest j).queryTree F) (List.finRange K) M hi hq

/-- The list of all leaf removed-element sets across a forest of `K` trees. -/
def forestLeafList {K h : ℕ} (forest : Fin K → DetSamplingTree U α h) : List (Finset U) :=
  (List.finRange K).flatMap (fun i ↦ (forest i).leafList)

theorem length_forestLeafList {K h : ℕ} (forest : Fin K → DetSamplingTree U α h) :
    (forestLeafList forest).length = K * α ^ h := by
  simp only [forestLeafList, List.length_flatMap]
  have hmap : ((List.finRange K).map (fun i ↦ (forest i).leafList.length)) =
      List.replicate K (α ^ h) := by
    refine List.ext_getElem (by simp) (fun i hi₁ hi₂ ↦ ?_)
    simp [length_leafList]
  rw [hmap, List.sum_replicate, smul_eq_mul]

theorem mem_forestLeafList_of_mem_queryForest [DecidableEq U] {K h : ℕ}
    (forest : Fin K → DetSamplingTree U α h) (F : Finset U) {A : Finset U}
    (hA : A ∈ queryForest forest F) : A ∈ forestLeafList forest := by
  simp only [queryForest, List.mem_filterMap] at hA
  obtain ⟨i, hi, hq⟩ := hA
  simp only [forestLeafList, List.mem_flatMap]
  exact ⟨i, hi, queryTree_mem_leafList F (forest i) hq⟩

theorem subset_of_mem_queryForest [DecidableEq U] {K h : ℕ}
    (forest : Fin K → DetSamplingTree U α h) (F : Finset U) {A : Finset U}
    (hA : A ∈ queryForest forest F) : F ⊆ A := by
  simp only [queryForest, List.mem_filterMap] at hA
  obtain ⟨i, _, hq⟩ := hA
  exact subset_of_queryTree_eq_some F (forest i) hq

/-- Converting a removed-edge set `A ⊆ V × V` to the spanning subgraph `G - A` (`main.tex:680`). -/
@[expose] def subgraphOfRemoved {V : Type*} (W : WeightedDigraph V) (A : Finset (V × V)) :
    Digraph V :=
  ⟨fun u v ↦ W.graph.Adj u v ∧ (u, v) ∉ A⟩

theorem subgraphOfRemoved_le {V : Type*} (W : WeightedDigraph V) (A : Finset (V × V)) :
    subgraphOfRemoved W A ≤ W.graph :=
  fun _ _ h ↦ (h.1 : W.graph.Adj _ _)

/-- Converting a removed-vertex set `A ⊆ V` to the spanning subgraph `G - A` avoiding all edges
incident to `A`. -/
@[expose] def subgraphOfRemovedVertices {V : Type*} (W : WeightedDigraph V) (A : Finset V) :
    Digraph V :=
  ⟨fun u v ↦ W.graph.Adj u v ∧ u ∉ A ∧ v ∉ A⟩

theorem subgraphOfRemovedVertices_le {V : Type*} (W : WeightedDigraph V) (A : Finset V) :
    subgraphOfRemovedVertices W A ≤ W.graph :=
  fun _ _ h ↦ (h.1 : W.graph.Adj _ _)

/-- Build an `(L, f)`-replacement path covering from a forest of `K` sampling trees whenever
`queryForest` covers every hop-short replacement path. -/
noncomputable def toReplacementPathCovering {V : Type*} [DecidableEq V]
    (W : WeightedDigraph V) {L f K h : ℕ}
    (forest : Fin K → DetSamplingTree (V × V) α h)
    (hcov : ∀ F : Finset (V × V), (∀ e ∈ F, W.graph.Adj e.1 e.2) → F.card ≤ f →
      ∀ s t : V, HasHopShortReplacementPath W L (F : Set (V × V)) s t →
        ∃ A ∈ queryForest forest F,
          HasShortestReplacementPathIn W (subgraphOfRemoved W A) L (F : Set (V × V)) s t) :
    ReplacementPathCovering W L f := by
  classical
  exact
    { subgraphs := (forestLeafList forest).toFinset.image (subgraphOfRemoved W)
      isSubgraph := by
        intro H hH
        obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hH
        exact subgraphOfRemoved_le W A
      query := fun F ↦ (queryForest forest F).toFinset.image (subgraphOfRemoved W)
      query_subset := by
        intro F _ _ H hH
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hH
        exact Finset.mem_image.mpr
          ⟨A, List.mem_toFinset.mpr (mem_forestLeafList_of_mem_queryForest forest F
            (List.mem_toFinset.mp hA)), rfl⟩
      avoids_faults := by
        intro F _ _ H hH e he hadj
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hH
        have hsub := subset_of_mem_queryForest forest F (List.mem_toFinset.mp hA)
        exact hadj.2 (hsub he)
      covers := by
        intro F hF hcard s t hsp
        obtain ⟨A, hA, hret⟩ := hcov F hF hcard s t hsp
        exact ⟨subgraphOfRemoved W A,
          Finset.mem_image.mpr ⟨A, List.mem_toFinset.mpr hA, rfl⟩, hret⟩ }

theorem toReplacementPathCovering_coveringValue_le {V : Type*} [DecidableEq V]
    (W : WeightedDigraph V) {L f K h : ℕ}
    (forest : Fin K → DetSamplingTree (V × V) α h) (hcov) :
    (toReplacementPathCovering W (L := L) (f := f) forest hcov).coveringValue ≤ K * α ^ h := by
  classical
  unfold ReplacementPathCovering.coveringValue toReplacementPathCovering
  calc ((forestLeafList forest).toFinset.image (subgraphOfRemoved W)).card
      ≤ (forestLeafList forest).toFinset.card := Finset.card_image_le
    _ ≤ (forestLeafList forest).length := List.toFinset_card_le _
    _ = K * α ^ h := length_forestLeafList forest

theorem toReplacementPathCovering_query_card_le {V : Type*} [DecidableEq V]
    (W : WeightedDigraph V) {L f K h : ℕ}
    (forest : Fin K → DetSamplingTree (V × V) α h) (hcov) (F : Finset (V × V)) :
    ((toReplacementPathCovering W (L := L) (f := f) forest hcov).query F).card ≤ K := by
  classical
  unfold toReplacementPathCovering
  calc ((queryForest forest F).toFinset.image (subgraphOfRemoved W)).card
      ≤ (queryForest forest F).toFinset.card := Finset.card_image_le
    _ ≤ (queryForest forest F).length := List.toFinset_card_le _
    _ ≤ K := length_queryForest_le forest F

/-- Build an `(L, f)`-replacement path covering from a forest using the early-stopping capped
query `queryForestCapped M`, guaranteeing `|(query F)| ≤ min M K` deterministically. -/
noncomputable def toReplacementPathCoveringCapped {V : Type*} [DecidableEq V]
    (W : WeightedDigraph V) {L f K h : ℕ} (M : ℕ)
    (forest : Fin K → DetSamplingTree (V × V) α h)
    (hcov : ∀ F : Finset (V × V), (∀ e ∈ F, W.graph.Adj e.1 e.2) → F.card ≤ f →
      ∀ s t : V, HasHopShortReplacementPath W L (F : Set (V × V)) s t →
        ∃ A ∈ queryForestCapped M forest F,
          HasShortestReplacementPathIn W (subgraphOfRemoved W A) L (F : Set (V × V)) s t) :
    ReplacementPathCovering W L f := by
  classical
  exact
    { subgraphs := (forestLeafList forest).toFinset.image (subgraphOfRemoved W)
      isSubgraph := by
        intro H hH
        obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hH
        exact subgraphOfRemoved_le W A
      query := fun F ↦ (queryForestCapped M forest F).toFinset.image (subgraphOfRemoved W)
      query_subset := by
        intro F _ _ H hH
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hH
        have hmem : A ∈ queryForest forest F := List.mem_of_mem_take (List.mem_toFinset.mp hA)
        exact Finset.mem_image.mpr
          ⟨A, List.mem_toFinset.mpr (mem_forestLeafList_of_mem_queryForest forest F hmem), rfl⟩
      avoids_faults := by
        intro F _ _ H hH e he hadj
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hH
        have hmem : A ∈ queryForest forest F := List.mem_of_mem_take (List.mem_toFinset.mp hA)
        exact hadj.2 (subset_of_mem_queryForest forest F hmem he)
      covers := by
        intro F hF hcard s t hsp
        obtain ⟨A, hA, hret⟩ := hcov F hF hcard s t hsp
        exact ⟨subgraphOfRemoved W A,
          Finset.mem_image.mpr ⟨A, List.mem_toFinset.mpr hA, rfl⟩, hret⟩ }

theorem toReplacementPathCoveringCapped_coveringValue_le {V : Type*} [DecidableEq V]
    (W : WeightedDigraph V) {L f K h : ℕ} (M : ℕ)
    (forest : Fin K → DetSamplingTree (V × V) α h) (hcov) :
    (toReplacementPathCoveringCapped W (L := L) (f := f) M forest hcov).coveringValue ≤
      K * α ^ h := by
  classical
  unfold ReplacementPathCovering.coveringValue toReplacementPathCoveringCapped
  calc ((forestLeafList forest).toFinset.image (subgraphOfRemoved W)).card
      ≤ (forestLeafList forest).toFinset.card := Finset.card_image_le
    _ ≤ (forestLeafList forest).length := List.toFinset_card_le _
    _ = K * α ^ h := length_forestLeafList forest

theorem toReplacementPathCoveringCapped_query_card_le {V : Type*} [DecidableEq V]
    (W : WeightedDigraph V) {L f K h : ℕ} (M : ℕ)
    (forest : Fin K → DetSamplingTree (V × V) α h) (hcov) (F : Finset (V × V)) :
    ((toReplacementPathCoveringCapped W (L := L) (f := f) M forest hcov).query F).card ≤
      min M K := by
  classical
  unfold toReplacementPathCoveringCapped
  calc ((queryForestCapped M forest F).toFinset.image (subgraphOfRemoved W)).card
      ≤ (queryForestCapped M forest F).toFinset.card := Finset.card_image_le
    _ ≤ (queryForestCapped M forest F).length := List.toFinset_card_le _
    _ ≤ min M K := length_queryForestCapped_le M forest F

/-- Build a vertex-failure `(L, f)`-replacement path covering from a forest of vertex-sampling
trees using `queryForestCapped M`. -/
noncomputable def toVertexReplacementPathCoveringCapped {V : Type*} [DecidableEq V]
    (W : WeightedDigraph V) {L f K h : ℕ} (M : ℕ)
    (forest : Fin K → DetSamplingTree V α h)
    (hcov : ∀ F : Finset V, F.card ≤ f →
      ∀ s t : V, HasVertexHopShortReplacementPath W L (F : Set V) s t →
        ∃ A ∈ queryForestCapped M forest F,
          HasVertexShortestReplacementPathIn W (subgraphOfRemovedVertices W A) L
            (F : Set V) s t) :
    VertexReplacementPathCovering W L f := by
  classical
  exact
    { subgraphs := (forestLeafList forest).toFinset.image (subgraphOfRemovedVertices W)
      isSubgraph := by
        intro H hH
        obtain ⟨A, _, rfl⟩ := Finset.mem_image.mp hH
        exact subgraphOfRemovedVertices_le W A
      query := fun F ↦ (queryForestCapped M forest F).toFinset.image (subgraphOfRemovedVertices W)
      query_subset := by
        intro F _ H hH
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hH
        have hmem : A ∈ queryForest forest F := List.mem_of_mem_take (List.mem_toFinset.mp hA)
        exact Finset.mem_image.mpr
          ⟨A, List.mem_toFinset.mpr (mem_forestLeafList_of_mem_queryForest forest F hmem), rfl⟩
      avoids_faults := by
        intro F _ H hH u v hadj
        obtain ⟨A, hA, rfl⟩ := Finset.mem_image.mp hH
        have hmem : A ∈ queryForest forest F := List.mem_of_mem_take (List.mem_toFinset.mp hA)
        have hsub := subset_of_mem_queryForest forest F hmem
        exact ⟨fun hu ↦ hadj.2.1 (hsub hu), fun hv ↦ hadj.2.2 (hsub hv)⟩
      covers := by
        intro F hcard s t hsp
        obtain ⟨A, hA, hret⟩ := hcov F hcard s t hsp
        exact ⟨subgraphOfRemovedVertices W A,
          Finset.mem_image.mpr ⟨A, List.mem_toFinset.mpr hA, rfl⟩, hret⟩ }

theorem toVertexReplacementPathCoveringCapped_coveringValue_le {V : Type*} [DecidableEq V]
    (W : WeightedDigraph V) {L f K h : ℕ} (M : ℕ)
    (forest : Fin K → DetSamplingTree V α h) (hcov) :
    (toVertexReplacementPathCoveringCapped W (L := L) (f := f) M forest hcov).coveringValue ≤
      K * α ^ h := by
  classical
  unfold VertexReplacementPathCovering.coveringValue toVertexReplacementPathCoveringCapped
  calc ((forestLeafList forest).toFinset.image (subgraphOfRemovedVertices W)).card
      ≤ (forestLeafList forest).toFinset.card := Finset.card_image_le
    _ ≤ (forestLeafList forest).length := List.toFinset_card_le _
    _ = K * α ^ h := length_forestLeafList forest

theorem toVertexReplacementPathCoveringCapped_query_card_le {V : Type*} [DecidableEq V]
    (W : WeightedDigraph V) {L f K h : ℕ} (M : ℕ)
    (forest : Fin K → DetSamplingTree V α h) (hcov) (F : Finset V) :
    ((toVertexReplacementPathCoveringCapped W (L := L) (f := f) M forest hcov).query F).card ≤
      min M K := by
  classical
  unfold toVertexReplacementPathCoveringCapped
  calc ((queryForestCapped M forest F).toFinset.image (subgraphOfRemovedVertices W)).card
      ≤ (queryForestCapped M forest F).toFinset.card := Finset.card_image_le
    _ ≤ (queryForestCapped M forest F).length := List.toFinset_card_le _
    _ ≤ min M K := length_queryForestCapped_le M forest F

end DetSamplingTree

attribute [nolint defsWithUnderscore]
  WeightedDigraph.graph WeightedDigraph.weight
  WeightedDigraph.deleteEdges WeightedDigraph.deleteVertices WeightedDigraph.edgeFinset
  Walk.length Walk.edges Walk.support Walk.edgeFinset Walk.vertexFinset Walk.IsPath Walk.weight
  Walk.append Walk.map Walk.ofSubgraph
  IsShortestPath HasShortestReplacementPathIn HasHopShortReplacementPath
  HasVertexShortestReplacementPathIn HasVertexHopShortReplacementPath
  ReplacementPathCovering.subgraphs ReplacementPathCovering.query
  ReplacementPathCovering.coveringValue
  VertexReplacementPathCovering.subgraphs VertexReplacementPathCovering.query
  VertexReplacementPathCovering.coveringValue
  DetSamplingTree.rootSet DetSamplingTree.leafList DetSamplingTree.forestLeafList
  DetSamplingTree.queryTree DetSamplingTree.queryTreeSteps
  DetSamplingTree.queryForest DetSamplingTree.queryForestSteps DetSamplingTree.queryForestCapped
  DetSamplingTree.subgraphOfRemoved DetSamplingTree.subgraphOfRemovedVertices
  DetSamplingTree.toReplacementPathCovering DetSamplingTree.toReplacementPathCoveringCapped
  DetSamplingTree.toVertexReplacementPathCoveringCapped

end Papers.arxiv_2604_27966
