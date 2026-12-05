module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaito Harada, Taisuke Izumi, "A Simple
   Algorithm for the Directed Multiple Source Replacement Paths Problem", arXiv:2608.16615,
   https://arxiv.org/abs/2608.16615. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

/-!
# Directed Walks, Shortest-Path Distances, and Adjacency-List Digraphs

This module provides the unweighted directed-graph primitives used throughout the formalization
of Harada and Izumi, *A Simple Algorithm for the Directed Multiple Source Replacement Paths
Problem* (`arXiv:2608.16615`, Sections 2–3).

## Main definitions

- `Papers.arxiv_2608_16615.Walk`: directed walks in a `Digraph V`.
- `Papers.arxiv_2608_16615.deleteEdge`: the digraph `G \ e` obtained by deleting a single arc.
- `Papers.arxiv_2608_16615.dist`: unweighted shortest-path distance in `ℕ∞`.
- `Papers.arxiv_2608_16615.AdjDigraph`: an adjacency-list representation of a directed graph
  on `Fin n` storing both outgoing and incoming neighbor lists without parallel arcs.

## Main results

- `Papers.arxiv_2608_16615.Walk.exists_isPath_le`: every walk contains a simple path of no
  greater length using a subset of its arcs.
- `Papers.arxiv_2608_16615.exists_shortest_isPath`: finite distances are realized by simple
  shortest paths.
- `Papers.arxiv_2608_16615.Walk.exists_suffix_vertices`: the `d` vertices immediately preceding
  the terminal on a simple path of length `≥ d` form a `d`-element set disjoint from the terminal.
- `Papers.arxiv_2608_16615.dist_deleteEdge_eq_of_notMem_edges`: deleting an arc absent from a
  shortest path preserves the distance.
-/

public section

namespace Papers.arxiv_2608_16615

section Walks

variable {V : Type*}

/-- A directed walk from `u` to `v` in a digraph `G`. -/
inductive Walk (G : Digraph V) : V → V → Type _ where
  /-- The empty walk from a vertex to itself. -/
  | nil {u : V} : Walk G u u
  /-- Prepending a directed arc `u → v` to a walk from `v` to `w`. -/
  | cons {u v w : V} (h : G.Adj u v) (p : Walk G v w) : Walk G u w

namespace Walk

variable {G : Digraph V}

/-- The number of arcs in a directed walk. -/
@[expose] def length : {u v : V} → Walk G u v → ℕ
  | _, _, .nil => 0
  | _, _, .cons _ p => p.length + 1

@[simp]
theorem length_nil {u : V} : (Walk.nil (G := G) (u := u)).length = 0 := rfl

@[simp]
theorem length_cons {u v w : V} (h : G.Adj u v) (p : Walk G v w) :
    (Walk.cons h p).length = p.length + 1 := rfl

/-- Concatenation of two directed walks. -/
@[expose] def append : {u v w : V} → Walk G u v → Walk G v w → Walk G u w
  | _, _, _, .nil, q => q
  | _, _, _, .cons h p, q => .cons h (p.append q)

@[simp]
theorem append_nil {u v : V} (p : Walk G u v) : p.append .nil = p := by
  induction p with
  | nil => rfl
  | cons h p ih => simp [append, ih]

@[simp]
theorem nil_append {u v : V} (q : Walk G u v) : (Walk.nil (G := G)).append q = q := rfl

@[simp]
theorem length_append {u v w : V} (p : Walk G u v) (q : Walk G v w) :
    (p.append q).length = p.length + q.length := by
  induction p with
  | nil => simp [append]
  | cons h p ih => simp [append, ih]; omega

/-- The list of vertices visited by a directed walk, from start to end. -/
@[expose] def support : {u v : V} → Walk G u v → List V
  | u, _, .nil => [u]
  | u, _, .cons _ p => u :: p.support

@[simp]
theorem support_nil {u : V} : (Walk.nil (G := G) (u := u)).support = [u] := rfl

@[simp]
theorem support_cons {u v w : V} (h : G.Adj u v) (p : Walk G v w) :
    (Walk.cons h p).support = u :: p.support := rfl

/-- The support of a walk has length `p.length + 1`. -/
@[simp]
theorem length_support {u v : V} (p : Walk G u v) : p.support.length = p.length + 1 := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- The starting vertex belongs to the walk's support. -/
theorem start_mem_support {u v : V} (p : Walk G u v) : u ∈ p.support := by
  cases p <;> simp

/-- The ending vertex belongs to the walk's support. -/
theorem end_mem_support {u v : V} (p : Walk G u v) : v ∈ p.support := by
  induction p with
  | nil => simp
  | cons _ _ ih => exact List.mem_cons_of_mem _ ih

/-- The list of directed arcs `(x, y)` traversed by a walk. -/
@[expose] def edges : {u v : V} → Walk G u v → List (V × V)
  | _, _, .nil => []
  | u, _, .cons (v := v) _ p => (u, v) :: p.edges

@[simp]
theorem edges_nil {u : V} : (Walk.nil (G := G) (u := u)).edges = [] := rfl

@[simp]
theorem edges_cons {u v w : V} (h : G.Adj u v) (p : Walk G v w) :
    (Walk.cons h p).edges = (u, v) :: p.edges := rfl

/-- The edge list of a walk has length equal to the walk's length. -/
@[simp]
theorem length_edges {u v : V} (p : Walk G u v) : p.edges.length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- The edges of a concatenation are the concatenation of the edge lists. -/
@[simp]
theorem edges_append {u v w : V} (p : Walk G u v) (q : Walk G v w) :
    (p.append q).edges = p.edges ++ q.edges := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [append, ih]

/-- Every edge traversed by a walk is an arc of the digraph. -/
theorem adj_of_mem_edges {u v : V} {p : Walk G u v} {e : V × V} (he : e ∈ p.edges) :
    G.Adj e.1 e.2 := by
  induction p with
  | nil => simp at he
  | cons h p ih =>
    rcases List.mem_cons.mp he with rfl | hmem
    · exact h
    · exact ih hmem

/-- A directed walk is a simple path if its vertex support has no duplicates. -/
def IsPath {u v : V} (p : Walk G u v) : Prop :=
  p.support.Nodup

/-- The empty walk is a simple path. -/
theorem isPath_nil {u : V} : (Walk.nil (G := G) (u := u)).IsPath := by
  simp [IsPath]

/-- A `cons` walk is a simple path iff its start vertex is absent from the tail support and the
tail is a simple path. -/
theorem isPath_cons_iff {u v w : V} {h : G.Adj u v} {p : Walk G v w} :
    (Walk.cons h p).IsPath ↔ u ∉ p.support ∧ p.IsPath := by
  simp [IsPath]

/-- Map a walk along a subgraph inclusion `G ≤ H`. -/
@[expose] def mapLe {H : Digraph V} (hGH : G ≤ H) : {u v : V} → Walk G u v → Walk H u v
  | _, _, .nil => .nil
  | _, _, .cons h p => .cons (hGH h) (p.mapLe hGH)

@[simp]
theorem length_mapLe {H : Digraph V} (hGH : G ≤ H) {u v : V} (p : Walk G u v) :
    (p.mapLe hGH).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [mapLe, ih]

@[simp]
theorem edges_mapLe {H : Digraph V} (hGH : G ≤ H) {u v : V} (p : Walk G u v) :
    (p.mapLe hGH).edges = p.edges := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [mapLe, ih]

@[simp]
theorem support_mapLe {H : Digraph V} (hGH : G ≤ H) {u v : V} (p : Walk G u v) :
    (p.mapLe hGH).support = p.support := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [mapLe, ih]

/-- A walk splits at any vertex `x` in its support into prefix and suffix walks. -/
theorem split_at_vertex {u v x : V} (p : Walk G u v) (hx : x ∈ p.support) :
    ∃ (p₁ : Walk G u x) (p₂ : Walk G x v),
      p₁.length + p₂.length = p.length ∧
      p₁.edges ++ p₂.edges = p.edges ∧
      (∀ w, w ∈ p₁.support → w ∈ p.support) ∧
      (∀ w, w ∈ p₂.support → w ∈ p.support) := by
  classical
  induction p with
  | @nil u =>
    have hxu : x = u := by simpa using hx
    subst hxu
    exact ⟨.nil, .nil, rfl, rfl, fun _ hw => hw, fun _ hw => hw⟩
  | @cons a b c h p ih =>
    rcases List.mem_cons.mp hx with rfl | hmem
    · exact ⟨.nil, .cons h p, by simp, rfl,
        fun _ hw => by simp only [support_nil, List.mem_singleton] at hw; subst hw; simp,
        fun _ hw => hw⟩
    · obtain ⟨p₁, p₂, hlen, hedg, hsup₁, hsup₂⟩ := ih hmem
      refine ⟨.cons h p₁, p₂, by simp; omega, by simp [hedg], ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsup₁ w hw')
      · intro w hw
        exact List.mem_cons_of_mem _ (hsup₂ w hw)

/-- Taking a suffix of a walk starting at a vertex in its support yields a strictly shorter walk
whenever the vertex is not the head of a `cons`. -/
theorem dropUntil {u v x : V} (p : Walk G u v) (hx : x ∈ p.support) :
    ∃ q : Walk G x v, q.length ≤ p.length ∧
      (∀ e ∈ q.edges, e ∈ p.edges) ∧
      (∀ w ∈ q.support, w ∈ p.support) := by
  obtain ⟨_, p₂, hlen, hedg, _, hsup₂⟩ := p.split_at_vertex hx
  exact ⟨p₂, by omega, fun e he => hedg ▸ List.mem_append_right _ he, hsup₂⟩

/-- Every directed walk contains a simple path with the same endpoints, at most the same length,
and using a subset of its arcs. -/
theorem exists_isPath_le {u v : V} (p : Walk G u v) :
    ∃ q : Walk G u v, q.IsPath ∧ q.length ≤ p.length ∧ ∀ e ∈ q.edges, e ∈ p.edges := by
  classical
  induction p with
  | nil => exact ⟨.nil, isPath_nil, le_rfl, fun _ h => h⟩
  | @cons a b c h p ih =>
    obtain ⟨q, hq_path, hq_len, hq_edg⟩ := ih
    by_cases ha : a ∈ q.support
    · have hdrop : ∃ r : Walk G a c, r.IsPath ∧ r.length ≤ q.length ∧
          ∀ e ∈ r.edges, e ∈ q.edges := by
        clear hq_len hq_edg h p
        induction q with
        | @nil u =>
          have : a = u := by simpa using ha
          subst this
          exact ⟨.nil, isPath_nil, le_rfl, fun _ he => he⟩
        | @cons x y z hxy q' ihq =>
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact ⟨.cons hxy q', hq_path, le_rfl, fun _ he => he⟩
          · obtain ⟨r', hr'p, hr'l, hr'e⟩ := ihq (isPath_cons_iff.mp hq_path).2 ha'
            exact ⟨r', hr'p, by simp only [length_cons]; omega,
              fun e he => List.mem_cons_of_mem _ (hr'e e he)⟩
      obtain ⟨r, hr_p, hr_l, hr_e⟩ := hdrop
      exact ⟨r, hr_p, by simp only [length_cons]; omega,
        fun e he => List.mem_cons_of_mem _ (hq_edg e (hr_e e he))⟩
    · refine ⟨.cons h q, isPath_cons_iff.mpr ⟨ha, hq_path⟩, by simp only [length_cons]; omega,
        fun e he => ?_⟩
      rcases List.mem_cons.mp he with rfl | he'
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (hq_edg e he')

/-- A simple path in a finite digraph has length strictly less than `Fintype.card V`. -/
theorem IsPath.length_lt_card [Fintype V] {u v : V} {p : Walk G u v} (hp : p.IsPath) :
    p.length < Fintype.card V := by
  have hle : p.support.length ≤ Fintype.card V := List.Nodup.length_le_card hp
  rw [length_support] at hle
  omega

/-- A walk splits at any edge `e = (x, y)` in its edge list. -/
theorem split_at_edge {u v x y : V} (p : Walk G u v) (he : (x, y) ∈ p.edges) :
    ∃ (p₁ : Walk G u x) (_ : G.Adj x y) (p₂ : Walk G y v),
      p₁.length + 1 + p₂.length = p.length ∧
      p₁.edges ++ (x, y) :: p₂.edges = p.edges := by
  induction p with
  | nil => simp at he
  | @cons a b c h p ih =>
    rcases List.mem_cons.mp he with hEq | hmem
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hEq
      exact ⟨.nil, h, p, by simp; omega, rfl⟩
    · obtain ⟨p₁, hxy, p₂, hlen, hedg⟩ := ih hmem
      exact ⟨.cons h p₁, hxy, p₂, by simp; omega, by simp [hedg]⟩

/-- A walk of length `≥ 1` can be decomposed into a prefix walk and its last arc. -/
theorem split_last {u v : V} (p : Walk G u v) (hp : 0 < p.length) :
    ∃ (y : V) (p₁ : Walk G u y) (_ : G.Adj y v),
      p₁.length + 1 = p.length ∧ p₁.edges ++ [(y, v)] = p.edges := by
  induction p with
  | nil => simp at hp
  | @cons a b c h p ih =>
    cases p with
    | nil => exact ⟨a, .nil, h, rfl, rfl⟩
    | @cons b' c' d' h' p' =>
      obtain ⟨y, p₁, hyt, hlen, hedg⟩ := ih (by simp)
      exact ⟨y, .cons h p₁, hyt, by simp only [length_cons] at hlen ⊢; omega, by simp [hedg]⟩

/-- Splitting a walk at a specified remaining suffix length `d ≤ p.length`. -/
theorem split_at_suffix_length {u v : V} (p : Walk G u v) {d : ℕ} (hd : d ≤ p.length) :
    ∃ (r : V) (p₁ : Walk G u r) (p₂ : Walk G r v),
      p₁.length + p₂.length = p.length ∧ p₂.length = d ∧
      p₁.edges ++ p₂.edges = p.edges ∧
      p₁.support.dropLast ++ p₂.support = p.support := by
  induction p generalizing d with
  | @nil u =>
    have hd0 : d = 0 := by simpa using hd
    subst hd0
    exact ⟨u, .nil, .nil, rfl, rfl, rfl, rfl⟩
  | @cons a b c h p ih =>
    by_cases heq : d = p.length + 1
    · subst heq
      exact ⟨a, .nil, .cons h p, by simp, rfl, rfl, rfl⟩
    · have hd' : d ≤ p.length := by simp at hd; omega
      obtain ⟨r, p₁, p₂, hlen, hd₂, hedg, hsup⟩ := ih hd'
      refine ⟨r, .cons h p₁, p₂, by simp; omega, hd₂, by simp [hedg], ?_⟩
      cases p₁ with
      | nil => simpa using hsup
      | cons _ _ =>
        simp only [support_cons, List.dropLast_cons_of_ne_nil (List.cons_ne_nil _ _),
          List.cons_append]
        exact congrArg (a :: ·) hsup

/-- The last vertex of a walk's support is its endpoint. -/
private theorem getLast_support {u v : V} (p : Walk G u v) (hne : p.support ≠ []) :
    p.support.getLast hne = v := by
  induction p with
  | nil => rfl
  | cons _ q' ih =>
    have hne' : q'.support ≠ [] := by cases q' <;> simp
    simpa [support_cons, List.getLast_cons hne'] using ih hne'

/-- Every vertex in a simple path's suffix of length `d` (excluding the endpoint `v`) lies at
walk distance at most `d` from `v`, and there are exactly `d` such distinct vertices. -/
theorem exists_suffix_vertices {u v : V} (p : Walk G u v) (hp : p.IsPath)
    {d : ℕ} (hd : d ≤ p.length) :
    ∃ W : Finset V, W.card = d ∧ v ∉ W ∧
      ∀ r ∈ W, ∃ (p₁ : Walk G u r) (p₂ : Walk G r v),
        p₁.length + p₂.length = p.length ∧ p₂.length ≤ d ∧
        (∀ e ∈ p₁.edges, e ∈ p.edges) ∧ (∀ e ∈ p₂.edges, e ∈ p.edges) := by
  classical
  obtain ⟨r₀, q₁, q₂, hlen, hq₂_len, hedg, hsup⟩ := p.split_at_suffix_length hd
  have hq₂_nodup : q₂.support.Nodup := by
    have hnd : (q₁.support.dropLast ++ q₂.support).Nodup := hsup ▸ hp
    exact (List.nodup_append.mp hnd).2.1
  let L : List V := q₂.support.dropLast
  have hL_len : L.length = d := by
    simp [L, hq₂_len]
  have hL_nodup : L.Nodup := List.Nodup.sublist (List.dropLast_sublist _) hq₂_nodup
  have hq₂_ne : q₂.support ≠ [] := by
    cases q₂ <;> simp
  have hq₂_last : q₂.support.getLast hq₂_ne = v := getLast_support q₂ hq₂_ne
  have hv_notMem_L : v ∉ L := by
    have hsplit : L ++ [v] = q₂.support := by
      simpa [L, hq₂_last] using List.dropLast_append_getLast hq₂_ne
    have hnd : (L ++ [v]).Nodup := hsplit ▸ hq₂_nodup
    intro hv
    exact (List.nodup_append.mp hnd).2.2 v hv v (List.mem_singleton_self v) rfl
  refine ⟨L.toFinset, ?_, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup hL_nodup, hL_len]
  · simpa using hv_notMem_L
  · intro r hr
    have hr_mem : r ∈ q₂.support :=
      List.dropLast_subset _ (List.mem_toFinset.mp hr)
    obtain ⟨s₁, s₂, hslen, hsedg, _, _⟩ := q₂.split_at_vertex hr_mem
    refine ⟨q₁.append s₁, s₂, ?_, by omega, ?_, ?_⟩
    · rw [length_append]; omega
    · intro e he
      rw [edges_append, List.mem_append] at he
      rw [← hedg, List.mem_append]
      rcases he with he | he
      · exact Or.inl he
      · exact Or.inr (hsedg ▸ List.mem_append_left _ he)
    · intro e he
      rw [← hedg, List.mem_append]
      exact Or.inr (hsedg ▸ List.mem_append_right _ he)

end Walk

/-! ### Edge deletion and shortest-path distance -/

/-- The digraph `G \ e` obtained from `G` by deleting a single directed arc `e`. -/
@[expose] def deleteEdge (G : Digraph V) (e : V × V) : Digraph V where
  Adj u v := G.Adj u v ∧ (u, v) ≠ e

@[simp]
theorem deleteEdge_adj {G : Digraph V} {e : V × V} {u v : V} :
    (deleteEdge G e).Adj u v ↔ G.Adj u v ∧ (u, v) ≠ e := Iff.rfl

/-- `G \ e` is a subdigraph of `G`. -/
theorem deleteEdge_le (G : Digraph V) (e : V × V) : deleteEdge G e ≤ G :=
  fun _ _ h => h.1

/-- Lifting a walk in `G` that avoids `e` to a walk in `G \ e`. -/
@[expose] def Walk.toDeleteEdge {G : Digraph V} {e : V × V} :
    {u v : V} → (p : Walk G u v) → e ∉ p.edges → Walk (deleteEdge G e) u v
  | _, _, .nil, _ => .nil
  | _, _, .cons h p, he =>
    .cons ⟨h, fun hEq => he (hEq ▸ List.mem_cons_self)⟩
      (p.toDeleteEdge (fun hmem => he (List.mem_cons_of_mem _ hmem)))

@[simp]
theorem Walk.length_toDeleteEdge {G : Digraph V} {e : V × V} {u v : V}
    (p : Walk G u v) (he : e ∉ p.edges) :
    (p.toDeleteEdge he).length = p.length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ (ih _)

/-- Unweighted shortest-path distance from `u` to `v` in a digraph `G`, valued in `ℕ∞`
(`⊤` when `v` is unreachable from `u`). -/
noncomputable def dist (G : Digraph V) (u v : V) : ℕ∞ :=
  ⨅ p : Walk G u v, (p.length : ℕ∞)

/-- The distance from a vertex to itself is `0`. -/
@[simp]
theorem dist_self (G : Digraph V) (u : V) : dist G u u = 0 :=
  le_antisymm (iInf_le_of_le .nil (by simp)) bot_le

/-- The distance is at most the length of any walk. -/
theorem dist_le_length {G : Digraph V} {u v : V} (p : Walk G u v) :
    dist G u v ≤ (p.length : ℕ∞) :=
  iInf_le (fun q : Walk G u v => (q.length : ℕ∞)) p

/-- A single directed arc bounds the distance by `1`. -/
theorem dist_le_one_of_adj {G : Digraph V} {u v : V} (h : G.Adj u v) :
    dist G u v ≤ 1 :=
  (dist_le_length (Walk.cons h .nil)).trans_eq (by simp)

/-- Triangle inequality for unweighted directed shortest-path distance. -/
theorem dist_triangle (G : Digraph V) (u v w : V) :
    dist G u w ≤ dist G u v + dist G v w := by
  unfold dist
  rw [ENat.iInf_add]
  refine le_iInf fun p => ?_
  rw [ENat.add_iInf]
  refine le_iInf fun q => ?_
  calc
    ⨅ r : Walk G u w, (r.length : ℕ∞) ≤ ((p.append q).length : ℕ∞) := iInf_le _ (p.append q)
    _ = (p.length : ℕ∞) + (q.length : ℕ∞) := by rw [Walk.length_append, Nat.cast_add]

/-- Passing to a subdigraph can only increase distances. -/
theorem dist_anti {G H : Digraph V} (hGH : G ≤ H) (u v : V) :
    dist H u v ≤ dist G u v := by
  unfold dist
  refine le_iInf fun p => ?_
  exact (iInf_le _ (p.mapLe hGH)).trans_eq (by rw [Walk.length_mapLe])

/-- Deleting an edge can only increase distances. -/
theorem dist_le_deleteEdge (G : Digraph V) (e : V × V) (u v : V) :
    dist G u v ≤ dist (deleteEdge G e) u v :=
  dist_anti (deleteEdge_le G e) u v

/-- A distance is `⊤` iff there is no walk between the endpoints. -/
theorem dist_eq_top_iff {G : Digraph V} {u v : V} :
    dist G u v = ⊤ ↔ IsEmpty (Walk G u v) := by
  constructor
  · intro h
    refine ⟨fun p => ?_⟩
    have hle := dist_le_length p
    rw [h] at hle
    exact (ENat.natCast_ne_top p.length) (top_unique hle)
  · intro h
    unfold dist
    exact iInf_of_empty _

/-- Any finite distance is attained by a directed walk of that exact length. -/
theorem exists_walk_of_dist_eq {G : Digraph V} {u v : V} {d : ℕ}
    (hd : dist G u v = (d : ℕ∞)) :
    ∃ p : Walk G u v, p.length = d := by
  classical
  have hne : Nonempty (Walk G u v) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have htop := dist_eq_top_iff.mpr h
    rw [hd] at htop
    exact ENat.natCast_ne_top d htop
  let S : Set ℕ := {k | ∃ p : Walk G u v, p.length = k}
  have hS : S.Nonempty := ⟨hne.some.length, hne.some, rfl⟩
  let m := Nat.find hS
  obtain ⟨p, hp⟩ := Nat.find_spec hS
  have hmin : ∀ q : Walk G u v, m ≤ q.length := fun q => Nat.find_min' hS ⟨q, rfl⟩
  have hdist : dist G u v = (m : ℕ∞) := by
    refine le_antisymm ?_ ?_
    · exact (dist_le_length p).trans_eq (congrArg Nat.cast hp)
    · exact le_iInf fun q => Nat.cast_le.mpr (hmin q)
  rw [hdist, Nat.cast_inj] at hd
  exact ⟨p, hp.trans hd⟩

/-- Any finite distance is attained by a simple directed path of that exact length. -/
theorem exists_shortest_isPath {G : Digraph V} {u v : V} {d : ℕ}
    (hd : dist G u v = (d : ℕ∞)) :
    ∃ p : Walk G u v, p.IsPath ∧ p.length = d := by
  obtain ⟨p, hp⟩ := exists_walk_of_dist_eq hd
  obtain ⟨q, hq_path, hq_le, _⟩ := p.exists_isPath_le
  have hge : d ≤ q.length := by
    have := dist_le_length q
    rw [hd] at this
    exact Nat.cast_le.mp this
  exact ⟨q, hq_path, by omega⟩

/-- Every finite distance in a finite digraph is strictly less than `Fintype.card V`. -/
theorem dist_lt_card [Fintype V] {G : Digraph V} {u v : V} {d : ℕ}
    (hd : dist G u v = (d : ℕ∞)) :
    d < Fintype.card V := by
  obtain ⟨p, hp, hlen⟩ := exists_shortest_isPath hd
  exact hlen ▸ hp.length_lt_card

/-- Distance is `0` iff the endpoints coincide. -/
theorem dist_eq_zero_iff {G : Digraph V} {u v : V} :
    dist G u v = 0 ↔ u = v := by
  constructor
  · intro h
    obtain ⟨p, hp⟩ := exists_walk_of_dist_eq (d := 0) h
    cases p with
    | nil => rfl
    | cons _ _ => simp at hp
  · rintro rfl
    exact dist_self G u

/-- Distinct vertices have distance at least `1`. -/
theorem one_le_dist_of_ne {G : Digraph V} {u v : V} (h : u ≠ v) :
    1 ≤ dist G u v := by
  cases hd : dist G u v using ENat.recTopCoe with
  | top => exact le_top
  | coe d =>
    rcases d with _ | d
    · exact absurd (dist_eq_zero_iff.mp hd) h
    · exact Nat.cast_le.mpr (Nat.succ_le_succ (Nat.zero_le d))

/-- Deleting an edge absent from a shortest `u`--`v` walk preserves the distance. -/
theorem dist_deleteEdge_eq_of_notMem_edges {G : Digraph V} {e : V × V} {u v : V}
    {p : Walk G u v} (hp : (p.length : ℕ∞) = dist G u v) (he : e ∉ p.edges) :
    dist (deleteEdge G e) u v = dist G u v := by
  refine le_antisymm ?_ (dist_le_deleteEdge G e u v)
  calc
    dist (deleteEdge G e) u v ≤ ((p.toDeleteEdge he).length : ℕ∞) := dist_le_length _
    _ = (p.length : ℕ∞) := by rw [Walk.length_toDeleteEdge]
    _ = dist G u v := hp

/-- Every decomposition `p₁, p₂` of a shortest walk has optimal prefix and suffix lengths. -/
theorem dist_split_of_shortest {G : Digraph V} {u x v : V} {d : ℕ}
    (hd : dist G u v = (d : ℕ∞)) {p₁ : Walk G u x} {p₂ : Walk G x v}
    (hlen : p₁.length + p₂.length = d) :
    dist G u x = (p₁.length : ℕ∞) ∧ dist G x v = (p₂.length : ℕ∞) := by
  have h1 := dist_le_length p₁
  have h2 := dist_le_length p₂
  have htri := dist_triangle G u x v
  rw [hd] at htri
  cases hux : dist G u x using ENat.recTopCoe with
  | top => rw [hux] at h1; exact absurd (top_unique h1) (ENat.natCast_ne_top _)
  | coe a =>
    cases hxv : dist G x v using ENat.recTopCoe with
    | top => rw [hxv] at h2; exact absurd (top_unique h2) (ENat.natCast_ne_top _)
    | coe b =>
      rw [hux] at h1 htri
      rw [hxv] at h2 htri
      have ha : a ≤ p₁.length := Nat.cast_le.mp h1
      have hb : b ≤ p₂.length := Nat.cast_le.mp h2
      have hab : d ≤ a + b := by
        have : (d : ℕ∞) ≤ ((a + b : ℕ) : ℕ∞) := by simpa [Nat.cast_add] using htri
        exact Nat.cast_le.mp this
      have ha_eq : a = p₁.length := by omega
      have hb_eq : b = p₂.length := by omega
      exact ⟨by rw [ha_eq], by rw [hb_eq]⟩

/-- If an arc `(x, y)` lies on a shortest `u`--`v` walk, then `dist G y v ≤ dist G u v - 1`
(specifically `dist G u v = dist G u x + 1 + dist G y v`). -/
theorem dist_of_mem_shortest_edges {G : Digraph V} {u v x y : V} {d : ℕ}
    (hd : dist G u v = (d : ℕ∞)) {p : Walk G u v} (hp : p.length = d)
    (he : (x, y) ∈ p.edges) :
    ∃ a b : ℕ, dist G u x = (a : ℕ∞) ∧ dist G y v = (b : ℕ∞) ∧ a + 1 + b = d := by
  obtain ⟨p₁, hxy, p₂, hlen, _⟩ := p.split_at_edge he
  have hlen' : p₁.length + (Walk.cons hxy p₂).length = d := by
    simp only [Walk.length_cons]
    omega
  obtain ⟨h1, h2⟩ := dist_split_of_shortest hd hlen'
  have h2' : dist G x v = (1 + p₂.length : ℕ) := by
    simpa [Walk.length_cons, Nat.add_comm] using h2
  have hlen2 : (Walk.cons hxy .nil).length + p₂.length = 1 + p₂.length := by simp
  obtain ⟨_, hy⟩ := dist_split_of_shortest h2' hlen2
  exact ⟨p₁.length, p₂.length, h1, hy, by omega⟩

/-- If a shortest `r`--`t` walk avoids `e = (u, v)` whenever `dist(r, t) ≤ Δ` and `Δ ≤ dist(v, t)`,
this is the key avoidance lemma used in Lemma 5 (`lem:far`) and Lemma 6 (`lem:correctness`). -/
theorem dist_deleteEdge_eq_of_le_dist_head {G : Digraph V} {u v r t : V} {drt dvt : ℕ}
    (hrt : dist G r t = (drt : ℕ∞)) (hvt : dist G v t = (dvt : ℕ∞)) (hle : drt ≤ dvt) :
    dist (deleteEdge G (u, v)) r t = (drt : ℕ∞) := by
  obtain ⟨p, _, hp_len⟩ := exists_shortest_isPath hrt
  have hnotMem : (u, v) ∉ p.edges := by
    intro hmem
    obtain ⟨a, b, _, hvb, hab⟩ := dist_of_mem_shortest_edges hrt hp_len hmem
    rw [hvt, Nat.cast_inj] at hvb
    omega
  rw [dist_deleteEdge_eq_of_notMem_edges (p := p) (by rw [hp_len, hrt]) hnotMem, hrt]

end Walks

/-! ### Adjacency-list representation of a finite directed graph -/

/-- An adjacency-list representation of a finite directed graph on `Fin n` without parallel arcs,
storing both outgoing and incoming neighbor lists. -/
@[ext]
structure AdjDigraph (n : ℕ) where
  /-- Outgoing neighbors of each vertex, without duplicates. -/
  outAdj : Fin n → List (Fin n)
  /-- Incoming neighbors of each vertex, without duplicates. -/
  inAdj : Fin n → List (Fin n)
  /-- Outgoing adjacency lists have no duplicate targets. -/
  outAdj_nodup : ∀ u, (outAdj u).Nodup
  /-- Incoming adjacency lists have no duplicate sources. -/
  inAdj_nodup : ∀ v, (inAdj v).Nodup
  /-- Outgoing and incoming adjacency lists represent the same arc relation. -/
  mem_inAdj_iff : ∀ u v, u ∈ inAdj v ↔ v ∈ outAdj u

namespace AdjDigraph

variable {n : ℕ}

/-- The underlying Mathlib `Digraph (Fin n)` of an adjacency-list digraph. -/
@[expose] def toDigraph (G : AdjDigraph n) : Digraph (Fin n) where
  Adj u v := v ∈ G.outAdj u

/-- Decidability of adjacency for `G.toDigraph`. -/
instance instDecidableAdj (G : AdjDigraph n) : DecidableRel G.toDigraph.Adj :=
  fun u v => inferInstanceAs (Decidable (v ∈ G.outAdj u))

@[simp]
theorem toDigraph_adj (G : AdjDigraph n) (u v : Fin n) :
    G.toDigraph.Adj u v ↔ v ∈ G.outAdj u := Iff.rfl

/-- Membership in `inAdj v` is equivalent to adjacency `u → v`. -/
theorem mem_inAdj_iff_adj (G : AdjDigraph n) (u v : Fin n) :
    u ∈ G.inAdj v ↔ G.toDigraph.Adj u v :=
  G.mem_inAdj_iff u v

/-- The number of directed edges `m = |E|` of `G`. -/
def numEdges (G : AdjDigraph n) : ℕ :=
  ∑ u : Fin n, (G.outAdj u).length

/-- The edge count equals the sum of outgoing adjacency-list lengths. -/
theorem numEdges_eq_sum (G : AdjDigraph n) :
    G.numEdges = ∑ u : Fin n, (G.outAdj u).length := by rfl

/-- The in-degree of vertex `v`. -/
def indeg (G : AdjDigraph n) (v : Fin n) : ℕ :=
  (G.inAdj v).length

/-- The in-degree equals the length of the incoming adjacency list. -/
theorem indeg_eq (G : AdjDigraph n) (v : Fin n) :
    G.indeg v = (G.inAdj v).length := by rfl

/-- The out-degree of vertex `u`. -/
def outdeg (G : AdjDigraph n) (u : Fin n) : ℕ :=
  (G.outAdj u).length

/-- The sum of in-degrees equals the number of edges `m`. -/
theorem sum_indeg_eq_numEdges (G : AdjDigraph n) :
    ∑ v : Fin n, G.indeg v = G.numEdges := by
  classical
  have h_in (v : Fin n) :
      G.indeg v = ∑ u : Fin n, if G.toDigraph.Adj u v then 1 else 0 := by
    rw [indeg, ← List.toFinset_card_of_nodup (G.inAdj_nodup v)]
    have hEq : (G.inAdj v).toFinset = Finset.univ.filter (fun u => G.toDigraph.Adj u v) := by
      ext u
      simp [G.mem_inAdj_iff_adj]
    rw [hEq, Finset.card_filter]
  have h_out (u : Fin n) :
      (G.outAdj u).length = ∑ v : Fin n, if G.toDigraph.Adj u v then 1 else 0 := by
    rw [← List.toFinset_card_of_nodup (G.outAdj_nodup u)]
    have hEq : (G.outAdj u).toFinset = Finset.univ.filter (fun v => G.toDigraph.Adj u v) := by
      ext v
      simp
    rw [hEq, Finset.card_filter]
  calc
    ∑ v : Fin n, G.indeg v
        = ∑ v : Fin n, ∑ u : Fin n, if G.toDigraph.Adj u v then 1 else 0 := by
          refine Finset.sum_congr rfl fun v _ => h_in v
    _ = ∑ u : Fin n, ∑ v : Fin n, if G.toDigraph.Adj u v then 1 else 0 := Finset.sum_comm
    _ = ∑ u : Fin n, (G.outAdj u).length := by
          refine Finset.sum_congr rfl fun u _ => (h_out u).symm
    _ = G.numEdges := rfl

/-- The number of edges in a simple (no-parallel-arc) digraph on `n` vertices is at most `n²`. -/
theorem numEdges_le_sq (G : AdjDigraph n) : G.numEdges ≤ n * n := by
  have hle (u : Fin n) : (G.outAdj u).length ≤ n := by
    simpa [Fintype.card_fin] using List.Nodup.length_le_card (G.outAdj_nodup u)
  calc
    G.numEdges = ∑ u : Fin n, (G.outAdj u).length := rfl
    _ ≤ ∑ _u : Fin n, n := Finset.sum_le_sum fun u _ => hle u
    _ = n * n := by simp

end AdjDigraph

end Papers.arxiv_2608_16615
