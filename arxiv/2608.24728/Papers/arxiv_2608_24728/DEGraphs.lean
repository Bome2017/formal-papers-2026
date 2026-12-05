module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Karthekeyan Chandrasekaran, Krishna
   Kalathur, "Polynomial-time Stable Matching in Network Hypergraphs", arXiv:2608.24728 (v1),
   https://arxiv.org/abs/2608.24728. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import PaperLib.Combinatorics.Digraph.Acyclic
public import PaperLib.Combinatorics.Digraph.RootedForest
public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.GraphMinor.Treewidth
public import PaperLib.Combinatorics.SimpleGraph.RootedTree
public import PaperLib.Combinatorics.SimpleGraph.Chordal.JunctionTree
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Star

/-!
# Directed-Edge Graphs, Clique-Acyclic Super-Orientations, and the Directed-Arc Helly Property

This module formalizes the structural graph and digraph foundations from Section 3 and the
directed-arc Helly machinery from Section 4 of Chandrasekaran and Kalathur, *Polynomial-time Stable
Matching in Network Hypergraphs* (`arXiv:2608.24728v1`):

1. **Oriented trees, directed tree paths, and directed-edge (DE) graphs**:
   `DirectedTreePath T` packages a duplicate-free nonempty directed path in a digraph `T` together
   with its vertex set `DirectedTreePath.vertexSet`, consecutive arc list
   `DirectedTreePath.arcList`, arc set `DirectedTreePath.arcSet`, and finite arc set
   `DirectedTreePath.arcFinset`. We establish in-arc and out-arc uniqueness along directed paths,
   subtree connectivity `(T.toSimpleGraphInclusive.induce P.vertexSet).Preconnected`, and the fact
   that in an oriented tree `T`, the unique underlying undirected tree path between any two vertices
   of `P` is supported inside `P.vertexSet` and takes all its edges from `P.arcSet`. We then define
   the path-arc intersection graph `arcIntersectionGraph T P` and the predicates `IsDEGraphOf` and
   `IsDEGraph`.
2. **Super-orientations of simple undirected graphs**:
   `IsSuperOrientation D G` requires `D` to be loopless with inclusive underlying simple graph `G`,
   characterized pointwise by `G.Adj u v ↔ D.Adj u v ∨ D.Adj v u`, and satisfied both by every
   orientation `D.IsOrientationOf G` and by the bidirected digraph `G.toDigraph`.
3. **Clique-acyclic super-orientations and sink / maximal-clique characterizations**:
   `strictSubdigraph D := D \ D.reverse` retains the strictly unidirectional arcs of `D`,
   `IsCliqueAcyclicSuperOrientation D G` requires `(strictSubdigraph D).induce Q` to be acyclic on
   every clique `Q` of `G`, and `IsSinkIn D U s` expresses that `s ∈ U` receives an arc in `D` from
   every `u ∈ U \ {s}`. We prove the sink characterization of clique-acyclic super-orientations on
   finite vertex types (`isCliqueAcyclicSuperOrientation_iff_forall_clique_exists_sink`) and the
   maximal-clique characterization (`isCliqueAcyclicSuperOrientation_iff_forall_maximal_clique`).
4. **Monma–Wei directed-arc Helly property and the undirected star counterexample**:
   `directed_arc_helly` proves that any finite nonempty family of non-empty directed paths in an
   oriented tree whose arc sets pairwise intersect has a common arc
   (`exists_common_arc_of_isClique_arcIntersectionGraph` for cliques in DE graphs), and
   `undirected_tree_edge_helly_counterexample` formalizes the paper's counterexample showing that
   the undirected edge-Helly property fails on the 3-leaf star tree
   `SimpleGraph.starGraph (0 : Fin 4)`.
-/

@[expose] public section

namespace Papers.arxiv_2608_24728

open Relation SimpleGraph

/-! ### Section 1: Directed Tree Paths and Directed-Edge (DE) Graphs -/

/-- A directed path in a digraph `T`, packaged as a nonempty duplicate-free vertex list `verts`
satisfying `T.IsDirectedPath verts`. -/
@[ext]
structure DirectedTreePath {U : Type*} (T : Digraph U) where
  /-- The ordered list of vertices visited by the directed path. -/
  verts : List U
  /-- Proof that `verts` is a nonempty, duplicate-free directed path in `T`. -/
  isDirectedPath : T.IsDirectedPath verts

namespace DirectedTreePath

variable {U : Type*} {T : Digraph U}

/-- Every `DirectedTreePath` has a nonempty vertex list. -/
theorem verts_ne_nil (P : DirectedTreePath T) : P.verts ≠ [] := P.isDirectedPath.ne_nil

/-- Every `DirectedTreePath` has a duplicate-free vertex list. -/
theorem nodup (P : DirectedTreePath T) : P.verts.Nodup := P.isDirectedPath.nodup

/-- Consecutive vertices of a `DirectedTreePath` are adjacent in `T`. -/
theorem isChain (P : DirectedTreePath T) : P.verts.IsChain T.Adj := P.isDirectedPath.isChain

/-- The single-vertex directed path `[u]` at any vertex `u : U`. -/
def singleton (T : Digraph U) (u : U) : DirectedTreePath T :=
  ⟨[u], Digraph.isDirectedPath_singleton T u⟩

/-- The set of vertices visited by a directed path `P`. -/
def vertexSet (P : DirectedTreePath T) : Set U := {u : U | u ∈ P.verts}

/-- Membership characterization for `DirectedTreePath.vertexSet`. -/
@[simp]
theorem mem_vertexSet_iff (P : DirectedTreePath T) {u : U} : u ∈ P.vertexSet ↔ u ∈ P.verts :=
  Iff.rfl

/-- The vertex set of any directed path is nonempty. -/
theorem vertexSet_nonempty (P : DirectedTreePath T) : P.vertexSet.Nonempty :=
  ⟨P.verts.head P.verts_ne_nil, List.head_mem P.verts_ne_nil⟩

/-- The ordered list of consecutive directed arcs `(u, v)` traversed by `P`. -/
def arcList (P : DirectedTreePath T) : List (U × U) := P.verts.zip P.verts.tail

/-- The set of directed arcs `(u, v)` traversed by `P`. -/
def arcSet (P : DirectedTreePath T) : Set (U × U) := {a : U × U | a ∈ P.arcList}

/-- Membership characterization for `DirectedTreePath.arcSet`. -/
@[simp]
theorem mem_arcSet_iff (P : DirectedTreePath T) {a : U × U} : a ∈ P.arcSet ↔ a ∈ P.arcList :=
  Iff.rfl

/-- The finite set of directed arcs traversed by `P`. -/
def arcFinset [DecidableEq U] (P : DirectedTreePath T) : Finset (U × U) := P.arcList.toFinset

/-- Membership characterization for `DirectedTreePath.arcFinset`. -/
@[simp]
theorem mem_arcFinset_iff [DecidableEq U] (P : DirectedTreePath T) {a : U × U} :
    a ∈ P.arcFinset ↔ a ∈ P.arcSet := List.mem_toFinset

/-- Coercing `P.arcFinset` to `Set (U × U)` recovers `P.arcSet`. -/
@[simp, norm_cast]
theorem coe_arcFinset [DecidableEq U] (P : DirectedTreePath T) :
    (P.arcFinset : Set (U × U)) = P.arcSet := by ext a; simp

private lemma rel_of_isChain_of_mem_zip_tail {R : U → U → Prop} :
    ∀ {l : List U}, l.IsChain R → ∀ {a : U × U}, a ∈ l.zip l.tail → R a.1 a.2
  | [], _, _, ha => nomatch ha
  | [_], _, _, ha => nomatch ha
  | x :: y :: rest, hch, a, ha => by
    rw [List.isChain_cons_cons] at hch
    exact (List.mem_cons.mp ha).elim (fun h ↦ h ▸ hch.1) (rel_of_isChain_of_mem_zip_tail hch.2)

/-- Every arc in `P.arcSet` is a directed arc of `T`. -/
theorem adj_of_mem_arcSet (P : DirectedTreePath T) {a : U × U} (ha : a ∈ P.arcSet) :
    T.Adj a.1 a.2 := rel_of_isChain_of_mem_zip_tail P.isChain ha

/-- The arc set of any `T`-directed path is a subset of `T.arcSet`. -/
theorem arcSet_subset_digraph_arcSet (P : DirectedTreePath T) : P.arcSet ⊆ T.arcSet :=
  fun _ ha ↦ P.adj_of_mem_arcSet ha

/-- The tail of any arc in `P.arcSet` belongs to `P.vertexSet`. -/
theorem fst_mem_vertexSet_of_mem_arcSet (P : DirectedTreePath T) {a : U × U}
    (ha : a ∈ P.arcSet) : a.1 ∈ P.vertexSet := (List.of_mem_zip ha).1

/-- The head of any arc in `P.arcSet` belongs to `P.vertexSet`. -/
theorem snd_mem_vertexSet_of_mem_arcSet (P : DirectedTreePath T) {a : U × U}
    (ha : a ∈ P.arcSet) : a.2 ∈ P.vertexSet := List.mem_of_mem_tail (List.of_mem_zip ha).2

private lemma zip_tail_out_unique :
    ∀ {l : List U}, l.Nodup → ∀ {a₁ a₂ : U × U},
      a₁ ∈ l.zip l.tail → a₂ ∈ l.zip l.tail → a₁.1 = a₂.1 → a₁ = a₂
  | [], _, _, _, h₁, _, _ => nomatch h₁
  | [_], _, _, _, h₁, _, _ => nomatch h₁
  | x :: y :: rest, hnd, a₁, a₂, h₁, h₂, hfst => by
    obtain ⟨hx_notMem, hnd_rest⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with rfl | h₂'
    · rfl
    · dsimp only at hfst; exact (hx_notMem (hfst.symm ▸ (List.of_mem_zip h₂').1)).elim
    · dsimp only at hfst; exact (hx_notMem (hfst ▸ (List.of_mem_zip h₁').1)).elim
    · exact zip_tail_out_unique hnd_rest h₁' h₂' hfst

private lemma zip_tail_in_unique :
    ∀ {l : List U}, l.Nodup → ∀ {a₁ a₂ : U × U},
      a₁ ∈ l.zip l.tail → a₂ ∈ l.zip l.tail → a₁.2 = a₂.2 → a₁ = a₂
  | [], _, _, _, h₁, _, _ => nomatch h₁
  | [_], _, _, _, h₁, _, _ => nomatch h₁
  | x :: y :: rest, hnd, a₁, a₂, h₁, h₂, hsnd => by
    obtain ⟨_, hnd_tail⟩ := List.nodup_cons.mp hnd
    obtain ⟨hy_notMem, _⟩ := List.nodup_cons.mp hnd_tail
    rcases List.mem_cons.mp h₁ with rfl | h₁' <;> rcases List.mem_cons.mp h₂ with rfl | h₂'
    · rfl
    · dsimp only at hsnd; exact (hy_notMem (hsnd.symm ▸ (List.of_mem_zip h₂').2)).elim
    · dsimp only at hsnd; exact (hy_notMem (hsnd ▸ (List.of_mem_zip h₁').2)).elim
    · exact zip_tail_in_unique hnd_tail h₁' h₂' hsnd

/-- At most one arc of a directed path `P` leaves any vertex (`out_arc_unique`). -/
theorem out_arc_unique (P : DirectedTreePath T) {a₁ a₂ : U × U}
    (ha₁ : a₁ ∈ P.arcSet) (ha₂ : a₂ ∈ P.arcSet) (hfst : a₁.1 = a₂.1) : a₁ = a₂ :=
  zip_tail_out_unique P.nodup ha₁ ha₂ hfst

/-- At most one arc of a directed path `P` enters any vertex (`in_arc_unique`). -/
theorem in_arc_unique (P : DirectedTreePath T) {a₁ a₂ : U × U}
    (ha₁ : a₁ ∈ P.arcSet) (ha₂ : a₂ ∈ P.arcSet) (hsnd : a₁.2 = a₂.2) : a₁ = a₂ :=
  zip_tail_in_unique P.nodup ha₁ ha₂ hsnd

private lemma adj_toSimpleGraphInclusive_of_adj (hloop : T.IsLoopless) {u v : U}
    (huv : T.Adj u v) : T.toSimpleGraphInclusive.Adj u v :=
  ⟨hloop.ne_of_adj huv, .inl huv⟩

private lemma exists_walk_from_head_of_isChain (hloop : T.IsLoopless) :
    ∀ {x : U} {rest : List U}, (x :: rest).IsChain T.Adj →
      ∀ {u : U}, u ∈ x :: rest →
        ∃ w : T.toSimpleGraphInclusive.Walk x u,
          (∀ z ∈ w.support, z ∈ x :: rest) ∧
            ∀ e ∈ w.edges, ∃ a ∈ (x :: rest).zip rest, s(a.1, a.2) = e
  | x, [], _, u, hu => by
    rcases List.mem_singleton.mp hu with rfl
    exact ⟨.nil, fun z hz ↦ hz, fun _ he ↦ nomatch he⟩
  | x, y :: rest, hch, u, hu => by
    rw [List.isChain_cons_cons] at hch
    rcases List.mem_cons.mp hu with rfl | hu'
    · refine ⟨.nil, fun z hz ↦ ?_, fun _ he ↦ nomatch he⟩
      rcases List.mem_singleton.mp hz with rfl
      exact List.mem_cons_self
    · obtain ⟨w, hsupp, hedges⟩ := exists_walk_from_head_of_isChain hloop hch.2 hu'
      refine ⟨.cons (adj_toSimpleGraphInclusive_of_adj hloop hch.1) w, ?_, ?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with rfl | hz'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem x (hsupp z hz')
      · intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · exact ⟨(x, y), List.mem_cons_self, rfl⟩
        · obtain ⟨a, ha, rfl⟩ := hedges e he'
          exact ⟨a, List.mem_cons_of_mem (x, y) ha, rfl⟩

/-- Between any two vertices `u, v ∈ P.vertexSet` of a directed path `P` in a loopless digraph `T`,
there is an undirected walk in `T.toSimpleGraphInclusive` supported in `P.vertexSet` all of whose
edges arise from directed arcs in `P.arcSet`. -/
theorem exists_walk_support_and_edges_in_path (P : DirectedTreePath T) (hloop : T.IsLoopless)
    {u v : U} (hu : u ∈ P.vertexSet) (hv : v ∈ P.vertexSet) :
    ∃ w : T.toSimpleGraphInclusive.Walk u v,
      (∀ z ∈ w.support, z ∈ P.vertexSet) ∧
        ∀ e ∈ w.edges, ∃ a ∈ P.arcSet, s(a.1, a.2) = e := by
  rcases hverts : P.verts with _ | ⟨x, rest⟩
  · exact (P.verts_ne_nil hverts).elim
  · have hch : (x :: rest).IsChain T.Adj := hverts ▸ P.isChain
    have hu' : u ∈ x :: rest := hverts ▸ hu
    have hv' : v ∈ x :: rest := hverts ▸ hv
    obtain ⟨wu, hsu, heu⟩ := exists_walk_from_head_of_isChain hloop hch hu'
    obtain ⟨wv, hsv, hev⟩ := exists_walk_from_head_of_isChain hloop hch hv'
    refine ⟨wu.reverse.append wv, fun z hz ↦ ?_, fun e he ↦ ?_⟩
    · rw [mem_vertexSet_iff, hverts]
      rcases (Walk.mem_support_append_iff _ _).mp hz with hzu | hzv
      · rw [Walk.support_reverse, List.mem_reverse] at hzu
        exact hsu z hzu
      · exact hsv z hzv
    · simp only [mem_arcSet_iff, arcList, hverts, List.tail_cons]
      rw [Walk.edges_append, Walk.edges_reverse, List.mem_append, List.mem_reverse] at he
      exact he.elim (heu e) (hev e)

/-- In a loopless digraph `T`, the vertex set `P.vertexSet` of any directed path `P` induces a
preconnected subgraph of `T.toSimpleGraphInclusive`. -/
theorem preconnected_induce_vertexSet (P : DirectedTreePath T) (hloop : T.IsLoopless) :
    (T.toSimpleGraphInclusive.induce P.vertexSet).Preconnected := by
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  obtain ⟨w, hsupp, _⟩ := P.exists_walk_support_and_edges_in_path hloop hu hv
  exact ⟨w.induce P.vertexSet hsupp⟩

/-- In an oriented tree `T`, every vertex on the unique undirected tree path between
`u ∈ P.vertexSet` and `v ∈ P.vertexSet` lies in `P.vertexSet`. -/
theorem uniquePath_support_subset_vertexSet (P : DirectedTreePath T) (hT : T.IsOrientedTree)
    {u v : U} (hu : u ∈ P.vertexSet) (hv : v ∈ P.vertexSet) :
    ∀ w ∈ (hT.2.uniquePath u v).support, w ∈ P.vertexSet := by
  classical
  obtain ⟨w, hsupp, _⟩ := P.exists_walk_support_and_edges_in_path hT.1.isLoopless hu hv
  have heq : (w.toPath : T.toSimpleGraphInclusive.Walk u v) = hT.2.uniquePath u v :=
    hT.2.uniquePath_eq_of_isPath w.toPath.2
  intro z hz
  exact hsupp z (w.support_toPath_subset_support (heq ▸ hz))

/-- In an oriented tree `T`, every edge on the unique undirected tree path between
`u ∈ P.vertexSet` and `v ∈ P.vertexSet` comes from a directed arc in `P.arcSet`. -/
theorem exists_mem_arcSet_of_mem_uniquePath_edges (P : DirectedTreePath T) (hT : T.IsOrientedTree)
    {u v : U} (hu : u ∈ P.vertexSet) (hv : v ∈ P.vertexSet) :
    ∀ e ∈ (hT.2.uniquePath u v).edges, ∃ a ∈ P.arcSet, s(a.1, a.2) = e := by
  classical
  obtain ⟨w, _, hedges⟩ := P.exists_walk_support_and_edges_in_path hT.1.isLoopless hu hv
  have heq : (w.toPath : T.toSimpleGraphInclusive.Walk u v) = hT.2.uniquePath u v :=
    hT.2.uniquePath_eq_of_isPath w.toPath.2
  intro e he
  exact hedges e (w.edges_toPath_subset_edges (heq ▸ he))

end DirectedTreePath

/-- The path-arc intersection graph on `V` induced by a family `P : V → DirectedTreePath T` of
directed paths in a digraph `T`: distinct vertices `u ≠ w` are adjacent if and only if the arc sets
`(P u).arcSet` and `(P w).arcSet` have nonempty intersection. -/
def arcIntersectionGraph {U V : Type*} (T : Digraph U) (P : V → DirectedTreePath T) :
    SimpleGraph V where
  Adj u w := u ≠ w ∧ ((P u).arcSet ∩ (P w).arcSet).Nonempty
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Set.inter_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Adjacency characterization for `arcIntersectionGraph T P`. -/
@[simp]
theorem arcIntersectionGraph_adj {U V : Type*} (T : Digraph U) (P : V → DirectedTreePath T)
    (u w : V) :
    (arcIntersectionGraph T P).Adj u w ↔ u ≠ w ∧ ((P u).arcSet ∩ (P w).arcSet).Nonempty :=
  Iff.rfl

/-- `G` is the directed-edge (DE) graph represented by an oriented tree `T` and path assignment
`P : V → DirectedTreePath T`. -/
def IsDEGraphOf {U V : Type*} (G : SimpleGraph V) (T : Digraph U)
    (P : V → DirectedTreePath T) : Prop :=
  T.IsOrientedTree ∧ G = arcIntersectionGraph T P

/-- A simple undirected graph `G` is a *directed-edge graph* (*DE graph*) if there exist a finite
oriented tree `T` and a family `P : V → DirectedTreePath T` of `T`-directed paths such that
`G = arcIntersectionGraph T P`. -/
def IsDEGraph.{u} {V : Type u} (G : SimpleGraph V) : Prop :=
  ∃ (U : Type u) (_ : Fintype U) (T : Digraph U),
    T.IsOrientedTree ∧ ∃ P : V → DirectedTreePath T, G = arcIntersectionGraph T P

/-- Any representation `IsDEGraphOf G T P` on a finite tree vertex type `[Finite U]` witnesses
`IsDEGraph G`. -/
theorem IsDEGraphOf.isDEGraph.{u} {U V : Type u} [Finite U] {G : SimpleGraph V} {T : Digraph U}
    {P : V → DirectedTreePath T} (h : IsDEGraphOf G T P) : IsDEGraph G :=
  ⟨U, Fintype.ofFinite U, T, h.1, P, h.2⟩

/-! ### Section 2: Super-Orientations of Simple Undirected Graphs -/

/-- A digraph `D` is a *super-orientation* of a simple undirected graph `G` if `D` is loopless and
its inclusive underlying simple graph equals `G` (every edge `{u, v}` of `G` is replaced by at
least one of the directed arcs `(u, v)` and `(v, u)`). -/
def IsSuperOrientation {V : Type*} (D : Digraph V) (G : SimpleGraph V) : Prop :=
  D.IsLoopless ∧ D.toSimpleGraphInclusive = G

/-- Pointwise adjacency characterization of `IsSuperOrientation D G`: `D` is loopless and
`G.Adj u v ↔ D.Adj u v ∨ D.Adj v u` for all `u, v : V`. -/
theorem isSuperOrientation_iff {V : Type*} {D : Digraph V} {G : SimpleGraph V} :
    IsSuperOrientation D G ↔
      D.IsLoopless ∧ ∀ u v : V, G.Adj u v ↔ (D.Adj u v ∨ D.Adj v u) := by
  refine and_congr_right fun hloop ↦ ⟨fun h u v ↦ ?_, fun h ↦ ?_⟩
  · rw [← h]
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
    exact ⟨fun hadj ↦ hadj.2,
      fun hor ↦ ⟨hor.elim hloop.ne_of_adj fun hvu ↦ (hloop.ne_of_adj hvu).symm, hor⟩⟩
  · ext u v
    simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, h u v]
    exact ⟨fun hadj ↦ hadj.2,
      fun hor ↦ ⟨hor.elim hloop.ne_of_adj fun hvu ↦ (hloop.ne_of_adj hvu).symm, hor⟩⟩

/-- In a super-orientation `D` of `G`, every undirected edge of `G` is present in `D` in at least
one direction. -/
theorem IsSuperOrientation.adj_or_adj_of_adj {V : Type*} {D : Digraph V} {G : SimpleGraph V}
    (hD : IsSuperOrientation D G) {u v : V} (huv : G.Adj u v) : D.Adj u v ∨ D.Adj v u :=
  (isSuperOrientation_iff.mp hD).2 u v |>.mp huv

/-- In a super-orientation `D` of `G`, every directed arc of `D` lies over an edge of `G`. -/
theorem IsSuperOrientation.adj_of_adj {V : Type*} {D : Digraph V} {G : SimpleGraph V}
    (hD : IsSuperOrientation D G) {u v : V} (huv : D.Adj u v) : G.Adj u v :=
  (isSuperOrientation_iff.mp hD).2 u v |>.mpr (.inl huv)

/-- Every orientation `D` of a simple graph `G` is a super-orientation of `G`. -/
theorem IsSuperOrientation.of_isOrientationOf {V : Type*} {D : Digraph V} {G : SimpleGraph V}
    (h : D.IsOrientationOf G) : IsSuperOrientation D G :=
  ⟨h.isLoopless, h.toSimpleGraphInclusive_eq⟩

/-- The bidirected digraph `G.toDigraph` of any simple graph `G` is a super-orientation of `G`. -/
theorem isSuperOrientation_toDigraph {V : Type*} (G : SimpleGraph V) :
    IsSuperOrientation G.toDigraph G :=
  ⟨G.isLoopless_toDigraph, G.toSimpleGraphInclusive_toDigraph⟩

/-- Inducing on any vertex subset `S : Set V` preserves `IsSuperOrientation`. -/
theorem IsSuperOrientation.induce {V : Type*} {D : Digraph V} {G : SimpleGraph V}
    (hD : IsSuperOrientation D G) (S : Set V) :
    IsSuperOrientation (D.induce S) (G.induce S) := by
  rw [isSuperOrientation_iff]
  refine ⟨hD.1.induce S, fun u v ↦ ?_⟩
  simp only [SimpleGraph.induce_adj, Digraph.induce_adj, (isSuperOrientation_iff.mp hD).2 u.1 v.1]

/-! ### Section 3: Clique-Acyclic Super-Orientations and Sink / Maximal-Clique Characterizations -/

/-- The unidirectional subdigraph `D' = D \ D.reverse` of `D`, retaining only those arcs `(u, v)`
for which the reverse arc `(v, u)` is not present in `D`. -/
def strictSubdigraph {V : Type*} (D : Digraph V) : Digraph V := D \ D.reverse

/-- Adjacency characterization for `strictSubdigraph D`. -/
@[simp]
theorem strictSubdigraph_adj {V : Type*} (D : Digraph V) (u v : V) :
    (strictSubdigraph D).Adj u v ↔ D.Adj u v ∧ ¬ D.Adj v u := Iff.rfl

/-- `strictSubdigraph D` is always a spanning subdigraph of `D`. -/
theorem strictSubdigraph_le {V : Type*} (D : Digraph V) : strictSubdigraph D ≤ D := sdiff_le

/-- `strictSubdigraph D` is always an oriented (asymmetric) digraph. -/
theorem isOriented_strictSubdigraph {V : Type*} (D : Digraph V) :
    (strictSubdigraph D).IsOriented := fun _ _ h₁ h₂ ↦ h₁.2 h₂.1

/-- `strictSubdigraph D` is always loopless. -/
theorem isLoopless_strictSubdigraph {V : Type*} (D : Digraph V) :
    (strictSubdigraph D).IsLoopless := (isOriented_strictSubdigraph D).isLoopless

/-- When `D` is already an oriented (asymmetric) digraph, `strictSubdigraph D = D`. -/
@[simp]
theorem IsOriented.strictSubdigraph_eq {V : Type*} {D : Digraph V} (hD : D.IsOriented) :
    strictSubdigraph D = D := by
  ext u v; simp only [strictSubdigraph_adj, and_iff_left_iff_imp]; exact fun h ↦ hD.not_adj_symm h

/-- A super-orientation `D` of a simple undirected graph `G` is *clique-acyclic* if no clique `Q`
of `G` contains a directed cycle in `D` consisting of unidirectional arcs (equivalently,
`((strictSubdigraph D).induce Q).IsAcyclic` holds for every clique `Q` of `G`). -/
def IsCliqueAcyclicSuperOrientation {V : Type*} (D : Digraph V) (G : SimpleGraph V) : Prop :=
  IsSuperOrientation D G ∧ ∀ Q : Set V, G.IsClique Q → ((strictSubdigraph D).induce Q).IsAcyclic

/-- For a digraph `D` and vertex subset `U ⊆ V`, a vertex `s` is a *`U`-sink in `D`* if `s ∈ U`
and `(u, s)` is an arc of `D` for every `u ∈ U \ {s}`. -/
def IsSinkIn {V : Type*} (D : Digraph V) (U : Set V) (s : V) : Prop :=
  s ∈ U ∧ ∀ u ∈ U, u ≠ s → D.Adj u s

/-- Unfolding characterization of `IsSinkIn D U s`. -/
@[simp]
theorem isSinkIn_iff {V : Type*} {D : Digraph V} {U : Set V} {s : V} :
    IsSinkIn D U s ↔ s ∈ U ∧ ∀ u ∈ U, u ≠ s → D.Adj u s := Iff.rfl

/-- For a super-orientation `D` of `G` and any clique `Q` of `G`, a vertex `s : Q` is a `Q`-sink in
`D` if and only if `s` is a sink of the induced unidirectional subdigraph
`(strictSubdigraph D).induce Q`. -/
theorem isSinkIn_iff_isSink_strictSubdigraph_induce {V : Type*} {G : SimpleGraph V} {D : Digraph V}
    (hD : IsSuperOrientation D G) {Q : Set V} (hQ : G.IsClique Q) (s : Q) :
    IsSinkIn D Q s.1 ↔ ((strictSubdigraph D).induce Q).IsSink s := by
  simp only [IsSinkIn, s.2, true_and, Digraph.isSink_iff, Digraph.induce_adj, strictSubdigraph_adj,
    not_and, Classical.not_not]
  refine ⟨fun hs w hsw ↦ hs w.1 w.2 (hD.1.ne_of_adj hsw).symm, fun hs u hu hus ↦ ?_⟩
  exact (hD.adj_or_adj_of_adj (hQ hu s.2 hus)).elim id (hs ⟨u, hu⟩)

/-- Any super-orientation `D` of `G` in which every nonempty clique `Q` of `G` has a `Q`-sink in `D`
is clique-acyclic (holds on arbitrary vertex types without finiteness assumptions). -/
theorem isCliqueAcyclicSuperOrientation_of_forall_clique_exists_sink {V : Type*}
    {G : SimpleGraph V} {D : Digraph V} (hD : IsSuperOrientation D G)
    (hsink : ∀ Q : Set V, G.IsClique Q → Q.Nonempty → ∃ s : V, IsSinkIn D Q s) :
    IsCliqueAcyclicSuperOrientation D G := by
  refine ⟨hD, fun Q hQ v₀ hv₀ ↦ ?_⟩
  let H : Digraph Q := (strictSubdigraph D).induce Q
  let Q' : Set V := {u : V | ∃ h : u ∈ Q, TransGen H.Adj ⟨u, h⟩ ⟨u, h⟩}
  have hQ'cl : G.IsClique Q' := hQ.subset (fun _ hx ↦ hx.1)
  have hQ'ne : Q'.Nonempty := ⟨v₀.1, v₀.2, hv₀⟩
  obtain ⟨s, ⟨hsQ, hss⟩, hs_sink⟩ := hsink Q' hQ'cl hQ'ne
  obtain ⟨y, hsy, hys⟩ := TransGen.head'_iff.mp hss
  have hyQ' : y.1 ∈ Q' := ⟨y.2, TransGen.tail' hys hsy⟩
  have hsy' : D.Adj s y.1 ∧ ¬ D.Adj y.1 s := Digraph.induce_adj.mp hsy
  exact hsy'.2 (hs_sink y.1 hyQ' (hD.1.ne_of_adj hsy'.1).symm)

/-- **Characterization of clique-acyclic super-orientations via clique sinks**:
for a super-orientation `D` of a finite simple graph `G`, `D` is clique-acyclic if and only if
every nonempty clique `Q` of `G` has a `Q`-sink in `D`. -/
theorem isCliqueAcyclicSuperOrientation_iff_forall_clique_exists_sink {V : Type*} [Finite V]
    {G : SimpleGraph V} {D : Digraph V} (hD : IsSuperOrientation D G) :
    IsCliqueAcyclicSuperOrientation D G ↔
      ∀ Q : Set V, G.IsClique Q → Q.Nonempty → ∃ s : V, IsSinkIn D Q s := by
  refine ⟨fun h Q hQ hne ↦ ?_, isCliqueAcyclicSuperOrientation_of_forall_clique_exists_sink hD⟩
  have : Nonempty Q := hne.to_subtype
  obtain ⟨s, hs⟩ := (h.2 Q hQ).exists_isSink
  exact ⟨s.1, (isSinkIn_iff_isSink_strictSubdigraph_induce hD hQ s).mpr hs⟩

private lemma exists_maximal_isClique_superset {V : Type*} {G : SimpleGraph V} {Q₀ : Set V}
    (hQ₀ : G.IsClique Q₀) : ∃ Q : Set V, Q₀ ⊆ Q ∧ Maximal G.IsClique Q := by
  refine zorn_subset_nonempty {Q : Set V | G.IsClique Q} (fun c hcS hch ⟨_, _⟩ ↦ ?_) Q₀ hQ₀
  refine ⟨⋃₀ c, fun x ⟨A, hA, hxA⟩ y ⟨B, hB, hyB⟩ hne ↦ ?_,
    fun A hA ↦ Set.subset_sUnion_of_mem hA⟩
  exact (hch.total hA hB).elim (fun hAB ↦ hcS hB (hAB hxA) hyB hne)
    (fun hBA ↦ hcS hA hxA (hBA hyB) hne)

/-- **Maximal-clique characterization of clique-acyclic super-orientations**:
a super-orientation `D` of `G` is clique-acyclic if and only if `(strictSubdigraph D).induce Q` is
acyclic for every inclusion-maximal clique `Q` of `G`. -/
theorem isCliqueAcyclicSuperOrientation_iff_forall_maximal_clique {V : Type*}
    {G : SimpleGraph V} {D : Digraph V} (hD : IsSuperOrientation D G) :
    IsCliqueAcyclicSuperOrientation D G ↔
      ∀ Q : Set V, Maximal G.IsClique Q → ((strictSubdigraph D).induce Q).IsAcyclic := by
  refine ⟨fun h Q hQ ↦ h.2 Q hQ.prop, fun hmax ↦ ⟨hD, fun Q₀ hQ₀ ↦ ?_⟩⟩
  obtain ⟨Q, hsub, hQmax⟩ := exists_maximal_isClique_superset hQ₀
  let φ : ((strictSubdigraph D).induce Q₀).Hom ((strictSubdigraph D).induce Q) :=
    ⟨fun x ↦ ⟨x.1, hsub x.2⟩, fun {a b} h ↦ by rw [Digraph.induce_adj] at h ⊢; exact h⟩
  exact φ.isAcyclic_of_codomain (hmax Q hQmax)

/-! ### Section 4: Directed-Arc Helly Property of Oriented Trees and Undirected Counterexample -/

private lemma eq_of_isOriented_of_sym2_eq {U : Type*} {T : Digraph U} (hT : T.IsOriented)
    {a b : U × U} (ha : T.Adj a.1 a.2) (hb : T.Adj b.1 b.2) (hs : s(a.1, a.2) = s(b.1, b.2)) :
    a = b :=
  (Sym2.eq_iff.mp hs).elim (fun ⟨h1, h2⟩ ↦ Prod.ext h1 h2)
    (fun ⟨h1, h2⟩ ↦ (hT ha (h1 ▸ h2 ▸ hb)).elim)

private lemma exists_first_edge_of_walk_of_ne {U : Type*} {G : SimpleGraph U} {x y : U}
    (p : G.Walk x y) (hxy : x ≠ y) : ∃ z : U, s(x, z) ∈ p.edges := by
  cases p with
  | nil => exact (hxy rfl).elim
  | @cons _ z _ _ _ => exact ⟨z, List.mem_cons_self⟩

private lemma mem_incident_inter_of_shared_arc {U : Type*} {T : Digraph U} (hT : T.IsOrientedTree)
    {P Q : DirectedTreePath T} {x : U} (hxP : x ∈ P.vertexSet) (hxQ : x ∈ Q.vertexSet)
    {a : U × U} (haP : a ∈ P.arcSet) (haQ : a ∈ Q.arcSet) :
    ∃ c : U × U, (c ∈ P.arcSet ∧ (c.1 = x ∨ c.2 = x)) ∧
      (c ∈ Q.arcSet ∧ (c.1 = x ∨ c.2 = x)) := by
  classical
  have hne_a : a.1 ≠ a.2 := hT.1.isLoopless.ne_of_adj (P.adj_of_mem_arcSet haP)
  let y : U := if a.1 = x then a.2 else a.1
  have hxy : x ≠ y := by dsimp only [y]; split_ifs with h1; exacts [h1 ▸ hne_a, Ne.symm h1]
  have hyP : y ∈ P.vertexSet := by
    dsimp only [y]; split_ifs
    exacts [P.snd_mem_vertexSet_of_mem_arcSet haP, P.fst_mem_vertexSet_of_mem_arcSet haP]
  have hyQ : y ∈ Q.vertexSet := by
    dsimp only [y]; split_ifs
    exacts [Q.snd_mem_vertexSet_of_mem_arcSet haQ, Q.fst_mem_vertexSet_of_mem_arcSet haQ]
  obtain ⟨z, hz⟩ := exists_first_edge_of_walk_of_ne (hT.2.uniquePath x y) hxy
  obtain ⟨cP, hcP, hsP⟩ := P.exists_mem_arcSet_of_mem_uniquePath_edges hT hxP hyP (s(x, z)) hz
  obtain ⟨cQ, hcQ, hsQ⟩ := Q.exists_mem_arcSet_of_mem_uniquePath_edges hT hxQ hyQ (s(x, z)) hz
  have hce : cP = cQ := eq_of_isOriented_of_sym2_eq hT.1
    (P.adj_of_mem_arcSet hcP) (Q.adj_of_mem_arcSet hcQ) (hsP.trans hsQ.symm)
  have hcx : cP.1 = x ∨ cP.2 = x :=
    (Sym2.eq_iff.mp hsP).imp (fun h ↦ h.1) (fun h ↦ h.2)
  exact ⟨cP, ⟨hcP, hcx⟩, ⟨hce ▸ hcQ, hcx⟩⟩

/-- **Monma–Wei Directed-Arc Helly Property of Oriented Trees**:
let `T` be an oriented tree and let `S` be a finite nonempty index set of non-empty `T`-directed
paths `P : ι → DirectedTreePath T`. If every two paths in `S` share a directed arc, then there
exists a directed arc shared by all paths in `S`. -/
theorem directed_arc_helly {U ι : Type*} {T : Digraph U} (hT : T.IsOrientedTree)
    {S : Finset ι} (hS : S.Nonempty) (P : ι → DirectedTreePath T)
    (hne : ∀ i ∈ S, (P i).arcSet.Nonempty)
    (hinter : ∀ i ∈ S, ∀ j ∈ S, ((P i).arcSet ∩ (P j).arcSet).Nonempty) :
    (⋂ i ∈ S, (P i).arcSet).Nonempty := by
  classical
  -- Step 1: Helly's subtree theorem on the underlying undirected tree `T.toSimpleGraphInclusive`
  -- yields a common node `x ∈ ⋂ i ∈ S, (P i).vertexSet`.
  have hv_conn : ∀ i ∈ S, (T.toSimpleGraphInclusive.induce (P i).vertexSet).Preconnected :=
    fun i _ ↦ (P i).preconnected_induce_vertexSet hT.1.isLoopless
  have hv_inter : ∀ i ∈ S, ∀ j ∈ S, ((P i).vertexSet ∩ (P j).vertexSet).Nonempty := by
    intro i hi j hj
    obtain ⟨a, ha_i, ha_j⟩ := hinter i hi j hj
    exact ⟨a.1, (P i).fst_mem_vertexSet_of_mem_arcSet ha_i,
      (P j).fst_mem_vertexSet_of_mem_arcSet ha_j⟩
  obtain ⟨x, hx_mem⟩ := hT.2.helly_induce_preconnected hv_conn hv_inter
  have hx : ∀ i ∈ S, x ∈ (P i).vertexSet := fun i hi ↦ Set.mem_iInter₂.mp hx_mem i hi
  -- Step 2 & 3: For each `i ∈ S`, let `I i` be the arcs of `P i` incident to `x`.
  -- Since `P i` is non-empty and contains `x`, `I i` is non-empty, and any two `I i, I j` meet.
  let I : ι → Set (U × U) := fun i ↦ {a ∈ (P i).arcSet | a.1 = x ∨ a.2 = x}
  have hI_nonempty : ∀ i ∈ S, (I i).Nonempty := by
    intro i hi
    obtain ⟨a, ha⟩ := hne i hi
    obtain ⟨c, hc, -⟩ := mem_incident_inter_of_shared_arc hT (hx i hi) (hx i hi) ha ha
    exact ⟨c, hc⟩
  have hI_inter : ∀ i ∈ S, ∀ j ∈ S, (I i ∩ I j).Nonempty := by
    intro i hi j hj
    obtain ⟨a, ha_i, ha_j⟩ := hinter i hi j hj
    exact mem_incident_inter_of_shared_arc hT (hx i hi) (hx j hj) ha_i ha_j
  have hI_eq_of_mem : ∀ {i : ι} {a b c : U × U},
      a ∈ I i → b ∈ I i → c ∈ I i → a ≠ b → c = a ∨ c = b := by
    intro i a b c ha hb hc hab
    rcases ha.2 with ha1 | ha2 <;> rcases hb.2 with hb1 | hb2
    · exact (hab ((P i).out_arc_unique ha.1 hb.1 (ha1.trans hb1.symm))).elim
    · exact hc.2.imp (fun hc1 ↦ (P i).out_arc_unique hc.1 ha.1 (hc1.trans ha1.symm))
        (fun hc2 ↦ (P i).in_arc_unique hc.1 hb.1 (hc2.trans hb2.symm))
    · exact (hc.2.imp (fun hc1 ↦ (P i).out_arc_unique hc.1 hb.1 (hc1.trans hb1.symm))
        (fun hc2 ↦ (P i).in_arc_unique hc.1 ha.1 (hc2.trans ha2.symm))).symm
    · exact (hab ((P i).in_arc_unique ha.1 hb.1 (ha2.trans hb2.symm))).elim
  -- Step 4: Bipartite incidence argument on incoming vs. outgoing arcs at `x`.
  obtain ⟨i₀, hi₀⟩ := hS
  obtain ⟨a₀, ha₀⟩ := hI_nonempty i₀ hi₀
  by_cases hall_a₀ : ∀ i ∈ S, a₀ ∈ I i
  · exact ⟨a₀, Set.mem_iInter₂.mpr fun i hi ↦ (hall_a₀ i hi).1⟩
  · push Not at hall_a₀
    obtain ⟨i₁, hi₁, ha₀_not_i₁⟩ := hall_a₀
    obtain ⟨b₀, hb₀_i₀, hb₀_i₁⟩ := hI_inter i₀ hi₀ i₁ hi₁
    have hab₀ : a₀ ≠ b₀ := fun h ↦ ha₀_not_i₁ (h ▸ hb₀_i₁)
    refine ⟨b₀, Set.mem_iInter₂.mpr fun j hj ↦ ?_⟩
    by_contra hb₀_not_j
    obtain ⟨c, hc_i₀, hc_j⟩ := hI_inter i₀ hi₀ j hj
    have ha₀_j : a₀ ∈ I j :=
      (hI_eq_of_mem ha₀ hb₀_i₀ hc_i₀ hab₀).elim (fun h ↦ h ▸ hc_j)
        (fun h ↦ (hb₀_not_j (h ▸ hc_j.1)).elim)
    obtain ⟨d, hd_i₁, hd_j⟩ := hI_inter i₁ hi₁ j hj
    have hda₀ : d ≠ a₀ := fun h ↦ ha₀_not_i₁ (h ▸ hd_i₁)
    have hdb₀ : d ≠ b₀ := fun h ↦ hb₀_not_j (h ▸ hd_j.1)
    rcases ha₀.2 with ha1 | ha2 <;> rcases hb₀_i₀.2 with hb1 | hb2
    · exact hab₀ ((P i₀).out_arc_unique ha₀.1 hb₀_i₀.1 (ha1.trans hb1.symm))
    · exact hd_i₁.2.elim
        (fun hd1 ↦ hda₀ ((P j).out_arc_unique hd_j.1 ha₀_j.1 (hd1.trans ha1.symm)))
        (fun hd2 ↦ hdb₀ ((P i₁).in_arc_unique hd_i₁.1 hb₀_i₁.1 (hd2.trans hb2.symm)))
    · exact hd_i₁.2.elim
        (fun hd1 ↦ hdb₀ ((P i₁).out_arc_unique hd_i₁.1 hb₀_i₁.1 (hd1.trans hb1.symm)))
        (fun hd2 ↦ hda₀ ((P j).in_arc_unique hd_j.1 ha₀_j.1 (hd2.trans ha2.symm)))
    · exact hab₀ ((P i₀).in_arc_unique ha₀.1 hb₀_i₀.1 (ha2.trans hb2.symm))

/-- Explicit existential form of `directed_arc_helly`: every finite nonempty family of pairwise
arc-intersecting directed paths in an oriented tree `T` shares a common tree arc `a ∈ T.arcSet`. -/
theorem directed_arc_helly_exists_arc {U ι : Type*} {T : Digraph U} (hT : T.IsOrientedTree)
    {S : Finset ι} (hS : S.Nonempty) (P : ι → DirectedTreePath T)
    (hne : ∀ i ∈ S, (P i).arcSet.Nonempty)
    (hinter : ∀ i ∈ S, ∀ j ∈ S, ((P i).arcSet ∩ (P j).arcSet).Nonempty) :
    ∃ a ∈ T.arcSet, ∀ i ∈ S, a ∈ (P i).arcSet := by
  obtain ⟨a, ha⟩ := directed_arc_helly hT hS P hne hinter
  obtain ⟨i₀, hi₀⟩ := hS
  exact ⟨a, (P i₀).arcSet_subset_digraph_arcSet (Set.mem_iInter₂.mp ha i₀ hi₀),
    fun i hi ↦ Set.mem_iInter₂.mp ha i hi⟩

/-- **Clique-Arc Corollary for DE Graphs**: in `arcIntersectionGraph T P` over an oriented tree `T`,
every finite nonempty clique `Q : Finset V` of non-empty directed paths contains a tree arc
`a ∈ T.arcSet` common to `(P v).arcSet` for all `v ∈ Q`. -/
theorem exists_common_arc_of_isClique_arcIntersectionGraph {U V : Type*} {T : Digraph U}
    (hT : T.IsOrientedTree) (P : V → DirectedTreePath T) {Q : Finset V} (hQne : Q.Nonempty)
    (hQcl : (arcIntersectionGraph T P).IsClique (Q : Set V))
    (hne : ∀ v ∈ Q, (P v).arcSet.Nonempty) :
    ∃ a ∈ T.arcSet, ∀ v ∈ Q, a ∈ (P v).arcSet := by
  refine directed_arc_helly_exists_arc hT hQne P hne fun u hu w hw ↦ ?_
  by_cases huw : u = w
  · exact huw ▸ (Set.inter_self (P u).arcSet).symm ▸ hne u hu
  · exact (hQcl hu hw huw).2

/-- The indexing of the three leaf-to-leaf paths in `SimpleGraph.starGraph (0 : Fin 4)` connecting
`(1, 2)`, `(2, 3)`, and `(3, 1)`. -/
def starLeafEndpoints : Fin 3 → Fin 4 × Fin 4
  | 0 => (1, 2)
  | 1 => (2, 3)
  | 2 => (3, 1)

/-- The three simple paths connecting the three pairs of leaves `(1, 2)`, `(2, 3)`, `(3, 1)` in the
3-leaf star tree `SimpleGraph.starGraph (0 : Fin 4)`. -/
def starLeafPaths : (i : Fin 3) →
    (SimpleGraph.starGraph (0 : Fin 4)).Path (starLeafEndpoints i).1 (starLeafEndpoints i).2
  | 0 => ⟨Walk.cons (v := (0 : Fin 4)) (by decide) (Walk.cons (by decide) .nil),
      Walk.IsPath.mk' (by decide)⟩
  | 1 => ⟨Walk.cons (v := (0 : Fin 4)) (by decide) (Walk.cons (by decide) .nil),
      Walk.IsPath.mk' (by decide)⟩
  | 2 => ⟨Walk.cons (v := (0 : Fin 4)) (by decide) (Walk.cons (by decide) .nil),
      Walk.IsPath.mk' (by decide)⟩

/-- **Failure of the Undirected Edge-Helly Property on Trees**:
on the undirected star tree `SimpleGraph.starGraph (0 : Fin 4)` with center `0` and leaves
`{1, 2, 3}`, the three simple paths `starLeafPaths` connecting the three pairs of leaves are
non-empty and pairwise share an edge, yet no edge is shared by all three paths. -/
theorem undirected_tree_edge_helly_counterexample :
    (SimpleGraph.starGraph (0 : Fin 4)).IsTree ∧
      (∀ i : Fin 3, (starLeafPaths i).1.edges ≠ []) ∧
      (∀ i j : Fin 3, ∃ e : Sym2 (Fin 4),
        e ∈ (starLeafPaths i).1.edges ∧ e ∈ (starLeafPaths j).1.edges) ∧
      ¬ ∃ e : Sym2 (Fin 4), ∀ i : Fin 3, e ∈ (starLeafPaths i).1.edges :=
  ⟨SimpleGraph.isTree_starGraph (0 : Fin 4),
    fun i ↦ by fin_cases i <;> decide,
    fun i j ↦ by fin_cases i <;> fin_cases j <;> decide,
    by decide⟩

end Papers.arxiv_2608_24728
