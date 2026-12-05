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

public import Papers.arxiv_2608_24728.StableMatchingKernel
public import Papers.arxiv_2608_24728.DEGraphs
public import Papers.arxiv_2608_24728.DEGraphKernelAlgorithm
public import Mathlib.LinearAlgebra.Matrix.Defs

/-!
# Network Matrices, Network Hypergraphs, and Polynomial-Time Stable Matching

This module formalizes Section 4 and the main theorem (Section 1) of Chandrasekaran and Kalathur,
*Polynomial-time Stable Matching in Network Hypergraphs* (`arXiv:2608.24728v1`):

1. **Unique tree-path traversal and network matrices**: `treePathTraversalPairs`,
   `IsForwardArcOnTreePath`, `IsBackwardArcOnTreePath`, `networkMatrix`, and `IsNetworkMatrix`.
2. **Network hypergraphs, principal trees, and underlying networks**: `hypergraphIncidenceMatrix`,
   `UnderlyingNetwork`, `DirectUnderlyingNetwork`, and `IsNetworkHypergraph`.
3. **Directed tree-path characterization**: `UnderlyingNetwork.range_arcEquiv`,
   `UnderlyingNetwork.directedPathOfEdge`, `UnderlyingNetwork.exists_directedTreePath`, and
   `UnderlyingNetwork.ofDirectedPaths`.
4. **DE-graph structure of conflict graphs**:
   `UnderlyingNetwork.conflictGraph_eq_arcIntersectionGraph`,
   `UnderlyingNetwork.isDEGraphOf_conflictGraph`, and
   `isDEGraph_conflictGraph_of_isNetworkHypergraph`.
5. **Clique-acyclic super-orientation of conflict preference graphs**:
   `isSuperOrientation_conflictPreferenceGraph` and
   `isCliqueAcyclicSuperOrientation_conflictPreferenceGraph`.
6. **Bipartite star special case and Figure 4 concrete principal tree**:
   `bipartiteStarPrincipalTree`, `fig4PrincipalTree`, `fig2UnderlyingNetwork`,
   `isNetworkHypergraph_fig2Hypergraph`, `isDEGraph_conflictGraph_fig2Hypergraph`, and
   `isCliqueAcyclicSuperOrientation_fig2PreferenceSystem`.
7. **Polynomial-time stable matching in network hypergraphs**:
   `computeNetworkStableMatchingKernel`, `computeNetworkStableMatching`,
   `networkStableMatchingSteps`, `networkStableMatchingSteps_le`,
   `isStableMatching_computeNetworkStableMatching`,
   `exists_polyTime_stableMatching_of_underlyingNetwork`,
   `exists_polyTime_stableMatching_of_isNetworkHypergraph`, and
   `exists_isStableMatching_of_isNetworkHypergraph`.
-/

@[expose] public section

open Hypergraph SimpleGraph

namespace Papers.arxiv_2608_24728

/-! ### 1. Unique Tree-Path Traversal and Network Matrices -/

section NetworkMatrix
variable {U : Type*} {T : Digraph U}

private lemma walk_support_isChain {G : SimpleGraph U} :
    ∀ {u v : U} (p : G.Walk u v), p.support.IsChain G.Adj
  | _, _, .nil => List.isChain_singleton _
  | _, _, .cons h q => by
    have ih := walk_support_isChain q
    cases q <;> exact List.isChain_cons_cons.mpr ⟨h, ih⟩

private lemma rel_of_isChain_of_mem_zip_tail {R : U → U → Prop} :
    ∀ {l : List U}, l.IsChain R → ∀ {a : U × U}, a ∈ l.zip l.tail → R a.1 a.2
  | [], _, _, ha => nomatch ha
  | [_], _, _, ha => nomatch ha
  | _ :: _ :: _, hch, _, ha => by
    rw [List.isChain_cons_cons] at hch
    exact (List.mem_cons.mp ha).elim (fun h ↦ h ▸ hch.1) (rel_of_isChain_of_mem_zip_tail hch.2)

private lemma isChain_of_forall_mem_zip_tail {R : U → U → Prop} :
    ∀ {l : List U}, (∀ a ∈ l.zip l.tail, R a.1 a.2) → l.IsChain R
  | [], _ => List.isChain_nil
  | [_], _ => List.isChain_singleton _
  | x :: y :: _, hall =>
    List.isChain_cons_cons.mpr
      ⟨hall (x, y) List.mem_cons_self,
        isChain_of_forall_mem_zip_tail fun a ha ↦ hall a (List.mem_cons_of_mem _ ha)⟩

private lemma not_mem_and_swap_mem_zip_tail :
    ∀ {l : List U}, l.Nodup → ∀ {a : U × U}, a ∈ l.zip l.tail → a.swap ∉ l.zip l.tail
  | [], _, _, ha, _ => nomatch ha
  | [_], _, _, ha, _ => nomatch ha
  | x :: y :: rest, hnd, a, ha, has => by
    obtain ⟨hx, hnd_rest⟩ := List.nodup_cons.mp hnd
    rcases List.mem_cons.mp ha with h1 | ha' <;> rcases List.mem_cons.mp has with h2 | has'
    · subst h1; exact hx ((Prod.mk.inj h2).1 ▸ List.mem_cons_self)
    · subst h1; exact hx (List.mem_cons_of_mem y (List.of_mem_zip has').2)
    · exact hx (List.mem_cons_of_mem y ((Prod.mk.inj h2).1 ▸ (List.of_mem_zip ha').2))
    · exact not_mem_and_swap_mem_zip_tail hnd_rest ha' has'

private def walkOfIsChain (hloop : T.IsLoopless) :
    ∀ {l : List U} (hne : l ≠ []), l.IsChain T.Adj →
      {w : T.toSimpleGraphInclusive.Walk (l.head hne) (l.getLast hne) // w.support = l}
  | [], hne, _ => (hne rfl).elim
  | [_], _, _ => ⟨.nil, rfl⟩
  | x :: y :: rest, _, hch => by
    rw [List.isChain_cons_cons] at hch
    obtain ⟨w, hw⟩ := walkOfIsChain hloop (List.cons_ne_nil y rest) hch.2
    exact ⟨.cons ⟨hloop.ne_of_adj hch.1, .inl hch.1⟩ w, congrArg (x :: ·) hw⟩

/-- Ordered consecutive vertex pairs `(x, y)` traversed along `hT.2.uniquePath u v`. -/
noncomputable def treePathTraversalPairs (hT : T.IsOrientedTree) (u v : U) : List (U × U) :=
  (hT.2.uniquePath u v).support.zip (hT.2.uniquePath u v).support.tail
/-- A vertex pair `a₀ : U × U` is a *forward arc* on the unique `T`-path from `u` to `v` if `a₀` is
traversed from its first coordinate (tail) to its second coordinate (head). -/
def IsForwardArcOnTreePath (hT : T.IsOrientedTree) (u v : U) (a₀ : U × U) : Prop :=
  a₀ ∈ treePathTraversalPairs hT u v
/-- A vertex pair `a₀ : U × U` is a *backward arc* on the unique `T`-path from `u` to `v` if `a₀`
is traversed from its second coordinate (head) to its first coordinate (tail). -/
def IsBackwardArcOnTreePath (hT : T.IsOrientedTree) (u v : U) (a₀ : U × U) : Prop :=
  a₀.swap ∈ treePathTraversalPairs hT u v
/-- Unfolding characterization of `IsForwardArcOnTreePath`. -/
theorem isForwardArcOnTreePath_iff (hT : T.IsOrientedTree) (u v : U) (a₀ : U × U) :
    IsForwardArcOnTreePath hT u v a₀ ↔ a₀ ∈ treePathTraversalPairs hT u v := Iff.rfl
/-- Unfolding characterization of `IsBackwardArcOnTreePath`. -/
theorem isBackwardArcOnTreePath_iff (hT : T.IsOrientedTree) (u v : U) (a₀ : U × U) :
    IsBackwardArcOnTreePath hT u v a₀ ↔ a₀.swap ∈ treePathTraversalPairs hT u v := Iff.rfl
/-- Every step pair on `treePathTraversalPairs hT u v` is an edge of `T.toSimpleGraphInclusive`. -/
theorem adj_toSimpleGraphInclusive_of_mem_treePathTraversalPairs (hT : T.IsOrientedTree)
    {u v : U} {a₀ : U × U} (ha₀ : a₀ ∈ treePathTraversalPairs hT u v) :
    T.toSimpleGraphInclusive.Adj a₀.1 a₀.2 :=
  rel_of_isChain_of_mem_zip_tail (walk_support_isChain (hT.2.uniquePath u v)) ha₀
/-- Every step pair `(x, y)` on `treePathTraversalPairs hT u v` satisfies `T.Adj x y ∨ T.Adj y x`.
-/
theorem adj_or_adj_swap_of_mem_treePathTraversalPairs (hT : T.IsOrientedTree)
    {u v : U} {a₀ : U × U} (ha₀ : a₀ ∈ treePathTraversalPairs hT u v) :
    T.Adj a₀.1 a₀.2 ∨ T.Adj a₀.2 a₀.1 :=
  (adj_toSimpleGraphInclusive_of_mem_treePathTraversalPairs hT ha₀).2
/-- No pair `a₀ : U × U` is simultaneously forward and backward on `hT.2.uniquePath u v`. -/
theorem not_isForward_and_isBackward_on_treePath (hT : T.IsOrientedTree) (u v : U) (a₀ : U × U)
    (hf : IsForwardArcOnTreePath hT u v a₀) (hb : IsBackwardArcOnTreePath hT u v a₀) : False :=
  not_mem_and_swap_mem_zip_tail (hT.2.uniquePath_isPath u v).support_nodup hf hb
/-- If no arc of `T` is backward on `hT.2.uniquePath u v`, every step pair is an arc of `T`. -/
theorem adj_of_mem_treePathTraversalPairs_of_no_backward (hT : T.IsOrientedTree) {u v : U}
    (hno_back : ∀ a₀ : T.arcSet, ¬ IsBackwardArcOnTreePath hT u v a₀.1)
    {p : U × U} (hp : p ∈ treePathTraversalPairs hT u v) : T.Adj p.1 p.2 :=
  (adj_or_adj_swap_of_mem_treePathTraversalPairs hT hp).elim id fun hrev ↦
    (hno_back ⟨p.swap, hrev⟩ hp).elim
/-- If no arc of `T` is backward on `hT.2.uniquePath u v`, then `(hT.2.uniquePath u v).support` is
a `T`-directed path from `u` to `v`. -/
theorem isDirectedPathFromTo_uniquePath_of_no_backward (hT : T.IsOrientedTree) {u v : U}
    (hno_back : ∀ a₀ : T.arcSet, ¬ IsBackwardArcOnTreePath hT u v a₀.1) :
    T.IsDirectedPathFromTo (hT.2.uniquePath u v).support u v := by
  refine ⟨⟨Walk.support_ne_nil _, (hT.2.uniquePath_isPath u v).support_nodup,
    isChain_of_forall_mem_zip_tail fun p hp ↦
      adj_of_mem_treePathTraversalPairs_of_no_backward hT hno_back hp⟩, ?_, ?_⟩
  · rw [List.head?_eq_some_head (Walk.support_ne_nil _), Walk.head_support]
  · rw [List.getLast?_eq_some_getLast (Walk.support_ne_nil _), Walk.getLast_support]
/-- Any `T`-directed path `l` from `u` to `v` in an oriented tree `T` equals the vertex support of
the unique tree path `hT.2.uniquePath u v`. -/
theorem uniquePath_support_eq_of_isDirectedPathFromTo (hT : T.IsOrientedTree) {l : List U}
    {u v : U} (hl : T.IsDirectedPathFromTo l u v) :
    (hT.2.uniquePath u v).support = l := by
  obtain ⟨w, hw⟩ := walkOfIsChain hT.1.isLoopless hl.1.ne_nil hl.1.isChain
  have hhead : l.head hl.1.ne_nil = u :=
    Option.some.inj ((List.head?_eq_some_head hl.1.ne_nil).symm.trans hl.2.1)
  have hlast : l.getLast hl.1.ne_nil = v :=
    Option.some.inj ((List.getLast?_eq_some_getLast hl.1.ne_nil).symm.trans hl.2.2)
  let w' : T.toSimpleGraphInclusive.Walk u v := w.copy hhead hlast
  have hw'_supp : w'.support = l := by rw [Walk.support_copy, hw]
  rw [← hT.2.uniquePath_eq_of_isPath (Walk.IsPath.mk' (hw'_supp ▸ hl.1.nodup)), hw'_supp]
/-- For a `T`-directed path `P` from `u` to `v`, `treePathTraversalPairs hT u v = P.arcList`. -/
theorem treePathTraversalPairs_eq_arcList_of_isDirectedPathFromTo (hT : T.IsOrientedTree)
    {P : DirectedTreePath T} {u v : U} (hP : T.IsDirectedPathFromTo P.verts u v) :
    treePathTraversalPairs hT u v = P.arcList := by
  change (hT.2.uniquePath u v).support.zip (hT.2.uniquePath u v).support.tail =
    P.verts.zip P.verts.tail
  rw [uniquePath_support_eq_of_isDirectedPathFromTo hT hP]
/-- For a `T`-directed path `P` from `u` to `v`, `a₀` is forward iff `a₀ ∈ P.arcSet`. -/
theorem isForwardArcOnTreePath_iff_mem_arcSet_of_isDirectedPathFromTo (hT : T.IsOrientedTree)
    {P : DirectedTreePath T} {u v : U} (hP : T.IsDirectedPathFromTo P.verts u v) {a₀ : U × U} :
    IsForwardArcOnTreePath hT u v a₀ ↔ a₀ ∈ P.arcSet := by
  rw [isForwardArcOnTreePath_iff,
    treePathTraversalPairs_eq_arcList_of_isDirectedPathFromTo hT hP,
    DirectedTreePath.mem_arcSet_iff]
/-- Along a `T`-directed path `P` from `u` to `v`, no arc `a₀ ∈ T.arcSet` is backward. -/
theorem not_isBackwardArcOnTreePath_of_isDirectedPathFromTo (hT : T.IsOrientedTree)
    {P : DirectedTreePath T} {u v : U} (hP : T.IsDirectedPathFromTo P.verts u v)
    (a₀ : T.arcSet) : ¬ IsBackwardArcOnTreePath hT u v a₀.1 := by
  rw [isBackwardArcOnTreePath_iff,
    treePathTraversalPairs_eq_arcList_of_isDirectedPathFromTo hT hP,
    ← DirectedTreePath.mem_arcSet_iff]
  exact fun hback ↦ hT.1 a₀.2 (P.adj_of_mem_arcSet hback)

/-- The *network matrix* `M ∈ {0, ±1}^{A₀ × A}` corresponding to a digraph `D = (U, A)` and an
oriented tree `T = (U, A₀)`: `M_{a₀, a}` is `1` if `a₀` is forward on the unique `T`-path from
`a.1.1` to `a.1.2`, `-1` if `a₀` is backward on that path, and `0` otherwise. -/
noncomputable def networkMatrix (hT : T.IsOrientedTree) (D : Digraph U) :
    Matrix T.arcSet D.arcSet ℤ :=
  Matrix.of fun a₀ a ↦ by
    classical exact
      if IsForwardArcOnTreePath hT a.1.1 a.1.2 a₀.1 then 1
      else if IsBackwardArcOnTreePath hT a.1.1 a.1.2 a₀.1 then -1
      else 0
/-- `networkMatrix hT D a₀ a = 1` when `a₀` is forward on the `T`-path from `a.1.1` to `a.1.2`. -/
@[simp] theorem networkMatrix_apply_of_isForward (hT : T.IsOrientedTree) (D : Digraph U)
    {a₀ : T.arcSet} {a : D.arcSet} (hf : IsForwardArcOnTreePath hT a.1.1 a.1.2 a₀.1) :
    networkMatrix hT D a₀ a = 1 := by classical simp [networkMatrix, hf]
/-- `networkMatrix hT D a₀ a = -1` when `a₀` is backward on the `T`-path from `a.1.1` to `a.1.2`. -/
@[simp] theorem networkMatrix_apply_of_isBackward (hT : T.IsOrientedTree) (D : Digraph U)
    {a₀ : T.arcSet} {a : D.arcSet} (hb : IsBackwardArcOnTreePath hT a.1.1 a.1.2 a₀.1) :
    networkMatrix hT D a₀ a = -1 := by
  have hnf : ¬ IsForwardArcOnTreePath hT a.1.1 a.1.2 a₀.1 := fun hf ↦
    not_isForward_and_isBackward_on_treePath hT a.1.1 a.1.2 a₀.1 hf hb
  classical simp [networkMatrix, hnf, hb]
/-- `networkMatrix hT D a₀ a = 0` when `a₀` is neither forward nor backward on the `T`-path. -/
@[simp] theorem networkMatrix_apply_of_not_isForward_of_not_isBackward (hT : T.IsOrientedTree)
    (D : Digraph U) {a₀ : T.arcSet} {a : D.arcSet}
    (hnf : ¬ IsForwardArcOnTreePath hT a.1.1 a.1.2 a₀.1)
    (hnb : ¬ IsBackwardArcOnTreePath hT a.1.1 a.1.2 a₀.1) :
    networkMatrix hT D a₀ a = 0 := by classical simp [networkMatrix, hnf, hnb]
/-- Every entry of `networkMatrix hT D` lies in `{-1, 0, 1}`. -/
theorem networkMatrix_apply_mem (hT : T.IsOrientedTree) (D : Digraph U)
    (a₀ : T.arcSet) (a : D.arcSet) :
    networkMatrix hT D a₀ a ∈ ({-1, 0, 1} : Set ℤ) := by
  classical dsimp only [networkMatrix, Matrix.of_apply]; split_ifs <;> simp
/-- When `P` is a `T`-directed path from `a.1.1` to `a.1.2`, column `a` of `networkMatrix hT D` is
the `{0, 1}` incidence vector of `P.arcSet`. -/
theorem networkMatrix_apply_of_isDirectedPathFromTo (hT : T.IsOrientedTree) (D : Digraph U)
    (a₀ : T.arcSet) (a : D.arcSet) {P : DirectedTreePath T}
    (hP : T.IsDirectedPathFromTo P.verts a.1.1 a.1.2) :
    networkMatrix hT D a₀ a =
      @ite ℤ (a₀.1 ∈ P.arcSet) (Classical.propDecidable _) 1 0 := by
  have hnb := not_isBackwardArcOnTreePath_of_isDirectedPathFromTo hT hP a₀
  have hiff := isForwardArcOnTreePath_iff_mem_arcSet_of_isDirectedPathFromTo hT hP (a₀ := a₀.1)
  by_cases hmem : a₀.1 ∈ P.arcSet
  · simp [hmem, networkMatrix_apply_of_isForward hT D (hiff.mpr hmem)]
  · simp [hmem, networkMatrix_apply_of_not_isForward_of_not_isBackward hT D (mt hiff.mp hmem) hnb]
/-- A matrix `M : Matrix R C ℤ` is a *network matrix* if it is a row/column-reindexed network
matrix `(networkMatrix hT D).submatrix eR eC` for some digraph `D` and principal tree `T`. -/
def IsNetworkMatrix.{u} {R C : Type*} (M : Matrix R C ℤ) : Prop :=
  ∃ (U : Type u) (D T : Digraph U) (hT : T.IsOrientedTree)
    (eR : R ≃ T.arcSet) (eC : C ≃ D.arcSet), M = (networkMatrix hT D).submatrix eR eC

end NetworkMatrix

/-! ### 2. Network Hypergraphs, Principal Trees, and Underlying Networks -/

section NetworkHypergraph

/-- The `{0, 1}` node-hyperedge incidence matrix of a hypergraph `H : Hypergraph V`. -/
noncomputable def hypergraphIncidenceMatrix {V : Type*} (H : Hypergraph V) : Matrix V E(H) ℤ :=
  Matrix.of fun v e ↦ by classical exact if v ∈ (e : Set V) then 1 else 0
/-- `hypergraphIncidenceMatrix H v e = 1` when `v ∈ e`. -/
@[simp] theorem hypergraphIncidenceMatrix_apply_of_mem {V : Type*} {H : Hypergraph V}
    {v : V} {e : E(H)} (hv : v ∈ (e : Set V)) :
    hypergraphIncidenceMatrix H v e = 1 := by classical simp [hypergraphIncidenceMatrix, hv]
/-- `hypergraphIncidenceMatrix H v e = 0` when `v ∉ e`. -/
@[simp] theorem hypergraphIncidenceMatrix_apply_of_notMem {V : Type*} {H : Hypergraph V}
    {v : V} {e : E(H)} (hv : v ∉ (e : Set V)) :
    hypergraphIncidenceMatrix H v e = 0 := by classical simp [hypergraphIncidenceMatrix, hv]
/-- `hypergraphIncidenceMatrix H v e = 1` if and only if `v ∈ e`. -/
@[simp] theorem hypergraphIncidenceMatrix_eq_one_iff {V : Type*} {H : Hypergraph V}
    {v : V} {e : E(H)} :
    hypergraphIncidenceMatrix H v e = 1 ↔ v ∈ (e : Set V) := by
  by_cases hv : v ∈ (e : Set V) <;> simp [hv]
/-- No entry of `hypergraphIncidenceMatrix H` equals `-1`. -/
@[simp] theorem hypergraphIncidenceMatrix_ne_neg_one {V : Type*} (H : Hypergraph V)
    (v : V) (e : E(H)) :
    hypergraphIncidenceMatrix H v e ≠ -1 := by
  by_cases hv : v ∈ (e : Set V) <;> simp [hv]

/-- An *underlying network* `(D_H, T_H)` of `H : Hypergraph V` consists of a digraph `D`, a
principal oriented tree `T`, and bijections `arcEquiv : V ≃ T.arcSet` and
`edgeEquiv : E(H) ≃ D.arcSet` identifying `hypergraphIncidenceMatrix H` with `networkMatrix`. -/
structure UnderlyingNetwork {U V : Type*} (H : Hypergraph V) where
  /-- The underlying directed graph `D_H` whose arcs index the hyperedges of `H`. -/
  D : Digraph U
  /-- The principal oriented tree `T_H` whose arcs index the vertices of `H`. -/
  T : Digraph U
  /-- Proof that `T_H` is an oriented tree on `U`. -/
  isOrientedTree : T.IsOrientedTree
  /-- Bijection identifying `V` with the arc set `T.arcSet` of the principal tree. -/
  arcEquiv : V ≃ T.arcSet
  /-- Bijection identifying `E(H)` with the arc set `D.arcSet` of the underlying digraph. -/
  edgeEquiv : E(H) ≃ D.arcSet
  /-- Equality of the incidence matrix of `H` with the reindexed network matrix of `(D_H, T_H)`. -/
  incidence_eq :
    hypergraphIncidenceMatrix H = (networkMatrix isOrientedTree D).submatrix arcEquiv edgeEquiv

/-- Direct specialization of `UnderlyingNetwork` when the vertex type of `H` is `T.arcSet`. -/
structure DirectUnderlyingNetwork {U : Type*} {T : Digraph U} (hT : T.IsOrientedTree)
    (H : Hypergraph T.arcSet) (D : Digraph U) where
  /-- Bijection identifying `E(H)` with the arc set `D.arcSet`. -/
  edgeEquiv : E(H) ≃ D.arcSet
  /-- Equality of the incidence matrix of `H` with the column-reindexed network matrix. -/
  incidence_eq :
    hypergraphIncidenceMatrix H = (networkMatrix hT D).submatrix (Equiv.refl T.arcSet) edgeEquiv
/-- Convert a `DirectUnderlyingNetwork` on `H : Hypergraph T.arcSet` into an `UnderlyingNetwork`. -/
def DirectUnderlyingNetwork.toUnderlyingNetwork {U : Type*} {T : Digraph U}
    {hT : T.IsOrientedTree} {H : Hypergraph T.arcSet} {D : Digraph U}
    (N : DirectUnderlyingNetwork hT H D) : UnderlyingNetwork (U := U) H :=
  ⟨D, T, hT, Equiv.refl T.arcSet, N.edgeEquiv, N.incidence_eq⟩
/-- A hypergraph `H : Hypergraph V` is a *network hypergraph* if it admits an underlying network
`(D_H, T_H)` on a finite tree vertex set `U`. -/
def IsNetworkHypergraph.{u} {V : Type u} (H : Hypergraph V) : Prop :=
  ∃ (U : Type u) (_ : Fintype U), Nonempty (UnderlyingNetwork (U := U) H)
/-- Any `UnderlyingNetwork (U := U) H` on `[Finite U]` witnesses `IsNetworkHypergraph H`. -/
theorem UnderlyingNetwork.isNetworkHypergraph.{u} {U V : Type u} [Finite U] {H : Hypergraph V}
    (N : UnderlyingNetwork (U := U) H) : IsNetworkHypergraph H :=
  ⟨U, Fintype.ofFinite U, ⟨N⟩⟩
/-- The node-hyperedge incidence matrix of any network hypergraph is a network matrix. -/
theorem IsNetworkHypergraph.isNetworkMatrix_hypergraphIncidenceMatrix.{u} {V : Type u}
    {H : Hypergraph V} (hH : IsNetworkHypergraph H) :
    IsNetworkMatrix.{u} (hypergraphIncidenceMatrix H) := by
  obtain ⟨U, _, ⟨N⟩⟩ := hH
  exact ⟨U, N.D, N.T, N.isOrientedTree, N.arcEquiv, N.edgeEquiv, N.incidence_eq⟩

end NetworkHypergraph

/-! ### 3. Proposition 4.3: Directed Tree-Path Characterization of Network Hypergraphs -/

section DirectedPathsInPrincipalTree
variable {U V : Type*} {H : Hypergraph V}

namespace UnderlyingNetwork

/-- In any `N : UnderlyingNetwork H`, the image of `V` under `N.arcEquiv` is `N.T.arcSet`. -/
theorem range_arcEquiv (N : UnderlyingNetwork (U := U) H) :
    Set.range (Subtype.val ∘ N.arcEquiv) = N.T.arcSet := by
  ext a; simp only [Set.mem_range, Function.comp_apply]
  exact ⟨fun ⟨v, hv⟩ ↦ hv ▸ (N.arcEquiv v).2, fun ha ↦ ⟨N.arcEquiv.symm ⟨a, ha⟩, by simp⟩⟩
/-- Entry identity linking `hypergraphIncidenceMatrix H v e` to `networkMatrix`. -/
theorem hypergraphIncidenceMatrix_eq_networkMatrix_apply (N : UnderlyingNetwork (U := U) H)
    (v : V) (e : E(H)) :
    hypergraphIncidenceMatrix H v e =
      networkMatrix N.isOrientedTree N.D (N.arcEquiv v) (N.edgeEquiv e) :=
  congrFun (congrFun N.incidence_eq v) e
/-- For any `e : E(H)`, no arc of `N.T` is backward on the unique `N.T`-path for `N.edgeEquiv e`. -/
theorem not_isBackwardArcOnTreePath_edgeEquiv (N : UnderlyingNetwork (U := U) H)
    (e : E(H)) (a₀ : N.T.arcSet) :
    ¬ IsBackwardArcOnTreePath N.isOrientedTree (N.edgeEquiv e).1.1 (N.edgeEquiv e).1.2 a₀.1 := by
  intro hb
  have hval := N.hypergraphIncidenceMatrix_eq_networkMatrix_apply (N.arcEquiv.symm a₀) e
  rw [Equiv.apply_symm_apply, networkMatrix_apply_of_isBackward N.isOrientedTree N.D hb] at hval
  exact hypergraphIncidenceMatrix_ne_neg_one H (N.arcEquiv.symm a₀) e hval
/-- A vertex `v : V` belongs to `e : E(H)` iff `N.arcEquiv v` is forward on the `N.T`-path between
the endpoints of `N.edgeEquiv e`. -/
theorem mem_edge_iff_isForwardArcOnTreePath (N : UnderlyingNetwork (U := U) H)
    (v : V) (e : E(H)) :
    v ∈ (e : Set V) ↔
      IsForwardArcOnTreePath N.isOrientedTree
        (N.edgeEquiv e).1.1 (N.edgeEquiv e).1.2 (N.arcEquiv v).1 := by
  rw [← hypergraphIncidenceMatrix_eq_one_iff,
    N.hypergraphIncidenceMatrix_eq_networkMatrix_apply v e]
  have hnb := N.not_isBackwardArcOnTreePath_edgeEquiv e (N.arcEquiv v)
  by_cases hf : IsForwardArcOnTreePath N.isOrientedTree
      (N.edgeEquiv e).1.1 (N.edgeEquiv e).1.2 (N.arcEquiv v).1
  · simp [hf]
  · simp [networkMatrix_apply_of_not_isForward_of_not_isBackward N.isOrientedTree N.D hf hnb, hf]
/-- The `N.T`-directed path `P_e` representing a hyperedge `e : E(H)` in the principal tree. -/
noncomputable def directedPathOfEdge (N : UnderlyingNetwork (U := U) H) (e : E(H)) :
    DirectedTreePath N.T where
  verts := (N.isOrientedTree.2.uniquePath (N.edgeEquiv e).1.1 (N.edgeEquiv e).1.2).support
  isDirectedPath :=
    (isDirectedPathFromTo_uniquePath_of_no_backward N.isOrientedTree
      (N.not_isBackwardArcOnTreePath_edgeEquiv e)).1
/-- `N.directedPathOfEdge e` is a `N.T`-directed path between the endpoints of `N.edgeEquiv e`. -/
theorem isDirectedPathFromTo_directedPathOfEdge (N : UnderlyingNetwork (U := U) H) (e : E(H)) :
    N.T.IsDirectedPathFromTo (N.directedPathOfEdge e).verts
      (N.edgeEquiv e).1.1 (N.edgeEquiv e).1.2 :=
  isDirectedPathFromTo_uniquePath_of_no_backward N.isOrientedTree
    (N.not_isBackwardArcOnTreePath_edgeEquiv e)
/-- `(N.arcEquiv v).1 ∈ (N.directedPathOfEdge e).arcSet` holds if and only if `v ∈ e`. -/
theorem mem_directedPathOfEdge_arcSet_iff (N : UnderlyingNetwork (U := U) H)
    {v : V} {e : E(H)} :
    (N.arcEquiv v).1 ∈ (N.directedPathOfEdge e).arcSet ↔ v ∈ (e : Set V) :=
  (N.mem_edge_iff_isForwardArcOnTreePath v e).symm
/-- The arc set of `N.directedPathOfEdge e` is `(Subtype.val ∘ N.arcEquiv) '' (e : Set V)`. -/
@[simp] theorem directedPathOfEdge_arcSet (N : UnderlyingNetwork (U := U) H) (e : E(H)) :
    (N.directedPathOfEdge e).arcSet = (Subtype.val ∘ N.arcEquiv) '' (e : Set V) := by
  ext p; simp only [Set.mem_image, Function.comp_apply]
  refine ⟨fun hp ↦ ?_, fun ⟨v, hve, hvp⟩ ↦ hvp ▸ N.mem_directedPathOfEdge_arcSet_iff.mpr hve⟩
  let v : V := N.arcEquiv.symm ⟨p, (N.directedPathOfEdge e).adj_of_mem_arcSet hp⟩
  have hv : (N.arcEquiv v).1 = p := by simp [v]
  exact ⟨v, N.mem_directedPathOfEdge_arcSet_iff.mp (hv.symm ▸ hp), hv⟩
/-- **Directed-path representation of hyperedges in the principal tree**: for every hyperedge
`e : E(H)`, there exists a `N.T`-directed path `P_e` whose arc set is the image of `e`. -/
theorem exists_directedTreePath (N : UnderlyingNetwork (U := U) H) (e : E(H)) :
    ∃ P_e : DirectedTreePath N.T, P_e.arcSet = (Subtype.val ∘ N.arcEquiv) '' (e : Set V) :=
  ⟨N.directedPathOfEdge e, N.directedPathOfEdge_arcSet e⟩
/-- Construct an `UnderlyingNetwork H` from a family of `T`-directed paths `P : E(H) →
DirectedTreePath T` whose endpoints match `edgeEquiv e` and whose arc sets match `e` under
`arcEquiv`. -/
noncomputable def ofDirectedPaths {T D : Digraph U} (hT : T.IsOrientedTree)
    (arcEquiv : V ≃ T.arcSet) (edgeEquiv : E(H) ≃ D.arcSet) (P : E(H) → DirectedTreePath T)
    (hfromTo : ∀ e : E(H), T.IsDirectedPathFromTo (P e).verts (edgeEquiv e).1.1 (edgeEquiv e).1.2)
    (harc : ∀ (v : V) (e : E(H)), (arcEquiv v).1 ∈ (P e).arcSet ↔ v ∈ (e : Set V)) :
    UnderlyingNetwork (U := U) H where
  D := D
  T := T
  isOrientedTree := hT
  arcEquiv := arcEquiv
  edgeEquiv := edgeEquiv
  incidence_eq := by
    ext v e
    rw [Matrix.submatrix_apply,
      networkMatrix_apply_of_isDirectedPathFromTo hT D (arcEquiv v) (edgeEquiv e) (hfromTo e)]
    by_cases hv : v ∈ (e : Set V) <;> simp [hv, harc v e]

end UnderlyingNetwork

/-- Direct form of the directed-path representation when `H : Hypergraph T.arcSet`. -/
theorem DirectUnderlyingNetwork.exists_directedTreePath {T : Digraph U} {hT : T.IsOrientedTree}
    {H : Hypergraph T.arcSet} {D : Digraph U} (N : DirectUnderlyingNetwork hT H D) (e : E(H)) :
    ∃ P_e : DirectedTreePath T, P_e.arcSet = Subtype.val '' (e : Set T.arcSet) :=
  N.toUnderlyingNetwork.exists_directedTreePath e

end DirectedPathsInPrincipalTree

/-! ### 4. Corollary 4.4: Conflict Graphs of Network Hypergraphs are DE Graphs -/

section ConflictGraphIsDEGraph
variable {U V : Type*} {H : Hypergraph V}

namespace UnderlyingNetwork

/-- In any `N : UnderlyingNetwork H`, two hyperedges `e, f : E(H)` have intersecting path arc sets
if and only if `e` and `f` share a hypergraph vertex. -/
theorem directedPathOfEdge_arcSet_inter_nonempty_iff (N : UnderlyingNetwork (U := U) H)
    (e f : E(H)) :
    ((N.directedPathOfEdge e).arcSet ∩ (N.directedPathOfEdge f).arcSet).Nonempty ↔
      ((e : Set V) ∩ (f : Set V)).Nonempty := by
  constructor
  · rintro ⟨p, hpe, hpf⟩
    rw [N.directedPathOfEdge_arcSet e] at hpe
    obtain ⟨v, hve, rfl⟩ := hpe
    exact ⟨v, hve, N.mem_directedPathOfEdge_arcSet_iff.mp hpf⟩
  · rintro ⟨v, hve, hvf⟩
    exact ⟨(N.arcEquiv v).1, N.mem_directedPathOfEdge_arcSet_iff.mpr hve,
      N.mem_directedPathOfEdge_arcSet_iff.mpr hvf⟩
/-- The conflict graph `conflictGraph H` coincides with
`arcIntersectionGraph N.T N.directedPathOfEdge`. -/
theorem conflictGraph_eq_arcIntersectionGraph (N : UnderlyingNetwork (U := U) H) :
    conflictGraph H = arcIntersectionGraph N.T N.directedPathOfEdge := by
  ext e f
  simp only [conflictGraph_adj_iff, arcIntersectionGraph_adj,
    N.directedPathOfEdge_arcSet_inter_nonempty_iff]
/-- Every `N : UnderlyingNetwork H` witnesses a DE-graph representation of `conflictGraph H`. -/
theorem isDEGraphOf_conflictGraph (N : UnderlyingNetwork (U := U) H) :
    IsDEGraphOf (conflictGraph H) N.T N.directedPathOfEdge :=
  ⟨N.isOrientedTree, N.conflictGraph_eq_arcIntersectionGraph⟩

end UnderlyingNetwork

/-- **Conflict graphs of network hypergraphs are DE graphs**: if `H` is a network hypergraph, then
`conflictGraph H` is a directed-edge (DE) graph. -/
theorem isDEGraph_conflictGraph_of_isNetworkHypergraph.{u} {V : Type u} {H : Hypergraph V}
    (hH : IsNetworkHypergraph H) : IsDEGraph (conflictGraph H) := by
  obtain ⟨U, _, ⟨N⟩⟩ := hH
  exact N.isDEGraphOf_conflictGraph.isDEGraph

end ConflictGraphIsDEGraph

/-! ### 5. Proposition 4.5 and Lemma 4.7: Clique-Acyclic Super-Orientation Property -/

section CliqueAcyclicSuperOrientation
variable {U V : Type*} {H : Hypergraph V}

/-- **Csáji's super-orientation observation**: for any hypergraphic preference system `P` on `H`,
`conflictPreferenceGraph P` is a super-orientation of `conflictGraph H`. -/
theorem isSuperOrientation_conflictPreferenceGraph (P : HypergraphicPreferenceSystem H) :
    IsSuperOrientation (conflictPreferenceGraph P) (conflictGraph H) :=
  ⟨isLoopless_conflictPreferenceGraph P, toSimpleGraphInclusive_conflictPreferenceGraph P⟩

/-- Given `N : UnderlyingNetwork H` and a hypergraphic preference system `P` with `[Finite E(H)]`,
`conflictPreferenceGraph P` is a clique-acyclic super-orientation of `conflictGraph H`. -/
theorem UnderlyingNetwork.isCliqueAcyclicSuperOrientation_conflictPreferenceGraph
    (N : UnderlyingNetwork (U := U) H) [Finite E(H)] (P : HypergraphicPreferenceSystem H) :
    IsCliqueAcyclicSuperOrientation (conflictPreferenceGraph P) (conflictGraph H) := by
  let _ : Fintype E(H) := Fintype.ofFinite E(H)
  classical
  refine isCliqueAcyclicSuperOrientation_of_forall_clique_exists_sink
    (isSuperOrientation_conflictPreferenceGraph P) fun Q hQcl hQne ↦ ?_
  let Qfin : Finset E(H) := Q.toFinset
  have hQfin_ne : Qfin.Nonempty := Set.toFinset_nonempty.mpr hQne
  have hQfin_cl : (arcIntersectionGraph N.T N.directedPathOfEdge).IsClique (Qfin : Set E(H)) := by
    rwa [← N.conflictGraph_eq_arcIntersectionGraph, Set.coe_toFinset]
  have hpath_ne : ∀ e ∈ Qfin, (N.directedPathOfEdge e).arcSet.Nonempty := fun e _ ↦ by
    obtain ⟨v, hve⟩ := P.nonempty_of_mem e
    exact ⟨(N.arcEquiv v).1, N.mem_directedPathOfEdge_arcSet_iff.mpr hve⟩
  obtain ⟨a, haT, ha_all⟩ := exists_common_arc_of_isClique_arcIntersectionGraph
    N.isOrientedTree N.directedPathOfEdge hQfin_ne hQfin_cl hpath_ne
  let v : V := N.arcEquiv.symm ⟨a, haT⟩
  have hv_mem : ∀ e ∈ Q, v ∈ (e : Set V) := fun e heQ ↦
    N.mem_directedPathOfEdge_arcSet_iff.mp
      (by simpa [v] using ha_all e (Set.mem_toFinset.mpr heQ))
  let _ : LinearOrder (IncEdge H v) := P.pref v
  let S : Finset (IncEdge H v) :=
    Qfin.attach.image fun e ↦ ⟨e.1, hv_mem e.1 (Set.mem_toFinset.mp e.2)⟩
  have hSne : S.Nonempty := hQfin_ne.attach.image _
  let f : IncEdge H v := S.max' hSne
  obtain ⟨⟨f₀, hf₀Qfin⟩, -, hf₀_eq⟩ := Finset.mem_image.mp (Finset.max'_mem S hSne)
  have hf_mem_Q : f.1 ∈ Q := (congrArg Subtype.val hf₀_eq) ▸ Set.mem_toFinset.mp hf₀Qfin
  refine ⟨f.1, hf_mem_Q, fun e heQ hef ↦ ?_⟩
  have heS : (⟨e, hv_mem e heQ⟩ : IncEdge H v) ∈ S :=
    Finset.mem_image.mpr ⟨⟨e, Set.mem_toFinset.mpr heQ⟩, Finset.mem_attach _ _, rfl⟩
  have hle : P.WeaklyPrefers v f ⟨e, hv_mem e heQ⟩ := Finset.le_max' S _ heS
  have hne_inc : f ≠ ⟨e, hv_mem e heQ⟩ := fun h ↦ hef (congrArg Subtype.val h).symm
  exact ⟨v, hv_mem e heQ, f.2,
    ((P.weaklyPrefers_iff_prefers_or_eq v f ⟨e, hv_mem e heQ⟩).mp hle).resolve_right hne_inc⟩

/-- **Conflict preference graphs of network hypergraphs are clique-acyclic super-orientations**:
for any hypergraphic preference system `P` on a network hypergraph `H` with `[Finite E(H)]`,
`conflictPreferenceGraph P` is a clique-acyclic super-orientation of `conflictGraph H`. -/
theorem isCliqueAcyclicSuperOrientation_conflictPreferenceGraph.{u} {V : Type u}
    {H : Hypergraph V} [Finite E(H)] (P : HypergraphicPreferenceSystem H)
    (hH : IsNetworkHypergraph H) :
    IsCliqueAcyclicSuperOrientation (conflictPreferenceGraph P) (conflictGraph H) := by
  obtain ⟨U, _, ⟨N⟩⟩ := hH
  exact N.isCliqueAcyclicSuperOrientation_conflictPreferenceGraph P

end CliqueAcyclicSuperOrientation

/-! ### 6. Bipartite Star Special Case and Figure 4 Concrete Principal Tree -/

section Examples

/-- The oriented star principal tree on `Option (L ⊕ R)` for bipartite stable matching with
bipartition `(L, R)`: arcs `some (.inl l) → none` enter the star center `none`, and arcs
`none → some (.inr r)` leave `none`. -/
def bipartiteStarPrincipalTree (L R : Type*) : Digraph (Option (L ⊕ R)) where
  Adj u v :=
    (∃ l : L, u = some (Sum.inl l) ∧ v = none) ∨
      (∃ r : R, u = none ∧ v = some (Sum.inr r))
/-- The inclusive underlying simple graph of `bipartiteStarPrincipalTree L R` is
`SimpleGraph.starGraph none`. -/
@[simp] theorem toSimpleGraphInclusive_bipartiteStarPrincipalTree (L R : Type*) :
    (bipartiteStarPrincipalTree L R).toSimpleGraphInclusive = SimpleGraph.starGraph none := by
  ext u v
  simp only [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj, bipartiteStarPrincipalTree,
    SimpleGraph.starGraph_adj]
  constructor
  · rintro ⟨hne, (⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩) | (⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩)⟩
    exacts [⟨hne, .inr rfl⟩, ⟨hne, .inl rfl⟩, ⟨hne, .inl rfl⟩, ⟨hne, .inr rfl⟩]
  · rintro ⟨hne, rfl | rfl⟩
    · rcases v with _ | (l | r)
      exacts [(hne rfl).elim, ⟨hne, .inr (.inl ⟨l, rfl, rfl⟩)⟩, ⟨hne, .inl (.inr ⟨r, rfl, rfl⟩)⟩]
    · rcases u with _ | (l | r)
      exacts [(hne rfl).elim, ⟨hne, .inl (.inl ⟨l, rfl, rfl⟩)⟩, ⟨hne, .inr (.inr ⟨r, rfl, rfl⟩)⟩]
/-- `bipartiteStarPrincipalTree L R` is an oriented tree on `Option (L ⊕ R)`. -/
theorem isOrientedTree_bipartiteStarPrincipalTree (L R : Type*) :
    (bipartiteStarPrincipalTree L R).IsOrientedTree := by
  refine ⟨fun u v huv hvu ↦ ?_, ?_⟩
  · rcases huv with ⟨_, rfl, rfl⟩ | ⟨_, rfl, rfl⟩ <;>
      rcases hvu with ⟨_, h1, h2⟩ | ⟨_, h1, h2⟩ <;> simp at h1 h2
  · rw [toSimpleGraphInclusive_bipartiteStarPrincipalTree]
    exact SimpleGraph.isTree_starGraph none
/-- Every acceptable bipartite pair `(l, r) : L × R` forms a directed two-arc path
`[some (.inl l), none, some (.inr r)]` in `bipartiteStarPrincipalTree L R`. -/
def bipartitePairDirectedPath {L R : Type*} (l : L) (r : R) :
    DirectedTreePath (bipartiteStarPrincipalTree L R) where
  verts := [some (Sum.inl l), none, some (Sum.inr r)]
  isDirectedPath := ⟨List.cons_ne_nil _ _, by simp,
    List.isChain_cons_cons.mpr ⟨.inl ⟨l, rfl, rfl⟩,
      List.isChain_cons_cons.mpr ⟨.inr ⟨r, rfl, rfl⟩, List.isChain_singleton _⟩⟩⟩
/-- The arc set of `bipartitePairDirectedPath l r` consists of the two directed star arcs
`(some (.inl l), none)` and `(none, some (.inr r))`. -/
@[simp] theorem bipartitePairDirectedPath_arcSet {L R : Type*} (l : L) (r : R) :
    (bipartitePairDirectedPath l r).arcSet =
      {(some (Sum.inl l), none), (none, some (Sum.inr r))} := by
  ext a
  change a ∈ [some (Sum.inl l), none, some (Sum.inr r)].zip [none, some (Sum.inr r)] ↔ _
  simp

/-- Endpoint pairs of the 5 arcs `u₁, …, u₅` (`Fin 5`) of the Figure 4 principal tree on `Fin 6`. -/
def fig4ArcEndpoints : Fin 5 → Fin 6 × Fin 6
  | 0 => (0, 1) | 1 => (1, 2) | 2 => (2, 3) | 3 => (4, 2) | 4 => (2, 5)
/-- The 6-vertex principal tree `T_H : Digraph (Fin 6)` from Figure 4 (`principal-tree.JPG`) for
`fig2Hypergraph`. -/
def fig4PrincipalTree : Digraph (Fin 6) where
  Adj x y :=
    (x, y) = (0, 1) ∨ (x, y) = (1, 2) ∨ (x, y) = (2, 3) ∨
      (x, y) = (4, 2) ∨ (x, y) = (2, 5)

private instance instDecidableRelFig4PrincipalTreeAdj : DecidableRel fig4PrincipalTree.Adj :=
  fun x y ↦ by unfold fig4PrincipalTree; infer_instance
private instance instDecidableRelFig4SimpleAdj :
    DecidableRel fig4PrincipalTree.toSimpleGraphInclusive.Adj :=
  fun x y ↦ by
    change Decidable (x ≠ y ∧ (fig4PrincipalTree.Adj x y ∨ fig4PrincipalTree.Adj y x))
    infer_instance

private lemma reachable_two_fig4PrincipalTree (v : Fin 6) :
    fig4PrincipalTree.toSimpleGraphInclusive.Reachable 2 v := by
  fin_cases v
  exacts [⟨.cons (v := 1) (by decide) (.cons (by decide) .nil)⟩, ⟨.cons (by decide) .nil⟩,
    ⟨.nil⟩, ⟨.cons (by decide) .nil⟩, ⟨.cons (by decide) .nil⟩, ⟨.cons (by decide) .nil⟩]

/-- The principal tree `fig4PrincipalTree` from Figure 4 is an oriented tree on `Fin 6`. -/
theorem isOrientedTree_fig4PrincipalTree : fig4PrincipalTree.IsOrientedTree := by
  refine ⟨fun u v ↦ by revert u v; decide, ?_⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨SimpleGraph.Connected.mk fun u v ↦
    (reachable_two_fig4PrincipalTree u).symm.trans (reachable_two_fig4PrincipalTree v), ?_⟩
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card]
  decide

/-- Every `fig4ArcEndpoints i` (`i : Fin 5`) belongs to `fig4PrincipalTree.arcSet`. -/
theorem fig4ArcEndpoints_mem_arcSet (i : Fin 5) :
    fig4ArcEndpoints i ∈ fig4PrincipalTree.arcSet := by
  change fig4PrincipalTree.Adj (fig4ArcEndpoints i).1 (fig4ArcEndpoints i).2
  fin_cases i <;> decide
/-- Canonical bijection `Fin 5 ≃ fig4PrincipalTree.arcSet` identifying the 5 vertices of
`fig2Hypergraph` with the 5 directed arcs of `fig4PrincipalTree` (Figure 4). -/
noncomputable def fig4ArcEquiv : Fin 5 ≃ fig4PrincipalTree.arcSet := by
  refine Equiv.ofBijective (fun i ↦ ⟨fig4ArcEndpoints i, fig4ArcEndpoints_mem_arcSet i⟩) ⟨?_, ?_⟩
  · intro i j hij
    have hval : fig4ArcEndpoints i = fig4ArcEndpoints j := congrArg Subtype.val hij
    fin_cases i <;> fin_cases j <;> first | rfl | (exfalso; revert hval; decide)
  · rintro ⟨⟨x, y⟩, hxy⟩
    change fig4PrincipalTree.Adj x y at hxy
    rcases hxy with h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩, ⟨4, rfl⟩]

/-- Ordered vertex list in `fig4PrincipalTree` representing a hyperedge `s ⊆ Fin 5` of
`fig2Hypergraph`. -/
noncomputable def fig4SetVerts (s : Set (Fin 5)) : List (Fin 6) := by
  classical exact
    if (0 : Fin 5) ∈ s then
      if (2 : Fin 5) ∈ s then [0, 1, 2, 3] else if (4 : Fin 5) ∈ s then [0, 1, 2, 5] else [0, 1]
    else if (1 : Fin 5) ∈ s then
      if (2 : Fin 5) ∈ s then [1, 2, 3] else [1, 2]
    else if (3 : Fin 5) ∈ s then
      if (4 : Fin 5) ∈ s then [4, 2, 5] else if (2 : Fin 5) ∈ s then [4, 2, 3] else [4, 2]
    else if (2 : Fin 5) ∈ s then [2, 3] else [2, 5]
/-- Ordered endpoint pair `(u_s, v_s) : Fin 6 × Fin 6` of `fig4SetVerts s`. -/
noncomputable def fig4SetEndpoints (s : Set (Fin 5)) : Fin 6 × Fin 6 :=
  ((fig4SetVerts s).head!, (fig4SetVerts s).getLast!)
/-- The underlying directed graph `D_H : Digraph (Fin 6)` whose 10 arcs are the start-to-end pairs
of the 10 `fig4PrincipalTree`-directed paths representing the hyperedges of `fig2Hypergraph`. -/
def fig4UnderlyingDigraph : Digraph (Fin 6) where
  Adj x y :=
    (x, y) = (0, 3) ∨ (x, y) = (0, 5) ∨ (x, y) = (4, 5) ∨ (x, y) = (4, 3) ∨ (x, y) = (1, 3) ∨
      (x, y) = (0, 1) ∨ (x, y) = (1, 2) ∨ (x, y) = (2, 3) ∨ (x, y) = (4, 2) ∨ (x, y) = (2, 5)

private instance instDecidableRelFig4UnderlyingAdj : DecidableRel fig4UnderlyingDigraph.Adj :=
  fun x y ↦ by unfold fig4UnderlyingDigraph; infer_instance

/-- Explicit enumeration of the 10 hyperedges in `E(fig2Hypergraph)`. -/
theorem mem_fig2Hypergraph_edges_iff {s : Set (Fin 5)} :
    s ∈ E(fig2Hypergraph) ↔
      s = fig2_f1 ∨ s = fig2_f2 ∨ s = fig2_f3 ∨ s = fig2_f4 ∨ s = fig2_f5 ∨
      s = {0} ∨ s = {1} ∨ s = {2} ∨ s = {3} ∨ s = {4} := by
  change s ∈ ({fig2_f1, fig2_f2, fig2_f3, fig2_f4, fig2_f5, {0}, {1}, {2}, {3}, {4}} :
    Set (Set (Fin 5))) ↔ _
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Every `fig4SetEndpoints e.1` (`e : E(fig2Hypergraph)`) is an arc of `fig4UnderlyingDigraph`. -/
theorem fig4SetEndpoints_mem_arcSet (e : E(fig2Hypergraph)) :
    fig4SetEndpoints e.1 ∈ fig4UnderlyingDigraph.arcSet := by
  rcases e with ⟨s, hs⟩
  change fig4UnderlyingDigraph.Adj (fig4SetEndpoints s).1 (fig4SetEndpoints s).2
  rcases mem_fig2Hypergraph_edges_iff.mp hs with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [fig4SetEndpoints, fig4SetVerts, fig4UnderlyingDigraph]
/-- Canonical bijection `E(fig2Hypergraph) ≃ fig4UnderlyingDigraph.arcSet` identifying the 10
hyperedges of `fig2Hypergraph` with the 10 arcs of `fig4UnderlyingDigraph`. -/
noncomputable def fig4EdgeEquiv : E(fig2Hypergraph) ≃ fig4UnderlyingDigraph.arcSet := by
  refine Equiv.ofBijective
    (fun e ↦ ⟨fig4SetEndpoints e.1, fig4SetEndpoints_mem_arcSet e⟩) ⟨?_, ?_⟩
  · rintro ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ h
    apply Subtype.ext
    have hval : fig4SetEndpoints s₁ = fig4SetEndpoints s₂ := congrArg Subtype.val h
    rcases mem_fig2Hypergraph_edges_iff.mp hs₁ with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases mem_fig2Hypergraph_edges_iff.mp hs₂ with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | rfl | (exfalso; simp [fig4SetEndpoints, fig4SetVerts] at hval)
  · rintro ⟨⟨x, y⟩, hxy⟩
    have mk (e : E(fig2Hypergraph)) (he : fig4SetEndpoints e.1 = (x, y)) :
        ∃ e', (⟨fig4SetEndpoints e'.1, fig4SetEndpoints_mem_arcSet e'⟩ :
          fig4UnderlyingDigraph.arcSet) = ⟨(x, y), hxy⟩ := ⟨e, Subtype.ext he⟩
    change fig4UnderlyingDigraph.Adj x y at hxy
    rcases hxy with h | h | h | h | h | h | h | h | h | h <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exacts [mk fig2Edge_f1 (by simp [fig4SetEndpoints, fig4SetVerts]),
      mk fig2Edge_f2 (by simp [fig4SetEndpoints, fig4SetVerts]),
      mk fig2Edge_f3 (by simp [fig4SetEndpoints, fig4SetVerts]),
      mk fig2Edge_f4 (by simp [fig4SetEndpoints, fig4SetVerts]),
      mk fig2Edge_f5 (by simp [fig4SetEndpoints, fig4SetVerts]),
      mk (fig2Edge_e 0) (by change fig4SetEndpoints {0} = _; simp [fig4SetEndpoints, fig4SetVerts]),
      mk (fig2Edge_e 1) (by change fig4SetEndpoints {1} = _; simp [fig4SetEndpoints, fig4SetVerts]),
      mk (fig2Edge_e 2) (by change fig4SetEndpoints {2} = _; simp [fig4SetEndpoints, fig4SetVerts]),
      mk (fig2Edge_e 3) (by change fig4SetEndpoints {3} = _; simp [fig4SetEndpoints, fig4SetVerts]),
      mk (fig2Edge_e 4) (by change fig4SetEndpoints {4} = _; simp [fig4SetEndpoints, fig4SetVerts])]

/-- For every `e : E(fig2Hypergraph)`, `fig4SetVerts e.1` is a `fig4PrincipalTree`-directed path
between the endpoints of `fig4SetEndpoints e.1`. -/
theorem isDirectedPathFromTo_fig4SetVerts (e : E(fig2Hypergraph)) :
    fig4PrincipalTree.IsDirectedPathFromTo (fig4SetVerts e.1)
      (fig4SetEndpoints e.1).1 (fig4SetEndpoints e.1).2 := by
  rcases e with ⟨s, hs⟩
  change fig4PrincipalTree.IsDirectedPathFromTo (fig4SetVerts s)
    (fig4SetEndpoints s).1 (fig4SetEndpoints s).2
  rcases mem_fig2Hypergraph_edges_iff.mp hs with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [fig4SetVerts, fig4SetEndpoints, fig4PrincipalTree]
/-- The `fig4PrincipalTree`-directed path representing each hyperedge `e : E(fig2Hypergraph)`. -/
noncomputable def fig4DirectedPath (e : E(fig2Hypergraph)) :
    DirectedTreePath fig4PrincipalTree where
  verts := fig4SetVerts e.1
  isDirectedPath := (isDirectedPathFromTo_fig4SetVerts e).1
/-- For every `v : Fin 5` and `e : E(fig2Hypergraph)`, `(fig4ArcEquiv v).1 ∈
(fig4DirectedPath e).arcSet ↔ v ∈ e`. -/
theorem mem_fig4DirectedPath_arcSet_iff (v : Fin 5) (e : E(fig2Hypergraph)) :
    (fig4ArcEquiv v).1 ∈ (fig4DirectedPath e).arcSet ↔ v ∈ (e : Set (Fin 5)) := by
  rcases e with ⟨s, hs⟩
  change fig4ArcEndpoints v ∈ (fig4SetVerts s).zip (fig4SetVerts s).tail ↔ v ∈ s
  fin_cases v <;>
    (rcases mem_fig2Hypergraph_edges_iff.mp hs with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [fig4ArcEndpoints, fig4SetVerts])

/-- Concrete underlying network `(fig4UnderlyingDigraph, fig4PrincipalTree)` of `fig2Hypergraph`. -/
noncomputable def fig2UnderlyingNetwork : UnderlyingNetwork (U := Fin 6) fig2Hypergraph :=
  UnderlyingNetwork.ofDirectedPaths isOrientedTree_fig4PrincipalTree
    fig4ArcEquiv fig4EdgeEquiv fig4DirectedPath
    isDirectedPathFromTo_fig4SetVerts mem_fig4DirectedPath_arcSet_iff
/-- The hypergraph `fig2Hypergraph` from Figure 2 is a network hypergraph (Figure 4). -/
theorem isNetworkHypergraph_fig2Hypergraph : IsNetworkHypergraph fig2Hypergraph :=
  fig2UnderlyingNetwork.isNetworkHypergraph
/-- The non-chordal conflict graph `conflictGraph fig2Hypergraph` (Figure 3a) is a DE graph. -/
theorem isDEGraph_conflictGraph_fig2Hypergraph : IsDEGraph (conflictGraph fig2Hypergraph) :=
  isDEGraph_conflictGraph_of_isNetworkHypergraph isNetworkHypergraph_fig2Hypergraph
/-- The conflict preference graph `conflictPreferenceGraph fig2PreferenceSystem` (Figure 3b) is a
clique-acyclic super-orientation of `conflictGraph fig2Hypergraph`. -/
theorem isCliqueAcyclicSuperOrientation_fig2PreferenceSystem :
    IsCliqueAcyclicSuperOrientation
      (conflictPreferenceGraph fig2PreferenceSystem) (conflictGraph fig2Hypergraph) :=
  isCliqueAcyclicSuperOrientation_conflictPreferenceGraph
    fig2PreferenceSystem isNetworkHypergraph_fig2Hypergraph

end Examples

/-! ### 7. Polynomial-Time Stable Matching in Network Hypergraphs -/

section MainTheorem
variable {U V : Type*} [Fintype U] [DecidableEq U] {H : Hypergraph V}
  [Fintype E(H)] [DecidableEq E(H)]

/-- Constructive polynomial-time algorithm computing a kernel `K : Finset E(H)` of the conflict
preference graph `conflictPreferenceGraph P` for a network hypergraphic preference system `(H, P)`
equipped with an underlying network `N : UnderlyingNetwork (U := U) H`. -/
noncomputable def computeNetworkStableMatchingKernel (P : HypergraphicPreferenceSystem H)
    (N : UnderlyingNetwork (U := U) H) : Finset E(H) :=
  computeDEGraphKernel N.isOrientedTree N.directedPathOfEdge
    N.conflictGraph_eq_arcIntersectionGraph
    (N.isCliqueAcyclicSuperOrientation_conflictPreferenceGraph P)

/-- Constructive polynomial-time algorithm computing a stable matching vector
`x = charVec K : E(H) → ℝ` of a network hypergraphic preference system `(H, P)` equipped with an
underlying network `N : UnderlyingNetwork (U := U) H`. -/
noncomputable def computeNetworkStableMatching (P : HypergraphicPreferenceSystem H)
    (N : UnderlyingNetwork (U := U) H) : E(H) → ℝ :=
  charVec (computeNetworkStableMatchingKernel P N : Set E(H))

/-- Number of fixed-point reject-step iterations executed by `computeNetworkStableMatching`. -/
noncomputable def networkStableMatchingSteps (P : HypergraphicPreferenceSystem H)
    (N : UnderlyingNetwork (U := U) H) : ℕ :=
  deGraphKernelSteps N.isOrientedTree N.directedPathOfEdge
    N.conflictGraph_eq_arcIntersectionGraph
    (N.isCliqueAcyclicSuperOrientation_conflictPreferenceGraph P)

/-- The step count of `computeNetworkStableMatching` is bounded by the explicit polynomial
`2 * Fintype.card U * Fintype.card E(H)`. -/
theorem networkStableMatchingSteps_le (P : HypergraphicPreferenceSystem H)
    (N : UnderlyingNetwork (U := U) H) :
    networkStableMatchingSteps P N ≤ 2 * Fintype.card U * Fintype.card E(H) :=
  deGraphKernelSteps_le N.isOrientedTree N.directedPathOfEdge
    N.conflictGraph_eq_arcIntersectionGraph
    (N.isCliqueAcyclicSuperOrientation_conflictPreferenceGraph P)

/-- The subset `computeNetworkStableMatchingKernel P N` is a kernel (`IsKernelSet`) of
`conflictPreferenceGraph P`. -/
theorem isKernelSet_computeNetworkStableMatchingKernel (P : HypergraphicPreferenceSystem H)
    (N : UnderlyingNetwork (U := U) H) :
    (conflictPreferenceGraph P).IsKernelSet
      (computeNetworkStableMatchingKernel P N : Set E(H)) :=
  isKernelSet_computeDEGraphKernel N.isOrientedTree N.directedPathOfEdge
    N.conflictGraph_eq_arcIntersectionGraph
    (N.isCliqueAcyclicSuperOrientation_conflictPreferenceGraph P)

/-- The subset `computeNetworkStableMatchingKernel P N` satisfies `IsDigraphKernel` in
`conflictPreferenceGraph P`. -/
theorem isDigraphKernel_computeNetworkStableMatchingKernel (P : HypergraphicPreferenceSystem H)
    (N : UnderlyingNetwork (U := U) H) :
    IsDigraphKernel (conflictPreferenceGraph P)
      (computeNetworkStableMatchingKernel P N : Set E(H)) :=
  isDigraphKernel_computeDEGraphKernel N.isOrientedTree N.directedPathOfEdge
    N.conflictGraph_eq_arcIntersectionGraph
    (N.isCliqueAcyclicSuperOrientation_conflictPreferenceGraph P)

/-- **Correctness of the network hypergraph stable matching algorithm**: the characteristic vector
`computeNetworkStableMatching P N` is a stable matching of `(H, P)`. -/
theorem isStableMatching_computeNetworkStableMatching (P : HypergraphicPreferenceSystem H)
    (N : UnderlyingNetwork (U := U) H) :
    IsStableMatching P (computeNetworkStableMatching P N) :=
  (isStableMatching_charVec_iff_isKernelSet P
    (computeNetworkStableMatchingKernel P N : Set E(H))).mpr
    (isKernelSet_computeNetworkStableMatchingKernel P N)

/-- **Polynomial-Time Stable Matching in Network Hypergraphs (with explicit underlying
network)**: for any hypergraphic preference system
`P` on `H` with underlying network `N : UnderlyingNetwork (U := U) H`, the algorithm
`computeNetworkStableMatching P N` produces a stable matching of `(H, P)` whose support is a kernel
of `conflictPreferenceGraph P` within `2 * Fintype.card U * Fintype.card E(H)` fixed-point
iterations. -/
theorem exists_polyTime_stableMatching_of_underlyingNetwork (P : HypergraphicPreferenceSystem H)
    (N : UnderlyingNetwork (U := U) H) :
    IsStableMatching P (computeNetworkStableMatching P N) ∧
      (conflictPreferenceGraph P).IsKernelSet
        (computeNetworkStableMatchingKernel P N : Set E(H)) ∧
      networkStableMatchingSteps P N ≤ 2 * Fintype.card U * Fintype.card E(H) :=
  ⟨isStableMatching_computeNetworkStableMatching P N,
    isKernelSet_computeNetworkStableMatchingKernel P N,
    networkStableMatchingSteps_le P N⟩

end MainTheorem

section MainTheoremExistential
universe u
variable {V : Type u} {H : Hypergraph V}

/-- **Main Theorem: Polynomial-Time Stable Matching in Network Hypergraphs**: for every
hypergraphic preference
system `(H, P)` where `H` is a network hypergraph (`IsNetworkHypergraph H`) with finitely many
hyperedges (`[Fintype E(H)]`), there exists an underlying network `N` on a finite tree vertex type
`U` such that `computeNetworkStableMatching P N` computes a stable matching of `(H, P)` (and a
kernel `computeNetworkStableMatchingKernel P N` of `conflictPreferenceGraph P`) in at most
`2 * Fintype.card U * Fintype.card E(H)` steps. -/
theorem exists_polyTime_stableMatching_of_isNetworkHypergraph [Fintype E(H)] [DecidableEq E(H)]
    (P : HypergraphicPreferenceSystem H) (hH : IsNetworkHypergraph H) :
    ∃ (U : Type u) (_ : Fintype U) (_ : DecidableEq U) (N : UnderlyingNetwork (U := U) H),
      IsStableMatching P (computeNetworkStableMatching P N) ∧
        (conflictPreferenceGraph P).IsKernelSet
          (computeNetworkStableMatchingKernel P N : Set E(H)) ∧
        networkStableMatchingSteps P N ≤ 2 * Fintype.card U * Fintype.card E(H) := by
  rcases hH with ⟨U, hfinU, ⟨N⟩⟩
  let _ : Fintype U := hfinU
  let _ : DecidableEq U := Classical.typeDecidableEq U
  exact ⟨U, hfinU, inferInstance, N,
    isStableMatching_computeNetworkStableMatching P N,
    isKernelSet_computeNetworkStableMatchingKernel P N,
    networkStableMatchingSteps_le P N⟩

/-- Every hypergraphic preference system `(H, P)` over a network hypergraph `H` with finitely many
hyperedges admits an integral stable matching `charVec K` (and hence a fractional stable matching)
corresponding to a kernel `K` of `conflictPreferenceGraph P`. -/
theorem exists_isStableMatching_of_isNetworkHypergraph [Fintype E(H)]
    (P : HypergraphicPreferenceSystem H) (hH : IsNetworkHypergraph H) :
    ∃ K : Set E(H), IsStableMatching P (charVec K) ∧
      (conflictPreferenceGraph P).IsKernelSet K := by
  let _ : DecidableEq E(H) := Classical.typeDecidableEq E(H)
  obtain ⟨_, _, _, N, hsm, hker, _⟩ :=
    exists_polyTime_stableMatching_of_isNetworkHypergraph P hH
  exact ⟨(computeNetworkStableMatchingKernel P N : Set E(H)), hsm, hker⟩

end MainTheoremExistential

end Papers.arxiv_2608_24728
