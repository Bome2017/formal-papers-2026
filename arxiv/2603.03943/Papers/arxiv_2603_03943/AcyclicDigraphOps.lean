module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramachandran Anantharaman, Renato Vizuete,
   Julien M. Hendrickx and Alexandre Mauroy, "Identification of Nonlinear Acyclic Networks in
   Continuous Time from Nonzero Initial Conditions and Full Excitations", arXiv:2603.03943,
   https://arxiv.org/abs/2603.03943. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.DirectedPathCycle
public import PaperLib.Combinatorics.Digraph.RootedForest

import PaperLib.Combinatorics.Digraph.Connectivity

/-!
# Acyclic Digraph Operations, Unique-Path In-Neighbors, and Tree Path Isolation

This module develops graph-theoretic infrastructure for continuous-time identification of nonlinear
acyclic networks (`Digraph V`) from `main.tex`, reusing
`Digraph`, `Digraph.IsAcyclic`, `Digraph.IsSink`, `Digraph.IsSource`, `Digraph.IsOrientedTree`,
`Digraph.IsDirectedPath`, `Digraph.IsDirectedPathFromTo`, `Digraph.orientedPath`,
`Digraph.induce`, and `TauCeti.ArrowWalk`:

1. **In-neighbor finsets and well-founded DAG order**: `inNeighborFinset` (built via
   `Classical.decPred`) with membership and source characterizations, well-foundedness
   `wellFounded_transGen_adj` of `Relation.TransGen D.Adj` on finite DAGs, asymmetry of arcs
   against reachability `not_adj_of_reflTransGen`, and sink reachability `exists_isSink_reachable`.
2. **Weakly connected nontrivial digraphs and sinks**: `exists_inNeighbor_of_isSink_of_connected`,
   showing every sink of a nontrivial weakly connected digraph has at least one in-neighbor.
3. **Unique-path in-neighbors in a DAG**: `HasUniquePath` (`hasUniquePath_def`, `hasUniquePath_iff`,
   and walk-uniqueness equivalence `hasUniquePath_iff_subsingleton_arrowWalk`), maximal-element
   existence `exists_mem_maximal_reflTransGen`, and `exists_inNeighbor_hasUniquePath`.
4. **Induced vertex-removal subgraph**: `removeVertex` (`removeVertex_def`, `removeVertex_adj`,
   `isAcyclic_removeVertex`) and ancestor isolation
   `HasUniquePath.not_reflTransGen_of_adj_inNeighbor` for removing a unique-path in-neighbor.
5. **Oriented trees and path isolation**: sink-terminating directed path extension
   `exists_directedPathFromTo_sink_of_adj`, off-path ancestor exclusion
   `isOrientedTree_not_reflTransGen_offPath`, and unique path-predecessor adjacency
   `isOrientedTree_mem_path_adj_unique`.
6. **Directed path graph properties (`Digraph.orientedPath`)**: acyclicity, weak connectivity,
   sink characterization at `Fin.last n`, and explicit `inNeighborFinset` formulas at `0` and
   `k.succ`.

## Main declarations

- `Papers.arxiv_2603_03943.inNeighborFinset`, `Papers.arxiv_2603_03943.inNeighborFinset_def`,
  `Papers.arxiv_2603_03943.mem_inNeighborFinset_iff`,
  `Papers.arxiv_2603_03943.inNeighborFinset_eq_empty_iff_isSource`
- `Papers.arxiv_2603_03943.wellFounded_transGen_adj`,
  `Papers.arxiv_2603_03943.not_adj_of_reflTransGen`,
  `Papers.arxiv_2603_03943.exists_isSink_reachable`
- `Papers.arxiv_2603_03943.exists_inNeighbor_of_isSink_of_connected`
- `Papers.arxiv_2603_03943.HasUniquePath`, `Papers.arxiv_2603_03943.hasUniquePath_def`,
  `Papers.arxiv_2603_03943.hasUniquePath_iff`,
  `Papers.arxiv_2603_03943.hasUniquePath_iff_subsingleton_arrowWalk`,
  `Papers.arxiv_2603_03943.exists_mem_maximal_reflTransGen`,
  `Papers.arxiv_2603_03943.exists_inNeighbor_hasUniquePath`
- `Papers.arxiv_2603_03943.removeVertex`, `Papers.arxiv_2603_03943.removeVertex_def`,
  `Papers.arxiv_2603_03943.removeVertex_adj`, `Papers.arxiv_2603_03943.isAcyclic_removeVertex`,
  `Papers.arxiv_2603_03943.HasUniquePath.not_reflTransGen_of_adj_inNeighbor`
- `Papers.arxiv_2603_03943.exists_directedPathFromTo_sink_of_adj`,
  `Papers.arxiv_2603_03943.isOrientedTree_not_reflTransGen_offPath`,
  `Papers.arxiv_2603_03943.isOrientedTree_mem_path_adj_unique`
- `Papers.arxiv_2603_03943.isAcyclic_orientedPath`,
  `Papers.arxiv_2603_03943.connected_orientedPath`,
  `Papers.arxiv_2603_03943.isSink_orientedPath_last`,
  `Papers.arxiv_2603_03943.isSink_orientedPath_iff_eq_last`,
  `Papers.arxiv_2603_03943.inNeighborFinset_orientedPath_zero`,
  `Papers.arxiv_2603_03943.inNeighborFinset_orientedPath_succ`

## Source correspondence

- `main.tex`:
  - Section `\label{sec:problem}` (l. 216): `inNeighborFinset`,
    `exists_inNeighbor_of_isSink_of_connected`.
  - Section `\label{sec:trees}`, Proposition `\label{prop:paths}` (ll. 316–395):
    `isAcyclic_orientedPath`, `connected_orientedPath`, `isSink_orientedPath_last`,
    `isSink_orientedPath_iff_eq_last`, `inNeighborFinset_orientedPath_zero`,
    `inNeighborFinset_orientedPath_succ`.
  - Theorem `\label{th:Trees}` (ll. 400–410): `exists_directedPathFromTo_sink_of_adj`,
    `isOrientedTree_not_reflTransGen_offPath`, `isOrientedTree_mem_path_adj_unique`.
  - Section `\label{sec:DAG}`, Lemma `\label{lemma:removal_node}` (ll. 444–447, 938–945),
    Theorem `\label{prop:DAGs}` (l. 472): `HasUniquePath`, `exists_mem_maximal_reflTransGen`,
    `exists_inNeighbor_hasUniquePath`, `removeVertex`, `isAcyclic_removeVertex`,
    `HasUniquePath.not_reflTransGen_of_adj_inNeighbor`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_03943

section InNeighborAndDagOrder
variable {V : Type*}

/-- The finite set of in-neighbors `{u | D.Adj u v}` of a vertex `v` in a digraph `D`, using
`Classical.decPred` to avoid decidability diamonds. -/
noncomputable def inNeighborFinset (D : Digraph V) [Fintype V] (v : V) : Finset V :=
  @Finset.filter V (fun u ↦ D.Adj u v) (Classical.decPred _) Finset.univ

/-- Definitional unfolding of `inNeighborFinset`. -/
lemma inNeighborFinset_def (D : Digraph V) [Fintype V] (v : V) :
    inNeighborFinset D v =
      @Finset.filter V (fun u ↦ D.Adj u v) (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `inNeighborFinset`. -/
@[simp, grind =]
theorem mem_inNeighborFinset_iff {D : Digraph V} [Fintype V] {u v : V} :
    u ∈ inNeighborFinset D v ↔ D.Adj u v := by
  simp [inNeighborFinset_def]

/-- A vertex `v` is a source in `D` if and only if its in-neighbor finset is empty. -/
theorem inNeighborFinset_eq_empty_iff_isSource {D : Digraph V} [Fintype V] {v : V} :
    inNeighborFinset D v = ∅ ↔ D.IsSource v := by
  rw [Finset.eq_empty_iff_forall_notMem, Digraph.isSource_iff]
  simp only [mem_inNeighborFinset_iff]

/-- On a finite vertex type, positive-length reachability `Relation.TransGen D.Adj` in an acyclic
digraph `D` is well-founded. -/
theorem wellFounded_transGen_adj [Finite V] {D : Digraph V} (hD : D.IsAcyclic) :
    WellFounded (Relation.TransGen D.Adj) := by
  have : IsTrans V (Relation.TransGen D.Adj) := ⟨fun _ _ _ ↦ Relation.TransGen.trans⟩
  have : Std.Irrefl (Relation.TransGen D.Adj) := ⟨hD.not_transGen_self⟩
  exact Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen D.Adj)

/-- In an acyclic digraph `D`, if `u` reaches `v`, there cannot be a backward arc from `v` to `u`.
-/
theorem not_adj_of_reflTransGen {D : Digraph V} (hD : D.IsAcyclic) {u v : V}
    (h : Relation.ReflTransGen D.Adj u v) : ¬ D.Adj v u :=
  fun hvu ↦ hD.not_transGen_self u (Relation.TransGen.tail' h hvu)

/-- On a finite vertex type, every vertex of an acyclic digraph reaches some sink along
`Relation.ReflTransGen D.Adj`. -/
theorem exists_isSink_reachable [Finite V] {D : Digraph V} (hD : D.IsAcyclic) (v : V) :
    ∃ s : V, D.IsSink s ∧ Relation.ReflTransGen D.Adj v s := by
  let S : Set V := {w | Relation.ReflTransGen D.Adj v w}
  have : Nonempty S := ⟨⟨v, .refl⟩⟩
  obtain ⟨⟨s, hs⟩, hsink⟩ := (hD.induce S).exists_isSink
  refine ⟨s, Digraph.isSink_iff.mpr fun w hsw ↦ ?_, hs⟩
  exact hsink ⟨w, hs.tail hsw⟩ (Digraph.induce_adj.mpr hsw)

end InNeighborAndDagOrder

section ConnectedSink
variable {V : Type*}

/-- Every sink `s` of a weakly connected digraph on a nontrivial vertex type has at least one
in-neighbor. -/
theorem exists_inNeighbor_of_isSink_of_connected [Nontrivial V] {D : Digraph V}
    (hconn : D.toSimpleGraphInclusive.Connected) {s : V} (hs : D.IsSink s) :
    ∃ j : V, D.Adj j s := by
  have hnu : ({s} : Set V) ≠ Set.univ := by
    intro hEq
    obtain ⟨v, hv⟩ := exists_ne s
    have hv' : v ∈ ({s} : Set V) := hEq.symm ▸ Set.mem_univ v
    exact hv (Set.mem_singleton_iff.mp hv')
  obtain ⟨u, hu, j, _, hadj⟩ :=
    Digraph.exists_adj_mem_notMem_of_preconnected hconn.preconnected (Set.singleton_nonempty s) hnu
  rcases Set.mem_singleton_iff.mp hu with rfl
  rcases hadj with hux | hxu
  · exact (hs.not_adj j hux).elim
  · exact ⟨j, hxu⟩

end ConnectedSink

section UniquePathInNeighbor
variable {V : Type*}

/-- In a digraph `D`, vertex `j` has a unique directed path to its out-neighbor `i` when `D.Adj j i`
and `j` reaches no other in-neighbor `ℓ ≠ j` of `i`. -/
def HasUniquePath (D : Digraph V) (j i : V) : Prop :=
  D.Adj j i ∧ ∀ ⦃ℓ : V⦄, D.Adj ℓ i → ℓ ≠ j → ¬ Relation.ReflTransGen D.Adj j ℓ

/-- Definitional unfolding of `HasUniquePath`. -/
lemma hasUniquePath_def (D : Digraph V) (j i : V) :
    HasUniquePath D j i =
      (D.Adj j i ∧ ∀ ⦃ℓ : V⦄, D.Adj ℓ i → ℓ ≠ j → ¬ Relation.ReflTransGen D.Adj j ℓ) := rfl

/-- Characterization of `HasUniquePath`. -/
@[simp, grind =]
theorem hasUniquePath_iff {D : Digraph V} {j i : V} :
    HasUniquePath D j i ↔
      D.Adj j i ∧ ∀ ⦃ℓ : V⦄, D.Adj ℓ i → ℓ ≠ j → ¬ Relation.ReflTransGen D.Adj j ℓ := .rfl

/-- In an acyclic digraph `D`, `HasUniquePath D j i` holds if and only if `D.Adj j i` and there is
at most one directed walk (`TauCeti.ArrowWalk D.AdjHom j i`) from `j` to `i`. -/
theorem hasUniquePath_iff_subsingleton_arrowWalk {D : Digraph V} (hD : D.IsAcyclic) {j i : V} :
    HasUniquePath D j i ↔ D.Adj j i ∧ Subsingleton (TauCeti.ArrowWalk D.AdjHom j i) := by
  constructor
  · rintro ⟨hji, huniq⟩
    refine ⟨hji, ⟨fun p q ↦ ?_⟩⟩
    have hcanon : ∀ r : TauCeti.ArrowWalk D.AdjHom j i,
        r = (TauCeti.ArrowWalk.nil j).cons ⟨hji⟩ := by
      intro r
      cases r with
      | nil => exact (hD.isLoopless.not_adj_self _ hji).elim
      | @cons ℓ _ r' e =>
        have hℓ : ℓ = j := by
          by_contra hne
          exact huniq e.down hne (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨r'⟩)
        subst hℓ
        have hlen : @Quiver.Path.length V ⟨D.AdjHom⟩ _ _ r' = 0 :=
          Digraph.isAcyclic_iff_forall_arrowWalk_length_eq_zero.mp hD _ r'
        cases r' with
        | nil => rfl
        | cons r'' f =>
          change @Quiver.Path.length V ⟨D.AdjHom⟩ _ _ r'' + 1 = 0 at hlen
          omega
    exact (hcanon p).trans (hcanon q).symm
  · rintro ⟨hji, hsub⟩
    refine ⟨hji, fun ℓ hℓi hne hjℓ ↦ ?_⟩
    obtain ⟨p⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hjℓ
    have hEq := hsub.elim (p.cons ⟨hℓi⟩) ((TauCeti.ArrowWalk.nil j).cons ⟨hji⟩)
    have hlen : p.length + 1 = 1 :=
      congrArg (TauCeti.ArrowWalk.length (Q := D.AdjHom)) hEq
    exact hne (@Quiver.Path.eq_of_length_zero V ⟨D.AdjHom⟩ j ℓ p (Nat.succ_inj.mp hlen)).symm

/-- Every nonempty finite subset `S` of vertices in a finite acyclic digraph `D` has a
reachability-maximal element `ℓ ∈ S`. -/
theorem exists_mem_maximal_reflTransGen [Finite V] {D : Digraph V} (hD : D.IsAcyclic)
    {S : Finset V} (hS : S.Nonempty) :
    ∃ ℓ ∈ S, ∀ ℓ' ∈ S, ℓ' ≠ ℓ → ¬ Relation.ReflTransGen D.Adj ℓ ℓ' := by
  have hwf := wellFounded_transGen_adj hD.reverse
  obtain ⟨ℓ, hℓS, hmin⟩ := hwf.has_min (S : Set V) hS
  refine ⟨ℓ, hℓS, fun ℓ' hℓ'S hne hreach ↦ ?_⟩
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp hreach with rfl | htrans
  · exact hne rfl
  · exact hmin ℓ' hℓ'S (Digraph.transGen_reverse_iff.mpr htrans)

/-- In a finite acyclic digraph `D`, every non-source vertex `i` has at least one in-neighbor `ℓ`
with a unique directed path to `i`. -/
theorem exists_inNeighbor_hasUniquePath [Finite V] {D : Digraph V} (hD : D.IsAcyclic) {i : V}
    (hi : ¬ D.IsSource i) : ∃ ℓ : V, HasUniquePath D ℓ i := by
  let _ : Fintype V := Fintype.ofFinite V
  have hne : (inNeighborFinset D i).Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (mt inNeighborFinset_eq_empty_iff_isSource.mp hi)
  obtain ⟨ℓ, hℓmem, hmax⟩ := exists_mem_maximal_reflTransGen hD hne
  exact ⟨ℓ, mem_inNeighborFinset_iff.mp hℓmem,
    fun ℓ' hℓ'i hne' ↦ hmax ℓ' (mem_inNeighborFinset_iff.mpr hℓ'i) hne'⟩

end UniquePathInNeighbor

section RemoveVertex
variable {V : Type*}

/-- The induced subdigraph of `D` on `V \ {j}` obtained by removing vertex `j`. -/
def removeVertex (D : Digraph V) (j : V) : Digraph {v : V // v ≠ j} :=
  D.induce {v : V | v ≠ j}

/-- Definitional unfolding of `removeVertex`. -/
lemma removeVertex_def (D : Digraph V) (j : V) :
    removeVertex D j = D.induce {v : V | v ≠ j} := rfl

/-- Adjacency characterization for `removeVertex`. -/
@[simp]
theorem removeVertex_adj (D : Digraph V) (j : V) (u v : {v : V // v ≠ j}) :
    (removeVertex D j).Adj u v ↔ D.Adj u.1 v.1 := by
  rw [removeVertex_def]
  exact Digraph.induce_adj

/-- Removing a vertex from an acyclic digraph preserves directed acyclicity. -/
theorem isAcyclic_removeVertex {D : Digraph V} (hD : D.IsAcyclic) (j : V) :
    (removeVertex D j).IsAcyclic := by
  rw [removeVertex_def]
  exact hD.induce {v : V | v ≠ j}

/-- If `j` has a unique path to `i` and `ℓ ≠ j` is another in-neighbor of `i`, then no ancestor `w`
of `ℓ` equals `j` or is reachable from `j`. -/
theorem HasUniquePath.not_reflTransGen_of_adj_inNeighbor {D : Digraph V} {j i : V}
    (h : HasUniquePath D j i) {ℓ : V} (hℓi : D.Adj ℓ i) (hℓj : ℓ ≠ j) {w : V}
    (hwℓ : Relation.ReflTransGen D.Adj w ℓ) :
    w ≠ j ∧ ¬ Relation.ReflTransGen D.Adj j w := by
  have hnot : ¬ Relation.ReflTransGen D.Adj j w :=
    fun hjw ↦ (hasUniquePath_iff.mp h).2 hℓi hℓj (hjw.trans hwℓ)
  exact ⟨fun hwj ↦ hnot (hwj ▸ .refl), hnot⟩

end RemoveVertex

section OrientedTreeIsolation
variable {V : Type*}

private lemma adj_toSimpleGraphInclusive_of_adj {D : Digraph V} (hloop : D.IsLoopless)
    {u w : V} (h : D.Adj u w) : D.toSimpleGraphInclusive.Adj u w := by
  rw [Digraph.toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  exact ⟨hloop.ne_of_adj h, .inl h⟩

private def arrowWalkToSimpleWalk {D : Digraph V} (hloop : D.IsLoopless) {x : V} :
    ∀ {y : V}, TauCeti.ArrowWalk D.AdjHom x y → D.toSimpleGraphInclusive.Walk x y
  | _, @Quiver.Path.nil _ .(_) _ => .nil
  | _, @Quiver.Path.cons _ .(_) _ _ _ p e =>
    (arrowWalkToSimpleWalk hloop p).concat (adj_toSimpleGraphInclusive_of_adj hloop e.down)

private lemma arrowWalkToSimpleWalk_support {D : Digraph V} (hloop : D.IsLoopless) {x : V} :
    ∀ {y : V} (p : TauCeti.ArrowWalk D.AdjHom x y),
      (arrowWalkToSimpleWalk hloop p).support = TauCeti.ArrowWalk.vertices (Q := D.AdjHom) p := by
  intro y p
  induction p with
  | nil => rfl
  | @cons u w p e ih =>
    have hcons :
        (arrowWalkToSimpleWalk hloop (TauCeti.ArrowWalk.cons p e)).support =
          ((arrowWalkToSimpleWalk hloop p).concat
            (adj_toSimpleGraphInclusive_of_adj hloop e.down)).support := rfl
    rw [hcons, SimpleGraph.Walk.support_concat, ih, TauCeti.ArrowWalk.vertices_cons,
      List.concat_eq_append]

private lemma exists_simplePath_of_isDirectedPathFromTo {D : Digraph V} (hloop : D.IsLoopless)
    {P : List V} {a b : V} (hP : D.IsDirectedPathFromTo P a b) :
    ∃ p : D.toSimpleGraphInclusive.Walk a b, p.IsPath ∧ p.support = P := by
  let l : {l : List V // l.IsChain D.Adj ∧ l.head? = some a ∧ l.getLast? = some b} :=
    ⟨P, hP.isDirectedPath.isChain, hP.head?_eq, hP.getLast?_eq⟩
  let q : TauCeti.ArrowWalk D.AdjHom a b := (Digraph.arrowWalkEquiv D a b).symm l
  have hq : q.vertices = P := Digraph.vertices_arrowWalkEquiv_symm_apply l
  let w := arrowWalkToSimpleWalk hloop q
  have hsupp : w.support = P := (arrowWalkToSimpleWalk_support hloop q).trans hq
  exact ⟨w, SimpleGraph.Walk.IsPath.mk' (hsupp ▸ hP.isDirectedPath.nodup), hsupp⟩

private lemma reflTransGen_of_isDirectedPathFromTo {D : Digraph V} {P : List V} {a b : V}
    (hP : D.IsDirectedPathFromTo P a b) : Relation.ReflTransGen D.Adj a b := by
  let l : {l : List V // l.IsChain D.Adj ∧ l.head? = some a ∧ l.getLast? = some b} :=
    ⟨P, hP.isDirectedPath.isChain, hP.head?_eq, hP.getLast?_eq⟩
  exact Digraph.nonempty_arrowWalk_iff_reflTransGen.mp
    ⟨(Digraph.arrowWalkEquiv D a b).symm l⟩

private lemma isDirectedPathFromTo_sublist {D : Digraph V} {P : List V} (hP : D.IsDirectedPath P)
    {i j : ℕ} (hij : i ≤ j) (hj : j < P.length) :
    D.IsDirectedPathFromTo ((P.drop i).take (j - i + 1)) (P[i]'(by omega)) (P[j]'hj) := by
  let Q := (P.drop i).take (j - i + 1)
  have hQpath : D.IsDirectedPath Q := (hP.drop (by omega)).take (by omega)
  have hQlen : Q.length = j - i + 1 := by
    simp only [Q, List.length_take, List.length_drop]
    omega
  have hhead : Q.head? = some (P[i]'(by omega)) := by
    rw [List.head?_eq_some_head hQpath.ne_nil, List.head_eq_getElem_zero]
    simp only [Q, List.getElem_take, List.getElem_drop, Nat.add_zero]
  have hlast : Q.getLast? = some (P[j]'hj) := by
    rw [List.getLast?_eq_some_getLast hQpath.ne_nil, List.getLast_eq_getElem]
    have hidx : i + (Q.length - 1) = j := by rw [hQlen]; omega
    have hQpos : 0 < Q.length := hQpath.length_pos
    have hget : Q[Q.length - 1]'(Nat.sub_lt hQpos Nat.one_pos) = P[j]'hj := by
      simp only [Q, List.getElem_take, List.getElem_drop]
      congr 1
    rw [hget]
  exact Digraph.isDirectedPathFromTo_iff.mpr ⟨hQpath, hhead, hlast⟩

/-- On a finite oriented tree `D`, every arc `(a, b)` extends to a directed path from `a` to some
sink `s` starting with `a :: b :: ...`. -/
theorem exists_directedPathFromTo_sink_of_adj [Finite V] {D : Digraph V} (htree : D.IsOrientedTree)
    {a b : V} (hab : D.Adj a b) :
    ∃ (s : V) (P : List V),
      D.IsSink s ∧ D.IsDirectedPathFromTo P a s ∧ ∃ rest, P = a :: b :: rest := by
  have hacyc : D.IsAcyclic := htree.isAcyclic
  obtain ⟨s, hs, hbs⟩ := exists_isSink_reachable hacyc b
  obtain ⟨q⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hbs
  let p : TauCeti.ArrowWalk D.AdjHom a s := ((TauCeti.ArrowWalk.nil a).cons ⟨hab⟩).comp q
  have hp_path : p.IsPath := hacyc.isPath_arrowWalk p
  have hnodup : p.vertices.Nodup := (TauCeti.ArrowWalk.isPath_def p).mp hp_path
  have hp_eq : p.vertices = a :: b :: q.arrows.map (fun e ↦ e.2.1) := by
    rw [TauCeti.ArrowWalk.vertices_nil_cons_comp,
      TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows]
  have hpath : D.IsDirectedPath p.vertices :=
    Digraph.isDirectedPath_iff.mpr ⟨by rw [hp_eq]; simp, hnodup, Digraph.isChain_vertices p⟩
  have hfromto : D.IsDirectedPathFromTo p.vertices a s :=
    Digraph.isDirectedPathFromTo_iff.mpr
      ⟨hpath, @Quiver.Path.vertices_head? V ⟨D.AdjHom⟩ a s p,
        TauCeti.ArrowWalk.vertices_getLast? p⟩
  exact ⟨s, p.vertices, hs, hfromto, q.arrows.map (fun e ↦ e.2.1), hp_eq⟩

/-- In an oriented tree `D`, if `(u, v)` is an arc entering a directed path `P` from outside `P`,
then `u` is not reachable from any vertex `z ∈ P`. -/
theorem isOrientedTree_not_reflTransGen_offPath {D : Digraph V} (htree : D.IsOrientedTree)
    {P : List V} (hP : D.IsDirectedPath P) {u v : V} (hv : v ∈ P) (huv : D.Adj u v) (hu : u ∉ P)
    {z : V} (hz : z ∈ P) : ¬ Relation.ReflTransGen D.Adj z u := by
  intro hzu
  have hfor := htree.isOrientedForest
  have hloop := hfor.isLoopless
  have hG := hfor.isAcyclic_toSimpleGraphInclusive
  have hacyc := htree.isAcyclic
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz
  obtain ⟨k, hk, hvk⟩ := List.getElem_of_mem hv
  have hp_zv : ∃ p : D.toSimpleGraphInclusive.Walk P[i] v,
      p.IsPath ∧ p.support ⊆ P := by
    by_cases hik : i ≤ k
    · obtain ⟨p, hp, hsupp⟩ :=
        exists_simplePath_of_isDirectedPathFromTo hloop (isDirectedPathFromTo_sublist hP hik hk)
      refine ⟨p.copy rfl hvk, by simpa using hp, fun w hw ↦ ?_⟩
      rw [SimpleGraph.Walk.support_copy, hsupp] at hw
      exact List.mem_of_mem_drop (List.mem_of_mem_take hw)
    · obtain ⟨p, hp, hsupp⟩ :=
        exists_simplePath_of_isDirectedPathFromTo hloop
          (isDirectedPathFromTo_sublist hP (by omega : k ≤ i) hi)
      refine ⟨(p.copy hvk rfl).reverse, by simpa using hp.reverse, fun w hw ↦ ?_⟩
      rw [SimpleGraph.Walk.support_reverse, List.mem_reverse,
        SimpleGraph.Walk.support_copy, hsupp] at hw
      exact List.mem_of_mem_drop (List.mem_of_mem_take hw)
  obtain ⟨p_zv, hp_zv, hsub_P⟩ := hp_zv
  obtain ⟨q_arr⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hzu
  have hq_path := hacyc.isPath_arrowWalk q_arr
  let w_q := arrowWalkToSimpleWalk hloop q_arr
  have hw_q_supp : w_q.support = q_arr.vertices := arrowWalkToSimpleWalk_support hloop q_arr
  have hw_q : w_q.IsPath :=
    SimpleGraph.Walk.IsPath.mk' (hw_q_supp ▸ (TauCeti.ArrowWalk.isPath_def q_arr).mp hq_path)
  have hu_not_supp : u ∉ p_zv.support := fun hmem ↦ hu (hsub_P hmem)
  have hv_mem_wq : v ∈ w_q.support :=
    hG.mem_support_of_ne_mem_support_of_adj_of_isPath hw_q hp_zv
      (adj_toSimpleGraphInclusive_of_adj hloop huv) hu_not_supp
  rw [hw_q_supp] at hv_mem_wq
  obtain ⟨_, q₂, -⟩ :=
    @Quiver.Path.exists_eq_comp_of_mem_vertices V ⟨D.AdjHom⟩ _ _ q_arr _ hv_mem_wq
  have hvu : Relation.ReflTransGen D.Adj v u := Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨q₂⟩
  exact not_adj_of_reflTransGen hacyc hvu huv

/-- In an oriented tree `D`, if a directed path `P` visits `v` at index `k` and `u ∈ P` has an arc
`D.Adj u v`, then `u` must immediately precede `v` on `P` (`0 < k ∧ P[k - 1]? = some u`). -/
theorem isOrientedTree_mem_path_adj_unique {D : Digraph V} (htree : D.IsOrientedTree)
    {P : List V} (hP : D.IsDirectedPath P) {k : ℕ} {v : V} (hk : P[k]? = some v) {u : V}
    (hu : u ∈ P) (huv : D.Adj u v) : 0 < k ∧ P[k - 1]? = some u := by
  have hfor := htree.isOrientedForest
  have hloop := hfor.isLoopless
  have hG := hfor.isAcyclic_toSimpleGraphInclusive
  have hacyc := htree.isAcyclic
  have hklt : k < P.length := (List.getElem?_eq_some_iff.mp hk).1
  have hvk : P[k]'hklt = v := (List.getElem?_eq_some_iff.mp hk).2
  obtain ⟨m, hm, hum⟩ := List.getElem_of_mem hu
  have hne : m ≠ k := by
    rintro rfl
    exact hloop.ne_of_adj huv (hum.symm.trans hvk)
  rcases Nat.lt_or_gt_of_ne hne with hmk | hkm
  · have hsub := isDirectedPathFromTo_sublist hP (by omega : m ≤ k) hklt
    obtain ⟨w, hw, hsupp⟩ := exists_simplePath_of_isDirectedPathFromTo hloop hsub
    have hadj : D.Adj P[m] P[k] := by rw [hum, hvk]; exact huv
    have hGadj := adj_toSimpleGraphInclusive_of_adj hloop hadj
    have hEq : w = hGadj.toWalk :=
      congrArg Subtype.val ((hG.subsingleton_path P[m] P[k]).elim ⟨w, hw⟩ ⟨_, hGadj.isPath_toWalk⟩)
    have hlen : w.support.length = 2 := by rw [hEq]; simp
    rw [hsupp, List.length_take, List.length_drop] at hlen
    have hm1 : m = k - 1 := by omega
    refine ⟨by omega, ?_⟩
    rw [← hm1, List.getElem?_eq_getElem hm, hum]
  · have hsub := isDirectedPathFromTo_sublist hP (by omega : k ≤ m) hm
    have hvu : Relation.ReflTransGen D.Adj v u := by
      simpa only [hvk, hum] using reflTransGen_of_isDirectedPathFromTo hsub
    exact (not_adj_of_reflTransGen hacyc hvu huv).elim

end OrientedTreeIsolation

section OrientedPathProps

/-- Every directed path graph `Digraph.orientedPath n` is directed-acyclic. -/
theorem isAcyclic_orientedPath (n : ℕ) : (Digraph.orientedPath n).IsAcyclic :=
  (Digraph.isRootedForest_orientedPath n).isAcyclic

/-- For `1 ≤ n`, the inclusive underlying simple graph of `Digraph.orientedPath n` is connected. -/
theorem connected_orientedPath {n : ℕ} (hn : 1 ≤ n) :
    (Digraph.orientedPath n).toSimpleGraphInclusive.Connected :=
  (Digraph.isRootedTree_orientedPath hn).isOrientedTree.connected_toSimpleGraphInclusive

/-- The final vertex `Fin.last n` is a sink of `Digraph.orientedPath (n + 1)`. -/
theorem isSink_orientedPath_last (n : ℕ) :
    (Digraph.orientedPath (n + 1)).IsSink (Fin.last n) :=
  (Digraph.isSink_orientedPath_iff (n + 1) (Fin.last n)).mpr (by simp)

/-- A vertex `i` of `Digraph.orientedPath (n + 1)` is a sink if and only if `i = Fin.last n`. -/
theorem isSink_orientedPath_iff_eq_last {n : ℕ} {i : Fin (n + 1)} :
    (Digraph.orientedPath (n + 1)).IsSink i ↔ i = Fin.last n := by
  rw [Digraph.isSink_orientedPath_iff, Fin.ext_iff, Fin.val_last]
  omega

/-- Vertex `0` has empty in-neighbor finset in `Digraph.orientedPath (n + 1)`. -/
theorem inNeighborFinset_orientedPath_zero (n : ℕ) :
    inNeighborFinset (Digraph.orientedPath (n + 1)) 0 = ∅ :=
  inNeighborFinset_eq_empty_iff_isSource.mpr ((Digraph.isSource_orientedPath_succ_iff n 0).mpr rfl)

/-- Every successor vertex `k.succ` in `Digraph.orientedPath (n + 1)` has unique in-neighbor
`k.castSucc`. -/
theorem inNeighborFinset_orientedPath_succ (n : ℕ) (k : Fin n) :
    inNeighborFinset (Digraph.orientedPath (n + 1)) k.succ = {k.castSucc} := by
  ext u
  rw [mem_inNeighborFinset_iff, Digraph.orientedPath_adj, Finset.mem_singleton, Fin.ext_iff,
    Fin.val_succ, Fin.val_castSucc]
  omega

end OrientedPathProps

end Papers.arxiv_2603_03943
