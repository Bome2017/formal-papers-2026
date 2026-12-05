module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sujoy Bhore, Jonathan Conroy, Arnold
   Filtser, "Dynamic Light Spanners in Doubling Metrics", arXiv:2603.23490,
   https://arxiv.org/abs/2603.23490. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Data.Finset.Card

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite Weighted Tree Geometry

Pure combinatorial primitives on finite weighted trees `(T, ω, w_e)` used in the unconditional
cluster-tree potential proof of the greedy spanner lightness theorem ([BLW19]) inside
`Papers.arxiv_2603_23490`:

* `treePath`, `pathVerts`, `subEdges`, `treeWeight`, `treeDist`: unique paths, subtree weights,
  and path-weight distances on a finite tree `T`.
* `IsTreeSubtree`, `treeComp`, `treeComps`: connected subtrees and component decomposition of any
  vertex subset `A ⊆ U` via path-closure.
* `projOnPath`, `topVert`, `IsAnc`, `desc`: nearest-vertex projection onto any subtree, unique
  shallowest ancestor of a nonempty subtree in a rooted tree, and antichain disjointness.
* `exists_first_ge_on_path`: first-threshold path prefix truncation under bounded vertex/edge
  weights.
* `exists_quotient_spanning_tree`: contracting any partition `𝒫` of `U` yields a spanning tree
  `ℱ_new ⊆ T.edgeFinset` of cross-block edges.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2603_23490

section TreeBasics

variable {U : Type*}

/-! ### Unique Paths and Subtree Weights -/

/-- The unique simple path between `u` and `v` in a tree `T`. -/
noncomputable def treePath {T : SimpleGraph U} (hT : T.IsTree) (u v : U) : T.Walk u v :=
  (hT.existsUnique_path u v).choose

theorem treePath_isPath {T : SimpleGraph U} (hT : T.IsTree) (u v : U) :
    (treePath hT u v).IsPath :=
  (hT.existsUnique_path u v).choose_spec.1

theorem treePath_unique {T : SimpleGraph U} (hT : T.IsTree) {u v : U}
    {p : T.Walk u v} (hp : p.IsPath) : p = treePath hT u v :=
  (hT.existsUnique_path u v).choose_spec.2 p hp

@[simp]
theorem treePath_self {T : SimpleGraph U} (hT : T.IsTree) (u : U) :
    treePath hT u u = SimpleGraph.Walk.nil :=
  (treePath_unique hT SimpleGraph.Walk.IsPath.nil).symm

theorem treePath_reverse {T : SimpleGraph U} (hT : T.IsTree) (u v : U) :
    (treePath hT u v).reverse = treePath hT v u :=
  treePath_unique hT (treePath_isPath hT u v).reverse

theorem treePath_takeUntil [DecidableEq U] {T : SimpleGraph U} (hT : T.IsTree) {u v x : U}
    (hx : x ∈ (treePath hT u v).support) :
    (treePath hT u v).takeUntil x hx = treePath hT u x :=
  treePath_unique hT ((treePath_isPath hT u v).takeUntil hx)

theorem treePath_dropUntil [DecidableEq U] {T : SimpleGraph U} (hT : T.IsTree) {u v x : U}
    (hx : x ∈ (treePath hT u v).support) :
    (treePath hT u v).dropUntil x hx = treePath hT x v :=
  treePath_unique hT ((treePath_isPath hT u v).dropUntil hx)

theorem treePath_append_of_mem {T : SimpleGraph U} (hT : T.IsTree) {u v x : U}
    (hx : x ∈ (treePath hT u v).support) :
    (treePath hT u x).append (treePath hT x v) = treePath hT u v := by
  classical
  rw [← treePath_takeUntil hT hx, ← treePath_dropUntil hT hx]
  exact SimpleGraph.Walk.take_spec (treePath hT u v) hx

theorem treePath_support_subset_walk {T : SimpleGraph U} (hT : T.IsTree) {u v : U}
    (q : T.Walk u v) : (treePath hT u v).support ⊆ q.support := by
  classical
  have heq : q.toPath.1 = treePath hT u v := treePath_unique hT q.toPath.2
  rw [← heq]
  exact SimpleGraph.Walk.support_toPath_subset_support q

theorem treePath_edges_subset_walk {T : SimpleGraph U} (hT : T.IsTree) {u v : U}
    (q : T.Walk u v) : ∀ e ∈ (treePath hT u v).edges, e ∈ q.edges := by
  classical
  have heq : q.toPath.1 = treePath hT u v := treePath_unique hT q.toPath.2
  intro e he
  rw [← heq] at he
  exact SimpleGraph.Walk.edges_toPath_subset_edges q he

/-- Appending two simple paths that share only their meeting vertex yields a simple path. -/
theorem isPath_append_of_inter_singleton {G : SimpleGraph U} {u v w : U}
    {p : G.Walk u v} {q : G.Walk v w} (hp : p.IsPath) (hq : q.IsPath)
    (hdisj : ∀ z ∈ p.support, z ∈ q.support → z = v) :
    (p.append q).IsPath := by
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append]
  have hnodup_p : p.support.Nodup := hp.support_nodup
  have hnodup_q : q.support.Nodup := hq.support_nodup
  have htail_nodup : q.support.tail.Nodup := by
    cases hqs : q.support with
    | nil => simp [SimpleGraph.Walk.support_ne_nil] at hqs
    | cons a t =>
      rw [hqs] at hnodup_q
      exact (List.nodup_cons.mp hnodup_q).2
  refine List.nodup_append.mpr ⟨hnodup_p, htail_nodup, fun z hzp y hyt hzy ↦ ?_⟩
  subst hzy
  have hzq : z ∈ q.support := List.mem_of_mem_tail hyt
  have hzv : z = v := hdisj z hzp hzq
  subst hzv
  have hcons : q.support = z :: q.support.tail := by
    cases q with
    | nil => simp
    | cons _ _ => simp
  rw [hcons] at hnodup_q
  exact (List.nodup_cons.mp hnodup_q).1 hyt

theorem treePath_append_eq {T : SimpleGraph U} (hT : T.IsTree) {u v w : U}
    (hdisj : ∀ z ∈ (treePath hT u v).support, z ∈ (treePath hT v w).support → z = v) :
    (treePath hT u v).append (treePath hT v w) = treePath hT u w :=
  treePath_unique hT
    (isPath_append_of_inter_singleton (treePath_isPath hT u v) (treePath_isPath hT v w) hdisj)

theorem treePath_length_lt_of_mem_ne {T : SimpleGraph U} (hT : T.IsTree) {u v x : U}
    (hx : x ∈ (treePath hT u v).support) (hne : x ≠ v) :
    (treePath hT u x).length < (treePath hT u v).length := by
  have hsplit := treePath_append_of_mem hT hx
  have hlen : (treePath hT u x).length + (treePath hT x v).length = (treePath hT u v).length := by
    rw [← SimpleGraph.Walk.length_append, hsplit]
  have hpos : 0 < (treePath hT x v).length := by
    cases hp : treePath hT x v with
    | nil => exact (hne rfl).elim
    | cons _ _ => simp
  omega

/-- Finite vertex set of the unique `u`–`v` path in `T`. -/
noncomputable def pathVerts {T : SimpleGraph U} (hT : T.IsTree) (u v : U) : Finset U := by
  classical
  exact (treePath hT u v).support.toFinset

@[simp]
theorem mem_pathVerts {T : SimpleGraph U} {hT : T.IsTree} {u v x : U} :
    x ∈ pathVerts hT u v ↔ x ∈ (treePath hT u v).support := by
  classical
  simp [pathVerts]

theorem left_mem_pathVerts {T : SimpleGraph U} (hT : T.IsTree) (u v : U) :
    u ∈ pathVerts hT u v :=
  mem_pathVerts.mpr (SimpleGraph.Walk.start_mem_support _)

theorem right_mem_pathVerts {T : SimpleGraph U} (hT : T.IsTree) (u v : U) :
    v ∈ pathVerts hT u v :=
  mem_pathVerts.mpr (SimpleGraph.Walk.end_mem_support _)

theorem pathVerts_comm {T : SimpleGraph U} (hT : T.IsTree) (u v : U) :
    pathVerts hT u v = pathVerts hT v u := by
  ext x
  rw [mem_pathVerts, mem_pathVerts, ← treePath_reverse hT u v, SimpleGraph.Walk.support_reverse,
    List.mem_reverse]

theorem pathVerts_self {T : SimpleGraph U} (hT : T.IsTree) (u : U) :
    pathVerts hT u u = {u} := by
  ext x
  simp [pathVerts]

theorem pathVerts_subset_union [DecidableEq U] {T : SimpleGraph U} (hT : T.IsTree) (u v w : U) :
    pathVerts hT u w ⊆ pathVerts hT u v ∪ pathVerts hT v w := by
  intro x hx
  rw [mem_pathVerts] at hx
  have hsub := treePath_support_subset_walk hT ((treePath hT u v).append (treePath hT v w)) hx
  rw [SimpleGraph.Walk.mem_support_append_iff] at hsub
  rw [Finset.mem_union, mem_pathVerts, mem_pathVerts]
  exact hsub

theorem pathVerts_subset_of_mem {T : SimpleGraph U} (hT : T.IsTree) {u v x : U}
    (hx : x ∈ pathVerts hT u v) : pathVerts hT u x ⊆ pathVerts hT u v := by
  intro y hy
  rw [mem_pathVerts] at hx hy ⊢
  have hsplit := treePath_append_of_mem hT hx
  rw [← hsplit, SimpleGraph.Walk.mem_support_append_iff]
  exact Or.inl hy

/-- Edges of `T` whose endpoints both lie in `A`. -/
noncomputable def subEdges (T : SimpleGraph U) (A : Finset U) : Finset (Sym2 U) := by
  classical
  exact ((A ×ˢ A).image fun p ↦ s(p.1, p.2)).filter fun e ↦ e ∈ T.edgeSet

theorem mem_subEdges {T : SimpleGraph U} {A : Finset U} {e : Sym2 U} :
    e ∈ subEdges T A ↔ e ∈ T.edgeSet ∧ ∀ x ∈ e, x ∈ A := by
  classical
  unfold subEdges
  rw [Finset.mem_filter, Finset.mem_image]
  constructor
  · rintro ⟨⟨⟨a, b⟩, hab, rfl⟩, heT⟩
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
    refine ⟨heT, fun x hx ↦ ?_⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption
  · rintro ⟨heT, hmem⟩
    induction e using Sym2.ind with
    | _ a b =>
      refine ⟨⟨(a, b), Finset.mem_product.mpr
        ⟨hmem a (Sym2.mem_mk_left a b), hmem b (Sym2.mem_mk_right a b)⟩, rfl⟩, heT⟩

theorem subEdges_mono {T : SimpleGraph U} {A B : Finset U} (h : A ⊆ B) :
    subEdges T A ⊆ subEdges T B := by
  intro e he
  rw [mem_subEdges] at he ⊢
  exact ⟨he.1, fun x hx ↦ h (he.2 x hx)⟩

theorem subEdges_disjoint {T : SimpleGraph U} {A B : Finset U} (h : Disjoint A B) :
    Disjoint (subEdges T A) (subEdges T B) := by
  refine Finset.disjoint_left.mpr fun e heA heB ↦ ?_
  rw [mem_subEdges] at heA heB
  induction e using Sym2.ind with
  | _ u v =>
    exact Finset.disjoint_left.mp h (heA.2 u (Sym2.mem_mk_left u v))
      (heB.2 u (Sym2.mem_mk_left u v))

theorem subEdges_singleton {T : SimpleGraph U} (u : U) : subEdges T {u} = ∅ := by
  ext e
  simp only [mem_subEdges, Finset.notMem_empty, iff_false]
  rintro ⟨heT, hmem⟩
  induction e using Sym2.ind with
  | _ a b =>
    have ha : a = u := Finset.mem_singleton.mp (hmem a (Sym2.mem_mk_left a b))
    have hb : b = u := Finset.mem_singleton.mp (hmem b (Sym2.mem_mk_right a b))
    rw [ha, hb] at heT
    exact T.loopless.irrefl u (T.mem_edgeSet.mp heT)

/-- The edges of `T` inside `pathVerts hT u v` are precisely the edges of `treePath hT u v`. -/
theorem subEdges_pathVerts [DecidableEq U] {T : SimpleGraph U} (hT : T.IsTree) (u v : U) :
    subEdges T (pathVerts hT u v) = (treePath hT u v).edges.toFinset := by
  ext e
  rw [mem_subEdges, List.mem_toFinset]
  constructor
  · rintro ⟨heT, hmem⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hadj : T.Adj a b := T.mem_edgeSet.mp heT
      have ha : a ∈ (treePath hT u v).support :=
        mem_pathVerts.mp (hmem a (Sym2.mem_mk_left a b))
      have hb : b ∈ (treePath hT u v).support :=
        mem_pathVerts.mp (hmem b (Sym2.mem_mk_right a b))
      have hab_path : treePath hT a b = hadj.toWalk :=
        (treePath_unique hT (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
          (by simpa using hadj.ne))).symm
      have hedge_mem : s(a, b) ∈ (treePath hT a b).edges := by
        rw [hab_path]; simp
      have hsplit_a := treePath_append_of_mem hT ha
      have hmid : b ∈ (treePath hT u a).support ∨ b ∈ (treePath hT a v).support := by
        rw [← hsplit_a, SimpleGraph.Walk.mem_support_append_iff] at hb
        exact hb
      rcases hmid with hb1 | hb2
      · have hrev : s(b, a) ∈ (treePath hT b a).edges := by
          rw [← treePath_reverse hT a b, SimpleGraph.Walk.edges_reverse, List.mem_reverse,
            Sym2.eq_swap]
          exact hedge_mem
        have hdrop := treePath_append_of_mem hT hb1
        have h1 : s(b, a) ∈ (treePath hT u a).edges := by
          rw [← hdrop, SimpleGraph.Walk.edges_append]
          exact List.mem_append_right _ hrev
        have h2 : s(b, a) ∈ (treePath hT u v).edges := by
          rw [← hsplit_a, SimpleGraph.Walk.edges_append]
          exact List.mem_append_left _ h1
        rwa [Sym2.eq_swap] at h2
      · have htake := treePath_append_of_mem hT hb2
        have h1 : s(a, b) ∈ (treePath hT a v).edges := by
          rw [← htake, SimpleGraph.Walk.edges_append]
          exact List.mem_append_left _ hedge_mem
        rw [← hsplit_a, SimpleGraph.Walk.edges_append]
        exact List.mem_append_right _ h1
  · intro he
    refine ⟨(treePath hT u v).edges_subset_edgeSet he, fun x hx ↦ ?_⟩
    rw [mem_pathVerts]
    induction e using Sym2.ind with
    | _ a b =>
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact SimpleGraph.Walk.fst_mem_support_of_mem_edges _ he
      · exact SimpleGraph.Walk.snd_mem_support_of_mem_edges _ he

/-- Total vertex + internal-edge weight `W(A)` of a vertex subset `A ⊆ U`. -/
noncomputable def treeWeight (T : SimpleGraph U) (ω : U → ℝ) (w_e : Sym2 U → ℝ)
    (A : Finset U) : ℝ :=
  ∑ u ∈ A, ω u + ∑ e ∈ subEdges T A, w_e e

theorem treeWeight_nonneg {T : SimpleGraph U} {ω : U → ℝ} {w_e : Sym2 U → ℝ}
    (hω : ∀ u, 0 ≤ ω u) (hw : ∀ e ∈ T.edgeSet, 0 ≤ w_e e) (A : Finset U) :
    0 ≤ treeWeight T ω w_e A := by
  refine add_nonneg (Finset.sum_nonneg fun u _ ↦ hω u) (Finset.sum_nonneg fun e he ↦ ?_)
  exact hw e (mem_subEdges.mp he).1

theorem treeWeight_singleton {T : SimpleGraph U} (ω : U → ℝ) (w_e : Sym2 U → ℝ) (u : U) :
    treeWeight T ω w_e {u} = ω u := by
  simp [treeWeight, subEdges_singleton]

theorem treeWeight_mono {T : SimpleGraph U} {ω : U → ℝ} {w_e : Sym2 U → ℝ}
    (hω : ∀ u, 0 ≤ ω u) (hw : ∀ e ∈ T.edgeSet, 0 ≤ w_e e)
    {A B : Finset U} (hAB : A ⊆ B) :
    treeWeight T ω w_e A ≤ treeWeight T ω w_e B := by
  refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg hAB fun u _ _ ↦ hω u) ?_
  exact Finset.sum_le_sum_of_subset_of_nonneg (subEdges_mono hAB) fun e he _ ↦
    hw e (mem_subEdges.mp he).1

theorem treeWeight_union_ge_of_disjoint [DecidableEq U] {T : SimpleGraph U}
    {ω : U → ℝ} {w_e : Sym2 U → ℝ}
    (hw : ∀ e ∈ T.edgeSet, 0 ≤ w_e e) {A B : Finset U} (hdisj : Disjoint A B) :
    treeWeight T ω w_e A + treeWeight T ω w_e B ≤ treeWeight T ω w_e (A ∪ B) := by
  classical
  unfold treeWeight
  rw [Finset.sum_union hdisj]
  have hsub : subEdges T A ∪ subEdges T B ⊆ subEdges T (A ∪ B) :=
    Finset.union_subset (subEdges_mono Finset.subset_union_left)
      (subEdges_mono Finset.subset_union_right)
  have hsum : ∑ e ∈ subEdges T A, w_e e + ∑ e ∈ subEdges T B, w_e e ≤
      ∑ e ∈ subEdges T (A ∪ B), w_e e := by
    rw [← Finset.sum_union (subEdges_disjoint hdisj)]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun e he _ ↦ hw e (mem_subEdges.mp he).1
  linarith

theorem sum_treeWeight_le_of_pairwiseDisjoint {ι : Type*} {T : SimpleGraph U}
    {ω : U → ℝ} {w_e : Sym2 U → ℝ} (hω : ∀ u, 0 ≤ ω u) (hw : ∀ e ∈ T.edgeSet, 0 ≤ w_e e)
    {I : Finset ι} {f : ι → Finset U} {B : Finset U}
    (hdisj : (I : Set ι).PairwiseDisjoint f) (hsub : ∀ i ∈ I, f i ⊆ B) :
    ∑ i ∈ I, treeWeight T ω w_e (f i) ≤ treeWeight T ω w_e B := by
  classical
  unfold treeWeight
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [← Finset.sum_biUnion hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.mpr hsub)
      fun u _ _ ↦ hω u
  · have hdisj_e : (I : Set ι).PairwiseDisjoint (fun i ↦ subEdges T (f i)) :=
      fun i hi j hj hij ↦ subEdges_disjoint (hdisj hi hj hij)
    rw [← Finset.sum_biUnion hdisj_e]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.biUnion_subset.mpr fun i hi ↦ subEdges_mono (hsub i hi))
      fun e he _ ↦ hw e (mem_subEdges.mp he).1

/-- Weighted tree distance `treeDist hT ω w_e u v := W(pathVerts hT u v)`, including endpoint
cluster weights `ω u` and `ω v`. -/
noncomputable def treeDist {T : SimpleGraph U} (hT : T.IsTree) (ω : U → ℝ) (w_e : Sym2 U → ℝ)
    (u v : U) : ℝ :=
  treeWeight T ω w_e (pathVerts hT u v)

theorem treeDist_self {T : SimpleGraph U} (hT : T.IsTree) (ω : U → ℝ) (w_e : Sym2 U → ℝ) (u : U) :
    treeDist hT ω w_e u u = ω u := by
  rw [treeDist, pathVerts_self, treeWeight_singleton]

theorem treeDist_comm {T : SimpleGraph U} (hT : T.IsTree) (ω : U → ℝ) (w_e : Sym2 U → ℝ)
    (u v : U) : treeDist hT ω w_e u v = treeDist hT ω w_e v u := by
  rw [treeDist, treeDist, pathVerts_comm]

theorem treeDist_nonneg {T : SimpleGraph U} (hT : T.IsTree) {ω : U → ℝ} {w_e : Sym2 U → ℝ}
    (hω : ∀ u, 0 ≤ ω u) (hw : ∀ e ∈ T.edgeSet, 0 ≤ w_e e) (u v : U) :
    0 ≤ treeDist hT ω w_e u v :=
  treeWeight_nonneg hω hw _

theorem treeDist_eq_walk_sum {T : SimpleGraph U} (hT : T.IsTree) (ω : U → ℝ) (w_e : Sym2 U → ℝ)
    (u v : U) :
    treeDist hT ω w_e u v =
      ((treePath hT u v).support.map ω).sum + ((treePath hT u v).edges.map w_e).sum := by
  classical
  unfold treeDist treeWeight
  rw [subEdges_pathVerts, pathVerts]
  have h1 := List.sum_toFinset ω (treePath_isPath hT u v).support_nodup
  have h2 := List.sum_toFinset w_e (treePath_isPath hT u v).edges_nodup
  rw [h1, h2]

theorem treeDist_le_treeWeight {T : SimpleGraph U} (hT : T.IsTree) {ω : U → ℝ} {w_e : Sym2 U → ℝ}
    (hω : ∀ u, 0 ≤ ω u) (hw : ∀ e ∈ T.edgeSet, 0 ≤ w_e e) {A : Finset U} {u v : U}
    (hsub : pathVerts hT u v ⊆ A) :
    treeDist hT ω w_e u v ≤ treeWeight T ω w_e A :=
  treeWeight_mono hω hw hsub

theorem treeDist_mono_mem {T : SimpleGraph U} (hT : T.IsTree) {ω : U → ℝ} {w_e : Sym2 U → ℝ}
    (hω : ∀ u, 0 ≤ ω u) (hw : ∀ e ∈ T.edgeSet, 0 ≤ w_e e) {u v x : U}
    (hx : x ∈ pathVerts hT u v) :
    treeDist hT ω w_e u x ≤ treeDist hT ω w_e u v :=
  treeWeight_mono hω hw (pathVerts_subset_of_mem hT hx)

theorem treeDist_split {T : SimpleGraph U} (hT : T.IsTree) (ω : U → ℝ) (w_e : Sym2 U → ℝ)
    {u v x : U} (hx : x ∈ pathVerts hT u v) :
    treeDist hT ω w_e u v + ω x = treeDist hT ω w_e u x + treeDist hT ω w_e x v := by
  rw [treeDist_eq_walk_sum, treeDist_eq_walk_sum, treeDist_eq_walk_sum]
  have hsplit := treePath_append_of_mem hT (mem_pathVerts.mp hx)
  rw [← hsplit, SimpleGraph.Walk.support_append, SimpleGraph.Walk.edges_append,
    List.map_append, List.sum_append, List.map_append, List.sum_append]
  have hcons : (treePath hT x v).support = x :: (treePath hT x v).support.tail := by
    cases treePath hT x v <;> simp
  have hv_eq : ((treePath hT x v).support.map ω).sum =
      ω x + ((treePath hT x v).support.tail.map ω).sum := by
    calc
      ((treePath hT x v).support.map ω).sum
          = ((x :: (treePath hT x v).support.tail).map ω).sum :=
        congrArg (fun l ↦ (l.map ω).sum) hcons
      _ = ω x + ((treePath hT x v).support.tail.map ω).sum := by
        rw [List.map_cons, List.sum_cons]
  linarith

theorem treeDist_triangle {T : SimpleGraph U} (hT : T.IsTree) {ω : U → ℝ} {w_e : Sym2 U → ℝ}
    (hω : ∀ u, 0 ≤ ω u) (hw : ∀ e ∈ T.edgeSet, 0 ≤ w_e e) (u v z : U) :
    treeDist hT ω w_e u z ≤ treeDist hT ω w_e u v + treeDist hT ω w_e v z := by
  classical
  unfold treeDist treeWeight
  have hsub_v : pathVerts hT u z ⊆ pathVerts hT u v ∪ pathVerts hT v z :=
    pathVerts_subset_union hT u v z
  have hsum_v : ∑ x ∈ pathVerts hT u z, ω x ≤
      ∑ x ∈ pathVerts hT u v, ω x + ∑ x ∈ pathVerts hT v z, ω x := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub_v fun x _ _ ↦ hω x
    have h2 : ∑ x ∈ pathVerts hT u v ∪ pathVerts hT v z, ω x ≤
        ∑ x ∈ pathVerts hT u v, ω x + ∑ x ∈ pathVerts hT v z, ω x := by
      rw [← Finset.sum_union_inter]
      have hinter : 0 ≤ ∑ x ∈ pathVerts hT u v ∩ pathVerts hT v z, ω x :=
        Finset.sum_nonneg fun x _ ↦ hω x
      linarith
    exact h1.trans h2
  have hsub_e : subEdges T (pathVerts hT u z) ⊆
      subEdges T (pathVerts hT u v) ∪ subEdges T (pathVerts hT v z) := by
    intro e he
    rw [subEdges_pathVerts, List.mem_toFinset] at he
    have he' := treePath_edges_subset_walk hT ((treePath hT u v).append (treePath hT v z)) e he
    rw [SimpleGraph.Walk.edges_append, List.mem_append] at he'
    rw [Finset.mem_union, subEdges_pathVerts, subEdges_pathVerts,
      List.mem_toFinset, List.mem_toFinset]
    exact he'
  have hsum_e : ∑ e ∈ subEdges T (pathVerts hT u z), w_e e ≤
      ∑ e ∈ subEdges T (pathVerts hT u v), w_e e +
        ∑ e ∈ subEdges T (pathVerts hT v z), w_e e := by
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub_e fun e he _ ↦ by
      rcases Finset.mem_union.mp he with h | h <;> exact hw e (mem_subEdges.mp h).1
    have h2 : ∑ e ∈ subEdges T (pathVerts hT u v) ∪ subEdges T (pathVerts hT v z), w_e e ≤
        ∑ e ∈ subEdges T (pathVerts hT u v), w_e e +
          ∑ e ∈ subEdges T (pathVerts hT v z), w_e e := by
      rw [← Finset.sum_union_inter]
      have hinter : 0 ≤ ∑ e ∈ subEdges T (pathVerts hT u v) ∩ subEdges T (pathVerts hT v z),
          w_e e :=
        Finset.sum_nonneg fun e he ↦ hw e (mem_subEdges.mp (Finset.mem_inter.mp he).1).1
      linarith
    exact h1.trans h2
  linarith

theorem treeDist_adj {T : SimpleGraph U} (hT : T.IsTree) (ω : U → ℝ) (w_e : Sym2 U → ℝ)
    {a b : U} (hab : T.Adj a b) :
    treeDist hT ω w_e a b = ω a + ω b + w_e s(a, b) := by
  have hp : treePath hT a b = hab.toWalk :=
    (treePath_unique hT (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
      (by simpa using hab.ne))).symm
  rw [treeDist_eq_walk_sum, hp]
  simp [SimpleGraph.Adj.toWalk]

theorem treeDist_step_le {T : SimpleGraph U} (hT : T.IsTree) {ω : U → ℝ} {w_e : Sym2 U → ℝ}
    (hω : ∀ u, 0 ≤ ω u) (hw : ∀ e ∈ T.edgeSet, 0 ≤ w_e e) (u : U) {a b : U} (hab : T.Adj a b) :
    treeDist hT ω w_e u b ≤ treeDist hT ω w_e u a + w_e s(a, b) + ω b := by
  by_cases hmem : b ∈ pathVerts hT u a
  · have hle := treeDist_mono_mem hT hω hw hmem
    have h1 := hw s(a, b) (T.mem_edgeSet.mpr hab)
    have h2 := hω b
    linarith
  · have hdisj : ∀ z ∈ (treePath hT u a).support, z ∈ (treePath hT a b).support → z = a := by
      have hp : treePath hT a b = hab.toWalk :=
        (treePath_unique hT (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
          (by simpa using hab.ne))).symm
      rw [hp]
      intro z hzu hzab
      simp only [SimpleGraph.Adj.toWalk, SimpleGraph.Walk.support_cons,
        SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzab
      rcases hzab with rfl | rfl
      · rfl
      · exact (hmem (mem_pathVerts.mpr hzu)).elim
    have ha_mem : a ∈ pathVerts hT u b := by
      rw [mem_pathVerts, ← treePath_append_eq hT hdisj, SimpleGraph.Walk.mem_support_append_iff]
      exact Or.inl (SimpleGraph.Walk.end_mem_support _)
    have hsplit := treeDist_split hT ω w_e ha_mem
    rw [treeDist_adj hT ω w_e hab] at hsplit
    linarith

/-! ### Path Prefix Truncation -/

/-- **First-threshold path prefix lemma**: if `0 ≤ ω, w_e ≤ δ`, `δ ≤ R`, and
`R ≤ treeDist u v`, there is a vertex `z ∈ pathVerts u v` with `R ≤ treeDist u z ≤ R + 2δ`
and `treeDist u y < R` for every strict prefix vertex `y ∈ pathVerts u z \ {z}`. -/
theorem exists_first_ge_on_path {T : SimpleGraph U} (hT : T.IsTree)
    {ω : U → ℝ} {w_e : Sym2 U → ℝ} {δ R : ℝ}
    (hω0 : ∀ u, 0 ≤ ω u) (hωδ : ∀ u, ω u ≤ δ)
    (hw0 : ∀ e ∈ T.edgeSet, 0 ≤ w_e e) (hwδ : ∀ e ∈ T.edgeSet, w_e e ≤ δ)
    (hδR : δ ≤ R) {u v : U} (hR : R ≤ treeDist hT ω w_e u v) :
    ∃ z ∈ pathVerts hT u v,
      R ≤ treeDist hT ω w_e u z ∧
      treeDist hT ω w_e u z ≤ R + 2 * δ ∧
      ∀ y ∈ pathVerts hT u z, y ≠ z → treeDist hT ω w_e u y < R := by
  classical
  let S : Finset U := (pathVerts hT u v).filter fun z ↦ R ≤ treeDist hT ω w_e u z
  have hSne : S.Nonempty := ⟨v, Finset.mem_filter.mpr ⟨right_mem_pathVerts hT u v, hR⟩⟩
  obtain ⟨z, hzS, hz_min⟩ := Finset.exists_min_image S (fun x ↦ (treePath hT u x).length) hSne
  obtain ⟨hz_path, hz_ge⟩ := Finset.mem_filter.mp hzS
  have hstrict : ∀ y ∈ pathVerts hT u z, y ≠ z → treeDist hT ω w_e u y < R := by
    intro y hy hne
    by_contra hge
    push Not at hge
    have hy_in : y ∈ S :=
      Finset.mem_filter.mpr ⟨pathVerts_subset_of_mem hT hz_path hy, hge⟩
    have hle := hz_min y hy_in
    have hlt := treePath_length_lt_of_mem_ne hT (mem_pathVerts.mp hy) hne
    omega
  refine ⟨z, hz_path, hz_ge, ?_, hstrict⟩
  by_cases hzu : z = u
  · subst hzu
    rw [treeDist_self]
    have := hωδ z
    have hδ0 : 0 ≤ δ := (hω0 z).trans (hωδ z)
    linarith
  · cases hrev : treePath hT z u with
    | nil => exact (hzu rfl).elim
    | cons hadj q =>
      rename_i a
      have ha_mem : a ∈ pathVerts hT u z := by
        rw [pathVerts_comm, mem_pathVerts, hrev]
        exact List.mem_cons_of_mem z (SimpleGraph.Walk.start_mem_support q)
      have ha_lt : treeDist hT ω w_e u a < R := hstrict a ha_mem hadj.ne.symm
      have hstep := treeDist_step_le hT hω0 hw0 u hadj.symm
      have hwa : w_e s(a, z) ≤ δ := hwδ s(a, z) (T.mem_edgeSet.mpr hadj.symm)
      have hwz : ω z ≤ δ := hωδ z
      linarith

/-! ### Subtrees, Connected Components, Projections, and Rooted Trees -/

/-- A vertex subset `S ⊆ U` is a subtree of `T` iff it is closed under unique tree paths. -/
@[expose] def IsTreeSubtree {T : SimpleGraph U} (hT : T.IsTree) (S : Finset U) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, pathVerts hT a b ⊆ S

theorem isTreeSubtree_pathVerts {T : SimpleGraph U} (hT : T.IsTree) (u v : U) :
    IsTreeSubtree hT (pathVerts hT u v) := by
  classical
  intro a ha b hb z hz
  have h1 : pathVerts hT a b ⊆ pathVerts hT a u ∪ pathVerts hT u b :=
    pathVerts_subset_union hT a u b
  have h2 := h1 hz
  rw [Finset.mem_union, pathVerts_comm hT a u] at h2
  rcases h2 with hza | hzb
  · exact pathVerts_subset_of_mem hT ha hza
  · exact pathVerts_subset_of_mem hT hb hzb

/-- Connected component of `x` inside `A ⊆ U` in the tree `T`. -/
noncomputable def treeComp {T : SimpleGraph U} (hT : T.IsTree) (A : Finset U) (x : U) : Finset U :=
  by
    classical
    exact A.filter fun y ↦ pathVerts hT x y ⊆ A

theorem mem_treeComp {T : SimpleGraph U} {hT : T.IsTree} {A : Finset U} {x y : U} :
    y ∈ treeComp hT A x ↔ y ∈ A ∧ pathVerts hT x y ⊆ A := by
  classical
  simp [treeComp]

theorem self_mem_treeComp {T : SimpleGraph U} (hT : T.IsTree) {A : Finset U} {x : U}
    (hx : x ∈ A) : x ∈ treeComp hT A x :=
  mem_treeComp.mpr ⟨hx, by rw [pathVerts_self]; exact Finset.singleton_subset_iff.mpr hx⟩

theorem treeComp_subset {T : SimpleGraph U} (hT : T.IsTree) (A : Finset U) (x : U) :
    treeComp hT A x ⊆ A :=
  fun _ hy ↦ (mem_treeComp.mp hy).1

theorem treeComp_symm {T : SimpleGraph U} (hT : T.IsTree) {A : Finset U} {x y : U}
    (hx : x ∈ A) (hy : y ∈ treeComp hT A x) : x ∈ treeComp hT A y := by
  rw [mem_treeComp] at hy ⊢
  rw [pathVerts_comm]
  exact ⟨hx, hy.2⟩

theorem treeComp_eq_of_mem {T : SimpleGraph U} (hT : T.IsTree) {A : Finset U} {x y : U}
    (hy : y ∈ treeComp hT A x) : treeComp hT A y = treeComp hT A x := by
  classical
  obtain ⟨hyA, hxy⟩ := mem_treeComp.mp hy
  ext z
  rw [mem_treeComp, mem_treeComp]
  constructor
  · rintro ⟨hzA, hyz⟩
    refine ⟨hzA, (pathVerts_subset_union hT x y z).trans (Finset.union_subset hxy hyz)⟩
  · rintro ⟨hzA, hxz⟩
    rw [pathVerts_comm] at hxy
    refine ⟨hzA, (pathVerts_subset_union hT y x z).trans (Finset.union_subset hxy hxz)⟩

theorem treeComp_isTreeSubtree {T : SimpleGraph U} (hT : T.IsTree) (A : Finset U) (x : U) :
    IsTreeSubtree hT (treeComp hT A x) := by
  intro a ha b hb z hz
  have hca : treeComp hT A a = treeComp hT A x := treeComp_eq_of_mem hT ha
  have hb' : b ∈ treeComp hT A a := by rwa [hca]
  have hab : pathVerts hT a b ⊆ A := (mem_treeComp.mp hb').2
  have hzA : z ∈ A := hab hz
  have haz : pathVerts hT a z ⊆ A := (pathVerts_subset_of_mem hT hz).trans hab
  rw [← hca]
  exact mem_treeComp.mpr ⟨hzA, haz⟩

theorem treeComp_adj_mem {T : SimpleGraph U} (hT : T.IsTree) {A : Finset U} {x a b : U}
    (ha : a ∈ treeComp hT A x) (hbA : b ∈ A) (hab : T.Adj a b) :
    b ∈ treeComp hT A x := by
  classical
  obtain ⟨_, hxa⟩ := mem_treeComp.mp ha
  refine mem_treeComp.mpr ⟨hbA, ?_⟩
  have hp : pathVerts hT a b = {a, b} := by
    have hwalk : treePath hT a b = hab.toWalk :=
      (treePath_unique hT (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
        (by simpa using hab.ne))).symm
    ext z
    simp [pathVerts, hwalk, SimpleGraph.Adj.toWalk]
  refine (pathVerts_subset_union hT x a b).trans (Finset.union_subset hxa ?_)
  rw [hp]
  intro z hz
  rcases Finset.mem_insert.mp hz with rfl | hz'
  · exact (mem_treeComp.mp ha).1
  · rw [Finset.mem_singleton.mp hz']; exact hbA

theorem treeComp_disjoint_of_ne {T : SimpleGraph U} (hT : T.IsTree) {A : Finset U} {x y : U}
    (hne : treeComp hT A x ≠ treeComp hT A y) :
    Disjoint (treeComp hT A x) (treeComp hT A y) := by
  refine Finset.disjoint_left.mpr fun z hzx hzy ↦ hne ?_
  rw [← treeComp_eq_of_mem hT hzx, treeComp_eq_of_mem hT hzy]

theorem treeComp_eq_of_isTreeSubtree {T : SimpleGraph U} (hT : T.IsTree) {S : Finset U}
    (hS : IsTreeSubtree hT S) {x : U} (hx : x ∈ S) : treeComp hT S x = S := by
  ext y
  rw [mem_treeComp]
  exact ⟨fun h ↦ h.1, fun hy ↦ ⟨hy, hS x hx y hy⟩⟩

/-- The finite set of connected components of `A ⊆ U` in `T`. -/
noncomputable def treeComps {T : SimpleGraph U} (hT : T.IsTree) (A : Finset U) :
    Finset (Finset U) := by
  classical
  exact A.image (treeComp hT A)

theorem mem_treeComps_nonempty {T : SimpleGraph U} (hT : T.IsTree) {A K : Finset U}
    (hK : K ∈ treeComps hT A) : K.Nonempty := by
  classical
  obtain ⟨x, hxA, rfl⟩ := Finset.mem_image.mp hK
  exact ⟨x, self_mem_treeComp hT hxA⟩

theorem mem_treeComps_subset {T : SimpleGraph U} (hT : T.IsTree) {A K : Finset U}
    (hK : K ∈ treeComps hT A) : K ⊆ A := by
  classical
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hK
  exact treeComp_subset hT A x

theorem mem_treeComps_isTreeSubtree {T : SimpleGraph U} (hT : T.IsTree) {A K : Finset U}
    (hK : K ∈ treeComps hT A) : IsTreeSubtree hT K := by
  classical
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hK
  exact treeComp_isTreeSubtree hT A x

theorem treeComps_pairwiseDisjoint {T : SimpleGraph U} (hT : T.IsTree) (A : Finset U) :
    (treeComps hT A : Set (Finset U)).PairwiseDisjoint id := by
  classical
  intro K₁ hK₁ K₂ hK₂ hne
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hK₁)
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hK₂)
  exact treeComp_disjoint_of_ne hT hne

theorem mem_treeComps {T : SimpleGraph U} {hT : T.IsTree} {A K : Finset U} :
    K ∈ treeComps hT A ↔ ∃ x ∈ A, treeComp hT A x = K := by
  classical
  simp [treeComps]

theorem biUnion_treeComps [DecidableEq U] {T : SimpleGraph U} (hT : T.IsTree) (A : Finset U) :
    (treeComps hT A).biUnion id = A := by
  ext x
  simp only [Finset.mem_biUnion, id_eq]
  constructor
  · rintro ⟨K, hK, hxK⟩
    exact mem_treeComps_subset hT hK hxK
  · intro hxA
    exact ⟨treeComp hT A x, mem_treeComps.mpr ⟨x, hxA, rfl⟩, self_mem_treeComp hT hxA⟩

theorem mem_treeComps_eq_of_mem {T : SimpleGraph U} (hT : T.IsTree) {A K : Finset U}
    (hK : K ∈ treeComps hT A) {x : U} (hx : x ∈ K) : K = treeComp hT A x := by
  classical
  obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hK
  exact (treeComp_eq_of_mem hT hx).symm

/-- **Projection onto a nonempty subtree**: for any nonempty subtree `S` and any `u : U`, there is
a unique vertex `p ∈ S` lying on `treePath u w` for every `w ∈ S`. -/
theorem exists_proj_onto_subtree {T : SimpleGraph U} (hT : T.IsTree) {S : Finset U}
    (hS : IsTreeSubtree hT S) (hSne : S.Nonempty) (u : U) :
    ∃ p ∈ S, ∀ w ∈ S, p ∈ pathVerts hT u w := by
  obtain ⟨p, hpS, hp_min⟩ := Finset.exists_min_image S (fun x ↦ (treePath hT u x).length) hSne
  refine ⟨p, hpS, fun w hwS ↦ ?_⟩
  have hdisj : ∀ z ∈ (treePath hT u p).support, z ∈ (treePath hT p w).support → z = p := by
    intro z hzp hzw
    by_contra hne
    have hzS : z ∈ S := hS p hpS w hwS (mem_pathVerts.mpr hzw)
    have hlt := treePath_length_lt_of_mem_ne hT hzp hne
    have hle := hp_min z hzS
    omega
  rw [mem_pathVerts, ← treePath_append_eq hT hdisj, SimpleGraph.Walk.mem_support_append_iff]
  exact Or.inl (SimpleGraph.Walk.end_mem_support _)

/-- Canonical projection of `u` onto a nonempty subtree `S`. -/
noncomputable def projOntoSubtree {T : SimpleGraph U} (hT : T.IsTree) {S : Finset U}
    (hS : IsTreeSubtree hT S) (hSne : S.Nonempty) (u : U) : U :=
  (exists_proj_onto_subtree hT hS hSne u).choose

theorem projOntoSubtree_mem {T : SimpleGraph U} (hT : T.IsTree) {S : Finset U}
    (hS : IsTreeSubtree hT S) (hSne : S.Nonempty) (u : U) :
    projOntoSubtree hT hS hSne u ∈ S :=
  (exists_proj_onto_subtree hT hS hSne u).choose_spec.1

theorem projOntoSubtree_mem_path {T : SimpleGraph U} (hT : T.IsTree) {S : Finset U}
    (hS : IsTreeSubtree hT S) (hSne : S.Nonempty) (u : U) {w : U} (hw : w ∈ S) :
    projOntoSubtree hT hS hSne u ∈ pathVerts hT u w :=
  (exists_proj_onto_subtree hT hS hSne u).choose_spec.2 w hw

theorem projOntoSubtree_unique {T : SimpleGraph U} (hT : T.IsTree) {S : Finset U}
    (hS : IsTreeSubtree hT S) (hSne : S.Nonempty) (u : U) {p : U}
    (hpS : p ∈ S) (hp : ∀ w ∈ S, p ∈ pathVerts hT u w) :
    p = projOntoSubtree hT hS hSne u := by
  let q := projOntoSubtree hT hS hSne u
  have hqS : q ∈ S := projOntoSubtree_mem hT hS hSne u
  have hp_on_q : p ∈ pathVerts hT u q := hp q hqS
  have hq_on_p : q ∈ pathVerts hT u p := projOntoSubtree_mem_path hT hS hSne u hpS
  by_contra hne
  have h1 := treePath_length_lt_of_mem_ne hT (mem_pathVerts.mp hp_on_q) hne
  have h2 := treePath_length_lt_of_mem_ne hT (mem_pathVerts.mp hq_on_p) (Ne.symm hne)
  omega

/-- **Unique boundary edge** between a component `C` of `A \ S` and a subtree `S ⊆ A` (when `C`
and `S` lie in the same connected component of `A`). -/
theorem exists_boundary_edge_of_sdiff_comp [DecidableEq U] {T : SimpleGraph U} (hT : T.IsTree)
    {A S C : Finset U} (hS_sub : IsTreeSubtree hT S) (hSne : S.Nonempty)
    (hC_comp : C ∈ treeComps hT (A \ S))
    (hconn : ∀ c ∈ C, ∀ s ∈ S, pathVerts hT c s ⊆ A) :
    ∃ c ∈ C, ∃ p ∈ S, T.Adj c p ∧
      ∀ u ∈ C, ∀ v ∈ S, c ∈ pathVerts hT u v ∧ p ∈ pathVerts hT u v := by
  obtain ⟨c₀, hc₀⟩ := mem_treeComps_nonempty hT hC_comp
  have hpS_raw : projOntoSubtree hT hS_sub hSne c₀ ∈ S := projOntoSubtree_mem hT hS_sub hSne c₀
  have hp_path_raw : ∀ w ∈ S, projOntoSubtree hT hS_sub hSne c₀ ∈ pathVerts hT c₀ w :=
    fun w hw ↦ projOntoSubtree_mem_path hT hS_sub hSne c₀ hw
  generalize projOntoSubtree hT hS_sub hSne c₀ = p at hpS_raw hp_path_raw
  have hpS : p ∈ S := hpS_raw
  have hc₀_not_S : c₀ ∉ S := (Finset.mem_sdiff.mp (mem_treeComps_subset hT hC_comp hc₀)).2
  have hcp_ne : p ≠ c₀ := fun h ↦ hc₀_not_S (h ▸ hpS)
  have hpath_sub_A : pathVerts hT c₀ p ⊆ A := hconn c₀ hc₀ p hpS
  cases hwalk : treePath hT p c₀ with
  | nil => exact (hcp_ne rfl).elim
  | cons hadj q =>
    rename_i c
    have hc_mem_path : c ∈ pathVerts hT c₀ p := by
      rw [pathVerts_comm, mem_pathVerts, hwalk]
      exact List.mem_cons_of_mem p (SimpleGraph.Walk.start_mem_support q)
    have hnotS_tail : ∀ z ∈ q.support, z ∉ S := by
      classical
      intro z hz hzS
      have hzp_on : p ∈ pathVerts hT c₀ z := hp_path_raw z hzS
      have hq_path : q.IsPath := by
        have hpc := treePath_isPath hT p c₀
        rw [hwalk] at hpc
        exact hpc.of_cons
      have hp_not_q : p ∉ q.support := by
        have hpc := treePath_isPath hT p c₀
        rw [hwalk] at hpc
        exact (List.nodup_cons.mp hpc.support_nodup).1
      have hcz_sub : (treePath hT z c₀).support ⊆ q.support := by
        have hqdrop : q.dropUntil z hz = treePath hT z c₀ :=
          treePath_unique hT (hq_path.dropUntil hz)
        rw [← hqdrop]
        exact SimpleGraph.Walk.support_dropUntil_subset_support q hz
      have hp_in_zc₀ : p ∈ (treePath hT z c₀).support := by
        rw [← pathVerts_comm] at hzp_on
        exact mem_pathVerts.mp hzp_on
      exact hp_not_q (hcz_sub hp_in_zc₀)
    have hc_in_C : c ∈ C := by
      have hcA : c ∈ A := hpath_sub_A hc_mem_path
      have hc_not_S : c ∉ S := hnotS_tail c (SimpleGraph.Walk.start_mem_support q)
      have hsub_sdiff : pathVerts hT c₀ c ⊆ A \ S := by
        intro z hz
        have hq_path : q.IsPath := by
          have hpc := treePath_isPath hT p c₀
          rw [hwalk] at hpc
          exact hpc.of_cons
        have hq_eq : treePath hT c c₀ = q := (treePath_unique hT hq_path).symm
        rw [pathVerts_comm, mem_pathVerts, hq_eq] at hz
        have hz_on : z ∈ pathVerts hT c₀ p := by
          rw [pathVerts_comm, mem_pathVerts, hwalk]
          exact List.mem_cons_of_mem p hz
        exact Finset.mem_sdiff.mpr ⟨hpath_sub_A hz_on, hnotS_tail z hz⟩
      rw [mem_treeComps_eq_of_mem hT hC_comp hc₀]
      exact mem_treeComp.mpr ⟨Finset.mem_sdiff.mpr ⟨hcA, hc_not_S⟩, hsub_sdiff⟩
    refine ⟨c, hc_in_C, p, hpS, hadj.symm, fun u hu v hv ↦ ?_⟩
    have hC_sub : IsTreeSubtree hT C := mem_treeComps_isTreeSubtree hT hC_comp
    have hdisj_CS : Disjoint C S :=
      Finset.disjoint_of_subset_left (mem_treeComps_subset hT hC_comp) Finset.sdiff_disjoint
    have hp1 : (treePath hT u c).append (hadj.symm.toWalk) = treePath hT u p := by
      refine treePath_unique hT (isPath_append_of_inter_singleton (treePath_isPath hT u c)
        (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil (by simpa using hadj.ne.symm))
        fun z hzu hzc ↦ ?_)
      simp only [SimpleGraph.Adj.toWalk, SimpleGraph.Walk.support_cons,
        SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hzc
      rcases hzc with rfl | rfl
      · rfl
      · exact (Finset.disjoint_left.mp hdisj_CS
          (hC_sub u hu c hc_in_C (mem_pathVerts.mpr hzu)) hpS).elim
    have hp2 : (treePath hT u p).append (treePath hT p v) = treePath hT u v := by
      refine treePath_append_eq hT fun z hzu hzp ↦ ?_
      rw [← hp1, SimpleGraph.Walk.mem_support_append_iff] at hzu
      rcases hzu with huc | hcp
      · exact (Finset.disjoint_left.mp hdisj_CS
          (hC_sub u hu c hc_in_C (mem_pathVerts.mpr huc))
          (hS_sub p hpS v hv (mem_pathVerts.mpr hzp))).elim
      · simp only [SimpleGraph.Adj.toWalk, SimpleGraph.Walk.support_cons,
          SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hcp
        rcases hcp with rfl | rfl
        · exact (Finset.disjoint_left.mp hdisj_CS hc_in_C
            (hS_sub p hpS v hv (mem_pathVerts.mpr hzp))).elim
        · rfl
    constructor
    · rw [mem_pathVerts, ← hp2, SimpleGraph.Walk.mem_support_append_iff, ← hp1,
        SimpleGraph.Walk.mem_support_append_iff]
      exact Or.inl (Or.inl (SimpleGraph.Walk.end_mem_support _))
    · rw [mem_pathVerts, ← hp2, SimpleGraph.Walk.mem_support_append_iff]
      exact Or.inr (SimpleGraph.Walk.start_mem_support _)

/-! ### Rooted Tree Ancestors, Shallowest Vertex, and Antichains -/

/-- Hop depth of `u` from root `r₀` in the tree `T`. -/
noncomputable def treeDepth {T : SimpleGraph U} (hT : T.IsTree) (r₀ u : U) : ℕ :=
  (treePath hT r₀ u).length

/-- `a` is an ancestor of `b` with respect to root `r₀` iff `a ∈ pathVerts r₀ b`. -/
@[expose] def IsAnc {T : SimpleGraph U} (hT : T.IsTree) (r₀ a b : U) : Prop :=
  a ∈ pathVerts hT r₀ b

theorem isAnc_iff {T : SimpleGraph U} {hT : T.IsTree} {r₀ a b : U} :
    IsAnc hT r₀ a b ↔ a ∈ pathVerts hT r₀ b :=
  Iff.rfl

theorem isAnc_refl {T : SimpleGraph U} (hT : T.IsTree) (r₀ a : U) : IsAnc hT r₀ a a :=
  right_mem_pathVerts hT r₀ a

theorem isAnc_trans {T : SimpleGraph U} (hT : T.IsTree) {r₀ a b c : U}
    (hab : IsAnc hT r₀ a b) (hbc : IsAnc hT r₀ b c) : IsAnc hT r₀ a c :=
  pathVerts_subset_of_mem hT hbc hab

theorem isAnc_antisymm {T : SimpleGraph U} (hT : T.IsTree) {r₀ a b : U}
    (hab : IsAnc hT r₀ a b) (hba : IsAnc hT r₀ b a) : a = b := by
  by_contra hne
  have h1 := treePath_length_lt_of_mem_ne hT (mem_pathVerts.mp hab) hne
  have h2 := treePath_length_lt_of_mem_ne hT (mem_pathVerts.mp hba) (Ne.symm hne)
  omega

theorem treeDepth_lt_of_isAnc_ne {T : SimpleGraph U} (hT : T.IsTree) {r₀ a b : U}
    (hab : IsAnc hT r₀ a b) (hne : a ≠ b) : treeDepth hT r₀ a < treeDepth hT r₀ b :=
  treePath_length_lt_of_mem_ne hT (mem_pathVerts.mp hab) hne

/-- Descendant set of `a` with respect to root `r₀`. -/
noncomputable def desc [Fintype U] {T : SimpleGraph U} (hT : T.IsTree) (r₀ a : U) : Finset U := by
  classical
  exact Finset.univ.filter fun b ↦ IsAnc hT r₀ a b

theorem mem_desc [Fintype U] {T : SimpleGraph U} {hT : T.IsTree} {r₀ a b : U} :
    b ∈ desc hT r₀ a ↔ IsAnc hT r₀ a b := by
  classical
  simp [desc]

theorem self_mem_desc [Fintype U] {T : SimpleGraph U} (hT : T.IsTree) (r₀ a : U) :
    a ∈ desc hT r₀ a :=
  mem_desc.mpr (isAnc_refl hT r₀ a)

theorem desc_isTreeSubtree [Fintype U] {T : SimpleGraph U} (hT : T.IsTree) (r₀ a : U) :
    IsTreeSubtree hT (desc hT r₀ a) := by
  classical
  intro x hx y hy z hz
  rw [mem_desc] at hx hy ⊢
  have hsub : pathVerts hT x y ⊆ desc hT r₀ a := by
    intro w hw
    rw [mem_desc]
    by_contra hnot
    -- `a` must lie on both `r₀ → x` and `r₀ → y`, so `x → y` is the tail of `r₀ → x` and `r₀ → y`
    have hsplit_x := treePath_append_of_mem hT (mem_pathVerts.mp hx)
    have hsplit_y := treePath_append_of_mem hT (mem_pathVerts.mp hy)
    have hpath_xy : pathVerts hT x y ⊆ pathVerts hT a x ∪ pathVerts hT a y := by
      rw [pathVerts_comm hT a x]
      exact pathVerts_subset_union hT x a y
    have hw' := hpath_xy hw
    rw [Finset.mem_union] at hw'
    rcases hw' with hwx | hwy
    · have h1 := pathVerts_subset_of_mem hT hwx
      -- `w` lies on `a → x`, so `r₀ → w = (r₀ → a) ++ (a → w)`
      have hdisj : ∀ t ∈ (treePath hT r₀ a).support, t ∈ (treePath hT a w).support → t = a := by
        intro t hta htw
        have htx : t ∈ (treePath hT a x).support :=
          mem_pathVerts.mp (pathVerts_subset_of_mem hT hwx (mem_pathVerts.mpr htw))
        have hnodup := (treePath_isPath hT r₀ x).support_nodup
        rw [← hsplit_x, SimpleGraph.Walk.support_append] at hnodup
        have hcons : (treePath hT a x).support = a :: (treePath hT a x).support.tail := by
          cases treePath hT a x <;> simp
        rw [hcons] at htx
        rcases List.mem_cons.mp htx with rfl | htail
        · rfl
        · exact ((List.nodup_append.mp hnodup).2.2 t hta t htail rfl).elim
      have hpa := treePath_append_eq hT hdisj
      exact hnot (mem_pathVerts.mpr (by
        rw [← hpa, SimpleGraph.Walk.mem_support_append_iff]
        exact Or.inl (SimpleGraph.Walk.end_mem_support _)))
    · have hdisj : ∀ t ∈ (treePath hT r₀ a).support, t ∈ (treePath hT a w).support → t = a := by
        intro t hta htw
        have hty : t ∈ (treePath hT a y).support :=
          mem_pathVerts.mp (pathVerts_subset_of_mem hT hwy (mem_pathVerts.mpr htw))
        have hnodup := (treePath_isPath hT r₀ y).support_nodup
        rw [← hsplit_y, SimpleGraph.Walk.support_append] at hnodup
        have hcons : (treePath hT a y).support = a :: (treePath hT a y).support.tail := by
          cases treePath hT a y <;> simp
        rw [hcons] at hty
        rcases List.mem_cons.mp hty with rfl | htail
        · rfl
        · exact ((List.nodup_append.mp hnodup).2.2 t hta t htail rfl).elim
      have hpa := treePath_append_eq hT hdisj
      exact hnot (mem_pathVerts.mpr (by
        rw [← hpa, SimpleGraph.Walk.mem_support_append_iff]
        exact Or.inl (SimpleGraph.Walk.end_mem_support _)))
  exact mem_desc.mp (hsub hz)

/-- **Antichain disjointness**: incomparable vertices in a rooted tree have disjoint descendant
subtrees. -/
theorem desc_disjoint_of_incomparable [Fintype U] {T : SimpleGraph U} (hT : T.IsTree) {r₀ a b : U}
    (hab : ¬ IsAnc hT r₀ a b) (hba : ¬ IsAnc hT r₀ b a) :
    Disjoint (desc hT r₀ a) (desc hT r₀ b) := by
  refine Finset.disjoint_left.mpr fun z hza hzb ↦ ?_
  rw [mem_desc] at hza hzb
  have hsplit_a := treePath_append_of_mem hT (mem_pathVerts.mp hza)
  have hsplit_b := treePath_append_of_mem hT (mem_pathVerts.mp hzb)
  have hb_cases : b ∈ (treePath hT r₀ a).support ∨ b ∈ (treePath hT a z).support := by
    have hb_in : b ∈ (treePath hT r₀ z).support := mem_pathVerts.mp hzb
    rw [← hsplit_a, SimpleGraph.Walk.mem_support_append_iff] at hb_in
    exact hb_in
  rcases hb_cases with hb1 | hb2
  · exact hba (mem_pathVerts.mpr hb1)
  · have ha_on_b : a ∈ (treePath hT r₀ b).support := by
      have hdisj : ∀ t ∈ (treePath hT r₀ a).support, t ∈ (treePath hT a b).support → t = a := by
        intro t hta htb
        have htz : t ∈ (treePath hT a z).support :=
          mem_pathVerts.mp (pathVerts_subset_of_mem hT (mem_pathVerts.mpr hb2)
            (mem_pathVerts.mpr htb))
        have hnodup := (treePath_isPath hT r₀ z).support_nodup
        rw [← hsplit_a, SimpleGraph.Walk.support_append] at hnodup
        have hcons : (treePath hT a z).support = a :: (treePath hT a z).support.tail := by
          cases treePath hT a z <;> simp
        rw [hcons] at htz
        rcases List.mem_cons.mp htz with rfl | htail
        · rfl
        · exact ((List.nodup_append.mp hnodup).2.2 t hta t htail rfl).elim
      rw [← treePath_append_eq hT hdisj, SimpleGraph.Walk.mem_support_append_iff]
      exact Or.inl (SimpleGraph.Walk.end_mem_support _)
    exact hab (mem_pathVerts.mpr ha_on_b)

/-- **Unique shallowest vertex `topVert`** of a nonempty subtree `S` in a rooted tree `(T, r₀)`:
it is an ancestor of every vertex in `S`. -/
theorem exists_topVert {T : SimpleGraph U} (hT : T.IsTree) (r₀ : U) {S : Finset U}
    (hS : IsTreeSubtree hT S) (hSne : S.Nonempty) :
    ∃ t ∈ S, ∀ v ∈ S, IsAnc hT r₀ t v := by
  let t := projOntoSubtree hT hS hSne r₀
  exact ⟨t, projOntoSubtree_mem hT hS hSne r₀, fun v hv ↦ projOntoSubtree_mem_path hT hS hSne r₀ hv⟩

/-- If `C` is a connected subtree not containing an ancestor `p` of `c ∈ C` with `T.Adj p c`,
then `C ⊆ desc c`. -/
theorem subset_desc_of_disjoint_parent [Fintype U] {T : SimpleGraph U} (hT : T.IsTree)
    {r₀ p c : U} {C : Finset U} (hC : IsTreeSubtree hT C) (hcC : c ∈ C) (hpC : p ∉ C)
    (hanc : IsAnc hT r₀ p c) (hadj : T.Adj p c) :
    C ⊆ desc hT r₀ c := by
  classical
  intro v hv
  rw [mem_desc]
  have hpc_eq : treePath hT p c = hadj.toWalk :=
    (treePath_unique hT (SimpleGraph.Walk.IsPath.cons SimpleGraph.Walk.IsPath.nil
      (by simpa using hadj.ne))).symm
  have hsplit := treePath_append_of_mem hT (mem_pathVerts.mp hanc)
  have hdisj : ∀ z ∈ (treePath hT r₀ c).support, z ∈ (treePath hT c v).support → z = c := by
    intro z hzc hzv
    by_contra hne
    have hsplit_p : z ∈ (treePath hT r₀ p).support := by
      rw [← hsplit, SimpleGraph.Walk.mem_support_append_iff, hpc_eq] at hzc
      rcases hzc with h1 | h2
      · exact h1
      · simp only [SimpleGraph.Adj.toWalk, SimpleGraph.Walk.support_cons,
          SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at h2
        rcases h2 with rfl | rfl
        · exact SimpleGraph.Walk.end_mem_support _
        · exact (hne rfl).elim
    have hp_on_zc : p ∈ pathVerts hT z c := by
      have hdrop := treePath_dropUntil hT hsplit_p
      have hsub_p : (treePath hT z p).support ⊆ (treePath hT r₀ p).support := by
        rw [← hdrop]
        exact SimpleGraph.Walk.support_dropUntil_subset_support _ _
      have hdisj2 : ∀ w ∈ (treePath hT z p).support, w ∈ (treePath hT p c).support → w = p := by
        intro w hwp hwc
        rw [hpc_eq] at hwc
        simp only [SimpleGraph.Adj.toWalk, SimpleGraph.Walk.support_cons,
          SimpleGraph.Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hwc
        rcases hwc with rfl | rfl
        · rfl
        · have hc_in_rp : w ∈ (treePath hT r₀ p).support := hsub_p hwp
          have hceqp := isAnc_antisymm hT hanc (mem_pathVerts.mpr hc_in_rp)
          exact (hadj.ne hceqp).elim
      rw [mem_pathVerts, ← treePath_append_eq hT hdisj2,
        SimpleGraph.Walk.mem_support_append_iff]
      exact Or.inl (SimpleGraph.Walk.end_mem_support _)
    have hzC : z ∈ C := hC c hcC v hv (mem_pathVerts.mpr hzv)
    exact hpC (hC z hzC c hcC hp_on_zc)
  rw [IsAnc, mem_pathVerts, ← treePath_append_eq hT hdisj,
    SimpleGraph.Walk.mem_support_append_iff]
  exact Or.inl (SimpleGraph.Walk.end_mem_support _)

/-! ### Quotient Spanning Tree under Block Contraction -/

/-- **Quotient spanning tree lemma**: given a tree `T` on `U` and a partition `π : U → Q` into
nonempty blocks (`Function.Surjective π`), there exists a tree `TQ` on `Q` and a set of
cross-block edges `F ⊆ T.edgeFinset` in weight-preserving bijection with `TQ.edgeFinset`. -/
theorem exists_quotient_spanning_tree {Q : Type*}
    {T : SimpleGraph U} (hT : T.IsTree) (π : U → Q) (hsurj : Function.Surjective π) :
    ∃ (TQ : SimpleGraph Q) (rep : Sym2 Q → Sym2 U),
      TQ.IsTree ∧
      (∀ e ∈ TQ.edgeSet, rep e ∈ T.edgeSet ∧ Sym2.map π (rep e) = e) := by
  classical
  let GQ : SimpleGraph Q :=
    { Adj := fun q₁ q₂ ↦ q₁ ≠ q₂ ∧ ∃ u v : U, T.Adj u v ∧ π u = q₁ ∧ π v = q₂
      symm := ⟨fun _ _ ⟨hne, u, v, hadj, hu, hv⟩ ↦ ⟨hne.symm, v, u, hadj.symm, hv, hu⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ }
  have : Nonempty U := hT.connected.nonempty
  have hGQ_conn : GQ.Connected := by
    have : Nonempty Q := ⟨π (Classical.arbitrary U)⟩
    refine SimpleGraph.Connected.mk fun q₁ q₂ ↦ ?_
    obtain ⟨u₁, rfl⟩ := hsurj q₁
    obtain ⟨u₂, rfl⟩ := hsurj q₂
    obtain ⟨p⟩ := hT.connected u₁ u₂
    induction p with
    | nil => exact SimpleGraph.Reachable.refl _
    | cons hadj rest ih =>
      rename_i a b c
      by_cases hab : π a = π b
      · rw [hab]; exact ih
      · exact (SimpleGraph.Adj.reachable (G := GQ) ⟨hab, a, b, hadj, rfl, rfl⟩).trans ih
  obtain ⟨TQ, hTQ_le, hTQ_tree⟩ := hGQ_conn.exists_isTree_le
  have hex : ∀ e : Sym2 Q, e ∈ TQ.edgeSet → ∃ f ∈ T.edgeSet, Sym2.map π f = e := by
    intro e he
    induction e using Sym2.ind with
    | _ q₁ q₂ =>
      have hadj : GQ.Adj q₁ q₂ := hTQ_le (TQ.mem_edgeSet.mp he)
      obtain ⟨_, u, v, huv, hu, hv⟩ := hadj
      exact ⟨s(u, v), T.mem_edgeSet.mpr huv, by simp [hu, hv]⟩
  let rep : Sym2 Q → Sym2 U := fun e ↦
    if he : e ∈ TQ.edgeSet then (hex e he).choose
    else s(Classical.arbitrary U, Classical.arbitrary U)
  refine ⟨TQ, rep, hTQ_tree, fun e he ↦ ?_⟩
  simp only [rep, he, ↓reduceDIte]
  exact (hex e he).choose_spec

/-! ### Path-Intersection and Three-Branch Star Weight Helpers -/

theorem treeDist_eq_treeWeight {T : SimpleGraph U} (hT : T.IsTree) (ω : U → ℝ) (w_e : Sym2 U → ℝ)
    (u v : U) : treeDist hT ω w_e u v = treeWeight T ω w_e (pathVerts hT u v) := by
  rfl

theorem treeWeight_eq_sum {T : SimpleGraph U} (ω : U → ℝ) (w_e : Sym2 U → ℝ) (A : Finset U) :
    treeWeight T ω w_e A = ∑ u ∈ A, ω u + ∑ e ∈ subEdges T A, w_e e := by
  rfl

/-- If `p` lies on `pathVerts hT a b`, then `pathVerts hT p a` and `pathVerts hT p b` intersect
only at `p`. -/
theorem pathVerts_inter_eq_of_mem {T : SimpleGraph U} (hT : T.IsTree) {a b p : U}
    (hp : p ∈ pathVerts hT a b) :
    ∀ z ∈ pathVerts hT p a, z ∈ pathVerts hT p b → z = p := by
  intro z hza hzb
  have hsplit := treePath_append_of_mem hT (mem_pathVerts.mp hp)
  have hnodup := (treePath_isPath hT a b).support_nodup
  rw [← hsplit, SimpleGraph.Walk.support_append] at hnodup
  have hza' : z ∈ (treePath hT a p).support := by
    rw [← treePath_reverse hT p a, SimpleGraph.Walk.support_reverse, List.mem_reverse]
    exact mem_pathVerts.mp hza
  have hcons : (treePath hT p b).support = p :: (treePath hT p b).support.tail := by
    cases treePath hT p b <;> simp
  have hzb' : z ∈ (treePath hT p b).support := mem_pathVerts.mp hzb
  rw [hcons] at hzb'
  rcases List.mem_cons.mp hzb' with rfl | htail
  · rfl
  · exact ((List.nodup_append.mp hnodup).2.2 z hza' z htail rfl).elim

/-- Three paths radiating from a common vertex `p` inside `B` that pairwise intersect only at `p`
contribute at least `treeDist p z₁ + treeDist p z₂ + treeDist p z₃ - 2 * ω p` to `W(B)`. -/
theorem three_paths_weight_le {T : SimpleGraph U} (hT : T.IsTree) {ω : U → ℝ} {w_e : Sym2 U → ℝ}
    (hω0 : ∀ u, 0 ≤ ω u) (hw0 : ∀ e ∈ T.edgeSet, 0 ≤ w_e e)
    {p z₁ z₂ z₃ : U} {B : Finset U}
    (h1 : pathVerts hT p z₁ ⊆ B) (h2 : pathVerts hT p z₂ ⊆ B) (h3 : pathVerts hT p z₃ ⊆ B)
    (h12 : ∀ z ∈ pathVerts hT p z₁, z ∈ pathVerts hT p z₂ → z = p)
    (h13 : ∀ z ∈ pathVerts hT p z₁, z ∈ pathVerts hT p z₃ → z = p)
    (h23 : ∀ z ∈ pathVerts hT p z₂, z ∈ pathVerts hT p z₃ → z = p) :
    treeDist hT ω w_e p z₁ + treeDist hT ω w_e p z₂ + treeDist hT ω w_e p z₃ - 2 * ω p ≤
      treeWeight T ω w_e B := by
  classical
  have hdisj_e : ∀ {Q₁ Q₂ : Finset U}, (∀ z ∈ Q₁, z ∈ Q₂ → z = p) →
      Disjoint (subEdges T Q₁) (subEdges T Q₂) := by
    intro Q₁ Q₂ hQ
    refine Finset.disjoint_left.mpr fun e he1 he2 ↦ ?_
    induction e using Sym2.ind with
    | _ x y =>
      have hx : x = p := hQ x ((mem_subEdges.mp he1).2 x (Sym2.mem_mk_left x y))
        ((mem_subEdges.mp he2).2 x (Sym2.mem_mk_left x y))
      have hy : y = p := hQ y ((mem_subEdges.mp he1).2 y (Sym2.mem_mk_right x y))
        ((mem_subEdges.mp he2).2 y (Sym2.mem_mk_right x y))
      rw [hx, hy] at he1
      exact T.loopless.irrefl p (T.mem_edgeSet.mp (mem_subEdges.mp he1).1)
  have hv_sum : ∑ x ∈ pathVerts hT p z₁, ω x + ∑ x ∈ pathVerts hT p z₂, ω x +
      ∑ x ∈ pathVerts hT p z₃, ω x - 2 * ω p ≤ ∑ x ∈ B, ω x := by
    have hd1 : Disjoint ((pathVerts hT p z₁).erase p) ((pathVerts hT p z₂).erase p) :=
      Finset.disjoint_left.mpr fun z ha hb ↦ (Finset.mem_erase.mp ha).1
        (h12 z (Finset.mem_of_mem_erase ha) (Finset.mem_of_mem_erase hb))
    have hd2 : Disjoint (((pathVerts hT p z₁).erase p) ∪ ((pathVerts hT p z₂).erase p))
        ((pathVerts hT p z₃).erase p) :=
      Finset.disjoint_left.mpr fun z ha hb ↦ by
        rcases Finset.mem_union.mp ha with ha' | ha'
        · exact (Finset.mem_erase.mp ha').1
            (h13 z (Finset.mem_of_mem_erase ha') (Finset.mem_of_mem_erase hb))
        · exact (Finset.mem_erase.mp ha').1
            (h23 z (Finset.mem_of_mem_erase ha') (Finset.mem_of_mem_erase hb))
    have hd3 : Disjoint ({p} : Finset U)
        (((pathVerts hT p z₁).erase p ∪ (pathVerts hT p z₂).erase p) ∪
          (pathVerts hT p z₃).erase p) := by simp
    have hsub : {p} ∪ (((pathVerts hT p z₁).erase p ∪ (pathVerts hT p z₂).erase p) ∪
        (pathVerts hT p z₃).erase p) ⊆ B :=
      Finset.union_subset (Finset.singleton_subset_iff.mpr (h1 (left_mem_pathVerts hT p z₁)))
        (Finset.union_subset (Finset.union_subset ((Finset.erase_subset _ _).trans h1)
          ((Finset.erase_subset _ _).trans h2)) ((Finset.erase_subset _ _).trans h3))
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ hω0 x
    rw [Finset.sum_union hd3, Finset.sum_union hd2, Finset.sum_union hd1,
      Finset.sum_singleton] at hsum
    have he1 := Finset.sum_erase_add (pathVerts hT p z₁) ω (left_mem_pathVerts hT p z₁)
    have he2 := Finset.sum_erase_add (pathVerts hT p z₂) ω (left_mem_pathVerts hT p z₂)
    have he3 := Finset.sum_erase_add (pathVerts hT p z₃) ω (left_mem_pathVerts hT p z₃)
    linarith
  have he_sum : ∑ e ∈ subEdges T (pathVerts hT p z₁), w_e e +
      ∑ e ∈ subEdges T (pathVerts hT p z₂), w_e e +
      ∑ e ∈ subEdges T (pathVerts hT p z₃), w_e e ≤ ∑ e ∈ subEdges T B, w_e e := by
    have hd1 := hdisj_e h12
    have hd2 : Disjoint (subEdges T (pathVerts hT p z₁) ∪ subEdges T (pathVerts hT p z₂))
        (subEdges T (pathVerts hT p z₃)) :=
      Finset.disjoint_union_left.mpr ⟨hdisj_e h13, hdisj_e h23⟩
    have hsub : (subEdges T (pathVerts hT p z₁) ∪ subEdges T (pathVerts hT p z₂)) ∪
        subEdges T (pathVerts hT p z₃) ⊆ subEdges T B :=
      Finset.union_subset (Finset.union_subset (subEdges_mono h1) (subEdges_mono h2))
        (subEdges_mono h3)
    have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub fun e he _ ↦
      hw0 e (mem_subEdges.mp he).1
    rw [Finset.sum_union hd2, Finset.sum_union hd1] at hsum
    linarith
  unfold treeDist treeWeight
  linarith

theorem subEdges_univ [Fintype U] (T : SimpleGraph U) [Fintype T.edgeSet] :
    subEdges T Finset.univ = T.edgeFinset := by
  ext e
  simp [mem_subEdges]

end TreeBasics

end Papers.arxiv_2603_23490
