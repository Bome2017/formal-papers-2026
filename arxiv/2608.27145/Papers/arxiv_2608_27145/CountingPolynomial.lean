module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mathias Marty, "Counting Successor-Closed
   Subsets of Functional Digraphs", arXiv:2608.27145, https://arxiv.org/abs/2608.27145. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_27145.Preliminaries

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# The Successor-Closed Counting Polynomial of Functional Digraphs

This module formalizes Section 3 (through Lemma 3.7) of Mathias Marty, *Counting Successor-Closed
Subsets of Functional Digraphs* (`arXiv:2608.27145`), in Lean with standard Lean axioms:
vertex-rooted subtrees and the recursive tree polynomial (`subtreeSet`, `subtreeAt`,
`childrenFinset`, `countingPoly_subtreeAt`, `countingPoly_subtreeAt_ite`,
`countingPoly_of_isVertexRootedTree`); constructive and intrinsic cycle-rooted tree formulas
(`countingPoly_cycleRootedOfTrees`, `cycleVertexFinset`, `nonCycleGraph`,
`countingPoly_of_isCycleRootedTree`); the product formula for functional digraph decompositions;
closed-form generating functions of cycles, paths, and stars; and the leaf-removal operation
(`leafRemove`) and counting-polynomial inequality (`one_coeffLe_countingPoly_sub_X_mul_leafRemove`).

## Main declarations

- `subtreeSet`, `subtreeAt`, `childrenFinset`, `countingPoly_subtreeAt`,
  `countingPoly_subtreeAt_ite`, `countingPoly_of_isVertexRootedTree`
- `countingPoly_cycleRootedOfTrees`, `cycleVertexFinset`, `nonCycleGraph`,
  `countingPoly_of_isCycleRootedTree`
- `countingPoly_functional_decomposition`, `countingPoly_of_iso_functional_decomposition`,
  `countingPoly_of_iso_functional_decomposition_expanded`,
  `exists_countingPoly_functional_decomposition`
- `countingPoly_cycleDigraph`, `countingPoly_vertexRootedPath`, `countingPoly_vertexRootedStar`,
  `countingPoly_cycleRootedStar`, `countingPoly_concentratedCycleRootedStar`
- `leafRemove`, `isVertexRootedTree_leafRemove`, `one_coeffLe_countingPoly_sub_X_mul_leafRemove`,
  `countingPoly_X_mul_leafRemove_add_one_coeffLe`

## Source correspondence

- `counting_successor_closed_subsets.tex` (Section 3):
  - Equation (1): `subtreeAt`, `childrenFinset`, `countingPoly_subtreeAt`,
    `countingPoly_subtreeAt_ite`, `countingPoly_of_isVertexRootedTree`.
  - Equation (2): `countingPoly_cycleRootedOfTrees`, `nonCycleGraph`,
    `countingPoly_of_isCycleRootedTree`.
  - Theorem 3.1: `countingPoly_functional_decomposition`,
    `countingPoly_of_iso_functional_decomposition`,
    `countingPoly_of_iso_functional_decomposition_expanded`,
    `exists_countingPoly_functional_decomposition`.
  - Corollaries 3.2–3.5: `countingPoly_cycleDigraph`, `countingPoly_vertexRootedPath`,
    `countingPoly_vertexRootedStar`, `countingPoly_cycleRootedStar`,
    `countingPoly_concentratedCycleRootedStar`.
  - Lemma 3.7: `leafRemove`, `isVertexRootedTree_leafRemove`,
    `one_coeffLe_countingPoly_sub_X_mul_leafRemove`.
-/

@[expose] public section
open Finset Function Relation
namespace Papers.arxiv_2608_27145

/-! ### Section 1: Vertex-Rooted Subtrees, Children Finset, and Tree Recurrence -/

section VertexRootedSubtrees
/-- A successor-closed subset contains every vertex reachable via `ReflTransGen` from its members.
-/
theorem IsSuccessorClosed.mem_of_reflTransGen {V : Type*} {G : Digraph V} {U : Set V}
    (hU : IsSuccessorClosed G U) {u v : V} (hu : u ∈ U) (huv : ReflTransGen G.Adj u v) : v ∈ U := by
  induction huv with | refl => exact hu | tail _ hbc ih => exact hU ih hbc
private lemma reflTransGen_comparable {V : Type*} {G : Digraph V} (hfunc : IsFunctional G)
    {u z₁ z₂ : V} (h₁ : ReflTransGen G.Adj u z₁) (h₂ : ReflTransGen G.Adj u z₂) :
    ReflTransGen G.Adj z₁ z₂ ∨ ReflTransGen G.Adj z₂ z₁ := by
  induction h₁ using ReflTransGen.head_induction_on with
  | refl => exact .inl h₂
  | @head a b hab hbz₁ ih =>
    rcases ReflTransGen.head_induction_on h₂
      (motive := fun x _ ↦ x = z₂ ∨ ∃ b', G.Adj x b' ∧ ReflTransGen G.Adj b' z₂) (.inl rfl)
      (fun {x y} hxy hyz₂ _ ↦ .inr ⟨y, hxy, hyz₂⟩) with rfl | ⟨b', hab', hb'z₂⟩
    · exact .inr (.head hab hbz₁)
    · exact ih ((hfunc.eq_of_adj hab hab') ▸ hb'z₂)
private lemma eq_of_reflTransGen_antisymm {V : Type*} {G : Digraph V} (hacyc : G.IsAcyclic)
    {u v : V} (huv : ReflTransGen G.Adj u v) (hvu : ReflTransGen G.Adj v u) : u = v := by
  rcases ReflTransGen.head_induction_on huv
    (motive := fun x _ ↦ x = v ∨ ∃ w, G.Adj x w ∧ ReflTransGen G.Adj w v) (.inl rfl)
    (fun {a b} hab hbv _ ↦ .inr ⟨b, hab, hbv⟩) with rfl | ⟨w, huw, hwv⟩
  · rfl
  · exact (hacyc u (TransGen.head' huw (hwv.trans hvu))).elim
/-- The vertex set of the subtree of `G` rooted at `u`, consisting of all `w` reaching `u`. -/
def subtreeSet {V : Type*} (G : Digraph V) (u : V) : Set V := {w : V | ReflTransGen G.Adj w u}
lemma subtreeSet_def {V : Type*} (G : Digraph V) (u : V) :
    subtreeSet G u = {w : V | ReflTransGen G.Adj w u} := rfl
@[simp, grind =] theorem mem_subtreeSet_iff {V : Type*} {G : Digraph V} {u w : V} :
    w ∈ subtreeSet G u ↔ ReflTransGen G.Adj w u := .rfl
/-- Every vertex belongs to its own `subtreeSet`. -/
theorem mem_subtreeSet_self {V : Type*} (G : Digraph V) (u : V) : u ∈ subtreeSet G u :=
  .refl
/-- If `G.Adj v u`, then `subtreeSet G v ⊆ subtreeSet G u`. -/
theorem subtreeSet_subset_of_adj {V : Type*} {G : Digraph V} {v u : V} (hvu : G.Adj v u) :
    subtreeSet G v ⊆ subtreeSet G u := fun _ hwv ↦ hwv.tail hvu
/-- Classical `Fintype` instance on `subtreeSet G u` for any finite vertex type `V`. -/
noncomputable instance instFintypeSubtreeSet {V : Type*} [Finite V] (G : Digraph V) (u : V) :
    Fintype (subtreeSet G u) := Fintype.ofFinite (subtreeSet G u)
/-- The induced subdigraph `T_u` on `subtreeSet G u`, rooted at `⟨u, .refl⟩`. -/
def subtreeAt {V : Type*} (G : Digraph V) (u : V) : Digraph (subtreeSet G u) :=
  G.induce (subtreeSet G u)
lemma subtreeAt_def {V : Type*} (G : Digraph V) (u : V) :
    subtreeAt G u = G.induce (subtreeSet G u) := rfl
@[simp, grind =] theorem subtreeAt_adj {V : Type*} (G : Digraph V) (u : V)
    (x y : subtreeSet G u) : (subtreeAt G u).Adj x y ↔ G.Adj x.1 y.1 := by
  rw [subtreeAt_def, Digraph.induce_adj]
private lemma isVertexRootedTree_subtreeAt_of_functional_acyclic {V : Type*} [Finite V]
    {G : Digraph V} (hfunc : IsFunctional G) (hacyc : G.IsAcyclic) (u : V) :
    IsVertexRootedTree (subtreeAt G u) ⟨u, .refl⟩ := by
  rw [isVertexRootedTree_iff_functional_acyclic_sink_reach]
  refine ⟨isFunctional_induce hfunc _, hacyc.induce _,
    fun y huy ↦ hacyc u (TransGen.head' ((subtreeAt_adj G u _ _).mp huy) y.2), fun x ↦ ?_⟩
  exact ReflTransGen.head_induction_on x.2
    (motive := fun a ha ↦ ReflTransGen (subtreeAt G u).Adj ⟨a, ha⟩ ⟨u, .refl⟩)
    .refl fun hab _ ih ↦ .head ((subtreeAt_adj G u _ _).mpr hab) ih
/-- In a finite vertex-rooted tree, `subtreeAt G u` is a vertex-rooted tree rooted at `⟨u, .refl⟩`.
-/
theorem IsVertexRootedTree.subtreeAt {V : Type*} [Finite V] {G : Digraph V} {r : V}
    (hG : IsVertexRootedTree G r) (u : V) : IsVertexRootedTree (subtreeAt G u) ⟨u, .refl⟩ :=
  isVertexRootedTree_subtreeAt_of_functional_acyclic hG.isFunctional hG.isAcyclic u
/-- Canonical isomorphism between a vertex-rooted tree `(G, r)` and `subtreeAt G r`. -/
def subtreeAtRootIso {V : Type*} {G : Digraph V} {r : V} (hG : IsVertexRootedTree G r) :
    G.Iso (subtreeAt G r) where
  toFun v := ⟨v, Digraph.nonempty_arrowWalk_iff_reflTransGen.mp
    ⟨((isVertexRootedTree_iff.mp hG).2.2 v).choose⟩⟩
  invFun x := x.1; left_inv _ := rfl; right_inv _ := rfl
  map_rel_iff' := by intro _ _; exact subtreeAt_adj G r _ _
/-- The subtree at the root `r` of a finite vertex-rooted tree has the same counting polynomial as
`G`. -/
theorem countingPoly_subtreeAt_root {V : Type*} [Fintype V] {G : Digraph V} {r : V}
    (hG : IsVertexRootedTree G r) : countingPoly (subtreeAt G r) = countingPoly G :=
  (countingPoly_eq_of_iso (subtreeAtRootIso hG)).symm
/-- The finite set of children of `u` in `G` (vertices `v` with `G.Adj v u`). -/
noncomputable def childrenFinset {V : Type*} [Fintype V] (G : Digraph V) (u : V) : Finset V :=
  @Finset.filter V (fun v ↦ v ∈ G.childrenSet u) (Classical.decPred _) Finset.univ
lemma childrenFinset_def {V : Type*} [Fintype V] (G : Digraph V) (u : V) :
    childrenFinset G u =
      @Finset.filter V (fun v ↦ v ∈ G.childrenSet u) (Classical.decPred _) Finset.univ := rfl
@[simp, grind =] theorem mem_childrenFinset_iff {V : Type*} [Fintype V] {G : Digraph V} {u v : V} :
    v ∈ childrenFinset G u ↔ G.Adj v u := by simp [childrenFinset_def]
/-- Membership in `childrenFinset G u` agrees with `Digraph.childrenSet`. -/
theorem mem_childrenFinset_iff_mem_childrenSet {V : Type*} [Fintype V] {G : Digraph V} {u v : V} :
    v ∈ childrenFinset G u ↔ v ∈ G.childrenSet u := by simp [childrenFinset_def]
@[simp] theorem childrenFinset_eq_empty_iff {V : Type*} [Fintype V] {G : Digraph V} {u : V} :
    childrenFinset G u = ∅ ↔ G.IsInTreeLeaf u := by
  rw [Finset.eq_empty_iff_forall_notMem, Digraph.isInTreeLeaf_iff, Set.eq_empty_iff_forall_notMem]
  simp
/-- Canonical isomorphism identifying `subtreeAt (subtreeAt G u) ⟨v, .single hvu⟩` with
`subtreeAt G v` when `G.Adj v u`. -/
def subtreeAtSubtreeAtIso {V : Type*} {G : Digraph V} {u v : V} (hvu : G.Adj v u) :
    (subtreeAt (subtreeAt G u) ⟨v, .single hvu⟩).Iso (subtreeAt G v) where
  toFun x := ⟨x.1.1, mem_subtreeSet_iff.mpr <| ReflTransGen.head_induction_on x.2
    (motive := fun a _ ↦ ReflTransGen G.Adj a.1 v) .refl
    fun hab _ ih ↦ .head ((subtreeAt_adj G u _ _).mp hab) ih⟩
  invFun y := ⟨⟨y.1, y.2.tail hvu⟩, mem_subtreeSet_iff.mpr <| ReflTransGen.head_induction_on y.2
    (motive := fun a ha ↦ ReflTransGen (subtreeAt G u).Adj ⟨a, ha.tail hvu⟩ ⟨v, .single hvu⟩)
    .refl fun hab _ ih ↦ .head ((subtreeAt_adj G u _ _).mpr hab) ih⟩
  left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := by intro _ _; simp [subtreeAt_adj]
/-- Every non-root vertex `w ∈ subtreeSet G u` (`w ≠ u`) in a functional acyclic digraph lies in
`subtreeSet G v` for a unique child `v` of `u`. -/
theorem existsUnique_child_of_mem_subtreeSet_ne {V : Type*} {G : Digraph V}
    (hfunc : IsFunctional G) (hacyc : G.IsAcyclic) {u w : V}
    (hw : w ∈ subtreeSet G u) (hwu : w ≠ u) : ∃! v : V, G.Adj v u ∧ w ∈ subtreeSet G v := by
  have hstep_eq : ∀ {a b : V}, G.Adj a u → G.Adj b u → ReflTransGen G.Adj a b → a = b := by
    intro a b hau hbu hab
    rcases ReflTransGen.head_induction_on hab
      (motive := fun x _ ↦ x = b ∨ ∃ z, G.Adj x z ∧ ReflTransGen G.Adj z b) (.inl rfl)
      (fun {x y} hxy hyb _ ↦ .inr ⟨y, hxy, hyb⟩) with rfl | ⟨z, haz, hzb⟩
    · rfl
    · have hzu : z = u := hfunc.eq_of_adj haz hau
      rw [hzu] at hzb; exact (hacyc u (TransGen.tail' hzb hbu)).elim
  rcases (ReflTransGen.cases_tail_iff G.Adj w u).mp hw with rfl | ⟨v, hwv, hvu⟩
  · exact (hwu rfl).elim
  · refine ⟨v, ⟨hvu, hwv⟩, fun v' ⟨hv'u, hwv'⟩ ↦ ?_⟩
    rcases reflTransGen_comparable hfunc hwv hwv' with h1 | h2
    exacts [(hstep_eq hvu hv'u h1).symm, hstep_eq hv'u hvu h2]
/-- Distinct children of `u` in a functional acyclic digraph have disjoint subtrees. -/
theorem disjoint_subtreeSet_of_children {V : Type*} {G : Digraph V}
    (hfunc : IsFunctional G) (hacyc : G.IsAcyclic) {u v₁ v₂ : V}
    (hv₁ : G.Adj v₁ u) (hv₂ : G.Adj v₂ u) (hne : v₁ ≠ v₂) :
    Disjoint (subtreeSet G v₁) (subtreeSet G v₂) := by
  rw [Set.disjoint_left]; intro w hw₁ hw₂; rw [mem_subtreeSet_iff] at hw₁ hw₂
  have hwu : w ≠ u := fun h ↦ hacyc u (TransGen.tail' (h ▸ hw₁) hv₁)
  exact hne ((existsUnique_child_of_mem_subtreeSet_ne hfunc hacyc (hw₁.tail hv₁) hwu).unique
    ⟨hv₁, hw₁⟩ ⟨hv₂, hw₂⟩)
/-- The non-root vertices of `subtreeSet G u` partition into the subtrees of the children of `u`. -/
theorem biUnion_subtreeSet_children {V : Type*} [Fintype V] {G : Digraph V}
    (hfunc : IsFunctional G) (hacyc : G.IsAcyclic) (u : V) :
    {w ∈ subtreeSet G u | w ≠ u} = ⋃ v ∈ childrenFinset G u, subtreeSet G v := by
  ext w; simp only [Set.mem_ofPred_eq, Set.mem_iUnion, mem_childrenFinset_iff, mem_subtreeSet_iff]
  refine ⟨fun ⟨hw, hwu⟩ ↦ ?_, fun ⟨v, hvu, hwv⟩ ↦ ⟨hwv.tail hvu, fun h ↦ ?_⟩⟩
  · obtain ⟨v, ⟨hvu, hwv⟩, -⟩ := existsUnique_child_of_mem_subtreeSet_ne hfunc hacyc hw hwu
    exact ⟨v, hvu, hwv⟩
  · exact hacyc u (TransGen.tail' (h ▸ hwv) hvu)
private theorem countingPoly_subtreeAt_of_functional_acyclic {V : Type*} [Fintype V]
    {G : Digraph V} (hfunc : IsFunctional G) (hacyc : G.IsAcyclic) (u : V) :
    countingPoly (subtreeAt G u) =
      1 + Polynomial.X * ∏ v ∈ childrenFinset G u, countingPoly (subtreeAt G v) := by
  classical
  let Tu := subtreeAt G u; let u₀ : subtreeSet G u := ⟨u, .refl⟩
  rw [countingPoly_def, ← Finset.sum_filter_add_sum_filter_not (successorClosedFinset Tu)
    (fun U ↦ u₀ ∉ U)]
  have hnot : (successorClosedFinset Tu).filter (fun U ↦ u₀ ∉ U) = {∅} := by
    ext U; simp only [Finset.mem_filter, mem_successorClosedFinset_iff, Finset.mem_singleton]
    refine ⟨fun ⟨hU, hu₀⟩ ↦ Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ hu₀ ?_,
      fun h ↦ by subst h; simp⟩
    exact hU.mem_of_reflTransGen hx <| ReflTransGen.head_induction_on x.2
      (motive := fun a ha ↦ ReflTransGen Tu.Adj ⟨a, ha⟩ u₀) .refl
      fun hab _ ih ↦ .head ((subtreeAt_adj G u _ _).mpr hab) ih
  have hnot_sum : (∑ U ∈ (successorClosedFinset Tu).filter (fun U ↦ u₀ ∉ U),
      (Polynomial.X : Polynomial ℝ) ^ U.card) = 1 := by simp [hnot]
  rw [hnot_sum]; congr 1
  let D := Digraph.sigma fun v : ↥(childrenFinset G u) ↦ subtreeAt G v.1
  have hprod : (∏ v ∈ childrenFinset G u, countingPoly (subtreeAt G v)) = countingPoly D := by
    rw [countingPoly_sigma, ← Finset.prod_coe_sort]
  rw [hprod, countingPoly_def, Finset.mul_sum]
  have hchild : ∀ x : subtreeSet G u, x ≠ u₀ →
      ∃! v : ↥(childrenFinset G u), x.1 ∈ subtreeSet G v.1 := fun x hx ↦ by
    obtain ⟨v, ⟨hvu, hxv⟩, huniq⟩ :=
      existsUnique_child_of_mem_subtreeSet_ne hfunc hacyc x.2 (fun h ↦ hx (Subtype.ext h))
    exact ⟨⟨v, mem_childrenFinset_iff.mpr hvu⟩, hxv,
      fun ⟨v', hv'⟩ hxv' ↦ Subtype.ext (huniq v' ⟨mem_childrenFinset_iff.mp hv', hxv'⟩)⟩
  let liftEmb : (Σ v : ↥(childrenFinset G u), subtreeSet G v.1) ↪ subtreeSet G u :=
    ⟨fun p ↦ ⟨p.2.1, p.2.2.tail (mem_childrenFinset_iff.mp p.1.2)⟩, by
      rintro ⟨v₁, y₁⟩ ⟨v₂, y₂⟩ heq
      have hy : y₁.1 = y₂.1 := congrArg Subtype.val heq
      have hy_rel : ReflTransGen G.Adj y₁.1 v₁.1 := y₁.2
      have hne : y₁.1 ≠ u := fun h ↦ by
        rw [h] at hy_rel; exact hacyc u (TransGen.tail' hy_rel (mem_childrenFinset_iff.mp v₁.2))
      have hv : v₁ = v₂ := (hchild ⟨y₁.1, y₁.2.tail (mem_childrenFinset_iff.mp v₁.2)⟩
        (fun h ↦ hne (congrArg Subtype.val h))).unique y₁.2 (hy ▸ y₂.2)
      subst hv; exact Sigma.ext rfl (heq_of_eq (Subtype.ext hy))⟩
  let liftSet (S : Finset (Σ v : ↥(childrenFinset G u), subtreeSet G v.1)) :
      Finset (subtreeSet G u) := insert u₀ (S.map liftEmb)
  have hu₀_notMem : ∀ S : Finset (Σ v : ↥(childrenFinset G u), subtreeSet G v.1),
      u₀ ∉ S.map liftEmb := by
    intro S hp; rcases Finset.mem_map.mp hp with ⟨⟨v, y⟩, -, hyu⟩
    have hy : y.1 = u := congrArg Subtype.val hyu
    have hy_rel : ReflTransGen G.Adj y.1 v.1 := y.2
    rw [hy] at hy_rel; exact hacyc u (TransGen.tail' hy_rel (mem_childrenFinset_iff.mp v.2))
  refine (Finset.sum_bij (fun S _ ↦ liftSet S) ?_ ?_ ?_ fun S _ ↦ ?_).symm
  · intro S hS
    simp only [Finset.mem_filter, mem_successorClosedFinset_iff, Classical.not_not] at hS ⊢
    refine ⟨?_, Finset.mem_insert_self _ _⟩
    intro x y hx hxy; have hxy' : G.Adj x.1 y.1 := (subtreeAt_adj G u _ _).mp hxy
    by_cases hy : y = u₀
    · subst hy; exact Finset.mem_insert_self _ _
    · rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact (hacyc u (TransGen.head' hxy' y.2)).elim
      · rcases Finset.mem_map.mp hx' with ⟨⟨v, z⟩, hzS, hzx⟩
        have hzx_val : z.1 = x.1 := congrArg Subtype.val hzx
        obtain ⟨vy, hvy, -⟩ := hchild y hy
        have hv_eq : v = vy := (hchild x (fun h ↦ by
          subst h; exact hacyc u (TransGen.head' hxy' y.2))).unique (hzx_val ▸ z.2) (.head hxy' hvy)
        subst hv_eq
        have hadj_D : D.Adj ⟨v, z⟩ ⟨v, ⟨y.1, hvy⟩⟩ :=
          (Digraph.sigma_adj_mk_mk (fun w : ↥(childrenFinset G u) ↦ subtreeAt G w.1)
            v z ⟨y.1, hvy⟩).mpr ((subtreeAt_adj G v.1 z ⟨y.1, hvy⟩).mpr (hzx_val ▸ hxy'))
        exact Finset.mem_insert_of_mem (Finset.mem_map.mpr
          ⟨⟨v, ⟨y.1, hvy⟩⟩, hS hzS hadj_D, Subtype.ext rfl⟩)
  · intro S₁ _ S₂ _ heq
    have hmap := congrArg (fun T ↦ T.erase u₀) heq
    simp only [liftSet, Finset.erase_insert (hu₀_notMem _)] at hmap
    exact Finset.map_inj.mp hmap
  · intro U hU
    simp only [Finset.mem_filter, mem_successorClosedFinset_iff, Classical.not_not] at hU
    rcases hU with ⟨hU_sc, hu₀U⟩
    let S : Finset (Σ v : ↥(childrenFinset G u), subtreeSet G v.1) :=
      Finset.univ.filter fun p ↦ liftEmb p ∈ U
    refine ⟨S, mem_successorClosedFinset_iff.mpr ?_, ?_⟩
    · rintro ⟨v₁, y₁⟩ ⟨v₂, y₂⟩ hp₁ hadj
      dsimp only [D] at hadj; rw [Digraph.sigma_def] at hadj
      rcases hadj with ⟨hv, hadj_v⟩; dsimp only at hv hadj_v; subst hv
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S] at hp₁ ⊢
      exact hU_sc hp₁ ((subtreeAt_adj G u _ _).mpr ((subtreeAt_adj G v₁.1 _ _).mp hadj_v))
    · ext x; by_cases hx : x = u₀
      · subst hx; simp [liftSet, hu₀U]
      · obtain ⟨v, hxv, -⟩ := hchild x hx
        simp only [liftSet, Finset.mem_insert, hx, false_or, Finset.mem_map, Finset.mem_filter,
          Finset.mem_univ, true_and, S]
        exact ⟨fun ⟨p, hpU, hpx⟩ ↦ hpx ▸ hpU, fun hxU ↦ ⟨⟨v, ⟨x.1, hxv⟩⟩, hxU, Subtype.ext rfl⟩⟩
  · dsimp only [liftSet]
    rw [Finset.card_insert_of_notMem (hu₀_notMem S), Finset.card_map, pow_succ']
/-- Recursive product formula for the successor-closed counting polynomial of `subtreeAt G u`. -/
theorem countingPoly_subtreeAt {V : Type*} [Fintype V] {G : Digraph V} {r : V}
    (hG : IsVertexRootedTree G r) (u : V) :
    countingPoly (subtreeAt G u) =
      1 + Polynomial.X * ∏ v ∈ childrenFinset G u, countingPoly (subtreeAt G v) :=
  countingPoly_subtreeAt_of_functional_acyclic hG.isFunctional hG.isAcyclic u
/-- At an in-tree leaf `u`, `subtreeAt G u` has counting polynomial `1 + X`. -/
theorem countingPoly_subtreeAt_of_isInTreeLeaf {V : Type*} [Finite V] {G : Digraph V} {r u : V}
    (hG : IsVertexRootedTree G r) (hu : G.IsInTreeLeaf u) :
    countingPoly (subtreeAt G u) = 1 + Polynomial.X := by
  cases nonempty_fintype V
  rw [countingPoly_subtreeAt hG u, childrenFinset_eq_empty_iff.mpr hu, Finset.prod_empty, mul_one]
/-- Piecewise leaf/internal recurrence for `countingPoly (subtreeAt G u)`. -/
theorem countingPoly_subtreeAt_ite {V : Type*} [Fintype V] {G : Digraph V} {r : V}
    (hG : IsVertexRootedTree G r) (u : V) [Decidable (G.IsInTreeLeaf u)] :
    countingPoly (subtreeAt G u) =
      if G.IsInTreeLeaf u then 1 + Polynomial.X
      else 1 + Polynomial.X * ∏ v ∈ childrenFinset G u, countingPoly (subtreeAt G v) := by
  split_ifs with hu
  · exact countingPoly_subtreeAt_of_isInTreeLeaf hG hu
  · exact countingPoly_subtreeAt hG u
/-- Root recurrence for the counting polynomial of a finite vertex-rooted tree `(G, r)`. -/
theorem countingPoly_of_isVertexRootedTree {V : Type*} [Fintype V] {G : Digraph V} {r : V}
    (hG : IsVertexRootedTree G r) :
    countingPoly G =
      1 + Polynomial.X * ∏ v ∈ childrenFinset G r, countingPoly (subtreeAt G v) :=
  (countingPoly_subtreeAt_root hG).symm.trans (countingPoly_subtreeAt hG r)
end VertexRootedSubtrees

/-! ### Section 2: Cycle-Rooted Tree Counting Polynomial Formula -/

section CycleRootedTreeFormula
private lemma nonempty_iff_root_mem_of_isVertexRootedTree {V : Type*} {G : Digraph V}
    {r : V} (hG : IsVertexRootedTree G r) {U : Finset V} (hU : IsSuccessorClosed G (U : Set V)) :
    U ≠ ∅ ↔ r ∈ U := by
  refine ⟨fun hne ↦ ?_, fun hr h ↦ by subst h; simp at hr⟩
  obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  exact hU.mem_of_reflTransGen hx
    (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨((isVertexRootedTree_iff.mp hG).2.2 x).choose⟩)
private lemma reflTransGen_cycleRootedOfTrees_roots {ℓ : ℕ} {β : Fin ℓ → Type*}
    (T : ∀ i, Digraph (β i)) (r : ∀ i, β i) (i j : Fin ℓ) :
    ReflTransGen (cycleRootedOfTrees T r).Adj ⟨i, r i⟩ ⟨j, r j⟩ := by
  by_cases hℓ2 : 2 ≤ ℓ
  · have hstep : ∀ k : ℕ, ReflTransGen (cycleRootedOfTrees T r).Adj ⟨i, r i⟩
        ⟨⟨(i.val + k) % ℓ, Nat.mod_lt _ i.pos⟩, r _⟩ := fun k ↦ by
      induction k with
      | zero =>
        have hi : (⟨(i.val + 0) % ℓ, Nat.mod_lt _ i.pos⟩ : Fin ℓ) = i :=
          Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
        rw [hi]
      | succ m ih =>
        let cur : Fin ℓ := ⟨(i.val + m) % ℓ, Nat.mod_lt _ i.pos⟩
        let nxt : Fin ℓ := ⟨(i.val + (m + 1)) % ℓ, Nat.mod_lt _ i.pos⟩
        have hmod : (cur.val + 1) % ℓ = nxt.val := by
          dsimp only [cur, nxt]; rw [Nat.mod_add_mod, Nat.add_assoc]
        have hne : cur ≠ nxt := fun heq ↦ by
          have hval : (cur.val + 1) % ℓ = cur.val := hmod.trans (congrArg Fin.val heq.symm)
          have hlt := cur.isLt
          by_cases h1 : cur.val + 1 < ℓ
          · rw [Nat.mod_eq_of_lt h1] at hval; omega
          · rw [show cur.val + 1 = ℓ by omega, Nat.mod_self] at hval; omega
        exact ih.tail ((cycleRootedOfTrees_adj T r ⟨cur, r cur⟩ ⟨nxt, r nxt⟩).mpr
          (.inr ⟨rfl, hne, hmod, rfl⟩))
    have htarget := hstep (j.val + ℓ - i.val)
    have hidx : (⟨(i.val + (j.val + ℓ - i.val)) % ℓ, Nat.mod_lt _ i.pos⟩ : Fin ℓ) = j := by
      apply Fin.ext; dsimp only; have hi := i.isLt
      rw [show i.val + (j.val + ℓ - i.val) = j.val + ℓ by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt j.isLt]
    rwa [hidx] at htarget
  · have hℓ1 : ℓ = 1 := by have := i.pos; omega
    subst hℓ1; have hij : i = j := Subsingleton.elim i j; subst hij; exact .refl
/-- Counting polynomial formula for `cycleRootedOfTrees T r` (`1 ≤ ℓ`):
`countingPoly (cycleRootedOfTrees T r) = 1 + ∏ i : Fin ℓ, (countingPoly (T i) - 1)`. -/
theorem countingPoly_cycleRootedOfTrees {ℓ : ℕ} {β : Fin ℓ → Type*} [∀ i, Fintype (β i)]
    {T : ∀ i, Digraph (β i)} {r : ∀ i, β i} (hℓ : 1 ≤ ℓ)
    (hT : ∀ i, IsVertexRootedTree (T i) (r i)) :
    countingPoly (cycleRootedOfTrees T r) = 1 + ∏ i : Fin ℓ, (countingPoly (T i) - 1) := by
  classical
  let C := cycleRootedOfTrees T r; let i₀ : Fin ℓ := ⟨0, hℓ⟩
  let r₀ : Σ i : Fin ℓ, β i := ⟨i₀, r i₀⟩
  rw [countingPoly_def, ← Finset.sum_filter_add_sum_filter_not (successorClosedFinset C)
    (fun U ↦ r₀ ∉ U)]
  have hnot : (successorClosedFinset C).filter (fun U ↦ r₀ ∉ U) = {∅} := by
    ext U; simp only [Finset.mem_filter, mem_successorClosedFinset_iff, Finset.mem_singleton]
    refine ⟨fun ⟨hU, hr₀⟩ ↦ Finset.eq_empty_iff_forall_notMem.mpr fun ⟨i, w⟩ hw ↦ hr₀ ?_,
      fun h ↦ by subst h; simp⟩
    have hw_ri : ReflTransGen (T i).Adj w (r i) := Digraph.nonempty_arrowWalk_iff_reflTransGen.mp
      ⟨((isVertexRootedTree_iff.mp (hT i)).2.2 w).choose⟩
    have hw_C : ReflTransGen C.Adj ⟨i, w⟩ ⟨i, r i⟩ := ReflTransGen.head_induction_on hw_ri
      (motive := fun a _ ↦ ReflTransGen C.Adj ⟨i, a⟩ ⟨i, r i⟩) .refl
      fun {_ b} hab _ ih ↦ ReflTransGen.head (b := ⟨i, b⟩)
        ((cycleRootedOfTrees_adj T r _ _).mpr (.inl ⟨rfl, hab⟩)) ih
    exact hU.mem_of_reflTransGen hw (hw_C.trans (reflTransGen_cycleRootedOfTrees_roots T r i i₀))
  have hnot_sum : (∑ U ∈ (successorClosedFinset C).filter (fun U ↦ r₀ ∉ U),
      (Polynomial.X : Polynomial ℝ) ^ U.card) = 1 := by simp [hnot]
  rw [hnot_sum]; congr 1
  have herase : ∀ i : Fin ℓ, countingPoly (T i) - 1 =
      ∑ U ∈ (successorClosedFinset (T i)).erase ∅, (Polynomial.X : Polynomial ℝ) ^ U.card := by
    intro i; have hemp : (∅ : Finset (β i)) ∈ successorClosedFinset (T i) := by simp
    have hsum := Finset.add_sum_erase (successorClosedFinset (T i))
      (fun U : Finset (β i) ↦ (Polynomial.X : Polynomial ℝ) ^ U.card) hemp
    rw [Finset.card_empty, pow_zero, ← countingPoly_def] at hsum
    exact sub_eq_of_eq_add' hsum.symm
  simp_rw [herase]; rw [Finset.prod_univ_sum]
  refine (Finset.sum_bij
    (fun (f : ∀ i : Fin ℓ, Finset (β i)) _ ↦ Finset.univ.filter fun x : Σ i, β i ↦ x.2 ∈ f x.1)
    ?_ ?_ ?_ fun f _ ↦ ?_).symm
  · intro f hf
    have hf_mem : ∀ i, f i ∈ (successorClosedFinset (T i)).erase ∅ := fun i ↦
      (Fintype.mem_piFinset.mp hf) i
    have hr_in : ∀ i, r i ∈ f i := fun i ↦ by
      rcases Finset.mem_erase.mp (hf_mem i) with ⟨hne, hsc⟩
      exact (nonempty_iff_root_mem_of_isVertexRootedTree (hT i)
        (mem_successorClosedFinset_iff.mp hsc)).mp hne
    simp only [Finset.mem_filter, mem_successorClosedFinset_iff, Classical.not_not, Finset.mem_univ,
      true_and]
    refine ⟨?_, hr_in i₀⟩
    rintro ⟨i₁, w₁⟩ ⟨i₂, w₂⟩ hw₁ hadj
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ ⊢
    rcases (cycleRootedOfTrees_adj T r ⟨i₁, w₁⟩ ⟨i₂, w₂⟩).mp hadj with ⟨hi, hadj_t⟩ | ⟨-, -, -, hw₂⟩
    · dsimp only at hi hadj_t; subst hi
      exact (mem_successorClosedFinset_iff.mp (Finset.mem_of_mem_erase (hf_mem i₁))) hw₁ hadj_t
    · dsimp only at hw₂; rw [hw₂]; exact hr_in i₂
  · intro f₁ _ f₂ _ heq; funext i; ext w; simpa using Finset.ext_iff.mp heq ⟨i, w⟩
  · intro U hU
    simp only [Finset.mem_filter, mem_successorClosedFinset_iff, Classical.not_not] at hU
    rcases hU with ⟨hU_sc, hr₀U⟩
    let f : ∀ i : Fin ℓ, Finset (β i) := fun i ↦ Finset.univ.filter fun w ↦ ⟨i, w⟩ ∈ U
    refine ⟨f, Fintype.mem_piFinset.mpr fun i ↦ Finset.mem_erase.mpr ⟨?_, ?_⟩, ?_⟩
    · have hri : (⟨i, r i⟩ : Σ j, β j) ∈ U :=
        hU_sc.mem_of_reflTransGen hr₀U (reflTransGen_cycleRootedOfTrees_roots T r i₀ i)
      exact Finset.ne_empty_of_mem (by simp [f, hri] : r i ∈ f i)
    · rw [mem_successorClosedFinset_iff]; intro w₁ w₂ hw₁ hw₁₂
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, f] at hw₁ ⊢
      exact hU_sc hw₁ ((cycleRootedOfTrees_adj T r ⟨i, w₁⟩ ⟨i, w₂⟩).mpr (.inl ⟨rfl, hw₁₂⟩))
    · ext ⟨i, w⟩; simp [f]
  · have heq : (Finset.univ.filter fun x : Σ i : Fin ℓ, β i ↦ x.2 ∈ f x.1) = Finset.univ.sigma f :=
      by ext ⟨i, w⟩; simp
    rw [heq, Finset.card_sigma, ← Finset.prod_pow_eq_pow_sum]

/-- The finite set of cycle vertices of a finite digraph `G`. -/
noncomputable def cycleVertexFinset {V : Type*} [Fintype V] (G : Digraph V) : Finset V :=
  @Finset.filter V (fun v ↦ v ∈ cycleVertexSet G) (Classical.decPred _) Finset.univ
lemma cycleVertexFinset_def {V : Type*} [Fintype V] (G : Digraph V) :
    cycleVertexFinset G =
      @Finset.filter V (fun v ↦ v ∈ cycleVertexSet G) (Classical.decPred _) Finset.univ := rfl
@[simp, grind =] theorem mem_cycleVertexFinset_iff {V : Type*} [Fintype V] {G : Digraph V}
    {v : V} : v ∈ cycleVertexFinset G ↔ v ∈ cycleVertexSet G := by simp [cycleVertexFinset_def]
@[simp] theorem card_cycleVertexFinset {V : Type*} [Fintype V] (G : Digraph V) :
    (cycleVertexFinset G).card = cycleLen G := by rw [cycleLen_def, cycleVertexFinset_def]
/-- Isomorphic finite digraphs have the same `cycleLen`. -/
theorem cycleLen_eq_of_iso {V W : Type*} [Fintype V] [Fintype W] {G : Digraph V} {H : Digraph W}
    (φ : G.Iso H) : cycleLen G = cycleLen H := by
  rw [← card_cycleVertexFinset, ← card_cycleVertexFinset]
  refine Finset.card_bij (fun v _ ↦ φ v) (fun v hv ↦ ?_) (fun _ _ _ _ h ↦ φ.injective h)
    fun w hw ↦ ⟨φ.symm w, ?_, φ.apply_symm_apply w⟩
  · rw [mem_cycleVertexFinset_iff, mem_cycleVertexSet_iff] at hv ⊢
    exact TransGen.head_induction_on hv (motive := fun a _ ↦ TransGen H.Adj (φ a) (φ v))
      (fun hab ↦ .single (φ.map_rel_iff.mpr hab)) fun hab _ ih ↦ .head (φ.map_rel_iff.mpr hab) ih
  · rw [mem_cycleVertexFinset_iff, mem_cycleVertexSet_iff] at hw ⊢
    exact TransGen.head_induction_on hw (motive := fun a _ ↦ TransGen G.Adj (φ.symm a) (φ.symm w))
      (fun hab ↦ .single (φ.symm.map_rel_iff.mpr hab))
      fun hab _ ih ↦ .head (φ.symm.map_rel_iff.mpr hab) ih
/-- Spanning subdigraph of `G` retaining only outgoing arcs from non-cycle vertices. -/
def nonCycleGraph {V : Type*} (G : Digraph V) : Digraph V where
  Adj x y := G.Adj x y ∧ x ∉ cycleVertexSet G
lemma nonCycleGraph_def {V : Type*} (G : Digraph V) :
    nonCycleGraph G = ⟨fun x y ↦ G.Adj x y ∧ x ∉ cycleVertexSet G⟩ := rfl
@[simp, grind =] theorem nonCycleGraph_adj {V : Type*} (G : Digraph V) (x y : V) :
    (nonCycleGraph G).Adj x y ↔ G.Adj x y ∧ x ∉ cycleVertexSet G := .rfl
/-- `nonCycleGraph G` is a spanning subdigraph of `G`. -/
theorem nonCycleGraph_le {V : Type*} (G : Digraph V) : nonCycleGraph G ≤ G := fun _ _ h ↦ h.1
/-- `nonCycleGraph G` is directed-acyclic for every digraph `G`. -/
theorem isAcyclic_nonCycleGraph {V : Type*} (G : Digraph V) : (nonCycleGraph G).IsAcyclic := by
  intro x hxx
  exact (TransGen.head'_iff.mp hxx).choose_spec.1.2
    (mem_cycleVertexSet_iff.mpr (TransGen.mono (nonCycleGraph_le G) x x hxx))
/-- In any finite functional digraph `G`, `subtreeAt (nonCycleGraph G) u` is a vertex-rooted tree
rooted at `⟨u, .refl⟩`. -/
theorem isVertexRootedTree_subtreeAt_nonCycleGraph {V : Type*} [Finite V] {G : Digraph V}
    (hfunc : IsFunctional G) (u : V) :
    IsVertexRootedTree (subtreeAt (nonCycleGraph G) u) ⟨u, .refl⟩ :=
  isVertexRootedTree_subtreeAt_of_functional_acyclic (hfunc.anti (nonCycleGraph_le G))
    (isAcyclic_nonCycleGraph G) u
/-- For a cycle-rooted tree `G` with witness cycle `c : Fin ℓ ↪ V`, `cycleVertexSet G` equals
`Set.range c`. -/
theorem cycleVertexSet_eq_range_of_isCycleRootedTree {V : Type*} {G : Digraph V}
    (hfunc : IsFunctional G) {ℓ : ℕ} {c : Fin ℓ ↪ V} (hℓ : 2 ≤ ℓ)
    (hc : ∀ i : Fin ℓ, G.Adj (c i) (c ⟨(i.val + 1) % ℓ, Nat.mod_lt _ i.pos⟩))
    (hreach : ∀ v : V, ∃ i : Fin ℓ, ReflTransGen G.Adj v (c i)) :
    cycleVertexSet G = Set.range c := by
  have hstep : ∀ (i : Fin ℓ) (k : ℕ), 1 ≤ k →
      TransGen G.Adj (c i) (c ⟨(i.val + k) % ℓ, Nat.mod_lt _ i.pos⟩) := fun i k hk ↦ by
    induction k with
    | zero => omega
    | succ m ih =>
      by_cases hm : m = 0
      · subst hm; exact .single (hc i)
      · have hprev := ih (by omega); let j : Fin ℓ := ⟨(i.val + m) % ℓ, Nat.mod_lt _ i.pos⟩
        have hmod : (⟨(j.val + 1) % ℓ, Nat.mod_lt _ j.pos⟩ : Fin ℓ) =
            ⟨(i.val + (m + 1)) % ℓ, Nat.mod_lt _ i.pos⟩ := by
          apply Fin.ext; dsimp only [j]; rw [Nat.mod_add_mod, Nat.add_assoc]
        exact hprev.tail (hmod ▸ hc j)
  have hback : ∀ {u w : V}, TransGen G.Adj u u → ReflTransGen G.Adj u w → ReflTransGen G.Adj w u :=
    fun hu huw ↦ by
      induction huw using ReflTransGen.head_induction_on with
      | refl => exact hu.to_reflTransGen
      | @head x y hxy _ ih =>
        obtain ⟨z, hxz, hzx⟩ := TransGen.head'_iff.mp hu
        have hzy : z = y := hfunc.eq_of_adj hxz hxy; subst hzy
        exact (ih (TransGen.tail' hzx hxz)).trans hzx
  ext v; simp only [mem_cycleVertexSet_iff]; refine ⟨fun hv ↦ ?_, ?_⟩
  · obtain ⟨i, hvi⟩ := hreach v
    exact ReflTransGen.rec (motive := fun w _ ↦ w ∈ Set.range c) ⟨i, rfl⟩
      (fun {_ y} _ hxy ⟨j, hj⟩ ↦
        ⟨⟨(j.val + 1) % ℓ, Nat.mod_lt _ j.pos⟩, (hfunc.eq_of_adj (hj ▸ hxy) (hc j)).symm⟩)
      (hback hv hvi)
  · rintro ⟨i, rfl⟩; have hs := hstep i ℓ (by omega)
    have hmod : (⟨(i.val + ℓ) % ℓ, Nat.mod_lt _ i.pos⟩ : Fin ℓ) = i :=
      Fin.ext (by dsimp only; rw [Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt])
    rwa [hmod] at hs
/-- Every vertex `v` of a finite cycle-rooted tree reaches a unique cycle vertex `c i` in
`nonCycleGraph G`. -/
theorem existsUnique_nonCycleGraph_reach {V : Type*} [Finite V] {G : Digraph V}
    (hfunc : IsFunctional G) {ℓ : ℕ} {c : Fin ℓ ↪ V} (hℓ : 2 ≤ ℓ)
    (hc : ∀ i : Fin ℓ, G.Adj (c i) (c ⟨(i.val + 1) % ℓ, Nat.mod_lt _ i.pos⟩))
    (hreach : ∀ v : V, ∃ i : Fin ℓ, ReflTransGen G.Adj v (c i)) (v : V) :
    ∃! i : Fin ℓ, v ∈ subtreeSet (nonCycleGraph G) (c i) := by
  classical
  have hrange := cycleVertexSet_eq_range_of_isCycleRootedTree hfunc hℓ hc hreach
  let G' := nonCycleGraph G; have hG'_acyc := isAcyclic_nonCycleGraph G
  have : IsTrans V (flip (TransGen G'.Adj)) := ⟨fun _ _ _ h₁ h₂ ↦ h₂.trans h₁⟩
  have : Std.Irrefl (flip (TransGen G'.Adj)) := ⟨hG'_acyc⟩
  have hwf := Finite.wellFounded_of_trans_of_irrefl (flip (TransGen G'.Adj))
  obtain ⟨i, hvi⟩ : ∃ i : Fin ℓ, v ∈ subtreeSet G' (c i) :=
    hwf.induction (C := fun y ↦ ∃ i : Fin ℓ, y ∈ subtreeSet G' (c i)) v fun y ih ↦
      if hy : y ∈ cycleVertexSet G then by
        rw [hrange] at hy; rcases hy with ⟨i, rfl⟩; exact ⟨i, .refl⟩
      else by
        obtain ⟨i₀, hyi₀⟩ := hreach y
        obtain ⟨z, hyz⟩ : ∃ z, G.Adj y z := by
          rcases ReflTransGen.head_induction_on hyi₀
            (motive := fun a _ ↦ a = c i₀ ∨ ∃ z, G.Adj a z) (.inl rfl)
            (fun {a b} hab _ _ ↦ .inr ⟨b, hab⟩) with rfl | hex'
          · rw [hrange] at hy; exact (hy ⟨i₀, rfl⟩).elim
          · exact hex'
        obtain ⟨j, hzj⟩ := ih z (.single ⟨hyz, hy⟩); exact ⟨j, .head ⟨hyz, hy⟩ hzj⟩
  refine ⟨i, hvi, fun j hvj ↦ c.injective ?_⟩
  rcases reflTransGen_comparable (hfunc.anti (nonCycleGraph_le G)) hvj hvi with hji | hij
  · rcases ReflTransGen.head_induction_on hji
      (motive := fun a _ ↦ a = c i ∨ ∃ w, G'.Adj a w) (.inl rfl)
      (fun {a b} hab _ _ ↦ .inr ⟨b, hab⟩) with heq | ⟨w, hcw⟩
    exacts [heq, (hcw.2 (hrange ▸ ⟨j, rfl⟩)).elim]
  · rcases ReflTransGen.head_induction_on hij
      (motive := fun a _ ↦ a = c j ∨ ∃ w, G'.Adj a w) (.inl rfl)
      (fun {a b} hab _ _ ↦ .inr ⟨b, hab⟩) with heq | ⟨w, hcw⟩
    exacts [heq.symm, (hcw.2 (hrange ▸ ⟨i, rfl⟩)).elim]
/-- Canonical isomorphism from a finite cycle-rooted tree `G` to `cycleRootedOfTrees` of its
attached `nonCycleGraph` subtrees. -/
noncomputable def isoCycleRootedOfNonCycleTrees {V : Type*} [Finite V] {G : Digraph V}
    (hfunc : IsFunctional G) {ℓ : ℕ} {c : Fin ℓ ↪ V} (hℓ : 2 ≤ ℓ)
    (hc : ∀ i : Fin ℓ, G.Adj (c i) (c ⟨(i.val + 1) % ℓ, Nat.mod_lt _ i.pos⟩))
    (hreach : ∀ v : V, ∃ i : Fin ℓ, ReflTransGen G.Adj v (c i)) :
    G.Iso (cycleRootedOfTrees (fun i : Fin ℓ ↦ subtreeAt (nonCycleGraph G) (c i))
      (fun i : Fin ℓ ↦ ⟨c i, .refl⟩)) := by
  classical
  have hrange := cycleVertexSet_eq_range_of_isCycleRootedTree hfunc hℓ hc hreach
  have huniq := existsUnique_nonCycleGraph_reach hfunc hℓ hc hreach
  let idx (v : V) : Fin ℓ := (huniq v).choose
  have hidx_uniq {v : V} {i : Fin ℓ} (hv : v ∈ subtreeSet (nonCycleGraph G) (c i)) : i = idx v :=
    (huniq v).choose_spec.2 i hv
  refine RelIso.symm
    { toFun := fun x ↦ x.2.1, invFun := fun v ↦ ⟨idx v, ⟨v, (huniq v).choose_spec.1⟩⟩
      left_inv := fun ⟨i, ⟨v, hv⟩⟩ ↦ by have hi : i = idx v := hidx_uniq hv; subst hi; rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := ?_ }
  rintro ⟨i, ⟨u, hu⟩⟩ ⟨j, ⟨v, hv⟩⟩
  change G.Adj u v ↔ (cycleRootedOfTrees (fun i : Fin ℓ ↦ subtreeAt (nonCycleGraph G) (c i))
    (fun i : Fin ℓ ↦ ⟨c i, .refl⟩)).Adj ⟨i, ⟨u, hu⟩⟩ ⟨j, ⟨v, hv⟩⟩
  rw [cycleRootedOfTrees_adj]
  by_cases huc : u ∈ cycleVertexSet G
  · rcases (hrange ▸ huc : u ∈ Set.range c) with ⟨k, rfl⟩
    have hki : k = i := (hidx_uniq .refl).trans (hidx_uniq hu).symm; subst hki
    let j' : Fin ℓ := ⟨(k.val + 1) % ℓ, Nat.mod_lt _ k.pos⟩
    have hkj' : k ≠ j' := fun heq ↦ by
      have hval : (k.val + 1) % ℓ = k.val := (congrArg Fin.val heq).symm
      have hlt := k.isLt
      by_cases h1 : k.val + 1 < ℓ
      · rw [Nat.mod_eq_of_lt h1] at hval; omega
      · rw [show k.val + 1 = ℓ by omega, Nat.mod_self] at hval; omega
    refine ⟨fun huv ↦ ?_, ?_⟩
    · have hv_eq : v = c j' := hfunc.eq_of_adj huv (hc k); subst hv_eq
      have hj'j : j' = j := (hidx_uniq .refl).trans (hidx_uniq hv).symm; subst hj'j
      exact .inr ⟨rfl, hkj', rfl, rfl⟩
    · rintro (⟨heq, hadj⟩ | ⟨-, -, hmod, hv_eq⟩)
      · dsimp only at heq hadj; subst heq
        rw [subtreeAt_adj, nonCycleGraph_adj] at hadj; exact (hadj.2 huc).elim
      · dsimp only at hmod hv_eq; have hj_eq : j = j' := Fin.ext hmod.symm; subst hj_eq
        have hv_c : v = c j' := congrArg Subtype.val hv_eq; exact hv_c ▸ hc k
  · refine ⟨fun huv ↦ ?_, ?_⟩
    · have hij : i = j := (hidx_uniq hu).trans (hidx_uniq (.head ⟨huv, huc⟩ hv)).symm
      subst hij; exact .inl ⟨rfl, (subtreeAt_adj _ _ _ _).mpr ⟨huv, huc⟩⟩
    · rintro (⟨heq, hadj⟩ | ⟨hu_r, -⟩)
      · dsimp only at heq hadj; subst heq; exact ((subtreeAt_adj _ _ _ _).mp hadj).1
      · exact (huc (hrange ▸ ⟨i, (congrArg Subtype.val hu_r).symm⟩)).elim
/-- Intrinsic counting polynomial formula for a finite cycle-rooted tree `G`. -/
theorem countingPoly_of_isCycleRootedTree {V : Type*} [Fintype V] {G : Digraph V}
    (hG : IsCycleRootedTree G) :
    countingPoly G =
      1 + ∏ u ∈ cycleVertexFinset G, (countingPoly (subtreeAt (nonCycleGraph G) u) - 1) := by
  obtain ⟨_, hfunc, ℓ, c, hℓ, hc, hreach⟩ := isCycleRootedTree_iff.mp hG
  rw [countingPoly_eq_of_iso (isoCycleRootedOfNonCycleTrees hfunc hℓ hc hreach),
    countingPoly_cycleRootedOfTrees (by omega)
      (fun i ↦ isVertexRootedTree_subtreeAt_nonCycleGraph hfunc (c i))]
  have hrange := cycleVertexSet_eq_range_of_isCycleRootedTree hfunc hℓ hc hreach
  have hfin : cycleVertexFinset G = Finset.univ.map c := by
    ext v; simp [mem_cycleVertexFinset_iff, hrange]
  rw [hfin, Finset.prod_map]
end CycleRootedTreeFormula

/-! ### Section 3: Functional Digraph Counting Polynomial Decomposition -/

section FunctionalDecompositionPoly
/-- Product decomposition of `countingPoly` on `(Digraph.sigma Tv).sum (Digraph.sigma Tc)`. -/
theorem countingPoly_functional_decomposition {sv sc : ℕ} {α : Fin sv → Type*}
    {γ : Fin sc → Type*} [∀ i, Fintype (α i)] [∀ j, Fintype (γ j)]
    (Tv : ∀ i, Digraph (α i)) (Tc : ∀ j, Digraph (γ j)) :
    countingPoly ((Digraph.sigma Tv).sum (Digraph.sigma Tc)) =
      (∏ i, countingPoly (Tv i)) * ∏ j, countingPoly (Tc j) := by
  rw [countingPoly_sum, countingPoly_sigma, countingPoly_sigma]
/-- Product decomposition of `countingPoly G` across an isomorphism with a disjoint union of
indexed component families. -/
theorem countingPoly_of_iso_functional_decomposition {V : Type*} [Fintype V] {G : Digraph V}
    {sv sc : ℕ} {α : Fin sv → Type*} {γ : Fin sc → Type*}
    [∀ i, Fintype (α i)] [∀ j, Fintype (γ j)]
    {Tv : ∀ i, Digraph (α i)} {Tc : ∀ j, Digraph (γ j)}
    (φ : G.Iso ((Digraph.sigma Tv).sum (Digraph.sigma Tc))) :
    countingPoly G = (∏ i, countingPoly (Tv i)) * ∏ j, countingPoly (Tc j) := by
  rw [countingPoly_eq_of_iso φ, countingPoly_functional_decomposition]
/-- Expanded product formula for `countingPoly G` when `G` decomposes into vertex-rooted trees
`(Tv i, rv i)` and cycle-rooted trees `Tc j`. -/
theorem countingPoly_of_iso_functional_decomposition_expanded {V : Type*} [Fintype V]
    {G : Digraph V} {sv sc : ℕ} {α : Fin sv → Type*} {γ : Fin sc → Type*}
    [∀ i, Fintype (α i)] [∀ j, Fintype (γ j)]
    {Tv : ∀ i, Digraph (α i)} {rv : ∀ i, α i} {Tc : ∀ j, Digraph (γ j)}
    (hTv : ∀ i, IsVertexRootedTree (Tv i) (rv i)) (hTc : ∀ j, IsCycleRootedTree (Tc j))
    (φ : G.Iso ((Digraph.sigma Tv).sum (Digraph.sigma Tc))) :
    countingPoly G =
      (∏ i, (1 + Polynomial.X * ∏ v ∈ childrenFinset (Tv i) (rv i),
        countingPoly (subtreeAt (Tv i) v))) *
      ∏ j, (1 + ∏ u ∈ cycleVertexFinset (Tc j),
        (countingPoly (subtreeAt (nonCycleGraph (Tc j)) u) - 1)) := by
  rw [countingPoly_of_iso_functional_decomposition φ]; congr 1
  · exact Finset.prod_congr rfl fun i _ ↦ countingPoly_of_isVertexRootedTree (hTv i)
  · exact Finset.prod_congr rfl fun j _ ↦ countingPoly_of_isCycleRootedTree (hTc j)
/-- Every finite loopless functional digraph admits a decomposition into vertex-rooted trees and
cycle-rooted trees whose counting polynomials multiply to `countingPoly G`. -/
theorem exists_countingPoly_functional_decomposition.{u} {V : Type u} [Fintype V] {G : Digraph V}
    (hloop : G.IsLoopless) (hfunc : IsFunctional G) :
    ∃ (sv sc : ℕ) (α : Fin sv → Type u) (γ : Fin sc → Type u)
      (_ : ∀ i, Fintype (α i)) (_ : ∀ j, Fintype (γ j))
      (Tv : ∀ i, Digraph (α i)) (rv : ∀ i, α i) (Tc : ∀ j, Digraph (γ j)),
      (∀ i, IsVertexRootedTree (Tv i) (rv i)) ∧ (∀ j, IsCycleRootedTree (Tc j)) ∧
      Nonempty (G.Iso ((Digraph.sigma Tv).sum (Digraph.sigma Tc))) ∧
      countingPoly G = (∏ i, countingPoly (Tv i)) * ∏ j, countingPoly (Tc j) := by
  obtain ⟨sv, sc, α, γ, instα, instγ, Tv, rv, Tc, hTv, hTc, ⟨φ⟩⟩ :=
    exists_functional_digraph_decomposition hloop hfunc
  exact ⟨sv, sc, α, γ, instα, instγ, Tv, rv, Tc, hTv, hTc, ⟨φ⟩,
    countingPoly_of_iso_functional_decomposition φ⟩
end FunctionalDecompositionPoly

/-! ### Section 4: Closed-Form Generating Functions of Elementary Digraphs -/

section ElementaryCorollaries
/-- The vertex-rooted star `vertexRootedStar s` has counting polynomial `1 + X * (1 + X) ^ s`. -/
@[simp] theorem countingPoly_vertexRootedStar (s : ℕ) :
    countingPoly (vertexRootedStar s) = 1 + Polynomial.X * (1 + Polynomial.X) ^ s := by
  have htree := isVertexRootedTree_vertexRootedStar s
  rw [countingPoly_of_isVertexRootedTree htree]
  have hchildren : childrenFinset (vertexRootedStar s) 0 = Finset.univ.erase 0 := by
    ext v; simp [mem_childrenFinset_iff, vertexRootedStar_adj]
  have hleaf : ∀ v ∈ Finset.univ.erase (0 : Fin (s + 1)),
      countingPoly (subtreeAt (vertexRootedStar s) v) = 1 + Polynomial.X := fun v hv ↦ by
    refine countingPoly_subtreeAt_of_isInTreeLeaf htree ?_
    rw [Digraph.isInTreeLeaf_iff, Set.eq_empty_iff_forall_notMem]
    intro w hw; rw [Digraph.mem_childrenSet_iff, vertexRootedStar_adj] at hw
    exact (Finset.ne_of_mem_erase hv) hw.2
  rw [hchildren, Finset.prod_congr rfl hleaf, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]; simp
/-- The cycle-rooted star `cycleRootedStar s` (`1 ≤ ℓ`) has counting polynomial
`1 + X ^ ℓ * ∏ i : Fin ℓ, (1 + X) ^ s i`. -/
theorem countingPoly_cycleRootedStar {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (s : Fin ℓ → ℕ) :
    countingPoly (cycleRootedStar s) =
      1 + Polynomial.X ^ ℓ * ∏ i : Fin ℓ, (1 + Polynomial.X) ^ s i := by
  rw [cycleRootedStar_def,
    countingPoly_cycleRootedOfTrees hℓ (fun i ↦ isVertexRootedTree_vertexRootedStar (s i))]
  simp_rw [countingPoly_vertexRootedStar, add_sub_cancel_left]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
/-- The concentrated cycle-rooted star `concentratedCycleRootedStar ℓ s` (`1 ≤ ℓ`) has counting
polynomial `1 + X ^ ℓ * (1 + X) ^ s`. -/
@[simp] theorem countingPoly_concentratedCycleRootedStar {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (s : ℕ) :
    countingPoly (concentratedCycleRootedStar ℓ s) =
      1 + Polynomial.X ^ ℓ * (1 + Polynomial.X) ^ s := by
  rw [concentratedCycleRootedStar_def, countingPoly_cycleRootedStar hℓ]
  let i₀ : Fin ℓ := ⟨0, hℓ⟩
  have hprod : (∏ i : Fin ℓ, (1 + (Polynomial.X : Polynomial ℝ)) ^
      (if i.val = 0 then s else 0)) = (1 + Polynomial.X) ^ s := by
    rw [Finset.prod_eq_single i₀]
    · simp [i₀]
    · intro i _ hi; have hne : i.val ≠ 0 := fun h ↦ hi (Fin.ext h); simp [hne]
    · intro hi₀; exact (hi₀ (Finset.mem_univ i₀)).elim
  rw [hprod]
/-- The directed cycle `cycleDigraph ℓ` (`1 ≤ ℓ`) has counting polynomial `1 + X ^ ℓ`. -/
@[simp] theorem countingPoly_cycleDigraph {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    countingPoly (cycleDigraph ℓ) = 1 + Polynomial.X ^ ℓ := by
  rw [countingPoly_eq_of_iso (cycleDigraphIsoConcentratedCycleRootedStarZero ℓ),
    countingPoly_concentratedCycleRootedStar hℓ 0, pow_zero, mul_one]
/-- The vertex-rooted path `vertexRootedPath p` has counting polynomial
`∑ i ∈ Finset.range (p + 2), X ^ i`. -/
@[simp] theorem countingPoly_vertexRootedPath (p : ℕ) :
    countingPoly (vertexRootedPath p) = ∑ i ∈ Finset.range (p + 2), Polynomial.X ^ i := by
  induction p with
  | zero =>
    have htree := isVertexRootedTree_vertexRootedPath 0
    have hleaf : (vertexRootedPath 0).IsInTreeLeaf 0 := by
      rw [Digraph.isInTreeLeaf_iff, Set.eq_empty_iff_forall_notMem]
      intro w hw; rw [Digraph.mem_childrenSet_iff, vertexRootedPath_adj] at hw
      have := w.isLt; omega
    rw [← countingPoly_subtreeAt_root htree, countingPoly_subtreeAt_of_isInTreeLeaf htree hleaf,
      Finset.sum_range_succ, Finset.sum_range_one, pow_zero, pow_one]
  | succ m ih =>
    have htree := isVertexRootedTree_vertexRootedPath (m + 1)
    rw [countingPoly_of_isVertexRootedTree htree]
    let c₁ : Fin (m + 1 + 1) := ⟨1, by omega⟩
    have hchildren : childrenFinset (vertexRootedPath (m + 1)) 0 = {c₁} := by
      ext v; simp [mem_childrenFinset_iff, vertexRootedPath_adj, Fin.ext_iff, c₁, eq_comm]
    have hreach_succ : ∀ k : Fin (m + 1), k.succ ∈ subtreeSet (vertexRootedPath (m + 1)) c₁ := by
      intro ⟨k, hk⟩; induction k with
      | zero => exact .refl
      | succ q ihq =>
        exact .head ((vertexRootedPath_adj (m + 1) ⟨q + 2, by omega⟩ ⟨q + 1, by omega⟩).mpr rfl)
          (ihq (by omega))
    have hnot_zero : (0 : Fin (m + 1 + 1)) ∉ subtreeSet (vertexRootedPath (m + 1)) c₁ := by
      intro h0
      rcases ReflTransGen.head_induction_on h0
        (motive := fun a _ ↦ a = c₁ ∨ ∃ w, (vertexRootedPath (m + 1)).Adj a w) (.inl rfl)
        (fun {a b} hab _ _ ↦ .inr ⟨b, hab⟩) with heq | ⟨w, hw⟩
      · exact absurd (congrArg Fin.val heq) (by simp [c₁])
      · rw [vertexRootedPath_adj] at hw; simp at hw
    let φ : (vertexRootedPath m).Iso (subtreeAt (vertexRootedPath (m + 1)) c₁) :=
      { toFun := fun k ↦ ⟨k.succ, hreach_succ k⟩
        invFun := fun x ↦ x.1.pred (fun h0 ↦ hnot_zero (h0 ▸ x.2))
        left_inv := fun k ↦ Fin.pred_succ k
        right_inv := fun x ↦ Subtype.ext (Fin.succ_pred x.1 (fun h0 ↦ hnot_zero (h0 ▸ x.2)))
        map_rel_iff' := by
          intro j k
          change (subtreeAt (vertexRootedPath (m + 1)) c₁).Adj ⟨j.succ, _⟩ ⟨k.succ, _⟩ ↔
            (vertexRootedPath m).Adj j k
          rw [subtreeAt_adj, vertexRootedPath_adj, vertexRootedPath_adj]; simp }
    rw [hchildren, Finset.prod_singleton, ← countingPoly_eq_of_iso φ, ih, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ', pow_zero]
    rw [add_comm _ 1]; congr 1; exact Finset.sum_congr rfl fun _ _ ↦ (pow_succ' _ _).symm
end ElementaryCorollaries

/-! ### Section 5: Leaf Removal & Counting Polynomial Inequality -/

section LeafRemoval
/-- The digraph obtained from `T` by deleting vertex `v` and all incident arcs, realized on the
subtype `{u : V // u ≠ v}`. -/
def leafRemove {V : Type*} (T : Digraph V) (v : V) : Digraph {u : V // u ≠ v} :=
  T.induce {u : V | u ≠ v}
lemma leafRemove_def {V : Type*} (T : Digraph V) (v : V) :
    leafRemove T v = T.induce {u : V | u ≠ v} := rfl
@[simp, grind =] theorem leafRemove_adj {V : Type*} (T : Digraph V) (v : V)
    (x y : {u : V // u ≠ v}) : (leafRemove T v).Adj x y ↔ T.Adj x.1 y.1 := by
  rw [leafRemove_def, Digraph.induce_adj]
/-- Removing a non-root leaf `v` from a finite vertex-rooted tree `(T, r)` yields a vertex-rooted
tree rooted at `⟨r, hvr.symm⟩`. -/
theorem isVertexRootedTree_leafRemove {V : Type*} [Finite V] {T : Digraph V} {r v : V}
    (hT : IsVertexRootedTree T r) (hv : T.IsInTreeLeaf v) (hvr : v ≠ r) :
    IsVertexRootedTree (leafRemove T v) ⟨r, hvr.symm⟩ := by
  have : Finite {u : V // u ≠ v} := Subtype.finite
  have hsrc : T.IsSource v := Digraph.isInTreeLeaf_iff_isSource.mp hv
  rw [isVertexRootedTree_iff_functional_acyclic_sink_reach]
  refine ⟨isFunctional_induce hT.isFunctional _, hT.isAcyclic.induce _,
    fun w hw ↦ hT.isSink w.1 ((leafRemove_adj T v _ _).mp hw), fun x ↦ ?_⟩
  have hxr : ReflTransGen T.Adj x.1 r :=
    Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨((isVertexRootedTree_iff.mp hT).2.2 x.1).choose⟩
  exact ReflTransGen.head_induction_on hxr
    (motive := fun a _ ↦ ∀ ha : a ≠ v, ReflTransGen (leafRemove T v).Adj ⟨a, ha⟩ ⟨r, hvr.symm⟩)
    (fun _ ↦ .refl) (fun {a b} hab _ ih ha ↦
      have hbv : b ≠ v := fun h ↦ hsrc a (h ▸ hab)
      ReflTransGen.head (b := ⟨b, hbv⟩) ((leafRemove_adj T v _ _).mpr hab) (ih hbv)) x.2
/-- Removing a vertex `v` decreases the vertex count by `1`. -/
theorem card_leafRemove {V : Type*} [Fintype V] [DecidableEq V] (v : V) :
    Fintype.card {u : V // u ≠ v} + 1 = Fintype.card V := by
  have hcard : Fintype.card {u : V // u ≠ v} = (Finset.univ.erase v).card := by
    rw [← Fintype.card_coe]
    exact Fintype.card_congr
      { toFun := fun x ↦ ⟨x.1, Finset.mem_erase.mpr ⟨x.2, Finset.mem_univ _⟩⟩
        invFun := fun x ↦ ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [hcard, Finset.card_erase_of_mem (Finset.mem_univ v)]
  have hpos : 1 ≤ (Finset.univ : Finset V).card := Finset.card_pos.mpr ⟨v, Finset.mem_univ v⟩
  rw [Finset.card_univ] at hpos ⊢; omega
/-- Removing a non-root leaf `v` from a finite vertex-rooted tree decreases `arcCount` by `1`. -/
theorem arcCount_leafRemove {V : Type*} [Fintype V] [DecidableEq V] {T : Digraph V} {r v : V}
    (hT : IsVertexRootedTree T r) (hv : T.IsInTreeLeaf v) (hvr : v ≠ r) :
    (leafRemove T v).arcCount + 1 = T.arcCount := by
  have h1 := (isVertexRootedTree_leafRemove hT hv hvr).arcCount_add_one_eq_card
  have h2 := hT.arcCount_add_one_eq_card; have h3 := card_leafRemove v; omega
/-- Removing a non-root leaf `v` from a finite vertex-rooted tree `(T, r)` satisfies
`1 ≼ countingPoly T - X * countingPoly (leafRemove T v)`. -/
theorem one_coeffLe_countingPoly_sub_X_mul_leafRemove {V : Type*} [Fintype V] [DecidableEq V]
    {T : Digraph V} {r v : V} (hT : IsVertexRootedTree T r) (hv : T.IsInTreeLeaf v)
    (hvr : v ≠ r) :
    1 ≼ countingPoly T - Polynomial.X * countingPoly (leafRemove T v) := by
  classical
  let T' := leafRemove T v; let r' : {u : V // u ≠ v} := ⟨r, hvr.symm⟩
  have hT' : IsVertexRootedTree T' r' := isVertexRootedTree_leafRemove hT hv hvr
  have hsrc : T.IsSource v := Digraph.isInTreeLeaf_iff_isSource.mp hv
  obtain ⟨pv, hpv⟩ : ∃ pv : V, T.Adj v pv := by
    have hvr_reach : ReflTransGen T.Adj v r :=
      Digraph.nonempty_arrowWalk_iff_reflTransGen.mp ⟨((isVertexRootedTree_iff.mp hT).2.2 v).choose⟩
    rcases ReflTransGen.head_induction_on hvr_reach
      (motive := fun a _ ↦ a = r ∨ ∃ w, T.Adj a w) (.inl rfl)
      (fun {a b} hab _ _ ↦ .inr ⟨b, hab⟩) with rfl | hex
    exacts [(hvr rfl).elim, hex]
  let p' : {u : V // u ≠ v} := ⟨pv, fun h ↦ hT.isLoopless v (h ▸ hpv)⟩
  have hcand : ∀ U' : Finset {u : V // u ≠ v}, IsSuccessorClosed T' (U' : Set {u : V // u ≠ v}) →
      p' ∉ U' → ∃ w : {u : V // u ≠ v},
        ReflTransGen T'.Adj p' w ∧ w ∉ U' ∧ ∀ y, T'.Adj w y → y ∈ U' := fun U' _ hp' ↦
    ReflTransGen.head_induction_on
      (Digraph.nonempty_arrowWalk_iff_reflTransGen.mp
        ⟨((isVertexRootedTree_iff.mp hT').2.2 p').choose⟩)
      (motive := fun x _ ↦ ReflTransGen T'.Adj p' x → x ∉ U' →
        ∃ w, ReflTransGen T'.Adj p' w ∧ w ∉ U' ∧ ∀ y, T'.Adj w y → y ∈ U')
      (fun hpx hxr ↦ ⟨r', hpx, hxr, fun y hy ↦ (hT'.isSink y hy).elim⟩)
      (fun {x y} hxy _ ih hpx hxU ↦ if hyU : y ∈ U' then
        ⟨x, hpx, hxU, fun y' hxy' ↦ (hT'.isFunctional.eq_of_adj hxy' hxy) ▸ hyU⟩
        else ih (hpx.tail hxy) hyU) .refl hp'
  intro t; rw [Polynomial.coeff_one, Polynomial.coeff_sub]
  cases t with
  | zero =>
    simp only [↓reduceIte, Polynomial.coeff_X_mul_zero, sub_zero, coeff_countingPoly]
    have hzero : (successorClosedFinset T).filter (fun U ↦ U.card = 0) = {∅} := by
      ext U; simp only [Finset.mem_filter, mem_successorClosedFinset_iff, Finset.card_eq_zero,
        Finset.mem_singleton]
      exact ⟨fun h ↦ h.2, fun h ↦ by subst h; simp⟩
    rw [hzero, Finset.card_singleton]; norm_num
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Polynomial.coeff_X_mul,
      sub_nonneg, coeff_countingPoly]
    let valEmb : {u : V // u ≠ v} ↪ V := Function.Embedding.subtype _
    let Ψ (U' : Finset {u : V // u ≠ v}) : Finset V :=
      if hmem : U' ∈ successorClosedFinset T' ∧ p' ∉ U' then
        (insert (hcand U' (mem_successorClosedFinset_iff.mp hmem.1) hmem.2).choose U').map valEmb
      else insert v (U'.map valEmb)
    have hv_not_map : ∀ S : Finset {u : V // u ≠ v}, v ∉ S.map valEmb := by
      intro S hvS; rcases Finset.mem_map.mp hvS with ⟨x, -, hxv⟩; exact x.2 hxv
    exact_mod_cast Finset.card_le_card_of_injOn Ψ
      (fun U' hU' ↦ by
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp hU') with ⟨hU'_sc, hU'_card⟩
        rw [Finset.mem_coe, Finset.mem_filter, mem_successorClosedFinset_iff]
        by_cases hp'U : p' ∈ U'
        · rw [show Ψ U' = insert v (U'.map valEmb) from dite_eq_right fun h ↦ h.2 hp'U]
          refine ⟨?_, by rw [Finset.card_insert_of_notMem (hv_not_map U'), Finset.card_map,
            hU'_card]⟩
          intro x y hx hxy; rcases Finset.mem_insert.mp hx with rfl | hx'
          · have hyp : y = pv := hT.isFunctional.eq_of_adj hxy hpv; subst hyp
            exact Finset.mem_insert_of_mem (Finset.mem_map.mpr ⟨p', hp'U, rfl⟩)
          · rcases Finset.mem_map.mp hx' with ⟨u, hu, rfl⟩
            have hyv : y ≠ v := fun h ↦ hsrc u.1 (h ▸ hxy)
            exact Finset.mem_insert_of_mem (Finset.mem_map.mpr
              ⟨⟨y, hyv⟩, (mem_successorClosedFinset_iff.mp hU'_sc) hu
                ((leafRemove_adj T v _ _).mpr hxy), rfl⟩)
        · let exw := hcand U' (mem_successorClosedFinset_iff.mp hU'_sc) hp'U
          let w := exw.choose; obtain ⟨_, hw_not, hw_out⟩ := exw.choose_spec
          rw [show Ψ U' = (insert w U').map valEmb from dite_eq_left ⟨hU'_sc, hp'U⟩]
          refine ⟨?_, by rw [Finset.card_map, Finset.card_insert_of_notMem hw_not, hU'_card]⟩
          intro x y hx hxy; rcases Finset.mem_map.mp hx with ⟨u, hu, rfl⟩
          have hyv : y ≠ v := fun h ↦ hsrc u.1 (h ▸ hxy)
          have hxy' : T'.Adj u ⟨y, hyv⟩ := (leafRemove_adj T v _ _).mpr hxy
          rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact Finset.mem_map.mpr ⟨⟨y, hyv⟩, Finset.mem_insert_of_mem (hw_out _ hxy'), rfl⟩
          · exact Finset.mem_map.mpr ⟨⟨y, hyv⟩, Finset.mem_insert_of_mem
              ((mem_successorClosedFinset_iff.mp hU'_sc) hu' hxy'), rfl⟩)
      (fun U₁ hU₁ U₂ hU₂ heq ↦ by
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp hU₁) with ⟨hU₁_sc, _⟩
        rcases Finset.mem_filter.mp (Finset.mem_coe.mp hU₂) with ⟨hU₂_sc, _⟩
        by_cases hp₁ : p' ∈ U₁ <;> by_cases hp₂ : p' ∈ U₂
        · rw [show Ψ U₁ = insert v (U₁.map valEmb) from dite_eq_right fun h ↦ h.2 hp₁,
            show Ψ U₂ = insert v (U₂.map valEmb) from dite_eq_right fun h ↦ h.2 hp₂] at heq
          have hmap := congrArg (fun S : Finset V ↦ S.erase v) heq
          simp only [Finset.erase_insert (hv_not_map _)] at hmap
          exact Finset.map_inj.mp hmap
        · rw [show Ψ U₁ = insert v (U₁.map valEmb) from dite_eq_right fun h ↦ h.2 hp₁,
            show Ψ U₂ = (insert (hcand U₂ (mem_successorClosedFinset_iff.mp hU₂_sc) hp₂).choose
              U₂).map valEmb from dite_eq_left ⟨hU₂_sc, hp₂⟩] at heq
          exact (hv_not_map _ (heq ▸ Finset.mem_insert_self v _)).elim
        · rw [show Ψ U₁ = (insert (hcand U₁ (mem_successorClosedFinset_iff.mp hU₁_sc) hp₁).choose
              U₁).map valEmb from dite_eq_left ⟨hU₁_sc, hp₁⟩,
            show Ψ U₂ = insert v (U₂.map valEmb) from dite_eq_right fun h ↦ h.2 hp₂] at heq
          exact (hv_not_map _ (heq.symm ▸ Finset.mem_insert_self v _)).elim
        · let ex₁ := hcand U₁ (mem_successorClosedFinset_iff.mp hU₁_sc) hp₁
          let ex₂ := hcand U₂ (mem_successorClosedFinset_iff.mp hU₂_sc) hp₂
          let w₁ := ex₁.choose; let w₂ := ex₂.choose
          rw [show Ψ U₁ = (insert w₁ U₁).map valEmb from dite_eq_left ⟨hU₁_sc, hp₁⟩,
            show Ψ U₂ = (insert w₂ U₂).map valEmb from dite_eq_left ⟨hU₂_sc, hp₂⟩] at heq
          have hins : insert w₁ U₁ = insert w₂ U₂ := Finset.map_inj.mp heq
          have hpw₁ := ex₁.choose_spec.1; have hw₁_not := ex₁.choose_spec.2.1
          have hpw₂ := ex₂.choose_spec.1; have hw₂_not := ex₂.choose_spec.2.1
          have hw₁₂ : ReflTransGen T'.Adj w₁ w₂ := by
            rcases reflTransGen_comparable hT'.isFunctional hpw₁ hpw₂ with h12 | h21
            · exact h12
            · by_cases heqw : w₂ = w₁
              · rw [heqw]
              · have hw₂_U₁ : w₂ ∈ U₁ :=
                  (Finset.mem_insert.mp (hins ▸ Finset.mem_insert_self w₂ U₂)).resolve_left heqw
                exact (hw₁_not ((mem_successorClosedFinset_iff.mp hU₁_sc).mem_of_reflTransGen
                  hw₂_U₁ h21)).elim
          have hw₂₁ : ReflTransGen T'.Adj w₂ w₁ := by
            rcases reflTransGen_comparable hT'.isFunctional hpw₂ hpw₁ with h21 | h12
            · exact h21
            · by_cases heqw : w₁ = w₂
              · rw [heqw]
              · have hw₁_U₂ : w₁ ∈ U₂ :=
                  (Finset.mem_insert.mp (hins.symm ▸ Finset.mem_insert_self w₁ U₁)).resolve_left
                    heqw
                exact (hw₂_not ((mem_successorClosedFinset_iff.mp hU₂_sc).mem_of_reflTransGen
                  hw₁_U₂ h12)).elim
          have hw_eq : w₁ = w₂ := eq_of_reflTransGen_antisymm hT'.isAcyclic hw₁₂ hw₂₁
          have herase := congrArg (fun S ↦ S.erase w₁) hins
          rw [Finset.erase_insert hw₁_not, hw_eq, Finset.erase_insert hw₂_not] at herase
          exact herase)
/-- Equivalent rearranged form of the leaf-removal inequality:
`1 + X * countingPoly (leafRemove T v) ≼ countingPoly T`. -/
theorem countingPoly_X_mul_leafRemove_add_one_coeffLe {V : Type*} [Fintype V] [DecidableEq V]
    {T : Digraph V} {r v : V} (hT : IsVertexRootedTree T r) (hv : T.IsInTreeLeaf v)
    (hvr : v ≠ r) :
    1 + Polynomial.X * countingPoly (leafRemove T v) ≼ countingPoly T := by
  have h := one_coeffLe_countingPoly_sub_X_mul_leafRemove hT hv hvr
  intro t; have ht := h t; simp only [Polynomial.coeff_add, Polynomial.coeff_sub] at ht ⊢; linarith
end LeafRemoval
end Papers.arxiv_2608_27145
