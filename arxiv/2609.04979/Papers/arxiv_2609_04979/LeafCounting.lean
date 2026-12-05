module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Yu, Louxin Zhang, "A Short
   Combinatorial Proof of the Pons-Batle Identity for Counting Tree-Child Networks",
   arXiv:2609.04979, https://arxiv.org/abs/2609.04979v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2609_04979.NetworkIso
public import Papers.arxiv_2609_04979.Suppression
public import Mathlib.Data.Rat.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Leaf Classification, `H(n, k)`, `Γ(n, k)`, and Equivalence with the Pons–Batle Identity

This module formalizes Section 4 of Yu and Zhang (`arXiv:2609.04979`):

1. **Leaf classification and per-network counts**: `BinaryPhylogeneticNetwork.IsChildLeaf`,
   `BinaryPhylogeneticNetwork.IsSideLeaf`, `BinaryPhylogeneticNetwork.IsFreeLeaf`, disjointness
   and characterization via free parents (`isFreeLeaf_iff_parent_isFreeNode`), isomorphism
   invariance, and leaf counts (`childLeafCount`, `sideLeafCount`, `nonFreeLeafCount`,
   `freeLeafCount`).
2. **Global counts `H(n, k)`, `Γ(n, k)`, and Equation `eqn44`**: lifted invariants on
   `TCNetwork L k`, `countH`, `countGamma`, `countH_add_countGamma`, and base/boundary vanishings
   `countH_zero`, `countH_one_zero`, `countH_eq_zero_of_le`.
3. **Lemma `lem12` (`eqn55`)**: `countGamma n k = n * (2 * n + k - 3) * tcCount (n - 1) k` for
   `2 ≤ n` and `k < n`, via a bijection between free-leaf pointed tree-child networks and
   tree-edge-marked tree-child networks `MarkedTreeEdgeTC` (`deleteFreeLeaf` / `insertFreeLeaf`).
4. **Theorem `thm:52` (`eqn66`)**: equivalence between the Pons–Batle identity (in `ℕ` and `ℚ`)
   and `CountHIdentity`.

## Source correspondence

- `PB_Proof.tex`, Section 4.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2609_04979

open Digraph Finset Function Relation

private lemma card_filter_classical {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p] :
    (@Finset.filter α p (Classical.decPred _) Finset.univ).card =
      (Finset.univ.filter p).card := by
  congr 2

/-! ### 1. Leaf Classification and Per-Network Counts -/

namespace BinaryPhylogeneticNetwork

section LeafClassification
variable {V L : Type*} [Fintype V] [Fintype L]

/-- A taxon leaf `a` is a *child leaf* if its parent is a reticulation node. -/
def IsChildLeaf (N : BinaryPhylogeneticNetwork V L) (a : L) : Prop :=
  ∃ r : V, N.digraph.Adj r (N.leafOf a) ∧ N.IsReticNode r

/-- Definitional unfolding of `BinaryPhylogeneticNetwork.IsChildLeaf`. -/
lemma isChildLeaf_def (N : BinaryPhylogeneticNetwork V L) (a : L) :
    N.IsChildLeaf a = (∃ r : V, N.digraph.Adj r (N.leafOf a) ∧ N.IsReticNode r) := by rfl

/-- Characterization of `BinaryPhylogeneticNetwork.IsChildLeaf`. -/
@[simp, grind =]
theorem isChildLeaf_iff {N : BinaryPhylogeneticNetwork V L} {a : L} :
    N.IsChildLeaf a ↔ ∃ r : V, N.digraph.Adj r (N.leafOf a) ∧ N.IsReticNode r := by
  rw [isChildLeaf_def]

/-- A taxon leaf `a` is a *side leaf* if it has a sibling `r ≠ N.leafOf a` that is a reticulation
node. -/
def IsSideLeaf (N : BinaryPhylogeneticNetwork V L) (a : L) : Prop :=
  ∃ p r : V, N.digraph.Adj p (N.leafOf a) ∧ N.digraph.Adj p r ∧ r ≠ N.leafOf a ∧
    N.IsReticNode r

/-- Definitional unfolding of `BinaryPhylogeneticNetwork.IsSideLeaf`. -/
lemma isSideLeaf_def (N : BinaryPhylogeneticNetwork V L) (a : L) :
    N.IsSideLeaf a = (∃ p r : V, N.digraph.Adj p (N.leafOf a) ∧ N.digraph.Adj p r ∧
      r ≠ N.leafOf a ∧ N.IsReticNode r) := by rfl

/-- Characterization of `BinaryPhylogeneticNetwork.IsSideLeaf`. -/
@[simp, grind =]
theorem isSideLeaf_iff {N : BinaryPhylogeneticNetwork V L} {a : L} :
    N.IsSideLeaf a ↔ ∃ p r : V, N.digraph.Adj p (N.leafOf a) ∧ N.digraph.Adj p r ∧
      r ≠ N.leafOf a ∧ N.IsReticNode r := by rw [isSideLeaf_def]

/-- A taxon leaf `a` is a *free leaf* if it is neither a child leaf nor a side leaf. -/
def IsFreeLeaf (N : BinaryPhylogeneticNetwork V L) (a : L) : Prop :=
  ¬ N.IsChildLeaf a ∧ ¬ N.IsSideLeaf a

/-- Definitional unfolding of `BinaryPhylogeneticNetwork.IsFreeLeaf`. -/
lemma isFreeLeaf_def (N : BinaryPhylogeneticNetwork V L) (a : L) :
    N.IsFreeLeaf a = (¬ N.IsChildLeaf a ∧ ¬ N.IsSideLeaf a) := by rfl

/-- Characterization of `BinaryPhylogeneticNetwork.IsFreeLeaf`. -/
@[simp, grind =]
theorem isFreeLeaf_iff {N : BinaryPhylogeneticNetwork V L} {a : L} :
    N.IsFreeLeaf a ↔ ¬ N.IsChildLeaf a ∧ ¬ N.IsSideLeaf a := by rw [isFreeLeaf_def]

private lemma not_isReticNode_leafOf (N : BinaryPhylogeneticNetwork V L) (a : L) :
    ¬ N.IsReticNode (N.leafOf a) := fun hr ↦ by
  have h0 := isLeaf_iff.mp (N.isLeaf_leafOf a); have h1 := (isReticNode_iff.mp hr).2; omega

/-- Child leaves and side leaves are disjoint: a child leaf's reticulation parent has outdegree
`1`, so the leaf has no distinct sibling. -/
theorem not_isSideLeaf_of_isChildLeaf {N : BinaryPhylogeneticNetwork V L} {a : L}
    (h : N.IsChildLeaf a) : ¬ N.IsSideLeaf a := by
  classical
  obtain ⟨r, hrl, hr⟩ := isChildLeaf_iff.mp h; rintro ⟨p, r', hpl, hpr', hne, _⟩
  obtain rfl : p = r := N.eq_of_adj_of_not_isRetic hpl hrl (not_isReticNode_leafOf N a)
  have hout := (isReticNode_iff.mp hr).2; rw [Digraph.outDegree_eq_card_filter] at hout
  obtain ⟨z, hz⟩ := card_eq_one.mp hout
  have hmem : ∀ v, N.digraph.Adj p v → v = z :=
    fun v hv ↦ mem_singleton.mp (hz ▸ mem_filter.mpr ⟨mem_univ _, hv⟩)
  exact hne ((hmem r' hpr').trans (hmem _ hpl).symm)

/-- Every leaf `N.leafOf a` has a unique parent in `N`. -/
theorem existsUnique_parent_of_isLeaf (N : BinaryPhylogeneticNetwork V L) (a : L) :
    ∃! p : V, N.digraph.Adj p (N.leafOf a) := by
  obtain ⟨p, hp⟩ := Digraph.inDegree_pos_iff.mp
    (N.isLeaf_inDegree_eq (N.isLeaf_leafOf a) ▸ Nat.zero_lt_one)
  exact ⟨p, hp, fun p' hp' ↦ N.eq_of_adj_of_not_isRetic hp' hp (not_isReticNode_leafOf N a)⟩

/-- When `2 ≤ Fintype.card L`, no leaf `N.leafOf a` has `N.root` as its parent. -/
theorem not_adj_root_leafOf_of_two_le {N : BinaryPhylogeneticNetwork V L}
    (hn : 2 ≤ Fintype.card L) (a : L) : ¬ N.digraph.Adj N.root (N.leafOf a) := by
  classical
  intro hra; have : Nontrivial L := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨b, hba⟩ := exists_ne a
  rcases reflTransGen_iff_eq_or_transGen.mp (N.reflTransGen_root (N.leafOf b)) with hEq | htr
  · exact N.root_ne_of_isLeaf (N.isLeaf_leafOf b) hEq
  · obtain ⟨y, hry, hyb⟩ := TransGen.head'_iff.mp htr
    have hout := N.root_outDegree; rw [Digraph.outDegree_eq_card_filter] at hout
    obtain ⟨z, hz⟩ := card_eq_one.mp hout
    have hmem : ∀ v, N.digraph.Adj N.root v → v = z :=
      fun v hv ↦ mem_singleton.mp (hz ▸ mem_filter.mpr ⟨mem_univ _, hv⟩)
    rw [(hmem y hry).trans (hmem _ hra).symm] at hyb
    exact hba (N.leafOf_injective ((isSink_iff_isLeaf.mpr
      (N.isLeaf_leafOf a)).eq_of_reflTransGen hyb))

/-- A leaf `a` is a free leaf if and only if its parent is a free node. -/
theorem isFreeLeaf_iff_parent_isFreeNode {N : BinaryPhylogeneticNetwork V L} {a : L} :
    N.IsFreeLeaf a ↔ ∃ p : V, N.digraph.Adj p (N.leafOf a) ∧ N.IsFreeNode p := by
  rw [isFreeLeaf_iff, isChildLeaf_iff, isSideLeaf_iff]
  refine ⟨fun ⟨hnc, hns⟩ ↦ ?_, fun ⟨p, hpa, hfp⟩ ↦ ?_⟩
  · obtain ⟨p, hpa, _⟩ := N.existsUnique_parent_of_isLeaf a
    refine ⟨p, hpa, isFreeNode_iff.mpr ⟨?_, fun c hpc hrc ↦ hns
      ⟨p, c, hpa, hpc, fun heq ↦ not_isReticNode_leafOf N a (heq ▸ hrc), hrc⟩⟩⟩
    rcases N.eq_or_isLeaf_or_isTreeNode_or_isReticNode p with rfl | hl | ht | hr <;>
      [exact .inl rfl; exact ((Digraph.outDegree_eq_zero_iff (D := N.digraph)).mp
        (isLeaf_iff.mp hl) (N.leafOf a) hpa).elim; exact .inr ht; exact (hnc ⟨p, hpa, hr⟩).elim]
  · have hf := isFreeNode_iff.mp hfp
    refine ⟨fun ⟨r, hra, hrr⟩ ↦ ?_, fun ⟨p', r, hp'a, hp'r, _, hrr⟩ ↦ ?_⟩
    · obtain rfl : r = p := N.eq_of_adj_of_not_isRetic hra hpa (not_isReticNode_leafOf N a)
      rcases hf.1 with hrt | ht
      · exact N.root_ne_of_isReticNode hrr hrt
      · have h2 := (isTreeNode_iff.mp ht).2; have h1 := (isReticNode_iff.mp hrr).2; omega
    · obtain rfl : p' = p := N.eq_of_adj_of_not_isRetic hp'a hpa (not_isReticNode_leafOf N a)
      exact hf.2 r hp'r hrr

/-- Number of child leaves of `N`. -/
noncomputable def childLeafCount (N : BinaryPhylogeneticNetwork V L) : ℕ :=
  (@Finset.filter L N.IsChildLeaf (Classical.decPred _) Finset.univ).card

/-- Definitional unfolding of `BinaryPhylogeneticNetwork.childLeafCount`. -/
lemma childLeafCount_def (N : BinaryPhylogeneticNetwork V L) : N.childLeafCount =
    (@Finset.filter L N.IsChildLeaf (Classical.decPred _) Finset.univ).card := by rfl

/-- Number of side leaves of `N`. -/
noncomputable def sideLeafCount (N : BinaryPhylogeneticNetwork V L) : ℕ :=
  (@Finset.filter L N.IsSideLeaf (Classical.decPred _) Finset.univ).card

/-- Definitional unfolding of `BinaryPhylogeneticNetwork.sideLeafCount`. -/
lemma sideLeafCount_def (N : BinaryPhylogeneticNetwork V L) : N.sideLeafCount =
    (@Finset.filter L N.IsSideLeaf (Classical.decPred _) Finset.univ).card := by rfl

/-- Number of non-free leaves (child leaves plus side leaves) of `N`. -/
noncomputable def nonFreeLeafCount (N : BinaryPhylogeneticNetwork V L) : ℕ :=
  N.childLeafCount + N.sideLeafCount

/-- Definitional unfolding of `BinaryPhylogeneticNetwork.nonFreeLeafCount`. -/
lemma nonFreeLeafCount_def (N : BinaryPhylogeneticNetwork V L) :
    N.nonFreeLeafCount = N.childLeafCount + N.sideLeafCount := by rfl

/-- Number of free leaves of `N`. -/
noncomputable def freeLeafCount (N : BinaryPhylogeneticNetwork V L) : ℕ :=
  (@Finset.filter L N.IsFreeLeaf (Classical.decPred _) Finset.univ).card

/-- Definitional unfolding of `BinaryPhylogeneticNetwork.freeLeafCount`. -/
lemma freeLeafCount_def (N : BinaryPhylogeneticNetwork V L) : N.freeLeafCount =
    (@Finset.filter L N.IsFreeLeaf (Classical.decPred _) Finset.univ).card := by rfl

theorem nonFreeLeafCount_eq_card_filter_not_free (N : BinaryPhylogeneticNetwork V L) :
    N.nonFreeLeafCount =
      (@Finset.filter L (fun a ↦ ¬ N.IsFreeLeaf a) (Classical.decPred _) Finset.univ).card := by
  classical
  have hdisj : Disjoint (univ.filter N.IsChildLeaf) (univ.filter N.IsSideLeaf) :=
    disjoint_filter.mpr fun a _ ↦ N.not_isSideLeaf_of_isChildLeaf
  have hunion : univ.filter N.IsChildLeaf ∪ univ.filter N.IsSideLeaf =
      univ.filter (fun a ↦ ¬ N.IsFreeLeaf a) := by
    ext a; simp only [mem_union, mem_filter, mem_univ, true_and, isFreeLeaf_iff]; tauto
  rw [nonFreeLeafCount_def, childLeafCount_def, sideLeafCount_def, card_filter_classical,
    card_filter_classical, ← card_union_of_disjoint hdisj, hunion]
  congr 2

theorem nonFreeLeafCount_add_freeLeafCount (N : BinaryPhylogeneticNetwork V L) :
    N.nonFreeLeafCount + N.freeLeafCount = Fintype.card L := by
  classical
  rw [nonFreeLeafCount_eq_card_filter_not_free, freeLeafCount_def,
    card_filter_classical, card_filter_classical, add_comm]
  simpa using card_filter_add_card_filter_not (s := (univ : Finset L)) (p := N.IsFreeLeaf)

namespace Iso
variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
  {N₁ : BinaryPhylogeneticNetwork V₁ L} {N₂ : BinaryPhylogeneticNetwork V₂ L}

private lemma map_adj_leafOf_iff (φ : N₁.Iso N₂) (v : V₁) (a : L) :
    N₂.digraph.Adj (φ v) (N₂.leafOf a) ↔ N₁.digraph.Adj v (N₁.leafOf a) := by
  rw [← φ.map_leafOf a, φ.coe_toDigraphIso, φ.map_adj_iff]

theorem isChildLeaf_iff (φ : N₁.Iso N₂) {a : L} : N₁.IsChildLeaf a ↔ N₂.IsChildLeaf a := by
  simp only [BinaryPhylogeneticNetwork.isChildLeaf_iff]
  refine ⟨fun ⟨r, hra, hr⟩ ↦ ⟨φ r, (map_adj_leafOf_iff φ r a).mpr hra,
    (φ.map_isReticNode_iff r).mpr hr⟩, fun ⟨r, hra, hr⟩ ↦ ?_⟩
  obtain ⟨r', hr'⟩ := φ.toDigraphIso.surjective r; rw [← show φ r' = r from hr'] at hra hr
  exact ⟨r', (map_adj_leafOf_iff φ r' a).mp hra, (φ.map_isReticNode_iff r').mp hr⟩

theorem isSideLeaf_iff (φ : N₁.Iso N₂) {a : L} : N₁.IsSideLeaf a ↔ N₂.IsSideLeaf a := by
  simp only [BinaryPhylogeneticNetwork.isSideLeaf_iff]
  refine ⟨fun ⟨p, r, hpa, hpr, hne, hr⟩ ↦ ⟨φ p, φ r, (map_adj_leafOf_iff φ p a).mpr hpa,
      (φ.map_adj_iff p r).mpr hpr,
      fun h ↦ hne (φ.toDigraphIso.injective (by rw [φ.coe_toDigraphIso, h, ← φ.map_leafOf a])),
      (φ.map_isReticNode_iff r).mpr hr⟩,
    fun ⟨p, r, hpa, hpr, hne, hr⟩ ↦ ?_⟩
  obtain ⟨p', hp'⟩ := φ.toDigraphIso.surjective p; rw [← show φ p' = p from hp'] at hpa hpr
  obtain ⟨r', hr'⟩ := φ.toDigraphIso.surjective r; rw [← show φ r' = r from hr'] at hpr hne hr
  exact ⟨p', r', (map_adj_leafOf_iff φ p' a).mp hpa, (φ.map_adj_iff p' r').mp hpr,
    fun heq ↦ hne (by rw [heq, ← φ.map_leafOf a, φ.coe_toDigraphIso]),
    (φ.map_isReticNode_iff r').mp hr⟩

theorem isFreeLeaf_iff (φ : N₁.Iso N₂) {a : L} : N₁.IsFreeLeaf a ↔ N₂.IsFreeLeaf a := by
  simp only [BinaryPhylogeneticNetwork.isFreeLeaf_iff, φ.isChildLeaf_iff, φ.isSideLeaf_iff]

theorem isTreeEdge_iff (φ : N₁.Iso N₂) {u v : V₁} :
    N₂.IsTreeEdge (φ u) (φ v) ↔ N₁.IsTreeEdge u v := by
  simp only [BinaryPhylogeneticNetwork.isTreeEdge_iff, φ.map_adj_iff, φ.map_isReticNode_iff]

private lemma card_filter_eq_of_iff {p₁ p₂ : L → Prop} (h : ∀ a, p₁ a ↔ p₂ a) :
    (@Finset.filter L p₁ (Classical.decPred _) Finset.univ).card =
      (@Finset.filter L p₂ (Classical.decPred _) Finset.univ).card := by
  classical
  rw [card_filter_classical, card_filter_classical]
  exact congrArg card (filter_congr fun a _ ↦ h a)

theorem childLeafCount_eq (φ : N₁.Iso N₂) : N₁.childLeafCount = N₂.childLeafCount := by
  rw [childLeafCount_def, childLeafCount_def]; exact card_filter_eq_of_iff fun _ ↦ φ.isChildLeaf_iff

theorem sideLeafCount_eq (φ : N₁.Iso N₂) : N₁.sideLeafCount = N₂.sideLeafCount := by
  rw [sideLeafCount_def, sideLeafCount_def]; exact card_filter_eq_of_iff fun _ ↦ φ.isSideLeaf_iff

theorem nonFreeLeafCount_eq (φ : N₁.Iso N₂) : N₁.nonFreeLeafCount = N₂.nonFreeLeafCount := by
  rw [nonFreeLeafCount_def, nonFreeLeafCount_def, φ.childLeafCount_eq, φ.sideLeafCount_eq]

theorem freeLeafCount_eq (φ : N₁.Iso N₂) : N₁.freeLeafCount = N₂.freeLeafCount := by
  rw [freeLeafCount_def, freeLeafCount_def]; exact card_filter_eq_of_iff fun _ ↦ φ.isFreeLeaf_iff

end Iso

section RelabelAndZeroRetic
variable {L₁ L₂ : Type*} [Fintype L₁] [Fintype L₂]

theorem relabel_isChildLeaf_iff (N : BinaryPhylogeneticNetwork V L₁) (e : L₁ ≃ L₂) (b : L₂) :
    (N.relabel e).IsChildLeaf b ↔ N.IsChildLeaf (e.symm b) := by
  simp only [isChildLeaf_iff, relabel_digraph, relabel_leafOf, isReticNode_def]

theorem relabel_isSideLeaf_iff (N : BinaryPhylogeneticNetwork V L₁) (e : L₁ ≃ L₂) (b : L₂) :
    (N.relabel e).IsSideLeaf b ↔ N.IsSideLeaf (e.symm b) := by
  simp only [isSideLeaf_iff, relabel_digraph, relabel_leafOf, isReticNode_def]

theorem relabel_isFreeLeaf_iff (N : BinaryPhylogeneticNetwork V L₁) (e : L₁ ≃ L₂) (b : L₂) :
    (N.relabel e).IsFreeLeaf b ↔ N.IsFreeLeaf (e.symm b) := by
  simp only [isFreeLeaf_iff, relabel_isChildLeaf_iff, relabel_isSideLeaf_iff]

theorem relabel_freeLeafCount (N : BinaryPhylogeneticNetwork V L₁) (e : L₁ ≃ L₂) :
    (N.relabel e).freeLeafCount = N.freeLeafCount := by
  classical
  rw [freeLeafCount_def, freeLeafCount_def]
  refine card_bij (fun b _ ↦ e.symm b)
    (fun b hb ↦ by simpa [relabel_isFreeLeaf_iff] using hb) (fun _ _ _ _ h ↦ e.symm.injective h)
    fun a ha ↦ ⟨e a, by simpa [relabel_isFreeLeaf_iff, e.symm_apply_apply] using ha,
      e.symm_apply_apply a⟩

theorem relabel_nonFreeLeafCount (N : BinaryPhylogeneticNetwork V L₁) (e : L₁ ≃ L₂) :
    (N.relabel e).nonFreeLeafCount = N.nonFreeLeafCount := by
  have h1 := (N.relabel e).nonFreeLeafCount_add_freeLeafCount
  have h2 := N.nonFreeLeafCount_add_freeLeafCount
  have hcard : Fintype.card L₂ = Fintype.card L₁ := Fintype.card_congr e.symm
  rw [relabel_freeLeafCount] at h1; omega

theorem nonFreeLeafCount_eq_zero_of_reticCount_eq_zero (N : BinaryPhylogeneticNetwork V L)
    (hk : N.reticCount = 0) : N.nonFreeLeafCount = 0 := by
  classical
  have hno : ∀ r : V, ¬ N.IsReticNode r := fun r hr ↦ by
    rw [reticCount_def, card_filter_classical, card_eq_zero, filter_eq_empty_iff] at hk
    exact hk (mem_univ r) hr
  rw [nonFreeLeafCount_eq_card_filter_not_free, card_filter_classical, card_eq_zero,
    filter_eq_empty_iff]
  intro a _ hna; apply hna; rw [isFreeLeaf_iff, isChildLeaf_iff, isSideLeaf_iff]
  exact ⟨fun ⟨r, _, hr⟩ ↦ hno r hr, fun ⟨_, r, _, _, _, hr⟩ ↦ hno r hr⟩

theorem freeLeafCount_eq_card_of_reticCount_eq_zero (N : BinaryPhylogeneticNetwork V L)
    (hk : N.reticCount = 0) : N.freeLeafCount = Fintype.card L := by
  have h1 := N.nonFreeLeafCount_add_freeLeafCount
  rw [N.nonFreeLeafCount_eq_zero_of_reticCount_eq_zero hk] at h1; omega

end RelabelAndZeroRetic
end LeafClassification
end BinaryPhylogeneticNetwork

/-! ### 2. Lifted Invariants on `TCNetwork L k`, `H(n, k)`, `Γ(n, k)`, and `eqn44` -/

section LiftedCounts
variable {L : Type*} [Fintype L] {k : ℕ}

/-- Whether taxon `a` is a free leaf in the isomorphism class `q : TCNetwork L k`. -/
def tcIsFreeLeaf (q : TCNetwork L k) (a : L) : Prop :=
  Quotient.liftOn q (fun N : TreeChildNetworkRep L k ↦ N.1.IsFreeLeaf a)
    (fun _ _ h ↦ propext (Nonempty.some h).isFreeLeaf_iff)

/-- Definitional unfolding of `tcIsFreeLeaf`. -/
lemma tcIsFreeLeaf_def (q : TCNetwork L k) (a : L) :
    tcIsFreeLeaf q a = Quotient.liftOn q (fun N : TreeChildNetworkRep L k ↦ N.1.IsFreeLeaf a)
      (fun _ _ h ↦ propext (Nonempty.some h).isFreeLeaf_iff) := by rfl

noncomputable instance instDecidableTcIsFreeLeaf (q : TCNetwork L k) (a : L) :
    Decidable (tcIsFreeLeaf q a) := Classical.propDecidable _

@[simp]
theorem tcIsFreeLeaf_mk (N : TreeChildNetworkRep L k) (a : L) :
    tcIsFreeLeaf ⟦N⟧ a ↔ N.1.IsFreeLeaf a := by rw [tcIsFreeLeaf_def, Quotient.liftOn_mk]

theorem tcIsFreeLeaf_toTCNetwork {V : Type*} [Fintype V]
    (N : BinaryPhylogeneticNetwork V L) (hTC : N.IsTreeChild) (hk : N.reticCount = k) (a : L) :
    tcIsFreeLeaf (toTCNetwork N hTC hk) a ↔ N.IsFreeLeaf a := by
  obtain ⟨M, hM⟩ := Quotient.exists_rep (toTCNetwork N hTC hk); rw [← hM, tcIsFreeLeaf_mk]
  exact ((toTCNetwork_eq_iff M.2.1 M.2.2 hTC hk).mp (toTCNetwork_self M ▸ hM)).some.isFreeLeaf_iff

/-- Number of non-free leaves in the isomorphism class `q : TCNetwork L k`. -/
noncomputable def tcNonFreeLeafCount (q : TCNetwork L k) : ℕ :=
  Quotient.liftOn q (fun N : TreeChildNetworkRep L k ↦ N.1.nonFreeLeafCount)
    (fun _ _ h ↦ (Nonempty.some h).nonFreeLeafCount_eq)

/-- Definitional unfolding of `tcNonFreeLeafCount`. -/
lemma tcNonFreeLeafCount_def (q : TCNetwork L k) :
    tcNonFreeLeafCount q = Quotient.liftOn q
      (fun N : TreeChildNetworkRep L k ↦ N.1.nonFreeLeafCount)
      (fun _ _ h ↦ (Nonempty.some h).nonFreeLeafCount_eq) := by rfl

@[simp]
theorem tcNonFreeLeafCount_mk (N : TreeChildNetworkRep L k) : tcNonFreeLeafCount ⟦N⟧ =
    N.1.nonFreeLeafCount := by rw [tcNonFreeLeafCount_def, Quotient.liftOn_mk]

theorem tcNonFreeLeafCount_toTCNetwork {V : Type*} [Fintype V]
    (N : BinaryPhylogeneticNetwork V L) (hTC : N.IsTreeChild) (hk : N.reticCount = k) :
    tcNonFreeLeafCount (toTCNetwork N hTC hk) = N.nonFreeLeafCount := by
  obtain ⟨M, hM⟩ := Quotient.exists_rep (toTCNetwork N hTC hk); rw [← hM, tcNonFreeLeafCount_mk]
  exact ((toTCNetwork_eq_iff M.2.1 M.2.2 hTC hk).mp
    (toTCNetwork_self M ▸ hM)).some.nonFreeLeafCount_eq

/-- Number of free leaves in the isomorphism class `q : TCNetwork L k`. -/
noncomputable def tcFreeLeafCount (q : TCNetwork L k) : ℕ :=
  Quotient.liftOn q (fun N : TreeChildNetworkRep L k ↦ N.1.freeLeafCount)
    (fun _ _ h ↦ (Nonempty.some h).freeLeafCount_eq)

/-- Definitional unfolding of `tcFreeLeafCount`. -/
lemma tcFreeLeafCount_def (q : TCNetwork L k) :
    tcFreeLeafCount q = Quotient.liftOn q
      (fun N : TreeChildNetworkRep L k ↦ N.1.freeLeafCount)
      (fun _ _ h ↦ (Nonempty.some h).freeLeafCount_eq) := by rfl

@[simp]
theorem tcFreeLeafCount_mk (N : TreeChildNetworkRep L k) :
    tcFreeLeafCount ⟦N⟧ = N.1.freeLeafCount := by rw [tcFreeLeafCount_def, Quotient.liftOn_mk]

theorem tcFreeLeafCount_toTCNetwork {V : Type*} [Fintype V]
    (N : BinaryPhylogeneticNetwork V L) (hTC : N.IsTreeChild) (hk : N.reticCount = k) :
    tcFreeLeafCount (toTCNetwork N hTC hk) = N.freeLeafCount := by
  obtain ⟨M, hM⟩ := Quotient.exists_rep (toTCNetwork N hTC hk); rw [← hM, tcFreeLeafCount_mk]
  exact ((toTCNetwork_eq_iff M.2.1 M.2.2 hTC hk).mp
    (toTCNetwork_self M ▸ hM)).some.freeLeafCount_eq

theorem tcNonFreeLeafCount_add_tcFreeLeafCount (q : TCNetwork L k) :
    tcNonFreeLeafCount q + tcFreeLeafCount q = Fintype.card L :=
  Quotient.inductionOn q fun N ↦ by
    rw [tcNonFreeLeafCount_mk, tcFreeLeafCount_mk]; exact N.1.nonFreeLeafCount_add_freeLeafCount

theorem tcFreeLeafCount_eq_card_filter (q : TCNetwork L k) : tcFreeLeafCount q =
    (@Finset.filter L (tcIsFreeLeaf q) (Classical.decPred _) Finset.univ).card := by
  classical
  induction q using Quotient.inductionOn with
  | h N =>
    rw [tcFreeLeafCount_mk, BinaryPhylogeneticNetwork.freeLeafCount_def,
      card_filter_classical, card_filter_classical]
    exact congrArg card (filter_congr fun a _ ↦ (tcIsFreeLeaf_mk N a).symm)

theorem tcIsFreeLeaf_toTCNetwork_relabel {V L₂ : Type*} [Fintype V] [Fintype L₂]
    (N : BinaryPhylogeneticNetwork V L) (hTC : N.IsTreeChild) (hk : N.reticCount = k)
    (e : L ≃ L₂) (b : L₂) : tcIsFreeLeaf (toTCNetwork (N.relabel e)
      ((N.relabel_isTreeChild_iff e).mpr hTC) ((N.relabel_reticCount e).trans hk)) b ↔
      tcIsFreeLeaf (toTCNetwork N hTC hk) (e.symm b) := by
  rw [tcIsFreeLeaf_toTCNetwork, tcIsFreeLeaf_toTCNetwork]; exact N.relabel_isFreeLeaf_iff e b

theorem tcFreeLeafCount_toTCNetwork_relabel {V L₂ : Type*} [Fintype V] [Fintype L₂]
    (N : BinaryPhylogeneticNetwork V L) (hTC : N.IsTreeChild) (hk : N.reticCount = k)
    (e : L ≃ L₂) : tcFreeLeafCount (toTCNetwork (N.relabel e)
      ((N.relabel_isTreeChild_iff e).mpr hTC) ((N.relabel_reticCount e).trans hk)) =
      tcFreeLeafCount (toTCNetwork N hTC hk) := by
  rw [tcFreeLeafCount_toTCNetwork, tcFreeLeafCount_toTCNetwork]; exact N.relabel_freeLeafCount e

theorem tcNonFreeLeafCount_toTCNetwork_relabel {V L₂ : Type*} [Fintype V] [Fintype L₂]
    (N : BinaryPhylogeneticNetwork V L) (hTC : N.IsTreeChild) (hk : N.reticCount = k)
    (e : L ≃ L₂) : tcNonFreeLeafCount (toTCNetwork (N.relabel e)
      ((N.relabel_isTreeChild_iff e).mpr hTC) ((N.relabel_reticCount e).trans hk)) =
      tcNonFreeLeafCount (toTCNetwork N hTC hk) := by
  rw [tcNonFreeLeafCount_toTCNetwork, tcNonFreeLeafCount_toTCNetwork]
  exact N.relabel_nonFreeLeafCount e

end LiftedCounts

section GlobalSums

/-- The global non-free leaf count `H(n, k)` summed over all `q ∈ TC(n, k)`. -/
noncomputable def countH (n k : ℕ) : ℕ := ∑ q : TCNetwork (Fin n) k, tcNonFreeLeafCount q

/-- Definitional unfolding of `countH`. -/
lemma countH_def (n k : ℕ) :
    countH n k = ∑ q : TCNetwork (Fin n) k, tcNonFreeLeafCount q := by rfl

/-- The global free leaf count `Γ(n, k)` summed over all `q ∈ TC(n, k)`. -/
noncomputable def countGamma (n k : ℕ) : ℕ := ∑ q : TCNetwork (Fin n) k, tcFreeLeafCount q

/-- Definitional unfolding of `countGamma`. -/
lemma countGamma_def (n k : ℕ) :
    countGamma n k = ∑ q : TCNetwork (Fin n) k, tcFreeLeafCount q := by rfl

/-- Equation `eqn44`: `H(n, k) + Γ(n, k) = n * a_{n, k}`. -/
theorem countH_add_countGamma (n k : ℕ) : countH n k + countGamma n k = n * tcCount n k := by
  rw [countH_def, countGamma_def, ← sum_add_distrib,
    sum_congr rfl fun q _ ↦ (tcNonFreeLeafCount_add_tcFreeLeafCount q).trans (Fintype.card_fin n),
    sum_const, card_univ, smul_eq_mul, tcCount_def, mul_comm]

theorem countH_zero (n : ℕ) : countH n 0 = 0 :=
  countH_def n 0 ▸ sum_eq_zero fun q _ ↦ Quotient.inductionOn q fun N ↦
    (tcNonFreeLeafCount_mk N).trans (N.1.nonFreeLeafCount_eq_zero_of_reticCount_eq_zero N.2.2)

theorem countH_one_zero : countH 1 0 = 0 := countH_zero 1

theorem countH_eq_zero_of_le {n k : ℕ} (h : n ≤ k) : countH n k = 0 := by
  have hempty : IsEmpty (TCNetwork (Fin n) k) := ⟨fun q ↦ by
    obtain ⟨N, _⟩ := Quotient.exists_rep q
    have hlt := N.1.reticCount_lt_taxa N.2.1; rw [N.2.2, Fintype.card_fin] at hlt; omega⟩
  rw [countH_def]; exact sum_eq_zero fun q _ ↦ (hempty.false q).elim

theorem countGamma_eq_sum_card_free (n k : ℕ) : countGamma n k =
    ∑ a : Fin n, Fintype.card {q : TCNetwork (Fin n) k // tcIsFreeLeaf q a} := by
  classical
  rw [countGamma_def, sum_congr rfl fun q _ ↦ show tcFreeLeafCount q =
      ∑ a : Fin n, (if tcIsFreeLeaf q a then 1 else 0) by
    rw [tcFreeLeafCount_eq_card_filter, card_filter_classical, ← sum_filter, sum_const,
      smul_eq_mul, mul_one], sum_comm]
  exact sum_congr rfl fun a _ ↦ by
    rw [Fintype.card_subtype, ← sum_filter, sum_const, smul_eq_mul, mul_one]

end GlobalSums

/-! ### 3. Marked-Tree-Edge Quotient and Lemma `lem12` (`eqn55`) -/

section IsoHelpers
variable {V₁ V₂ V₃ L : Type*} [Fintype V₁] [Fintype V₂] [Fintype V₃] [Fintype L]

private def isoSymm {N₁ : BinaryPhylogeneticNetwork V₁ L} {N₂ : BinaryPhylogeneticNetwork V₂ L}
    (φ : N₁.Iso N₂) : N₂.Iso N₁ :=
  ⟨φ.toDigraphIso.symm, fun a ↦ φ.toDigraphIso.symm_apply_eq.mpr (φ.map_leafOf a).symm⟩

private lemma isoSymm_apply_apply {N₁ : BinaryPhylogeneticNetwork V₁ L}
    {N₂ : BinaryPhylogeneticNetwork V₂ L} (φ : N₁.Iso N₂) (v : V₁) : isoSymm φ (φ v) = v := by
  rw [← (isoSymm φ).coe_toDigraphIso, ← φ.coe_toDigraphIso]; exact φ.toDigraphIso.symm_apply_apply v

private lemma isoApply_symm_apply {N₁ : BinaryPhylogeneticNetwork V₁ L}
    {N₂ : BinaryPhylogeneticNetwork V₂ L} (φ : N₁.Iso N₂) (v : V₂) : φ (isoSymm φ v) = v := by
  rw [← φ.coe_toDigraphIso, ← (isoSymm φ).coe_toDigraphIso]; exact φ.toDigraphIso.apply_symm_apply v

private def isoTrans {N₁ : BinaryPhylogeneticNetwork V₁ L}
    {N₂ : BinaryPhylogeneticNetwork V₂ L} {N₃ : BinaryPhylogeneticNetwork V₃ L}
    (φ : N₁.Iso N₂) (ψ : N₂.Iso N₃) : N₁.Iso N₃ :=
  ⟨φ.toDigraphIso.trans ψ.toDigraphIso, fun a ↦ by
    change ψ.toDigraphIso (φ.toDigraphIso (N₁.leafOf a)) = N₃.leafOf a
    rw [φ.map_leafOf, ψ.map_leafOf]⟩

private lemma isoTrans_apply {N₁ : BinaryPhylogeneticNetwork V₁ L}
    {N₂ : BinaryPhylogeneticNetwork V₂ L} {N₃ : BinaryPhylogeneticNetwork V₃ L}
    (φ : N₁.Iso N₂) (ψ : N₂.Iso N₃) (v : V₁) : isoTrans φ ψ v = ψ (φ v) := by
  rw [← (isoTrans φ ψ).coe_toDigraphIso, ← φ.coe_toDigraphIso, ← ψ.coe_toDigraphIso]; rfl

end IsoHelpers

section MarkedTreeEdge

/-- Representatives of tree-child networks with `k` reticulations on taxon type `L` equipped with
a distinguished tree edge. -/
abbrev MarkedTreeEdgeRep (L : Type*) [Fintype L] (k : ℕ) : Type _ :=
  Σ M : TreeChildNetworkRep L k,
    { p : Fin (2 * Fintype.card L + 2 * k) × Fin (2 * Fintype.card L + 2 * k) //
      M.1.IsTreeEdge p.1 p.2 }

/-- Leaf-preserving and marked-edge-preserving isomorphism equivalence on
`MarkedTreeEdgeRep L k`. -/
def markedTreeEdgeSetoid (L : Type*) [Fintype L] (k : ℕ) : Setoid (MarkedTreeEdgeRep L k) where
  r x y := ∃ φ : x.1.1.Iso y.1.1, φ x.2.1.1 = y.2.1.1 ∧ φ x.2.1.2 = y.2.1.2
  iseqv :=
    { refl := fun x ↦ ⟨⟨RelIso.refl x.1.1.digraph.Adj, fun _ ↦ rfl⟩,
        by rw [← BinaryPhylogeneticNetwork.Iso.coe_toDigraphIso]; rfl,
        by rw [← BinaryPhylogeneticNetwork.Iso.coe_toDigraphIso]; rfl⟩
      symm := fun ⟨φ, h1, h2⟩ ↦ ⟨isoSymm φ, by rw [← h1, isoSymm_apply_apply],
        by rw [← h2, isoSymm_apply_apply]⟩
      trans := fun ⟨φ, h1, h2⟩ ⟨ψ, k1, k2⟩ ↦
        ⟨isoTrans φ ψ, by rw [isoTrans_apply, h1, k1], by rw [isoTrans_apply, h2, k2]⟩ }

/-- Isomorphism classes of tree-child networks with `k` reticulations on `L` equipped with a
distinguished tree edge. -/
abbrev MarkedTreeEdgeTC (L : Type*) [Fintype L] (k : ℕ) : Type _ :=
  Quotient (markedTreeEdgeSetoid L k)

noncomputable instance instFintypeMarkedTreeEdgeTC (L : Type*) [Fintype L] (k : ℕ) :
    Fintype (MarkedTreeEdgeTC L k) := by
  classical exact @Fintype.ofFinite _ (Quotient.finite (markedTreeEdgeSetoid L k))

theorem markedTreeEdgeTC_eq_iff {L : Type*} [Fintype L] {k : ℕ}
    (x y : MarkedTreeEdgeRep L k) :
    (⟦x⟧ : MarkedTreeEdgeTC L k) = ⟦y⟧ ↔
      ∃ φ : x.1.1.Iso y.1.1, φ x.2.1.1 = y.2.1.1 ∧ φ x.2.1.2 = y.2.1.2 := by
  rw [Quotient.eq]; rfl

private noncomputable def stdIso {V L : Type*} [Fintype V] [Fintype L] {k : ℕ}
    (M : BinaryPhylogeneticNetwork V L) (hk : M.reticCount = k) : M.Iso
      (BinaryPhylogeneticNetwork.Iso.transport M
        (Fintype.equivFinOfCardEq (hk ▸ M.card_vertices_eq))) :=
  BinaryPhylogeneticNetwork.Iso.transportIso M _

private noncomputable def toMarkedTreeEdgeTC {V L : Type*} [Fintype V] [Fintype L] {k : ℕ}
    (M : BinaryPhylogeneticNetwork V L) (hTC : M.IsTreeChild) (hk : M.reticCount = k)
    {u v : V} (huv : M.IsTreeEdge u v) : MarkedTreeEdgeTC L k :=
  let φ := stdIso M hk
  ⟦⟨⟨BinaryPhylogeneticNetwork.Iso.transport M _, φ.isTreeChild_iff.mp hTC,
    φ.reticCount_eq.symm.trans hk⟩, ⟨(φ u, φ v), φ.isTreeEdge_iff.mpr huv⟩⟩⟧

private theorem toMarkedTreeEdgeTC_eq_iff {V₁ V₂ L : Type*} [Fintype V₁] [Fintype V₂]
    [Fintype L] {k : ℕ}
    {M₁ : BinaryPhylogeneticNetwork V₁ L} (hTC₁ : M₁.IsTreeChild) (hk₁ : M₁.reticCount = k)
    {u₁ v₁ : V₁} (huv₁ : M₁.IsTreeEdge u₁ v₁)
    {M₂ : BinaryPhylogeneticNetwork V₂ L} (hTC₂ : M₂.IsTreeChild) (hk₂ : M₂.reticCount = k)
    {u₂ v₂ : V₂} (huv₂ : M₂.IsTreeEdge u₂ v₂) :
    toMarkedTreeEdgeTC M₁ hTC₁ hk₁ huv₁ = toMarkedTreeEdgeTC M₂ hTC₂ hk₂ huv₂ ↔
      ∃ ψ : M₁.Iso M₂, ψ u₁ = u₂ ∧ ψ v₁ = v₂ := by
  rw [toMarkedTreeEdgeTC, toMarkedTreeEdgeTC, markedTreeEdgeTC_eq_iff]; dsimp only
  let φ₁ := stdIso M₁ hk₁; let φ₂ := stdIso M₂ hk₂
  constructor
  · rintro ⟨χ, h1, h2⟩; exact ⟨isoTrans (isoTrans φ₁ χ) (isoSymm φ₂),
      by rw [isoTrans_apply, isoTrans_apply, h1, isoSymm_apply_apply],
      by rw [isoTrans_apply, isoTrans_apply, h2, isoSymm_apply_apply]⟩
  · rintro ⟨ψ, h1, h2⟩; exact ⟨isoTrans (isoSymm φ₁) (isoTrans ψ φ₂),
      by rw [isoTrans_apply, isoTrans_apply, isoSymm_apply_apply, h1],
      by rw [isoTrans_apply, isoTrans_apply, isoSymm_apply_apply, h2]⟩

private def markedTreeEdgeProj {L : Type*} [Fintype L] {k : ℕ}
    (x : MarkedTreeEdgeTC L k) : TCNetwork L k :=
  Quotient.liftOn x (fun m ↦ ⟦m.1⟧) (fun _ _ h ↦ Quotient.sound ⟨h.choose⟩)

private noncomputable def fiberIso {L : Type*} [Fintype L] {k : ℕ}
    (M : TreeChildNetworkRep L k) (x : {x : MarkedTreeEdgeTC L k // markedTreeEdgeProj x = ⟦M⟧}) :
    (Quotient.out x.1).1.1.Iso M.1 :=
  have hm : markedTreeEdgeProj ⟦Quotient.out x.1⟧ = ⟦M⟧ := by rw [Quotient.out_eq]; exact x.2
  Classical.choice (Quotient.exact hm : Nonempty ((Quotient.out x.1).1.1.Iso M.1))

private noncomputable def fiberEquivMarkedTreeEdge {L : Type*} [Fintype L] {k : ℕ}
    (M : TreeChildNetworkRep L k) :
    {x : MarkedTreeEdgeTC L k // markedTreeEdgeProj x = ⟦M⟧} ≃
      {p : Fin (2 * Fintype.card L + 2 * k) × Fin (2 * Fintype.card L + 2 * k) //
        M.1.IsTreeEdge p.1 p.2} where
  toFun x := let m := Quotient.out x.1; let φ := fiberIso M x
    ⟨(φ m.2.1.1, φ m.2.1.2), φ.isTreeEdge_iff.mpr m.2.2⟩
  invFun e := ⟨⟦⟨M, e⟩⟧, rfl⟩
  left_inv x := Subtype.ext (((markedTreeEdgeTC_eq_iff _ _).mpr
    ⟨isoSymm (fiberIso M x), isoSymm_apply_apply _ _, isoSymm_apply_apply _ _⟩).trans
    (Quotient.out_eq x.1))
  right_inv e := by
    dsimp only; let m := Quotient.out (⟦⟨M, e⟩⟧ : MarkedTreeEdgeTC L k)
    obtain ⟨ψ, h1, h2⟩ := (markedTreeEdgeTC_eq_iff m ⟨M, e⟩).mp (Quotient.out_eq _)
    have hs := (BinaryPhylogeneticNetwork.Iso.subsingleton m.1.2.1).allEq
      (fiberIso M ⟨⟦⟨M, e⟩⟧, rfl⟩) ψ
    exact Subtype.ext (Prod.ext
      ((congrArg (fun χ : m.1.1.Iso M.1 ↦ χ m.2.1.1) hs).trans h1)
      ((congrArg (fun χ : m.1.1.Iso M.1 ↦ χ m.2.1.2) hs).trans h2))

theorem card_markedTreeEdgeTC (L : Type*) [Fintype L] (k : ℕ) :
    Fintype.card (MarkedTreeEdgeTC L k) =
      (2 * Fintype.card L + k - 1) * tcCount (Fintype.card L) k := by
  classical
  rw [Fintype.card_congr (Equiv.sigmaFiberEquiv markedTreeEdgeProj).symm, Fintype.card_sigma,
    sum_congr rfl (g := fun _ ↦ 2 * Fintype.card L + k - 1) fun q _ ↦
      Quotient.inductionOn q fun M ↦ by
        rw [Fintype.card_congr (fiberEquivMarkedTreeEdge M), Fintype.card_subtype,
          ← M.1.treeEdgeCount_def, M.1.card_treeEdges, M.2.2],
    sum_const, card_univ, smul_eq_mul, card_tcNetwork_eq, mul_comm]

end MarkedTreeEdge

section DeleteAndInsertHelpers
open BinaryPhylogeneticNetwork
variable {V L : Type*} [Fintype V] [Fintype L]

private theorem existsUnique_parent_of_not_isRetic_ne_root
    (N : BinaryPhylogeneticNetwork V L) {v : V} (hvr : v ≠ N.root) (hnr : ¬ N.IsReticNode v) :
    ∃! u : V, N.digraph.Adj u v := by
  have hind : N.digraph.inDegree v = 1 := by
    rcases N.eq_or_isLeaf_or_isTreeNode_or_isReticNode v with rfl | hl | ht | hr <;>
      [exact (hvr rfl).elim; exact N.isLeaf_inDegree_eq hl;
       exact (isTreeNode_iff.mp ht).1; exact (hnr hr).elim]
  obtain ⟨u, hu⟩ := Digraph.inDegree_pos_iff.mp (hind ▸ Nat.zero_lt_one)
  exact ⟨u, hu, fun u' hu' ↦ N.eq_of_adj_of_not_isRetic hu' hu hnr⟩

private theorem existsUnique_other_child_of_isTreeNode
    (N : BinaryPhylogeneticNetwork V L) {w l : V} (hw : N.IsTreeNode w) (hwl : N.digraph.Adj w l) :
    ∃! c : V, N.digraph.Adj w c ∧ c ≠ l := by
  classical
  have hout := (isTreeNode_iff.mp hw).2; rw [Digraph.outDegree_eq_card_filter] at hout
  have hl : l ∈ univ.filter fun c : V ↦ N.digraph.Adj w c := by simpa using hwl
  obtain ⟨c, hc⟩ := card_eq_one.mp (by rw [card_erase_of_mem hl, hout])
  have hp := mem_erase.mp (hc ▸ mem_singleton_self c)
  refine ⟨c, ⟨(mem_filter.mp hp.2).2, hp.1⟩, fun c' ⟨hwc', hne'⟩ ↦ ?_⟩
  have hm : c' ∈ (univ.filter fun c : V ↦ N.digraph.Adj w c).erase l :=
    mem_erase.mpr ⟨hne', mem_filter.mpr ⟨mem_univ _, hwc'⟩⟩
  rw [hc, mem_singleton] at hm; exact hm

private noncomputable def leafParent (N : BinaryPhylogeneticNetwork V L) (a : L) : V :=
  Classical.choose (N.existsUnique_parent_of_isLeaf a).exists

private lemma leafParent_adj (N : BinaryPhylogeneticNetwork V L) (a : L) :
    N.digraph.Adj (leafParent N a) (N.leafOf a) :=
  Classical.choose_spec (N.existsUnique_parent_of_isLeaf a).exists

private lemma leafParent_unique {N : BinaryPhylogeneticNetwork V L} {a : L} {u : V}
    (hu : N.digraph.Adj u (N.leafOf a)) : u = leafParent N a :=
  (N.existsUnique_parent_of_isLeaf a).unique hu (leafParent_adj N a)

private lemma leafParent_spec (N : BinaryPhylogeneticNetwork V L)
    (hn : 2 ≤ Fintype.card L) {a : L} (ha : N.IsFreeLeaf a) :
    leafParent N a ≠ N.root ∧ N.IsFreeNode (leafParent N a) ∧ N.IsTreeNode (leafParent N a) ∧
      leafParent N a ≠ N.leafOf a ∧ ¬ N.IsReticNode (leafParent N a) := by
  have hnr : leafParent N a ≠ N.root :=
    fun h ↦ N.not_adj_root_leafOf_of_two_le hn a (h ▸ leafParent_adj N a)
  obtain ⟨p, hp, hfp⟩ := N.isFreeLeaf_iff_parent_isFreeNode.mp ha
  have hfree : N.IsFreeNode (leafParent N a) := leafParent_unique hp ▸ hfp
  have htree : N.IsTreeNode (leafParent N a) := ((isFreeNode_iff.mp hfree).1).resolve_left hnr
  exact ⟨hnr, hfree, htree, N.acyclic.isLoopless.ne_of_adj (leafParent_adj N a), fun hr ↦ by
    have h2 := (isTreeNode_iff.mp htree).2; have h1 := (isReticNode_iff.mp hr).2; omega⟩

private noncomputable def leafGrandparent (N : BinaryPhylogeneticNetwork V L)
    (hn : 2 ≤ Fintype.card L) {a : L} (ha : N.IsFreeLeaf a) : V :=
  let hs := leafParent_spec N hn ha
  Classical.choose (existsUnique_parent_of_not_isRetic_ne_root N hs.1 hs.2.2.2.2).exists

private lemma leafGrandparent_spec (N : BinaryPhylogeneticNetwork V L)
    (hn : 2 ≤ Fintype.card L) {a : L} (ha : N.IsFreeLeaf a) :
    N.digraph.Adj (leafGrandparent N hn ha) (leafParent N a) ∧
      leafGrandparent N hn ha ≠ N.leafOf a ∧ leafGrandparent N hn ha ≠ leafParent N a := by
  let hs := leafParent_spec N hn ha
  have hadj : N.digraph.Adj (leafGrandparent N hn ha) (leafParent N a) :=
    Classical.choose_spec (existsUnique_parent_of_not_isRetic_ne_root N hs.1 hs.2.2.2.2).exists
  exact ⟨hadj, fun h ↦ (Digraph.outDegree_eq_zero_iff (D := N.digraph)).mp
    (isLeaf_iff.mp (N.isLeaf_leafOf a)) (leafParent N a) (h ▸ hadj),
    N.acyclic.isLoopless.ne_of_adj hadj⟩

private lemma leafGrandparent_unique {N : BinaryPhylogeneticNetwork V L}
    (hn : 2 ≤ Fintype.card L) {a : L} (ha : N.IsFreeLeaf a) {u : V}
    (hu : N.digraph.Adj u (leafParent N a)) : u = leafGrandparent N hn ha :=
  let hs := leafParent_spec N hn ha
  (existsUnique_parent_of_not_isRetic_ne_root N hs.1 hs.2.2.2.2).unique hu
    (leafGrandparent_spec N hn ha).1

private noncomputable def leafSibling (N : BinaryPhylogeneticNetwork V L)
    (hn : 2 ≤ Fintype.card L) {a : L} (ha : N.IsFreeLeaf a) : V :=
  Classical.choose (existsUnique_other_child_of_isTreeNode N
    (leafParent_spec N hn ha).2.2.1 (leafParent_adj N a)).exists

private lemma leafSibling_spec (N : BinaryPhylogeneticNetwork V L)
    (hn : 2 ≤ Fintype.card L) {a : L} (ha : N.IsFreeLeaf a) :
    N.digraph.Adj (leafParent N a) (leafSibling N hn ha) ∧ leafSibling N hn ha ≠ N.leafOf a ∧
      leafSibling N hn ha ≠ leafParent N a ∧ ¬ N.IsReticNode (leafSibling N hn ha) ∧
      N.digraph.inDegree (leafSibling N hn ha) = 1 ∧
      ¬ N.digraph.Adj (leafGrandparent N hn ha) (leafSibling N hn ha) := by
  have hsp := Classical.choose_spec (existsUnique_other_child_of_isTreeNode N
    (leafParent_spec N hn ha).2.2.1 (leafParent_adj N a)).exists
  have hnr : ¬ N.IsReticNode (leafSibling N hn ha) :=
    (isFreeNode_iff.mp (leafParent_spec N hn ha).2.1).2 _ hsp.1
  exact ⟨hsp.1, hsp.2, (N.acyclic.isLoopless.ne_of_adj hsp.1).symm, hnr,
    N.inDegree_eq_one_of_adj_of_not_isRetic hsp.1 hnr,
    fun h ↦ (leafGrandparent_spec N hn ha).2.2 (N.eq_of_adj_of_not_isRetic h hsp.1 hnr)⟩

private lemma leafSibling_unique {N : BinaryPhylogeneticNetwork V L}
    (hn : 2 ≤ Fintype.card L) {a : L} (ha : N.IsFreeLeaf a) {c : V}
    (hwc : N.digraph.Adj (leafParent N a) c) (hne : c ≠ N.leafOf a) :
    c = leafSibling N hn ha :=
  (existsUnique_other_child_of_isTreeNode N (leafParent_spec N hn ha).2.2.1
    (leafParent_adj N a)).unique ⟨hwc, hne⟩
    ⟨(leafSibling_spec N hn ha).1, (leafSibling_spec N hn ha).2.1⟩

end DeleteAndInsertHelpers

section DeleteFreeLeaf
open BinaryPhylogeneticNetwork
variable {V L : Type*} [Fintype V] [Fintype L]

private abbrev DeleteLeafVert (N : BinaryPhylogeneticNetwork V L) (a : L) : Type _ :=
  {v : V // v ≠ N.leafOf a}

private def deleteLeafDigraph (N : BinaryPhylogeneticNetwork V L) (a : L) :
    Digraph (DeleteLeafVert N a) := N.digraph.induce {v : V | v ≠ N.leafOf a}

private lemma deleteLeafDigraph_adj (N : BinaryPhylogeneticNetwork V L) (a : L)
    (x y : DeleteLeafVert N a) : (deleteLeafDigraph N a).Adj x y ↔ N.digraph.Adj x.1 y.1 :=
  Digraph.induce_adj

private lemma deleteLeafDigraph_isAcyclic (N : BinaryPhylogeneticNetwork V L) (a : L) :
    (deleteLeafDigraph N a).IsAcyclic := N.acyclic.induce _

private lemma card_filter_deleteLeafVert [DecidableEq V] (N : BinaryPhylogeneticNetwork V L)
    (a : L) (q : DeleteLeafVert N a → Prop) [DecidablePred q] (p : V → Prop) [DecidablePred p]
    (hiff : ∀ u, q u ↔ p u.1) (hp : ¬ p (N.leafOf a)) :
    (univ.filter q).card = (univ.filter p).card :=
  card_bij (fun u _ ↦ u.1)
    (fun u hu ↦ mem_filter.mpr ⟨mem_univ _, (hiff u).mp (mem_filter.mp hu).2⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) fun u hu ↦
    have hne : u ≠ N.leafOf a := fun h ↦ hp (h ▸ (mem_filter.mp hu).2)
    ⟨⟨u, hne⟩, mem_filter.mpr ⟨mem_univ _, (hiff ⟨u, hne⟩).mpr (mem_filter.mp hu).2⟩, rfl⟩

private lemma deleteLeafDigraph_inDegree [DecidableEq V]
    (N : BinaryPhylogeneticNetwork V L) (a : L) (x : DeleteLeafVert N a) :
    (deleteLeafDigraph N a).inDegree x = N.digraph.inDegree x.1 := by
  classical
  rw [Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
  exact card_filter_deleteLeafVert N a _ _ (fun u ↦ deleteLeafDigraph_adj N a u x) fun h ↦
    (Digraph.outDegree_eq_zero_iff (D := N.digraph)).mp
      (isLeaf_iff.mp (N.isLeaf_leafOf a)) x.1 h

private lemma deleteLeafDigraph_outDegree_ne [DecidableEq V] (N : BinaryPhylogeneticNetwork V L)
    (a : L) (x : DeleteLeafVert N a) (hx : x.1 ≠ leafParent N a) :
    (deleteLeafDigraph N a).outDegree x = N.digraph.outDegree x.1 := by
  classical
  rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
  exact card_filter_deleteLeafVert N a _ _ (fun y ↦ deleteLeafDigraph_adj N a x y)
    fun h ↦ hx (leafParent_unique h)

private lemma deleteLeafDigraph_outDegree_eq [DecidableEq V] (N : BinaryPhylogeneticNetwork V L)
    (hn : 2 ≤ Fintype.card L) {a : L} (ha : N.IsFreeLeaf a) (x : DeleteLeafVert N a)
    (hx : x.1 = leafParent N a) : (deleteLeafDigraph N a).outDegree x = 1 := by
  classical
  rw [Digraph.outDegree_eq_card_filter, card_eq_one]
  refine ⟨⟨leafSibling N hn ha, (leafSibling_spec N hn ha).2.1⟩, ?_⟩
  ext y; simp only [mem_filter, mem_univ, true_and, mem_singleton, deleteLeafDigraph_adj, hx]
  exact ⟨fun hxy ↦ Subtype.ext (leafSibling_unique hn ha hxy y.2),
    fun heq ↦ heq ▸ (leafSibling_spec N hn ha).1⟩

private noncomputable def deleteFreeLeafNet [DecidableEq V] [DecidableEq L]
    (N : BinaryPhylogeneticNetwork V L) (hn : 2 ≤ Fintype.card L) {a : L} (ha : N.IsFreeLeaf a) :
    BinaryPhylogeneticNetwork {x : DeleteLeafVert N a // ¬ (x.1 = leafParent N a)}
      {b : L // b ≠ a} :=
  let D := deleteLeafDigraph N a
  let supp : DeleteLeafVert N a → Prop := fun x ↦ x.1 = leafParent N a
  let rt : DeleteLeafVert N a := ⟨N.root, (N.root_ne_of_isLeaf (N.isLeaf_leafOf a)).symm⟩
  have hrt_ns : ¬ supp rt := fun h ↦ (leafParent_spec N hn ha).1 h.symm
  have hsupp_iff : ∀ x : DeleteLeafVert N a, supp x ↔ D.inDegree x = 1 ∧ D.outDegree x = 1 :=
    fun x ↦ ⟨fun hx ↦ ⟨by
        rw [deleteLeafDigraph_inDegree, hx]
        exact (isTreeNode_iff.mp (leafParent_spec N hn ha).2.2.1).1,
      deleteLeafDigraph_outDegree_eq N hn ha x hx⟩, fun ⟨hin, hout⟩ ↦ by
        by_contra hx; rw [deleteLeafDigraph_inDegree] at hin
        rw [deleteLeafDigraph_outDegree_ne N a x hx] at hout
        rcases N.vertex_deg_dichotomy x.1 with h1 | h2 | h3 | h4 <;>
          [rw [h1, N.root_inDegree] at hin; skip; skip; skip] <;> omega⟩
  have hleaf_iff : ∀ x : DeleteLeafVert N a, D.outDegree x = 0 ↔ N.digraph.outDegree x.1 = 0 :=
    fun x ↦ by
      by_cases hx : x.1 = leafParent N a
      · rw [deleteLeafDigraph_outDegree_eq N hn ha x hx, hx,
          (isTreeNode_iff.mp (leafParent_spec N hn ha).2.2.1).2]; decide
      · rw [deleteLeafDigraph_outDegree_ne N a x hx]
  let leafEquiv : {x : DeleteLeafVert N a // D.outDegree x = 0} ≃ {b : L // b ≠ a} :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨N.leafEquiv ⟨x.1, (hleaf_iff x).mp hx⟩, fun heq ↦ x.2 (by
        have := N.leafOf_leafEquiv x.1 ((hleaf_iff x).mp hx); rw [heq] at this; exact this.symm)⟩
      invFun := fun ⟨b, hb⟩ ↦ ⟨⟨N.leafOf b, fun heq ↦ hb (N.leafOf_injective heq)⟩,
        (hleaf_iff _).mpr (isLeaf_iff.mp (N.isLeaf_leafOf b))⟩
      left_inv := fun ⟨⟨x, _⟩, hx⟩ ↦
        Subtype.ext (Subtype.ext (N.leafOf_leafEquiv x ((hleaf_iff _).mp hx)))
      right_inv := fun ⟨b, _⟩ ↦ Subtype.ext (N.leafEquiv_leafOf b) }
  have hdeg_dich : ∀ x : DeleteLeafVert N a, x = rt ∨ (D.outDegree x = 0 ∧ D.inDegree x = 1) ∨
      (D.inDegree x = 1 ∧ D.outDegree x = 2) ∨ (D.inDegree x = 2 ∧ D.outDegree x = 1) ∨
      (D.inDegree x = 1 ∧ D.outDegree x = 1) := fun x ↦ by
    by_cases hx : x.1 = leafParent N a
    · exact .inr (.inr (.inr (.inr ((hsupp_iff x).mp hx))))
    · rw [deleteLeafDigraph_inDegree, deleteLeafDigraph_outDegree_ne N a x hx]
      rcases N.vertex_deg_dichotomy x.1 with h1 | h2 | h3 | h4 <;>
        [exact .inl (Subtype.ext h1); exact .inr (.inl h2);
         exact .inr (.inr (.inl h3)); exact .inr (.inr (.inr (.inl h4)))]
  have hchild : ∀ z c : DeleteLeafVert N a, supp z → D.Adj z c → D.inDegree c = 1 :=
    fun z c hz hzc ↦ by
      rw [deleteLeafDigraph_inDegree]; rw [deleteLeafDigraph_adj] at hzc
      rw [show z.1 = leafParent N a from hz] at hzc
      exact N.inDegree_eq_one_of_adj_of_not_isRetic hzc
        ((isFreeNode_iff.mp (leafParent_spec N hn ha).2.1).2 c.1 hzc)
  suppressNetwork D (deleteLeafDigraph_isAcyclic N a) rt supp hrt_ns
    (by rw [deleteLeafDigraph_inDegree]; exact N.root_inDegree)
    (by rw [deleteLeafDigraph_outDegree_ne N a rt (fun h ↦ hrt_ns h)]; exact N.root_outDegree)
    leafEquiv hdeg_dich hsupp_iff hchild

private lemma deleteFreeLeafNet_adj_iff [DecidableEq V] [DecidableEq L]
    (N : BinaryPhylogeneticNetwork V L) (hn : 2 ≤ Fintype.card L) {a : L} (ha : N.IsFreeLeaf a)
    (x y : {x : DeleteLeafVert N a // ¬ (x.1 = leafParent N a)}) :
    (deleteFreeLeafNet N hn ha).digraph.Adj x y ↔ N.digraph.Adj x.1.1 y.1.1 ∨
      (N.digraph.Adj x.1.1 (leafParent N a) ∧ N.digraph.Adj (leafParent N a) y.1.1) := by
  dsimp only [deleteFreeLeafNet]; rw [suppressNetwork_digraph, suppressDigraph_adj_iff]
  refine ⟨fun ⟨u, hxu, huy⟩ ↦ ?_, fun h ↦ h.elim
    (fun hxy ↦ ⟨y.1, (deleteLeafDigraph_adj N a x.1 y.1).mpr hxy, suppressChain_refl _ _ _⟩)
    fun ⟨hxw, hwy⟩ ↦
      let w₀ : DeleteLeafVert N a := ⟨leafParent N a, (leafParent_spec N hn ha).2.2.2.1⟩
      ⟨w₀, (deleteLeafDigraph_adj N a x.1 w₀).mpr hxw,
        (suppressChain_refl _ _ y.1).head rfl ((deleteLeafDigraph_adj N a w₀ y.1).mpr hwy)⟩⟩
  rw [deleteLeafDigraph_adj] at hxu
  rcases reflTransGen_iff_eq_or_transGen.mp (suppressChain_iff.mp huy) with rfl | htr
  · exact .inl hxu
  · obtain ⟨w, huw, hwy⟩ := TransGen.head'_iff.mp htr
    rcases suppressStep_iff.mp huw with ⟨hu, hw⟩
    have huw'' := (deleteLeafDigraph_adj N a u w).mp hw; have hu' : u.1 = leafParent N a := hu
    have hwy_eq := suppressChain_of_not_supp
      (supp := fun v : DeleteLeafVert N a ↦ v.1 = leafParent N a)
      (fun heq ↦ N.acyclic.isLoopless.not_adj_self _ (hu' ▸ heq ▸ huw''))
      (suppressChain_iff.mpr hwy)
    rw [hu'] at hxu huw''; rw [congrArg Subtype.val hwy_eq] at huw''; exact .inr ⟨hxu, huw''⟩

private lemma deleteFreeLeafNet_leafOf [DecidableEq V] [DecidableEq L]
    (N : BinaryPhylogeneticNetwork V L) (hn : 2 ≤ Fintype.card L) {a : L} (ha : N.IsFreeLeaf a)
    (b : {b : L // b ≠ a}) : ((deleteFreeLeafNet N hn ha).leafOf b).1.1 = N.leafOf b.1 := by
  dsimp only [deleteFreeLeafNet]; rw [suppressNetwork_leafOf]; rfl

private lemma deleteFreeLeafNet_isTreeChild [DecidableEq V] [DecidableEq L]
    (N : BinaryPhylogeneticNetwork V L) (hTC : N.IsTreeChild) (hn : 2 ≤ Fintype.card L)
    {a : L} (ha : N.IsFreeLeaf a) : (deleteFreeLeafNet N hn ha).IsTreeChild := by
  rw [isTreeChild_def] at hTC; refine suppressNetwork_isTreeChild fun x hx hxout ↦ ?_
  rw [deleteLeafDigraph_outDegree_ne N a x hx] at hxout
  obtain ⟨y, hxy, hy_nr⟩ := hTC x.1 (fun hl ↦ hxout (isLeaf_iff.mp hl))
  have hy_ne : y ≠ N.leafOf a := by rintro rfl; exact hx (leafParent_unique hxy)
  refine ⟨⟨y, hy_ne⟩, (deleteLeafDigraph_adj N a x ⟨y, hy_ne⟩).mpr hxy, ?_⟩
  rw [deleteLeafDigraph_inDegree]; exact N.inDegree_eq_one_of_adj_of_not_isRetic hxy hy_nr

private lemma deleteFreeLeafNet_reticCount [DecidableEq V] [DecidableEq L]
    (N : BinaryPhylogeneticNetwork V L) (hn : 2 ≤ Fintype.card L) {a : L} (ha : N.IsFreeLeaf a) :
    (deleteFreeLeafNet N hn ha).reticCount = N.reticCount := by
  classical
  dsimp only [deleteFreeLeafNet]
  rw [suppressNetwork_reticCount, card_filter_classical, N.reticCount_def, card_filter_classical]
  refine card_bij (fun v _ ↦ v.1) (fun v hv ↦ by
      rw [mem_filter] at hv ⊢
      have hne : v.1 ≠ leafParent N a := fun heq ↦ by
        have := (isTreeNode_iff.mp (leafParent_spec N hn ha).2.2.1).1
        rw [deleteLeafDigraph_inDegree, heq] at hv; omega
      rw [deleteLeafDigraph_inDegree, deleteLeafDigraph_outDegree_ne N a v hne] at hv
      exact ⟨mem_univ _, isReticNode_iff.mpr hv.2⟩) (fun _ _ _ _ h ↦ Subtype.ext h)
    fun v hv ↦ by
      rw [mem_filter] at hv
      have hnl : v ≠ N.leafOf a := fun h ↦ not_isReticNode_leafOf N a (h ▸ hv.2)
      have hnw : v ≠ leafParent N a := fun heq ↦ (leafParent_spec N hn ha).2.2.2.2 (heq ▸ hv.2)
      refine ⟨⟨v, hnl⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
      rw [deleteLeafDigraph_inDegree, deleteLeafDigraph_outDegree_ne N a ⟨v, hnl⟩ hnw]
      exact isReticNode_iff.mp hv.2

private noncomputable def deleteLeafGrandparentV (N : BinaryPhylogeneticNetwork V L)
    (hn : 2 ≤ Fintype.card L) {a : L} (ha : N.IsFreeLeaf a) :
    {x : DeleteLeafVert N a // ¬ (x.1 = leafParent N a)} :=
  ⟨⟨leafGrandparent N hn ha, (leafGrandparent_spec N hn ha).2.1⟩,
    (leafGrandparent_spec N hn ha).2.2⟩

private noncomputable def deleteLeafSiblingV (N : BinaryPhylogeneticNetwork V L)
    (hn : 2 ≤ Fintype.card L) {a : L} (ha : N.IsFreeLeaf a) :
    {x : DeleteLeafVert N a // ¬ (x.1 = leafParent N a)} :=
  ⟨⟨leafSibling N hn ha, (leafSibling_spec N hn ha).2.1⟩, (leafSibling_spec N hn ha).2.2.1⟩

private lemma deleteFreeLeafNet_marked_isTreeEdge [DecidableEq V] [DecidableEq L]
    (N : BinaryPhylogeneticNetwork V L) (hn : 2 ≤ Fintype.card L) {a : L} (ha : N.IsFreeLeaf a) :
    (deleteFreeLeafNet N hn ha).IsTreeEdge
      (deleteLeafGrandparentV N hn ha) (deleteLeafSiblingV N hn ha) := by
  rw [isTreeEdge_iff]
  refine ⟨(deleteFreeLeafNet_adj_iff N hn ha _ _).mpr
      (.inr ⟨(leafGrandparent_spec N hn ha).1, (leafSibling_spec N hn ha).1⟩), ?_⟩
  dsimp only [deleteFreeLeafNet]; rw [suppressNetwork_isReticNode_iff, deleteLeafDigraph_inDegree]
  have h1 := (leafSibling_spec N hn ha).2.2.2.2.1; dsimp only [deleteLeafSiblingV]; omega

private lemma deleteFreeLeafNet_iso_of_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    [DecidableEq V₁] [DecidableEq V₂] [DecidableEq L]
    {N₁ : BinaryPhylogeneticNetwork V₁ L} {N₂ : BinaryPhylogeneticNetwork V₂ L}
    (φ : N₁.Iso N₂) (hn : 2 ≤ Fintype.card L) {a : L}
    (ha₁ : N₁.IsFreeLeaf a) (ha₂ : N₂.IsFreeLeaf a) :
    ∃ ψ : (deleteFreeLeafNet N₁ hn ha₁).Iso (deleteFreeLeafNet N₂ hn ha₂),
      ψ (deleteLeafGrandparentV N₁ hn ha₁) = deleteLeafGrandparentV N₂ hn ha₂ ∧
      ψ (deleteLeafSiblingV N₁ hn ha₁) = deleteLeafSiblingV N₂ hn ha₂ := by
  have hw : φ (leafParent N₁ a) = leafParent N₂ a := leafParent_unique (by
    rw [← φ.map_leafOf a, φ.coe_toDigraphIso]
    exact (φ.map_adj_iff _ _).mpr (leafParent_adj N₁ a))
  have hp : φ (leafGrandparent N₁ hn ha₁) = leafGrandparent N₂ hn ha₂ := leafGrandparent_unique hn
    ha₂ (hw ▸ (φ.map_adj_iff _ _).mpr (leafGrandparent_spec N₁ hn ha₁).1)
  have hc : φ (leafSibling N₁ hn ha₁) = leafSibling N₂ hn ha₂ := by
    apply leafSibling_unique hn ha₂ (hw ▸ (φ.map_adj_iff _ _).mpr (leafSibling_spec N₁ hn ha₁).1)
    rw [← φ.map_leafOf a, φ.coe_toDigraphIso]
    exact fun heq ↦ (leafSibling_spec N₁ hn ha₁).2.1 (φ.toDigraphIso.injective heq)
  have hL : ∀ v, φ v = N₂.leafOf a → v = N₁.leafOf a := fun _ h ↦
    φ.toDigraphIso.injective (by rw [φ.coe_toDigraphIso, h, ← φ.map_leafOf a])
  have hW : ∀ v, φ v = leafParent N₂ a → v = leafParent N₁ a := fun _ h ↦
    φ.toDigraphIso.injective (by rw [φ.coe_toDigraphIso, φ.coe_toDigraphIso, h, hw])
  have inv_eq : ∀ {v : V₂} {u : V₁}, isoSymm φ v = u → v = φ u := fun h ↦ by
    have h' := congrArg φ h; rwa [isoApply_symm_apply] at h'
  let ψ : (deleteFreeLeafNet N₁ hn ha₁).Iso (deleteFreeLeafNet N₂ hn ha₂) :=
    { toDigraphIso :=
        { toFun := fun x ↦ ⟨⟨φ x.1.1, fun h ↦ x.1.2 (hL _ h)⟩, fun h ↦ x.2 (hW _ h)⟩
          invFun := fun y ↦ ⟨⟨isoSymm φ y.1.1, fun h ↦ y.1.2 (by
              rw [inv_eq h, ← φ.coe_toDigraphIso (N₁.leafOf a), φ.map_leafOf a])⟩,
            fun h ↦ y.2 ((inv_eq h).trans hw)⟩
          left_inv := fun x ↦ Subtype.ext (Subtype.ext (isoSymm_apply_apply φ x.1.1))
          right_inv := fun y ↦ Subtype.ext (Subtype.ext (isoApply_symm_apply φ y.1.1))
          map_rel_iff' := fun {x y} ↦ by
            rw [deleteFreeLeafNet_adj_iff, deleteFreeLeafNet_adj_iff]
            change (N₂.digraph.Adj (φ x.1.1) (φ y.1.1) ∨ (N₂.digraph.Adj (φ x.1.1)
                (leafParent N₂ a) ∧ N₂.digraph.Adj (leafParent N₂ a) (φ y.1.1))) ↔ _
            rw [φ.map_adj_iff, ← hw, φ.map_adj_iff, φ.map_adj_iff] }
      map_leafOf := fun b ↦ Subtype.ext (Subtype.ext (by
        change φ ((deleteFreeLeafNet N₁ hn ha₁).leafOf b).1.1 =
          ((deleteFreeLeafNet N₂ hn ha₂).leafOf b).1.1
        rw [deleteFreeLeafNet_leafOf, deleteFreeLeafNet_leafOf,
          ← φ.coe_toDigraphIso (N₁.leafOf b.1), φ.map_leafOf b.1])) }
  exact ⟨ψ, by rw [← ψ.coe_toDigraphIso]; exact Subtype.ext (Subtype.ext hp),
    by rw [← ψ.coe_toDigraphIso]; exact Subtype.ext (Subtype.ext hc)⟩

end DeleteFreeLeaf

section InsertFreeLeaf
open BinaryPhylogeneticNetwork
variable {V_M L : Type*} [Fintype V_M] [Fintype L] [DecidableEq L]

private def insertFreeLeafDigraph {a : L}
    (M : BinaryPhylogeneticNetwork V_M {b : L // b ≠ a}) (u v : V_M) :
    Digraph (V_M ⊕ Fin 2) where
  Adj x y := match x, y with
    | .inl x', .inl y' => M.digraph.Adj x' y' ∧ ¬ (x' = u ∧ y' = v)
    | .inl x', .inr i => i = 0 ∧ x' = u
    | .inr i, .inl y' => i = 0 ∧ y' = v
    | .inr i, .inr j => i = 0 ∧ j = 1

private lemma insertFreeLeafDigraph_isAcyclic {a : L}
    (M : BinaryPhylogeneticNetwork V_M {b : L // b ≠ a}) (u v : V_M) (huv : M.digraph.Adj u v) :
    (insertFreeLeafDigraph M u v).IsAcyclic := by
  let inv : V_M ⊕ Fin 2 → V_M ⊕ Fin 2 → Prop
    | .inl x, .inl y => TransGen M.digraph.Adj x y
    | .inl x, .inr i => i = 0 → ReflTransGen M.digraph.Adj x u
    | .inr i, .inl y => i = 0 ∧ TransGen M.digraph.Adj u y
    | .inr i, .inr j => i = 0 ∧ j = 1
  have hinv : ∀ {x y : V_M ⊕ Fin 2}, TransGen (insertFreeLeafDigraph M u v).Adj x y → inv x y := by
    intro x y hxy
    induction hxy with
    | @single y hadj =>
      dsimp only [insertFreeLeafDigraph] at hadj
      rcases x with x' | i <;> rcases y with y' | j <;>
        [exact TransGen.single hadj.1; exact fun _ ↦ hadj.2 ▸ .refl;
         exact ⟨hadj.1, hadj.2 ▸ TransGen.single huv⟩; exact hadj]
    | @tail b c _ hbc ih =>
      dsimp only [insertFreeLeafDigraph] at hbc
      rcases x with x' | i <;> rcases b with b' | j <;> rcases c with c' | k <;>
        [exact ih.tail hbc.1; exact fun _ ↦ hbc.2 ▸ ih.to_reflTransGen;
         exact hbc.2 ▸ TransGen.tail' (ih hbc.1) huv;
         exact fun hk ↦ (Fin.zero_ne_one (hk.symm.trans hbc.2)).elim; exact ⟨ih.1, ih.2.tail hbc.1⟩;
         exact (M.acyclic u (hbc.2 ▸ ih.2)).elim;
         exact (Fin.zero_ne_one (ih.2.symm.trans hbc.1).symm).elim;
         exact (Fin.zero_ne_one (ih.2.symm.trans hbc.1).symm).elim]
  intro x hx; have h := hinv hx
  rcases x with x' | i <;> [exact M.acyclic x' h; exact Fin.zero_ne_one (h.1.symm.trans h.2)]

private lemma card_sum_fin2_bij (p : V_M ⊕ Fin 2 → Prop) [DecidablePred p]
    (q : V_M → Prop) [DecidablePred q] (w : V_M)
    (h1 : ∀ y, p (.inl y) → q y) (h2 : ∀ i, p (.inr i) → i = 0 ∧ q w)
    (h3 : ∀ y i, p (.inl y) → p (.inr i) → y ≠ w)
    (h4 : ∀ y, q y → (p (.inr 0) ∧ y = w) ∨ p (.inl y)) :
    (univ.filter p).card = (univ.filter q).card := by
  refine card_bij (fun z _ ↦ match z with | .inl y => y | .inr _ => w) ?_ ?_ ?_
  · rintro (y | i) hz <;> rw [mem_filter] at hz <;>
      [exact mem_filter.mpr ⟨mem_univ _, h1 y hz.2⟩;
       exact mem_filter.mpr ⟨mem_univ _, (h2 i hz.2).2⟩]
  · rintro (y₁ | i₁) hz₁ (y₂ | i₂) hz₂ hfeq <;> rw [mem_filter] at hz₁ hz₂ <;>
      [exact congrArg Sum.inl hfeq; exact (h3 y₁ i₂ hz₁.2 hz₂.2 hfeq).elim;
       exact (h3 y₂ i₁ hz₂.2 hz₁.2 hfeq.symm).elim;
       exact congrArg Sum.inr ((h2 i₁ hz₁.2).1.trans (h2 i₂ hz₂.2).1.symm)]
  · intro y hy; rcases h4 y (mem_filter.mp hy).2 with ⟨hp0, rfl⟩ | hpy
    · exact ⟨.inr 0, mem_filter.mpr ⟨mem_univ _, hp0⟩, rfl⟩
    · exact ⟨.inl y, mem_filter.mpr ⟨mem_univ _, hpy⟩, rfl⟩

private lemma insertFreeLeafDigraph_inDegree_inl {a : L}
    (M : BinaryPhylogeneticNetwork V_M {b : L // b ≠ a}) {u v : V_M}
    (huv : M.digraph.Adj u v) (x : V_M) :
    (insertFreeLeafDigraph M u v).inDegree (.inl x) = M.digraph.inDegree x := by
  classical
  rw [Digraph.inDegree_eq_card_filter, Digraph.inDegree_eq_card_filter]
  exact card_sum_fin2_bij _ _ u (fun _ h ↦ h.1) (fun _ h ↦ ⟨h.1, h.2 ▸ huv⟩)
    (fun _ _ h1 h2 heq ↦ h1.2 ⟨heq, h2.2⟩)
    fun y hy ↦ if h : y = u ∧ x = v then .inl ⟨⟨rfl, h.2⟩, h.1⟩ else .inr ⟨hy, h⟩

private lemma insertFreeLeafDigraph_outDegree_inl {a : L}
    (M : BinaryPhylogeneticNetwork V_M {b : L // b ≠ a}) {u v : V_M}
    (huv : M.digraph.Adj u v) (x : V_M) :
    (insertFreeLeafDigraph M u v).outDegree (.inl x) = M.digraph.outDegree x := by
  classical
  rw [Digraph.outDegree_eq_card_filter, Digraph.outDegree_eq_card_filter]
  exact card_sum_fin2_bij _ _ v (fun _ h ↦ h.1) (fun _ h ↦ ⟨h.1, h.2 ▸ huv⟩)
    (fun _ _ h1 h2 heq ↦ h1.2 ⟨h2.2, heq⟩)
    fun y hy ↦ if h : x = u ∧ y = v then .inl ⟨⟨rfl, h.1⟩, h.2⟩ else .inr ⟨hy, h⟩

private lemma insertFreeLeafDigraph_deg_inr {a : L}
    (M : BinaryPhylogeneticNetwork V_M {b : L // b ≠ a}) (u v : V_M) :
    (insertFreeLeafDigraph M u v).inDegree (.inr 0) = 1 ∧
      (insertFreeLeafDigraph M u v).outDegree (.inr 0) = 2 ∧
      (insertFreeLeafDigraph M u v).inDegree (.inr 1) = 1 ∧
      (insertFreeLeafDigraph M u v).outDegree (.inr 1) = 0 := by
  classical
  refine ⟨by rw [Digraph.inDegree_eq_card_filter, card_eq_one]
             exact ⟨.inl u, by ext (y | i) <;> simp [insertFreeLeafDigraph]⟩,
    by rw [Digraph.outDegree_eq_card_filter, show univ.filter (fun z : V_M ⊕ Fin 2 ↦
          (insertFreeLeafDigraph M u v).Adj (.inr 0) z) = {.inl v, .inr 1} by
        ext (y | i) <;> [simp [insertFreeLeafDigraph];
          (rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> simp [insertFreeLeafDigraph])],
        card_pair (by simp)],
    by rw [Digraph.inDegree_eq_card_filter, card_eq_one]
       exact ⟨.inr 0, by ext (y | i) <;> [simp [insertFreeLeafDigraph];
         (rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
           simp [insertFreeLeafDigraph, Fin.zero_ne_one.symm])]⟩,
    by rw [Digraph.outDegree_eq_card_filter, card_eq_zero, filter_eq_empty_iff]
       rintro (y | i) _ <;> simp [insertFreeLeafDigraph]⟩

private noncomputable def insertFreeLeafNet (a : L)
    (M : BinaryPhylogeneticNetwork V_M {b : L // b ≠ a}) {u v : V_M} (huv : M.IsTreeEdge u v) :
    BinaryPhylogeneticNetwork (V_M ⊕ Fin 2) L :=
  let h1 := (isTreeEdge_iff.mp huv).1; let hdeg := insertFreeLeafDigraph_deg_inr M u v
  let f : {z : V_M ⊕ Fin 2 // (insertFreeLeafDigraph M u v).outDegree z = 0} → L := fun
    | ⟨.inl x, hx⟩ => (M.leafEquiv ⟨x, by rwa [← insertFreeLeafDigraph_outDegree_inl M h1 x]⟩).1
    | ⟨.inr _, _⟩ => a
  let g : L → {z : V_M ⊕ Fin 2 // (insertFreeLeafDigraph M u v).outDegree z = 0} := fun b ↦
    if h : b = a then ⟨.inr 1, hdeg.2.2.2⟩ else ⟨.inl (M.leafOf ⟨b, h⟩), by
      rw [insertFreeLeafDigraph_outDegree_inl M h1]; exact isLeaf_iff.mp (M.isLeaf_leafOf ⟨b, h⟩)⟩
  { digraph := insertFreeLeafDigraph M u v
    acyclic := insertFreeLeafDigraph_isAcyclic M u v h1
    root := .inl M.root
    root_inDegree := by rw [insertFreeLeafDigraph_inDegree_inl M h1]; exact M.root_inDegree
    root_outDegree := by rw [insertFreeLeafDigraph_outDegree_inl M h1]; exact M.root_outDegree
    leafEquiv :=
      { toFun := f, invFun := g
        left_inv := fun ⟨z, hz⟩ ↦ by
          rcases z with x | i
          · dsimp only [f, g]; split_ifs with h
            · exact ((M.leafEquiv ⟨x, _⟩).2 h).elim
            · exact Subtype.ext (congrArg Sum.inl (M.leafOf_leafEquiv x _))
          · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
            · have h2 := hdeg.2.1; rw [h2] at hz; exact absurd hz (by decide)
            · dsimp only [f, g]; simp
        right_inv := fun b ↦ by
          by_cases h : b = a
          · subst h; simp [f, g]
          · have hg : g b = ⟨.inl (M.leafOf ⟨b, h⟩), by
              rw [insertFreeLeafDigraph_outDegree_inl M h1]
              exact isLeaf_iff.mp (M.isLeaf_leafOf ⟨b, h⟩)⟩ := by simp [g, h]
            rw [hg]; exact congrArg Subtype.val (M.leafEquiv_leafOf ⟨b, h⟩) }
    vertex_deg_dichotomy := fun
      | .inl x => by
        rw [insertFreeLeafDigraph_inDegree_inl M h1, insertFreeLeafDigraph_outDegree_inl M h1]
        rcases M.vertex_deg_dichotomy x with rfl | h0 | h12 | h21 <;>
          first | exact .inl rfl | exact .inr (.inl h0) |
            exact .inr (.inr (.inl h12)) | exact .inr (.inr (.inr h21))
      | .inr i => by rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
          [exact .inr (.inr (.inl ⟨hdeg.1, hdeg.2.1⟩));
           exact .inr (.inl ⟨hdeg.2.2.2, hdeg.2.2.1⟩)] }

private lemma insertFreeLeafNet_adj (a : L)
    (M : BinaryPhylogeneticNetwork V_M {b : L // b ≠ a}) {u v : V_M} (huv : M.IsTreeEdge u v) :
    (insertFreeLeafNet a M huv).digraph = insertFreeLeafDigraph M u v := by rfl

private lemma insertFreeLeafNet_leafOf_eq (a : L)
    (M : BinaryPhylogeneticNetwork V_M {b : L // b ≠ a}) {u v : V_M} (huv : M.IsTreeEdge u v) :
    (insertFreeLeafNet a M huv).leafOf a = .inr 1 := by
  rw [leafOf_def]; dsimp only [insertFreeLeafNet]
  change (if h : a = a then (⟨Sum.inr 1, _⟩ : {z // _}) else _).1 = _
  split_ifs with h <;> [rfl; exact (h rfl).elim]

private lemma insertFreeLeafNet_leafOf_ne (a : L)
    (M : BinaryPhylogeneticNetwork V_M {b : L // b ≠ a}) {u v : V_M} (huv : M.IsTreeEdge u v)
    (b : L) (hb : b ≠ a) : (insertFreeLeafNet a M huv).leafOf b = .inl (M.leafOf ⟨b, hb⟩) := by
  rw [leafOf_def]; dsimp only [insertFreeLeafNet]
  change (if h : b = a then (⟨Sum.inr 1, _⟩ : {z // _}) else _).1 = _
  split_ifs with h <;> [exact (hb h).elim; rfl]

private lemma insertFreeLeafNet_isReticNode_inl {a : L}
    (M : BinaryPhylogeneticNetwork V_M {b : L // b ≠ a}) {u v : V_M} (huv : M.IsTreeEdge u v)
    (x : V_M) : (insertFreeLeafNet a M huv).IsReticNode (.inl x) ↔ M.IsReticNode x := by
  have h1 := (isTreeEdge_iff.mp huv).1
  rw [isReticNode_iff, isReticNode_iff, insertFreeLeafNet_adj,
    insertFreeLeafDigraph_inDegree_inl M h1, insertFreeLeafDigraph_outDegree_inl M h1]

private lemma insertFreeLeafNet_not_isReticNode_inr {a : L}
    (M : BinaryPhylogeneticNetwork V_M {b : L // b ≠ a}) {u v : V_M} (huv : M.IsTreeEdge u v)
    (i : Fin 2) : ¬ (insertFreeLeafNet a M huv).IsReticNode (.inr i) := by
  intro hr; rw [isReticNode_iff, insertFreeLeafNet_adj] at hr
  have hdeg := insertFreeLeafDigraph_deg_inr M u v
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
    [rw [hdeg.1] at hr; rw [hdeg.2.2.1] at hr] <;> omega

private lemma insertFreeLeafNet_isTreeChild (a : L)
    (M : BinaryPhylogeneticNetwork V_M {b : L // b ≠ a}) (hTC : M.IsTreeChild)
    {u v : V_M} (huv : M.IsTreeEdge u v) : (insertFreeLeafNet a M huv).IsTreeChild := by
  have h1 := (isTreeEdge_iff.mp huv).1; have hdeg := insertFreeLeafDigraph_deg_inr M u v
  rw [isTreeChild_def] at hTC ⊢; rintro (x | i) hz
  · rw [isLeaf_iff, insertFreeLeafNet_adj, insertFreeLeafDigraph_outDegree_inl M h1] at hz
    obtain ⟨c, hxc, hc_nr⟩ := hTC x (by rwa [isLeaf_iff])
    by_cases hm : x = u ∧ c = v
    · exact ⟨.inr 0, by rw [insertFreeLeafNet_adj]; exact ⟨rfl, hm.1⟩,
        insertFreeLeafNet_not_isReticNode_inr M huv 0⟩
    · exact ⟨.inl c, by rw [insertFreeLeafNet_adj]; exact ⟨hxc, hm⟩,
        fun hr ↦ hc_nr ((insertFreeLeafNet_isReticNode_inl M huv c).mp hr)⟩
  · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact ⟨.inr 1, by rw [insertFreeLeafNet_adj]; exact ⟨rfl, rfl⟩,
        insertFreeLeafNet_not_isReticNode_inr M huv 1⟩
    · exact (hz (isLeaf_iff.mpr hdeg.2.2.2)).elim

private lemma insertFreeLeafNet_reticCount (a : L)
    (M : BinaryPhylogeneticNetwork V_M {b : L // b ≠ a}) {u v : V_M} (huv : M.IsTreeEdge u v) :
    (insertFreeLeafNet a M huv).reticCount = M.reticCount := by
  classical
  rw [reticCount_def, M.reticCount_def, card_filter_classical, card_filter_classical]
  refine (card_bij (fun x _ ↦ Sum.inl x) (fun x hx ↦ mem_filter.mpr
      ⟨mem_univ _, (insertFreeLeafNet_isReticNode_inl M huv x).mpr (mem_filter.mp hx).2⟩)
    (fun _ _ _ _ h ↦ Sum.inl.inj h) ?_).symm
  rintro (x | i) hz <;> rw [mem_filter] at hz
  · exact ⟨x, mem_filter.mpr ⟨mem_univ _, (insertFreeLeafNet_isReticNode_inl M huv x).mp hz.2⟩,
      rfl⟩
  · exact (insertFreeLeafNet_not_isReticNode_inr M huv i hz.2).elim

private lemma insertFreeLeafNet_isFreeLeaf (a : L)
    (M : BinaryPhylogeneticNetwork V_M {b : L // b ≠ a}) {u v : V_M} (huv : M.IsTreeEdge u v) :
    (insertFreeLeafNet a M huv).IsFreeLeaf a := by
  have hnr := (isTreeEdge_iff.mp huv).2; have hdeg := insertFreeLeafDigraph_deg_inr M u v
  rw [isFreeLeaf_iff_parent_isFreeNode]
  refine ⟨.inr 0, by rw [insertFreeLeafNet_leafOf_eq, insertFreeLeafNet_adj]; exact ⟨rfl, rfl⟩,
    isFreeNode_iff.mpr ⟨.inr (isTreeNode_iff.mpr (by
      rw [insertFreeLeafNet_adj]; exact ⟨hdeg.1, hdeg.2.1⟩)), fun c hpc hrc ↦ ?_⟩⟩
  rw [insertFreeLeafNet_adj] at hpc; rcases c with y | i
  · exact hnr ((insertFreeLeafNet_isReticNode_inl M huv v).mp (hpc.2 ▸ hrc))
  · exact insertFreeLeafNet_not_isReticNode_inr M huv i hrc

private lemma insertFreeLeafNet_iso_of_iso {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    (a : L) {M₁ : BinaryPhylogeneticNetwork V₁ {b : L // b ≠ a}}
    {M₂ : BinaryPhylogeneticNetwork V₂ {b : L // b ≠ a}}
    (φ : M₁.Iso M₂) {u₁ v₁ : V₁} (h₁ : M₁.IsTreeEdge u₁ v₁)
    {u₂ v₂ : V₂} (h₂ : M₂.IsTreeEdge u₂ v₂) (hu : φ u₁ = u₂) (hv : φ v₁ = v₂) :
    Nonempty ((insertFreeLeafNet a M₁ h₁).Iso (insertFreeLeafNet a M₂ h₂)) := by
  have hpt : ∀ {a₁ : V₁} {b₂ : V₂}, φ a₁ = b₂ → ∀ {x : V₁}, φ x = b₂ ↔ x = a₁ := fun hab x ↦
    ⟨fun hx ↦ φ.toDigraphIso.injective (by rw [φ.coe_toDigraphIso, φ.coe_toDigraphIso, hx, hab]),
      fun hx ↦ hx ▸ hab⟩
  refine ⟨{
    toDigraphIso :=
      { toEquiv := Equiv.sumCongr φ.toDigraphIso.toEquiv (Equiv.refl (Fin 2))
        map_rel_iff' := fun {x y} ↦ by
          rw [insertFreeLeafNet_adj, insertFreeLeafNet_adj]
          rcases x with x' | i <;> rcases y with y' | j
          · change (M₂.digraph.Adj (φ x') (φ y') ∧ ¬ (φ x' = u₂ ∧ φ y' = v₂)) ↔
              (M₁.digraph.Adj x' y' ∧ ¬ (x' = u₁ ∧ y' = v₁))
            rw [φ.map_adj_iff, hpt hu, hpt hv]
          · change (j = 0 ∧ φ x' = u₂) ↔ (j = 0 ∧ x' = u₁); rw [hpt hu]
          · change (i = 0 ∧ φ y' = v₂) ↔ (i = 0 ∧ y' = v₁); rw [hpt hv]
          · rfl }
    map_leafOf := fun b ↦ by
      by_cases hb : b = a
      · subst hb; rw [insertFreeLeafNet_leafOf_eq, insertFreeLeafNet_leafOf_eq]; rfl
      · rw [insertFreeLeafNet_leafOf_ne a M₁ h₁ b hb, insertFreeLeafNet_leafOf_ne a M₂ h₂ b hb]
        change Sum.inl (φ.toDigraphIso (M₁.leafOf ⟨b, hb⟩)) = Sum.inl (M₂.leafOf ⟨b, hb⟩)
        rw [φ.map_leafOf] }⟩

end InsertFreeLeaf

section FreeLeafBijection
open BinaryPhylogeneticNetwork
variable {L : Type*} [Fintype L] [DecidableEq L]

private lemma card_subtype_ne {α : Type*} [Fintype α] [DecidableEq α] (a : α) :
    Fintype.card {x : α // x ≠ a} = Fintype.card α - 1 := by
  rw [Fintype.card_subtype, show univ.filter (fun x : α ↦ x ≠ a) = univ.erase a by ext; simp,
    card_erase_of_mem (mem_univ a), card_univ]

private lemma insert_delete_iso {V : Type*} [Fintype V] [DecidableEq V]
    (N : BinaryPhylogeneticNetwork V L) (hn : 2 ≤ Fintype.card L) {a : L} (ha : N.IsFreeLeaf a) :
    Nonempty ((insertFreeLeafNet a (deleteFreeLeafNet N hn ha)
      (deleteFreeLeafNet_marked_isTreeEdge N hn ha)).Iso N) := by
  classical
  let w := leafParent N a
  let fwd : {x : DeleteLeafVert N a // ¬ (x.1 = w)} ⊕ Fin 2 → V :=
    fun | .inl x => x.1.1 | .inr i => if i = 0 then w else N.leafOf a
  let bwd : V → {x : DeleteLeafVert N a // ¬ (x.1 = w)} ⊕ Fin 2 := fun x ↦
    if hx1 : x = N.leafOf a then .inr 1 else if hx2 : x = w then .inr 0 else .inl ⟨⟨x, hx1⟩, hx2⟩
  have hno : ∀ v, ¬ N.digraph.Adj (N.leafOf a) v :=
    (outDegree_eq_zero_iff (D := N.digraph)).mp (isLeaf_iff.mp (N.isLeaf_leafOf a))
  have hne : w ≠ N.leafOf a := (leafParent_spec N hn ha).2.2.2.1
  refine ⟨{
    toDigraphIso :=
      { toFun := fwd, invFun := bwd
        left_inv := fun
          | .inl x => by dsimp only [fwd, bwd]; split_ifs <;>
              [exact (x.1.2 ‹_›).elim; exact (x.2 ‹_›).elim; rfl]
          | .inr i => by rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
              simp [fwd, bwd, hne, Fin.zero_ne_one.symm]
        right_inv := fun x ↦ by
          dsimp only [fwd, bwd]; split_ifs with h1 h2 <;> [exact h1.symm; exact h2.symm; rfl]
        map_rel_iff' := fun {x y} ↦ by
          rw [insertFreeLeafNet_adj]; rcases x with x' | i <;> rcases y with y' | j
          · change N.digraph.Adj x'.1.1 y'.1.1 ↔ (deleteFreeLeafNet N hn ha).digraph.Adj x' y' ∧
              ¬ (x' = deleteLeafGrandparentV N hn ha ∧ y' = deleteLeafSiblingV N hn ha)
            rw [deleteFreeLeafNet_adj_iff]
            refine ⟨fun hxy ↦ ⟨.inl hxy, fun ⟨h1, h2⟩ ↦ ?_⟩,
              fun ⟨h, hne'⟩ ↦ h.elim id fun ⟨hxw, hwy⟩ ↦ ?_⟩
            · have hx : x'.1.1 = leafGrandparent N hn ha := congrArg (fun t ↦ t.1.1) h1
              have hy : y'.1.1 = leafSibling N hn ha := congrArg (fun t ↦ t.1.1) h2
              exact (leafSibling_spec N hn ha).2.2.2.2.2 (hx ▸ hy ▸ hxy)
            · exact (hne' ⟨Subtype.ext (Subtype.ext (leafGrandparent_unique hn ha hxw)),
                Subtype.ext (Subtype.ext (leafSibling_unique hn ha hwy y'.1.2))⟩).elim
          · rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
              [exact ⟨fun h ↦ ⟨rfl, Subtype.ext (Subtype.ext (leafGrandparent_unique hn ha h))⟩,
                fun h ↦ h.2 ▸ (leafGrandparent_spec N hn ha).1⟩;
               exact iff_of_false (fun h ↦ x'.2 (leafParent_unique h)) (fun h ↦ by cases h.1)]
          · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
              [exact ⟨fun h ↦ ⟨rfl, Subtype.ext (Subtype.ext (leafSibling_unique hn ha h y'.1.2))⟩,
                fun h ↦ h.2 ▸ (leafSibling_spec N hn ha).1⟩;
               exact iff_of_false (fun h ↦ hno y'.1.1 h) (fun h ↦ by cases h.1)]
          · rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
              rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;>
              [exact iff_of_false (N.acyclic.isLoopless.not_adj_self _) (fun h ↦ by cases h.2);
               exact iff_of_true (leafParent_adj N a) ⟨rfl, rfl⟩;
               exact iff_of_false (fun h ↦ hno w h) (fun h ↦ by cases h.1);
               exact iff_of_false (N.acyclic.isLoopless.not_adj_self _) (fun h ↦ by cases h.1)] }
    map_leafOf := fun b ↦ by
      let M := deleteFreeLeafNet N hn ha; let huv := deleteFreeLeafNet_marked_isTreeEdge N hn ha
      change fwd ((insertFreeLeafNet a M huv).leafOf b) = N.leafOf b
      by_cases hb : b = a
      · subst hb; rw [insertFreeLeafNet_leafOf_eq]; rfl
      · rw [insertFreeLeafNet_leafOf_ne a M huv b hb]; exact deleteFreeLeafNet_leafOf N hn ha _ }⟩

private lemma delete_insert_iso {V_M : Type*} [Fintype V_M] [DecidableEq V_M]
    (a : L) (M : BinaryPhylogeneticNetwork V_M {b : L // b ≠ a})
    {u v : V_M} (huv : M.IsTreeEdge u v) :
    let N := insertFreeLeafNet a M huv
    let hn : 2 ≤ Fintype.card L := by have := M.card_taxa_pos; have := card_subtype_ne a; omega
    let ha : N.IsFreeLeaf a := insertFreeLeafNet_isFreeLeaf a M huv
    ∃ ψ : M.Iso (deleteFreeLeafNet N hn ha),
      ψ u = deleteLeafGrandparentV N hn ha ∧ ψ v = deleteLeafSiblingV N hn ha := by
  intro N hn ha
  have h1 := (isTreeEdge_iff.mp huv).1; have hleaf := insertFreeLeafNet_leafOf_eq a M huv
  have hw : leafParent N a = .inr 0 := (leafParent_unique (N := N) (a := a)
    (by rw [hleaf, insertFreeLeafNet_adj]; exact ⟨rfl, rfl⟩)).symm
  have hp : leafGrandparent N hn ha = .inl u := (leafGrandparent_unique (N := N) hn ha
    (by rw [hw, insertFreeLeafNet_adj]; exact ⟨rfl, rfl⟩)).symm
  have hc : leafSibling N hn ha = .inl v := (leafSibling_unique (N := N) hn ha
    (by rw [hw, insertFreeLeafNet_adj]; exact ⟨rfl, rfl⟩) (by rw [hleaf]; simp)).symm
  let ψ : M.Iso (deleteFreeLeafNet N hn ha) :=
    { toDigraphIso :=
        { toFun := fun x ↦ ⟨⟨.inl x, by rw [hleaf]; simp⟩, by rw [hw]; simp⟩
          invFun := fun z ↦ match h : z.1.1 with
            | .inl x => x | .inr i => False.elim (if hi : i = 0 then z.2 (h.trans (hi ▸ hw.symm))
                else z.1.2 (h.trans ((by omega : i = 1) ▸ hleaf.symm)))
          left_inv := fun _ ↦ by simp
          right_inv := fun ⟨⟨z', h1'⟩, h2'⟩ ↦ Subtype.ext (Subtype.ext (by
            rcases z' with x | i <;> [simp; (rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;>
              [exact (h2' hw.symm).elim; exact (h1' hleaf.symm).elim])]))
          map_rel_iff' := fun {x y} ↦ by
            rw [deleteFreeLeafNet_adj_iff]
            change (N.digraph.Adj (.inl x) (.inl y) ∨ (N.digraph.Adj (.inl x) (leafParent N a) ∧
                N.digraph.Adj (leafParent N a) (.inl y))) ↔ M.digraph.Adj x y
            rw [hw, insertFreeLeafNet_adj]; simp only [insertFreeLeafDigraph, true_and]
            exact ⟨fun h ↦ h.elim (fun h' ↦ h'.1) (fun ⟨hx, hy⟩ ↦ hx ▸ hy ▸ h1),
              fun hxy ↦ if h : x = u ∧ y = v then .inr h else .inl ⟨hxy, h⟩⟩ }
      map_leafOf := fun b ↦ Subtype.ext (Subtype.ext (by
        change Sum.inl (M.leafOf b) = ((deleteFreeLeafNet N hn ha).leafOf b).1.1
        rw [deleteFreeLeafNet_leafOf]; exact (insertFreeLeafNet_leafOf_ne a M huv b.1 b.2).symm)) }
  exact ⟨ψ, by rw [← ψ.coe_toDigraphIso]; exact Subtype.ext (Subtype.ext hp.symm),
    by rw [← ψ.coe_toDigraphIso]; exact Subtype.ext (Subtype.ext hc.symm)⟩

private noncomputable def deleteFreeLeafAux (hn : 2 ≤ Fintype.card L) (a : L) {k : ℕ}
    (N : TreeChildNetworkRep L k) (hN : N.1.IsFreeLeaf a) : MarkedTreeEdgeTC {b : L // b ≠ a} k :=
  toMarkedTreeEdgeTC (deleteFreeLeafNet N.1 hn hN) (deleteFreeLeafNet_isTreeChild N.1 N.2.1 hn hN)
    ((deleteFreeLeafNet_reticCount N.1 hn hN).trans N.2.2)
    (deleteFreeLeafNet_marked_isTreeEdge N.1 hn hN)

private noncomputable def deleteFreeLeafTC (hn : 2 ≤ Fintype.card L) (a : L) (k : ℕ)
    (q : {q : TCNetwork L k // tcIsFreeLeaf q a}) : MarkedTreeEdgeTC {b : L // b ≠ a} k :=
  deleteFreeLeafAux hn a (Quotient.out q.1)
    (by rw [← tcIsFreeLeaf_mk (Quotient.out q.1) a, Quotient.out_eq q.1]; exact q.2)

private lemma deleteFreeLeafTC_mk (hn : 2 ≤ Fintype.card L) (a : L) (k : ℕ)
    (N : TreeChildNetworkRep L k) (hN : N.1.IsFreeLeaf a) (hq : tcIsFreeLeaf ⟦N⟧ a) :
    deleteFreeLeafTC hn a k ⟨⟦N⟧, hq⟩ = deleteFreeLeafAux hn a N hN := by
  dsimp only [deleteFreeLeafTC]
  obtain ⟨φ⟩ := Quotient.exact (Quotient.out_eq (⟦N⟧ : TCNetwork L k))
  rw [deleteFreeLeafAux, deleteFreeLeafAux, toMarkedTreeEdgeTC_eq_iff]
  exact deleteFreeLeafNet_iso_of_iso φ hn _ hN

private noncomputable def insertFreeLeafTCVal (a : L) (k : ℕ)
    (x : MarkedTreeEdgeTC {b : L // b ≠ a} k) : TCNetwork L k :=
  Quotient.liftOn x (fun m ↦ toTCNetwork (insertFreeLeafNet a m.1.1 m.2.2)
      (insertFreeLeafNet_isTreeChild a m.1.1 m.1.2.1 m.2.2)
      ((insertFreeLeafNet_reticCount a m.1.1 m.2.2).trans m.1.2.2))
    (fun m₁ m₂ ⟨φ, h1, h2⟩ ↦ (toTCNetwork_eq_iff _ _ _ _).mpr
      (insertFreeLeafNet_iso_of_iso a φ m₁.2.2 m₂.2.2 h1 h2))

private lemma insertFreeLeafTCVal_isFreeLeaf (a : L) (k : ℕ)
    (x : MarkedTreeEdgeTC {b : L // b ≠ a} k) : tcIsFreeLeaf (insertFreeLeafTCVal a k x) a :=
  Quotient.inductionOn x fun m ↦ by
    dsimp only [insertFreeLeafTCVal]; rw [Quotient.liftOn_mk, tcIsFreeLeaf_toTCNetwork]
    exact insertFreeLeafNet_isFreeLeaf a m.1.1 m.2.2

/-- Bijection between `TC(L, k)` networks with free leaf `a` and marked-tree-edge networks on
`{b : L // b ≠ a}` for `2 ≤ Fintype.card L`. -/
noncomputable def freeLeafEquivMarkedTreeEdge (hn : 2 ≤ Fintype.card L) (a : L) (k : ℕ) :
    {q : TCNetwork L k // tcIsFreeLeaf q a} ≃ MarkedTreeEdgeTC {b : L // b ≠ a} k where
  toFun := deleteFreeLeafTC hn a k
  invFun x := ⟨insertFreeLeafTCVal a k x, insertFreeLeafTCVal_isFreeLeaf a k x⟩
  left_inv q := Subtype.ext (by
    rcases q with ⟨q, hq⟩; obtain ⟨N, rfl⟩ := Quotient.exists_rep q
    have hN : N.1.IsFreeLeaf a := (tcIsFreeLeaf_mk N a).mp hq
    dsimp only [insertFreeLeafTCVal]
    rw [deleteFreeLeafTC_mk hn a k N hN hq, deleteFreeLeafAux, toMarkedTreeEdgeTC,
      Quotient.liftOn_mk, ← toTCNetwork_self N, toTCNetwork_eq_iff]
    let φ := stdIso (deleteFreeLeafNet N.1 hn hN)
      ((deleteFreeLeafNet_reticCount N.1 hn hN).trans N.2.2)
    obtain ⟨ψ₁⟩ := insert_delete_iso N.1 hn hN; obtain ⟨ψ₂⟩ := insertFreeLeafNet_iso_of_iso a φ
      (deleteFreeLeafNet_marked_isTreeEdge N.1 hn hN) _ rfl rfl
    exact ⟨isoTrans (isoSymm ψ₂) ψ₁⟩)
  right_inv x := by
    obtain ⟨⟨M, e⟩, rfl⟩ := Quotient.exists_rep x
    dsimp only [insertFreeLeafTCVal, Quotient.liftOn_mk]
    let N_ins := insertFreeLeafNet a M.1 e.2
    have hTC := insertFreeLeafNet_isTreeChild a M.1 M.2.1 e.2
    have hk := (insertFreeLeafNet_reticCount a M.1 e.2).trans M.2.2
    let N_out := Quotient.out (toTCNetwork N_ins hTC hk)
    obtain ⟨φ⟩ := (toTCNetwork_eq_iff N_out.2.1 N_out.2.2 hTC hk).mp
      (toTCNetwork_self N_out ▸ Quotient.out_eq _)
    obtain ⟨ψ₁, hp1, hc1⟩ := deleteFreeLeafNet_iso_of_iso φ hn _
      (insertFreeLeafNet_isFreeLeaf a M.1 e.2)
    obtain ⟨ψ₂, hp2, hc2⟩ := delete_insert_iso a M.1 e.2
    have h_eq : deleteFreeLeafTC hn a k ⟨toTCNetwork N_ins hTC hk,
        insertFreeLeafTCVal_isFreeLeaf a k ⟦⟨M, e⟩⟧⟩ = toMarkedTreeEdgeTC M.1 M.2.1 M.2.2 e.2 := by
      change deleteFreeLeafAux hn a N_out _ = _; rw [deleteFreeLeafAux, toMarkedTreeEdgeTC_eq_iff]
      exact ⟨isoTrans ψ₁ (isoSymm ψ₂), by rw [isoTrans_apply, hp1, ← hp2, isoSymm_apply_apply],
        by rw [isoTrans_apply, hc1, ← hc2, isoSymm_apply_apply]⟩
    refine h_eq.trans ?_; rw [toMarkedTreeEdgeTC, markedTreeEdgeTC_eq_iff]
    let χ := stdIso M.1 M.2.2
    exact ⟨isoSymm χ, isoSymm_apply_apply χ _, isoSymm_apply_apply χ _⟩

end FreeLeafBijection

section Lemma12

/-- Lemma `lem12` (`eqn55`): for `2 ≤ n` and `k < n`,
`Γ(n, k) = n * (2 * n + k - 3) * a_{n - 1, k}`. -/
theorem countGamma_eq {n k : ℕ} (hn : 2 ≤ n) (_hk : k < n) :
    countGamma n k = n * (2 * n + k - 3) * tcCount (n - 1) k := by
  rw [countGamma_eq_sum_card_free]
  have hn' : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  rw [sum_congr rfl fun a _ ↦ by
    rw [Fintype.card_congr (freeLeafEquivMarkedTreeEdge hn' a k), card_markedTreeEdgeTC,
      card_subtype_ne a, Fintype.card_fin, show 2 * (n - 1) + k - 1 = 2 * n + k - 3 by omega],
    sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_assoc]

end Lemma12

/-! ### 4. Equivalence with the Pons–Batle Identity (Theorem `thm:52`, `eqn66`) -/

section Theorem52

/-- Integer/natural form of the Pons–Batle identity at `(n, k)`. -/
def PonsBatleIdentity (n k : ℕ) : Prop :=
  (n - k) * tcCount n k =
    (if k = 0 then 0 else (n - k) * (n - k + 1) * tcCount n (k - 1)) +
      n * (2 * n + k - 3) * tcCount (n - 1) k

/-- Definitional unfolding of `PonsBatleIdentity`. -/
lemma ponsBatleIdentity_def (n k : ℕ) : PonsBatleIdentity n k =
    ((n - k) * tcCount n k = (if k = 0 then 0 else (n - k) * (n - k + 1) * tcCount n (k - 1)) +
      n * (2 * n + k - 3) * tcCount (n - 1) k) := by rfl

/-- Rational form of the Pons–Batle identity at `(n, k)`. -/
def PonsBatleIdentityRat (n k : ℕ) : Prop :=
  (tcCount n k : ℚ) =
    (if k = 0 then 0 else ((n - k + 1 : ℚ) * tcCount n (k - 1))) +
      (n * (2 * n + k - 3) : ℚ) / (n - k : ℚ) * tcCount (n - 1) k

/-- Definitional unfolding of `PonsBatleIdentityRat`. -/
lemma ponsBatleIdentityRat_def (n k : ℕ) : PonsBatleIdentityRat n k = ((tcCount n k : ℚ) =
    (if k = 0 then 0 else ((n - k + 1 : ℚ) * tcCount n (k - 1))) +
      (n * (2 * n + k - 3) : ℚ) / (n - k : ℚ) * tcCount (n - 1) k) := by rfl

/-- Target recurrence identity (`eqn66`) for `H(n, k)`. -/
def CountHIdentity (n k : ℕ) : Prop :=
  countH n k = k * tcCount n k + (n - k) * (n - k + 1) * (if k = 0 then 0 else tcCount n (k - 1))

/-- Definitional unfolding of `CountHIdentity`. -/
lemma countHIdentity_def (n k : ℕ) : CountHIdentity n k = (countH n k =
    k * tcCount n k + (n - k) * (n - k + 1) * (if k = 0 then 0 else tcCount n (k - 1))) := by rfl

theorem ponsBatleIdentity_iff_rat {n k : ℕ} (hk : k < n) :
    PonsBatleIdentity n k ↔ PonsBatleIdentityRat n k := by
  rw [ponsBatleIdentity_def, ponsBatleIdentityRat_def]
  have hne : (n : ℚ) - (k : ℚ) ≠ 0 :=
    fun h ↦ by have : n = k := Nat.cast_injective (sub_eq_zero.mp h); omega
  by_cases hn1 : n = 1
  · subst hn1; obtain rfl : k = 0 := (by omega); simp [tcCount_eq_zero_zero, Nat.cast_eq_zero]
  · have h1 : ((n - k : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := Nat.cast_sub hk.le
    have h2 : ((2 * n + k - 3 : ℕ) : ℚ) = 2 * (n : ℚ) + (k : ℚ) - 3 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have h3 : (((if k = 0 then 0 else (n - k) * (n - k + 1) * tcCount n (k - 1)) : ℕ) : ℚ) =
        if k = 0 then 0 else ((n : ℚ) - (k : ℚ)) * ((n : ℚ) - (k : ℚ) + 1) *
          (tcCount n (k - 1) : ℚ) := by
      split_ifs <;> simp [Nat.cast_add, Nat.cast_mul, h1]
    refine ⟨fun h ↦ mul_left_cancel₀ hne ?_, fun h ↦ Nat.cast_injective (R := ℚ) (by
        have h' := congrArg (fun x : ℚ ↦ ((n : ℚ) - (k : ℚ)) * x) h
        rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, h1, h2, h3, h']
        (split_ifs <;> field_simp); ring)⟩
    have h' := congrArg (Nat.cast (R := ℚ)) h
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, h1, h2, h3] at h'
    rw [h']; (split_ifs <;> field_simp); ring

/-- Theorem `thm:52` (`eqn66`): for `2 ≤ n` and `k < n`, the Pons–Batle identity holds at
`(n, k)` if and only if `CountHIdentity n k` holds. -/
theorem ponsBatleIdentity_iff_countHIdentity_of_le {n k : ℕ} (hn : 2 ≤ n) (hk : k < n) :
    PonsBatleIdentity n k ↔ CountHIdentity n k := by
  rw [ponsBatleIdentity_def, countHIdentity_def]
  have heq44 := countH_add_countGamma n k; rw [countGamma_eq hn hk] at heq44
  have hsplit : n * tcCount n k = k * tcCount n k + (n - k) * tcCount n k :=
    (congrArg (· * _) (Nat.add_sub_of_le hk.le).symm).trans (add_mul k (n - k) _)
  have hdist : (if k = 0 then 0 else (n - k) * (n - k + 1) * tcCount n (k - 1)) =
      (n - k) * (n - k + 1) * (if k = 0 then 0 else tcCount n (k - 1)) := by split_ifs <;> simp
  rw [hsplit] at heq44; rw [hdist]; omega

theorem countHIdentity_one_zero : CountHIdentity 1 0 := by
  rw [countHIdentity_def, countH_one_zero]; simp

/-- Global Theorem `thm:52`: the Pons–Batle identity for all `n ≥ 2` and `k < n` is equivalent
to `CountHIdentity` (`eqn66`) for all `n ≥ 1` and `k < n`. -/
theorem forall_ponsBatleIdentity_iff_forall_countHIdentity :
    (∀ n k : ℕ, 2 ≤ n → k < n → PonsBatleIdentity n k) ↔
      (∀ n k : ℕ, 1 ≤ n → k < n → CountHIdentity n k) := by
  refine ⟨fun h n k hn hk ↦ ?_, fun h n k hn hk ↦
    (ponsBatleIdentity_iff_countHIdentity_of_le hn hk).mpr (h n k (by omega) hk)⟩
  by_cases hn1 : n = 1
  · subst hn1; obtain rfl : k = 0 := (by omega); exact countHIdentity_one_zero
  · exact (ponsBatleIdentity_iff_countHIdentity_of_le (by omega) hk).mp (h n k (by omega) hk)

end Theorem52

end Papers.arxiv_2609_04979
