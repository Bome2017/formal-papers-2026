module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shagnik Das, Bruce Reed, Jozef Skokan, "On
   Balance, To What Degree is Burr's Conjecture True?", arXiv:2606.11410,
   https://arxiv.org/abs/2606.11410. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Caterpillar.Basic
public import PaperLib.Combinatorics.SimpleGraph.TreeSplitting
public import Papers.arxiv_2606_11410.Defs

import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fin.Tuple.Sort

/-!
# Common Tree-Embedding Machinery for Unbalanced Trees

Section 3.1 common machinery for Shagnik Das, Bruce Reed, and Jozef Skokan,
*On Balance, To What Degree is Burr's Conjecture True?* (`arXiv:2606.11410`).

## Main declarations

- **Centroid root & components**: `centroidRoot`, `centroidRoot_spec`,
  `exists_centroid_component_le_half`, `IsUnbalancedTree.exists_centroid_component_le_half`.
- **Leaves in the larger part**: `treeLeavesInPart₂`, `treeLeavesInPart₂Finset`,
  `IsLeaf.neighbor`, `leafParent`, `exists_isChild_of_mem_sdiff_treeLeavesInPart₂`,
  `card_sdiff_treeLeavesInPart₂_le`, `le_ncard_treeLeavesInPart₂`,
  `ncard_compl_treeLeavesInPart₂_le`.
- **Hall's theorem & leaf extension**: `hall_distinct_representatives`,
  `exists_extend_tree_copy_of_hall`, `exists_extend_tree_copy_of_degree_le`.
- **High-degree observations**: `card_high_degree_half_lt_of_not_copy`,
  `card_high_degree_lt_of_not_copy`, `exists_delete_high_degree_bounds`.
- **Centers & non-center properties**: `IsTreeCenter`, `IsTreeCenter.mem_part₁`,
  `ncard_isTreeCenter_le_three`, `exists_antitone_part₁_equiv`, `noncenter_leaf_pair_sum_gt`,
  `noncenter_leaf_pair_complement_lt`, `noncenter_component_partition`.
- **Greedy subtree extension helpers**: `IsTree.exists_unique_adj_of_insert_isTree`,
  `IsTree.exists_subtree_growth_chain`, `Copy.exists_extend_insert`,
  `IsTree.isTree_induce_insert_subset_neighborSet`,
  `IsTree.isTree_induce_insert_biUnion_bridgeReachSet`, `exists_extend_forest_copy_greedy`,
  `exists_extend_tree_copy_bipartite_greedy`, `exists_extend_tree_copy_minDegree_greedy`,
  `IsTree.children_inter_treeLeavesInPart₂_eq`.

## Source correspondence

- Section 3.1 (`lines 261–265`): `centroidRoot`, `exists_centroid_component_le_half`,
  `IsUnbalancedTree.exists_centroid_component_le_half`.
- Section 3.1 (`line 267`): `treeLeavesInPart₂`, `treeLeavesInPart₂Finset`,
  `exists_isChild_of_mem_sdiff_treeLeavesInPart₂`, `card_sdiff_treeLeavesInPart₂_le`,
  `le_ncard_treeLeavesInPart₂`, `ncard_compl_treeLeavesInPart₂_le`.
- Section 3.1 (`Theorem` Hall's Theorem, `Corollary \ref{cor:Hall}`, `lines 271–284`):
  `hall_distinct_representatives`, `exists_extend_tree_copy_of_hall`,
  `exists_extend_tree_copy_of_degree_le`.
- Section 3.1 (`Observation 1`, `Observation 2`, `lines 286–299`):
  `card_high_degree_lt_of_not_copy`, `exists_delete_high_degree_bounds`.
- Section 3.1 (`lines 301–312`): `IsTreeCenter`, `noncenter_leaf_pair_sum_gt`,
  `noncenter_component_partition`.

## Formalization Notes

In `RamseyUnbalancedTrees.tex`:
- On `line 310`, the first inequality `\sum_{j : s_j \in S} \ell_j > \tfrac{1}{2}(|L_2| - \ell_1)`
  can hold with equality when `t₁` is odd and all `s_i` have equal leaf count (e.g., `t₁ = 5`,
  `t₂ = 2504`, `ℓ_i = 500`, `S = {1, 3}`). The non-strict inequality `≥` holds unconditionally,
  and the strict conclusion `> t₂ / 3` holds as stated.
-/

@[expose] public section

open scoped Finset

namespace Papers.arxiv_2606_11410
open SimpleGraph

/-! ### 1. Centroid Root and Component Bounds -/

section Centroid

variable {W : Type*} {T : SimpleGraph W}

/-- Canonical Jordan centroid root of a finite tree `T`: every attached bridge component has
cardinality at most `Fintype.card W / 2`. -/
noncomputable def centroidRoot [Fintype W] (hT : T.IsTree) : W :=
  Classical.choose hT.exists_centroid

/-- Every component of `T - centroidRoot hT` has cardinality at most `Fintype.card W / 2`. -/
theorem centroidRoot_spec [Fintype W] (hT : T.IsTree) {y : W} (hy : T.Adj (centroidRoot hT) y) :
    (T.bridgeReachSet y (centroidRoot hT)).ncard ≤ Fintype.card W / 2 :=
  Classical.choose_spec hT.exists_centroid y hy

/-- Existence of a centroid root `s` such that every bridge branch `T.bridgeReachSet y s`
(`T.Adj s y`) has cardinality at most `Fintype.card W / 2`. -/
theorem exists_centroid_component_le_half [Fintype W] (hT : T.IsTree) :
    ∃ s : W, ∀ y : W, T.Adj s y → (T.bridgeReachSet y s).ncard ≤ Fintype.card W / 2 :=
  ⟨centroidRoot hT, fun _ hy ↦ centroidRoot_spec hT hy⟩

/-- Every finite `(t₁, t₂)`-tree has a centroid root `s` whose bridge components all have size
at most `(t₁ + t₂) / 2`. -/
theorem IsUnbalancedTree.exists_centroid_component_le_half [Finite W] {t₁ t₂ : ℕ}
    (hT : IsUnbalancedTree T t₁ t₂) :
    ∃ s : W, ∀ y : W, T.Adj s y → (T.bridgeReachSet y s).ncard ≤ (t₁ + t₂) / 2 := by
  have := Fintype.ofFinite W
  simpa [hT.fintypeCard_eq] using
    Papers.arxiv_2606_11410.exists_centroid_component_le_half hT.isTree

/-- A centroid of a tree on at least `3` vertices is not a leaf. -/
theorem not_isLeaf_of_centroid [Fintype W] (hT : T.IsTree) (hcard : 3 ≤ Fintype.card W)
    {s : W} (hs : ∀ y : W, T.Adj s y → (T.bridgeReachSet y s).ncard ≤ Fintype.card W / 2) :
    ¬ T.IsLeaf s := by
  intro ⟨y, hsy, huniq⟩
  have hsub : {s}ᶜ ⊆ T.bridgeReachSet y s := fun v hv ↦ by
    have hvu : v ∈ ({s}ᶜ : Set W) := hv
    rw [← hT.biUnion_bridgeReachSet_neighborSet s] at hvu
    simp only [Set.mem_iUnion, mem_neighborSet] at hvu
    obtain ⟨z, hsz, hvz⟩ := hvu; exact huniq z hsz ▸ hvz
  have hle1 := Set.ncard_le_ncard hsub (Set.toFinite _)
  have hcompl : ({s}ᶜ : Set W).ncard = Fintype.card W - 1 := by
    rw [Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card]
  have hle2 := hs y hsy; omega

end Centroid

/-! ### 2. Leaves in the Second Part (`L₂`) -/

section LeavesInPartTwo

variable {W : Type*} {T : SimpleGraph W}

/-- The set of leaves of `T` lying in the bipartition class `I₂`. -/
def treeLeavesInPart₂ (T : SimpleGraph W) (I₂ : Set W) : Set W := T.leafSet ∩ I₂

/-- Definitional expansion of `treeLeavesInPart₂`. -/
theorem treeLeavesInPart₂_def (T : SimpleGraph W) (I₂ : Set W) :
    treeLeavesInPart₂ T I₂ = T.leafSet ∩ I₂ := rfl

/-- Membership characterization for `treeLeavesInPart₂`. -/
@[simp, grind =] theorem mem_treeLeavesInPart₂_iff {I₂ : Set W} {v : W} :
    v ∈ treeLeavesInPart₂ T I₂ ↔ T.IsLeaf v ∧ v ∈ I₂ := Iff.rfl

/-- Every vertex of `treeLeavesInPart₂ T I₂` is a leaf of `T`. -/
theorem treeLeavesInPart₂_subset_leafSet (T : SimpleGraph W) (I₂ : Set W) :
    treeLeavesInPart₂ T I₂ ⊆ T.leafSet := Set.inter_subset_left

private lemma treeLeavesInPart₂_subset_part₂ (T : SimpleGraph W) (I₂ : Set W) :
    treeLeavesInPart₂ T I₂ ⊆ I₂ := Set.inter_subset_right

/-- Finite-set version of `treeLeavesInPart₂`. -/
noncomputable def treeLeavesInPart₂Finset [Fintype W] (T : SimpleGraph W) (I₂ : Set W) :
    Finset W := by classical exact (treeLeavesInPart₂ T I₂).toFinset

@[simp] theorem coe_treeLeavesInPart₂Finset [Fintype W] (T : SimpleGraph W) (I₂ : Set W) :
    (treeLeavesInPart₂Finset T I₂ : Set W) = treeLeavesInPart₂ T I₂ := by
  classical simp [treeLeavesInPart₂Finset]

@[simp, grind =] theorem mem_treeLeavesInPart₂Finset [Fintype W] {I₂ : Set W} {v : W} :
    v ∈ treeLeavesInPart₂Finset T I₂ ↔ T.IsLeaf v ∧ v ∈ I₂ := by
  classical simp [treeLeavesInPart₂Finset]

/-- The cardinality of `treeLeavesInPart₂Finset T I₂` equals `(treeLeavesInPart₂ T I₂).ncard`. -/
theorem card_treeLeavesInPart₂Finset [Fintype W] (T : SimpleGraph W) (I₂ : Set W) :
    (treeLeavesInPart₂Finset T I₂).card = (treeLeavesInPart₂ T I₂).ncard := by
  classical simp [treeLeavesInPart₂Finset, Set.ncard_eq_toFinset_card']

/-- The unique neighbor of a leaf vertex `v`. -/
noncomputable def IsLeaf.neighbor {v : W} (hv : T.IsLeaf v) : W := Classical.choose hv

/-- `IsLeaf.neighbor hv` is adjacent to `v`. -/
theorem IsLeaf.adj_neighbor {v : W} (hv : T.IsLeaf v) : T.Adj v (IsLeaf.neighbor hv) :=
  (Classical.choose_spec hv).1

/-- A vertex `w` is `IsLeaf.neighbor hv` iff `T.Adj v w`. -/
theorem IsLeaf.neighbor_eq_iff {v w : W} (hv : T.IsLeaf v) :
    w = IsLeaf.neighbor hv ↔ T.Adj v w :=
  ⟨fun h ↦ h ▸ IsLeaf.adj_neighbor hv, fun h ↦ (Classical.choose_spec hv).2 w h⟩

/-- The unique neighbor of a leaf in `I₂` belongs to `I₁`. -/
theorem IsLeaf.neighbor_mem_part₁ {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂)
    {v : W} (hv : T.IsLeaf v) (hv₂ : v ∈ I₂) : IsLeaf.neighbor hv ∈ I₁ :=
  hBip.symm.mem_of_mem_adj hv₂ (IsLeaf.adj_neighbor hv)

/-- Relative to any root `r ≠ v`, the unique neighbor of a leaf `v` equals `hT.treeParent r v`. -/
theorem IsLeaf.neighbor_eq_treeParent (hT : T.IsTree) {r v : W} (hv : T.IsLeaf v) (hvr : v ≠ r) :
    IsLeaf.neighbor hv = hT.treeParent r v :=
  ((IsLeaf.neighbor_eq_iff hv).mpr (hT.adj_treeParent hvr).symm).symm

/-- Totalized unique neighbor for a leaf vertex (defaults to `v` on non-leaves). -/
noncomputable def leafParent (T : SimpleGraph W) (v : W) : W := by
  classical exact if h : T.IsLeaf v then IsLeaf.neighbor h else v

/-- Definitional expansion of `leafParent`. -/
theorem leafParent_def (T : SimpleGraph W) (v : W) :
    leafParent T v = @dite _ (T.IsLeaf v) (Classical.propDecidable _)
      (fun h ↦ IsLeaf.neighbor h) (fun _ ↦ v) := by classical rfl

private lemma leafParent_eq_neighbor {v : W} (hv : T.IsLeaf v) :
    leafParent T v = IsLeaf.neighbor hv := by classical rw [leafParent_def]; split_ifs; rfl

/-- On any leaf `v`, `leafParent T v` is adjacent to `v`. -/
theorem adj_leafParent_of_isLeaf {v : W} (hv : T.IsLeaf v) : T.Adj v (leafParent T v) := by
  rw [leafParent_eq_neighbor hv]; exact IsLeaf.adj_neighbor hv

/-- On any leaf `v`, `T.Adj v w` holds iff `w = leafParent T v`. -/
theorem adj_iff_eq_leafParent_of_isLeaf {v w : W} (hv : T.IsLeaf v) :
    T.Adj v w ↔ w = leafParent T v := by
  rw [leafParent_eq_neighbor hv]; exact (IsLeaf.neighbor_eq_iff hv).symm

/-- For any leaf `v ∈ I₂`, `leafParent T v ∈ I₁`. -/
theorem leafParent_mem_part₁ {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂)
    {v : W} (hv : T.IsLeaf v) (hv₂ : v ∈ I₂) : leafParent T v ∈ I₁ :=
  hBip.symm.mem_of_mem_adj hv₂ (adj_leafParent_of_isLeaf hv)

/-- On any non-root leaf `v ≠ r`, `leafParent T v` equals `hT.treeParent r v`. -/
theorem leafParent_eq_treeParent (hT : T.IsTree) {r v : W} (hv : T.IsLeaf v) (hvr : v ≠ r) :
    leafParent T v = hT.treeParent r v := by
  rw [leafParent_eq_neighbor hv]; exact IsLeaf.neighbor_eq_treeParent hT hv hvr

/-- For any non-leaf root `r`, the `L₂`-children of `x` equal the `L₂`-neighbors of `x`. -/
theorem IsTree.children_inter_treeLeavesInPart₂_eq (hT : T.IsTree) {r : W}
    (hr : ¬ T.IsLeaf r) (I₂ : Set W) (x : W) :
    hT.children r x ∩ treeLeavesInPart₂ T I₂ = T.neighborSet x ∩ treeLeavesInPart₂ T I₂ := by
  ext ℓ; simp only [Set.mem_inter_iff, IsTree.mem_children_iff, mem_neighborSet,
    mem_treeLeavesInPart₂_iff]
  refine ⟨fun ⟨hc, hL⟩ ↦ ⟨hc.1, hL⟩, fun ⟨hxℓ, hℓL, hℓ₂⟩ ↦ ⟨?_, hℓL, hℓ₂⟩⟩
  have hne : ℓ ≠ r := fun heq ↦ hr (heq ▸ hℓL)
  exact (hℓL.eq_of_adj hxℓ.symm (hT.adj_treeParent hne).symm) ▸
    ((hT.treeParent_eq_iff hne).mp rfl)

/-- In a tree on at least `2` vertices, every vertex in `I₂ \ L₂` has a child in `I₁`. -/
theorem exists_isChild_of_mem_sdiff_treeLeavesInPart₂ [Nontrivial W] (hT : T.IsTree)
    {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂) (s : W)
    {v : W} (hv : v ∈ I₂ \ treeLeavesInPart₂ T I₂) : ∃ c ∈ I₁, hT.IsChild s v c := by
  have hv₂ : v ∈ I₂ := hv.1
  have hnl : T.IsNonLeaf v := (isNonLeaf_iff_not_isLeaf hT.connected).mpr fun hl ↦ hv.2 ⟨hl, hv₂⟩
  by_cases hvs : v = s
  · subst hvs; obtain ⟨c, hvc, _⟩ := hnl
    exact ⟨c, hBip.symm.mem_of_mem_adj hv₂ hvc, hvc, hT.isAncestor_root v c⟩
  · obtain ⟨c, hvc, hne⟩ := hnl.exists_ne (hT.treeParent s v)
    rcases (hT.adj_iff_isChild_or_isChild (o := s)).mp hvc with hc | hp
    · exact ⟨c, hBip.symm.mem_of_mem_adj hv₂ hvc, hc⟩
    · exact absurd ((hT.treeParent_eq_iff hvs).mpr hp).symm hne

private lemma sum_degree_part_eq_card_edgeFinset [Fintype W] [DecidableRel T.Adj]
    {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂) :
    ∑ v ∈ (Set.toFinite I₂).toFinset, T.degree v = T.edgeFinset.card := by
  classical
  let F := (Set.toFinite I₂).toFinset
  have hdisj : Set.PairwiseDisjoint (F : Set W) (fun v ↦ T.incidenceFinset v) := by
    intro u hu v hv huv; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro e heu hev; rw [mem_incidenceFinset] at heu hev
    induction e using Sym2.inductionOn with | hf a b =>
    have ha₂ : a ∈ I₂ → b ∈ I₂ → False := fun ha hb ↦
      Set.disjoint_left.mp hBip.disjoint (hBip.symm.mem_of_mem_adj ha ((T.mem_edgeSet).mp heu.1)) hb
    rcases Sym2.mem_iff.mp heu.2 with rfl | rfl <;> rcases Sym2.mem_iff.mp hev.2 with rfl | rfl
    · exact huv rfl
    · exact ha₂ ((Set.Finite.mem_toFinset _).mp hu) ((Set.Finite.mem_toFinset _).mp hv)
    · exact ha₂ ((Set.Finite.mem_toFinset _).mp hv) ((Set.Finite.mem_toFinset _).mp hu)
    · exact huv rfl
  have hunion : F.biUnion (fun v ↦ T.incidenceFinset v) = T.edgeFinset := by
    ext e
    simp only [Finset.mem_biUnion, Set.Finite.mem_toFinset, mem_incidenceFinset, mem_edgeFinset, F]
    refine ⟨fun ⟨_, _, he, _⟩ ↦ he, fun he ↦ ?_⟩
    induction e using Sym2.inductionOn with | hf a b =>
    rcases hBip.mem_of_adj ((T.mem_edgeSet).mp he) with ⟨_, hb⟩ | ⟨ha, _⟩
    · exact ⟨b, hb, he, Sym2.mem_iff.mpr (Or.inr rfl)⟩
    · exact ⟨a, ha, he, Sym2.mem_iff.mpr (Or.inl rfl)⟩
  rw [← hunion, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun v _ ↦ (T.card_incidenceFinset_eq_degree v).symm

/-- In a finite tree with covering bipartition `(I₁, I₂)` where `1 ≤ t₁` and `1 ≤ t₂`, every
vertex of `I₂ \ L₂` has degree at least `2`, giving `(I₂ \ L₂).ncard ≤ t₁ - 1`. -/
theorem card_sdiff_treeLeavesInPart₂_le [Finite W] {t₁ t₂ : ℕ} (hT : T.IsTree)
    {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂) (hcov : I₁ ∪ I₂ = Set.univ)
    (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    (I₂ \ treeLeavesInPart₂ T I₂).ncard ≤ t₁ - 1 := by
  classical
  have := Fintype.ofFinite W
  have hWcard : Fintype.card W = t₁ + t₂ := by
    rw [← Nat.card_eq_fintype_card, ← Set.ncard_univ, ← hcov,
      Set.ncard_union_eq hBip.disjoint (Set.toFinite _) (Set.toFinite _), hc₁, hc₂]
  have hnt : Nontrivial W := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hedge : T.edgeFinset.card = t₁ + t₂ - 1 := by have := hT.card_edgeFinset; omega
  let F₂ := (Set.toFinite I₂).toFinset; let FL := treeLeavesInPart₂Finset T I₂
  let FS := (Set.toFinite (I₂ \ treeLeavesInPart₂ T I₂)).toFinset
  have hpart : F₂ = FS ∪ FL := by ext v; simp [F₂, FS, FL, treeLeavesInPart₂Finset]; tauto
  have hdisj : Disjoint FS FL := Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
    simp only [Set.Finite.mem_toFinset, Set.mem_sdiff, FS] at hv₁
    simp only [mem_treeLeavesInPart₂Finset, FL] at hv₂; exact hv₁.2 ⟨hv₂.1, hv₂.2⟩
  have hdeg_ge1 : ∀ v : W, 1 ≤ T.degree v := fun v ↦ by
    obtain ⟨w, hw⟩ := exists_ne v; obtain ⟨p⟩ := hT.connected v w
    cases p with
    | nil => exact absurd rfl hw
    | @cons _ u _ hvu _ =>
      rw [← T.card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨u, (T.mem_neighborFinset v u).mpr hvu⟩
  have hdeg_ge2 : ∀ v ∈ FS, 2 ≤ T.degree v := fun v hv ↦ by
    simp only [Set.Finite.mem_toFinset, Set.mem_sdiff, mem_treeLeavesInPart₂_iff, FS] at hv
    have := hdeg_ge1 v
    have : T.degree v ≠ 1 := fun hd ↦ hv.2 ⟨isLeaf_iff_degree_eq_one.mpr hd, hv.1⟩
    omega
  have hsum : ∑ v ∈ F₂, T.degree v = ∑ v ∈ FS, T.degree v + ∑ v ∈ FL, T.degree v :=
    hpart ▸ Finset.sum_union hdisj
  have hsum_FS : 2 * FS.card ≤ ∑ v ∈ FS, T.degree v :=
    (by simp [mul_comm] : 2 * FS.card = ∑ _v ∈ FS, 2).trans_le (Finset.sum_le_sum hdeg_ge2)
  have hsum_FL : FL.card ≤ ∑ v ∈ FL, T.degree v :=
    (by simp : FL.card = ∑ _v ∈ FL, 1).trans_le (Finset.sum_le_sum fun v _ ↦ hdeg_ge1 v)
  have hcard_F₂ : F₂.card = FS.card + FL.card := hpart ▸ Finset.card_union_of_disjoint hdisj
  have hF₂_eq : F₂.card = t₂ := by rw [← hc₂, Set.ncard_eq_toFinset_card _ (Set.toFinite I₂)]
  have hFS_eq : FS.card = (I₂ \ treeLeavesInPart₂ T I₂).ncard := by
    rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  have hdeg_sum : ∑ v ∈ F₂, T.degree v = T.edgeFinset.card :=
    sum_degree_part_eq_card_edgeFinset hBip
  omega

/-- Lower bound `t₂ + 1 - t₁ ≤ L₂.ncard` (hence `t₂ - t₁ + 1 ≤ L₂.ncard` when `t₁ ≤ t₂`)
for a finite tree with `1 ≤ t₁` and `1 ≤ t₂`. -/
theorem le_ncard_treeLeavesInPart₂ [Finite W] {t₁ t₂ : ℕ} (hT : T.IsTree)
    {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂) (hcov : I₁ ∪ I₂ = Set.univ)
    (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    t₂ + 1 - t₁ ≤ (treeLeavesInPart₂ T I₂).ncard := by
  have hdiff := card_sdiff_treeLeavesInPart₂_le hT hBip hcov hc₁ hc₂ ht₁ ht₂
  have heq := Set.ncard_sdiff_add_ncard_of_subset (treeLeavesInPart₂_subset_part₂ T I₂)
    (Set.toFinite I₂)
  rw [hc₂] at heq; omega

/-- Upper bound `(L₂ᶜ).ncard ≤ 2 * t₁ - 1` for a finite tree with `1 ≤ t₁` and `1 ≤ t₂`. -/
theorem ncard_compl_treeLeavesInPart₂_le [Finite W] {t₁ t₂ : ℕ} (hT : T.IsTree)
    {I₁ I₂ : Set W} (hBip : T.IsBipartiteWith I₁ I₂) (hcov : I₁ ∪ I₂ = Set.univ)
    (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂) (ht₁ : 1 ≤ t₁) (ht₂ : 1 ≤ t₂) :
    (treeLeavesInPart₂ T I₂)ᶜ.ncard ≤ 2 * t₁ - 1 := by
  have hle := le_ncard_treeLeavesInPart₂ hT hBip hcov hc₁ hc₂ ht₁ ht₂
  have huniv : Nat.card W = t₁ + t₂ := by
    rw [← Set.ncard_univ, ← hcov,
      Set.ncard_union_eq hBip.disjoint (Set.toFinite _) (Set.toFinite _), hc₁, hc₂]
  have hcompl := Set.ncard_add_ncard_compl (treeLeavesInPart₂ T I₂) (Set.toFinite _)
  rw [huniv] at hcompl; omega

/-- Convenience `(t₁, t₂)`-tree form of `card_sdiff_treeLeavesInPart₂_le`. -/
theorem IsUnbalancedTree.card_sdiff_treeLeavesInPart₂_le [Finite W] {t₁ t₂ : ℕ}
    (hT : IsUnbalancedTree T t₁ t₂) (ht₁ : 1 ≤ t₁) {I₁ I₂ : Set W}
    (hBip : T.IsBipartiteWith I₁ I₂) (hcov : I₁ ∪ I₂ = Set.univ)
    (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂) :
    (I₂ \ treeLeavesInPart₂ T I₂).ncard ≤ t₁ - 1 :=
  Papers.arxiv_2606_11410.card_sdiff_treeLeavesInPart₂_le hT.isTree hBip hcov hc₁ hc₂ ht₁
    hT.pos_right

end LeavesInPartTwo

/-! ### 3. Hall's Theorem and Leaf-Extension Corollary -/

section HallExtension

/-- **Hall's Marriage Theorem** (negated-obstruction form): a finite family `F : ι → Finset X`
admits a system of distinct representatives iff no nonempty subfamily `S` has
`#(S.biUnion F) < #S`. -/
theorem hall_distinct_representatives {ι X : Type*} [Finite ι] [DecidableEq X]
    (F : ι → Finset X) :
    (∃ f : ι → X, Function.Injective f ∧ ∀ i, f i ∈ F i) ↔
      ¬ ∃ S : Finset ι, (S.biUnion F).card < S.card := by
  rw [← Finset.all_card_le_biUnion_card_iff_existsInjective']
  push Not
  rfl

/-- **Corollary (`cor:Hall`)**: given a finite bipartite graph `T` with parts `(I₁, I₂)`, a subset
`L ⊆ L₂` of leaves in `I₂`, and a partial copy `φ` of `T - L` into a finite graph `G`, `φ` extends
to a copy of `T` in `G` iff there is no nonempty `L' ⊆ L` whose parent-image neighborhood union `U`
satisfies `U.ncard < L'.ncard + (φ ⁻¹' U).ncard`. -/
theorem exists_extend_tree_copy_of_hall {W V : Type*} [Finite W] [Finite V]
    {T : SimpleGraph W} {G : SimpleGraph V} {I₁ I₂ L : Set W}
    (hBip : T.IsBipartiteWith I₁ I₂) (hL : L ⊆ treeLeavesInPart₂ T I₂)
    (φ : (T.induce (Lᶜ : Set W)).Copy G) :
    (∃ ψ : T.Copy G, ∀ x : (Lᶜ : Set W), ψ x.1 = φ x) ↔
      ¬ ∃ L' : Set W, L' ⊆ L ∧ L'.Nonempty ∧
        let U : Set V :=
          {v : V | ∃ p : (Lᶜ : Set W), (∃ ℓ ∈ L', T.Adj ℓ p.1) ∧ G.Adj (φ p) v}
        U.ncard < L'.ncard + (φ ⁻¹' U).ncard := by
  classical
  have := Fintype.ofFinite W; have := Fintype.ofFinite V
  let par : L → (Lᶜ : Set W) := fun ℓ ↦ ⟨leafParent T ℓ.1, fun hpL ↦
    Set.disjoint_left.mp hBip.disjoint
      (leafParent_mem_part₁ hBip (hL ℓ.2).1 (hL ℓ.2).2) (hL hpL).2⟩
  let used : Finset V := Finset.univ.image (fun x : (Lᶜ : Set W) ↦ φ x)
  let F : L → Finset V := fun ℓ ↦ G.neighborFinset (φ (par ℓ)) \ used
  have hExt : (∃ ψ : T.Copy G, ∀ x : (Lᶜ : Set W), ψ x.1 = φ x) ↔
      ∃ f : L → V, Function.Injective f ∧ ∀ ℓ : L, f ℓ ∈ F ℓ := by
    constructor
    · rintro ⟨ψ, hψ⟩
      refine ⟨fun ℓ ↦ ψ ℓ.1, ψ.injective.comp Subtype.val_injective, fun ℓ ↦ ?_⟩
      simp only [F, Finset.mem_sdiff, mem_neighborFinset, Finset.mem_image, Finset.mem_univ,
        true_and, used]
      refine ⟨by
          rw [← hψ (par ℓ)]
          exact ψ.toHom.map_adj (adj_leafParent_of_isLeaf (hL ℓ.2).1).symm,
        fun ⟨x, hx⟩ ↦ (fun heq : x.1 = ℓ.1 ↦ x.2 (heq ▸ ℓ.2)) (ψ.injective (hψ x ▸ hx))⟩
    · rintro ⟨f, hf_inj, hf_mem⟩
      let ψFun : W → V := fun w ↦ if hw : w ∈ L then f ⟨w, hw⟩ else φ ⟨w, hw⟩
      have hψ_inj : Function.Injective ψFun := fun w₁ w₂ heq ↦ by
        by_cases h1 : w₁ ∈ L <;> by_cases h2 : w₂ ∈ L <;>
          simp only [ψFun, h1, h2, ↓reduceDIte] at heq
        · exact congrArg Subtype.val (hf_inj heq)
        · have hm := hf_mem ⟨w₁, h1⟩; simp only [F, Finset.mem_sdiff, Finset.mem_image,
            Finset.mem_univ, true_and, used] at hm
          exact False.elim (hm.2 ⟨⟨w₂, h2⟩, heq.symm⟩)
        · have hm := hf_mem ⟨w₂, h2⟩; simp only [F, Finset.mem_sdiff, Finset.mem_image,
            Finset.mem_univ, true_and, used] at hm
          exact False.elim (hm.2 ⟨⟨w₁, h1⟩, heq⟩)
        · exact congrArg Subtype.val (φ.injective heq)
      have hψ_adj : ∀ {x y : W}, T.Adj x y → G.Adj (ψFun x) (ψFun y) := fun {x y} hxy ↦ by
        by_cases hx : x ∈ L <;> by_cases hy : y ∈ L <;> simp only [ψFun, hx, hy, ↓reduceDIte]
        · exact False.elim (Set.disjoint_left.mp hBip.disjoint
            (hBip.symm.mem_of_mem_adj (hL hx).2 hxy) (hL hy).2)
        · rw [show (⟨y, hy⟩ : (Lᶜ : Set W)) = par ⟨x, hx⟩ from
            Subtype.ext ((adj_iff_eq_leafParent_of_isLeaf (hL hx).1).mp hxy)]
          exact ((G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp (hf_mem ⟨x, hx⟩)).1).symm
        · rw [show (⟨x, hx⟩ : (Lᶜ : Set W)) = par ⟨y, hy⟩ from
            Subtype.ext ((adj_iff_eq_leafParent_of_isLeaf (hL hy).1).mp hxy.symm)]
          exact (G.mem_neighborFinset _ _).mp (Finset.mem_sdiff.mp (hf_mem ⟨y, hy⟩)).1
        · exact φ.toHom.map_adj (show (T.induce (Lᶜ : Set W)).Adj ⟨x, hx⟩ ⟨y, hy⟩ from hxy)
      exact ⟨⟨⟨ψFun, fun h ↦ hψ_adj h⟩, hψ_inj⟩, fun x ↦ by
        change ψFun x.1 = φ x
        dsimp only [ψFun]
        split_ifs with h
        · exact absurd h x.2
        · rfl⟩
  rw [hExt, hall_distinct_representatives F]
  have hU_rel : ∀ S : Finset L,
      let L' : Set W := Subtype.val '' (S : Set L)
      let U : Set V := {v : V | ∃ p : (Lᶜ : Set W), (∃ ℓ ∈ L', T.Adj ℓ p.1) ∧ G.Adj (φ p) v}
      (S.biUnion F).card + (φ ⁻¹' U).ncard = U.ncard := by
    intro S L' U
    have hbiU : (S.biUnion F : Set V) = U \ (used : Set V) := by
      ext v
      simp only [Finset.coe_biUnion, Finset.mem_coe, Set.mem_iUnion, exists_prop,
        Finset.mem_sdiff, mem_neighborFinset, Set.mem_sdiff, Set.mem_ofPred_eq, U, F, L']
      exact ⟨fun ⟨ℓ, hℓS, hG, hv⟩ ↦ ⟨⟨par ℓ, ⟨ℓ.1, ⟨ℓ, hℓS, rfl⟩,
          adj_leafParent_of_isLeaf (hL ℓ.2).1⟩, hG⟩, hv⟩,
        fun ⟨⟨p, ⟨_, ⟨ℓ, hℓS, rfl⟩, hℓp⟩, hG⟩, hv⟩ ↦ ⟨ℓ, hℓS, (Subtype.ext
          ((adj_iff_eq_leafParent_of_isLeaf (hL ℓ.2).1).mp hℓp) : p = par ℓ) ▸ hG, hv⟩⟩
    have hUinter : U ∩ (used : Set V) = (⇑φ.toHom) '' (φ ⁻¹' U) := by
      ext v; simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_image, Finset.mem_univ,
        true_and, Set.mem_image, Set.mem_preimage, used]
      exact ⟨fun ⟨hvU, x, hx⟩ ↦ ⟨x, hx.symm ▸ hvU, hx⟩, fun ⟨x, hxU, hx⟩ ↦ ⟨hx ▸ hxU, x, hx⟩⟩
    have hsplit := Set.ncard_sdiff_add_ncard_of_subset
      (Set.inter_subset_left : U ∩ (used : Set V) ⊆ U) (Set.toFinite U)
    rw [show U \ (U ∩ (used : Set V)) = U \ (used : Set V) from by ext; simp] at hsplit
    rw [← Set.ncard_coe_finset, hbiU, ← Set.ncard_image_of_injective (φ ⁻¹' U) φ.injective,
      ← hUinter, hsplit]
  refine not_congr ⟨?_, ?_⟩
  · rintro ⟨S, hS⟩
    have hSne : S.Nonempty := by
      by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; simp [h] at hS
    let L' : Set W := Subtype.val '' (S : Set L)
    have hUcard : (S.biUnion F).card + (φ ⁻¹' {v : V | ∃ p : (Lᶜ : Set W),
        (∃ ℓ ∈ L', T.Adj ℓ p.1) ∧ G.Adj (φ p) v}).ncard = ({v : V | ∃ p : (Lᶜ : Set W),
          (∃ ℓ ∈ L', T.Adj ℓ p.1) ∧ G.Adj (φ p) v} : Set V).ncard := hU_rel S
    have hL'card : L'.ncard = S.card := by
      rw [Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
    exact ⟨L', fun _ ⟨ℓ, _, h⟩ ↦ h ▸ ℓ.2, by simpa [L'] using hSne, by dsimp only; omega⟩
  · rintro ⟨L', hL'sub, _, hlt⟩
    let S : Finset L := Finset.univ.filter fun ℓ : L ↦ ℓ.1 ∈ L'
    have hL'eq : Subtype.val '' (S : Set L) = L' := Set.ext fun w ↦ by
      simp only [Set.mem_image, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, S]
      exact ⟨fun ⟨ℓ, hℓ, heq⟩ ↦ heq ▸ hℓ, fun hw ↦ ⟨⟨w, hL'sub hw⟩, hw, rfl⟩⟩
    have hUcard := hU_rel S; dsimp only at hUcard; rw [hL'eq] at hUcard
    have hL'card : L'.ncard = S.card := by
      rw [← hL'eq, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]
    dsimp only at hlt; exact ⟨S, by omega⟩

/-- Immediate degree-condition application of `exists_extend_tree_copy_of_hall`: if every
`x ∈ I₁` adjacent to a leaf in `L` has image degree at least `Nat.card W` in `G`, then `φ` extends
to `T.Copy G`. -/
theorem exists_extend_tree_copy_of_degree_le {W V : Type*} [Finite W] [Fintype V]
    {T : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj] {I₁ I₂ L : Set W}
    (hBip : T.IsBipartiteWith I₁ I₂) (hL : L ⊆ treeLeavesInPart₂ T I₂)
    (φ : (T.induce (Lᶜ : Set W)).Copy G)
    (hdeg : ∀ x : (Lᶜ : Set W), x.1 ∈ I₁ → (∃ ℓ ∈ L, T.Adj ℓ x.1) →
      Nat.card W ≤ G.degree (φ x)) :
    ∃ ψ : T.Copy G, ∀ x : (Lᶜ : Set W), ψ x.1 = φ x := by
  rw [exists_extend_tree_copy_of_hall hBip hL φ]
  rintro ⟨L', hL'sub, ⟨ℓ₀, hℓ₀⟩, hlt⟩
  let p : (Lᶜ : Set W) := ⟨leafParent T ℓ₀, fun hpL ↦ Set.disjoint_left.mp hBip.disjoint
    (leafParent_mem_part₁ hBip (hL (hL'sub hℓ₀)).1 (hL (hL'sub hℓ₀)).2) (hL hpL).2⟩
  have hℓ₀p : T.Adj ℓ₀ p.1 := adj_leafParent_of_isLeaf (hL (hL'sub hℓ₀)).1
  have hdeg_p := hdeg p (leafParent_mem_part₁ hBip (hL (hL'sub hℓ₀)).1 (hL (hL'sub hℓ₀)).2)
    ⟨ℓ₀, hL'sub hℓ₀, hℓ₀p⟩
  let U : Set V := {v : V | ∃ q : (Lᶜ : Set W), (∃ ℓ ∈ L', T.Adj ℓ q.1) ∧ G.Adj (φ q) v}
  change U.ncard < L'.ncard + (φ ⁻¹' U).ncard at hlt
  have hU_ge : Nat.card W ≤ U.ncard := hdeg_p.trans (by
    rw [← G.ncard_neighborSet]
    exact Set.ncard_le_ncard (fun v hv ↦ ⟨p, ⟨ℓ₀, hℓ₀, hℓ₀p⟩, hv⟩) (Set.toFinite U))
  have hL'_le : L'.ncard ≤ L.ncard := Set.ncard_le_ncard hL'sub (Set.toFinite L)
  have hpre_le : (φ ⁻¹' U).ncard ≤ (Lᶜ : Set W).ncard := by
    simpa [Nat.card_coe_set_eq] using
      Set.ncard_le_ncard (Set.subset_univ (φ ⁻¹' U)) (Set.toFinite _)
  have hsum : L.ncard + (Lᶜ : Set W).ncard = Nat.card W :=
    Set.ncard_add_ncard_compl L (Set.toFinite _)
  omega

/-- `(t₁, t₂)`-tree form of `exists_extend_tree_copy_of_degree_le`: degree `≥ t₁ + t₂` at every
parent in `I₁` of a leaf in `L` suffices to extend `φ`. -/
theorem IsUnbalancedTree.exists_extend_tree_copy_of_degree_le {W V : Type*} [Finite W] [Fintype V]
    {T : SimpleGraph W} {G : SimpleGraph V} [DecidableRel G.Adj] {t₁ t₂ : ℕ}
    (hT : IsUnbalancedTree T t₁ t₂) {I₁ I₂ L : Set W}
    (hBip : T.IsBipartiteWith I₁ I₂) (hL : L ⊆ treeLeavesInPart₂ T I₂)
    (φ : (T.induce (Lᶜ : Set W)).Copy G)
    (hdeg : ∀ x : (Lᶜ : Set W), x.1 ∈ I₁ → (∃ ℓ ∈ L, T.Adj ℓ x.1) → t₁ + t₂ ≤ G.degree (φ x)) :
    ∃ ψ : T.Copy G, ∀ x : (Lᶜ : Set W), ψ x.1 = φ x :=
  Papers.arxiv_2606_11410.exists_extend_tree_copy_of_degree_le hBip hL φ fun x hx hex ↦
    hT.card_eq.symm ▸ hdeg x hx hex

end HallExtension

/-! ### 4. High-Degree Observations (Observations 1 and 2) -/

section HighDegreeObservations

/-- Deleting any subset of leaves whose complement is nonempty from a tree yields an induced
subtree. -/
theorem IsTree.induce_compl_of_subset_leafSet {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) {L : Set W} (hL : L ⊆ T.leafSet) (hne : (Lᶜ : Set W).Nonempty) :
    (T.induce (Lᶜ : Set W)).IsTree := by
  have : Nonempty (Lᶜ : Set W) := hne.to_subtype
  exact ⟨⟨hT.connected.preconnected.induce_of_degree_eq_one fun _ hv ↦
    (hL (Set.notMem_compl_iff.mp hv)).subsingleton_neighborSet⟩, hT.isAcyclic.induce _⟩

private lemma degree_induce_between_eq {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {X Y U : Finset V} (hdisj : Disjoint X Y)
    {u : V} (huU : u ∈ U) (huX : u ∈ X) :
    let H := G.between (X : Set V) (Y : Set V)
    have : DecidableRel H.Adj := by classical exact inferInstance
    (H.induce (U : Set V)).degree ⟨u, huU⟩ = (G.neighborFinset u ∩ (U ∩ Y)).card := by
  classical
  intro H _; rw [← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x _ ↦ x.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
  · intro x hx
    obtain ⟨hG, ⟨_, hy⟩ | ⟨hy, _⟩⟩ :=
      between_adj.mp ((H.induce (U : Set V)).mem_neighborFinset ⟨u, huU⟩ x |>.mp hx)
    · exact Finset.mem_inter.mpr ⟨(G.mem_neighborFinset u x.1).mpr hG,
        Finset.mem_inter.mpr ⟨x.2, Finset.mem_coe.mp hy⟩⟩
    · exact False.elim (Finset.disjoint_left.mp hdisj huX (Finset.mem_coe.mp hy))
  · intro y hy
    obtain ⟨hyG, hyUY⟩ := Finset.mem_inter.mp hy
    obtain ⟨hyU, hyY⟩ := Finset.mem_inter.mp hyUY
    exact ⟨⟨y, hyU⟩, ((H.induce (U : Set V)).mem_neighborFinset ⟨u, huU⟩ ⟨y, hyU⟩).mpr
      (between_adj.mpr ⟨(G.mem_neighborFinset u y).mp hyG, Or.inl ⟨huX, hyY⟩⟩), rfl⟩

/-- **Observation 1 (half-step threshold)**: if `T` is a `(t₁, t₂)`-tree with `1 ≤ t₁`,
`n ≥ 2 * t₂ - 1`, and `¬ (T ⊑ G)`, then `G` has strictly fewer than `2 * t₁` vertices of degree
at least `(n : ℝ) / 2 + 2 * t₁ - 1 / 2`. -/
theorem card_high_degree_half_lt_of_not_copy {W : Type*} [Finite W] {T : SimpleGraph W}
    {t₁ t₂ n : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (ht₁ : 1 ≤ t₁) (hn : 2 * t₂ - 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hno : ¬ (T ⊑ G)) :
    (Finset.univ.filter fun v : Fin n ↦
      (n : ℝ) / 2 + 2 * (t₁ : ℝ) - 1 / 2 ≤ (G.degree v : ℝ)).card < 2 * t₁ := by
  classical
  by_contra hge; push Not at hge
  obtain ⟨S, hShigh, hScard⟩ := Finset.exists_subset_card_eq hge
  have ht₂ : 1 ≤ t₂ := hT.pos_right; have hn_pos : 1 ≤ n := by omega
  have hS_deg : ∀ v ∈ S, n / 2 + 2 * t₁ ≤ G.degree v := fun v hv ↦ by
    have hmul : (n : ℝ) + 4 * (t₁ : ℝ) - 1 ≤ 2 * (G.degree v : ℝ) := by
      have := (Finset.mem_filter.mp (hShigh hv)).2; linarith
    have hint : (n : ℤ) + 4 * t₁ - 1 ≤ 2 * G.degree v := by exact_mod_cast hmul
    omega
  let H : SimpleGraph (Fin n) := G.between (S : Set (Fin n)) ((Sᶜ : Finset (Fin n)) : Set (Fin n))
  have hS_cross : ∀ v ∈ S, n / 2 + 1 ≤ (G.neighborFinset v ∩ Sᶜ).card := fun v hv ↦ by
    have hsub : G.neighborFinset v ⊆ (G.neighborFinset v ∩ Sᶜ) ∪ S.erase v := fun u hu ↦ by
      by_cases huS : u ∈ S
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr
          ⟨fun heq ↦ G.ne_of_adj ((G.mem_neighborFinset v u).mp hu) heq.symm, huS⟩)
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hu, Finset.mem_compl.mpr huS⟩)
    have hle : G.degree v ≤ (G.neighborFinset v ∩ Sᶜ).card + (S.erase v).card := by
      rw [← G.card_neighborFinset_eq_degree]
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_erase_of_mem hv, hScard] at hle; have := hS_deg v hv; omega
  have hH_disj : Set.PairwiseDisjoint (S : Set (Fin n)) (fun v ↦ H.incidenceFinset v) := by
    intro u hu v hv huv; dsimp only [Function.onFun]; rw [Finset.disjoint_left]
    intro e heu hev; rw [mem_incidenceFinset] at heu hev
    induction e using Sym2.inductionOn with | hf a b =>
    rcases between_adj.mp ((H.mem_edgeSet).mp heu.1) with ⟨_, ⟨ha, hb⟩ | ⟨ha, hb⟩⟩ <;>
      rcases Sym2.mem_iff.mp heu.2 with rfl | rfl <;> rcases Sym2.mem_iff.mp hev.2 with rfl | rfl
    all_goals first | exact huv rfl | exact (Finset.mem_compl.mp hb) hv |
      exact (Finset.mem_compl.mp hb) hu | exact (Finset.mem_compl.mp ha) hu |
      exact (Finset.mem_compl.mp ha) hv
  have hH_sum : ∑ v ∈ S, (G.neighborFinset v ∩ Sᶜ).card ≤ H.edgeFinset.card := by
    have hnbr : ∀ v ∈ S, (G.neighborFinset v ∩ Sᶜ).card = H.degree v := fun v hv ↦ by
      rw [← H.card_neighborFinset_eq_degree]
      congr 1; ext u; simp [H, mem_neighborFinset, between_adj, hv, Finset.mem_compl]
    calc ∑ v ∈ S, (G.neighborFinset v ∩ Sᶜ).card
        = ∑ v ∈ S, (H.incidenceFinset v).card := Finset.sum_congr rfl fun v hv ↦ by
          rw [hnbr v hv, H.card_incidenceFinset_eq_degree]
      _ = (S.biUnion fun v ↦ H.incidenceFinset v).card := (Finset.card_biUnion hH_disj).symm
      _ ≤ H.edgeFinset.card := Finset.card_le_card fun e he ↦ by
          obtain ⟨v, _, hv⟩ := Finset.mem_biUnion.mp he
          exact (H.mem_edgeFinset).mpr ((H.mem_incidenceFinset).mp hv).1
  have hH_lt : (t₁ - 1) * Fintype.card (Fin n) < H.edgeFinset.card := by
    have hlow : S.card * (n / 2 + 1) ≤ ∑ v ∈ S, (G.neighborFinset v ∩ Sᶜ).card :=
      (by simp : S.card * (n / 2 + 1) = ∑ _v ∈ S, (n / 2 + 1)).trans_le (Finset.sum_le_sum hS_cross)
    rw [hScard] at hlow
    have h2 : n + 1 ≤ 2 * (n / 2 + 1) := by omega
    have h3 : t₁ * (n + 1) ≤ t₁ * (2 * (n / 2 + 1)) := Nat.mul_le_mul_left t₁ h2
    have h4 : (t₁ - 1) * n < t₁ * n + t₁ := by
      rw [Nat.sub_mul, one_mul]; have := Nat.le_mul_of_pos_left n ht₁; omega
    rw [Fintype.card_fin]; linarith
  obtain ⟨U, hUne, hUmin⟩ := exists_induce_minDegree_ge_of_card_lt_edgeFinset H ht₁ hH_lt
  let A : Finset (Fin n) := U ∩ S; let B : Finset (Fin n) := U ∩ Sᶜ
  have hdisjAB : Disjoint A B := Finset.disjoint_left.mpr fun x h1 h2 ↦
    (Finset.mem_compl.mp (Finset.mem_inter.mp h2).2) (Finset.mem_inter.mp h1).2
  have hA_deg : ∀ a ∈ A, t₁ ≤ (G.neighborFinset a ∩ B).card := fun a ha ↦ by
    obtain ⟨haU, haS⟩ := Finset.mem_inter.mp ha
    have hle := hUmin.trans ((H.induce (U : Set (Fin n))).minDegree_le_degree ⟨a, haU⟩)
    rwa [degree_induce_between_eq G disjoint_compl_right haU haS] at hle
  have hB_deg : ∀ b ∈ B, t₁ ≤ (G.neighborFinset b ∩ A).card := fun b hb ↦ by
    obtain ⟨hbU, hbS⟩ := Finset.mem_inter.mp hb
    have hle := hUmin.trans ((H.induce (U : Set (Fin n))).minDegree_le_degree ⟨b, hbU⟩)
    have heq := degree_induce_between_eq G disjoint_compl_left hbU hbS
    have hcomm : G.between ((Sᶜ : Finset (Fin n)) : Set (Fin n)) (S : Set (Fin n)) = H := by
      ext x y; simp only [H, between_adj]; tauto
    have hdeg_eq : (H.induce (U : Set (Fin n))).degree ⟨b, hbU⟩ =
        (G.neighborFinset b ∩ A).card := by
      convert heq using 2; exact congrArg (SimpleGraph.induce (U : Set (Fin n))) hcomm.symm
    rwa [hdeg_eq] at hle
  have hAne : A.Nonempty := by
    obtain ⟨u, huU⟩ := hUne
    by_cases huS : u ∈ S
    · exact ⟨u, Finset.mem_inter.mpr ⟨huU, huS⟩⟩
    · obtain ⟨a, ha⟩ := Finset.card_pos.mp (ht₁.trans (hB_deg u
        (Finset.mem_inter.mpr ⟨huU, Finset.mem_compl.mpr huS⟩)))
      exact ⟨a, (Finset.mem_inter.mp ha).2⟩
  rcases hT with ⟨htree, I₁, I₂, hBip, hcov, hdisjI, hc₁, hc₂, _⟩
  let L₂ := treeLeavesInPart₂ T I₂
  have hI₁_sub : I₁ ⊆ (L₂ᶜ : Set W) := fun w hw hwL ↦
    Set.disjoint_left.mp hdisjI hw (treeLeavesInPart₂_subset_part₂ T I₂ hwL)
  have hL₂c_ne : (L₂ᶜ : Set W).Nonempty := by
    obtain ⟨w₁, hw₁⟩ := (Set.ncard_pos (Set.toFinite I₁)).mp (by omega); exact ⟨w₁, hI₁_sub hw₁⟩
  let J₁ : Set (L₂ᶜ : Set W) := Subtype.val ⁻¹' I₁
  let J₂ : Set (L₂ᶜ : Set W) := Subtype.val ⁻¹' I₂
  have hJ₁card : J₁.ncard = t₁ := by
    have himg : Subtype.val '' J₁ = I₁ := Set.ext fun w ↦
      ⟨fun ⟨_, hw, h⟩ ↦ h ▸ hw, fun hw ↦ ⟨⟨w, hI₁_sub hw⟩, hw, rfl⟩⟩
    rwa [← himg, Set.ncard_image_of_injective _ Subtype.val_injective] at hc₁
  have hJ₂card : J₂.ncard ≤ t₁ - 1 := by
    have himg : Subtype.val '' J₂ = I₂ \ L₂ := Set.ext fun w ↦
      ⟨fun ⟨x, hx, h⟩ ↦ ⟨h ▸ hx, h ▸ x.2⟩, fun ⟨hw, hnw⟩ ↦ ⟨⟨w, hnw⟩, hw, rfl⟩⟩
    rw [← Set.ncard_image_of_injective _ Subtype.val_injective, himg]
    exact card_sdiff_treeLeavesInPart₂_le htree hBip hcov hc₁ hc₂ ht₁ ht₂
  obtain ⟨φ, hφ₁, _⟩ := exists_copy_into_bipartite
    (⟨hdisjI.preimage _, fun {u v} huv ↦ hBip.mem_of_adj huv⟩ :
      (T.induce (L₂ᶜ : Set W)).IsBipartiteWith J₁ J₂)
    (IsTree.induce_compl_of_subset_leafSet htree (treeLeavesInPart₂_subset_leafSet T I₂) hL₂c_ne)
    (by rw [← Set.preimage_union, hcov, Set.preimage_univ]) hdisjAB hAne
    (fun a ha ↦ hJ₂card.trans ((Nat.sub_le t₁ 1).trans (hA_deg a ha)))
    (fun b hb ↦ hJ₁card ▸ hB_deg b hb)
  obtain ⟨ψ, _⟩ := IsUnbalancedTree.exists_extend_tree_copy_of_degree_le
    ⟨htree, I₁, I₂, hBip, hcov, hdisjI, hc₁, hc₂, by omega⟩ hBip (Set.Subset.refl _) φ
    fun x hx _ ↦ by have := hS_deg (φ x) (Finset.mem_inter.mp (hφ₁ x hx)).2; omega
  exact hno ⟨ψ⟩

/-- **Observation 1**: if `T` is a `(t₁, t₂)`-tree with `1 ≤ t₁`, `n ≥ 2 * t₂ - 1`, and
`¬ (T ⊑ G)`, then `G` has strictly fewer than `2 * t₁` vertices of degree at least
`(n : ℝ) / 2 + 2 * t₁`. -/
theorem card_high_degree_lt_of_not_copy {W : Type*} [Finite W] {T : SimpleGraph W}
    {t₁ t₂ n : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (ht₁ : 1 ≤ t₁) (hn : 2 * t₂ - 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hno : ¬ (T ⊑ G)) :
    (Finset.univ.filter fun v : Fin n ↦
      (n : ℝ) / 2 + 2 * (t₁ : ℝ) ≤ (G.degree v : ℝ)).card < 2 * t₁ := by
  refine lt_of_le_of_lt (Finset.card_le_card fun v hv ↦ ?_)
    (card_high_degree_half_lt_of_not_copy hT ht₁ hn G hno)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢; linarith

/-- **Observation 2**: if `T` is a `(t₁, t₂)`-tree with `1 ≤ t₁`, `n ≥ 2 * t₂ - 1`, and neither
`G` nor `Gᶜ` contains `T`, then there exists `Z : Finset (Fin n)` with `#Z ≤ 4 * t₁ - 2` such
that in both `G.induce (Zᶜ : Set (Fin n))` and `Gᶜ.induce (Zᶜ : Set (Fin n))`, every vertex
degree lies in `[(n : ℝ) / 2 - 6 * t₁ + 2, (n : ℝ) / 2 + 2 * t₁]`. -/
theorem exists_delete_high_degree_bounds {W : Type*} [Finite W] {T : SimpleGraph W}
    {t₁ t₂ n : ℕ} (hT : IsUnbalancedTree T t₁ t₂) (ht₁ : 1 ≤ t₁) (hn : 2 * t₂ - 1 ≤ n)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hnoG : ¬ (T ⊑ G)) (hnoGc : ¬ (T ⊑ Gᶜ)) :
    ∃ Z : Finset (Fin n), Z.card ≤ 4 * t₁ - 2 ∧
      ∀ v : ((Zᶜ : Finset (Fin n)) : Set (Fin n)),
        ((n : ℝ) / 2 - 6 * (t₁ : ℝ) + 2 ≤
            ((G.induce ((Zᶜ : Finset (Fin n)) : Set (Fin n))).degree v : ℝ) ∧
          ((G.induce ((Zᶜ : Finset (Fin n)) : Set (Fin n))).degree v : ℝ) ≤
            (n : ℝ) / 2 + 2 * (t₁ : ℝ)) ∧
        ((n : ℝ) / 2 - 6 * (t₁ : ℝ) + 2 ≤
            ((Gᶜ.induce ((Zᶜ : Finset (Fin n)) : Set (Fin n))).degree v : ℝ) ∧
          ((Gᶜ.induce ((Zᶜ : Finset (Fin n)) : Set (Fin n))).degree v : ℝ) ≤
            (n : ℝ) / 2 + 2 * (t₁ : ℝ)) := by
  classical
  let Z₁ : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦
    (n : ℝ) / 2 + 2 * (t₁ : ℝ) - 1 / 2 ≤ (G.degree v : ℝ)
  let Z₂ : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦
    (n : ℝ) / 2 + 2 * (t₁ : ℝ) - 1 / 2 ≤ (Gᶜ.degree v : ℝ)
  let Z := Z₁ ∪ Z₂
  have hZ₁ : Z₁.card ≤ 2 * t₁ - 1 :=
    Nat.le_sub_one_of_lt (card_high_degree_half_lt_of_not_copy hT ht₁ hn G hnoG)
  have hZ₂ : Z₂.card ≤ 2 * t₁ - 1 :=
    Nat.le_sub_one_of_lt (card_high_degree_half_lt_of_not_copy hT ht₁ hn Gᶜ hnoGc)
  have hZcard : Z.card ≤ 4 * t₁ - 2 := by
    have hU : (Z₁ ∪ Z₂).card ≤ Z₁.card + Z₂.card := Finset.card_union_le Z₁ Z₂
    change (Z₁ ∪ Z₂).card ≤ 4 * t₁ - 2
    omega
  have hdeg_sum : ∀ v : Fin n, G.degree v + Gᶜ.degree v = n - 1 := fun v ↦ by
    have hdisj : Disjoint (G.neighborFinset v) (Gᶜ.neighborFinset v) := Finset.disjoint_left.mpr
      fun u h1 h2 ↦ ((Gᶜ.mem_neighborFinset v u).mp h2).2 ((G.mem_neighborFinset v u).mp h1)
    have hunion : G.neighborFinset v ∪ Gᶜ.neighborFinset v = Finset.univ.erase v := by
      ext u; simp only [Finset.mem_union, mem_neighborFinset, compl_adj, Finset.mem_erase,
        Finset.mem_univ, and_true]
      exact ⟨fun h ↦ h.elim (fun hG ↦ hG.ne.symm) (fun hGc ↦ hGc.1.symm),
        fun hne ↦ (em (G.Adj v u)).elim Or.inl fun hnot ↦ Or.inr ⟨hne.symm, hnot⟩⟩
    rw [← G.card_neighborFinset_eq_degree, ← Gᶜ.card_neighborFinset_eq_degree,
      ← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_erase_of_mem (Finset.mem_univ v),
      Finset.card_univ, Fintype.card_fin]
  have hbound : ∀ (H K : SimpleGraph (Fin n)) [DecidableRel H.Adj] [DecidableRel K.Adj]
      (_ : ∀ w : Fin n, H.degree w + K.degree w = n - 1)
      (v : ((Zᶜ : Finset (Fin n)) : Set (Fin n))),
      (K.degree v.1 : ℝ) < (n : ℝ) / 2 + 2 * (t₁ : ℝ) - 1 / 2 →
      (H.degree v.1 : ℝ) < (n : ℝ) / 2 + 2 * (t₁ : ℝ) - 1 / 2 →
      (n : ℝ) / 2 - 6 * (t₁ : ℝ) + 2 ≤
        ((H.induce ((Zᶜ : Finset (Fin n)) : Set (Fin n))).degree v : ℝ) ∧
      ((H.induce ((Zᶜ : Finset (Fin n)) : Set (Fin n))).degree v : ℝ) ≤
        (n : ℝ) / 2 + 2 * (t₁ : ℝ) := fun H K _ _ hsum v hvK hvH ↦ by
    let H' := H.induce ((Zᶜ : Finset (Fin n)) : Set (Fin n))
    have hbij : H'.degree v = (H.neighborFinset v.1 \ Z).card := by
      rw [← H'.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun x _ ↦ x.1) ?_ (fun _ _ _ _ h ↦ Subtype.ext h) ?_
      · intro x hx; exact Finset.mem_sdiff.mpr ⟨(H.mem_neighborFinset v.1 x.1).mpr
          ((H'.mem_neighborFinset v x).mp hx), Finset.mem_compl.mp (Finset.mem_coe.mp x.2)⟩
      · intro y hy; obtain ⟨hyH, hyZ⟩ := Finset.mem_sdiff.mp hy
        exact ⟨⟨y, Finset.mem_coe.mpr (Finset.mem_compl.mpr hyZ)⟩,
          (H'.mem_neighborFinset v _).mpr ((H.mem_neighborFinset v.1 y).mp hyH), rfl⟩
    have hlo : H.degree v.1 - Z.card ≤ H'.degree v := by
      rw [hbij]; have h1 := Finset.card_sdiff_add_card_inter (H.neighborFinset v.1) Z
      have h2 := Finset.card_le_card (Finset.inter_subset_right (s₁ := H.neighborFinset v.1)
        (s₂ := Z)); rw [H.card_neighborFinset_eq_degree] at h1; omega
    have hhi : H'.degree v ≤ H.degree v.1 := by
      rw [hbij, ← H.card_neighborFinset_eq_degree]; exact Finset.card_le_card Finset.sdiff_subset
    have hK_int : (2 * (K.degree v.1 : ℤ)) < (n : ℤ) + 4 * (t₁ : ℤ) - 1 := by
      have : (2 * (K.degree v.1 : ℝ)) < (n : ℝ) + 4 * (t₁ : ℝ) - 1 := by linarith
      exact_mod_cast this
    have hdeg_lo : n ≤ 2 * H.degree v.1 + 4 * t₁ := by
      have := hsum v.1; have := hT.pos_right; omega
    have hZ_real : (Z.card : ℝ) ≤ 4 * (t₁ : ℝ) - 2 := by
      have h' : (Z.card : ℝ) + 2 ≤ 4 * (t₁ : ℝ) := by
        exact_mod_cast (by omega : Z.card + 2 ≤ 4 * t₁)
      linarith
    have hdeg_lo_real : (n : ℝ) / 2 - 2 * (t₁ : ℝ) ≤ (H.degree v.1 : ℝ) := by
      have h' : (n : ℝ) ≤ 2 * (H.degree v.1 : ℝ) + 4 * (t₁ : ℝ) := by exact_mod_cast hdeg_lo
      linarith
    have hlo_real : (H.degree v.1 : ℝ) - (Z.card : ℝ) ≤ (H'.degree v : ℝ) := by
      have h2 : (H.degree v.1 : ℝ) ≤ (H'.degree v : ℝ) + (Z.card : ℝ) := by
        exact_mod_cast (by omega : H.degree v.1 ≤ H'.degree v + Z.card)
      linarith
    have hhi_real : (H'.degree v : ℝ) ≤ (H.degree v.1 : ℝ) := by exact_mod_cast hhi
    exact ⟨by linarith, by linarith⟩
  refine ⟨Z, hZcard, fun v ↦ ?_⟩
  have hvnotZ : v.1 ∉ Z := Finset.mem_compl.mp (Finset.mem_coe.mp v.2)
  have hv1 : (G.degree v.1 : ℝ) < (n : ℝ) / 2 + 2 * (t₁ : ℝ) - 1 / 2 := lt_of_not_ge fun h ↦
    hvnotZ (Finset.mem_union_left Z₂ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  have hv2 : (Gᶜ.degree v.1 : ℝ) < (n : ℝ) / 2 + 2 * (t₁ : ℝ) - 1 / 2 := lt_of_not_ge fun h ↦
    hvnotZ (Finset.mem_union_right Z₁ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))
  exact ⟨hbound G Gᶜ hdeg_sum v hv2 hv1,
    hbound Gᶜ G (fun w ↦ by rw [add_comm]; exact hdeg_sum w) v hv1 hv2⟩

end HighDegreeObservations

/-! ### 5. Tree Centers and Non-Center Properties -/

section TreeCenters

variable {W : Type*} {T : SimpleGraph W}

/-- A vertex `c` is a *center* of `T` relative to part `I₂` of size `t₂` if `c` has strictly more
than `t₂ / 4` leaf neighbors in `I₂`. -/
def IsTreeCenter (T : SimpleGraph W) (I₂ : Set W) (t₂ : ℕ) (c : W) : Prop :=
  (t₂ : ℝ) / 4 < ((T.neighborSet c ∩ treeLeavesInPart₂ T I₂).ncard : ℝ)

/-- Definitional expansion of `IsTreeCenter`. -/
theorem isTreeCenter_def (T : SimpleGraph W) (I₂ : Set W) (t₂ : ℕ) (c : W) :
    IsTreeCenter T I₂ t₂ c =
      ((t₂ : ℝ) / 4 < ((T.neighborSet c ∩ treeLeavesInPart₂ T I₂).ncard : ℝ)) := rfl

/-- Logical characterization of `IsTreeCenter`. -/
@[simp, grind =] theorem isTreeCenter_iff {I₂ : Set W} {t₂ : ℕ} {c : W} :
    IsTreeCenter T I₂ t₂ c ↔
      (t₂ : ℝ) / 4 < ((T.neighborSet c ∩ treeLeavesInPart₂ T I₂).ncard : ℝ) := Iff.rfl

/-- Every center of `T` belongs to `I₁`. -/
theorem IsTreeCenter.mem_part₁ {I₁ I₂ : Set W} {t₂ : ℕ} {c : W}
    (hBip : T.IsBipartiteWith I₁ I₂) (hcov : I₁ ∪ I₂ = Set.univ)
    (hc : IsTreeCenter T I₂ t₂ c) : c ∈ I₁ := by
  by_contra hc₁
  have hc₂ : c ∈ I₂ := (Set.eq_univ_iff_forall.mp hcov c).resolve_left hc₁
  have hempty : T.neighborSet c ∩ treeLeavesInPart₂ T I₂ = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun w ⟨hwc, hwL⟩ ↦
      Set.disjoint_left.mp hBip.disjoint (hBip.symm.mem_of_mem_adj hc₂ hwc) hwL.2
  rw [isTreeCenter_iff, hempty, Set.ncard_empty, Nat.cast_zero] at hc
  have : (0 : ℝ) ≤ (t₂ : ℝ) / 4 := by positivity
  linarith

private lemma pairwiseDisjoint_neighbor_treeLeavesInPart₂ (T : SimpleGraph W) (I₂ : Set W) :
    Set.PairwiseDisjoint (Set.univ : Set W)
      (fun c ↦ T.neighborSet c ∩ treeLeavesInPart₂ T I₂) := fun _ _ _ _ hne ↦
  Set.disjoint_left.mpr fun _ ⟨h1, hℓ⟩ ⟨h2, _⟩ ↦ hne (hℓ.1.eq_of_adj h1.symm h2.symm)

/-- At most `3` vertices can be centers of `T` relative to `(I₂, t₂)`. -/
theorem ncard_isTreeCenter_le_three [Finite W] {I₂ : Set W} {t₂ : ℕ} (hc₂ : I₂.ncard = t₂) :
    {c : W | IsTreeCenter T I₂ t₂ c}.ncard ≤ 3 := by
  classical
  have := Fintype.ofFinite W
  let C : Finset W := (Set.toFinite {c : W | IsTreeCenter T I₂ t₂ c}).toFinset
  rw [Set.ncard_eq_toFinset_card _ (Set.toFinite _)]
  by_contra hlt; push Not at hlt
  let f : W → Finset W := fun c ↦ (T.neighborSet c ∩ treeLeavesInPart₂ T I₂).toFinset
  have hdisj : Set.PairwiseDisjoint (C : Set W) f := fun c₁ _ c₂ _ hne ↦ Set.disjoint_toFinset.mpr
    (pairwiseDisjoint_neighbor_treeLeavesInPart₂ T I₂ (Set.mem_univ c₁) (Set.mem_univ c₂) hne)
  have hcard_le : ∑ c ∈ C, (f c).card ≤ t₂ := by
    rw [← Finset.card_biUnion hdisj, ← hc₂, Set.ncard_eq_toFinset_card' I₂]
    exact Finset.card_le_card fun ℓ hℓ ↦ by
      obtain ⟨_, _, hcℓ⟩ := Finset.mem_biUnion.mp hℓ
      exact Set.mem_toFinset.mpr (Set.mem_toFinset.mp hcℓ).2.2
  have heach : ∀ c ∈ C, (t₂ : ℝ) / 4 < ((f c).card : ℝ) := fun c hc ↦ by
    have hct : IsTreeCenter T I₂ t₂ c := (Set.Finite.mem_toFinset _).mp hc
    rwa [isTreeCenter_iff, Set.ncard_eq_toFinset_card'] at hct
  have hsum_gt : (t₂ : ℝ) < ∑ c ∈ C, ((f c).card : ℝ) := by
    have hC4 : 4 ≤ C.card := hlt
    have h4 : (4 : ℝ) ≤ (C.card : ℝ) := by exact_mod_cast hC4
    have ht₂_nn : (0 : ℝ) ≤ (t₂ : ℝ) := Nat.cast_nonneg t₂
    calc (t₂ : ℝ) ≤ (C.card : ℝ) * ((t₂ : ℝ) / 4) := by nlinarith
      _ = ∑ _c ∈ C, ((t₂ : ℝ) / 4) := by simp
      _ < ∑ c ∈ C, ((f c).card : ℝ) := Finset.sum_lt_sum (fun c hc ↦ (heach c hc).le)
          (let ⟨c₀, hc₀⟩ := Finset.card_pos.mp (by omega : 0 < C.card); ⟨c₀, hc₀, heach c₀ hc₀⟩)
  have hcard_real : ∑ c ∈ C, ((f c).card : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast hcard_le
  linarith

/-- There exists an ordering `s : Fin t₁ ≃ I₁` in decreasing order of `L₂`-leaf neighbors. -/
theorem exists_antitone_part₁_equiv [Finite W] (T : SimpleGraph W) (I₁ I₂ : Set W)
    {t₁ : ℕ} (hc₁ : I₁.ncard = t₁) :
    ∃ s : Fin t₁ ≃ I₁,
      Antitone (fun i : Fin t₁ ↦ (T.neighborSet (s i).1 ∩ treeLeavesInPart₂ T I₂).ncard) := by
  let e : Fin t₁ ≃ I₁ := (Finite.equivFinOfCardEq (by rw [Nat.card_coe_set_eq, hc₁])).symm
  let f : Fin t₁ → ℕ := fun i ↦ (T.neighborSet (e i).1 ∩ treeLeavesInPart₂ T I₂).ncard
  exact ⟨(Tuple.sortDesc f).trans e, Tuple.antitone_sortDesc f⟩

private lemma sum_leafNeighbors_part₁_eq [Finite W] {I₁ I₂ : Set W} {t₁ : ℕ}
    (hBip : T.IsBipartiteWith I₁ I₂) (s : Fin t₁ ≃ I₁) :
    ∑ i : Fin t₁, (T.neighborSet (s i).1 ∩ treeLeavesInPart₂ T I₂).ncard =
      (treeLeavesInPart₂ T I₂).ncard := by
  classical
  have := Fintype.ofFinite W
  let f : Fin t₁ → Finset W := fun i ↦ (T.neighborSet (s i).1 ∩ treeLeavesInPart₂ T I₂).toFinset
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin t₁)) f := fun i _ j _ hij ↦
    Set.disjoint_toFinset.mpr (pairwiseDisjoint_neighbor_treeLeavesInPart₂ T I₂
      (Set.mem_univ _) (Set.mem_univ _) fun h ↦ hij (s.injective (Subtype.ext h)))
  have hunion : Finset.univ.biUnion f = (treeLeavesInPart₂ T I₂).toFinset := by
    ext w; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Set.mem_toFinset,
      Set.mem_inter_iff, mem_neighborSet, mem_treeLeavesInPart₂_iff, f]
    refine ⟨fun ⟨_, _, hw⟩ ↦ hw, fun ⟨hwL, hw₂⟩ ↦ ⟨s.symm ⟨leafParent T w,
      leafParent_mem_part₁ hBip hwL hw₂⟩, ?_, hwL, hw₂⟩⟩
    rw [Equiv.apply_symm_apply]; exact (adj_leafParent_of_isLeaf hwL).symm
  rw [Set.ncard_eq_toFinset_card' (treeLeavesInPart₂ T I₂), ← hunion, Finset.card_biUnion hdisj]
  exact Finset.sum_congr rfl fun i _ ↦ Set.ncard_eq_toFinset_card' _

/-- **Non-center pair-sum lower bound**: when `T` has no center (`1 ≤ t₁`, `500 * t₁ ≤ t₂`) and
`I₁ = {s 0, ..., s (t₁ - 1)}` is ordered in decreasing order of leaf-neighbor counts `ℓ i`, any
subset `S ⊆ Fin t₁` meeting every pair `{2i, 2i + 1}` (`2i + 1 < t₁`) satisfies
`∑ j ∈ S, ℓ j ≥ (|L₂| - ℓ 0) / 2 > t₂ / 3`. -/
theorem noncenter_leaf_pair_sum_gt [Finite W] {t₁ t₂ : ℕ} (hT : IsUnbalancedTree T t₁ t₂)
    (ht₁ : 1 ≤ t₁) (h500 : 500 * t₁ ≤ t₂) {I₁ I₂ : Set W}
    (hBip : T.IsBipartiteWith I₁ I₂) (hcov : I₁ ∪ I₂ = Set.univ)
    (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    (hno : ∀ c : W, ¬ IsTreeCenter T I₂ t₂ c) (s : Fin t₁ ≃ I₁)
    (hanti : Antitone (fun i : Fin t₁ ↦ (T.neighborSet (s i).1 ∩ treeLeavesInPart₂ T I₂).ncard))
    (S : Finset (Fin t₁))
    (hS : ∀ i : ℕ, ∀ hi : 2 * i + 1 < t₁,
      (⟨2 * i, by omega⟩ : Fin t₁) ∈ S ∨ (⟨2 * i + 1, hi⟩ : Fin t₁) ∈ S) :
    let ℓ : Fin t₁ → ℕ := fun i ↦ (T.neighborSet (s i).1 ∩ treeLeavesInPart₂ T I₂).ncard
    ((treeLeavesInPart₂ T I₂).ncard : ℝ) / 2 - (ℓ ⟨0, ht₁⟩ : ℝ) / 2 ≤ ∑ j ∈ S, (ℓ j : ℝ) ∧
      (t₂ : ℝ) / 3 < ∑ j ∈ S, (ℓ j : ℝ) := by
  classical
  intro ℓ; let m : ℕ := t₁ / 2
  let pick : ℕ → Fin t₁ := fun i ↦ if h : 2 * i + 1 < t₁ then
    if (⟨2 * i, by omega⟩ : Fin t₁) ∈ S then ⟨2 * i, by omega⟩ else ⟨2 * i + 1, h⟩ else ⟨0, ht₁⟩
  have hpick_bounds : ∀ i < m, 2 * i ≤ (pick i).1 ∧ (pick i).1 ≤ 2 * i + 1 := fun i hi ↦ by
    have h2 : 2 * i + 1 < t₁ := by omega
    by_cases h0 : (⟨2 * i, by omega⟩ : Fin t₁) ∈ S <;> simp [pick, h2, h0]
  have hpick_mem : ∀ i ∈ Finset.range m, pick i ∈ S := fun i hi ↦ by
    have him : i < m := Finset.mem_range.mp hi; have h2 : 2 * i + 1 < t₁ := by omega
    by_cases h0 : (⟨2 * i, by omega⟩ : Fin t₁) ∈ S
    · simp [pick, h2, h0]
    · simp only [pick, h2, ↓reduceDIte, h0, ↓reduceIte]; exact (hS i h2).resolve_left h0
  have hpick_inj : Set.InjOn pick (Finset.range m : Set ℕ) := fun i₁ hi₁ i₂ hi₂ heq ↦ by
    have := hpick_bounds i₁ (Finset.mem_range.mp hi₁)
    have := hpick_bounds i₂ (Finset.mem_range.mp hi₂)
    have := congrArg Fin.val heq; omega
  have hsum_pick : ∑ i ∈ Finset.range m, ℓ (pick i) ≤ ∑ j ∈ S, ℓ j := by
    rw [← Finset.sum_image hpick_inj]
    exact Finset.sum_le_sum_of_subset fun x hx ↦ by
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx; exact hpick_mem i hi
  have htail_sum : ∑ k ∈ Finset.univ.erase (⟨0, ht₁⟩ : Fin t₁), ℓ k ≤
      2 * ∑ i ∈ Finset.range m, ℓ (pick i) := by
    let g : Fin t₁ → ℕ := fun k ↦ (k.1 - 1) / 2
    have hmaps : ∀ k ∈ Finset.univ.erase (⟨0, ht₁⟩ : Fin t₁), g k ∈ Finset.range m := fun k hk ↦ by
      have hk1 : 1 ≤ k.1 := Nat.pos_of_ne_zero fun h ↦ (Finset.mem_erase.mp hk).1 (Fin.ext h)
      rw [Finset.mem_range]; dsimp only [g]; omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have him : i < m := Finset.mem_range.mp hi
    let p₁ : Fin t₁ := ⟨2 * i + 1, by omega⟩
    let p₂ : Fin t₁ := if h₂ : 2 * i + 2 < t₁ then ⟨2 * i + 2, h₂⟩ else p₁
    have hsub : (Finset.univ.erase (⟨0, ht₁⟩ : Fin t₁)).filter (fun k ↦ g k = i) ⊆ {p₁, p₂} := by
      intro k hk; obtain ⟨hk_er, hgk⟩ := Finset.mem_filter.mp hk
      have hk1 : 1 ≤ k.1 := Nat.pos_of_ne_zero fun h ↦ (Finset.mem_erase.mp hk_er).1 (Fin.ext h)
      have hdiv : (k.1 - 1) / 2 = i := hgk
      rcases (by omega : k.1 = 2 * i + 1 ∨ k.1 = 2 * i + 2) with h | h
      · exact Finset.mem_insert.mpr (Or.inl (Fin.ext h))
      · refine Finset.mem_insert_of_mem (Finset.mem_singleton.mpr ?_)
        have h₂ : 2 * i + 2 < t₁ := h ▸ k.2; simp only [p₂, h₂, ↓reduceDIte]; exact Fin.ext h
    have hcard : ((Finset.univ.erase (⟨0, ht₁⟩ : Fin t₁)).filter (fun k ↦ g k = i)).card ≤ 2 :=
      (Finset.card_le_card hsub).trans ((Finset.card_insert_le p₁ {p₂}).trans (by simp))
    calc ∑ k ∈ (Finset.univ.erase (⟨0, ht₁⟩ : Fin t₁)).filter (fun k ↦ g k = i), ℓ k
        ≤ ∑ _k ∈ (Finset.univ.erase (⟨0, ht₁⟩ : Fin t₁)).filter (fun k ↦ g k = i),
            ℓ (pick i) := Finset.sum_le_sum fun k hk ↦ by
          obtain ⟨hk_er, hgk⟩ := Finset.mem_filter.mp hk
          have hk1 : 1 ≤ k.1 := Nat.pos_of_ne_zero fun h ↦ (Finset.mem_erase.mp hk_er).1 (Fin.ext h)
          have hdiv : (k.1 - 1) / 2 = i := hgk; have := (hpick_bounds i him).2
          exact hanti (show pick i ≤ k from Fin.le_def.mpr (by omega))
      _ = ((Finset.univ.erase (⟨0, ht₁⟩ : Fin t₁)).filter (fun k ↦ g k = i)).card *
            ℓ (pick i) := by simp
      _ ≤ 2 * ℓ (pick i) := Nat.mul_le_mul_right _ hcard
  have hsplit_zero : ∑ k ∈ Finset.univ.erase (⟨0, ht₁⟩ : Fin t₁), ℓ k + ℓ ⟨0, ht₁⟩ =
      (treeLeavesInPart₂ T I₂).ncard := by
    rw [← sum_leafNeighbors_part₁_eq hBip s, Finset.sum_erase_add _ _ (Finset.mem_univ _)]
  have hS_real1 : ((treeLeavesInPart₂ T I₂).ncard : ℝ) / 2 - (ℓ ⟨0, ht₁⟩ : ℝ) / 2 ≤
      ∑ j ∈ S, (ℓ j : ℝ) := by
    have hreal : ((treeLeavesInPart₂ T I₂).ncard : ℝ) ≤
        2 * (∑ j ∈ S, (ℓ j : ℝ)) + (ℓ ⟨0, ht₁⟩ : ℝ) := by
      exact_mod_cast (by omega : (treeLeavesInPart₂ T I₂).ncard ≤ 2 * ∑ j ∈ S, ℓ j + ℓ ⟨0, ht₁⟩)
    linarith
  have hℓ₀ : (ℓ ⟨0, ht₁⟩ : ℝ) ≤ (t₂ : ℝ) / 4 :=
    le_of_not_gt (isTreeCenter_iff.mp.mt (hno (s ⟨0, ht₁⟩).1))
  have hL₂ : (t₂ : ℝ) - (t₁ : ℝ) + 1 ≤ ((treeLeavesInPart₂ T I₂).ncard : ℝ) := by
    have hnat := le_ncard_treeLeavesInPart₂ hT.isTree hBip hcov hc₁ hc₂ ht₁ hT.pos_right
    have hreal : (t₂ : ℝ) + 1 ≤ ((treeLeavesInPart₂ T I₂).ncard : ℝ) + (t₁ : ℝ) := by
      exact_mod_cast (by omega : t₂ + 1 ≤ (treeLeavesInPart₂ T I₂).ncard + t₁)
    linarith
  have h500r : 500 * (t₁ : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h500
  exact ⟨hS_real1, by linarith⟩

/-- Complementary pair-sum bound: if `U ⊆ Fin t₁` contains at most one element from each pair
`{2i, 2i + 1}`, then `∑ j ∈ U, ℓ j < 2 * t₂ / 3`. -/
theorem noncenter_leaf_pair_complement_lt [Finite W] {t₁ t₂ : ℕ} (hT : IsUnbalancedTree T t₁ t₂)
    (ht₁ : 1 ≤ t₁) (h500 : 500 * t₁ ≤ t₂) {I₁ I₂ : Set W}
    (hBip : T.IsBipartiteWith I₁ I₂) (hcov : I₁ ∪ I₂ = Set.univ)
    (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    (hno : ∀ c : W, ¬ IsTreeCenter T I₂ t₂ c) (s : Fin t₁ ≃ I₁)
    (hanti : Antitone (fun i : Fin t₁ ↦ (T.neighborSet (s i).1 ∩ treeLeavesInPart₂ T I₂).ncard))
    (U : Finset (Fin t₁))
    (hU : ∀ i : ℕ, ∀ hi : 2 * i + 1 < t₁,
      ¬ ((⟨2 * i, by omega⟩ : Fin t₁) ∈ U ∧ (⟨2 * i + 1, hi⟩ : Fin t₁) ∈ U)) :
    ∑ j ∈ U, ((T.neighborSet (s j).1 ∩ treeLeavesInPart₂ T I₂).ncard : ℝ) < 2 * (t₂ : ℝ) / 3 := by
  classical
  let ℓ : Fin t₁ → ℕ := fun i ↦ (T.neighborSet (s i).1 ∩ treeLeavesInPart₂ T I₂).ncard
  let S : Finset (Fin t₁) := Finset.univ \ U
  have hS : ∀ i : ℕ, ∀ hi : 2 * i + 1 < t₁,
      (⟨2 * i, by omega⟩ : Fin t₁) ∈ S ∨ (⟨2 * i + 1, hi⟩ : Fin t₁) ∈ S := fun i hi ↦ by
    by_contra hnot; push Not at hnot
    simp only [S, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] at hnot; exact hU i hi hnot
  have hgt := (noncenter_leaf_pair_sum_gt hT ht₁ h500 hBip hcov hc₁ hc₂ hno s hanti S hS).2
  have hsum_eq : ∑ j ∈ U, ℓ j + ∑ j ∈ S, ℓ j = (treeLeavesInPart₂ T I₂).ncard := by
    rw [← Finset.sum_union disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.subset_univ U)]
    exact sum_leafNeighbors_part₁_eq hBip s
  have hL₂_le : (treeLeavesInPart₂ T I₂).ncard ≤ t₂ :=
    hc₂ ▸ Set.ncard_le_ncard (treeLeavesInPart₂_subset_part₂ T I₂) (Set.toFinite I₂)
  have hreal_le : ∑ j ∈ U, (ℓ j : ℝ) + ∑ j ∈ S, (ℓ j : ℝ) ≤ (t₂ : ℝ) := by
    exact_mod_cast (hsum_eq ▸ hL₂_le : ∑ j ∈ U, ℓ j + ∑ j ∈ S, ℓ j ≤ t₂)
  linarith

private lemma isLeaf_of_ncard_bridgeReachSet_eq_one [Finite W] {T : SimpleGraph W}
    {s y : W} (hsy : T.Adj s y) (h1 : (T.bridgeReachSet y s).ncard = 1) : T.IsLeaf y := by
  refine ⟨s, hsy.symm, fun z hyz ↦ ?_⟩; by_contra hzs
  have hzmem : z ∈ T.bridgeReachSet y s := by
    rw [mem_bridgeReachSet]; refine Adj.reachable (deleteEdges_adj.mpr ⟨hyz, fun heq ↦ ?_⟩)
    rcases Sym2.eq_iff.mp (Set.mem_singleton_iff.mp heq) with ⟨_, hzs'⟩ | ⟨_, hzy⟩
    · exact hzs hzs'
    · exact hyz.ne hzy.symm
  have hsub : ({y, z} : Set W) ⊆ T.bridgeReachSet y s := fun w hw ↦ by
    rcases hw with hwy | hwz <;> [rw [hwy]; rw [hwz]]
    exacts [T.self_mem_bridgeReachSet y s, hzmem]
  have h2 := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_pair hyz.ne, h1] at h2; omega

private lemma exists_subset_partition_sum_ge {W : Type*} [DecidableEq W] (𝒞 : Finset W) (w : W → ℕ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hM : 3 * a / 4 ≤ ∑ y ∈ 𝒞, (w y : ℝ)) (hw : ∀ y ∈ 𝒞, (w y : ℝ) ≤ (a + b) / 2) :
    ∃ 𝒜 ⊆ 𝒞, (a - 2 * b) / 4 ≤ ∑ y ∈ 𝒜, (w y : ℝ) ∧
      (a - 2 * b) / 4 ≤ ∑ y ∈ 𝒞 \ 𝒜, (w y : ℝ) := by
  let Tval : ℝ := (a - 2 * b) / 4
  by_cases hT0 : Tval ≤ 0
  · exact ⟨∅, Finset.empty_subset 𝒞, by simpa [Tval] using hT0, by
      simp only [Finset.sdiff_empty]; linarith⟩
  · push Not at hT0
    by_cases hex : ∃ y₀ ∈ 𝒞, Tval ≤ (w y₀ : ℝ)
    · obtain ⟨y₀, hy₀, hwy₀⟩ := hex
      refine ⟨{y₀}, Finset.singleton_subset_iff.mpr hy₀, by simpa using hwy₀, ?_⟩
      have hsum := Finset.sum_sdiff (Finset.singleton_subset_iff.mpr hy₀) (f := fun y ↦ (w y : ℝ))
      simp only [Finset.sum_singleton] at hsum; have := hw y₀ hy₀; linarith
    · push Not at hex
      have haux : ∀ 𝒮 : Finset W, (∀ y ∈ 𝒮, (w y : ℝ) < Tval) → Tval ≤ ∑ y ∈ 𝒮, (w y : ℝ) →
          ∃ 𝒜 ⊆ 𝒮, Tval ≤ ∑ y ∈ 𝒜, (w y : ℝ) ∧ ∑ y ∈ 𝒜, (w y : ℝ) < 2 * Tval := by
        intro 𝒮; induction 𝒮 using Finset.induction_on with
        | empty => intro _ hle; simp at hle; linarith
        | @insert x 𝒮 hx ih =>
          intro hlt hsum
          by_cases h𝒮 : Tval ≤ ∑ y ∈ 𝒮, (w y : ℝ)
          · obtain ⟨𝒜, h𝒜sub, h𝒜1, h𝒜2⟩ := ih (fun y hy ↦ hlt y (Finset.mem_insert_of_mem hy)) h𝒮
            exact ⟨𝒜, h𝒜sub.trans (Finset.subset_insert x 𝒮), h𝒜1, h𝒜2⟩
          · push Not at h𝒮; have := hlt x (Finset.mem_insert_self x 𝒮)
            exact ⟨insert x 𝒮, Finset.Subset.rfl, hsum, by rw [Finset.sum_insert hx]; linarith⟩
      obtain ⟨𝒜, h𝒜sub, h𝒜1, h𝒜2⟩ := haux 𝒞 hex (by dsimp only [Tval]; linarith)
      have hsplit := Finset.sum_sdiff h𝒜sub (f := fun y ↦ (w y : ℝ))
      exact ⟨𝒜, h𝒜sub, h𝒜1, by dsimp only [Tval] at h𝒜2 ⊢; linarith⟩

/-- **Non-center component partition**: if `T` has no center (`1 ≤ t₁`, `500 * t₁ ≤ t₂`) and `s`
is a centroid root of `T`, then the nonsingleton components of `T - s` can be partitioned into two
sets `(𝒜, ℬ)` each containing at least `((t₂ : ℝ) - 2 * t₁) / 4` elements of `I₂`. -/
theorem noncenter_component_partition [Finite W] {t₁ t₂ : ℕ} (hT : IsUnbalancedTree T t₁ t₂)
    (ht₁ : 1 ≤ t₁) (h500 : 500 * t₁ ≤ t₂) {I₁ I₂ : Set W}
    (hBip : T.IsBipartiteWith I₁ I₂) (hc₁ : I₁.ncard = t₁) (hc₂ : I₂.ncard = t₂)
    (hno : ∀ c : W, ¬ IsTreeCenter T I₂ t₂ c) {s : W}
    (hs : ∀ y : W, T.Adj s y → (T.bridgeReachSet y s).ncard ≤ (t₁ + t₂) / 2) :
    ∃ 𝒜 ℬ : Set W,
      𝒜 ∪ ℬ = {y ∈ T.neighborSet s | 2 ≤ (T.bridgeReachSet y s).ncard} ∧
      Disjoint 𝒜 ℬ ∧
      ((t₂ : ℝ) - 2 * (t₁ : ℝ)) / 4 ≤ ((⋃ y ∈ 𝒜, T.bridgeReachSet y s ∩ I₂).ncard : ℝ) ∧
      ((t₂ : ℝ) - 2 * (t₁ : ℝ)) / 4 ≤ ((⋃ y ∈ ℬ, T.bridgeReachSet y s ∩ I₂).ncard : ℝ) := by
  classical
  have := Fintype.ofFinite W
  let nbr : Finset W := (T.neighborSet s).toFinset
  let 𝒞 : Finset W := nbr.filter fun y ↦ 2 ≤ (T.bridgeReachSet y s).ncard
  let 𝒮 : Finset W := nbr.filter fun y ↦ ¬ 2 ≤ (T.bridgeReachSet y s).ncard
  let f : W → Finset W := fun y ↦ (T.bridgeReachSet y s ∩ I₂).toFinset
  let w : W → ℕ := fun y ↦ (f y).card
  have hdisj_f : Set.PairwiseDisjoint (nbr : Set W) f := fun y₁ hy₁ y₂ hy₂ hne ↦ by
    dsimp only [Function.onFun]; rw [Set.disjoint_toFinset]
    exact (hT.isTree.pairwise_disjoint_bridgeReachSet_neighborSet s
      (i := ⟨y₁, by simpa [nbr] using hy₁⟩) (j := ⟨y₂, by simpa [nbr] using hy₂⟩)
      (fun h ↦ hne (congrArg Subtype.val h))).mono Set.inter_subset_left Set.inter_subset_left
  have hbi_all : nbr.biUnion f = (I₂ \ {s}).toFinset := by
    ext v; simp only [Finset.mem_biUnion, Set.mem_toFinset, mem_neighborSet, Set.mem_inter_iff,
      Set.mem_sdiff, Set.mem_singleton_iff, nbr, f]
    constructor
    · rintro ⟨y, hy, hvy, hv₂⟩
      exact ⟨hv₂, fun hvs ↦ (hT.isTree.isBridge_of_adj hy).notMem_bridgeReachSet_swap (hvs ▸ hvy)⟩
    · rintro ⟨hv₂, hvs⟩
      have hvc : v ∈ ({s}ᶜ : Set W) := hvs
      rw [← hT.isTree.biUnion_bridgeReachSet_neighborSet s] at hvc
      simp only [Set.mem_iUnion, mem_neighborSet] at hvc; obtain ⟨y, hy, hvy⟩ := hvc
      exact ⟨y, hy, hvy, hv₂⟩
  have hsum_all : ∑ y ∈ nbr, (w y : ℝ) = ((I₂ \ {s}).ncard : ℝ) := by
    have hnat : ∑ y ∈ nbr, w y = (I₂ \ {s}).ncard := by
      rw [← Finset.card_biUnion hdisj_f, hbi_all, Set.ncard_eq_toFinset_card']
    exact_mod_cast hnat
  have hsplit_𝒞𝒮 : ∑ y ∈ nbr, (w y : ℝ) = ∑ y ∈ 𝒞, (w y : ℝ) + ∑ y ∈ 𝒮, (w y : ℝ) :=
    (Finset.sum_filter_add_sum_filter_not nbr _ (fun y ↦ (w y : ℝ))).symm
  have h𝒮_one : ∀ y ∈ 𝒮, (T.bridgeReachSet y s).ncard = 1 := fun y hy ↦ by
    have := (Finset.mem_filter.mp hy).2
    have := (Set.ncard_pos (Set.toFinite _)).mpr ⟨y, T.self_mem_bridgeReachSet y s⟩
    omega
  have hw0 : ∀ y ∈ 𝒮, y ∉ I₂ → w y = 0 := fun y hy hy₂ ↦ by
    obtain ⟨x, hx⟩ := Set.ncard_eq_one.mp (h𝒮_one y hy)
    have heq : T.bridgeReachSet y s = {y} :=
      (Set.mem_singleton_iff.mp (hx ▸ T.self_mem_bridgeReachSet y s)) ▸ hx
    have hempty : T.bridgeReachSet y s ∩ I₂ = ∅ := by
      rw [heq]; exact Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hz, hz₂⟩ ↦ hy₂ (hz ▸ hz₂)
    change (T.bridgeReachSet y s ∩ I₂).toFinset.card = 0
    exact Finset.card_eq_zero.mpr (Set.toFinset_eq_empty.mpr hempty)
  have h𝒮_le : ∑ y ∈ 𝒮, (w y : ℝ) ≤ (t₂ : ℝ) / 4 ∧ (s ∈ I₂ → ∑ y ∈ 𝒮, (w y : ℝ) = 0) := by
    let L := (T.neighborSet s ∩ treeLeavesInPart₂ T I₂).toFinset
    have hwy_le : ∀ y ∈ 𝒮, w y ≤ 1 := fun y hy ↦ by
      have h1 := h𝒮_one y hy
      have hle : w y ≤ (T.bridgeReachSet y s).ncard := by
        dsimp only [w, f]; rw [← Set.ncard_eq_toFinset_card']
        exact Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)
      omega
    have hsum1 : ∑ y ∈ 𝒮, w y ≤ (T.neighborSet s ∩ treeLeavesInPart₂ T I₂).ncard := by
      rw [← Finset.sum_filter_add_sum_filter_not 𝒮 (· ∈ L) w]
      have hzero : ∑ y ∈ 𝒮.filter (· ∉ L), w y = 0 := Finset.sum_eq_zero fun y hy ↦ by
        obtain ⟨hy𝒮, hynot⟩ := Finset.mem_filter.mp hy
        exact hw0 y hy𝒮 fun hy₂ ↦ hynot (Set.mem_toFinset.mpr ⟨by simpa [nbr] using
          (Finset.mem_filter.mp hy𝒮).1,
          isLeaf_of_ncard_bridgeReachSet_eq_one (by simpa [nbr] using
            (Finset.mem_filter.mp hy𝒮).1) (h𝒮_one y hy𝒮), hy₂⟩)
      rw [hzero, add_zero]
      refine (Finset.sum_le_sum fun y hy ↦ hwy_le y (Finset.mem_filter.mp hy).1).trans ?_
      simp only [Finset.sum_const, smul_eq_mul, mul_one, Set.ncard_eq_toFinset_card']
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _)) |>.trans
        (by rw [Finset.filter_mem_eq_inter, Finset.univ_inter])
    have hno_s : ((T.neighborSet s ∩ treeLeavesInPart₂ T I₂).ncard : ℝ) ≤ (t₂ : ℝ) / 4 := by
      have := hno s; rw [isTreeCenter_iff] at this; exact le_of_not_gt this
    refine ⟨le_trans (by exact_mod_cast hsum1) hno_s, fun hs₂ ↦ ?_⟩
    have hzero : ∑ y ∈ 𝒮, w y = 0 := Finset.sum_eq_zero fun y hy ↦ hw0 y hy fun hy₂ ↦
      Set.disjoint_left.mp hBip.disjoint
        (hBip.symm.mem_of_mem_adj hs₂ (by simpa [nbr] using (Finset.mem_filter.mp hy).1)) hy₂
    exact_mod_cast hzero
  have hM : 3 * (t₂ : ℝ) / 4 ≤ ∑ y ∈ 𝒞, (w y : ℝ) := by
    by_cases hs₂ : s ∈ I₂
    · have h1 := Set.ncard_sdiff_add_ncard_of_subset (Set.singleton_subset_iff.mpr hs₂)
        (Set.toFinite I₂)
      rw [Set.ncard_singleton, hc₂] at h1
      have h2 : ((I₂ \ {s}).ncard : ℝ) + 1 = (t₂ : ℝ) := by exact_mod_cast h1
      have h500_nat : 500 ≤ t₂ := by omega
      have h500' : (500 : ℝ) ≤ (t₂ : ℝ) := by exact_mod_cast h500_nat
      linarith [h𝒮_le.2 hs₂]
    · rw [Set.sdiff_singleton_eq_self hs₂, hc₂] at hsum_all; linarith [h𝒮_le.1]
  have hw_le : ∀ y ∈ 𝒞, (w y : ℝ) ≤ ((t₂ : ℝ) + (t₁ : ℝ)) / 2 := fun y hy ↦ by
    have hle1 : w y ≤ (T.bridgeReachSet y s).ncard := by
      dsimp only [w, f]; rw [← Set.ncard_eq_toFinset_card']
      exact Set.ncard_le_ncard Set.inter_subset_left (Set.toFinite _)
    have hle3 : 2 * w y ≤ t₁ + t₂ := by
      have := hle1.trans (hs y (by simpa [nbr] using (Finset.mem_filter.mp hy).1)); omega
    have hreal : 2 * (w y : ℝ) ≤ (t₁ : ℝ) + (t₂ : ℝ) := by exact_mod_cast hle3
    linarith
  obtain ⟨𝒜₀, h𝒜₀sub, h𝒜₀_ge, hℬ₀_ge⟩ := exists_subset_partition_sum_ge 𝒞 w
    (Nat.cast_nonneg t₂) (Nat.cast_nonneg t₁) hM hw_le
  let ℬ₀ := 𝒞 \ 𝒜₀
  have hsum_bi : ∀ 𝒳 ⊆ 𝒞,
      ((⋃ y ∈ (𝒳 : Set W), T.bridgeReachSet y s ∩ I₂).ncard : ℝ) = ∑ y ∈ 𝒳, (w y : ℝ) := by
    intro 𝒳 h𝒳sub
    have heq : (⋃ y ∈ (𝒳 : Set W), T.bridgeReachSet y s ∩ I₂) =
        ((𝒳.biUnion f : Finset W) : Set W) := by ext v; simp [f]
    rw [heq, Set.ncard_coe_finset, Finset.card_biUnion
      (hdisj_f.subset fun y hy ↦ (Finset.mem_filter.mp (h𝒳sub hy)).1)]
    exact_mod_cast rfl
  refine ⟨(𝒜₀ : Set W), (ℬ₀ : Set W), ?_, Finset.disjoint_coe.mpr disjoint_sdiff_self_right,
    by rw [hsum_bi 𝒜₀ h𝒜₀sub]; exact h𝒜₀_ge,
    by rw [hsum_bi ℬ₀ Finset.sdiff_subset]; exact hℬ₀_ge⟩
  ext y; simp only [Set.mem_union, Finset.mem_coe, Set.mem_ofPred_eq, mem_neighborSet, ℬ₀]
  constructor
  · rintro (hy | hy)
    · have hy𝒞 := h𝒜₀sub hy
      exact ⟨by simpa [nbr] using (Finset.mem_filter.mp hy𝒞).1, (Finset.mem_filter.mp hy𝒞).2⟩
    · have hy𝒞 := Finset.sdiff_subset hy
      exact ⟨by simpa [nbr] using (Finset.mem_filter.mp hy𝒞).1, (Finset.mem_filter.mp hy𝒞).2⟩
  · rintro ⟨hsy, h2⟩; have hy𝒞 : y ∈ 𝒞 := Finset.mem_filter.mpr ⟨by simpa [nbr] using hsy, h2⟩
    by_cases hy𝒜 : y ∈ 𝒜₀
    · exact Or.inl hy𝒜
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨hy𝒞, hy𝒜⟩)

end TreeCenters

/-! ### 6. Greedy Subtree Extension Helpers -/

section GreedyExtension

/-- If `S` and `insert w S` (`w ∉ S`) both induce subtrees of a tree `T`, then `w` has a unique
neighbor in `S`. -/
theorem IsTree.exists_unique_adj_of_insert_isTree {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) {S : Set W} (hS : (T.induce S).IsTree) {w : W} (hw : w ∉ S)
    (hSw : (T.induce (insert w S)).IsTree) : ∃! p : W, p ∈ S ∧ T.Adj p w := by
  obtain ⟨⟨a₀, ha₀⟩⟩ := hS.connected.nonempty
  let q := hSw.uniquePath ⟨w, Set.mem_insert w S⟩ ⟨a₀, Set.mem_insert_of_mem w ha₀⟩
  have hq_nn : ¬ q.Nil := Walk.not_nil_of_ne fun h ↦ by
    have hwa : w = a₀ := congrArg (fun z : ↥(insert w S) ↦ z.1) h
    exact hw (hwa ▸ ha₀)
  let p : W := q.snd.1
  have hpS : p ∈ S := (Set.mem_insert_iff.mp q.snd.2).resolve_left fun h ↦
    (q.adj_snd hq_nn).ne (Subtype.ext h).symm
  have hpw : T.Adj p w := (q.adj_snd hq_nn).symm
  refine ⟨p, ⟨hpS, hpw⟩, fun p' ⟨hp'S, hp'w⟩ ↦ ?_⟩
  by_contra hne_p
  let r := hS.uniquePath ⟨p, hpS⟩ ⟨p', hp'S⟩
  let rT : T.Walk p p' := r.map (Embedding.induce (G := T) S).toHom
  have hrT : rT.IsPath := (hS.uniquePath_isPath ⟨p, hpS⟩ ⟨p', hp'S⟩).map Subtype.val_injective
  let cT : T.Walk p p' := .cons hpw (.cons hp'w.symm .nil)
  have hne_p' : p ≠ p' := Ne.symm hne_p
  have hcT : cT.IsPath := Walk.IsPath.mk' (by simp [cT, hpw.ne, hne_p', hp'w.ne.symm])
  have heq : rT = cT := Subtype.mk.inj ((hT.isAcyclic.subsingleton_path p p').elim ⟨rT, hrT⟩
    ⟨cT, hcT⟩)
  have hw_supp : w ∈ (r.map (Embedding.induce (G := T) S).toHom).support := by
    change w ∈ rT.support; rw [heq]; simp [cT]
  rw [Walk.support_map, List.mem_map] at hw_supp
  obtain ⟨x, _, rfl⟩ := hw_supp; exact hw x.2

/-- **Subtree growth chain**: any induced subtree `S₀ ⊆ S₁` of a finite tree `T` extends one
vertex at a time through induced subtrees to `S₁`, with each new vertex having a unique neighbor in
the current subtree. -/
theorem IsTree.exists_subtree_growth_chain {W : Type*} [Finite W] {T : SimpleGraph W}
    (hT : T.IsTree) {S₀ S₁ : Set W} (hS₀ : (T.induce S₀).IsTree) (hS₁ : (T.induce S₁).IsTree)
    (hsub : S₀ ⊆ S₁) :
    ∃ S : ℕ → Set W, S 0 = S₀ ∧ S (S₁.ncard - S₀.ncard) = S₁ ∧
      (∀ k ≤ S₁.ncard - S₀.ncard, (T.induce (S k)).IsTree) ∧
      (∀ k < S₁.ncard - S₀.ncard, S k ⊆ S (k + 1) ∧
        ∃ w ∉ S k, S (k + 1) = insert w (S k) ∧ ∃! p : W, p ∈ S k ∧ T.Adj p w) := by
  have := Fintype.ofFinite S₁
  let S₀' : Set S₁ := Subtype.val ⁻¹' S₀
  let iso₀ : (T.induce S₁).induce S₀' ≃g T.induce S₀ :=
    { toFun := fun x ↦ ⟨x.1.1, x.2⟩, invFun := fun x ↦ ⟨⟨x.1, hsub x.2⟩, x.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  obtain ⟨U, hU0, hUm, hUtree, hUstep⟩ :=
    hS₁.exists_monotone_subtree_chain (iso₀.isTree_iff.mpr hS₀)
  have himg0 : Subtype.val '' S₀' = S₀ := Set.ext fun w ↦
    ⟨fun ⟨_, hw, h⟩ ↦ h ▸ hw, fun hw ↦ ⟨⟨w, hsub hw⟩, hw, rfl⟩⟩
  have hcard0 : S₀'.ncard = S₀.ncard := by
    rw [← himg0, Set.ncard_image_of_injective _ Subtype.val_injective]
  have hcard1 : Fintype.card S₁ = S₁.ncard := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  let S : ℕ → Set W := fun k ↦ Subtype.val '' U k
  have hk_tree : ∀ k ≤ S₁.ncard - S₀.ncard, (T.induce (S k)).IsTree := fun k hk ↦ by
    let e : (T.induce S₁).induce (U k) ≃g T.induce (S k) :=
      { toFun := fun x ↦ ⟨x.1.1, ⟨x.1, x.2, rfl⟩⟩
        invFun := fun x ↦ ⟨x.2.choose, (x.2.choose_spec).1⟩
        left_inv := fun x ↦ Subtype.ext (Subtype.ext
          ((Classical.choose_spec (show ∃ y ∈ U k, y.1 = x.1.1 from ⟨x.1, x.2, rfl⟩)).2))
        right_inv := fun x ↦ Subtype.ext (x.2.choose_spec).2
        map_rel_iff' := fun {a b} ↦ by change T.Adj a.1.1 b.1.1 ↔ T.Adj a.1.1 b.1.1; rfl }
    exact e.isTree_iff.mp (hUtree k (by omega))
  refine ⟨S, by dsimp only [S]; rw [hU0, himg0],
    by dsimp only [S]; rw [← hcard1, ← hcard0, hUm, Set.image_univ, Subtype.range_coe],
    hk_tree, fun k hk ↦ ?_⟩
  obtain ⟨hUk_sub, hUk_card⟩ := hUstep k (by omega)
  have hSk_sub : S k ⊆ S (k + 1) := Set.image_mono hUk_sub
  have hSk_card : (S (k + 1)).ncard = (S k).ncard + 1 := by
    simp only [S, Set.ncard_image_of_injective _ Subtype.val_injective, hUk_card]
  obtain ⟨w, hw1, hw0⟩ : ∃ w ∈ S (k + 1), w ∉ S k := by
    by_contra hnone; push Not at hnone; have := Set.ncard_le_ncard hnone (Set.toFinite _); omega
  have hSk1_eq : S (k + 1) = insert w (S k) :=
    (Set.eq_of_subset_of_ncard_le (Set.insert_subset_iff.mpr ⟨hw1, hSk_sub⟩)
      (by rw [Set.ncard_insert_of_notMem hw0 (Set.toFinite _), hSk_card]) (Set.toFinite _)).symm
  exact ⟨hSk_sub, w, hw0, hSk1_eq,
    IsTree.exists_unique_adj_of_insert_isTree hT (hk_tree k hk.le) hw0
      (hSk1_eq ▸ hk_tree (k + 1) hk)⟩

/-- Extending a partial copy `φ : (T.induce S).Copy G` by one vertex `w ∉ S` adjacent in `S`
only to `p` into a fresh neighbor `v ∉ Set.range φ` of `φ p`. -/
theorem Copy.exists_extend_insert {W V : Type*} {T : SimpleGraph W} {G : SimpleGraph V}
    {S : Set W} {w p : W} (hw : w ∉ S) (hp : p ∈ S)
    (huniq : ∀ q ∈ S, T.Adj q w → q = p) (φ : (T.induce S).Copy G)
    {v : V} (hv_range : v ∉ Set.range φ) (hv_adj : G.Adj (φ ⟨p, hp⟩) v) :
    ∃ ψ : (T.induce (insert w S)).Copy G,
      (∀ x : S, ψ ⟨x.1, Set.mem_insert_of_mem w x.2⟩ = φ x) ∧ ψ ⟨w, Set.mem_insert w S⟩ = v := by
  classical
  let f : ↥(insert w S) → V := fun x ↦ if hx : x.1 ∈ S then φ ⟨x.1, hx⟩ else v
  have hf_inj : Function.Injective f := fun x y heq ↦ by
    by_cases hx : x.1 ∈ S <;> by_cases hy : y.1 ∈ S <;> simp only [f, hx, hy, ↓reduceDIte] at heq
    · exact Subtype.ext (congrArg (fun z : S ↦ z.1) (φ.injective heq))
    · exact False.elim (hv_range ⟨⟨x.1, hx⟩, heq⟩)
    · exact False.elim (hv_range ⟨⟨y.1, hy⟩, heq.symm⟩)
    · exact Subtype.ext ((Set.mem_insert_iff.mp x.2).resolve_right hx |>.trans
        ((Set.mem_insert_iff.mp y.2).resolve_right hy).symm)
  have hf_adj : ∀ {x y : ↥(insert w S)}, (T.induce (insert w S)).Adj x y →
      G.Adj (f x) (f y) := fun {x y} hxy ↦ by
    by_cases hx : x.1 ∈ S <;> by_cases hy : y.1 ∈ S <;> simp only [f, hx, hy, ↓reduceDIte]
    · exact φ.toHom.map_adj (show (T.induce S).Adj ⟨x.1, hx⟩ ⟨y.1, hy⟩ from hxy)
    · have hxy' : T.Adj x.1 w := (congrArg (T.Adj x.1)
        ((Set.mem_insert_iff.mp y.2).resolve_right hy)).mp hxy
      rw [show (⟨x.1, hx⟩ : S) = ⟨p, hp⟩ from Subtype.ext (huniq x.1 hx hxy')]; exact hv_adj
    · have hxy' : T.Adj y.1 w := (congrArg (T.Adj y.1)
        ((Set.mem_insert_iff.mp x.2).resolve_right hx)).mp (show T.Adj x.1 y.1 from hxy).symm
      rw [show (⟨y.1, hy⟩ : S) = ⟨p, hp⟩ from Subtype.ext (huniq y.1 hy hxy')]; exact hv_adj.symm
    · exact False.elim (T.ne_of_adj hxy (((Set.mem_insert_iff.mp x.2).resolve_right hx).trans
        ((Set.mem_insert_iff.mp y.2).resolve_right hy).symm))
  exact ⟨⟨⟨f, hf_adj⟩, hf_inj⟩, fun x ↦ by simp [f, x.2], by simp [f, hw]⟩

private def copyCast {W V : Type*} {T : SimpleGraph W} {G : SimpleGraph V}
    {A B : Set W} (hAB : A = B) (φ : (T.induce A).Copy G) : (T.induce B).Copy G := hAB ▸ φ

private lemma copyCast_apply {W V : Type*} {T : SimpleGraph W} {G : SimpleGraph V} {A B : Set W}
    (hAB : A = B) (φ : (T.induce A).Copy G) (x : B) : copyCast hAB φ x = φ ⟨x.1, hAB ▸ x.2⟩ := by
  subst hAB; rfl

/-- **Flexible greedy subtree extension**: given induced subtrees `S₀ ⊆ S₁` of `T`, a partial copy
`φ₀ : (T.induce S₀).Copy G`, and target sets `target : W → Set V`, if at every step `w ∈ S₁ \ S₀`
and every candidate image `u` of its neighbor `p ∈ S₁`, `G.neighborSet u ∩ target w` is larger than
the maximum number of vertices in `S₁ \ {w}` that could land in `target w`, then `φ₀` extends to
`T.induce S₁` mapping `w ∈ S₁ \ S₀` into `target w`. -/
theorem exists_extend_forest_copy_greedy {W V : Type*} [Finite W] [Finite V]
    {T : SimpleGraph W} {G : SimpleGraph V} (hT : T.IsTree)
    {S₀ S₁ : Set W} (hS₀ : (T.induce S₀).IsTree) (hS₁ : (T.induce S₁).IsTree)
    (hsub : S₀ ⊆ S₁) (φ₀ : (T.induce S₀).Copy G) (target : W → Set V)
    (hdeg : ∀ w ∈ S₁ \ S₀, ∀ p ∈ S₁, T.Adj p w →
      ∀ u : V, (∀ hp : p ∈ S₀, u = φ₀ ⟨p, hp⟩) → (p ∉ S₀ → u ∈ target p) →
        ({x : S₀ | φ₀ x ∈ target w}.ncard +
          {x ∈ (S₁ \ S₀) \ {w} | ¬ Disjoint (target x) (target w)}.ncard) <
          (G.neighborSet u ∩ target w).ncard) :
    ∃ ψ : (T.induce S₁).Copy G,
      (∀ x : S₀, ψ ⟨x.1, hsub x.2⟩ = φ₀ x) ∧ (∀ w : S₁, w.1 ∉ S₀ → ψ w ∈ target w.1) := by
  classical
  obtain ⟨S, hS0_eq, hSm_eq, _, hSk_step⟩ :=
    IsTree.exists_subtree_growth_chain hT hS₀ hS₁ hsub
  have hSk_sub : ∀ k ≤ S₁.ncard - S₀.ncard, S k ⊆ S₁ := fun k hk ↦ by
    induction hn : S₁.ncard - S₀.ncard - k generalizing k with
    | zero => rw [show k = S₁.ncard - S₀.ncard by omega, hSm_eq]
    | succ d ih => exact (hSk_step k (by omega)).1.trans (ih (k + 1) (by omega) (by omega))
  have hS0_sub : ∀ k ≤ S₁.ncard - S₀.ncard, S₀ ⊆ S k := fun k hk ↦ by
    induction k with
    | zero => rw [hS0_eq]
    | succ k ih => exact (ih (by omega)).trans (hSk_step k (by omega)).1
  have hchain : ∀ k (hk : k ≤ S₁.ncard - S₀.ncard), ∃ ψ : (T.induce (S k)).Copy G,
      (∀ x : S₀, ψ ⟨x.1, hS0_sub k hk x.2⟩ = φ₀ x) ∧
      (∀ w : S k, w.1 ∉ S₀ → ψ w ∈ target w.1) := by
    intro k; induction k with
    | zero =>
      exact fun _ ↦ ⟨copyCast hS0_eq.symm φ₀, fun x ↦ by simp [copyCast_apply],
        fun w hw ↦ False.elim (hw (hS0_eq ▸ w.2))⟩
    | succ k ih =>
      intro hk; have hklt : k < S₁.ncard - S₀.ncard := by omega
      obtain ⟨φ, hφ₀, hφt⟩ := ih hklt.le
      obtain ⟨_, w, hw_not, hSk1_eq, p, ⟨hpS, hpw⟩, hp_uniq⟩ := hSk_step k hklt
      have hwS₁ : w ∈ S₁ := hSk_sub (k + 1) hk (hSk1_eq ▸ Set.mem_insert w (S k))
      have hw_not₀ : w ∉ S₀ := fun h ↦ hw_not (hS0_sub k hklt.le h)
      have hdeg_w := hdeg w ⟨hwS₁, hw_not₀⟩ p (hSk_sub k hklt.le hpS) hpw (φ ⟨p, hpS⟩)
        (fun hp ↦ hφ₀ ⟨p, hp⟩) (fun hp ↦ hφt ⟨p, hpS⟩ hp)
      have hused_le : (Set.range φ ∩ target w).ncard ≤ {x : S₀ | φ₀ x ∈ target w}.ncard +
          {x ∈ (S₁ \ S₀) \ {w} | ¬ Disjoint (target x) (target w)}.ncard := by
        let A₀ : Set S₀ := {x : S₀ | φ₀ x ∈ target w}
        let A₁ : Set W := {x ∈ (S₁ \ S₀) \ {w} | ¬ Disjoint (target x) (target w)}
        have hsub_rng : Set.range φ ∩ target w ⊆ (fun x : S₀ ↦ φ₀ x) '' A₀ ∪
            ((fun x : ↥(S k \ S₀) ↦ φ ⟨x.1, x.2.1⟩) '' {x : ↥(S k \ S₀) | x.1 ∈ A₁}) := by
          rintro v ⟨⟨y, rfl⟩, hvw⟩
          by_cases hy₀ : y.1 ∈ S₀
          · exact Or.inl ⟨⟨y.1, hy₀⟩,
              by dsimp [A₀]; rw [← hφ₀ ⟨y.1, hy₀⟩]; exact hvw, (hφ₀ ⟨y.1, hy₀⟩).symm⟩
          · exact Or.inr ⟨⟨y.1, y.2, hy₀⟩,
              ⟨⟨⟨hSk_sub k hklt.le y.2, hy₀⟩, fun heq ↦ hw_not (heq ▸ y.2)⟩,
                Set.not_disjoint_iff.mpr ⟨φ y, hφt y hy₀, hvw⟩⟩, rfl⟩
        have hA₁ : ((fun x : ↥(S k \ S₀) ↦ φ ⟨x.1, x.2.1⟩) ''
            {x : ↥(S k \ S₀) | x.1 ∈ A₁}).ncard ≤ A₁.ncard := by
          refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
          rw [← Set.ncard_image_of_injective _ (Subtype.val_injective :
            Function.Injective fun x : ↥(S k \ S₀) ↦ x.1)]
          exact Set.ncard_le_ncard (fun x ⟨y, hy, heq⟩ ↦ heq ▸ hy) (Set.toFinite _)
        exact (Set.ncard_le_ncard hsub_rng (Set.toFinite _)).trans
          ((Set.ncard_union_le _ _).trans (add_le_add (Set.ncard_image_le (Set.toFinite _)) hA₁))
      have hnonempty : ((G.neighborSet (φ ⟨p, hpS⟩) ∩ target w) \ Set.range φ).Nonempty := by
        rw [← Set.ncard_pos (Set.toFinite _)]
        have hsplit := Set.ncard_sdiff_add_ncard_of_subset
          (Set.inter_subset_left : (G.neighborSet (φ ⟨p, hpS⟩) ∩ target w) ∩ Set.range φ ⊆
            G.neighborSet (φ ⟨p, hpS⟩) ∩ target w) (Set.toFinite _)
        rw [show (G.neighborSet (φ ⟨p, hpS⟩) ∩ target w) \
          ((G.neighborSet (φ ⟨p, hpS⟩) ∩ target w) ∩ Set.range φ) =
          (G.neighborSet (φ ⟨p, hpS⟩) ∩ target w) \ Set.range φ from by ext; simp] at hsplit
        have := Set.ncard_le_ncard (fun _ ⟨⟨_, ht⟩, hr⟩ ↦ ⟨hr, ht⟩ :
          (G.neighborSet (φ ⟨p, hpS⟩) ∩ target w) ∩ Set.range φ ≤ Set.range φ ∩ target w)
          (Set.toFinite _)
        omega
      obtain ⟨v, ⟨huv, hv_tgt⟩, hv_rng⟩ := hnonempty
      obtain ⟨ψ, hψ_ext, hψ_w⟩ := Copy.exists_extend_insert hw_not hpS
        (fun q hq hqw ↦ hp_uniq q ⟨hq, hqw⟩) φ hv_rng huv
      refine ⟨copyCast hSk1_eq.symm ψ,
        fun x ↦ by rw [copyCast_apply, hψ_ext ⟨x.1, hS0_sub k hklt.le x.2⟩, hφ₀ x], fun x hx ↦ ?_⟩
      rw [copyCast_apply]
      rcases Set.mem_insert_iff.mp (show x.1 ∈ insert w (S k) from hSk1_eq ▸ x.2) with hxw | hxS
      · rw [show ∀ h1 : x.1 ∈ insert w (S k), ψ ⟨x.1, h1⟩ = v from fun _ ↦
          (congrArg ψ (Subtype.ext hxw)).trans hψ_w, hxw]; exact hv_tgt
      · rw [show ∀ h1 : x.1 ∈ insert w (S k), ψ ⟨x.1, h1⟩ = φ ⟨x.1, hxS⟩ from fun _ ↦
          hψ_ext ⟨x.1, hxS⟩]; exact hφt ⟨x.1, hxS⟩ hx
  obtain ⟨ψ, hψ₀, hψt⟩ := hchain (S₁.ncard - S₀.ncard) le_rfl
  exact ⟨copyCast hSm_eq ψ, fun x ↦ by rw [copyCast_apply, hψ₀ x],
    fun w hw ↦ by rw [copyCast_apply]; exact hψt ⟨w.1, hSm_eq.symm ▸ w.2⟩ hw⟩

private lemma ncard_target_overlap_lt {W V : Type*} [Finite W] {T : SimpleGraph W}
    {G : SimpleGraph V} {S₀ S₁ J : Set W} (hsub : S₀ ⊆ S₁) (φ₀ : (T.induce S₀).Copy G)
    (target : W → Set V) (C : Set V) (hJC : ∀ x : S₀, φ₀ x ∈ C → x.1 ∈ J)
    (hJt : ∀ x, ¬ Disjoint (target x) C → x ∈ J) {w : W} (hwS₁ : w ∈ S₁) (hw₀ : w ∉ S₀)
    (hwJ : w ∈ J) : {x : S₀ | φ₀ x ∈ C}.ncard +
      {x ∈ (S₁ \ S₀) \ {w} | ¬ Disjoint (target x) C}.ncard < (S₁ ∩ J).ncard := by
  have hsubJ : Subtype.val '' {x : S₀ | φ₀ x ∈ C} ∪
      {x ∈ (S₁ \ S₀) \ {w} | ¬ Disjoint (target x) C} ⊆ (S₁ ∩ J) \ {w} := by
    rintro x (⟨y, hy, rfl⟩ | ⟨⟨⟨hxS₁, _⟩, hxw⟩, hnd⟩)
    · exact ⟨⟨hsub y.2, hJC y hy⟩, fun h ↦ hw₀ (h ▸ y.2)⟩
    · exact ⟨⟨hxS₁, hJt x hnd⟩, hxw⟩
  have hdisj : Disjoint (Subtype.val '' {x : S₀ | φ₀ x ∈ C})
      {x ∈ (S₁ \ S₀) \ {w} | ¬ Disjoint (target x) C} :=
    Set.disjoint_left.mpr fun x ⟨y, _, hy⟩ hmem ↦ hmem.1.1.2 (hy ▸ y.2)
  have h1 := Set.ncard_le_ncard hsubJ (Set.toFinite _)
  rw [Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _),
    Set.ncard_image_of_injective _ Subtype.val_injective] at h1
  have h2 := Set.ncard_sdiff_add_ncard_of_subset
    (Set.singleton_subset_iff.mpr (show w ∈ S₁ ∩ J from ⟨hwS₁, hwJ⟩)) (Set.toFinite (S₁ ∩ J))
  rw [Set.ncard_singleton] at h2; omega

/-- Bipartite specialization of `exists_extend_forest_copy_greedy`: extends a partial copy `φ₀`
of `T.induce S₀` mapping `S₀ ∩ I₁ → A` and `S₀ ∩ I₂ → B` to `T.induce S₁` when every vertex in
`A` (resp. `B`) has enough neighbors in `B` (resp. `A`). -/
theorem exists_extend_tree_copy_bipartite_greedy {W V : Type*} [Finite W] [Finite V]
    {T : SimpleGraph W} {G : SimpleGraph V} (hT : T.IsTree) {I₁ I₂ : Set W}
    (hBip : T.IsBipartiteWith I₁ I₂) (hcov : I₁ ∪ I₂ = Set.univ)
    {S₀ S₁ : Set W} (hS₀ : (T.induce S₀).IsTree) (hS₁ : (T.induce S₁).IsTree)
    (hsub : S₀ ⊆ S₁) (φ₀ : (T.induce S₀).Copy G) {A B : Set V} (hdisjAB : Disjoint A B)
    (hφ₀₁ : ∀ x : S₀, x.1 ∈ I₁ → φ₀ x ∈ A) (hφ₀₂ : ∀ x : S₀, x.1 ∈ I₂ → φ₀ x ∈ B)
    (hA : ∀ a ∈ A, (S₁ ∩ I₂).ncard ≤ (G.neighborSet a ∩ B).ncard)
    (hB : ∀ b ∈ B, (S₁ ∩ I₁).ncard ≤ (G.neighborSet b ∩ A).ncard) :
    ∃ ψ : (T.induce S₁).Copy G,
      (∀ x : S₀, ψ ⟨x.1, hsub x.2⟩ = φ₀ x) ∧
      (∀ w : S₁, w.1 ∈ I₁ → ψ w ∈ A) ∧ (∀ w : S₁, w.1 ∈ I₂ → ψ w ∈ B) := by
  classical
  let target : W → Set V := fun w ↦ if w ∈ I₁ then A else B
  have htarget₁ : ∀ {w}, w ∈ I₁ → target w = A := fun hw ↦ by simp [target, hw]
  have htarget₂ : ∀ {w}, w ∈ I₂ → target w = B := fun hw ↦ by
    simp [target, Set.disjoint_right.mp hBip.disjoint hw]
  obtain ⟨ψ, hψ₀, hψt⟩ := exists_extend_forest_copy_greedy hT hS₀ hS₁ hsub φ₀ target
    (fun w ⟨hwS₁, hw₀⟩ p _ hpw u hu₀ hu_not ↦ by
      rcases Set.eq_univ_iff_forall.mp hcov w with hw₁ | hw₂
      · have hp₂ : p ∈ I₂ := hBip.mem_of_mem_adj hw₁ hpw.symm
        have huB : u ∈ B := by
          by_cases hp₀ : p ∈ S₀
          · rw [hu₀ hp₀]; exact hφ₀₂ ⟨p, hp₀⟩ hp₂
          · rw [← htarget₂ hp₂]; exact hu_not hp₀
        rw [htarget₁ hw₁]
        exact (ncard_target_overlap_lt hsub φ₀ target A
          (fun x hx ↦ (Set.eq_univ_iff_forall.mp hcov x.1).resolve_right fun hx₂ ↦
            Set.disjoint_left.mp hdisjAB hx (hφ₀₂ x hx₂))
          (fun x hnd ↦ (Set.eq_univ_iff_forall.mp hcov x).resolve_right fun hx₂ ↦
            hnd (by rw [htarget₂ hx₂]; exact hdisjAB.symm)) hwS₁ hw₀ hw₁).trans_le (hB u huB)
      · have hp₁ : p ∈ I₁ := hBip.symm.mem_of_mem_adj hw₂ hpw.symm
        have huA : u ∈ A := by
          by_cases hp₀ : p ∈ S₀
          · rw [hu₀ hp₀]; exact hφ₀₁ ⟨p, hp₀⟩ hp₁
          · rw [← htarget₁ hp₁]; exact hu_not hp₀
        rw [htarget₂ hw₂]
        exact (ncard_target_overlap_lt hsub φ₀ target B
          (fun x hx ↦ (Set.eq_univ_iff_forall.mp hcov x.1).resolve_left fun hx₁ ↦
            Set.disjoint_left.mp hdisjAB (hφ₀₁ x hx₁) hx)
          (fun x hnd ↦ (Set.eq_univ_iff_forall.mp hcov x).resolve_left fun hx₁ ↦
            hnd (by rw [htarget₁ hx₁]; exact hdisjAB)) hwS₁ hw₀ hw₂).trans_le (hA u huA))
  refine ⟨ψ, hψ₀, fun w hw₁ ↦ ?_, fun w hw₂ ↦ ?_⟩
  · by_cases hw₀ : w.1 ∈ S₀
    · rw [show w = ⟨w.1, hsub hw₀⟩ from rfl, hψ₀ ⟨w.1, hw₀⟩]; exact hφ₀₁ ⟨w.1, hw₀⟩ hw₁
    · simpa only [htarget₁ hw₁] using hψt w hw₀
  · by_cases hw₀ : w.1 ∈ S₀
    · rw [show w = ⟨w.1, hsub hw₀⟩ from rfl, hψ₀ ⟨w.1, hw₀⟩]; exact hφ₀₂ ⟨w.1, hw₀⟩ hw₂
    · simpa only [htarget₂ hw₂] using hψt w hw₀

/-- Non-bipartite specialization of `exists_extend_forest_copy_greedy`: extends a partial copy
`φ₀` of `T.induce S₀` inside `U ⊆ V` to `T.induce S₁` when every vertex of `U` has at least
`S₁.ncard` neighbors in `U`. -/
theorem exists_extend_tree_copy_minDegree_greedy {W V : Type*} [Finite W] [Finite V]
    {T : SimpleGraph W} {G : SimpleGraph V} (hT : T.IsTree) {S₀ S₁ : Set W}
    (hS₀ : (T.induce S₀).IsTree) (hS₁ : (T.induce S₁).IsTree) (hsub : S₀ ⊆ S₁)
    (φ₀ : (T.induce S₀).Copy G) {U : Set V} (hφ₀ : ∀ x : S₀, φ₀ x ∈ U)
    (hU : ∀ u ∈ U, S₁.ncard ≤ (G.neighborSet u ∩ U).ncard) :
    ∃ ψ : (T.induce S₁).Copy G,
      (∀ x : S₀, ψ ⟨x.1, hsub x.2⟩ = φ₀ x) ∧ (∀ w : S₁, ψ w ∈ U) := by
  classical
  obtain ⟨ψ, hψ₀, hψt⟩ := exists_extend_forest_copy_greedy hT hS₀ hS₁ hsub φ₀ (fun _ ↦ U)
    (fun w ⟨hwS₁, hw₀⟩ p _ _ u hu₀ hu_not ↦ by
      have huU : u ∈ U := if hp₀ : p ∈ S₀ then hu₀ hp₀ ▸ hφ₀ ⟨p, hp₀⟩ else hu_not hp₀
      have hlt := ncard_target_overlap_lt hsub φ₀ (fun _ ↦ U) U (fun x _ ↦ Set.mem_univ x.1)
        (fun x _ ↦ Set.mem_univ x) hwS₁ hw₀ (Set.mem_univ w)
      rw [Set.inter_univ] at hlt; exact hlt.trans_le (hU u huU))
  exact ⟨ψ, hψ₀, fun w ↦ if hw₀ : w.1 ∈ S₀ then by
    rw [show w = ⟨w.1, hsub hw₀⟩ from rfl, hψ₀ ⟨w.1, hw₀⟩]; exact hφ₀ ⟨w.1, hw₀⟩ else hψt w hw₀⟩

/-- Inserting any subset of neighbors of `c` around `c` yields an induced subtree of `T`. -/
theorem IsTree.isTree_induce_insert_subset_neighborSet {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) (c : W) {A : Set W} (hA : A ⊆ T.neighborSet c) :
    (T.induce (insert c A)).IsTree := by
  refine ⟨⟨fun ⟨x, hx⟩ ⟨y, hy⟩ ↦ ?_⟩, hT.isAcyclic.induce _⟩
  have hrc : ∀ z (hz : z ∈ insert c A),
      (T.induce (insert c A)).Reachable ⟨c, Set.mem_insert c A⟩ ⟨z, hz⟩ := fun z hz ↦ by
    rcases Set.mem_insert_iff.mp hz with rfl | hzA; · exact Reachable.refl _
    exact Adj.reachable (hA hzA)
  exact (hrc x hx).symm.trans (hrc y hy)

/-- Taking the union of bridge components attached to `s` indexed by `𝒜 ⊆ T.neighborSet s`
together with `s` yields an induced subtree of `T`. -/
theorem IsTree.isTree_induce_insert_biUnion_bridgeReachSet {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) (s : W) {𝒜 : Set W} (h𝒜 : 𝒜 ⊆ T.neighborSet s) :
    (T.induce (insert s (⋃ y ∈ 𝒜, T.bridgeReachSet y s))).IsTree := by
  let U := insert s (⋃ y ∈ 𝒜, T.bridgeReachSet y s)
  refine ⟨⟨fun ⟨x, hx⟩ ⟨z, hz⟩ ↦ ?_⟩, hT.isAcyclic.induce _⟩
  have hrc : ∀ v (hv : v ∈ U), (T.induce U).Reachable ⟨s, Set.mem_insert s _⟩ ⟨v, hv⟩ := by
    intro v hv; rcases Set.mem_insert_iff.mp hv with rfl | hvU; · exact Reachable.refl _
    simp only [Set.mem_iUnion, exists_prop] at hvU; obtain ⟨y, hy𝒜, hvy⟩ := hvU
    have hsub : T.bridgeReachSet y s ⊆ U :=
      fun w hw ↦ Set.mem_insert_of_mem s (Set.mem_biUnion hy𝒜 hw)
    have hreach_y := (hT.isTree_induce_bridgeReachSet y s).connected
      ⟨y, T.self_mem_bridgeReachSet y s⟩ ⟨v, hvy⟩
    have hsyU : (T.induce U).Adj ⟨s, Set.mem_insert s _⟩
        ⟨y, hsub (T.self_mem_bridgeReachSet y s)⟩ := h𝒜 hy𝒜
    exact hsyU.reachable.trans (hreach_y.map (⟨fun w ↦ ⟨w.1, hsub w.2⟩, fun h ↦ h⟩ :
      T.induce (T.bridgeReachSet y s) →g T.induce U))
  exact (hrc x hx).symm.trans (hrc z hz)

end GreedyExtension

end Papers.arxiv_2606_11410
