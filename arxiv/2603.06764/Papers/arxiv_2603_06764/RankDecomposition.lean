module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fedor Kuyanov, Aleks Kissinger, "Efficient
   Classical Simulation of Low-Rank-Width Quantum Circuits Using ZX-Calculus", arXiv:2603.06764,
   https://arxiv.org/abs/2603.06764. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Frontier.Layouts.Carving.Decompositions
public import PaperLib.Combinatorics.StructuralDecomposition.CutRank
public import PaperLib.Combinatorics.StructuralDecomposition.RankLayout

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Branch-Decompositions, Rank-Decompositions, Linear Decompositions, and Flops

Formalization of Section 2.3, the `flops(T)` cost functional of
Proposition `sim-proposition` (`\label{sim-proposition}`, `main.tex:228-235`), and the general and
linear width bounds of Corollaries `general-decomp-corollary` and `linear-decomp-corollary`
(`main.tex:311-327`) of Fedor Kuyanov and Aleks Kissinger, *Efficient Classical Simulation of
Low-Rank-Width Quantum Circuits Using ZX-Calculus* (`arXiv:2603.06764`), under standard Lean axioms.

This module builds directly on upstream `PaperLib.Combinatorics.StructuralDecomposition.CutRank`
(`SimpleGraph.cutRank`, `SimpleGraph.cutRank_union_add_inter_le`, `SimpleGraph.cutRank_compl_set`),
`PaperLib.Combinatorics.StructuralDecomposition.RankLayout` (`SimpleGraph.treeEdgeSide`,
`SimpleGraph.IsRankLayout`, `SimpleGraph.rankwidth`), and
`CslibFrontier.Computability.Circuit.Frontier.Layouts.Carving.Decompositions`
(`Cslib.Circuits.Frontier.Carving.SubcubicLeafTree`, `Cslib.Circuits.Frontier.Carving.BinTree`).

## Main definitions

* `Papers.arxiv_2603_06764.BranchDecomposition`: unrooted tree with every non-leaf of degree `3`
  and a bijection from ground set `M` to its leaves (`main.tex:142-144`).
* `Papers.arxiv_2603_06764.RankDecomposition`: a branch-decomposition on the vertex set `V` of a
  simple graph `G`, equipped with `cutSet`, `edgeCutRank`, `width`, `nodeWeight` (`w_v`), `flops`,
  and `IsLinear` (`main.tex:152-171`, `main.tex:228-235`).
* `Papers.arxiv_2603_06764.prefixSet`, `Papers.arxiv_2603_06764.prefixCutRank`,
  `Papers.arxiv_2603_06764.linearWidth`, `Papers.arxiv_2603_06764.linearBinTree`:
  permutation-based linear rank-decompositions.
* `Papers.arxiv_2603_06764.treeNodeWeight`, `Papers.arxiv_2603_06764.treeFlops`: rooted
  `BinTree` cut-rank weights and flops functional.

## Main results

* `Papers.arxiv_2603_06764.RankDecomposition.rankwidth_le_width`: every rank-decomposition upper
  bounds `SimpleGraph.rankwidth`.
* `Papers.arxiv_2603_06764.RankDecomposition.flops_le_general`:
  `D.flops ≤ (2 * Fintype.card V) * 4 ^ D.width`.
* `Papers.arxiv_2603_06764.RankDecomposition.IsLinear.flops_le_linear`:
  for linear `D`, `D.flops ≤ 4 * Fintype.card V * 2 ^ D.width`.
* `Papers.arxiv_2603_06764.RankDecomposition.exists_rootedBinTree`: rooting `D` at an edge
  produces a partitioning `BinTree V` with `treeFlops G t ≤ 2 * D.flops`.
* `Papers.arxiv_2603_06764.exists_linear_rankDecomposition_of_perm`: any vertex permutation `p`
  yields a linear `RankDecomposition` of width `linearWidth G p`.
-/

public section

namespace Papers.arxiv_2603_06764

open Cslib.Circuits.Frontier.Carving

/-! ### Branch-decompositions and rank-decompositions (Section 2.3) -/

/-- A **branch-decomposition** `(T, L)` of a ground set `M` (Definition, `main.tex:142-144`):
an unrooted tree `T` on vertex set `I` in which every non-leaf node has degree exactly `3`,
together with a bijection `leaf : M ≃ {t : I // deg(t) ≤ 1}` onto its leaves. -/
structure BranchDecomposition (M : Type*) (I : Type*) extends SubcubicLeafTree M I where
  /-- Every non-leaf node has degree exactly `3`. -/
  nonleaf_degree_three : ∀ t : I, 1 < (tree.neighborSet t).ncard → (tree.neighborSet t).ncard = 3

namespace BranchDecomposition

variable {M I : Type*}

/-- Every vertex of a `BranchDecomposition` has degree at most `1` or equal to `3`. -/
theorem degree_le_one_or_eq_three (D : BranchDecomposition M I) (t : I) :
    (D.tree.neighborSet t).ncard ≤ 1 ∨ (D.tree.neighborSet t).ncard = 3 := by
  by_cases h : (D.tree.neighborSet t).ncard ≤ 1
  · exact Or.inl h
  · exact Or.inr (D.nonleaf_degree_three t (Nat.lt_of_not_ge h))

/-- The subset of ground elements `M` lying on the `u`-side of edge `(u, v)` in `D.tree`, defined
via `PaperLib`'s `SimpleGraph.treeEdgeSide`. -/
def edgeSide (D : BranchDecomposition M I) (u v : I) : Set M :=
  (fun m => (D.leaf m).1) ⁻¹' D.tree.treeEdgeSide u v

theorem mem_edgeSide_iff (D : BranchDecomposition M I) {u v : I} {m : M} :
    m ∈ D.edgeSide u v ↔ (D.leaf m).1 ∈ D.tree.treeEdgeSide u v :=
  Iff.rfl

theorem edgeSide_compl_of_adj (D : BranchDecomposition M I) {u v : I} (huv : D.tree.Adj u v) :
    D.edgeSide v u = (D.edgeSide u v)ᶜ := by
  ext m
  simp only [mem_edgeSide_iff, Set.mem_compl_iff]
  rw [← D.isTree.compl_treeEdgeSide huv, Set.mem_compl_iff]

/-- Every `BranchDecomposition` yields a `PaperLib` `SimpleGraph.IsRankLayout` on finite `I`. -/
theorem toIsRankLayout [Finite I] (D : BranchDecomposition M I) :
    SimpleGraph.IsRankLayout D.tree (fun m => (D.leaf m).1) :=
  ⟨⟨inferInstance, D.isTree, D.degree_le_three⟩,
    fun _ _ h => D.leaf.injective (Subtype.ext h),
    fun m => (D.leaf m).2⟩

private lemma card_vertices_eq_of_ge_two [Fintype M] [Fintype I]
    (D : BranchDecomposition M I) (hI_ge2 : 2 ≤ Fintype.card I) :
    Fintype.card I = 2 * Fintype.card M - 2 ∧ 2 ≤ Fintype.card M := by
  classical
  have hpos_deg : ∀ t : I, 1 ≤ D.tree.degree t := fun t => by
    have : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
    obtain ⟨w, hw⟩ := D.isTree.connected.preconnected.exists_adj_of_nontrivial t
    have hmem : w ∈ D.tree.neighborFinset t := (D.tree.mem_neighborFinset t w).mpr hw
    exact Finset.one_le_card.mpr ⟨w, hmem⟩
  have hncard_eq_deg : ∀ t : I, (D.tree.neighborSet t).ncard = D.tree.degree t := fun t => by
    rw [← SimpleGraph.card_neighborSet_eq_degree, Set.fintypeCard_eq_ncard]
  let L : Finset I := Finset.univ.filter fun t => (D.tree.neighborSet t).ncard ≤ 1
  let N : Finset I := Finset.univ.filter fun t => ¬ (D.tree.neighborSet t).ncard ≤ 1
  have hL_card : L.card = Fintype.card M := by
    rw [← Fintype.card_subtype]
    exact (Fintype.card_congr D.leaf).symm
  have hLN_card : L.card + N.card = Fintype.card I := by
    simpa [L, N] using Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset I))
      (p := fun t => (D.tree.neighborSet t).ncard ≤ 1)
  have hsum_deg : ∑ t : I, D.tree.degree t = L.card + 3 * N.card := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun t : I => (D.tree.neighborSet t).ncard ≤ 1)]
    have hL_sum : ∑ t ∈ L, D.tree.degree t = L.card := by
      have h1 : ∀ t ∈ L, D.tree.degree t = 1 := fun t ht => by
        have hle := (Finset.mem_filter.mp ht).2
        rw [hncard_eq_deg] at hle
        have hge := hpos_deg t
        omega
      rw [Finset.sum_congr rfl h1, Finset.sum_const, smul_eq_mul, mul_one]
    have hN_sum : ∑ t ∈ N, D.tree.degree t = 3 * N.card := by
      have h3 : ∀ t ∈ N, D.tree.degree t = 3 := fun t ht => by
        have hgt := Nat.lt_of_not_ge (Finset.mem_filter.mp ht).2
        rw [← hncard_eq_deg]
        exact D.nonleaf_degree_three t hgt
      rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul, mul_comm]
    exact congrArg₂ (· + ·) hL_sum hN_sum
  have hhand := D.tree.sum_degrees_eq_twice_card_edges
  have htree := D.isTree.card_edgeFinset
  omega

/-- Vertex-count identity for a finite branch-decomposition: if `2 ≤ |M|`, then `|I| = 2|M| - 2`. -/
theorem card_vertices_eq_two_mul_sub_two [Fintype M] [Fintype I]
    (D : BranchDecomposition M I) (hM : 2 ≤ Fintype.card M) :
    Fintype.card I = 2 * Fintype.card M - 2 := by
  have hI_ge2 : 2 ≤ Fintype.card I := by
    calc 2 ≤ Fintype.card M := hM
      _ = Fintype.card {t : I // (D.tree.neighborSet t).ncard ≤ 1} := Fintype.card_congr D.leaf
      _ ≤ Fintype.card I := Fintype.card_subtype_le _
  exact (D.card_vertices_eq_of_ge_two hI_ge2).1

/-- For any finite branch-decomposition, `|I| ≤ 2|M|`. -/
theorem card_vertices_le_two_mul [Fintype M] [Fintype I]
    (D : BranchDecomposition M I) :
    Fintype.card I ≤ 2 * Fintype.card M := by
  classical
  by_cases hI : 2 ≤ Fintype.card I
  · have ⟨h1, h2⟩ := D.card_vertices_eq_of_ge_two hI
    omega
  · have hI_pos : 1 ≤ Fintype.card I := by
      obtain ⟨x⟩ := D.isTree.connected.nonempty
      exact Fintype.card_pos_iff.mpr ⟨x⟩
    have hsub : Subsingleton I := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    obtain ⟨x⟩ := D.isTree.connected.nonempty
    have hdeg0 : (D.tree.neighborSet x).ncard ≤ 1 := by
      have hemp : D.tree.neighborSet x = ∅ := by
        ext y; simp only [SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
        intro hadj; exact hadj.ne (Subsingleton.elim x y)
      rw [hemp]; simp
    have hM1 : Fintype.card M = 1 := by
      rw [Fintype.card_congr D.leaf]
      have : Unique {t : I // (D.tree.neighborSet t).ncard ≤ 1} :=
        { default := ⟨x, hdeg0⟩
          uniq := fun ⟨y, _⟩ => Subtype.ext (Subsingleton.elim y x) }
      exact Fintype.card_unique
    omega

end BranchDecomposition

/-- A **rank-decomposition** of a simple graph `G` on `V` (Definition, `main.tex:152-154`):
a branch-decomposition with ground set `V`. -/
structure RankDecomposition {V : Type*} (G : SimpleGraph V) (I : Type*) extends
    BranchDecomposition V I

namespace RankDecomposition

variable {V I : Type*} {G : SimpleGraph V}

/-- The cut-rank `ρ_{u, v} := ρ_G(X)` assigned to an edge `(u, v)` of a rank-decomposition, where
`X` is the set of leaves in the component of `u` after deleting `(u, v)` (`main.tex:153`). -/
noncomputable def edgeCutRank (D : RankDecomposition G I) (u v : I) : ℕ :=
  G.cutRank (D.edgeSide u v)

/-- Symmetry of `edgeCutRank` along edges of `D.tree`. -/
theorem edgeCutRank_symm [Finite V] (D : RankDecomposition G I) {u v : I}
    (huv : D.tree.Adj u v) : D.edgeCutRank v u = D.edgeCutRank u v := by
  unfold edgeCutRank
  rw [D.edgeSide_compl_of_adj huv, G.cutRank_compl_set]

/-- The **width** of a rank-decomposition `D`: the maximum cut-rank `ρ_{u, v}` over all edges
`(u, v)` of `D.tree` (`main.tex:153-154`). -/
noncomputable def width [Fintype I] (D : RankDecomposition G I) : ℕ :=
  let _ := Classical.decRel D.tree.Adj
  (Finset.univ.filter fun p : I × I => D.tree.Adj p.1 p.2).sup fun p => D.edgeCutRank p.1 p.2

theorem width_le_iff [Fintype I] (D : RankDecomposition G I) {k : ℕ} :
    D.width ≤ k ↔ ∀ u v, D.tree.Adj u v → D.edgeCutRank u v ≤ k := by
  let _ := Classical.decRel D.tree.Adj
  unfold width
  dsimp only
  rw [Finset.sup_le_iff]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.forall]

theorem edgeCutRank_le_width [Fintype I] (D : RankDecomposition G I) {u v : I}
    (huv : D.tree.Adj u v) : D.edgeCutRank u v ≤ D.width :=
  (D.width_le_iff.mp le_rfl) u v huv

/-- Every rank-decomposition `D` of `G` witnesses `G.rankwidth ≤ D.width` (Definition of
rank-width, `main.tex:156-158`, bridging to `PaperLib`'s `SimpleGraph.rankwidth`). -/
theorem rankwidth_le_width [Finite V] [Fintype I] (D : RankDecomposition G I) :
    G.rankwidth ≤ D.width := by
  rw [SimpleGraph.rankwidth_le_iff]
  exact SimpleGraph.HasRankwidthLe.of_finite D.toBranchDecomposition.toIsRankLayout
    fun _ _ huv => D.edgeCutRank_le_width huv

/-- Leaf edges have cut-rank at most `1`. -/
theorem edgeCutRank_le_one_of_leaf [Finite V] [Finite I] (D : RankDecomposition G I) {u v : I}
    (huv : D.tree.Adj u v) (hu : (D.tree.neighborSet u).ncard ≤ 1) :
    D.edgeCutRank u v ≤ 1 := by
  have hside_sub : D.tree.treeEdgeSide u v ⊆ {u} := by
    rw [D.isTree.treeEdgeSide_eq_singleton_union_biUnion huv]
    have hemp : D.tree.neighborSet u \ {v} = ∅ := by
      ext c
      simp only [Set.mem_sdiff, SimpleGraph.mem_neighborSet, Set.mem_singleton_iff,
        Set.mem_empty_iff_false, iff_false, not_and, not_not]
      intro huc
      have hsub1 : (D.tree.neighborSet u).Subsingleton :=
        Set.encard_le_one_iff_subsingleton.mp
          ((Set.coe_ncard_eq_encard _).symm.le.trans (WithTop.coe_le_coe.mpr hu))
      exact hsub1 huc huv
    simp [hemp]
  have hcut_sub : D.edgeSide u v ⊆ {D.leaf.symm ⟨u, hu⟩} := by
    intro a ha
    have hua : (D.leaf a).1 = u := Set.mem_singleton_iff.mp (hside_sub ha)
    exact Set.mem_singleton_iff.mpr (D.leaf.eq_symm_apply.mpr (Subtype.ext hua))
  unfold edgeCutRank
  exact (G.cutRank_le_ncard _).trans ((Set.ncard_le_ncard hcut_sub).trans (by simp))

/-- The node exponent `w_v` in Proposition `sim-proposition` (`main.tex:230-235`):
`min(ρ_{v, u₁} + ρ_{v, u₂}, ρ_{v, u₁} + ρ_{v, u₃}, ρ_{v, u₂} + ρ_{v, u₃})` when
`N_T(v) = {u₁, u₂, u₃}`, and `0` when `|N_T(v)| ≤ 1`. Expressed canonically without neighbor
ordering as `(∑ u ∈ N_T(v), ρ_{v, u}) - max_{u ∈ N_T(v)} ρ_{v, u}`. -/
noncomputable def nodeWeight [Fintype I] (D : RankDecomposition G I) (v : I) : ℕ :=
  let _ := Classical.decRel D.tree.Adj
  (∑ u ∈ D.tree.neighborFinset v, D.edgeCutRank v u) -
    (D.tree.neighborFinset v).sup (D.edgeCutRank v)

/-- For any leaf `v` (`|N_T(v)| ≤ 1`), `D.nodeWeight v = 0` (`main.tex:233`). -/
theorem nodeWeight_eq_zero_of_leaf [Fintype I] (D : RankDecomposition G I) {v : I}
    (hv : (D.tree.neighborSet v).ncard ≤ 1) : D.nodeWeight v = 0 := by
  let _ := Classical.decRel D.tree.Adj
  have : Nonempty I := ⟨v⟩
  unfold nodeWeight
  dsimp only
  have hcard : (D.tree.neighborFinset v).card ≤ 1 := by
    rwa [← Set.ncard_coe_finset, SimpleGraph.coe_neighborFinset]
  rcases Finset.card_le_one_iff_subset_singleton.mp hcard with ⟨a, ha⟩
  rcases Finset.subset_singleton_iff.mp ha with hemp | hsing
  · simp [hemp]
  · simp [hsing]

/-- For any degree-3 node `v` with distinct neighbors `u₁, u₂, u₃`, `D.nodeWeight v` equals
`min (ρ_{v, u₁} + ρ_{v, u₂}) (min (ρ_{v, u₁} + ρ_{v, u₃}) (ρ_{v, u₂} + ρ_{v, u₃}))`
(`main.tex:232`). -/
theorem nodeWeight_eq_min_of_three [Fintype I] (D : RankDecomposition G I) {v u₁ u₂ u₃ : I}
    (h12 : u₁ ≠ u₂) (h13 : u₁ ≠ u₃) (h23 : u₂ ≠ u₃)
    (hN : D.tree.neighborSet v = {u₁, u₂, u₃}) :
    D.nodeWeight v =
      min (D.edgeCutRank v u₁ + D.edgeCutRank v u₂)
        (min (D.edgeCutRank v u₁ + D.edgeCutRank v u₃)
          (D.edgeCutRank v u₂ + D.edgeCutRank v u₃)) := by
  let _ := Classical.decRel D.tree.Adj
  let _ := Classical.decEq I
  have hfin : D.tree.neighborFinset v = {u₁, u₂, u₃} := by
    ext x
    have := Set.ext_iff.mp hN x
    simpa [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborSet] using this
  unfold nodeWeight
  dsimp only
  rw [hfin, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23,
    Finset.sup_insert, Finset.sup_insert, Finset.sup_singleton]
  change (D.edgeCutRank v u₁ + (D.edgeCutRank v u₂ + D.edgeCutRank v u₃)) -
      max (D.edgeCutRank v u₁) (max (D.edgeCutRank v u₂) (D.edgeCutRank v u₃)) = _
  omega

/-- General upper bound `w_v ≤ 2 · width(D)` (proof of Corollary `general-decomp-corollary`,
`main.tex:317`). -/
theorem nodeWeight_le_two_mul_width [Fintype I] (D : RankDecomposition G I) (v : I) :
    D.nodeWeight v ≤ 2 * D.width := by
  classical
  rcases D.toBranchDecomposition.degree_le_one_or_eq_three v with hleaf | h3
  · rw [D.nodeWeight_eq_zero_of_leaf hleaf]; omega
  · have hcard : (D.tree.neighborFinset v).card = 3 := by
      rwa [← Set.ncard_coe_finset, SimpleGraph.coe_neighborFinset]
    obtain ⟨u₁, u₂, u₃, h12, h13, h23, hfin⟩ := Finset.card_eq_three.mp hcard
    have hN : D.tree.neighborSet v = {u₁, u₂, u₃} := by
      rw [← SimpleGraph.coe_neighborFinset, hfin]; simp
    rw [D.nodeWeight_eq_min_of_three h12 h13 h23 hN]
    have h1 : D.edgeCutRank v u₁ ≤ D.width :=
      D.edgeCutRank_le_width ((D.tree.mem_neighborFinset v u₁).mp (hfin ▸ by simp))
    have h2 : D.edgeCutRank v u₂ ≤ D.width :=
      D.edgeCutRank_le_width ((D.tree.mem_neighborFinset v u₂).mp (hfin ▸ by simp))
    have hle : min (D.edgeCutRank v u₁ + D.edgeCutRank v u₂)
        (min (D.edgeCutRank v u₁ + D.edgeCutRank v u₃)
          (D.edgeCutRank v u₂ + D.edgeCutRank v u₃)) ≤
        D.edgeCutRank v u₁ + D.edgeCutRank v u₂ := min_le_left _ _
    omega

/-- At any degree-3 node `v` with a leaf neighbor `u`, `D.nodeWeight v ≤ D.width + 1` (proof of
Corollary `linear-decomp-corollary`, `main.tex:326`). -/
theorem nodeWeight_le_width_add_one_of_adj_leaf [Finite V] [Fintype I]
    (D : RankDecomposition G I) {v u : I} (hvu : D.tree.Adj v u)
    (hu : (D.tree.neighborSet u).ncard ≤ 1) :
    D.nodeWeight v ≤ D.width + 1 := by
  classical
  rcases D.toBranchDecomposition.degree_le_one_or_eq_three v with hleaf | h3
  · rw [D.nodeWeight_eq_zero_of_leaf hleaf]; omega
  · have hcard : (D.tree.neighborFinset v).card = 3 := by
      rwa [← Set.ncard_coe_finset, SimpleGraph.coe_neighborFinset]
    have hu_mem : u ∈ D.tree.neighborFinset v := (D.tree.mem_neighborFinset v u).mpr hvu
    have hcard_er : ((D.tree.neighborFinset v).erase u).card = 2 := by
      rw [Finset.card_erase_of_mem hu_mem, hcard]
    obtain ⟨u₂, u₃, h23, her⟩ := Finset.card_eq_two.mp hcard_er
    have h12 : u ≠ u₂ := by
      rintro rfl; exact Finset.notMem_erase u _ (her ▸ Finset.mem_insert_self u {u₃})
    have h13 : u ≠ u₃ := by
      rintro rfl
      exact Finset.notMem_erase u _ (her ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
    have hfin : D.tree.neighborFinset v = {u, u₂, u₃} := by
      rw [← Finset.insert_erase hu_mem, her]
    have hN : D.tree.neighborSet v = {u, u₂, u₃} := by
      rw [← SimpleGraph.coe_neighborFinset, hfin]; simp
    rw [D.nodeWeight_eq_min_of_three h12 h13 h23 hN]
    have hle1 : D.edgeCutRank v u ≤ 1 := by
      rw [D.edgeCutRank_symm hvu.symm]
      exact D.edgeCutRank_le_one_of_leaf hvu.symm hu
    have hle2 : D.edgeCutRank v u₂ ≤ D.width :=
      D.edgeCutRank_le_width ((D.tree.mem_neighborFinset v u₂).mp (hfin ▸ by simp))
    have hmin : min (D.edgeCutRank v u + D.edgeCutRank v u₂)
        (min (D.edgeCutRank v u + D.edgeCutRank v u₃)
          (D.edgeCutRank v u₂ + D.edgeCutRank v u₃)) ≤
        D.edgeCutRank v u + D.edgeCutRank v u₂ := min_le_left _ _
    omega

/-- Cut-rank triangle inequality at a degree-3 node `v`: for any neighbor `u` of `v`,
`ρ_{v, u} ≤ w_v` (using Oum–Seymour submodularity on the other two incident edges). -/
theorem edgeCutRank_le_nodeWeight_of_deg_three [Finite V] [Fintype I]
    (D : RankDecomposition G I) {v u : I} (hvu : D.tree.Adj v u)
    (hv : (D.tree.neighborSet v).ncard = 3) :
    D.edgeCutRank v u ≤ D.nodeWeight v := by
  classical
  have hcard : (D.tree.neighborFinset v).card = 3 := by
    rwa [← Set.ncard_coe_finset, SimpleGraph.coe_neighborFinset]
  have hu_mem : u ∈ D.tree.neighborFinset v := (D.tree.mem_neighborFinset v u).mpr hvu
  have hcard_er : ((D.tree.neighborFinset v).erase u).card = 2 := by
    rw [Finset.card_erase_of_mem hu_mem, hcard]
  obtain ⟨u₂, u₃, h23, her⟩ := Finset.card_eq_two.mp hcard_er
  have h12 : u ≠ u₂ := by
    rintro rfl; exact Finset.notMem_erase u _ (her ▸ Finset.mem_insert_self u {u₃})
  have h13 : u ≠ u₃ := by
    rintro rfl
    exact Finset.notMem_erase u _ (her ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u))
  have hfin : D.tree.neighborFinset v = {u, u₂, u₃} := by
    rw [← Finset.insert_erase hu_mem, her]
  have hN : D.tree.neighborSet v = {u, u₂, u₃} := by
    rw [← SimpleGraph.coe_neighborFinset, hfin]; simp
  have hv2 : D.tree.Adj v u₂ := (D.tree.mem_neighborFinset v u₂).mp (hfin ▸ by simp)
  have hv3 : D.tree.Adj v u₃ := (D.tree.mem_neighborFinset v u₃).mp (hfin ▸ by simp)
  have hv_not_leaf : ∀ a : V, (D.leaf a).1 ≠ v := fun a h => by
    have hle := (D.leaf a).2
    rw [h, hv] at hle
    omega
  have hcut_union : D.edgeSide v u = D.edgeSide u₂ v ∪ D.edgeSide u₃ v := by
    ext a
    simp only [BranchDecomposition.mem_edgeSide_iff, Set.mem_union]
    rw [D.isTree.treeEdgeSide_eq_singleton_union_biUnion hvu]
    simp only [Set.mem_union, Set.mem_singleton_iff, hv_not_leaf a, false_or,
      Set.mem_iUnion, Set.mem_sdiff, SimpleGraph.mem_neighborSet]
    constructor
    · rintro ⟨c, ⟨hvc, hcu⟩, hmem⟩
      have hc_mem : c ∈ ({u, u₂, u₃} : Finset I) :=
        hfin ▸ (D.tree.mem_neighborFinset v c).mpr hvc
      simp only [Finset.mem_insert, Finset.mem_singleton] at hc_mem
      rcases hc_mem with rfl | rfl | rfl
      · exact absurd rfl hcu
      · exact Or.inl hmem
      · exact Or.inr hmem
    · rintro (hmem | hmem)
      · exact ⟨u₂, ⟨hv2, h12.symm⟩, hmem⟩
      · exact ⟨u₃, ⟨hv3, h13.symm⟩, hmem⟩
  have hcut_disj : Disjoint (D.edgeSide u₂ v) (D.edgeSide u₃ v) := by
    rw [Set.disjoint_left]
    intro a ha2 ha3
    have hsub := D.isTree.treeEdgeSide_subset_of_adj hv3.symm h23.symm ha3
    exact Set.disjoint_left.mp (D.isTree.disjoint_treeEdgeSide hv2.symm) ha2 hsub
  have hsubmod : D.edgeCutRank v u ≤ D.edgeCutRank v u₂ + D.edgeCutRank v u₃ := by
    have h1 := G.cutRank_union_add_inter_le (D.edgeSide u₂ v) (D.edgeSide u₃ v)
    rw [Set.disjoint_iff_inter_eq_empty.mp hcut_disj, G.cutRank_empty, add_zero, ← hcut_union] at h1
    rw [D.edgeCutRank_symm hv2.symm, D.edgeCutRank_symm hv3.symm]
    exact h1
  rw [D.nodeWeight_eq_min_of_three h12 h13 h23 hN]
  omega

/-- The **flops** cost functional of a rank-decomposition `D`
(Proposition `sim-proposition`, `main.tex:230`):
`flops(D) := ∑ v ∈ V_T, 2 ^ w_v`. -/
noncomputable def flops [Fintype I] (D : RankDecomposition G I) : ℕ :=
  ∑ v : I, 2 ^ D.nodeWeight v

/-- For any edge `(u, v)` of a rank-decomposition `D`, `2 ^ ρ_{u, v} ≤ D.flops`. -/
theorem two_pow_edgeCutRank_le_flops [Finite V] [Fintype I] (D : RankDecomposition G I)
    {u v : I} (huv : D.tree.Adj u v) :
    2 ^ D.edgeCutRank u v ≤ D.flops := by
  classical
  rcases D.toBranchDecomposition.degree_le_one_or_eq_three u with hu_leaf | hu3
  · have hle1 : D.edgeCutRank u v ≤ 1 := D.edgeCutRank_le_one_of_leaf huv hu_leaf
    have h2 : 2 ≤ D.flops := by
      have hne : u ≠ v := huv.ne
      have hsub : ({u, v} : Finset I) ⊆ Finset.univ := Finset.subset_univ _
      calc 2 = ∑ _w ∈ ({u, v} : Finset I), 1 := by simp [Finset.card_pair hne]
        _ ≤ ∑ w ∈ ({u, v} : Finset I), 2 ^ D.nodeWeight w :=
          Finset.sum_le_sum fun _ _ => Nat.one_le_two_pow
        _ ≤ D.flops := Finset.sum_le_sum_of_subset hsub
    calc 2 ^ D.edgeCutRank u v ≤ 2 ^ 1 := Nat.pow_le_pow_right (by norm_num) hle1
      _ = 2 := by norm_num
      _ ≤ D.flops := h2
  · have hle := D.edgeCutRank_le_nodeWeight_of_deg_three huv hu3
    calc 2 ^ D.edgeCutRank u v ≤ 2 ^ D.nodeWeight u := Nat.pow_le_pow_right (by norm_num) hle
      _ ≤ ∑ w : I, 2 ^ D.nodeWeight w :=
        Finset.single_le_sum (f := fun w => 2 ^ D.nodeWeight w)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)

/-- **General flops bound** (Corollary `general-decomp-corollary`, `main.tex:311-318`):
`D.flops ≤ (2 * |V|) * 4 ^ D.width`. -/
theorem flops_le_general [Fintype V] [Fintype I] (D : RankDecomposition G I) :
    D.flops ≤ (2 * Fintype.card V) * 4 ^ D.width := by
  have hterm : ∀ v : I, 2 ^ D.nodeWeight v ≤ 4 ^ D.width := fun v => by
    calc 2 ^ D.nodeWeight v ≤ 2 ^ (2 * D.width) :=
          Nat.pow_le_pow_right (by norm_num) (D.nodeWeight_le_two_mul_width v)
      _ = (2 ^ 2) ^ D.width := by rw [pow_mul]
      _ = 4 ^ D.width := by norm_num
  calc D.flops = ∑ v : I, 2 ^ D.nodeWeight v := rfl
    _ ≤ ∑ _v : I, 4 ^ D.width := Finset.sum_le_sum fun v _ => hterm v
    _ = Fintype.card I * 4 ^ D.width := by simp
    _ ≤ (2 * Fintype.card V) * 4 ^ D.width :=
      Nat.mul_le_mul_right _ D.toBranchDecomposition.card_vertices_le_two_mul

/-- A rank-decomposition `D` is **linear** if its non-leaf nodes form a bamboo, i.e., the induced
subgraph of `D.tree` on `{v : I | 1 < deg(v)}` is isomorphic to a path graph `pathGraph k`
(Definition, `main.tex:169-171`). -/
def IsLinear (D : RankDecomposition G I) : Prop :=
  ∃ k : ℕ, Nonempty (D.tree.induce {v : I | 1 < (D.tree.neighborSet v).ncard} ≃g
    SimpleGraph.pathGraph k)

/-- In a linear rank-decomposition, every vertex satisfies `w_v ≤ width(D) + 1`
(proof of Corollary `linear-decomp-corollary`, `main.tex:326`). -/
theorem IsLinear.nodeWeight_le_width_add_one [Finite V] [Fintype I]
    {D : RankDecomposition G I} (hlin : D.IsLinear) (v : I) :
    D.nodeWeight v ≤ D.width + 1 := by
  classical
  rcases D.toBranchDecomposition.degree_le_one_or_eq_three v with hleaf | h3
  · rw [D.nodeWeight_eq_zero_of_leaf hleaf]; omega
  · obtain ⟨k, ⟨e⟩⟩ := hlin
    let S : Set I := {w : I | 1 < (D.tree.neighborSet w).ncard}
    have hvS : v ∈ S := by simp only [S, Set.mem_ofPred_eq, h3]; omega
    have hpath_deg : ∀ i : Fin k, ((SimpleGraph.pathGraph k).neighborSet i).ncard ≤ 2 := fun i => by
      have hsub : (SimpleGraph.pathGraph k).neighborSet i ⊆
          {j : Fin k | j.val = i.val - 1} ∪ {j : Fin k | j.val = i.val + 1} := fun j hj =>
        (SimpleGraph.pathGraph_adj.mp hj).elim
          (fun h => Or.inr (by dsimp; omega)) (fun h => Or.inl (by dsimp; omega))
      exact (Set.ncard_le_ncard hsub).trans ((Set.ncard_union_le _ _).trans (Nat.add_le_add
        (Set.ncard_le_one_iff_subsingleton.mpr fun _ ha _ hb =>
          Fin.ext ((Set.mem_ofPred_eq.mp ha).trans (Set.mem_ofPred_eq.mp hb).symm))
        (Set.ncard_le_one_iff_subsingleton.mpr fun _ ha _ hb =>
          Fin.ext ((Set.mem_ofPred_eq.mp ha).trans (Set.mem_ofPred_eq.mp hb).symm))))
    have hnonleaf_le2 : (D.tree.neighborSet v ∩ S).ncard ≤ 2 := by
      let f : {w : I // w ∈ S} → I := Subtype.val
      have himg : D.tree.neighborSet v ∩ S =
          f '' ((D.tree.induce S).neighborSet ⟨v, hvS⟩) := by
        ext w
        simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, Set.mem_image,
          SimpleGraph.induce_adj, f, Subtype.exists]
        exact ⟨fun ⟨hvw, hwS⟩ => ⟨w, hwS, hvw, rfl⟩, fun ⟨_, hwS, hvw, rfl⟩ => ⟨hvw, hwS⟩⟩
      rw [himg, Set.ncard_image_of_injective _ Subtype.val_injective]
      have he_img : (SimpleGraph.pathGraph k).neighborSet (e ⟨v, hvS⟩) =
          e '' (D.tree.induce S).neighborSet ⟨v, hvS⟩ := by
        ext j
        simp only [SimpleGraph.mem_neighborSet, Set.mem_image]
        exact ⟨fun hj => ⟨e.symm j, e.map_adj_iff.mp (by simpa using hj), e.apply_symm_apply j⟩,
          fun ⟨z, hz, hj⟩ => hj ▸ e.map_adj_iff.mpr hz⟩
      rw [← Set.ncard_image_of_injective _ e.injective, ← he_img]
      exact hpath_deg (e ⟨v, hvS⟩)
    have hex_leaf : ∃ u ∈ D.tree.neighborSet v, u ∉ S := by
      by_contra hall
      push Not at hall
      have heq : D.tree.neighborSet v ∩ S = D.tree.neighborSet v :=
        Set.inter_eq_left.mpr hall
      rw [heq, h3] at hnonleaf_le2
      omega
    obtain ⟨u, hvu, hu_notS⟩ := hex_leaf
    have hu_leaf : (D.tree.neighborSet u).ncard ≤ 1 := by
      simp only [S, Set.mem_ofPred_eq, not_lt] at hu_notS
      exact hu_notS
    exact D.nodeWeight_le_width_add_one_of_adj_leaf hvu hu_leaf

/-- **Linear flops bound** (Corollary `linear-decomp-corollary`, `main.tex:320-327`):
for any linear rank-decomposition `D`, `D.flops ≤ 4 * |V| * 2 ^ D.width`. -/
theorem IsLinear.flops_le_linear [Fintype V] [Fintype I]
    {D : RankDecomposition G I} (hlin : D.IsLinear) :
    D.flops ≤ 4 * Fintype.card V * 2 ^ D.width := by
  have hterm : ∀ v : I, 2 ^ D.nodeWeight v ≤ 2 * 2 ^ D.width := fun v => by
    calc 2 ^ D.nodeWeight v ≤ 2 ^ (D.width + 1) :=
          Nat.pow_le_pow_right (by norm_num) (hlin.nodeWeight_le_width_add_one v)
      _ = 2 * 2 ^ D.width := by rw [pow_succ, mul_comm]
  calc D.flops = ∑ v : I, 2 ^ D.nodeWeight v := rfl
    _ ≤ ∑ _v : I, (2 * 2 ^ D.width) := Finset.sum_le_sum fun v _ => hterm v
    _ = Fintype.card I * (2 * 2 ^ D.width) := by simp
    _ ≤ (2 * Fintype.card V) * (2 * 2 ^ D.width) :=
      Nat.mul_le_mul_right _ D.toBranchDecomposition.card_vertices_le_two_mul
    _ = 4 * Fintype.card V * 2 ^ D.width := by ring

end RankDecomposition

/-! ### Rooted `BinTree` flops and exact rooting of a `RankDecomposition` -/

/-- A rooted binary tree whose left and right subtrees have disjoint leaf sets at every internal
node. -/
inductive IsDisjointTree {α : Type*} : BinTree α → Prop where
  | leaf (a : α) : IsDisjointTree (.leaf a)
  | node {l r : BinTree α} :
      IsDisjointTree l → IsDisjointTree r → Disjoint l.leafSet r.leafSet →
        IsDisjointTree (.node l r)

theorem IsDisjointTree.isPartition {α : Type*} {t : BinTree α} (h : IsDisjointTree t) :
    t.IsPartition t.leafSet := by
  induction h with
  | leaf a => simpa [BinTree.leafSet_leaf] using BinTree.isPartition_leaf a
  | node _ _ hd ihl ihr => exact BinTree.leafSet_node _ _ ▸ BinTree.isPartition_node ihl ihr hd

/-- Node convolution exponent `w_t` of a rooted binary partition tree `t : BinTree V` on `G`:
`0` at a leaf, and `min(r_l + r_r, r_u + r_l, r_u + r_r)` at an internal node `.node l r`. -/
noncomputable def treeNodeWeight {V : Type*} (G : SimpleGraph V) : BinTree V → ℕ
  | .leaf _ => 0
  | .node l r =>
    let ru := G.cutRank (BinTree.node l r).leafSet
    let rl := G.cutRank l.leafSet
    let rr := G.cutRank r.leafSet
    min (rl + rr) (min (ru + rl) (ru + rr))

theorem treeNodeWeight_node {V : Type*} (G : SimpleGraph V) (l r : BinTree V) :
    treeNodeWeight G (.node l r) =
      min (G.cutRank l.leafSet + G.cutRank r.leafSet)
        (min (G.cutRank (BinTree.node l r).leafSet + G.cutRank l.leafSet)
          (G.cutRank (BinTree.node l r).leafSet + G.cutRank r.leafSet)) := by
  exact rfl

/-- Sum of `2 ^ treeNodeWeight G s` over all nodes `s` of a rooted binary partition tree `t`. -/
noncomputable def treeFlops {V : Type*} (G : SimpleGraph V) : BinTree V → ℕ
  | .leaf _ => 1
  | .node l r => 2 ^ treeNodeWeight G (.node l r) + treeFlops G l + treeFlops G r

theorem treeFlops_leaf {V : Type*} (G : SimpleGraph V) (a : V) :
    treeFlops G (.leaf a) = 1 := by
  exact rfl

theorem treeFlops_node {V : Type*} (G : SimpleGraph V) (l r : BinTree V) :
    treeFlops G (.node l r) =
      2 ^ treeNodeWeight G (.node l r) + treeFlops G l + treeFlops G r := by
  exact rfl

theorem treeFlops_pos {V : Type*} (G : SimpleGraph V) (t : BinTree V) : 1 ≤ treeFlops G t := by
  cases t with
  | leaf _ => exact le_rfl
  | node l r =>
    simp only [treeFlops]
    have := Nat.one_le_two_pow (n := treeNodeWeight G (.node l r))
    omega

/-- Helper: building a rooted `BinTree V` for the side `D.tree.treeEdgeSide u p` of a directed edge
`(u, p)` in a `RankDecomposition G I`, by induction on `(D.tree.treeEdgeSide u p).ncard`. -/
private theorem exists_subtreeBinTree_of_adj {V I : Type*} [Finite V] [Fintype I]
    {G : SimpleGraph V} (D : RankDecomposition G I) :
    ∀ (k : ℕ) (u p : I), D.tree.Adj u p → (D.tree.treeEdgeSide u p).ncard ≤ k →
      ∃ t : BinTree V,
        IsDisjointTree t ∧
        t.IsPartition (D.edgeSide u p) ∧
        (∀ S, t.IsSubtreeSet S → ∃ a b, D.tree.Adj a b ∧ D.edgeSide a b = S) ∧
        treeFlops G t =
          ∑ w ∈ (Set.toFinite (D.tree.treeEdgeSide u p)).toFinset, 2 ^ D.nodeWeight w := by
  classical
  intro k
  induction k with
  | zero =>
    intro u p hup hle
    have hpos : 1 ≤ (D.tree.treeEdgeSide u p).ncard := by
      have hne : (D.tree.treeEdgeSide u p).Nonempty := ⟨u, D.tree.self_mem_treeEdgeSide u p⟩
      exact Nat.one_le_iff_ne_zero.mpr ((Set.ncard_pos (Set.toFinite _)).mpr hne).ne'
    omega
  | succ k ih =>
    intro u p hup hle
    rcases D.toBranchDecomposition.degree_le_one_or_eq_three u with hu_leaf | hu3
    · let a₀ : V := D.leaf.symm ⟨u, hu_leaf⟩
      have hside : D.tree.treeEdgeSide u p = {u} := by
        rw [D.isTree.treeEdgeSide_eq_singleton_union_biUnion hup]
        have hemp : D.tree.neighborSet u \ {p} = ∅ := by
          ext c
          simp only [Set.mem_sdiff, SimpleGraph.mem_neighborSet, Set.mem_singleton_iff,
            Set.mem_empty_iff_false, iff_false, not_and, not_not]
          intro huc
          have hsub1 : (D.tree.neighborSet u).Subsingleton :=
            Set.encard_le_one_iff_subsingleton.mp
              ((Set.coe_ncard_eq_encard _).symm.le.trans (WithTop.coe_le_coe.mpr hu_leaf))
          exact hsub1 huc hup
        simp [hemp]
      have hcut : D.edgeSide u p = {a₀} := by
        ext a
        simp only [BranchDecomposition.mem_edgeSide_iff, hside, Set.mem_singleton_iff]
        exact ⟨fun h => D.leaf.eq_symm_apply.mpr (Subtype.ext h),
          fun h => by rw [h, Equiv.apply_symm_apply]⟩
      refine ⟨.leaf a₀, .leaf a₀, hcut ▸ BinTree.isPartition_leaf a₀, fun S hS => ?_, ?_⟩
      · cases hS
        exact ⟨u, p, hup, by simpa using hcut⟩
      · have hfin_eq : (Set.toFinite (D.tree.treeEdgeSide u p)).toFinset = {u} := by
          ext w; simp only [Set.Finite.mem_toFinset, Finset.mem_singleton, hside,
            Set.mem_singleton_iff]
        rw [treeFlops, hfin_eq, Finset.sum_singleton, D.nodeWeight_eq_zero_of_leaf hu_leaf,
          pow_zero]
    · have hcard : (D.tree.neighborFinset u).card = 3 := by
        rwa [← Set.ncard_coe_finset, SimpleGraph.coe_neighborFinset]
      have hp_mem : p ∈ D.tree.neighborFinset u := (D.tree.mem_neighborFinset u p).mpr hup
      have hcard_er : ((D.tree.neighborFinset u).erase p).card = 2 := by
        rw [Finset.card_erase_of_mem hp_mem, hcard]
      obtain ⟨c₁, c₂, h12, her⟩ := Finset.card_eq_two.mp hcard_er
      have hp1 : p ≠ c₁ := by
        rintro rfl; exact Finset.notMem_erase p _ (her ▸ Finset.mem_insert_self p {c₂})
      have hp2 : p ≠ c₂ := by
        rintro rfl
        exact Finset.notMem_erase p _ (her ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p))
      have hfin : D.tree.neighborFinset u = {p, c₁, c₂} := by
        rw [← Finset.insert_erase hp_mem, her]
      have hN : D.tree.neighborSet u = {p, c₁, c₂} := by
        rw [← SimpleGraph.coe_neighborFinset, hfin]; simp
      have hc1 : D.tree.Adj u c₁ := (D.tree.mem_neighborFinset u c₁).mp (hfin ▸ by simp)
      have hc2 : D.tree.Adj u c₂ := (D.tree.mem_neighborFinset u c₂).mp (hfin ▸ by simp)
      have hside_decomp :
          D.tree.treeEdgeSide u p =
            insert u (D.tree.treeEdgeSide c₁ u ∪ D.tree.treeEdgeSide c₂ u) := by
        rw [D.isTree.treeEdgeSide_eq_singleton_union_biUnion hup, Set.singleton_union]
        congr 1
        ext w
        simp only [Set.mem_iUnion, Set.mem_sdiff, SimpleGraph.mem_neighborSet,
          Set.mem_singleton_iff, Set.mem_union]
        constructor
        · rintro ⟨c, ⟨huc, hcp⟩, hw⟩
          have hc_mem : c ∈ ({p, c₁, c₂} : Finset I) :=
            hfin ▸ (D.tree.mem_neighborFinset u c).mpr huc
          simp only [Finset.mem_insert, Finset.mem_singleton] at hc_mem
          rcases hc_mem with rfl | rfl | rfl
          · exact absurd rfl hcp
          · exact Or.inl hw
          · exact Or.inr hw
        · rintro (hw | hw)
          · exact ⟨c₁, ⟨hc1, hp1.symm⟩, hw⟩
          · exact ⟨c₂, ⟨hc2, hp2.symm⟩, hw⟩
      have hu_not1 : u ∉ D.tree.treeEdgeSide c₁ u := D.isTree.notMem_treeEdgeSide hc1.symm
      have hu_not2 : u ∉ D.tree.treeEdgeSide c₂ u := D.isTree.notMem_treeEdgeSide hc2.symm
      have hdisj_sides : Disjoint (D.tree.treeEdgeSide c₁ u) (D.tree.treeEdgeSide c₂ u) := by
        rw [Set.disjoint_left]
        intro w hw1 hw2
        exact Set.disjoint_left.mp (D.isTree.disjoint_treeEdgeSide hc1.symm) hw1
          (D.isTree.treeEdgeSide_subset_of_adj hc2.symm h12.symm hw2)
      have hlt1 : (D.tree.treeEdgeSide c₁ u).ncard < (D.tree.treeEdgeSide u p).ncard :=
        Set.ncard_lt_ncard (D.isTree.treeEdgeSide_ssubset_of_adj hc1.symm hp1.symm) (Set.toFinite _)
      have hlt2 : (D.tree.treeEdgeSide c₂ u).ncard < (D.tree.treeEdgeSide u p).ncard :=
        Set.ncard_lt_ncard (D.isTree.treeEdgeSide_ssubset_of_adj hc2.symm hp2.symm) (Set.toFinite _)
      obtain ⟨t₁, hd₁, hp₁, hsub₁, hfl₁⟩ := ih c₁ u hc1.symm (by omega)
      obtain ⟨t₂, hd₂, hp₂, hsub₂, hfl₂⟩ := ih c₂ u hc2.symm (by omega)
      have hu_not_leaf : ∀ a : V, (D.leaf a).1 ≠ u := fun a h => by
        have hle' := (D.leaf a).2
        rw [h, hu3] at hle'
        omega
      have hcut_union : D.edgeSide u p = D.edgeSide c₁ u ∪ D.edgeSide c₂ u := by
        ext a
        simp only [BranchDecomposition.mem_edgeSide_iff, Set.mem_union, hside_decomp,
          Set.mem_insert_iff, hu_not_leaf a, false_or]
      have hcut_disj : Disjoint (D.edgeSide c₁ u) (D.edgeSide c₂ u) := by
        rw [Set.disjoint_left]
        intro a ha1 ha2
        exact Set.disjoint_left.mp hdisj_sides ha1 ha2
      refine ⟨.node t₁ t₂, .node hd₁ hd₂ (by rw [hp₁.2, hp₂.2]; exact hcut_disj),
        hcut_union ▸ BinTree.isPartition_node hp₁ hp₂ hcut_disj, fun S hS => ?_, ?_⟩
      · cases hS with
        | here _ =>
          exact ⟨u, p, hup, by rw [BinTree.leafSet_node, hp₁.2, hp₂.2, hcut_union]⟩
        | left h => exact hsub₁ S h
        | right h => exact hsub₂ S h
      · have hw_eq : treeNodeWeight G (.node t₁ t₂) = D.nodeWeight u := by
          rw [D.nodeWeight_eq_min_of_three hp1 hp2 h12 hN]
          simp only [treeNodeWeight, BinTree.leafSet_node, hp₁.2, hp₂.2, ← hcut_union]
          unfold RankDecomposition.edgeCutRank
          rw [D.edgeSide_compl_of_adj hc1, D.edgeSide_compl_of_adj hc2,
            G.cutRank_compl_set, G.cutRank_compl_set]
          omega
        have htoFin : (Set.toFinite (D.tree.treeEdgeSide u p)).toFinset =
            insert u ((Set.toFinite (D.tree.treeEdgeSide c₁ u)).toFinset ∪
              (Set.toFinite (D.tree.treeEdgeSide c₂ u)).toFinset) := by
          ext w
          simp only [Set.Finite.mem_toFinset, Finset.mem_insert, Finset.mem_union, hside_decomp,
            Set.mem_insert_iff, Set.mem_union]
        have hu_notin :
            u ∉ (Set.toFinite (D.tree.treeEdgeSide c₁ u)).toFinset ∪
              (Set.toFinite (D.tree.treeEdgeSide c₂ u)).toFinset := by
          simp only [Finset.mem_union, Set.Finite.mem_toFinset]
          exact not_or.mpr ⟨hu_not1, hu_not2⟩
        have hdisj_fin : Disjoint (Set.toFinite (D.tree.treeEdgeSide c₁ u)).toFinset
            (Set.toFinite (D.tree.treeEdgeSide c₂ u)).toFinset := by
          rw [Finset.disjoint_left]
          intro w hw1 hw2
          exact Set.disjoint_left.mp hdisj_sides
            ((Set.Finite.mem_toFinset _).mp hw1) ((Set.Finite.mem_toFinset _).mp hw2)
        simp only [treeFlops, hw_eq, hfl₁, hfl₂, htoFin, Finset.sum_insert hu_notin,
          Finset.sum_union hdisj_fin]
        ring

/-- **Exact rooting of a rank-decomposition** (proof of Proposition `sim-proposition`,
`main.tex:239`): every rank-decomposition `D` of a nonempty finite graph `G` roots to a binary
partition tree `t : BinTree V` whose proper subtree sets are edge cuts of `D` and whose total
rooted flops satisfy `treeFlops G t ≤ 2 * D.flops`. -/
theorem RankDecomposition.exists_rootedBinTree {V I : Type*} [Finite V] [Nonempty V] [Fintype I]
    {G : SimpleGraph V} (D : RankDecomposition G I) :
    ∃ t : BinTree V,
      IsDisjointTree t ∧
      t.IsPartition Set.univ ∧
      (∀ S, t.IsSubtreeSet S → S = Set.univ ∨ ∃ u v, D.tree.Adj u v ∧ D.edgeSide u v = S) ∧
      treeFlops G t ≤ 2 * D.flops := by
  classical
  by_cases hI : Fintype.card I ≤ 1
  · have hsubI : Subsingleton I := Fintype.card_le_one_iff_subsingleton.mp hI
    have hsubV : Subsingleton V := D.leaf.injective.subsingleton
    let a₀ : V := Classical.arbitrary V
    have hsing : ({a₀} : Set V) = Set.univ := by
      ext v; simp [Subsingleton.elim v a₀]
    have hpart : (BinTree.leaf a₀).IsPartition Set.univ :=
      hsing ▸ BinTree.isPartition_leaf a₀
    have hfl1 : 1 ≤ D.flops := by
      obtain ⟨x⟩ := D.isTree.connected.nonempty
      calc 1 ≤ 2 ^ D.nodeWeight x := Nat.one_le_two_pow
        _ ≤ D.flops := Finset.single_le_sum (f := fun w => 2 ^ D.nodeWeight w)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
    refine ⟨.leaf a₀, .leaf a₀, hpart, fun S hS => ?_, by simp [treeFlops]; omega⟩
    cases hS
    left; exact hpart.2
  · have hI2 : 1 < Fintype.card I := Nat.lt_of_not_ge hI
    have hnt : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp hI2
    obtain ⟨u₀⟩ := D.isTree.connected.nonempty
    obtain ⟨v₀, huv⟩ := D.isTree.connected.preconnected.exists_adj_of_nontrivial u₀
    obtain ⟨t₁, hd₁, hp₁, hsub₁, hfl₁⟩ :=
      exists_subtreeBinTree_of_adj D (Fintype.card I) u₀ v₀ huv
        ((Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp))
    obtain ⟨t₂, hd₂, hp₂, hsub₂, hfl₂⟩ :=
      exists_subtreeBinTree_of_adj D (Fintype.card I) v₀ u₀ huv.symm
        ((Set.ncard_le_ncard (Set.subset_univ _)).trans (by simp))
    have hunion : D.edgeSide u₀ v₀ ∪ D.edgeSide v₀ u₀ = Set.univ := by
      rw [D.edgeSide_compl_of_adj huv, Set.union_compl_self]
    have hdisj : Disjoint (D.edgeSide u₀ v₀) (D.edgeSide v₀ u₀) := by
      rw [D.edgeSide_compl_of_adj huv]; exact disjoint_compl_right
    refine ⟨.node t₁ t₂, .node hd₁ hd₂ (by rw [hp₁.2, hp₂.2]; exact hdisj),
      hunion ▸ BinTree.isPartition_node hp₁ hp₂ hdisj, fun S hS => ?_, ?_⟩
    · cases hS with
      | here _ => left; rw [BinTree.leafSet_node, hp₁.2, hp₂.2, hunion]
      | left h => exact Or.inr (hsub₁ S h)
      | right h => exact Or.inr (hsub₂ S h)
    · have hroot_w : treeNodeWeight G (.node t₁ t₂) = D.edgeCutRank u₀ v₀ := by
        simp only [treeNodeWeight, BinTree.leafSet_node, hp₁.2, hp₂.2, hunion, G.cutRank_univ]
        unfold RankDecomposition.edgeCutRank
        rw [D.edgeSide_compl_of_adj huv, G.cutRank_compl_set]
        omega
      have hdisj_I : Disjoint (Set.toFinite (D.tree.treeEdgeSide u₀ v₀)).toFinset
          (Set.toFinite (D.tree.treeEdgeSide v₀ u₀)).toFinset := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        exact Set.disjoint_left.mp (D.isTree.disjoint_treeEdgeSide huv)
          ((Set.Finite.mem_toFinset _).mp hw1) ((Set.Finite.mem_toFinset _).mp hw2)
      have hunion_I : (Set.toFinite (D.tree.treeEdgeSide u₀ v₀)).toFinset ∪
          (Set.toFinite (D.tree.treeEdgeSide v₀ u₀)).toFinset = Finset.univ := by
        ext w
        simp only [Finset.mem_union, Set.Finite.mem_toFinset, Finset.mem_univ, iff_true]
        exact D.isTree.mem_treeEdgeSide_or huv w
      have hsum_I : ∑ w ∈ (Set.toFinite (D.tree.treeEdgeSide u₀ v₀)).toFinset, 2 ^ D.nodeWeight w +
          ∑ w ∈ (Set.toFinite (D.tree.treeEdgeSide v₀ u₀)).toFinset, 2 ^ D.nodeWeight w =
          D.flops := by
        rw [← Finset.sum_union hdisj_I, hunion_I]
        rfl
      have hroot_le := D.two_pow_edgeCutRank_le_flops huv
      simp only [treeFlops, hroot_w, hfl₁, hfl₂]
      omega

/-! ### Permutation-based linear rank-decompositions -/

/-- The `i`-th prefix `{p_0, ..., p_{i-1}}` of a vertex permutation `p : Fin n ≃ V`. -/
def prefixSet {V : Type*} {n : ℕ} (p : Fin n ≃ V) (i : ℕ) : Set V :=
  {v : V | (p.symm v).val < i}

/-- Membership characterization for `prefixSet`. -/
theorem mem_prefixSet_iff {V : Type*} {n : ℕ} (p : Fin n ≃ V) (i : ℕ) (v : V) :
    v ∈ prefixSet p i ↔ (p.symm v).val < i := by
  unfold prefixSet; rfl

/-- Cut-rank `r_i = ρ_G({p_0, ..., p_{i-1}})` of the `i`-th prefix of `p` (`main.tex:170`). -/
noncomputable def prefixCutRank {V : Type*} {n : ℕ} (G : SimpleGraph V) (p : Fin n ≃ V)
    (i : ℕ) : ℕ :=
  G.cutRank (prefixSet p i)

/-- Semantic formula for `prefixCutRank`. -/
theorem prefixCutRank_eq {V : Type*} {n : ℕ} (G : SimpleGraph V) (p : Fin n ≃ V) (i : ℕ) :
    prefixCutRank G p i = G.cutRank (prefixSet p i) := by
  unfold prefixCutRank; rfl

/-- The **linear width** `max_{i ∈ [0, n]} ρ_G({p_0, ..., p_{i-1}})` of a vertex ordering
`p : Fin n ≃ V` (`main.tex:170`). -/
noncomputable def linearWidth {V : Type*} {n : ℕ} (G : SimpleGraph V) (p : Fin n ≃ V) : ℕ :=
  (Finset.range (n + 1)).sup (prefixCutRank G p)

theorem prefixCutRank_le_linearWidth {V : Type*} {n : ℕ} (G : SimpleGraph V) (p : Fin n ≃ V)
    {i : ℕ} (hi : i ≤ n) : prefixCutRank G p i ≤ linearWidth G p :=
  Finset.le_sup (f := prefixCutRank G p) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

theorem linearWidth_le_iff {V : Type*} {n : ℕ} (G : SimpleGraph V) (p : Fin n ≃ V) {k : ℕ} :
    linearWidth G p ≤ k ↔ ∀ i ≤ n, prefixCutRank G p i ≤ k := by
  simp only [linearWidth, Finset.sup_le_iff, Finset.mem_range, Nat.lt_succ_iff]

/-- Every vertex permutation `p : Fin n ≃ V` has `linearWidth G p ≤ n / 2` (Section 5.4,
`main.tex:398`: cut-ranks satisfy `r_i ≤ min(i, n - i) ≤ n / 2`). -/
theorem linearWidth_le_half {V : Type*} {n : ℕ} [Finite V] (G : SimpleGraph V) (p : Fin n ≃ V) :
    linearWidth G p ≤ n / 2 := by
  rw [linearWidth_le_iff]
  intro i hi
  have hcard_pref : (prefixSet p i).ncard = i := by
    let e : Fin i ≃ prefixSet p i :=
      { toFun := fun j => ⟨p ⟨j.1, by omega⟩, by simp [prefixSet]⟩
        invFun := fun v => ⟨(p.symm v.1).1, v.2⟩
        left_inv := fun j => by ext; simp
        right_inv := fun v => by ext; simp }
    let _ : Fintype (prefixSet p i) := Fintype.ofEquiv (Fin i) e
    rw [← Set.fintypeCard_eq_ncard, ← Fintype.card_congr e, Fintype.card_fin]
  have hcard_compl : (prefixSet p i)ᶜ.ncard = n - i := by
    have hV : Nat.card V = n := by
      rw [← Nat.card_congr p, Nat.card_eq_fintype_card, Fintype.card_fin]
    have hsum := Set.ncard_add_ncard_compl (prefixSet p i)
    omega
  have hmin := G.cutRank_le_min_ncard (prefixSet p i)
  unfold prefixCutRank
  rw [hcard_pref, hcard_compl] at hmin
  omega

/-- Rooted caterpillar `BinTree V` induced by a nonempty permutation `p : Fin (n + 1) ≃ V`:
left-nested `(((p_0, p_1), p_2), ..., p_n)` whose subtree sets are the prefixes `prefixSet p (k+1)`
and singletons `{p_k}`. -/
def linearBinTree {V : Type*} : ∀ {n : ℕ}, (Fin (n + 1) → V) → BinTree V
  | 0, f => .leaf (f 0)
  | n + 1, f =>
    .node (linearBinTree (fun i : Fin (n + 1) => f i.castSucc)) (.leaf (f (Fin.last (n + 1))))

theorem linearBinTree_leafSet {V : Type*} :
    ∀ {n : ℕ} (f : Fin (n + 1) → V), (linearBinTree f).leafSet = Set.range f
  | 0, f => by
    ext v; simp only [linearBinTree, BinTree.leafSet_leaf, Set.mem_singleton_iff, Set.mem_range]
    exact ⟨fun h => ⟨0, h.symm⟩, fun ⟨i, h⟩ => by fin_cases i; exact h.symm⟩
  | n + 1, f => by
    ext v
    simp only [linearBinTree, BinTree.leafSet_node, BinTree.leafSet_leaf, Set.mem_union,
      Set.mem_singleton_iff, linearBinTree_leafSet, Set.mem_range]
    constructor
    · rintro (⟨i, rfl⟩ | rfl)
      · exact ⟨i.castSucc, rfl⟩
      · exact ⟨Fin.last (n + 1), rfl⟩
    · rintro ⟨i, rfl⟩
      refine Fin.lastCases (Or.inr rfl) (fun j => Or.inl ⟨j, rfl⟩) i

theorem linearBinTree_isDisjointTree {V : Type*} :
    ∀ {n : ℕ} {f : Fin (n + 1) → V}, Function.Injective f →
      IsDisjointTree (linearBinTree f)
  | 0, f, _ => .leaf (f 0)
  | n + 1, f, hf =>
    .node (linearBinTree_isDisjointTree (hf.comp (Fin.castSucc_injective (n + 1)))) (.leaf _) (by
      rw [linearBinTree_leafSet, BinTree.leafSet_leaf, Set.disjoint_singleton_right]
      rintro ⟨i, hi⟩; exact Fin.castSucc_ne_last i (hf hi))

theorem linearBinTree_isPartition {V : Type*} {n : ℕ} {f : Fin (n + 1) → V}
    (hf : Function.Injective f) : (linearBinTree f).IsPartition (Set.range f) :=
  linearBinTree_leafSet f ▸ (linearBinTree_isDisjointTree hf).isPartition

/-- Every `treeFlops` of `linearBinTree p` satisfies
`treeFlops G (linearBinTree p) ≤ 3 * (n + 1) * 2 ^ linearWidth G p`. -/
theorem treeFlops_linearBinTree_le {V : Type*} [Finite V] {n : ℕ}
    (G : SimpleGraph V) (p : Fin (n + 1) ≃ V) :
    treeFlops G (linearBinTree p) ≤ (3 * (n + 1)) * 2 ^ linearWidth G p := by
  have haux : ∀ (m : ℕ) (_hm : m ≤ n),
      let f : Fin (m + 1) → V := fun i => p ⟨i.1, by omega⟩
      treeFlops G (linearBinTree f) ≤ (3 * m + 1) * 2 ^ linearWidth G p := by
    intro m
    induction m with
    | zero =>
      intro _
      simp only [linearBinTree, treeFlops, mul_zero, zero_add, one_mul]
      exact Nat.one_le_two_pow
    | succ m ih =>
      intro hm
      let f : Fin (m + 2) → V := fun i => p ⟨i.1, by omega⟩
      let fl : Fin (m + 1) → V := fun i => p ⟨i.1, by omega⟩
      have hleaf_l : (linearBinTree fl).leafSet = prefixSet p (m + 1) := by
        rw [linearBinTree_leafSet]
        ext v
        simp only [Set.mem_range, prefixSet, Set.mem_ofPred_eq]
        constructor
        · rintro ⟨i, rfl⟩; simp only [fl, Equiv.symm_apply_apply]; exact i.2
        · intro hv; exact ⟨⟨(p.symm v).1, hv⟩, by simp [fl]⟩
      have hw : treeNodeWeight G (linearBinTree f) ≤ linearWidth G p + 1 := by
        simp only [linearBinTree, treeNodeWeight]
        have hfl_eq : (fun i : Fin (m + 1) => f i.castSucc) = fl := rfl
        rw [hfl_eq, hleaf_l]
        have hr_l : G.cutRank (prefixSet p (m + 1)) ≤ linearWidth G p :=
          prefixCutRank_le_linearWidth G p (by omega)
        have hr_r : G.cutRank (BinTree.leaf (f (Fin.last (m + 1)))).leafSet ≤ 1 := by
          rw [BinTree.leafSet_leaf]
          exact (G.cutRank_le_ncard _).trans (by simp)
        exact (min_le_left _ _).trans (by omega)
      have hih := ih (by omega)
      dsimp only at hih
      change 2 ^ treeNodeWeight G (linearBinTree f) + treeFlops G (linearBinTree fl) + 1 ≤ _
      have hpow : 2 ^ treeNodeWeight G (linearBinTree f) ≤ 2 * 2 ^ linearWidth G p := by
        calc 2 ^ treeNodeWeight G (linearBinTree f) ≤ 2 ^ (linearWidth G p + 1) :=
              Nat.pow_le_pow_right (by norm_num) hw
          _ = 2 * 2 ^ linearWidth G p := by rw [pow_succ, mul_comm]
      have h1le : 1 ≤ 2 ^ linearWidth G p := Nat.one_le_two_pow
      linarith
  have h := haux n le_rfl
  have hfeq : (fun i : Fin (n + 1) => p ⟨i.1, by omega⟩) = p := by
    funext i; rfl
  rw [hfeq] at h
  have : 3 * n + 1 ≤ 3 * (n + 1) := by omega
  exact h.trans (Nat.mul_le_mul_right _ this)

/-! ### Explicit bamboo `RankDecomposition` from a permutation `p : Fin n ≃ V` -/

/-- Bamboo tree on `Fin (m + 3) ⊕ Fin (m + 1)` with `m + 3` leaves (`Sum.inl i`) and `m + 1`
degree-3 spine nodes (`Sum.inr j`) forming a path `pathGraph (m + 1)`. -/
private def bambooTree (m : ℕ) : SimpleGraph (Fin (m + 3) ⊕ Fin (m + 1)) where
  Adj x y := match x, y with
    | .inr j₁, .inr j₂ => (SimpleGraph.pathGraph (m + 1)).Adj j₁ j₂
    | .inl i, .inr j =>
        (i.val = 0 ∧ j.val = 0) ∨ (i.val = m + 2 ∧ j.val = m) ∨
          (1 ≤ i.val ∧ i.val ≤ m + 1 ∧ i.val = j.val + 1)
    | .inr j, .inl i =>
        (i.val = 0 ∧ j.val = 0) ∨ (i.val = m + 2 ∧ j.val = m) ∨
          (1 ≤ i.val ∧ i.val ≤ m + 1 ∧ i.val = j.val + 1)
    | .inl _, .inl _ => False
  symm := ⟨fun x y => by
    rcases x with i | j <;> rcases y with i' | j'
    · exact id
    · exact id
    · exact id
    · exact (SimpleGraph.pathGraph (m + 1)).adj_comm j j' |>.mp⟩
  loopless := ⟨fun x => by
    rcases x with i | j
    · exact id
    · exact (SimpleGraph.pathGraph (m + 1)).loopless.irrefl j⟩

private def bambooLeafParent (m : ℕ) (i : Fin (m + 3)) : Fin (m + 1) :=
  if h0 : i.val = 0 then ⟨0, by omega⟩
  else if hm : i.val = m + 2 then ⟨m, by omega⟩
  else ⟨i.val - 1, by omega⟩

private theorem bambooTree_inl_adj_iff (m : ℕ) (i : Fin (m + 3)) (j : Fin (m + 1)) :
    (bambooTree m).Adj (.inl i) (.inr j) ↔ j = bambooLeafParent m i := by
  simp only [bambooTree, bambooLeafParent, Fin.ext_iff]
  split_ifs with h0 hm <;> dsimp only <;> omega

private theorem bambooTree_isTree (m : ℕ) : (bambooTree m).IsTree := by
  classical
  have hpath_conn := SimpleGraph.connected_pathGraph_add_one m
  have hconn : (bambooTree m).Connected := by
    let ι : SimpleGraph.pathGraph (m + 1) →g bambooTree m := ⟨Sum.inr, fun h => h⟩
    have hsp : ∀ j : Fin (m + 1), (bambooTree m).Reachable (.inr 0) (.inr j) := fun j =>
      (hpath_conn 0 j).map ι
    have hall : ∀ x : Fin (m + 3) ⊕ Fin (m + 1), (bambooTree m).Reachable (.inr 0) x
      | .inr j => hsp j
      | .inl i => (hsp (bambooLeafParent m i)).trans
          ((bambooTree_inl_adj_iff m i (bambooLeafParent m i)).mpr rfl).symm.reachable
    exact (SimpleGraph.connected_iff _).mpr ⟨fun x y => (hall x).symm.trans (hall y), ⟨.inr 0⟩⟩
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨hconn, ?_⟩
  let leafEdge : Fin (m + 3) → Sym2 (Fin (m + 3) ⊕ Fin (m + 1)) :=
    fun i => s(.inl i, .inr (bambooLeafParent m i))
  let spineEdge : Fin m → Sym2 (Fin (m + 3) ⊕ Fin (m + 1)) :=
    fun j => s(.inr ⟨j.1, by omega⟩, .inr ⟨j.1 + 1, by omega⟩)
  let eSet : Fin (m + 3) ⊕ Fin m → (bambooTree m).edgeSet :=
    Sum.elim
      (fun i => ⟨leafEdge i, (bambooTree_inl_adj_iff m i _).mpr rfl⟩)
      (fun j => ⟨spineEdge j, SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)⟩)
  have hbij : Function.Bijective eSet := by
    refine ⟨?_, ?_⟩
    · rintro (i₁ | j₁) (i₂ | j₂) h
      · have h' := Sym2.eq_iff.mp (congrArg Subtype.val h)
        rcases h' with ⟨h1, _⟩ | ⟨h1, _⟩
        · exact congrArg Sum.inl (Sum.inl.inj h1)
        · cases h1
      · have h' := Sym2.eq_iff.mp (congrArg Subtype.val h)
        rcases h' with ⟨h1, _⟩ | ⟨h1, _⟩ <;> cases h1
      · have h' := Sym2.eq_iff.mp (congrArg Subtype.val h)
        rcases h' with ⟨h1, _⟩ | ⟨_, h2⟩
        · cases h1
        · cases h2
      · have h' := Sym2.eq_iff.mp (congrArg Subtype.val h)
        rcases h' with ⟨h1, _⟩ | ⟨h1, h2⟩
        · have hv := congrArg Fin.val (Sum.inr.inj h1)
          exact congrArg Sum.inr (Fin.ext hv)
        · have hv1 := congrArg Fin.val (Sum.inr.inj h1)
          have hv2 := congrArg Fin.val (Sum.inr.inj h2)
          dsimp only at hv1 hv2; omega
    · rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ x y =>
        rcases x with i | j <;> rcases y with i' | j'
        · exact False.elim he
        · have hj := (bambooTree_inl_adj_iff m i j').mp he
          subst hj
          exact ⟨.inl i, rfl⟩
        · have hj := (bambooTree_inl_adj_iff m i' j).mp he.symm
          subst hj
          exact ⟨.inl i', Subtype.ext Sym2.eq_swap⟩
        · rcases SimpleGraph.pathGraph_adj.mp he with h | h
          · exact ⟨.inr ⟨j.1, by omega⟩, Subtype.ext (Sym2.eq_iff.mpr
              (Or.inl ⟨rfl, congrArg Sum.inr (Fin.ext h)⟩))⟩
          · exact ⟨.inr ⟨j'.1, by omega⟩, Subtype.ext (Sym2.eq_iff.mpr
              (Or.inr ⟨rfl, congrArg Sum.inr (Fin.ext h)⟩))⟩
  rw [← Nat.card_eq_of_bijective eSet hbij, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

private theorem bambooTree_deg_inl (m : ℕ) (i : Fin (m + 3)) :
    ((bambooTree m).neighborSet (.inl i)).ncard = 1 := by
  have heq : (bambooTree m).neighborSet (.inl i) = {.inr (bambooLeafParent m i)} := by
    ext x
    rcases x with i' | j
    · simp [bambooTree]
    · simp [bambooTree_inl_adj_iff]
  rw [heq, Set.ncard_singleton]

private theorem bambooTree_deg_inr (m : ℕ) (j : Fin (m + 1)) :
    ((bambooTree m).neighborSet (.inr j)).ncard = 3 := by
  classical
  let s : Finset (Fin (m + 3) ⊕ Fin (m + 1)) :=
    if h0 : j.val = 0 then
      if hm : m = 0 then {.inl ⟨0, by omega⟩, .inl ⟨1, by omega⟩, .inl ⟨2, by omega⟩}
      else {.inl ⟨0, by omega⟩, .inl ⟨1, by omega⟩, .inr ⟨1, by omega⟩}
    else if hm : j.val = m then
      {.inl ⟨m + 1, by omega⟩, .inl ⟨m + 2, by omega⟩, .inr ⟨m - 1, by omega⟩}
    else
      {.inl ⟨j.1 + 1, by omega⟩, .inr ⟨j.1 - 1, by omega⟩, .inr ⟨j.1 + 1, by omega⟩}
  have heq : (bambooTree m).neighborSet (.inr j) = (s : Set _) := by
    ext x
    simp only [SimpleGraph.mem_neighborSet, Finset.mem_coe, s]
    rcases x with i | j'
    · rw [SimpleGraph.adj_comm, bambooTree_inl_adj_iff]
      split_ifs with h0 hm1 hm2 <;>
        simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq, or_false,
          Fin.ext_iff, bambooLeafParent] <;>
        (split_ifs <;> dsimp only <;> omega)
    · change (SimpleGraph.pathGraph (m + 1)).Adj j j' ↔ _
      rw [SimpleGraph.pathGraph_adj]
      have hj := j.2; have hj' := j'.2
      split_ifs with h0 hm1 hm2 <;>
        simp only [Finset.mem_insert, Finset.mem_singleton, reduceCtorEq, or_self, iff_false,
          false_or, Sum.inr.injEq, Fin.ext_iff] <;> omega
  rw [heq, Set.ncard_coe_finset]
  dsimp only [s]
  split_ifs with h0 hm1 hm2
  · rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]),
      Finset.card_pair (by simp [Fin.ext_iff])]
  · rw [Finset.card_insert_of_notMem (by simp), Finset.card_pair (by simp)]
  · rw [Finset.card_insert_of_notMem (by simp [Fin.ext_iff]), Finset.card_pair (by simp)]
  · rw [Finset.card_insert_of_notMem (by simp),
      Finset.card_pair (by intro h; have := congrArg Fin.val (Sum.inr.inj h); dsimp at this; omega)]

/-- **Explicit linear rank-decomposition from a vertex permutation** (`main.tex:169-171`):
every permutation `p : Fin n ≃ V` (for `n ≥ 1`) induces a genuine linear `RankDecomposition` of `G`
whose width equals `linearWidth G p`, witnessing `G.rankwidth ≤ linearWidth G p`. -/
theorem exists_linear_rankDecomposition_of_perm {V : Type*} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (p : Fin (Fintype.card V) ≃ V) :
    ∃ (I : Type) (_ : Fintype I) (D : RankDecomposition G I),
      D.IsLinear ∧ D.width = linearWidth G p ∧
        D.flops ≤ 4 * Fintype.card V * 2 ^ linearWidth G p := by
  classical
  let n := Fintype.card V
  have hn_pos : 1 ≤ n := Fintype.card_pos_iff.mpr inferInstance
  by_cases hn1 : n = 1
  · let D : RankDecomposition G Unit :=
      { tree := ⊥
        isTree := SimpleGraph.IsTree.of_subsingleton
        degree_le_three := fun _ => by simp
        leaf :=
          { toFun := fun _ => ⟨(), by simp⟩
            invFun := fun _ => p ⟨0, by omega⟩
            left_inv := fun v => by
              have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
              exact Subsingleton.elim _ v
            right_inv := fun ⟨(), _⟩ => rfl }
        nonleaf_degree_three := fun _ h => by simp at h }
    have hlin : D.IsLinear := by
      refine ⟨0, ⟨{ toFun := fun ⟨_, h⟩ => absurd h (by simp [D])
                    invFun := fun i => i.elim0
                    left_inv := fun ⟨_, h⟩ => absurd h (by simp [D])
                    right_inv := fun i => i.elim0
                    map_rel_iff' := fun {a _} => absurd a.2 (by simp [D]) }⟩⟩
    have hw : D.width = 0 := Nat.eq_zero_of_le_zero (D.width_le_iff.mpr fun _ _ h => False.elim h)
    have hlw : linearWidth G p = 0 :=
      Nat.eq_zero_of_le_zero ((linearWidth_le_half G p).trans (by omega))
    refine ⟨Unit, inferInstance, D, hlin, hw.trans hlw.symm, ?_⟩
    simpa [hw, hlw] using hlin.flops_le_linear
  · by_cases hn2 : n = 2
    · let T2 : SimpleGraph (Fin 2) := SimpleGraph.pathGraph 2
      have hT2_deg : ∀ i : Fin 2, (T2.neighborSet i).ncard = 1 := fun i => by
        fin_cases i
        · have h : T2.neighborSet 0 = {1} := by ext j; fin_cases j <;> decide
          change (T2.neighborSet 0).ncard = 1; rw [h, Set.ncard_singleton]
        · have h : T2.neighborSet 1 = {0} := by ext j; fin_cases j <;> decide
          change (T2.neighborSet 1).ncard = 1; rw [h, Set.ncard_singleton]
      let e2 : V ≃ Fin 2 := p.symm.trans (finCongr hn2)
      let D : RankDecomposition G (Fin 2) :=
        { tree := T2
          isTree := SimpleGraph.isTree_pathGraph_add_one 1
          degree_le_three := fun i => by rw [hT2_deg]; omega
          leaf :=
            { toFun := fun v => ⟨e2 v, by rw [hT2_deg]⟩
              invFun := fun t => e2.symm t.1
              left_inv := fun v => e2.symm_apply_apply v
              right_inv := fun t => Subtype.ext (e2.apply_symm_apply t.1) }
          nonleaf_degree_three := fun i h => by rw [hT2_deg] at h; omega }
      have hlin : D.IsLinear := by
        have hnot : ∀ i : Fin 2, ¬ (1 < (D.tree.neighborSet i).ncard) := fun i h => by
          change 1 < (T2.neighborSet i).ncard at h
          rw [hT2_deg] at h; omega
        refine ⟨0, ⟨{ toFun := fun ⟨i, h⟩ => absurd h (hnot i)
                      invFun := fun i => i.elim0
                      left_inv := fun ⟨i, h⟩ => absurd h (hnot i)
                      right_inv := fun i => i.elim0
                      map_rel_iff' := fun {a _} => absurd a.2 (hnot a.1) }⟩⟩
      have hcut01 : D.edgeSide 0 1 = prefixSet p 1 := by
        ext v
        simp only [BranchDecomposition.mem_edgeSide_iff, prefixSet, Set.mem_ofPred_eq]
        have hside01 : D.tree.treeEdgeSide 0 1 = {0} := by
          ext j; fin_cases j
          · simp [D.tree.self_mem_treeEdgeSide]
          · simp [D.isTree.notMem_treeEdgeSide (by decide : T2.Adj 0 1)]
        rw [hside01]
        simp only [Set.mem_singleton_iff, D, e2, Equiv.trans_apply, finCongr_apply, Fin.ext_iff,
          Fin.val_zero]
        change (p.symm v).val = 0 ↔ (p.symm v).val < 1
        omega
      have hw : D.width = linearWidth G p := by
        apply le_antisymm
        · rw [D.width_le_iff]
          intro u v huv
          have hcases : (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) := by
            fin_cases u <;> fin_cases v <;> simp_all
          rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · unfold RankDecomposition.edgeCutRank
            rw [hcut01]
            exact prefixCutRank_le_linearWidth G p (by omega)
          · rw [D.edgeCutRank_symm (by decide : T2.Adj 0 1)]
            unfold RankDecomposition.edgeCutRank
            rw [hcut01]
            exact prefixCutRank_le_linearWidth G p (by omega)
        · rw [linearWidth_le_iff]
          intro i hi
          have hi2 : i = 0 ∨ i = 1 ∨ i = 2 := by omega
          rcases hi2 with rfl | rfl | rfl
          · have hemp : prefixSet p 0 = ∅ := by ext v; simp [prefixSet]
            simp [prefixCutRank, hemp]
          · have := D.edgeCutRank_le_width (by decide : T2.Adj 0 1)
            unfold RankDecomposition.edgeCutRank at this
            rwa [hcut01] at this
          · have huniv : prefixSet p 2 = Set.univ := by
              ext v; simp only [prefixSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
              have := (p.symm v).2; omega
            simp [prefixCutRank, huniv]
      exact ⟨Fin 2, inferInstance, D, hlin, hw, hw ▸ hlin.flops_le_linear⟩
    · obtain ⟨m, hm⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
      let eV : V ≃ Fin (m + 3) := p.symm.trans (finCongr hm)
      let D : RankDecomposition G (Fin (m + 3) ⊕ Fin (m + 1)) :=
        { tree := bambooTree m
          isTree := bambooTree_isTree m
          degree_le_three := fun x => by
            rcases x with i | j
            · rw [bambooTree_deg_inl]; omega
            · rw [bambooTree_deg_inr]
          leaf :=
            { toFun := fun v => ⟨.inl (eV v), by rw [bambooTree_deg_inl]⟩
              invFun := fun x => match x with
                | ⟨.inl i, _⟩ => eV.symm i
                | ⟨.inr j, h⟩ => absurd h (by rw [bambooTree_deg_inr]; omega)
              left_inv := fun v => eV.symm_apply_apply v
              right_inv := fun x => by
                rcases x with ⟨i | j, h⟩
                · exact Subtype.ext (congrArg Sum.inl (eV.apply_symm_apply i))
                · exact absurd h (by rw [bambooTree_deg_inr]; omega) }
          nonleaf_degree_three := fun x h => by
            rcases x with i | j
            · rw [bambooTree_deg_inl] at h; omega
            · exact bambooTree_deg_inr m j }
      have hnot_inl : ∀ i : Fin (m + 3),
          Sum.inl i ∉ ({v | 1 < (D.tree.neighborSet v).ncard} : Set _) := fun i h => by
        change 1 < ((bambooTree m).neighborSet (.inl i)).ncard at h
        rw [bambooTree_deg_inl] at h; omega
      have hmem_inr : ∀ j : Fin (m + 1),
          Sum.inr j ∈ ({v | 1 < (D.tree.neighborSet v).ncard} : Set _) := fun j => by
        change 1 < ((bambooTree m).neighborSet (.inr j)).ncard
        rw [bambooTree_deg_inr]; omega
      have hlin : D.IsLinear := by
        refine ⟨m + 1, ⟨{
          toFun := fun x => match x with
            | ⟨.inr j, _⟩ => j
            | ⟨.inl i, h⟩ => absurd h (hnot_inl i)
          invFun := fun j => ⟨.inr j, hmem_inr j⟩
          left_inv := fun x => by
            rcases x with ⟨i | j, h⟩
            · exact absurd h (hnot_inl i)
            · rfl
          right_inv := fun _ => rfl
          map_rel_iff' := fun {a b} => by
            rcases a with ⟨i₁ | j₁, h₁⟩ <;> rcases b with ⟨i₂ | j₂, h₂⟩
            · exact absurd h₁ (hnot_inl i₁)
            · exact absurd h₁ (hnot_inl i₁)
            · exact absurd h₂ (hnot_inl i₂)
            · rfl }⟩⟩
      have hspine_cut : ∀ (j : ℕ) (hj : j + 1 < m + 1),
          D.edgeSide (.inr ⟨j, by omega⟩) (.inr ⟨j + 1, hj⟩) = prefixSet p (j + 2) := by
        intro j hj
        let s : Fin (m + 3) ⊕ Fin (m + 1) := .inr ⟨j, by omega⟩
        let t : Fin (m + 3) ⊕ Fin (m + 1) := .inr ⟨j + 1, hj⟩
        let A : Set (Fin (m + 3) ⊕ Fin (m + 1)) :=
          {x | match x with | .inr k => k.val ≤ j | .inl i => i.val < j + 2}
        have hside : (bambooTree m).treeEdgeSide s t = A := by
          ext x
          rw [SimpleGraph.mem_treeEdgeSide_iff]
          constructor
          · intro hx
            obtain ⟨w⟩ := hx
            have hinv : ∀ {z y : Fin (m + 3) ⊕ Fin (m + 1)},
                ((bambooTree m).deleteEdges {s(s, t)}).Walk z y → y = s → z ∈ A := by
              intro z y q
              induction q with
              | nil => rintro rfl; simp [A, s]
              | @cons a b _ hab _ ih =>
                intro hys
                have hbA : b ∈ A := ih hys
                obtain ⟨habT, hne⟩ := SimpleGraph.deleteEdges_adj.mp hab
                rcases a with ia | ja <;> rcases b with ib | jb
                · exact False.elim habT
                · have hpar := (bambooTree_inl_adj_iff m ia jb).mp habT
                  simp only [A, Set.mem_ofPred_eq] at hbA ⊢
                  have hval := congrArg Fin.val hpar
                  simp only [bambooLeafParent] at hval
                  split_ifs at hval <;> dsimp only at hval <;> omega
                · have hpar := (bambooTree_inl_adj_iff m ib ja).mp habT.symm
                  simp only [A, Set.mem_ofPred_eq] at hbA ⊢
                  have hval := congrArg Fin.val hpar
                  simp only [bambooLeafParent] at hval
                  split_ifs at hval <;> dsimp only at hval <;> omega
                · rcases SimpleGraph.pathGraph_adj.mp habT with h | h
                  · simp only [A, Set.mem_ofPred_eq] at hbA ⊢; omega
                  · simp only [A, Set.mem_ofPred_eq] at hbA ⊢
                    by_contra hgt
                    have hja : ja.val = j + 1 := by omega
                    have hjb : jb.val = j := by omega
                    have ha_eq : (Sum.inr ja : Fin (m + 3) ⊕ Fin (m + 1)) = t :=
                      congrArg Sum.inr (Fin.ext hja)
                    have hb_eq : (Sum.inr jb : Fin (m + 3) ⊕ Fin (m + 1)) = s :=
                      congrArg Sum.inr (Fin.ext hjb)
                    exact hne (by simp [ha_eq, hb_eq, Sym2.eq_swap])
            exact hinv w.reverse rfl
          · intro hx
            have hreach_sp : ∀ (k : ℕ) (hk : k ≤ j),
                ((bambooTree m).deleteEdges {s(s, t)}).Reachable s (.inr ⟨k, by omega⟩) := by
              have hdown : ∀ d (k : ℕ) (hk : k + d = j),
                  ((bambooTree m).deleteEdges {s(s, t)}).Reachable s (.inr ⟨k, by omega⟩) := by
                intro d
                induction d with
                | zero =>
                  intro k hk
                  have : (⟨k, by omega⟩ : Fin (m + 1)) = ⟨j, by omega⟩ := Fin.ext (by omega)
                  rw [this]
                | succ d ih =>
                  intro k hk
                  have h1 := ih (k + 1) (by omega)
                  have hadj' : ((bambooTree m).deleteEdges {s(s, t)}).Adj
                      (.inr ⟨k + 1, by omega⟩) (.inr ⟨k, by omega⟩) := by
                    rw [SimpleGraph.deleteEdges_adj]
                    refine ⟨SimpleGraph.pathGraph_adj.mpr (Or.inr rfl), ?_⟩
                    intro heq
                    rcases Sym2.eq_iff.mp heq with ⟨_, h2'⟩ | ⟨h1', _⟩
                    · have := congrArg Fin.val (Sum.inr.inj h2'); dsimp [t] at this; omega
                    · have := congrArg Fin.val (Sum.inr.inj h1'); dsimp [t] at this; omega
                  exact h1.trans hadj'.reachable
              intro k hk
              exact hdown (j - k) k (by omega)
            rcases x with i | k
            · simp only [A, Set.mem_ofPred_eq] at hx
              have hpar_le : (bambooLeafParent m i).val ≤ j := by
                simp only [bambooLeafParent]
                split_ifs <;> dsimp only <;> omega
              have hadj' : ((bambooTree m).deleteEdges {s(s, t)}).Adj
                  (.inr (bambooLeafParent m i)) (.inl i) := by
                rw [SimpleGraph.deleteEdges_adj]
                refine ⟨((bambooTree_inl_adj_iff m i _).mpr rfl).symm, ?_⟩
                intro heq
                rcases Sym2.eq_iff.mp heq with ⟨_, h2'⟩ | ⟨_, h2'⟩ <;> simp [s, t] at h2'
              exact (hreach_sp (bambooLeafParent m i).val hpar_le).trans hadj'.reachable
            · exact hreach_sp k.val hx
        ext v
        simp only [BranchDecomposition.mem_edgeSide_iff]
        change (Sum.inl (eV v) : Fin (m + 3) ⊕ Fin (m + 1)) ∈ (bambooTree m).treeEdgeSide s t ↔ _
        rw [hside]
        simp only [A, Set.mem_ofPred_eq, eV, Equiv.trans_apply, finCongr_apply, Fin.val_cast,
          prefixSet]
      have hleaf_cut : ∀ (i : Fin (m + 3)) (j : Fin (m + 1)),
          (bambooTree m).Adj (.inl i) (.inr j) → D.edgeSide (.inl i) (.inr j) = {eV.symm i} := by
        intro i j hij
        have hside_eq : (bambooTree m).treeEdgeSide (.inl i) (.inr j) = {.inl i} := by
          rw [D.isTree.treeEdgeSide_eq_singleton_union_biUnion hij]
          have huniq : ∀ u, (bambooTree m).Adj (.inl i) u → u = .inr j := fun u hu => by
            rcases u with _ | j''
            · exact False.elim hu
            · rw [bambooTree_inl_adj_iff] at hu hij
              exact congrArg Sum.inr (hu.trans hij.symm)
          ext w
          simp only [Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_sdiff,
            SimpleGraph.mem_neighborSet, or_iff_left_iff_imp]
          rintro ⟨u, ⟨hu, hne⟩, _⟩
          exact absurd (huniq u hu) hne
        ext w
        simp only [BranchDecomposition.mem_edgeSide_iff, Set.mem_singleton_iff]
        change (Sum.inl (eV w) : Fin (m + 3) ⊕ Fin (m + 1)) ∈
          (bambooTree m).treeEdgeSide (.inl i) (.inr j) ↔ _
        rw [hside_eq]
        simp only [Set.mem_singleton_iff, Sum.inl.injEq]
        exact eV.eq_symm_apply.symm
      have hleaf_le_lw : ∀ (i : Fin (m + 3)) (j : Fin (m + 1)),
          (bambooTree m).Adj (.inl i) (.inr j) →
          D.edgeCutRank (.inl i) (.inr j) ≤ linearWidth G p := by
        intro i j hij
        have hle1 : D.edgeCutRank (.inl i) (.inr j) ≤ 1 :=
          D.edgeCutRank_le_one_of_leaf hij (by rw [bambooTree_deg_inl])
        by_cases h0 : D.edgeCutRank (.inl i) (.inr j) = 0
        · omega
        · have hcr_ne0 : G.cutRank {eV.symm i} ≠ 0 := by
            unfold RankDecomposition.edgeCutRank at h0
            rwa [hleaf_cut i j hij] at h0
          have hex : ∃ w, G.Adj (eV.symm i) w := by
            by_contra hno; push Not at hno
            apply hcr_ne0
            rw [G.cutRank_eq_zero_iff]
            rintro a rfl b _ hadj; exact hno b hadj
          obtain ⟨w, hw⟩ := hex
          let a := p.symm (eV.symm i)
          let b := p.symm w
          have hab : a.val ≠ b.val := fun h => hw.ne (p.symm.injective (Fin.ext h))
          have hge1 : 1 ≤ linearWidth G p := by
            have hstep : ∀ x y : V, G.Adj x y → (p.symm x).val < (p.symm y).val →
                1 ≤ linearWidth G p := fun x y hxy hlt => by
              have hne0 : prefixCutRank G p ((p.symm x).val + 1) ≠ 0 := by
                unfold prefixCutRank; rw [ne_eq, G.cutRank_eq_zero_iff]; push Not
                exact ⟨x, by simp [prefixSet], y, by simp [prefixSet]; omega, hxy⟩
              have := prefixCutRank_le_linearWidth G p (i := (p.symm x).val + 1) (by omega)
              omega
            rcases lt_or_gt_of_ne hab with hlt | hgt
            · exact hstep (eV.symm i) w hw hlt
            · exact hstep w (eV.symm i) hw.symm hgt
          omega
      have hwidth_eq : D.width = linearWidth G p := by
        apply le_antisymm
        · rw [D.width_le_iff]
          intro u v huv
          rcases u with i | j <;> rcases v with i' | j'
          · exact False.elim huv
          · exact hleaf_le_lw i j' huv
          · rw [D.edgeCutRank_symm huv.symm]
            exact hleaf_le_lw i' j huv.symm
          · rcases SimpleGraph.pathGraph_adj.mp huv with h | h
            · have hj' : j' = ⟨j.1 + 1, by omega⟩ := Fin.ext (by simp [h])
              rw [hj']
              unfold RankDecomposition.edgeCutRank
              rw [hspine_cut j.1 (by omega)]
              exact prefixCutRank_le_linearWidth G p (by omega)
            · rw [D.edgeCutRank_symm huv.symm]
              have hj : j = ⟨j'.1 + 1, by omega⟩ := Fin.ext (by simp [h])
              rw [hj]
              unfold RankDecomposition.edgeCutRank
              rw [hspine_cut j'.1 (by omega)]
              exact prefixCutRank_le_linearWidth G p (by omega)
        · rw [linearWidth_le_iff]
          intro i hi
          by_cases hi0 : i = 0
          · subst hi0
            have hemp : prefixSet p 0 = ∅ := by ext v; simp [prefixSet]
            simp [prefixCutRank, hemp]
          · by_cases hi1 : i = 1
            · subst hi1
              have hadj0 : (bambooTree m).Adj (.inl ⟨0, by omega⟩) (.inr ⟨0, by omega⟩) :=
                (bambooTree_inl_adj_iff m ⟨0, by omega⟩ ⟨0, by omega⟩).mpr (by
                  simp [bambooLeafParent])
              have hcut0 :
                  D.edgeSide (.inl ⟨0, by omega⟩) (.inr ⟨0, by omega⟩) = prefixSet p 1 := by
                rw [hleaf_cut _ _ hadj0]
                ext v
                simp only [Set.mem_singleton_iff, prefixSet, Set.mem_ofPred_eq, eV.eq_symm_apply]
                simp only [eV, Equiv.trans_apply, finCongr_apply, Fin.ext_iff, Fin.val_cast]
                omega
              have := D.edgeCutRank_le_width hadj0
              unfold RankDecomposition.edgeCutRank at this
              rwa [hcut0] at this
            · by_cases hin : i = n
              · subst hin
                have huniv : prefixSet p n = Set.univ := by
                  ext v; simp only [prefixSet, Set.mem_ofPred_eq, Set.mem_univ, iff_true]
                  exact (p.symm v).2
                simp [prefixCutRank, huniv]
              · by_cases hin1 : i = n - 1
                · subst hin1
                  have hadj_last :
                      (bambooTree m).Adj (.inl ⟨m + 2, by omega⟩) (.inr ⟨m, by omega⟩) :=
                    (bambooTree_inl_adj_iff m ⟨m + 2, by omega⟩ ⟨m, by omega⟩).mpr (by
                      simp [bambooLeafParent])
                  have hcut_last : D.edgeSide (.inl ⟨m + 2, by omega⟩) (.inr ⟨m, by omega⟩) =
                      (prefixSet p (n - 1))ᶜ := by
                    rw [hleaf_cut _ _ hadj_last]
                    ext v
                    simp only [Set.mem_singleton_iff, Set.mem_compl_iff, prefixSet,
                      Set.mem_ofPred_eq, not_lt, eV.eq_symm_apply]
                    simp only [eV, Equiv.trans_apply, finCongr_apply, Fin.ext_iff, Fin.val_cast]
                    have hv := (p.symm v).2
                    omega
                  have := D.edgeCutRank_le_width hadj_last
                  unfold RankDecomposition.edgeCutRank at this
                  rw [hcut_last, G.cutRank_compl_set] at this
                  exact this
                · have hj : (i - 2) + 1 < m + 1 := by omega
                  have hadj_sp : (bambooTree m).Adj (.inr ⟨i - 2, by omega⟩)
                      (.inr ⟨(i - 2) + 1, hj⟩) := SimpleGraph.pathGraph_adj.mpr (Or.inl rfl)
                  have := D.edgeCutRank_le_width hadj_sp
                  unfold RankDecomposition.edgeCutRank at this
                  rw [hspine_cut (i - 2) hj, show i - 2 + 2 = i by omega] at this
                  exact this
      exact ⟨Fin (m + 3) ⊕ Fin (m + 1), inferInstance, D, hlin, hwidth_eq,
        hwidth_eq ▸ hlin.flops_le_linear⟩

/-- Any vertex permutation `p : Fin (Fintype.card V) ≃ V` upper-bounds `SimpleGraph.rankwidth`:
`G.rankwidth ≤ linearWidth G p`. -/
theorem rankwidth_le_linearWidth {V : Type*} [Fintype V] (G : SimpleGraph V)
    (p : Fin (Fintype.card V) ≃ V) :
    G.rankwidth ≤ linearWidth G p := by
  by_cases hV : Nonempty V
  · obtain ⟨_, _, D, _, hw, _⟩ := exists_linear_rankDecomposition_of_perm G p
    exact hw ▸ D.rankwidth_le_width
  · have : Subsingleton V := ⟨fun a _ => (hV ⟨a⟩).elim⟩
    rw [SimpleGraph.rankwidth_le_iff]
    exact Or.inl this

end Papers.arxiv_2603_06764
