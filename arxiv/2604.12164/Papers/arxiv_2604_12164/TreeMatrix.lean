module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. Skums, "Phylogenetic Inference under the
   Balanced Minimum Evolution Criterion via Semidefinite Programming", arXiv:2604.12164 (v1),
   https://arxiv.org/abs/2604.12164v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.PhylogeneticTree.PathDistance
public import PaperLib.Optimization.BurerMonteiro.FactorizedSDP
public import Mathlib.Analysis.Matrix.Order

import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Matrix Formulation of the Rooted Balanced Minimum Evolution Problem

This module formalizes Section 2.1 ("Matrix formulation of the BME problem") of Skums (2026,
`arXiv:2604.12164v1`) on canonical `BinaryTreeShape` and `PhylogeneticTree` carriers:

1. Lowest common ancestor depth $\sigma_{ij}$ on binary tree shapes, tree height $K$, the identity
   $\delta_{ij} = \rho_i + \rho_j - 2\sigma_{ij}$, and the full-binary-tree Kraft equality
   $\sum_i 2^{-\rho_i} = 1$ together with its level-$k$ subtree refinement.
2. Level-$k$ cluster matrices $B^{(k)}$ and their explicit cluster-indicator factorization
   $B^{(k)} = (U^{(k)})^\top U^{(k)}$ yielding positive semidefiniteness (Lemma 1(i)).
3. The telescoping representation $\Sigma = \sum_{k=0}^K \beta_k B^{(k)}$ with $\beta_0 = 1$ and
   $\beta_k = 3 \cdot 4^{k-1}$ for $k \ge 1$, proving $\Sigma \succeq 0$ (Lemma 1(ii)).
4. The Hadamard-product matrix formulations
   $F_{\mathrm{rooted}}(T) = \langle D, \zeta \zeta^\top \circ \Sigma \rangle =
   \sum_{k=0}^K \beta_k \langle D, \zeta \zeta^\top \circ B^{(k)} \rangle$
   and Schur-product positive semidefiniteness $\zeta \zeta^\top \circ B^{(k)} \succeq 0$.

## Main declarations

- `Papers.arxiv_2604_12164.lcaDepth`, `Papers.arxiv_2604_12164.treeHeight`,
  `Papers.arxiv_2604_12164.exists_leafDepth_eq_treeHeight`,
  `Papers.arxiv_2604_12164.treeHeight_eq_sup'_leafDepth`,
  `Papers.arxiv_2604_12164.leafDist_add_two_mul_lcaDepth`,
  `Papers.arxiv_2604_12164.sum_dyadic_eq_one`,
  `Papers.arxiv_2604_12164.sum_dyadic_lcaDepth_ge_eq`.
- `Papers.arxiv_2604_12164.nodesAtDepth`, `Papers.arxiv_2604_12164.clusterIndicatorMat`,
  `Papers.arxiv_2604_12164.clusterMatrix`, `Papers.arxiv_2604_12164.clusterMatrix_eq_gram`,
  `Papers.arxiv_2604_12164.clusterMatrix_posSemidef`.
- `Papers.arxiv_2604_12164.rootedBeta`, `Papers.arxiv_2604_12164.sigmaMatrix`,
  `Papers.arxiv_2604_12164.sigmaMatrix_eq_sum_clusterMatrix`,
  `Papers.arxiv_2604_12164.sigmaMatrix_posSemidef`.
- `Papers.arxiv_2604_12164.dyadicWeight`, `Papers.arxiv_2604_12164.bmeObjRooted`,
  `Papers.arxiv_2604_12164.bmeObjRooted_eq_sdpObj_sigma`,
  `Papers.arxiv_2604_12164.bmeObjRooted_eq_sum_cluster`,
  `Papers.arxiv_2604_12164.dyadicGram_hadamard_clusterMatrix_posSemidef`,
  `Papers.arxiv_2604_12164.phylogeneticTree_bmeObjRooted_eq_sdpObj_sigma`.

## Source correspondence

- `main.tex` (`arXiv:2604.12164v1`):
  - Section 2.1 (L89–110), `\label{eq:BMEobjMatr}`: `lcaDepth`, `leafDist_add_two_mul_lcaDepth`,
    `dyadicWeight`, `sigmaMatrix`, `bmeObjRooted_eq_sdpObj_sigma`.
  - `\label{lem:PSD}` (L152–173): `clusterIndicatorMat`, `clusterMatrix_eq_gram`,
    `clusterMatrix_posSemidef`, `sigmaMatrix_eq_sum_clusterMatrix`, `sigmaMatrix_posSemidef`.
  - `\label{eq:matrformBME}` (L175–186): `bmeObjRooted_eq_sum_cluster`,
    `dyadicGram_hadamard_clusterMatrix_posSemidef`.

## Formalization Notes

None. Equation `\label{eq:matrformBME}` (`main.tex:178`) writes the upper summation index as $H$
where $K$ is the tree height bound; both denote the same height bound.
-/

public section

namespace Papers.arxiv_2604_12164

open scoped Matrix

/-! ### 1. Tree Height, Lowest Common Ancestor Depth, and Kraft Equalities -/

section TreeHeight

variable {α : Type*}

/-- Maximum root-to-leaf height $K = \max_i \rho_i$ of a binary tree shape. -/
@[expose] def treeHeight : BinaryTreeShape α → ℕ
  | .leaf _ => 0
  | .branch l r => max (treeHeight l) (treeHeight r) + 1

theorem treeHeight_leaf (a : α) : treeHeight (.leaf a : BinaryTreeShape α) = 0 := rfl

theorem treeHeight_branch (l r : BinaryTreeShape α) :
    treeHeight (.branch l r : BinaryTreeShape α) = max (treeHeight l) (treeHeight r) + 1 := rfl

/-- `treeHeight t` is bounded above by the number of internal branches `t.numBranches`. -/
theorem treeHeight_le_numBranches (t : BinaryTreeShape α) : treeHeight t ≤ t.numBranches := by
  induction t with
  | leaf _ => simp [treeHeight_leaf]
  | branch l r ihl ihr =>
    rw [treeHeight_branch, BinaryTreeShape.numBranches_branch]
    omega

end TreeHeight

section TreeGeometry

variable {α : Type*} [DecidableEq α]

/-- Depth of the lowest common ancestor $\sigma_{a b}$ of two leaf labels `a` and `b` in a binary
tree shape `t`, returning `0` when `a` and `b` lie in different top-level subtrees or at a leaf. -/
@[expose] def lcaDepth : BinaryTreeShape α → α → α → ℕ
  | .leaf _, _, _ => 0
  | .branch l r, a, b =>
    if a ∈ l.leafLabels ∧ b ∈ l.leafLabels then lcaDepth l a b + 1
    else if a ∈ r.leafLabels ∧ b ∈ r.leafLabels then lcaDepth r a b + 1
    else 0

theorem lcaDepth_leaf (c a b : α) : lcaDepth (.leaf c : BinaryTreeShape α) a b = 0 := rfl

theorem lcaDepth_branch (l r : BinaryTreeShape α) (a b : α) :
    lcaDepth (.branch l r : BinaryTreeShape α) a b =
      if a ∈ l.leafLabels ∧ b ∈ l.leafLabels then lcaDepth l a b + 1
      else if a ∈ r.leafLabels ∧ b ∈ r.leafLabels then lcaDepth r a b + 1
      else 0 := rfl

@[simp]
theorem lcaDepth_branch_left {l r : BinaryTreeShape α} {a b : α}
    (ha : a ∈ l.leafLabels) (hb : b ∈ l.leafLabels) :
    lcaDepth (.branch l r : BinaryTreeShape α) a b = lcaDepth l a b + 1 := by
  simp [lcaDepth_branch, ha, hb]

theorem lcaDepth_branch_right {l r : BinaryTreeShape α} {a b : α}
    (hd : (.branch l r : BinaryTreeShape α).leafLabels.Nodup)
    (ha : a ∈ r.leafLabels) (hb : b ∈ r.leafLabels) :
    lcaDepth (.branch l r : BinaryTreeShape α) a b = lcaDepth r a b + 1 := by
  rw [BinaryTreeShape.leafLabels_branch, List.nodup_append] at hd
  have hna : a ∉ l.leafLabels := fun hl ↦ hd.2.2 a hl a ha rfl
  simp [lcaDepth_branch, hna, ha, hb]

theorem lcaDepth_branch_left_right {l r : BinaryTreeShape α} {a b : α}
    (hd : (.branch l r : BinaryTreeShape α).leafLabels.Nodup)
    (ha : a ∈ l.leafLabels) (hb : b ∈ r.leafLabels) :
    lcaDepth (.branch l r : BinaryTreeShape α) a b = 0 := by
  rw [BinaryTreeShape.leafLabels_branch, List.nodup_append] at hd
  have hnb : b ∉ l.leafLabels := fun hl ↦ hd.2.2 b hl b hb rfl
  have hna : a ∉ r.leafLabels := fun hr ↦ hd.2.2 a ha a hr rfl
  simp [lcaDepth_branch, ha, hnb, hna]

theorem lcaDepth_branch_right_left {l r : BinaryTreeShape α} {a b : α}
    (hd : (.branch l r : BinaryTreeShape α).leafLabels.Nodup)
    (ha : a ∈ r.leafLabels) (hb : b ∈ l.leafLabels) :
    lcaDepth (.branch l r : BinaryTreeShape α) a b = 0 := by
  rw [BinaryTreeShape.leafLabels_branch, List.nodup_append] at hd
  have hna : a ∉ l.leafLabels := fun hl ↦ hd.2.2 a hl a ha rfl
  have hnb : b ∉ r.leafLabels := fun hr ↦ hd.2.2 b hb b hr rfl
  simp [lcaDepth_branch, hna, hnb]

/-- The LCA depth of a leaf with itself equals its root-to-leaf depth. -/
@[simp]
theorem lcaDepth_self {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup)
    {a : α} (ha : a ∈ t.leafLabels) : lcaDepth t a a = t.leafDepth a := by
  induction t with
  | leaf c => simp [lcaDepth_leaf]
  | branch l r ihl ihr =>
    have hd' := hd
    rw [BinaryTreeShape.leafLabels_branch, List.nodup_append] at hd'
    rw [BinaryTreeShape.leafLabels_branch, List.mem_append] at ha
    rcases ha with hal | har
    · rw [lcaDepth_branch_left hal hal, BinaryTreeShape.leafDepth_branch_of_mem_left hal,
        ihl hd'.1 hal]
    · rw [lcaDepth_branch_right hd har har,
        BinaryTreeShape.leafDepth_branch_of_mem_right hd har, ihr hd'.2.1 har]

omit [DecidableEq α] in
private theorem nodup_branch_pair_induction {P : BinaryTreeShape α → α → α → Prop}
    (hleaf : ∀ c a b, P (.leaf c) a b)
    (hll : ∀ l r a b, (.branch l r : BinaryTreeShape α).leafLabels.Nodup →
      a ∈ l.leafLabels → b ∈ l.leafLabels → P l a b → P (.branch l r) a b)
    (hlr : ∀ l r a b, (.branch l r : BinaryTreeShape α).leafLabels.Nodup →
      a ∈ l.leafLabels → b ∈ r.leafLabels → P (.branch l r) a b)
    (hrl : ∀ l r a b, (.branch l r : BinaryTreeShape α).leafLabels.Nodup →
      a ∈ r.leafLabels → b ∈ l.leafLabels → P (.branch l r) a b)
    (hrr : ∀ l r a b, (.branch l r : BinaryTreeShape α).leafLabels.Nodup →
      a ∈ r.leafLabels → b ∈ r.leafLabels → P r a b → P (.branch l r) a b)
    {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup)
    {a b : α} (ha : a ∈ t.leafLabels) (hb : b ∈ t.leafLabels) : P t a b := by
  induction t with
  | leaf c => exact hleaf c a b
  | branch l r ihl ihr =>
    have hd' := hd
    rw [BinaryTreeShape.leafLabels_branch, List.nodup_append] at hd'
    rw [BinaryTreeShape.leafLabels_branch, List.mem_append] at ha hb
    rcases ha with hal | har <;> rcases hb with hbl | hbr
    · exact hll l r a b hd hal hbl (ihl hd'.1 hal hbl)
    · exact hlr l r a b hd hal hbr
    · exact hrl l r a b hd har hbl
    · exact hrr l r a b hd har hbr (ihr hd'.2.1 har hbr)

/-- Symmetry of LCA depth for leaves of a duplicate-free binary tree shape. -/
theorem lcaDepth_comm {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup)
    {a b : α} (ha : a ∈ t.leafLabels) (hb : b ∈ t.leafLabels) :
    lcaDepth t a b = lcaDepth t b a :=
  nodup_branch_pair_induction (P := fun s x y ↦ lcaDepth s x y = lcaDepth s y x)
    (fun _ _ _ ↦ rfl)
    (fun _ _ _ _ _ hal hbl ih ↦ by
      rw [lcaDepth_branch_left hal hbl, lcaDepth_branch_left hbl hal, ih])
    (fun _ _ _ _ hd' hal hbr ↦ by
      rw [lcaDepth_branch_left_right hd' hal hbr, lcaDepth_branch_right_left hd' hbr hal])
    (fun _ _ _ _ hd' har hbl ↦ by
      rw [lcaDepth_branch_right_left hd' har hbl, lcaDepth_branch_left_right hd' hbl har])
    (fun _ _ _ _ hd' har hbr ih ↦ by
      rw [lcaDepth_branch_right hd' har hbr, lcaDepth_branch_right hd' hbr har, ih])
    hd ha hb

/-- The LCA depth of two leaves never exceeds the depth of the first leaf. -/
theorem lcaDepth_le_leafDepth_left {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup)
    {a b : α} (ha : a ∈ t.leafLabels) (hb : b ∈ t.leafLabels) :
    lcaDepth t a b ≤ t.leafDepth a :=
  nodup_branch_pair_induction (P := fun s x y ↦ lcaDepth s x y ≤ s.leafDepth x)
    (fun _ _ _ ↦ by simp [lcaDepth_leaf])
    (fun _ _ _ _ _ hal hbl ih ↦ by
      rw [lcaDepth_branch_left hal hbl, BinaryTreeShape.leafDepth_branch_of_mem_left hal]
      exact Nat.succ_le_succ ih)
    (fun _ _ _ _ hd' hal hbr ↦ by
      rw [lcaDepth_branch_left_right hd' hal hbr]; exact Nat.zero_le _)
    (fun _ _ _ _ hd' har hbl ↦ by
      rw [lcaDepth_branch_right_left hd' har hbl]; exact Nat.zero_le _)
    (fun _ _ _ _ hd' har hbr ih ↦ by
      rw [lcaDepth_branch_right hd' har hbr, BinaryTreeShape.leafDepth_branch_of_mem_right hd' har]
      exact Nat.succ_le_succ ih)
    hd ha hb

/-- The LCA depth of two leaves never exceeds the depth of the second leaf. -/
theorem lcaDepth_le_leafDepth_right {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup)
    {a b : α} (ha : a ∈ t.leafLabels) (hb : b ∈ t.leafLabels) :
    lcaDepth t a b ≤ t.leafDepth b := by
  rw [lcaDepth_comm hd ha hb]
  exact lcaDepth_le_leafDepth_left hd hb ha

/-- Fundamental rooted tree distance relation $\delta_{ij} + 2\sigma_{ij} = \rho_i + \rho_j$. -/
theorem leafDist_add_two_mul_lcaDepth {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup)
    {a b : α} (ha : a ∈ t.leafLabels) (hb : b ∈ t.leafLabels) :
    t.leafDist a b + 2 * lcaDepth t a b = t.leafDepth a + t.leafDepth b :=
  nodup_branch_pair_induction
    (P := fun s x y ↦ s.leafDist x y + 2 * lcaDepth s x y = s.leafDepth x + s.leafDepth y)
    (fun _ _ _ ↦ by simp [lcaDepth_leaf])
    (fun _ _ _ _ _ hal hbl ih ↦ by
      rw [BinaryTreeShape.leafDist_branch_left_left hal hbl, lcaDepth_branch_left hal hbl,
        BinaryTreeShape.leafDepth_branch_of_mem_left hal,
        BinaryTreeShape.leafDepth_branch_of_mem_left hbl]
      omega)
    (fun _ _ _ _ hd' hal hbr ↦ by
      rw [BinaryTreeShape.leafDist_branch_left_right hd' hal hbr,
        lcaDepth_branch_left_right hd' hal hbr, BinaryTreeShape.leafDepth_branch_of_mem_left hal,
        BinaryTreeShape.leafDepth_branch_of_mem_right hd' hbr]
      omega)
    (fun _ _ _ _ hd' har hbl ↦ by
      rw [BinaryTreeShape.leafDist_branch_right_left hd' har hbl,
        lcaDepth_branch_right_left hd' har hbl,
        BinaryTreeShape.leafDepth_branch_of_mem_right hd' har,
        BinaryTreeShape.leafDepth_branch_of_mem_left hbl]
      omega)
    (fun _ _ _ _ hd' har hbr ih ↦ by
      rw [BinaryTreeShape.leafDist_branch_right_right hd' har hbr,
        lcaDepth_branch_right hd' har hbr, BinaryTreeShape.leafDepth_branch_of_mem_right hd' har,
        BinaryTreeShape.leafDepth_branch_of_mem_right hd' hbr]
      omega)
    hd ha hb

/-- Every leaf depth is at most `treeHeight t`. -/
theorem leafDepth_le_treeHeight {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup)
    {a : α} (ha : a ∈ t.leafLabels) : t.leafDepth a ≤ treeHeight t := by
  induction t with
  | leaf _ => simp
  | branch l r ihl ihr =>
    have hd' := hd
    rw [BinaryTreeShape.leafLabels_branch, List.nodup_append] at hd'
    rw [BinaryTreeShape.leafLabels_branch, List.mem_append] at ha
    rw [treeHeight_branch]
    rcases ha with hal | har
    · rw [BinaryTreeShape.leafDepth_branch_of_mem_left hal]
      exact Nat.succ_le_succ ((ihl hd'.1 hal).trans (le_max_left _ _))
    · rw [BinaryTreeShape.leafDepth_branch_of_mem_right hd har]
      exact Nat.succ_le_succ ((ihr hd'.2.1 har).trans (le_max_right _ _))

/-- `treeHeight t` is attained as the depth of at least one leaf in `t.leafLabels`. -/
theorem exists_leafDepth_eq_treeHeight {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup) :
    ∃ a ∈ t.leafLabels, t.leafDepth a = treeHeight t := by
  induction t with
  | leaf c => exact ⟨c, by simp, by simp [treeHeight_leaf]⟩
  | branch l r ihl ihr =>
    have hd' := hd
    rw [BinaryTreeShape.leafLabels_branch, List.nodup_append] at hd'
    obtain ⟨al, hal, hdl⟩ := ihl hd'.1
    obtain ⟨ar, har, hdr⟩ := ihr hd'.2.1
    rw [treeHeight_branch]
    rcases Nat.le_total (treeHeight l) (treeHeight r) with hle | hle
    · refine ⟨ar, ?_, ?_⟩
      · rw [BinaryTreeShape.leafLabels_branch, List.mem_append]
        exact Or.inr har
      · rw [BinaryTreeShape.leafDepth_branch_of_mem_right hd har, hdr, max_eq_right hle]
    · refine ⟨al, ?_, ?_⟩
      · rw [BinaryTreeShape.leafLabels_branch, List.mem_append]
        exact Or.inl hal
      · rw [BinaryTreeShape.leafDepth_branch_of_mem_left hal, hdl, max_eq_left hle]

/-- `treeHeight t` equals the maximum leaf depth $\max_{a \in L(t)} \rho_a$. -/
theorem treeHeight_eq_sup'_leafDepth {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup) :
    treeHeight t =
      t.leafLabels.toFinset.sup' (by simp [BinaryTreeShape.leafLabels_ne_nil])
        fun a ↦ t.leafDepth a := by
  obtain ⟨a, ha, hda⟩ := exists_leafDepth_eq_treeHeight hd
  refine le_antisymm ?_ ?_
  · rw [← hda]
    exact Finset.le_sup' (fun x ↦ t.leafDepth x) (List.mem_toFinset.mpr ha)
  · exact Finset.sup'_le _ _ fun b hb ↦ leafDepth_le_treeHeight hd (List.mem_toFinset.mp hb)

/-- When `t` has at least one internal branch, every leaf has depth at least `1`. -/
theorem one_le_leafDepth_of_one_le_numBranches {t : BinaryTreeShape α}
    (ht : 1 ≤ t.numBranches) (a : α) : 1 ≤ t.leafDepth a := by
  cases t with
  | leaf _ => simp at ht
  | branch l r =>
    rw [BinaryTreeShape.leafDepth_branch]
    split_ifs <;> omega

/-- Full-binary-tree Kraft equality: $\sum_{a \in L(t)} 2^{-\rho_a} = 1$. -/
theorem sum_dyadic_eq_one {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup) :
    ∑ a ∈ t.leafLabels.toFinset, (2 : ℝ) ^ (-(t.leafDepth a : ℤ)) = 1 := by
  induction t with
  | leaf b =>
    simp only [BinaryTreeShape.leafLabels_leaf, List.toFinset_cons, List.toFinset_nil,
      insert_empty_eq, Finset.sum_singleton, BinaryTreeShape.leafDepth_leaf, Nat.cast_zero,
      neg_zero, zpow_zero]
  | branch l r ihl ihr =>
    have hd' := hd
    rw [BinaryTreeShape.leafLabels_branch, List.nodup_append] at hd'
    have hdisj : Disjoint l.leafLabels.toFinset r.leafLabels.toFinset :=
      Finset.disjoint_left.mpr fun x hxl hxr ↦
        hd'.2.2 x (List.mem_toFinset.mp hxl) x (List.mem_toFinset.mp hxr) rfl
    have hunion : (.branch l r : BinaryTreeShape α).leafLabels.toFinset =
        l.leafLabels.toFinset ∪ r.leafLabels.toFinset := by
      ext x; simp [BinaryTreeShape.leafLabels_branch]
    rw [hunion, Finset.sum_union hdisj]
    have hL : ∑ a ∈ l.leafLabels.toFinset,
        (2 : ℝ) ^ (-(((.branch l r : BinaryTreeShape α).leafDepth a : ℤ))) =
        (2 : ℝ)⁻¹ * ∑ a ∈ l.leafLabels.toFinset, (2 : ℝ) ^ (-(l.leafDepth a : ℤ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [BinaryTreeShape.leafDepth_branch_of_mem_left (List.mem_toFinset.mp ha), Nat.cast_add,
        Nat.cast_one, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one, mul_comm]
    have hR : ∑ a ∈ r.leafLabels.toFinset,
        (2 : ℝ) ^ (-(((.branch l r : BinaryTreeShape α).leafDepth a : ℤ))) =
        (2 : ℝ)⁻¹ * ∑ a ∈ r.leafLabels.toFinset, (2 : ℝ) ^ (-(r.leafDepth a : ℤ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      rw [BinaryTreeShape.leafDepth_branch_of_mem_right hd (List.mem_toFinset.mp ha),
        Nat.cast_add, Nat.cast_one, neg_add, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one,
        mul_comm]
    rw [hL, hR, ihl hd'.1, ihr hd'.2.1]
    norm_num

/-- Level-$k$ subtree Kraft equality: $\sum_{b : \sigma_{a b} \ge k} 2^{-\rho_b}$ equals
$2^{-k}$ when $k \le \rho_a$, and $0$ otherwise. -/
theorem sum_dyadic_lcaDepth_ge_eq {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup)
    (k : ℕ) {a : α} (ha : a ∈ t.leafLabels) :
    ∑ b ∈ t.leafLabels.toFinset,
        (if k ≤ lcaDepth t a b then (2 : ℝ) ^ (-(t.leafDepth b : ℤ)) else 0) =
      if k ≤ t.leafDepth a then (2 : ℝ) ^ (-(k : ℤ)) else 0 := by
  induction t generalizing k with
  | leaf c =>
    rw [BinaryTreeShape.leafLabels_leaf, List.mem_singleton] at ha
    subst ha
    cases k with
    | zero =>
      simp [lcaDepth_leaf, BinaryTreeShape.leafDepth_leaf]
    | succ k' =>
      simp [lcaDepth_leaf, BinaryTreeShape.leafDepth_leaf]
  | branch l r ihl ihr =>
    have hd' := hd
    rw [BinaryTreeShape.leafLabels_branch, List.nodup_append] at hd'
    have hdisj : Disjoint l.leafLabels.toFinset r.leafLabels.toFinset :=
      Finset.disjoint_left.mpr fun x hxl hxr ↦
        hd'.2.2 x (List.mem_toFinset.mp hxl) x (List.mem_toFinset.mp hxr) rfl
    have hunion : (.branch l r : BinaryTreeShape α).leafLabels.toFinset =
        l.leafLabels.toFinset ∪ r.leafLabels.toFinset := by
      ext x; simp [BinaryTreeShape.leafLabels_branch]
    cases k with
    | zero =>
      simp only [Nat.zero_le, ↓reduceIte, Nat.cast_zero, neg_zero, zpow_zero]
      exact sum_dyadic_eq_one hd
    | succ k' =>
      rw [hunion, Finset.sum_union hdisj]
      rw [BinaryTreeShape.leafLabels_branch, List.mem_append] at ha
      rcases ha with hal | har
      · have hzeroR : ∑ b ∈ r.leafLabels.toFinset,
            (if k' + 1 ≤ lcaDepth (.branch l r) a b then
              (2 : ℝ) ^ (-(((.branch l r : BinaryTreeShape α).leafDepth b : ℤ))) else 0) = 0 := by
          refine Finset.sum_eq_zero fun b hb ↦ ?_
          rw [lcaDepth_branch_left_right hd hal (List.mem_toFinset.mp hb)]
          simp
        have hsumL : ∑ b ∈ l.leafLabels.toFinset,
            (if k' + 1 ≤ lcaDepth (.branch l r) a b then
              (2 : ℝ) ^ (-(((.branch l r : BinaryTreeShape α).leafDepth b : ℤ))) else 0) =
            (2 : ℝ)⁻¹ * ∑ b ∈ l.leafLabels.toFinset,
              (if k' ≤ lcaDepth l a b then (2 : ℝ) ^ (-(l.leafDepth b : ℤ)) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b hb ↦ ?_
          have hbl := List.mem_toFinset.mp hb
          rw [lcaDepth_branch_left hal hbl, BinaryTreeShape.leafDepth_branch_of_mem_left hbl]
          by_cases hk : k' ≤ lcaDepth l a b
          · have hk1 : k' + 1 ≤ lcaDepth l a b + 1 := Nat.succ_le_succ hk
            simp only [hk, hk1, ↓reduceIte, Nat.cast_add, Nat.cast_one, neg_add,
              zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one, mul_comm]
          · have hk1 : ¬ (k' + 1 ≤ lcaDepth l a b + 1) := fun h ↦ hk (Nat.succ_le_succ_iff.mp h)
            simp [hk, hk1]
        rw [hsumL, hzeroR, add_zero, ihl hd'.1 k' hal,
          BinaryTreeShape.leafDepth_branch_of_mem_left hal]
        by_cases hka : k' ≤ l.leafDepth a
        · have hka1 : k' + 1 ≤ l.leafDepth a + 1 := Nat.succ_le_succ hka
          simp only [hka, hka1, ↓reduceIte, Nat.cast_add, Nat.cast_one, neg_add,
            zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one, mul_comm]
        · have hka1 : ¬ (k' + 1 ≤ l.leafDepth a + 1) := fun h ↦ hka (Nat.succ_le_succ_iff.mp h)
          simp [hka, hka1]
      · have hzeroL : ∑ b ∈ l.leafLabels.toFinset,
            (if k' + 1 ≤ lcaDepth (.branch l r) a b then
              (2 : ℝ) ^ (-(((.branch l r : BinaryTreeShape α).leafDepth b : ℤ))) else 0) = 0 := by
          refine Finset.sum_eq_zero fun b hb ↦ ?_
          rw [lcaDepth_branch_right_left hd har (List.mem_toFinset.mp hb)]
          simp
        have hsumR : ∑ b ∈ r.leafLabels.toFinset,
            (if k' + 1 ≤ lcaDepth (.branch l r) a b then
              (2 : ℝ) ^ (-(((.branch l r : BinaryTreeShape α).leafDepth b : ℤ))) else 0) =
            (2 : ℝ)⁻¹ * ∑ b ∈ r.leafLabels.toFinset,
              (if k' ≤ lcaDepth r a b then (2 : ℝ) ^ (-(r.leafDepth b : ℤ)) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b hb ↦ ?_
          have hbr := List.mem_toFinset.mp hb
          rw [lcaDepth_branch_right hd har hbr,
            BinaryTreeShape.leafDepth_branch_of_mem_right hd hbr]
          by_cases hk : k' ≤ lcaDepth r a b
          · have hk1 : k' + 1 ≤ lcaDepth r a b + 1 := Nat.succ_le_succ hk
            simp only [hk, hk1, ↓reduceIte, Nat.cast_add, Nat.cast_one, neg_add,
              zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one, mul_comm]
          · have hk1 : ¬ (k' + 1 ≤ lcaDepth r a b + 1) := fun h ↦ hk (Nat.succ_le_succ_iff.mp h)
            simp [hk, hk1]
        rw [hzeroL, zero_add, hsumR, ihr hd'.2.1 k' har,
          BinaryTreeShape.leafDepth_branch_of_mem_right hd har]
        by_cases hka : k' ≤ r.leafDepth a
        · have hka1 : k' + 1 ≤ r.leafDepth a + 1 := Nat.succ_le_succ hka
          simp only [hka, hka1, ↓reduceIte, Nat.cast_add, Nat.cast_one, neg_add,
            zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one, mul_comm]
        · have hka1 : ¬ (k' + 1 ≤ r.leafDepth a + 1) := fun h ↦ hka (Nat.succ_le_succ_iff.mp h)
          simp [hka, hka1]

end TreeGeometry

/-! ### 2. Level-$k$ Clusters, Gram Factorization, and Lemma 1 (`lem:PSD`) -/

section NodesAtDepth

variable {α : Type*}

/-- List of subtrees rooted at depth `k` in `t`, corresponding to the level-$k$ vertex set
$R_k = \{u \in V(T) : \rho_u = k\}$. -/
@[expose] def nodesAtDepth : ℕ → BinaryTreeShape α → List (BinaryTreeShape α)
  | 0, t => [t]
  | _ + 1, .leaf _ => []
  | k + 1, .branch l r => nodesAtDepth k l ++ nodesAtDepth k r

theorem nodesAtDepth_zero (t : BinaryTreeShape α) : nodesAtDepth 0 t = [t] := rfl

theorem nodesAtDepth_succ_leaf (k : ℕ) (a : α) :
    nodesAtDepth (k + 1) (.leaf a : BinaryTreeShape α) = [] := rfl

theorem nodesAtDepth_succ_branch (k : ℕ) (l r : BinaryTreeShape α) :
    nodesAtDepth (k + 1) (.branch l r : BinaryTreeShape α) =
      nodesAtDepth k l ++ nodesAtDepth k r := rfl

private theorem mem_leafLabels_of_mem_nodesAtDepth {s u : BinaryTreeShape α} {k : ℕ} {x : α}
    (hu : u ∈ nodesAtDepth k s) (hx : x ∈ u.leafLabels) : x ∈ s.leafLabels := by
  induction s generalizing k with
  | leaf c =>
    cases k with
    | zero =>
      rw [nodesAtDepth_zero, List.mem_singleton] at hu
      exact hu ▸ hx
    | succ _ =>
      rw [nodesAtDepth_succ_leaf] at hu
      exact absurd hu List.not_mem_nil
  | branch l r ihl ihr =>
    cases k with
    | zero =>
      rw [nodesAtDepth_zero, List.mem_singleton] at hu
      exact hu ▸ hx
    | succ m =>
      rw [nodesAtDepth_succ_branch, List.mem_append] at hu
      rw [BinaryTreeShape.leafLabels_branch, List.mem_append]
      exact hu.elim (fun h ↦ Or.inl (ihl h)) (fun h ↦ Or.inr (ihr h))

private theorem nodup_flatten_nodesAtDepth {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup)
    (k : ℕ) : ((nodesAtDepth k t).flatMap BinaryTreeShape.leafLabels).Nodup := by
  induction t generalizing k with
  | leaf c =>
    cases k with
    | zero => simp [nodesAtDepth_zero]
    | succ _ => simp [nodesAtDepth_succ_leaf]
  | branch l r ihl ihr =>
    rw [BinaryTreeShape.leafLabels_branch, List.nodup_append] at hd
    cases k with
    | zero =>
      simp only [nodesAtDepth_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      exact List.nodup_append.mpr hd
    | succ k' =>
      rw [nodesAtDepth_succ_branch, List.flatMap_append, List.nodup_append]
      refine ⟨ihl hd.1 k', ihr hd.2.1 k', fun a hal b hbr hab ↦ ?_⟩
      subst hab
      rw [List.mem_flatMap] at hal hbr
      rcases hal with ⟨u₁, hu₁, ha₁⟩
      rcases hbr with ⟨u₂, hu₂, ha₂⟩
      exact hd.2.2 a (mem_leafLabels_of_mem_nodesAtDepth hu₁ ha₁) a
        (mem_leafLabels_of_mem_nodesAtDepth hu₂ ha₂) rfl

end NodesAtDepth

section ClusterPSD

variable {α : Type*} [DecidableEq α]

private theorem nodesAtDepth_mem_iff_lcaDepth {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup)
    (k : ℕ) {a b : α} (ha : a ∈ t.leafLabels) (hb : b ∈ t.leafLabels) :
    k ≤ lcaDepth t a b ↔ ∃ u ∈ nodesAtDepth k t, a ∈ u.leafLabels ∧ b ∈ u.leafLabels := by
  induction t generalizing k with
  | leaf c =>
    rw [BinaryTreeShape.leafLabels_leaf, List.mem_singleton] at ha hb
    subst ha; subst hb
    cases k with
    | zero => simp [nodesAtDepth_zero, lcaDepth_leaf]
    | succ k' => simp [nodesAtDepth_succ_leaf, lcaDepth_leaf]
  | branch l r ihl ihr =>
    have hd' := hd
    rw [BinaryTreeShape.leafLabels_branch, List.nodup_append] at hd'
    rw [BinaryTreeShape.leafLabels_branch, List.mem_append] at ha hb
    cases k with
    | zero =>
      simp [nodesAtDepth_zero, ha, hb]
    | succ k' =>
      rw [nodesAtDepth_succ_branch]
      rcases ha with hal | har <;> rcases hb with hbl | hbr
      · rw [lcaDepth_branch_left hal hbl, Nat.succ_le_succ_iff, ihl hd'.1 k' hal hbl]
        constructor
        · rintro ⟨u, hu, hau, hbu⟩; exact ⟨u, List.mem_append_left _ hu, hau, hbu⟩
        · rintro ⟨u, hu, hau, hbu⟩
          rcases List.mem_append.mp hu with hul | hur
          · exact ⟨u, hul, hau, hbu⟩
          · exact absurd (mem_leafLabels_of_mem_nodesAtDepth hur hau)
              fun hr ↦ hd'.2.2 a hal a hr rfl
      · rw [lcaDepth_branch_left_right hd hal hbr]
        constructor
        · intro h; omega
        · rintro ⟨u, hu, hau, hbu⟩
          rcases List.mem_append.mp hu with hul | hur
          · exact absurd (mem_leafLabels_of_mem_nodesAtDepth hul hbu)
              fun hl ↦ hd'.2.2 b hl b hbr rfl
          · exact absurd (mem_leafLabels_of_mem_nodesAtDepth hur hau)
              fun hr ↦ hd'.2.2 a hal a hr rfl
      · rw [lcaDepth_branch_right_left hd har hbl]
        constructor
        · intro h; omega
        · rintro ⟨u, hu, hau, hbu⟩
          rcases List.mem_append.mp hu with hul | hur
          · exact absurd (mem_leafLabels_of_mem_nodesAtDepth hul hau)
              fun hl ↦ hd'.2.2 a hl a har rfl
          · exact absurd (mem_leafLabels_of_mem_nodesAtDepth hur hbu)
              fun hr ↦ hd'.2.2 b hbl b hr rfl
      · rw [lcaDepth_branch_right hd har hbr, Nat.succ_le_succ_iff, ihr hd'.2.1 k' har hbr]
        constructor
        · rintro ⟨u, hu, hau, hbu⟩; exact ⟨u, List.mem_append_right _ hu, hau, hbu⟩
        · rintro ⟨u, hu, hau, hbu⟩
          rcases List.mem_append.mp hu with hul | hur
          · exact absurd (mem_leafLabels_of_mem_nodesAtDepth hul hau)
              fun hl ↦ hd'.2.2 a hl a har rfl
          · exact ⟨u, hur, hau, hbu⟩

/-- Cluster-indicator matrix $U^{(k)}$ whose rows correspond to subtrees at depth `k` and columns
to leaves `leaf 0, ..., leaf (n - 1)`. -/
@[expose] def clusterIndicatorMat {n : ℕ} (t : BinaryTreeShape α) (k : ℕ) (leaf : Fin n → α) :
    Matrix (Fin (nodesAtDepth k t).length) (Fin n) ℝ :=
  Matrix.of fun idx j ↦ if leaf j ∈ (nodesAtDepth k t)[idx].leafLabels then 1 else 0

lemma clusterIndicatorMat_def {n : ℕ} (t : BinaryTreeShape α) (k : ℕ) (leaf : Fin n → α) :
    clusterIndicatorMat t k leaf =
      Matrix.of fun idx j ↦ if leaf j ∈ (nodesAtDepth k t)[idx].leafLabels then 1 else 0 :=
  rfl

@[simp]
lemma clusterIndicatorMat_apply {n : ℕ} (t : BinaryTreeShape α) (k : ℕ) (leaf : Fin n → α)
    (idx : Fin (nodesAtDepth k t).length) (j : Fin n) :
    clusterIndicatorMat t k leaf idx j =
      if leaf j ∈ (nodesAtDepth k t)[idx].leafLabels then 1 else 0 := rfl

/-- Level-$k$ cluster co-membership matrix $B^{(k)}$ with entry `(i, j)` equal to `1` when
$\sigma_{ij}, \rho_i, \rho_j \ge k$ and `0` otherwise. -/
@[expose] def clusterMatrix {n : ℕ} (t : BinaryTreeShape α) (k : ℕ) (leaf : Fin n → α) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦
    if k ≤ lcaDepth t (leaf i) (leaf j) ∧ k ≤ t.leafDepth (leaf i) ∧ k ≤ t.leafDepth (leaf j)
    then 1 else 0

lemma clusterMatrix_def {n : ℕ} (t : BinaryTreeShape α) (k : ℕ) (leaf : Fin n → α) :
    clusterMatrix t k leaf = Matrix.of fun i j ↦
      if k ≤ lcaDepth t (leaf i) (leaf j) ∧ k ≤ t.leafDepth (leaf i) ∧ k ≤ t.leafDepth (leaf j)
      then 1 else 0 := rfl

@[simp]
lemma clusterMatrix_apply {n : ℕ} (t : BinaryTreeShape α) (k : ℕ) (leaf : Fin n → α)
    (i j : Fin n) :
    clusterMatrix t k leaf i j =
      if k ≤ lcaDepth t (leaf i) (leaf j) ∧ k ≤ t.leafDepth (leaf i) ∧ k ≤ t.leafDepth (leaf j)
      then 1 else 0 := rfl

/-- On valid leaf labels of a duplicate-free tree, `B^{(k)}_{i j} = 1` iff `k ≤ lcaDepth t i j`. -/
theorem clusterMatrix_apply_eq_ite_lcaDepth {n : ℕ} {t : BinaryTreeShape α}
    (hd : t.leafLabels.Nodup) (k : ℕ) {leaf : Fin n → α} (hleaf : ∀ i, leaf i ∈ t.leafLabels)
    (i j : Fin n) :
    clusterMatrix t k leaf i j = if k ≤ lcaDepth t (leaf i) (leaf j) then 1 else 0 := by
  rw [clusterMatrix_apply]
  by_cases h : k ≤ lcaDepth t (leaf i) (leaf j)
  · have hi := h.trans (lcaDepth_le_leafDepth_left hd (hleaf i) (hleaf j))
    have hj := h.trans (lcaDepth_le_leafDepth_right hd (hleaf i) (hleaf j))
    simp [h, hi, hj]
  · simp [h]

@[simp]
theorem clusterMatrix_zero {n : ℕ} (t : BinaryTreeShape α) (leaf : Fin n → α) :
    clusterMatrix t 0 leaf = Matrix.of fun _ _ ↦ 1 := by
  ext i j
  simp [clusterMatrix_apply]

/-- Cluster Gram factorization (`\label{lem:PSD}`, `main.tex:161-163`):
$B^{(k)} = (U^{(k)})^\top U^{(k)}$. -/
theorem clusterMatrix_eq_gram {n : ℕ} {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup)
    (k : ℕ) {leaf : Fin n → α} (hleaf : ∀ i, leaf i ∈ t.leafLabels) :
    clusterMatrix t k leaf =
      (clusterIndicatorMat t k leaf)ᵀ * clusterIndicatorMat t k leaf := by
  ext i j
  rw [clusterMatrix_apply_eq_ite_lcaDepth hd k hleaf, Matrix.mul_apply]
  have hnodup := nodup_flatten_nodesAtDepth hd k
  have hmem_unique : ∀ (x : α) (idx₁ idx₂ : Fin (nodesAtDepth k t).length),
      x ∈ (nodesAtDepth k t)[(idx₁ : ℕ)].leafLabels →
      x ∈ (nodesAtDepth k t)[(idx₂ : ℕ)].leafLabels → idx₁ = idx₂ := by
    intro x idx₁ idx₂ hx₁ hx₂
    by_contra hne
    have hp : (nodesAtDepth k t).Pairwise
        (fun u v ↦ List.Disjoint u.leafLabels v.leafLabels) :=
      (List.nodup_flatMap.mp hnodup).2
    have hfin := List.pairwise_iff_getElem.mp hp
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · exact hfin idx₁.1 idx₂.1 idx₁.2 idx₂.2 hlt hx₁ hx₂
    · exact hfin idx₂.1 idx₁.1 idx₂.2 idx₁.2 hgt hx₂ hx₁
  by_cases h : k ≤ lcaDepth t (leaf i) (leaf j)
  · simp only [h, ↓reduceIte]
    obtain ⟨u, hu, hai, hbj⟩ :=
      (nodesAtDepth_mem_iff_lcaDepth hd k (hleaf i) (hleaf j)).mp h
    obtain ⟨idx₀, hidx₀, hget⟩ := List.mem_iff_getElem.mp hu
    let idxFin : Fin (nodesAtDepth k t).length := ⟨idx₀, hidx₀⟩
    have hai' : leaf i ∈ (nodesAtDepth k t)[(idxFin : ℕ)].leafLabels := by
      simpa [idxFin, hget] using hai
    have hbj' : leaf j ∈ (nodesAtDepth k t)[(idxFin : ℕ)].leafLabels := by
      simpa [idxFin, hget] using hbj
    rw [Finset.sum_eq_single idxFin]
    · simp [clusterIndicatorMat, Fin.getElem_fin, hai', hbj']
    · intro idx _ hne
      simp only [Matrix.transpose_apply, clusterIndicatorMat, Matrix.of_apply, Fin.getElem_fin]
      by_cases hi : leaf i ∈ (nodesAtDepth k t)[(idx : ℕ)].leafLabels
      · exact absurd (hmem_unique (leaf i) idx idxFin hi hai') hne
      · simp [hi]
    · intro hnot; exact absurd (Finset.mem_univ idxFin) hnot
  · simp only [h, ↓reduceIte]
    refine (Finset.sum_eq_zero fun idx _ ↦ ?_).symm
    simp only [Matrix.transpose_apply, clusterIndicatorMat, Matrix.of_apply, Fin.getElem_fin]
    by_cases hi : leaf i ∈ (nodesAtDepth k t)[(idx : ℕ)].leafLabels
    · by_cases hj : leaf j ∈ (nodesAtDepth k t)[(idx : ℕ)].leafLabels
      · exact absurd ((nodesAtDepth_mem_iff_lcaDepth hd k (hleaf i) (hleaf j)).mpr
          ⟨(nodesAtDepth k t)[(idx : ℕ)], List.getElem_mem _, hi, hj⟩) h
      · simp [hi, hj]
    · simp [hi]

/-- Positive semidefiniteness of the level-`k` cluster matrix (`\label{lem:PSD}`,
`main.tex:153`): $B^{(k)} \succeq 0$ for every $k$. -/
theorem clusterMatrix_posSemidef {n : ℕ} {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup)
    (k : ℕ) {leaf : Fin n → α} (hleaf : ∀ i, leaf i ∈ t.leafLabels) :
    (clusterMatrix t k leaf).PosSemidef := by
  rw [clusterMatrix_eq_gram hd k hleaf, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Rooted BME telescoping coefficients: $\beta_0 = 1$ and $\beta_k = 3 \cdot 4^{k-1}$ for
$k \ge 1$. -/
@[expose] def rootedBeta (k : ℕ) : ℝ :=
  if k = 0 then 1 else 3 * (4 : ℝ) ^ (k - 1)

@[simp]
lemma rootedBeta_zero : rootedBeta 0 = 1 := rfl

lemma rootedBeta_succ (k : ℕ) : rootedBeta (k + 1) = 3 * (4 : ℝ) ^ k := by
  simp [rootedBeta]

theorem rootedBeta_pos (k : ℕ) : 0 < rootedBeta k := by
  cases k with
  | zero => simp [rootedBeta]
  | succ k' => rw [rootedBeta_succ]; positivity

theorem rootedBeta_eq_four_pow_sub {k : ℕ} (hk : 1 ≤ k) :
    rootedBeta k = (4 : ℝ) ^ k - (4 : ℝ) ^ (k - 1) := by
  cases k with
  | zero => omega
  | succ k' =>
    rw [rootedBeta_succ, Nat.add_sub_cancel, pow_succ]
    ring

/-- The LCA exponential matrix $\Sigma_{i j} = 4^{\sigma_{i j}}$. -/
@[expose] def sigmaMatrix {n : ℕ} (t : BinaryTreeShape α) (leaf : Fin n → α) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ (4 : ℝ) ^ lcaDepth t (leaf i) (leaf j)

lemma sigmaMatrix_def {n : ℕ} (t : BinaryTreeShape α) (leaf : Fin n → α) :
    sigmaMatrix t leaf = Matrix.of fun i j ↦ (4 : ℝ) ^ lcaDepth t (leaf i) (leaf j) := rfl

@[simp]
lemma sigmaMatrix_apply {n : ℕ} (t : BinaryTreeShape α) (leaf : Fin n → α) (i j : Fin n) :
    sigmaMatrix t leaf i j = (4 : ℝ) ^ lcaDepth t (leaf i) (leaf j) := rfl

/-- Telescoping representation (`main.tex:168-170`) for any height bound `K ≥ treeHeight t`:
$\Sigma = \sum_{k=0}^K \beta_k B^{(k)}$. -/
theorem sigmaMatrix_eq_sum_clusterMatrix {n : ℕ} {t : BinaryTreeShape α}
    (hd : t.leafLabels.Nodup) {leaf : Fin n → α} (hleaf : ∀ i, leaf i ∈ t.leafLabels)
    {K : ℕ} (hK : treeHeight t ≤ K) :
    sigmaMatrix t leaf =
      ∑ k : Fin (K + 1), rootedBeta k.1 • clusterMatrix t k.1 leaf := by
  ext i j
  rw [sigmaMatrix_apply, Matrix.sum_apply, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Fin.val_succ, Matrix.smul_apply, smul_eq_mul, rootedBeta_zero, one_mul]
  rw [clusterMatrix_apply_eq_ite_lcaDepth hd 0 hleaf]
  simp only [Nat.zero_le, ↓reduceIte]
  set m := lcaDepth t (leaf i) (leaf j)
  have hmK : m ≤ K :=
    (lcaDepth_le_leafDepth_left hd (hleaf i) (hleaf j)).trans
      ((leafDepth_le_treeHeight hd (hleaf i)).trans hK)
  have hterm : ∀ k : Fin K,
      rootedBeta (k.1 + 1) * clusterMatrix t (k.1 + 1) leaf i j =
        if k.1 < m then (4 : ℝ) ^ (k.1 + 1) - (4 : ℝ) ^ k.1 else 0 := by
    intro k
    rw [clusterMatrix_apply_eq_ite_lcaDepth hd (k.1 + 1) hleaf, rootedBeta_succ, pow_succ]
    by_cases hk : k.1 < m
    · have hk1 : k.1 + 1 ≤ m := hk
      simp only [m] at hk1
      simp only [hk, hk1, ↓reduceIte]
      ring
    · have hk1 : ¬ (k.1 + 1 ≤ m) := fun h ↦ hk h
      simp only [m] at hk1
      simp only [hk, hk1, ↓reduceIte]
      ring
  simp_rw [hterm]
  have hsplit : ∑ k : Fin K, (if k.1 < m then (4 : ℝ) ^ (k.1 + 1) - (4 : ℝ) ^ k.1 else 0) =
      ∑ k ∈ Finset.range m, ((4 : ℝ) ^ (k + 1) - (4 : ℝ) ^ k) := by
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
    rw [← Fin.sum_univ_eq_sum_range (fun k ↦ (4 : ℝ) ^ (k + 1) - (4 : ℝ) ^ k) m]
    refine Finset.sum_bij (fun k hk ↦ ⟨k.1, (Finset.mem_filter.mp hk).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun a _ b _ h ↦ Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))
      (fun y _ ↦ ⟨⟨y.1, y.2.trans_le hmK⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  rw [hsplit, Finset.sum_range_sub (fun k ↦ (4 : ℝ) ^ k) m]
  ring

/-- Positive semidefiniteness of the exponential LCA matrix (`\label{lem:PSD}`,
`main.tex:155-156`): $\Sigma = \sum_{k=0}^K \beta_k B^{(k)} \succeq 0$. -/
theorem sigmaMatrix_posSemidef {n : ℕ} {t : BinaryTreeShape α} (hd : t.leafLabels.Nodup)
    {leaf : Fin n → α} (hleaf : ∀ i, leaf i ∈ t.leafLabels) :
    (sigmaMatrix t leaf).PosSemidef := by
  rw [sigmaMatrix_eq_sum_clusterMatrix hd hleaf (le_refl (treeHeight t))]
  refine Matrix.posSemidef_sum Finset.univ fun k _ ↦ ?_
  exact (clusterMatrix_posSemidef hd k.1 hleaf).smul (rootedBeta_pos k.1).le

end ClusterPSD

/-! ### 3. Rooted BME Matrix Formulation and Schur Product Positivity -/

section RootedMatrixForm

variable {α : Type*} [DecidableEq α]

/-- Dyadic leaf weight vector $\zeta_i = 2^{-\rho_i}$ induced by leaf depths in `t`. -/
@[expose] noncomputable def dyadicWeight {n : ℕ} (t : BinaryTreeShape α) (leaf : Fin n → α)
    (i : Fin n) : ℝ :=
  (2 : ℝ) ^ (-(t.leafDepth (leaf i) : ℤ))

lemma dyadicWeight_def {n : ℕ} (t : BinaryTreeShape α) (leaf : Fin n → α) (i : Fin n) :
    dyadicWeight t leaf i = (2 : ℝ) ^ (-(t.leafDepth (leaf i) : ℤ)) := rfl

theorem dyadicWeight_pos {n : ℕ} (t : BinaryTreeShape α) (leaf : Fin n → α) (i : Fin n) :
    0 < dyadicWeight t leaf i := by
  rw [dyadicWeight_def]; positivity

/-- Rooted BME objective $F_{\mathrm{rooted}}(T, D) = \sum_{i, j} D_{ij} 2^{-\delta'_{ij}}$. -/
@[expose] noncomputable def bmeObjRooted {n : ℕ} (t : BinaryTreeShape α) (leaf : Fin n → α)
    (D : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, D i j * (2 : ℝ) ^ (-(t.leafDist (leaf i) (leaf j) : ℤ))

lemma bmeObjRooted_def {n : ℕ} (t : BinaryTreeShape α) (leaf : Fin n → α)
    (D : Matrix (Fin n) (Fin n) ℝ) :
    bmeObjRooted t leaf D =
      ∑ i : Fin n, ∑ j : Fin n, D i j * (2 : ℝ) ^ (-(t.leafDist (leaf i) (leaf j) : ℤ)) :=
  rfl

/-- Frobenius matrix inner product identity $\langle D, X \rangle = \sum_{i,j} D_{ij} X_{ij}$. -/
theorem sdpObj_eq_sum {n : ℕ} (D X : Matrix (Fin n) (Fin n) ℝ) :
    Optimization.sdpObj D X = ∑ i : Fin n, ∑ j : Fin n, D i j * X i j := by
  rw [Optimization.sdpObj_def, Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply]
  rw [Finset.sum_comm]

/-- Entrywise dyadic distance identity: $\zeta_i \zeta_j \Sigma_{ij} = 2^{-\delta'_{ij}}$. -/
theorem dyadicWeight_mul_sigmaMatrix_eq {n : ℕ} {t : BinaryTreeShape α}
    (hd : t.leafLabels.Nodup) {leaf : Fin n → α} (hleaf : ∀ i, leaf i ∈ t.leafLabels)
    (i j : Fin n) :
    dyadicWeight t leaf i * dyadicWeight t leaf j * sigmaMatrix t leaf i j =
      (2 : ℝ) ^ (-(t.leafDist (leaf i) (leaf j) : ℤ)) := by
  have hdist := leafDist_add_two_mul_lcaDepth hd (hleaf i) (hleaf j)
  rw [dyadicWeight_def, dyadicWeight_def, sigmaMatrix_apply]
  have h4 : (4 : ℝ) ^ lcaDepth t (leaf i) (leaf j) =
      (2 : ℝ) ^ ((2 * lcaDepth t (leaf i) (leaf j) : ℕ) : ℤ) := by
    norm_cast
    rw [pow_mul]
    norm_num
  rw [h4]
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  rw [← zpow_add₀ h2ne, ← zpow_add₀ h2ne]
  congr 1
  omega

/-- Equation `\label{eq:BMEobjMatr}` (`main.tex:101-104`):
$F_{\mathrm{rooted}}(T, D) = \langle D, \zeta \zeta^\top \odot \Sigma \rangle$. -/
theorem bmeObjRooted_eq_sdpObj_sigma {n : ℕ} {t : BinaryTreeShape α}
    (hd : t.leafLabels.Nodup) {leaf : Fin n → α} (hleaf : ∀ i, leaf i ∈ t.leafLabels)
    (D : Matrix (Fin n) (Fin n) ℝ) :
    bmeObjRooted t leaf D =
      Optimization.sdpObj D
        ((Matrix.vecMulVec (dyadicWeight t leaf) (dyadicWeight t leaf)) ⊙
          sigmaMatrix t leaf) := by
  rw [bmeObjRooted_def, sdpObj_eq_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.hadamard_apply, Matrix.vecMulVec_apply]
  rw [dyadicWeight_mul_sigmaMatrix_eq hd hleaf i j]

/-- Equation `\label{eq:matrformBME}` (`main.tex:176-179`) for any height bound `K ≥ treeHeight t`:
$F_{\mathrm{rooted}}(T, D) = \sum_{k=0}^K \beta_k \langle D, \zeta \zeta^\top \odot B^{(k)}
\rangle$. -/
theorem bmeObjRooted_eq_sum_cluster {n : ℕ} {t : BinaryTreeShape α}
    (hd : t.leafLabels.Nodup) {leaf : Fin n → α} (hleaf : ∀ i, leaf i ∈ t.leafLabels)
    (D : Matrix (Fin n) (Fin n) ℝ) {K : ℕ} (hK : treeHeight t ≤ K) :
    bmeObjRooted t leaf D =
      ∑ k : Fin (K + 1), rootedBeta k.1 *
        Optimization.sdpObj D
          ((Matrix.vecMulVec (dyadicWeight t leaf) (dyadicWeight t leaf)) ⊙
            clusterMatrix t k.1 leaf) := by
  rw [bmeObjRooted_eq_sdpObj_sigma hd hleaf D, sigmaMatrix_eq_sum_clusterMatrix hd hleaf hK,
    sdpObj_eq_sum]
  calc
    ∑ i : Fin n, ∑ j : Fin n,
        D i j * ((Matrix.vecMulVec (dyadicWeight t leaf) (dyadicWeight t leaf)) ⊙
          ∑ k : Fin (K + 1), rootedBeta k.1 • clusterMatrix t k.1 leaf) i j
      = ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin (K + 1),
          rootedBeta k.1 * (D i j * (dyadicWeight t leaf i * dyadicWeight t leaf j *
            clusterMatrix t k.1 leaf i j)) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        simp only [Matrix.hadamard_apply, Matrix.vecMulVec_apply, Matrix.sum_apply,
          Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
    _ = ∑ i : Fin n, ∑ k : Fin (K + 1), ∑ j : Fin n,
          rootedBeta k.1 * (D i j * (dyadicWeight t leaf i * dyadicWeight t leaf j *
            clusterMatrix t k.1 leaf i j)) := by
        refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ k : Fin (K + 1), ∑ i : Fin n, ∑ j : Fin n,
          rootedBeta k.1 * (D i j * (dyadicWeight t leaf i * dyadicWeight t leaf j *
            clusterMatrix t k.1 leaf i j)) := Finset.sum_comm
    _ = ∑ k : Fin (K + 1), rootedBeta k.1 *
          Optimization.sdpObj D
            ((Matrix.vecMulVec (dyadicWeight t leaf) (dyadicWeight t leaf)) ⊙
              clusterMatrix t k.1 leaf) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [sdpObj_eq_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        rfl

/-- Schur product theorem (`main.tex:182-185`): $\zeta \zeta^\top \odot B^{(k)} \succeq 0$. -/
theorem dyadicGram_hadamard_clusterMatrix_posSemidef {n : ℕ} {t : BinaryTreeShape α}
    (hd : t.leafLabels.Nodup) (k : ℕ) {leaf : Fin n → α} (hleaf : ∀ i, leaf i ∈ t.leafLabels) :
    ((Matrix.vecMulVec (dyadicWeight t leaf) (dyadicWeight t leaf)) ⊙
      clusterMatrix t k leaf).PosSemidef := by
  have hgram : (Matrix.vecMulVec (dyadicWeight t leaf) (dyadicWeight t leaf)).PosSemidef := by
    simpa only [star_trivial] using Matrix.posSemidef_vecMulVec_self_star (dyadicWeight t leaf)
  exact hgram.hadamard (clusterMatrix_posSemidef hd k hleaf)

end RootedMatrixForm

/-! ### 4. Specialization to Canonical `PhylogeneticTree` Carriers -/

section PhylogeneticTreeSpec

/-- Canonical leaf indexing `i ↦ (i : ℕ) + 1` mapping `Fin (m + 1)` onto `{1, ..., m + 1}`. -/
@[expose] def stdLeaf (m : ℕ) (i : Fin (m + 1)) : ℕ := (i : ℕ) + 1

@[simp]
lemma stdLeaf_apply (m : ℕ) (i : Fin (m + 1)) : stdLeaf m i = (i : ℕ) + 1 := rfl

theorem stdLeaf_mem_leafLabels {m : ℕ} (T : PhylogeneticTree m) (i : Fin (m + 1)) :
    stdLeaf m i ∈ T.val.leafLabels := by
  rw [T.mem_leafLabels_iff, stdLeaf_apply]
  omega

theorem stdLeaf_bijective (m : ℕ) :
    Function.Bijective (fun i : Fin (m + 1) ↦ (⟨stdLeaf m i, by
      simp [stdLeaf_apply]; omega⟩ : {x : ℕ // x ∈ Finset.Icc 1 (m + 1)})) := by
  constructor
  · intro a b h
    ext
    have h' := congrArg Subtype.val h
    simp only [stdLeaf_apply] at h'
    omega
  · rintro ⟨y, hy⟩
    rw [Finset.mem_Icc] at hy
    refine ⟨⟨y - 1, by omega⟩, Subtype.ext ?_⟩
    simp only [stdLeaf_apply]
    omega

/-- Kraft equality on `PhylogeneticTree m`: $\sum_{i=0}^m 2^{-\rho_{i+1}} = 1$. -/
theorem phylogeneticTree_sum_dyadic_eq_one {m : ℕ} (T : PhylogeneticTree m) :
    ∑ i : Fin (m + 1), dyadicWeight T.val (stdLeaf m) i = 1 := by
  have hkraft := sum_dyadic_eq_one T.nodup_leafLabels
  rw [T.toFinset_leafLabels] at hkraft
  rw [← hkraft]
  refine Finset.sum_bij (fun i _ ↦ stdLeaf m i)
    (fun i _ ↦ by rw [Finset.mem_Icc, stdLeaf_apply]; omega)
    (fun a _ b _ h ↦ by ext; simp only [stdLeaf_apply] at h; omega)
    (fun y hy ↦ by
      rw [Finset.mem_Icc] at hy
      exact ⟨⟨y - 1, by omega⟩, Finset.mem_univ _, by simp [stdLeaf_apply]; omega⟩)
    (fun _ _ ↦ rfl)

/-- Telescoping cluster matrix formulation specialized to
`T : PhylogeneticTree m` with height bound `K = m` (i.e., `n - 1` for `n = m + 1` leaves). -/
theorem phylogeneticTree_bmeObjRooted_eq_sum_cluster {m : ℕ} (T : PhylogeneticTree m)
    (D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    bmeObjRooted T.val (stdLeaf m) D =
      ∑ k : Fin (m + 1), rootedBeta k.1 *
        Optimization.sdpObj D
          ((Matrix.vecMulVec (dyadicWeight T.val (stdLeaf m)) (dyadicWeight T.val (stdLeaf m))) ⊙
            clusterMatrix T.val k.1 (stdLeaf m)) := by
  have hK : treeHeight T.val ≤ m :=
    (treeHeight_le_numBranches T.val).trans_eq T.numBranches_eq
  exact bmeObjRooted_eq_sum_cluster T.nodup_leafLabels (stdLeaf_mem_leafLabels T) D hK

/-- Matrix formulation specialized to `T : PhylogeneticTree m`. -/
theorem phylogeneticTree_bmeObjRooted_eq_sdpObj_sigma {m : ℕ} (T : PhylogeneticTree m)
    (D : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) :
    bmeObjRooted T.val (stdLeaf m) D =
      Optimization.sdpObj D
        ((Matrix.vecMulVec (dyadicWeight T.val (stdLeaf m)) (dyadicWeight T.val (stdLeaf m))) ⊙
          sigmaMatrix T.val (stdLeaf m)) :=
  bmeObjRooted_eq_sdpObj_sigma T.nodup_leafLabels (stdLeaf_mem_leafLabels T) D

end PhylogeneticTreeSpec

end Papers.arxiv_2604_12164
