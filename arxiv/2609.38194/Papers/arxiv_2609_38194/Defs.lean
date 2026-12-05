module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenxuanyin Zou, Jiayang Ren, Qiangqiang
   Mao, Jing Liu, Marcus Lai, Yankai Cao, "A Moving-Horizon Approximate Branch-and-Reduce Method
   for Deep Classification Trees", arXiv:2609.38194 (v1), https://arxiv.org/abs/2609.38194.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Computability.DecisionTree.AxisAlignedTree
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Lattice.Nat

import Mathlib.Tactic.Linarith

/-!
# Classification Datasets, Candidate Split Partitions, and Bellman Root–Subtree Decomposition

Supervised classification datasets, zero-one empirical misclassification loss, node reachability
sample sets, subtree grafting loss identities, sorted feature midpoints and interval sample
partitions, and hierarchical Bellman root–subtree optimality equations for axis-aligned complete
binary decision trees over $\mathbb{R}^p$.

## Main declarations
- `Papers.arxiv_2609_38194.Dataset`, `Papers.arxiv_2609_38194.Dataset.IsUnitScaled`,
  `Papers.arxiv_2609_38194.zeroOneLoss`, `Papers.arxiv_2609_38194.empiricalLoss`,
  `Papers.arxiv_2609_38194.constLoss`, `Papers.arxiv_2609_38194.leafOptimalLoss`.
- `Papers.arxiv_2609_38194.reachedSamples`, `Papers.arxiv_2609_38194.treesOfDepth`,
  `Papers.arxiv_2609_38194.familyOptimalLoss`, `Papers.arxiv_2609_38194.optimalLoss`.
- `Papers.arxiv_2609_38194.distinctFeatureValues`, `Papers.arxiv_2609_38194.numDistinctValues`,
  `Papers.arxiv_2609_38194.candidateIndices`, `Papers.arxiv_2609_38194.extendedFeatureValue`,
  `Papers.arxiv_2609_38194.candidateThreshold`, `Papers.arxiv_2609_38194.leftSampleCount`,
  `Papers.arxiv_2609_38194.intervalSamples`, `Papers.arxiv_2609_38194.leftChildSamples`,
  `Papers.arxiv_2609_38194.rightChildSamples`, `Papers.arxiv_2609_38194.splitOptimalLoss`,
  `Papers.arxiv_2609_38194.featureOptimalLoss`.

## Source correspondence
Corresponds to `arXiv:2609.38194v1` (`main.tex` and `appendix.tex`):
- `\label{secodt}`, `\label{potentialloss}`: `Dataset`,
  `Dataset.IsUnitScaled`, `zeroOneLoss`, `empiricalLoss`, `constLoss`, `leafOptimalLoss`,
  `leafOptimalLoss_add_le_of_disjoint_union`, `reachedSamples`, `empiricalLoss_replaceSubtree_add`,
  `empiricalLoss_replaceSubtree_eq`, `treesOfDepth`, `familyOptimalLoss`, `optimalLoss`,
  `optimalLoss_zero`, `optimalLoss_succ_le`, `distinctFeatureValues`, `numDistinctValues`,
  `candidateIndices`, `extendedFeatureValue`, `candidateThreshold`,
  `exists_mem_candidateIndices_le_iff`, `featureThresholdSet`, `allThresholdSet`,
  `leftSampleCount`, `intervalSamples`, `leftChildSamples`, `rightChildSamples`.
- `\label{bilevel}`, `\label{vd}`: `empiricalLoss_joinSubtrees_candidateThreshold`,
  `splitOptimalLoss`, `featureOptimalLoss`, `optimalLoss_le_splitOptimalLoss`,
  `exists_root_split_eq_optimalLoss`, `optimalLoss_eq_min_featureOptimalLoss`,
  `optimalLoss_succ_eq_min_splitOptimalLoss`.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2609_38194

open BinaryDecisionTree

/-! ### Dataset and Zero-One Misclassification Loss -/

/-- Supervised classification dataset $\{(x_i, y_i)\}_{i=1}^{n}$ in $\mathbb{R}^p \times Y$. -/
@[ext] structure Dataset (n p : ℕ) (Y : Type*) where
  /-- Feature entry $x_i^a \in \mathbb{R}$ of sample $i \in \mathrm{Fin}\,n$ on feature $a$. -/
  features : Fin n → Fin p → ℝ
  /-- Ground-truth class label $y_i \in Y$ of sample $i \in \mathrm{Fin}\,n$. -/
  labels : Fin n → Y

namespace Dataset
variable {n p : ℕ} {Y : Type*}
@[simp] lemma mk_features (x : Fin n → Fin p → ℝ) (y : Fin n → Y) :
    (Dataset.mk x y).features = x := by rfl
@[simp] lemma mk_labels (x : Fin n → Fin p → ℝ) (y : Fin n → Y) :
    (Dataset.mk x y).labels = y := by rfl
/-- Predicate asserting that every feature entry $x_i^a$ of dataset $D$ lies in $[0, 1]$. -/
def IsUnitScaled (D : Dataset n p Y) : Prop := ∀ i a, 0 ≤ D.features i a ∧ D.features i a ≤ 1
lemma isUnitScaled_def (D : Dataset n p Y) :
    D.IsUnitScaled = ∀ i a, 0 ≤ D.features i a ∧ D.features i a ≤ 1 := by rfl
@[simp] lemma isUnitScaled_iff {D : Dataset n p Y} :
    D.IsUnitScaled ↔ ∀ i a, 0 ≤ D.features i a ∧ D.features i a ≤ 1 := by rfl
end Dataset

section ZeroOneLoss
variable {Y : Type*} [DecidableEq Y]
/-- Zero-one classification loss $\ell(y, \hat{y}) = \mathbf{1}\{y \ne \hat{y}\} \in \{0, 1\}$. -/
def zeroOneLoss (y yHat : Y) : ℕ := if y ≠ yHat then 1 else 0
lemma zeroOneLoss_def : zeroOneLoss (Y := Y) = fun y yHat ↦ if y ≠ yHat then 1 else 0 := by rfl
lemma zeroOneLoss_apply (y yHat : Y) : zeroOneLoss y yHat = if y ≠ yHat then 1 else 0 := by rfl
@[simp] lemma zeroOneLoss_self (y : Y) : zeroOneLoss y y = 0 := by simp [zeroOneLoss_apply]
lemma zeroOneLoss_of_ne {y yHat : Y} (h : y ≠ yHat) : zeroOneLoss y yHat = 1 := by
  simp [zeroOneLoss_apply, h]
lemma zeroOneLoss_le_one (y yHat : Y) : zeroOneLoss y yHat ≤ 1 := by
  by_cases h : y = yHat <;> simp [zeroOneLoss_apply, h]
lemma zeroOneLoss_eq_zero_iff {y yHat : Y} : zeroOneLoss y yHat = 0 ↔ y = yHat := by
  by_cases h : y = yHat <;> simp [zeroOneLoss_apply, h]
lemma zeroOneLoss_eq_one_iff {y yHat : Y} : zeroOneLoss y yHat = 1 ↔ y ≠ yHat := by
  by_cases h : y = yHat <;> simp [zeroOneLoss_apply, h]
private lemma sum_zeroOneLoss_le_card {ι : Type*} (I : Finset ι) (f g : ι → Y) :
    ∑ i ∈ I, zeroOneLoss (f i) (g i) ≤ I.card := by
  classical induction I using Finset.induction with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.card_insert_of_notMem hi]
    have h1 := zeroOneLoss_le_one (f i) (g i); omega
end ZeroOneLoss

section EmpiricalAndConstLoss
variable {n p : ℕ} {Y : Type*} [DecidableEq Y] (D : Dataset n p Y)
/-- Empirical misclassification count $L(\mathcal{I}, T)$ of tree $T$ on $I$. -/
noncomputable def empiricalLoss (I : Finset (Fin n)) (T : AxisAlignedTree (Fin p) ℝ Y) : ℕ :=
  ∑ i ∈ I, zeroOneLoss (D.labels i) (T.eval (D.features i))
lemma empiricalLoss_def :
    empiricalLoss D = fun I T ↦ ∑ i ∈ I, zeroOneLoss (D.labels i) (T.eval (D.features i)) := by rfl
lemma empiricalLoss_apply (I : Finset (Fin n)) (T : AxisAlignedTree (Fin p) ℝ Y) :
    empiricalLoss D I T = ∑ i ∈ I, zeroOneLoss (D.labels i) (T.eval (D.features i)) := by rfl
@[simp] lemma empiricalLoss_empty (T : AxisAlignedTree (Fin p) ℝ Y) : empiricalLoss D ∅ T = 0 := by
  simp [empiricalLoss_apply]
@[simp] lemma empiricalLoss_singleton (i : Fin n) (T : AxisAlignedTree (Fin p) ℝ Y) :
    empiricalLoss D {i} T = zeroOneLoss (D.labels i) (T.eval (D.features i)) := by
  simp [empiricalLoss_apply]
lemma empiricalLoss_congr (I : Finset (Fin n)) {T₁ T₂ : AxisAlignedTree (Fin p) ℝ Y}
    (h : ∀ i ∈ I, T₁.eval (D.features i) = T₂.eval (D.features i)) :
    empiricalLoss D I T₁ = empiricalLoss D I T₂ := by
  rw [empiricalLoss_apply, empiricalLoss_apply]
  exact Finset.sum_congr rfl fun i hi ↦ congrArg _ (h i hi)
lemma empiricalLoss_le_card (I : Finset (Fin n)) (T : AxisAlignedTree (Fin p) ℝ Y) :
    empiricalLoss D I T ≤ I.card := by rw [empiricalLoss_apply]; exact sum_zeroOneLoss_le_card I _ _
lemma empiricalLoss_union_disjoint {I₁ I₂ : Finset (Fin n)} (h : Disjoint I₁ I₂)
    (T : AxisAlignedTree (Fin p) ℝ Y) :
    empiricalLoss D (I₁ ∪ I₂) T = empiricalLoss D I₁ T + empiricalLoss D I₂ T := by
  rw [empiricalLoss_apply, empiricalLoss_apply, empiricalLoss_apply, Finset.sum_union h]
lemma empiricalLoss_sdiff_add {I₁ I₂ : Finset (Fin n)} (h : I₁ ⊆ I₂)
    (T : AxisAlignedTree (Fin p) ℝ Y) :
    empiricalLoss D (I₂ \ I₁) T + empiricalLoss D I₁ T = empiricalLoss D I₂ T := by
  rw [empiricalLoss_apply, empiricalLoss_apply, empiricalLoss_apply, Finset.sum_sdiff h]
lemma empiricalLoss_mono_subset {I₁ I₂ : Finset (Fin n)} (h : I₁ ⊆ I₂)
    (T : AxisAlignedTree (Fin p) ℝ Y) : empiricalLoss D I₁ T ≤ empiricalLoss D I₂ T := by
  have hsdiff := empiricalLoss_sdiff_add D h T; omega

/-- Constant-label misclassification count $L(\mathcal{I}, c)$ assigning class $c$ on $I$. -/
def constLoss (I : Finset (Fin n)) (c : Y) : ℕ := ∑ i ∈ I, zeroOneLoss (D.labels i) c
lemma constLoss_def : constLoss D = fun I c ↦ ∑ i ∈ I, zeroOneLoss (D.labels i) c := by rfl
lemma constLoss_apply (I : Finset (Fin n)) (c : Y) :
    constLoss D I c = ∑ i ∈ I, zeroOneLoss (D.labels i) c := by rfl
@[simp] lemma constLoss_empty (c : Y) : constLoss D ∅ c = 0 := by simp [constLoss_apply]
@[simp] lemma empiricalLoss_constTree (I : Finset (Fin n)) (d : ℕ) (a₀ : Fin p) (θ₀ : ℝ) (c : Y) :
    empiricalLoss D I (AxisAlignedTree.constTree d a₀ θ₀ c) = constLoss D I c := by
  simp [empiricalLoss_apply, constLoss_apply]
lemma constLoss_le_card (I : Finset (Fin n)) (c : Y) : constLoss D I c ≤ I.card := by
  rw [constLoss_apply]; exact sum_zeroOneLoss_le_card I _ _
lemma constLoss_union_disjoint {I₁ I₂ : Finset (Fin n)} (h : Disjoint I₁ I₂) (c : Y) :
    constLoss D (I₁ ∪ I₂) c = constLoss D I₁ c + constLoss D I₂ c := by
  rw [constLoss_apply, constLoss_apply, constLoss_apply, Finset.sum_union h]
end EmpiricalAndConstLoss

section LeafOptimalLoss
variable {n p : ℕ} {Y : Type*} [Fintype Y] [Nonempty Y] [DecidableEq Y] (D : Dataset n p Y)
/-- Optimal constant-label leaf loss $V_0(\mathcal{I}) = \min_{c \in Y} L(\mathcal{I}, c)$. -/
noncomputable def leafOptimalLoss (I : Finset (Fin n)) : ℕ :=
  (Finset.univ.image (constLoss D I)).min' (Finset.univ_nonempty.image _)
lemma leafOptimalLoss_def (I : Finset (Fin n)) : leafOptimalLoss D I =
    (Finset.univ.image (constLoss D I)).min' (Finset.univ_nonempty.image _) := by rfl
lemma leafOptimalLoss_le_constLoss (I : Finset (Fin n)) (c : Y) :
    leafOptimalLoss D I ≤ constLoss D I c :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ c))
lemma exists_constLoss_eq_leafOptimalLoss (I : Finset (Fin n)) :
    ∃ c : Y, constLoss D I c = leafOptimalLoss D I := by
  obtain ⟨c, _, hc⟩ := Finset.mem_image.mp
    (Finset.min'_mem (Finset.univ.image (constLoss D I)) (Finset.univ_nonempty.image _))
  exact ⟨c, hc⟩
@[simp] lemma leafOptimalLoss_empty : leafOptimalLoss D ∅ = 0 := by
  obtain ⟨c₀⟩ := ‹Nonempty Y›
  exact Nat.eq_zero_of_le_zero ((leafOptimalLoss_le_constLoss D ∅ c₀).trans (by simp))
lemma leafOptimalLoss_le_card (I : Finset (Fin n)) : leafOptimalLoss D I ≤ I.card := by
  obtain ⟨c₀⟩ := ‹Nonempty Y›
  exact (leafOptimalLoss_le_constLoss D I c₀).trans (constLoss_le_card D I c₀)
lemma leafOptimalLoss_eq_zero_of_card_le_one {I : Finset (Fin n)} (hI : I.card ≤ 1) :
    leafOptimalLoss D I = 0 := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hI with h0 | h1
  · rw [Finset.card_eq_zero.mp h0, leafOptimalLoss_empty]
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
    refine Nat.eq_zero_of_le_zero ((leafOptimalLoss_le_constLoss D {i} (D.labels i)).trans ?_)
    simp [constLoss_apply]
/-- Superadditivity of $V_0$ under disjoint union: $V_0(I_1) + V_0(I_2) \le V_0(I_1 \cup I_2)$. -/
theorem leafOptimalLoss_add_le_of_disjoint_union {I₁ I₂ : Finset (Fin n)} (h : Disjoint I₁ I₂) :
    leafOptimalLoss D I₁ + leafOptimalLoss D I₂ ≤ leafOptimalLoss D (I₁ ∪ I₂) := by
  obtain ⟨c, hc⟩ := exists_constLoss_eq_leafOptimalLoss D (I₁ ∪ I₂)
  rw [← hc, constLoss_union_disjoint D h c]
  exact Nat.add_le_add (leafOptimalLoss_le_constLoss D I₁ c) (leafOptimalLoss_le_constLoss D I₂ c)
end LeafOptimalLoss

/-! ### Node Reachability Sample Sets, Subtree Grafting, and Optimal Depth-$d$ Loss -/

section ReachedSamples
variable {n p : ℕ} {Y : Type*} (D : Dataset n p Y) (I : Finset (Fin n))
  (T : AxisAlignedTree (Fin p) ℝ Y)
/-- Subset $\mathcal{I}_t = \{i \in I \mid T\text{ reaches node }t\text{ on }x_i\}$. -/
noncomputable def reachedSamples (t : ℕ) : Finset (Fin n) :=
  I.filter (fun i ↦ T.reachesNode t (D.features i))
lemma reachedSamples_def (t : ℕ) :
    reachedSamples D I T t = I.filter (fun i ↦ T.reachesNode t (D.features i)) := by rfl
@[simp] lemma mem_reachedSamples {D : Dataset n p Y} {I : Finset (Fin n)}
    {T : AxisAlignedTree (Fin p) ℝ Y} {t : ℕ} {i : Fin n} :
    i ∈ reachedSamples D I T t ↔ i ∈ I ∧ T.reachesNode t (D.features i) := by
  rw [reachedSamples_def, Finset.mem_filter]
@[simp] lemma reachedSamples_zero : reachedSamples D I T 0 = I := by ext i; simp
lemma reachedSamples_subset (t : ℕ) : reachedSamples D I T t ⊆ I := by
  rw [reachedSamples_def]; exact Finset.filter_subset _ I
lemma disjoint_reachedSamples_of_mem_levelBranchNodes {ℓ t₁ t₂ : ℕ} (ht₁ : t₁ ∈ levelBranchNodes ℓ)
    (ht₂ : t₂ ∈ levelBranchNodes ℓ) (hne : t₁ ≠ t₂) :
    Disjoint (reachedSamples D I T t₁) (reachedSamples D I T t₂) := by
  rw [Finset.disjoint_left]
  exact fun _ hi₁ hi₂ ↦ Set.disjoint_left.mp (T.disjoint_setOf_reachesNode ht₁ ht₂ hne)
    (mem_reachedSamples.mp hi₁).2 (mem_reachedSamples.mp hi₂).2
lemma biUnion_reachedSamples_levelBranchNodes (ℓ : ℕ) :
    (levelBranchNodes ℓ).biUnion (reachedSamples D I T) = I := by
  ext i; simp only [Finset.mem_biUnion, mem_reachedSamples]
  refine ⟨fun ⟨_, _, hi, _⟩ ↦ hi, fun hi ↦ ?_⟩
  obtain ⟨t, ht, hreach⟩ := T.exists_mem_levelBranchNodes_reachesNode ℓ (D.features i)
  exact ⟨t, ht, hi, hreach⟩
lemma reachedSamples_replaceSubtree_of_le_nodeDepth (T_sub : AxisAlignedTree (Fin p) ℝ Y) {t s : ℕ}
    (hs : nodeDepth s ≤ nodeDepth t) :
    reachedSamples D I (T.replaceSubtree t T_sub) s = reachedSamples D I T s := by
  ext i; simp only [mem_reachedSamples, T.reachesNode_replaceSubtree_of_le_nodeDepth T_sub hs]
end ReachedSamples

section SubtreeGraftingLoss
variable {n p : ℕ} {Y : Type*} [DecidableEq Y] (D : Dataset n p Y)
private lemma empiricalLoss_subtreeAt_reachedSamples (I : Finset (Fin n))
    {T : AxisAlignedTree (Fin p) ℝ Y} {t : ℕ} (ht : nodeDepth t ≤ T.depth) :
    empiricalLoss D (reachedSamples D I T t) (T.subtreeAt t) =
      empiricalLoss D (reachedSamples D I T t) T := empiricalLoss_congr D _ fun _ hi ↦
    AxisAlignedTree.eval_subtreeAt_of_reachesNode ht (mem_reachedSamples.mp hi).2
lemma empiricalLoss_subtreeAt_le (I : Finset (Fin n)) {T : AxisAlignedTree (Fin p) ℝ Y} {t : ℕ}
    (ht : nodeDepth t ≤ T.depth) :
    empiricalLoss D (reachedSamples D I T t) (T.subtreeAt t) ≤ empiricalLoss D I T := by
  rw [empiricalLoss_subtreeAt_reachedSamples D I ht]
  exact empiricalLoss_mono_subset D (reachedSamples_subset D I T t) T
/-- Additive subtree-grafting loss decomposition in $\mathbb{N}$. -/
theorem empiricalLoss_replaceSubtree_add (I : Finset (Fin n))
    {T T_sub : AxisAlignedTree (Fin p) ℝ Y} {t : ℕ} (ht : nodeDepth t ≤ T.depth)
    (hD : T_sub.depth = T.depth - nodeDepth t) : empiricalLoss D I (T.replaceSubtree t T_sub) +
      empiricalLoss D (reachedSamples D I T t) (T.subtreeAt t) =
      empiricalLoss D I T + empiricalLoss D (reachedSamples D I T t) T_sub := by
  have hsub : reachedSamples D I T t ⊆ I := reachedSamples_subset D I T t
  have hunreach : empiricalLoss D (I \ reachedSamples D I T t) (T.replaceSubtree t T_sub) =
      empiricalLoss D (I \ reachedSamples D I T t) T := empiricalLoss_congr D _ fun i hi ↦ by
    rw [Finset.mem_sdiff, mem_reachedSamples, not_and] at hi
    exact AxisAlignedTree.eval_replaceSubtree_of_not_reachesNode T_sub ht (hi.2 hi.1)
  have hreach : empiricalLoss D (reachedSamples D I T t) (T.replaceSubtree t T_sub) =
      empiricalLoss D (reachedSamples D I T t) T_sub := empiricalLoss_congr D _ fun _ hi ↦
    AxisAlignedTree.eval_replaceSubtree_of_reachesNode ht hD (mem_reachedSamples.mp hi).2
  rw [← empiricalLoss_sdiff_add D hsub (T.replaceSubtree t T_sub),
    ← empiricalLoss_sdiff_add D hsub T, hunreach, hreach,
    empiricalLoss_subtreeAt_reachedSamples D I ht]; omega
/-- Signed subtree-grafting loss identity in $\mathbb{Z}$. -/
theorem empiricalLoss_replaceSubtree_eq (I : Finset (Fin n))
    {T T_sub : AxisAlignedTree (Fin p) ℝ Y} {t : ℕ} (ht : nodeDepth t ≤ T.depth)
    (hD : T_sub.depth = T.depth - nodeDepth t) :
    (empiricalLoss D I (T.replaceSubtree t T_sub) : ℤ) = (empiricalLoss D I T : ℤ) -
      (empiricalLoss D (reachedSamples D I T t) (T.subtreeAt t) : ℤ) +
      (empiricalLoss D (reachedSamples D I T t) T_sub : ℤ) := by
  have h := empiricalLoss_replaceSubtree_add D I ht hD; omega
/-- Minimum empirical loss $L(\mathcal{I}) = \inf_{T \in S} L(\mathcal{I}, T)$ over family $S$. -/
noncomputable def familyOptimalLoss (S : Set (AxisAlignedTree (Fin p) ℝ Y))
    (I : Finset (Fin n)) : ℕ := sInf ((empiricalLoss D I) '' S)
lemma familyOptimalLoss_def (S : Set (AxisAlignedTree (Fin p) ℝ Y)) (I : Finset (Fin n)) :
    familyOptimalLoss D S I = sInf ((empiricalLoss D I) '' S) := by rfl
lemma familyOptimalLoss_le_of_mem {S : Set (AxisAlignedTree (Fin p) ℝ Y)} (I : Finset (Fin n))
    {T : AxisAlignedTree (Fin p) ℝ Y} (hT : T ∈ S) :
    familyOptimalLoss D S I ≤ empiricalLoss D I T := Nat.sInf_le ⟨T, hT, rfl⟩
lemma exists_mem_empiricalLoss_eq_familyOptimalLoss {S : Set (AxisAlignedTree (Fin p) ℝ Y)}
    (hS : S.Nonempty) (I : Finset (Fin n)) :
    ∃ T ∈ S, empiricalLoss D I T = familyOptimalLoss D S I :=
  Nat.sInf_mem (hS.image (empiricalLoss D I))
end SubtreeGraftingLoss

/-- Family $\mathcal{T}_d = \{T \mid \mathrm{depth}(T) = d\}$ of depth-$d$ axis-aligned trees. -/
def treesOfDepth (p : ℕ) (Y : Type*) (d : ℕ) : Set (AxisAlignedTree (Fin p) ℝ Y) :=
  {T | T.depth = d}
lemma treesOfDepth_def (p : ℕ) (Y : Type*) (d : ℕ) : treesOfDepth p Y d = {T | T.depth = d} := by
  rfl
@[simp] lemma mem_treesOfDepth_iff {p : ℕ} {Y : Type*} {d : ℕ} {T : AxisAlignedTree (Fin p) ℝ Y} :
    T ∈ treesOfDepth p Y d ↔ T.depth = d := by rfl
lemma treesOfDepth_nonempty {p : ℕ} {Y : Type*} [NeZero p] [Nonempty Y] (d : ℕ) :
    (treesOfDepth p Y d).Nonempty := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›; exact ⟨AxisAlignedTree.constTree d 0 0 y₀, rfl⟩

section OptimalLossBasic
variable {n p : ℕ} {Y : Type*} [DecidableEq Y] (D : Dataset n p Y)
/-- Optimal depth-$d$ loss $V_d(\mathcal{I}) = \min_{T \in \mathcal{T}_d} L(\mathcal{I}, T)$. -/
noncomputable def optimalLoss (d : ℕ) (I : Finset (Fin n)) : ℕ :=
  familyOptimalLoss D (treesOfDepth p Y d) I
lemma optimalLoss_def (d : ℕ) (I : Finset (Fin n)) :
    optimalLoss D d I = familyOptimalLoss D (treesOfDepth p Y d) I := by rfl
lemma optimalLoss_le_empiricalLoss {d : ℕ} (I : Finset (Fin n)) {T : AxisAlignedTree (Fin p) ℝ Y}
    (hT : T.depth = d) : optimalLoss D d I ≤ empiricalLoss D I T :=
  familyOptimalLoss_le_of_mem D I hT
@[simp] lemma optimalLoss_empty (d : ℕ) : optimalLoss D d ∅ = 0 := by
  rcases (treesOfDepth p Y d).eq_empty_or_nonempty with h | ⟨T, hT⟩
  · rw [optimalLoss_def, familyOptimalLoss_def]; simp [h]
  · exact Nat.eq_zero_of_le_zero ((optimalLoss_le_empiricalLoss D ∅ hT).trans (by simp))
end OptimalLossBasic

section OptimalLoss
variable {n p : ℕ} {Y : Type*} [NeZero p] [Nonempty Y] [DecidableEq Y] (D : Dataset n p Y)
lemma exists_optimalTree (d : ℕ) (I : Finset (Fin n)) :
    ∃ T : AxisAlignedTree (Fin p) ℝ Y, T.depth = d ∧ empiricalLoss D I T = optimalLoss D d I :=
  exists_mem_empiricalLoss_eq_familyOptimalLoss D (treesOfDepth_nonempty d) I
/-- Depth monotonicity step: $V_{d+1}(\mathcal{I}) \le V_d(\mathcal{I})$. -/
theorem optimalLoss_succ_le (d : ℕ) (I : Finset (Fin n)) :
    optimalLoss D (d + 1) I ≤ optimalLoss D d I := by
  obtain ⟨T, hT, hloss⟩ := exists_optimalTree D d I
  let T' := AxisAlignedTree.joinSubtrees 0 0 T T
  have heq : empiricalLoss D I T' = empiricalLoss D I T :=
    empiricalLoss_congr D I fun _ _ ↦ by simp [T', AxisAlignedTree.eval_joinSubtrees rfl]
  exact (optimalLoss_le_empiricalLoss D I (by simp [T', hT])).trans (heq.trans hloss).le
lemma optimalLoss_mono_depth (I : Finset (Fin n)) {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) :
    optimalLoss D d₂ I ≤ optimalLoss D d₁ I := by
  induction hd with | refl => exact le_rfl | step _ ih => exact (optimalLoss_succ_le D _ I).trans ih
end OptimalLoss

section OptimalLossZero
variable {n p : ℕ} {Y : Type*} [NeZero p] [Fintype Y] [Nonempty Y] [DecidableEq Y]
  (D : Dataset n p Y)
/-- At depth $0$, $V_0(\mathcal{I}) = \min_{c \in Y} L(\mathcal{I}, c)$. -/
@[simp] theorem optimalLoss_zero (I : Finset (Fin n)) :
    optimalLoss D 0 I = leafOptimalLoss D I := by
  refine le_antisymm ?_ ?_
  · obtain ⟨c, hc⟩ := exists_constLoss_eq_leafOptimalLoss D I
    rw [← hc, ← empiricalLoss_constTree D I 0 0 0 c]; exact optimalLoss_le_empiricalLoss D I rfl
  · obtain ⟨T, hT, hloss⟩ := exists_optimalTree D 0 I
    have heval : empiricalLoss D I T = constLoss D I (T.leafLabel 0) := by
      rw [empiricalLoss_apply, constLoss_apply]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
      rw [AxisAlignedTree.eval_eq_leafLabel_routedLeaf, AxisAlignedTree.routedLeaf_eq_routeFrom,
        hT, AxisAlignedTree.routeFrom_zero]
    rw [← hloss, heval]; exact leafOptimalLoss_le_constLoss D I (T.leafLabel 0)
lemma optimalLoss_eq_zero_of_leafOptimalLoss_eq_zero (d : ℕ) {I : Finset (Fin n)}
    (h : leafOptimalLoss D I = 0) : optimalLoss D d I = 0 := by
  refine Nat.eq_zero_of_le_zero ((optimalLoss_mono_depth D I (Nat.zero_le d)).trans ?_)
  rw [optimalLoss_zero, h]
end OptimalLossZero

/-! ### Candidate Split Thresholds, Counts, and Sample Partitions -/

section CandidateThresholds
variable {n p : ℕ} {Y : Type*} (D : Dataset n p Y) (I : Finset (Fin n)) (a : Fin p)
/-- Strictly increasing list $u_1^a < \dots < u_{n_a}^a$ of distinct values of feature $a$. -/
noncomputable def distinctFeatureValues : List ℝ := (I.image (fun i ↦ D.features i a)).sort (· ≤ ·)
lemma distinctFeatureValues_def :
    distinctFeatureValues D I a = (I.image (fun i ↦ D.features i a)).sort (· ≤ ·) := by rfl
/-- Number $n_a = |\{x_i^a \mid i \in I\}|$ of distinct values of feature $a$ over $I$. -/
noncomputable def numDistinctValues : ℕ := (I.image (fun i ↦ D.features i a)).card
lemma numDistinctValues_def :
    numDistinctValues D I a = (I.image (fun i ↦ D.features i a)).card := by rfl
@[simp] lemma length_distinctFeatureValues :
    (distinctFeatureValues D I a).length = numDistinctValues D I a := by
  rw [distinctFeatureValues_def, numDistinctValues_def, Finset.length_sort]
lemma numDistinctValues_le_card : numDistinctValues D I a ≤ I.card := by
  rw [numDistinctValues_def]; exact Finset.card_image_le
@[simp] lemma numDistinctValues_empty : numDistinctValues D ∅ a = 0 := by rfl

/-- Candidate split-threshold index set $\mathcal{K}^a = \{0, \dots, n_a\}$. -/
noncomputable def candidateIndices : Finset ℕ := Finset.Iic (numDistinctValues D I a)
lemma candidateIndices_def : candidateIndices D I a = Finset.Iic (numDistinctValues D I a) := by rfl
@[simp] lemma mem_candidateIndices_iff {D : Dataset n p Y} {I : Finset (Fin n)} {a : Fin p}
    {k : ℕ} : k ∈ candidateIndices D I a ↔ k ≤ numDistinctValues D I a := by
  rw [candidateIndices_def, Finset.mem_Iic]
@[simp] lemma card_candidateIndices :
    (candidateIndices D I a).card = numDistinctValues D I a + 1 := by
  rw [candidateIndices_def, Nat.card_Iic]
lemma zero_mem_candidateIndices : 0 ∈ candidateIndices D I a :=
  mem_candidateIndices_iff.mpr (Nat.zero_le _)
lemma numDistinctValues_mem_candidateIndices :
    numDistinctValues D I a ∈ candidateIndices D I a := mem_candidateIndices_iff.mpr le_rfl
lemma candidateIndices_nonempty : (candidateIndices D I a).Nonempty :=
  ⟨0, zero_mem_candidateIndices D I a⟩

/-- Extended feature value sequence $u_k^a$ ($u_0^a = u_1^a - 1$, $u_{n_a+1}^a = u_{n_a}^a + 1$). -/
noncomputable def extendedFeatureValue (k : ℕ) : ℝ := let vals := distinctFeatureValues D I a
  if hne : vals = [] then if k = 0 then -1 else (k : ℝ)
  else if k = 0 then vals.head hne - 1 else if hk : k - 1 < vals.length then vals[k - 1]
  else vals.getLast hne + ((k - vals.length : ℕ) : ℝ)
lemma extendedFeatureValue_def (k : ℕ) : extendedFeatureValue D I a k =
    let vals := distinctFeatureValues D I a
    if hne : vals = [] then if k = 0 then -1 else (k : ℝ)
    else if k = 0 then vals.head hne - 1 else if hk : k - 1 < vals.length then vals[k - 1]
    else vals.getLast hne + ((k - vals.length : ℕ) : ℝ) := by rfl

private lemma extendedFeatureValue_lt_succ (k : ℕ) :
    extendedFeatureValue D I a k < extendedFeatureValue D I a (k + 1) := by
  rw [extendedFeatureValue_def, extendedFeatureValue_def]; dsimp only
  set vals := distinctFeatureValues D I a; by_cases hnil : vals = []
  · simp only [hnil, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
    rcases eq_or_ne k 0 with rfl | hk0
    · norm_num
    · simp only [hk0, ↓reduceIte, Nat.cast_add, Nat.cast_one]; linarith
  · simp only [hnil, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    have hpos : 0 < vals.length := List.length_pos_of_ne_nil hnil
    have hsort : vals.SortedLT := Finset.sortedLT_sort (I.image (fun i ↦ D.features i a))
    rcases eq_or_ne k 0 with rfl | hk0
    · simp only [↓reduceIte, hpos, ↓reduceDIte, List.head_eq_getElem]; linarith
    · simp only [hk0, ↓reduceIte]; by_cases hk : k < vals.length
      · simp only [show k - 1 < vals.length by omega, hk, ↓reduceDIte]
        exact hsort.getElem_lt_getElem_of_lt (by omega)
      · by_cases hk1 : k - 1 < vals.length
        · obtain rfl : k = vals.length := by omega
          simp only [hk1, lt_irrefl, ↓reduceDIte, List.getLast_eq_getElem, Nat.add_sub_cancel_left,
            Nat.cast_one]; linarith
        · simp only [hk1, hk, ↓reduceDIte]
          have hsub : ((k - vals.length : ℕ) : ℝ) < ((k + 1 - vals.length : ℕ) : ℝ) := by
            exact_mod_cast (show k - vals.length < k + 1 - vals.length by omega)
          linarith

lemma extendedFeatureValue_strictMono : StrictMono (extendedFeatureValue D I a) :=
  strictMono_nat_of_lt_succ (extendedFeatureValue_lt_succ D I a)
lemma extendedFeatureValue_strictMono_on :
    StrictMonoOn (extendedFeatureValue D I a) (Set.Iic (numDistinctValues D I a + 1)) :=
  (extendedFeatureValue_strictMono D I a).strictMonoOn _
private lemma exists_index_extendedFeatureValue_eq {i : Fin n} (hi : i ∈ I) :
    ∃ m, 1 ≤ m ∧ m ≤ numDistinctValues D I a ∧ extendedFeatureValue D I a m = D.features i a := by
  have hmem : D.features i a ∈ distinctFeatureValues D I a := by
    rw [distinctFeatureValues_def, Finset.mem_sort, Finset.mem_image]; exact ⟨i, hi, rfl⟩
  obtain ⟨idx, hidx, hval⟩ := List.mem_iff_getElem.mp hmem
  have hnil : distinctFeatureValues D I a ≠ [] := List.ne_nil_of_length_pos (by omega)
  rw [length_distinctFeatureValues] at hidx; refine ⟨idx + 1, by omega, by omega, ?_⟩
  rw [extendedFeatureValue_def]; dsimp only; simp [hnil, hidx, hval]

/-- Candidate midpoint threshold $\beta_k^a = (u_k^a + u_{k+1}^a) / 2$. -/
noncomputable def candidateThreshold (k : ℕ) : ℝ :=
  (extendedFeatureValue D I a k + extendedFeatureValue D I a (k + 1)) / 2
lemma candidateThreshold_def (k : ℕ) : candidateThreshold D I a k =
    (extendedFeatureValue D I a k + extendedFeatureValue D I a (k + 1)) / 2 := by rfl
private lemma extendedFeatureValue_lt_candidateThreshold (k : ℕ) :
    extendedFeatureValue D I a k < candidateThreshold D I a k := by
  have h := extendedFeatureValue_lt_succ D I a k; rw [candidateThreshold_def]; linarith
private lemma candidateThreshold_lt_extendedFeatureValue_succ (k : ℕ) :
    candidateThreshold D I a k < extendedFeatureValue D I a (k + 1) := by
  have h := extendedFeatureValue_lt_succ D I a k; rw [candidateThreshold_def]; linarith
lemma candidateThreshold_strictMono : StrictMono (candidateThreshold D I a) := by
  intro k₁ k₂ hlt; have h₁ := extendedFeatureValue_strictMono D I a hlt
  have h₂ := extendedFeatureValue_strictMono D I a (Nat.add_lt_add_right hlt 1)
  rw [candidateThreshold_def, candidateThreshold_def]; linarith
lemma candidateThreshold_strictMono_on :
    StrictMonoOn (candidateThreshold D I a) (candidateIndices D I a : Set ℕ) :=
  (candidateThreshold_strictMono D I a).strictMonoOn _
end CandidateThresholds

section CandidateSeparation
variable {n p : ℕ} {Y : Type*} (D : Dataset n p Y) {I : Finset (Fin n)} (a : Fin p)
lemma features_ne_candidateThreshold {i : Fin n} (hi : i ∈ I) (k : ℕ) :
    D.features i a ≠ candidateThreshold D I a k := by
  obtain ⟨m, _, _, hm⟩ := exists_index_extendedFeatureValue_eq D I a hi; rw [← hm]
  rcases le_or_gt m k with hle | hgt
  · exact (((extendedFeatureValue_strictMono D I a).monotone hle).trans_lt
      (extendedFeatureValue_lt_candidateThreshold D I a k)).ne
  · exact ((candidateThreshold_lt_extendedFeatureValue_succ D I a k).trans_le
      ((extendedFeatureValue_strictMono D I a).monotone hgt)).ne'
lemma candidateThreshold_zero_lt {i : Fin n} (hi : i ∈ I) :
    candidateThreshold D I a 0 < D.features i a := by
  obtain ⟨m, hm1, _, hm⟩ := exists_index_extendedFeatureValue_eq D I a hi; rw [← hm]
  exact (candidateThreshold_lt_extendedFeatureValue_succ D I a 0).trans_le
    ((extendedFeatureValue_strictMono D I a).monotone hm1)
lemma lt_candidateThreshold_numDistinctValues {i : Fin n} (hi : i ∈ I) :
    D.features i a < candidateThreshold D I a (numDistinctValues D I a) := by
  obtain ⟨m, _, hm_le, hm⟩ := exists_index_extendedFeatureValue_eq D I a hi; rw [← hm]
  exact ((extendedFeatureValue_strictMono D I a).monotone hm_le).trans_lt
    (extendedFeatureValue_lt_candidateThreshold D I a _)
end CandidateSeparation

section CandidatePartitions
variable {n p : ℕ} {Y : Type*} (D : Dataset n p Y) (I : Finset (Fin n)) (a : Fin p)
/-- Sufficiency of candidate midpoint thresholds: every $\theta \in \mathbb{R}$ induces the same
partition on $I$ as $\beta_k^a$ for some $k \in \mathcal{K}^a$. -/
theorem exists_mem_candidateIndices_le_iff (θ : ℝ) : ∃ k ∈ candidateIndices D I a,
    ∀ i ∈ I, (D.features i a ≤ θ ↔ D.features i a ≤ candidateThreshold D I a k) := by
  let S : Finset ℕ := insert 0 ((Finset.Icc 1 (numDistinctValues D I a)).filter
    (fun m ↦ extendedFeatureValue D I a m ≤ θ))
  let k : ℕ := S.max' (Finset.insert_nonempty 0 _)
  have hk_mem : k ∈ candidateIndices D I a := by
    rw [mem_candidateIndices_iff]
    refine Finset.max'_le S (Finset.insert_nonempty 0 _) (numDistinctValues D I a) fun m hm ↦ ?_
    rcases Finset.mem_insert.mp hm with rfl | hm'
    · exact Nat.zero_le _
    · exact (Finset.mem_Icc.mp (Finset.mem_filter.mp hm').1).2
  refine ⟨k, hk_mem, fun i hi ↦ ?_⟩
  obtain ⟨m, hm1, hm_le, hm_eq⟩ := exists_index_extendedFeatureValue_eq D I a hi
  rw [← hm_eq]; refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
  · have hmS : m ∈ S :=
      Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm1, hm_le⟩, hle⟩)
    exact (((extendedFeatureValue_strictMono D I a).monotone (Finset.le_max' S m hmS)).trans_lt
      (extendedFeatureValue_lt_candidateThreshold D I a k)).le
  · have hmk : m ≤ k := Nat.lt_succ_iff.mp ((extendedFeatureValue_strictMono D I a).lt_iff_lt.mp
      (hle.trans_lt (candidateThreshold_lt_extendedFeatureValue_succ D I a k)))
    have hk_filt := (Finset.mem_filter.mp (Finset.mem_of_mem_insert_of_ne
      (Finset.max'_mem S (Finset.insert_nonempty 0 _)) (by omega))).2
    exact ((extendedFeatureValue_strictMono D I a).monotone hmk).trans hk_filt

/-- Feature candidate threshold set $\mathcal{B}^a = \{\beta_k^a \mid k \in \mathcal{K}^a\}$. -/
noncomputable def featureThresholdSet : Finset ℝ :=
  (candidateIndices D I a).image (candidateThreshold D I a)
lemma featureThresholdSet_def :
    featureThresholdSet D I a = (candidateIndices D I a).image (candidateThreshold D I a) := by rfl
@[simp] lemma mem_featureThresholdSet_iff {D : Dataset n p Y} {I : Finset (Fin n)} {a : Fin p}
    {θ : ℝ} : θ ∈ featureThresholdSet D I a ↔
      ∃ k ∈ candidateIndices D I a, candidateThreshold D I a k = θ := by
  rw [featureThresholdSet_def, Finset.mem_image]
/-- Pooled candidate threshold set $\mathcal{B} = \bigcup_{a \in [p]} \mathcal{B}^a$. -/
noncomputable def allThresholdSet : Finset ℝ := Finset.univ.biUnion (featureThresholdSet D I)
lemma allThresholdSet_def :
    allThresholdSet D I = Finset.univ.biUnion (featureThresholdSet D I) := by rfl
@[simp] lemma mem_allThresholdSet_iff {D : Dataset n p Y} {I : Finset (Fin n)} {θ : ℝ} :
    θ ∈ allThresholdSet D I ↔ ∃ a : Fin p, θ ∈ featureThresholdSet D I a := by
  simp [allThresholdSet_def]
/-- Cumulative left-child sample count $\zeta(k) = |\{i \in I \mid x_i^a \le \beta_k^a\}|$. -/
noncomputable def leftSampleCount (k : ℕ) : ℕ :=
  (I.filter (fun i ↦ D.features i a ≤ candidateThreshold D I a k)).card
lemma leftSampleCount_def (k : ℕ) : leftSampleCount D I a k =
    (I.filter (fun i ↦ D.features i a ≤ candidateThreshold D I a k)).card := by rfl
@[simp] lemma leftSampleCount_zero : leftSampleCount D I a 0 = 0 := by
  rw [leftSampleCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  exact fun _ hi ↦ not_le_of_gt (candidateThreshold_zero_lt D a hi)
@[simp] lemma leftSampleCount_numDistinctValues :
    leftSampleCount D I a (numDistinctValues D I a) = I.card := by
  rw [leftSampleCount_def, Finset.filter_eq_self.mpr]
  exact fun _ hi ↦ (lt_candidateThreshold_numDistinctValues D a hi).le
lemma leftSampleCount_le_card (k : ℕ) : leftSampleCount D I a k ≤ I.card := by
  rw [leftSampleCount_def]; exact Finset.card_filter_le _ _
lemma leftSampleCount_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    leftSampleCount D I a k₁ ≤ leftSampleCount D I a k₂ := by
  rw [leftSampleCount_def, leftSampleCount_def]; refine Finset.card_le_card fun i hi ↦ ?_
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, hi.2.trans ((candidateThreshold_strictMono D I a).monotone hk)⟩

/-- Threshold-interval sample subset $\mathcal{I}_{[k_1, k_2]}^a$. -/
noncomputable def intervalSamples (k₁ k₂ : ℕ) : Finset (Fin n) := I.filter (fun i ↦
  candidateThreshold D I a k₁ ≤ D.features i a ∧ D.features i a ≤ candidateThreshold D I a k₂)
lemma intervalSamples_def (k₁ k₂ : ℕ) : intervalSamples D I a k₁ k₂ = I.filter (fun i ↦
    candidateThreshold D I a k₁ ≤ D.features i a ∧
      D.features i a ≤ candidateThreshold D I a k₂) := by rfl
@[simp] lemma mem_intervalSamples_iff {D : Dataset n p Y} {I : Finset (Fin n)} {a : Fin p}
    {k₁ k₂ : ℕ} {i : Fin n} : i ∈ intervalSamples D I a k₁ k₂ ↔
      i ∈ I ∧ candidateThreshold D I a k₁ ≤ D.features i a ∧
        D.features i a ≤ candidateThreshold D I a k₂ := by
  rw [intervalSamples_def, Finset.mem_filter]
@[simp] lemma intervalSamples_self (k : ℕ) : intervalSamples D I a k k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  exact fun _ hi ↦ features_ne_candidateThreshold D a (mem_intervalSamples_iff.mp hi).1 k
    (le_antisymm (mem_intervalSamples_iff.mp hi).2.2 (mem_intervalSamples_iff.mp hi).2.1)
/-- Left-child sample set $\mathcal{I}_{[0, k]}^a$ induced by splitting feature $a$ at index $k$. -/
noncomputable def leftChildSamples (k : ℕ) : Finset (Fin n) := intervalSamples D I a 0 k
lemma leftChildSamples_def (k : ℕ) : leftChildSamples D I a k = intervalSamples D I a 0 k := by rfl
/-- Right-child sample set $\mathcal{I}_{[k, n_a]}^a$ for feature $a$ and index $k$. -/
noncomputable def rightChildSamples (k : ℕ) : Finset (Fin n) :=
  intervalSamples D I a k (numDistinctValues D I a)
lemma rightChildSamples_def (k : ℕ) :
    rightChildSamples D I a k = intervalSamples D I a k (numDistinctValues D I a) := by rfl
lemma leftChildSamples_eq_filter (k : ℕ) :
    leftChildSamples D I a k = I.filter (fun i ↦ D.features i a ≤ candidateThreshold D I a k) := by
  ext i; simp only [leftChildSamples_def, mem_intervalSamples_iff, Finset.mem_filter]
  exact ⟨fun ⟨hi, _, hle⟩ ↦ ⟨hi, hle⟩,
    fun ⟨hi, hle⟩ ↦ ⟨hi, (candidateThreshold_zero_lt D a hi).le, hle⟩⟩
lemma rightChildSamples_eq_filter (k : ℕ) :
    rightChildSamples D I a k = I.filter (fun i ↦ candidateThreshold D I a k < D.features i a) := by
  ext i; simp only [rightChildSamples_def, mem_intervalSamples_iff, Finset.mem_filter]
  refine ⟨fun ⟨hi, hge, _⟩ ↦
      ⟨hi, lt_of_le_of_ne hge (features_ne_candidateThreshold D a hi k).symm⟩,
    fun ⟨hi, hgt⟩ ↦ ⟨hi, hgt.le, (lt_candidateThreshold_numDistinctValues D a hi).le⟩⟩
lemma disjoint_leftChildSamples_rightChildSamples (k : ℕ) :
    Disjoint (leftChildSamples D I a k) (rightChildSamples D I a k) := by
  rw [leftChildSamples_eq_filter, rightChildSamples_eq_filter, Finset.disjoint_left]
  exact fun _ hiL hiR ↦ not_lt_of_ge (Finset.mem_filter.mp hiL).2 (Finset.mem_filter.mp hiR).2
lemma leftChildSamples_union_rightChildSamples (k : ℕ) :
    leftChildSamples D I a k ∪ rightChildSamples D I a k = I := by
  ext i; simp only [Finset.mem_union, leftChildSamples_eq_filter, rightChildSamples_eq_filter,
    Finset.mem_filter]; exact ⟨fun h ↦ h.elim And.left And.left,
    fun hi ↦ (le_or_gt (D.features i a) (candidateThreshold D I a k)).imp
      (fun hle ↦ ⟨hi, hle⟩) (fun hgt ↦ ⟨hi, hgt⟩)⟩
@[simp] lemma leftChildSamples_zero : leftChildSamples D I a 0 = ∅ := by
  rw [leftChildSamples_def, intervalSamples_self]
@[simp] lemma rightChildSamples_zero : rightChildSamples D I a 0 = I := by
  simpa using leftChildSamples_union_rightChildSamples D I a 0
@[simp] lemma leftChildSamples_numDistinctValues :
    leftChildSamples D I a (numDistinctValues D I a) = I := by
  rw [leftChildSamples_eq_filter, Finset.filter_eq_self]
  exact fun _ hi ↦ (lt_candidateThreshold_numDistinctValues D a hi).le
@[simp] lemma rightChildSamples_numDistinctValues :
    rightChildSamples D I a (numDistinctValues D I a) = ∅ := by
  rw [rightChildSamples_def, intervalSamples_self]
@[simp] lemma card_leftChildSamples (k : ℕ) :
    (leftChildSamples D I a k).card = leftSampleCount D I a k := by
  rw [leftChildSamples_eq_filter, leftSampleCount_def]
lemma card_rightChildSamples (k : ℕ) :
    (rightChildSamples D I a k).card = I.card - leftSampleCount D I a k := by
  have h := Finset.card_union_of_disjoint (disjoint_leftChildSamples_rightChildSamples D I a k)
  rw [leftChildSamples_union_rightChildSamples, card_leftChildSamples] at h; omega
lemma leftChildSamples_mono {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    leftChildSamples D I a k₁ ⊆ leftChildSamples D I a k₂ := by
  rw [leftChildSamples_eq_filter, leftChildSamples_eq_filter]; intro i hi
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, hi.2.trans ((candidateThreshold_strictMono D I a).monotone hk)⟩
lemma rightChildSamples_anti {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    rightChildSamples D I a k₂ ⊆ rightChildSamples D I a k₁ := by
  rw [rightChildSamples_eq_filter, rightChildSamples_eq_filter]; intro i hi
  rw [Finset.mem_filter] at hi ⊢
  exact ⟨hi.1, ((candidateThreshold_strictMono D I a).monotone hk).trans_lt hi.2⟩
end CandidatePartitions

/-! ### Hierarchical Root–Subtree Decomposition -/

section RootSplitLoss
variable {n p : ℕ} {Y : Type*} [DecidableEq Y] (D : Dataset n p Y)
/-- Root-split empirical loss decomposition on equal-depth subtrees $T_L, T_R$. -/
theorem empiricalLoss_joinSubtrees_candidateThreshold (I : Finset (Fin n)) (a : Fin p) (k : ℕ)
    {T_L T_R : AxisAlignedTree (Fin p) ℝ Y} (hD : T_L.depth = T_R.depth) :
    empiricalLoss D I (AxisAlignedTree.joinSubtrees a (candidateThreshold D I a k) T_L T_R) =
      empiricalLoss D (leftChildSamples D I a k) T_L +
        empiricalLoss D (rightChildSamples D I a k) T_R := by
  let T := AxisAlignedTree.joinSubtrees a (candidateThreshold D I a k) T_L T_R
  have hunion : empiricalLoss D I T = empiricalLoss D (leftChildSamples D I a k) T +
      empiricalLoss D (rightChildSamples D I a k) T := by
    rw [← empiricalLoss_union_disjoint D (disjoint_leftChildSamples_rightChildSamples D I a k),
      leftChildSamples_union_rightChildSamples]
  rw [show empiricalLoss D I (AxisAlignedTree.joinSubtrees a (candidateThreshold D I a k) T_L T_R) =
    empiricalLoss D I T from rfl, hunion]; congr 1
  · refine empiricalLoss_congr D _ fun i hi ↦ ?_
    rw [leftChildSamples_eq_filter, Finset.mem_filter] at hi
    simp only [T, AxisAlignedTree.eval_joinSubtrees hD, hi.2, ↓reduceIte]
  · refine empiricalLoss_congr D _ fun i hi ↦ ?_
    rw [rightChildSamples_eq_filter, Finset.mem_filter] at hi
    simp only [T, AxisAlignedTree.eval_joinSubtrees hD, not_le_of_gt hi.2, ↓reduceIte]
/-- Fixed-split root–subtree loss $V_d(\mathcal{I}, a, k)$. -/
noncomputable def splitOptimalLoss (d : ℕ) (I : Finset (Fin n)) (a : Fin p) (k : ℕ) : ℕ :=
  optimalLoss D (d - 1) (leftChildSamples D I a k) +
    optimalLoss D (d - 1) (rightChildSamples D I a k)
lemma splitOptimalLoss_def (d : ℕ) (I : Finset (Fin n)) (a : Fin p) (k : ℕ) :
    splitOptimalLoss D d I a k = optimalLoss D (d - 1) (leftChildSamples D I a k) +
      optimalLoss D (d - 1) (rightChildSamples D I a k) := by rfl
@[simp] lemma splitOptimalLoss_succ (d : ℕ) (I : Finset (Fin n)) (a : Fin p) (k : ℕ) :
    splitOptimalLoss D (d + 1) I a k = optimalLoss D d (leftChildSamples D I a k) +
      optimalLoss D d (rightChildSamples D I a k) := by rfl
/-- Fixed-feature root–subtree loss $V_d(\mathcal{I}, a) = \min_{k \in \mathcal{K}^a}
V_d(\mathcal{I}, a, k)$. -/
noncomputable def featureOptimalLoss (d : ℕ) (I : Finset (Fin n)) (a : Fin p) : ℕ :=
  ((candidateIndices D I a).image (splitOptimalLoss D d I a)).min'
    ((candidateIndices_nonempty D I a).image _)
lemma featureOptimalLoss_def (d : ℕ) (I : Finset (Fin n)) (a : Fin p) :
    featureOptimalLoss D d I a = ((candidateIndices D I a).image (splitOptimalLoss D d I a)).min'
      ((candidateIndices_nonempty D I a).image _) := by rfl
lemma featureOptimalLoss_le_splitOptimalLoss (d : ℕ) (I : Finset (Fin n)) (a : Fin p) {k : ℕ}
    (hk : k ∈ candidateIndices D I a) : featureOptimalLoss D d I a ≤ splitOptimalLoss D d I a k :=
  Finset.min'_le _ _ (Finset.mem_image_of_mem _ hk)
lemma exists_mem_candidateIndices_eq_featureOptimalLoss (d : ℕ) (I : Finset (Fin n)) (a : Fin p) :
    ∃ k ∈ candidateIndices D I a, splitOptimalLoss D d I a k = featureOptimalLoss D d I a :=
  Finset.mem_image.mp (Finset.min'_mem _ ((candidateIndices_nonempty D I a).image _))
end RootSplitLoss

section RootSubtreeDecomposition
variable {n p : ℕ} {Y : Type*} [NeZero p] [Nonempty Y] [DecidableEq Y] (D : Dataset n p Y)
/-- For $d \ge 1$, `optimalLoss D d I` never exceeds `splitOptimalLoss D d I a k`. -/
theorem optimalLoss_le_splitOptimalLoss {d : ℕ} (I : Finset (Fin n)) (a : Fin p) (k : ℕ)
    (hd : 1 ≤ d) : optimalLoss D d I ≤ splitOptimalLoss D d I a k := by
  obtain ⟨T_L, hTL, hlossL⟩ := exists_optimalTree D (d - 1) (leftChildSamples D I a k)
  obtain ⟨T_R, hTR, hlossR⟩ := exists_optimalTree D (d - 1) (rightChildSamples D I a k)
  let T := AxisAlignedTree.joinSubtrees a (candidateThreshold D I a k) T_L T_R
  have hdepth : T.depth = d := by rw [AxisAlignedTree.joinSubtrees_depth, hTL]; omega
  calc optimalLoss D d I ≤ empiricalLoss D I T := optimalLoss_le_empiricalLoss D I hdepth
    _ = empiricalLoss D (leftChildSamples D I a k) T_L +
          empiricalLoss D (rightChildSamples D I a k) T_R :=
        empiricalLoss_joinSubtrees_candidateThreshold D I a k (hTL.trans hTR.symm)
    _ = splitOptimalLoss D d I a k := by rw [hlossL, hlossR, splitOptimalLoss_def]

/-- Existence of a globally optimal root split $(a, k)$ ($k \in \mathcal{K}^a$) when $d \ge 1$. -/
theorem exists_root_split_eq_optimalLoss {d : ℕ} (I : Finset (Fin n)) (hd : 1 ≤ d) :
    ∃ a : Fin p, ∃ k ∈ candidateIndices D I a, splitOptimalLoss D d I a k = optimalLoss D d I := by
  obtain ⟨T, hT, hloss⟩ := exists_optimalTree D d I
  let a := T.splitFeature 0; let θ := T.splitThreshold 0
  obtain ⟨k, hk_mem, hk_iff⟩ := exists_mem_candidateIndices_le_iff D I a θ
  have hdepth1 : nodeDepth 1 = 1 := depth_leftChild 0
  have hdepth2 : nodeDepth 2 = 1 := depth_rightChild 0
  have hd1 : nodeDepth 1 ≤ T.depth := by rw [hdepth1, hT]; exact hd
  have hd2 : nodeDepth 2 ≤ T.depth := by rw [hdepth2, hT]; exact hd
  have heqL : empiricalLoss D (leftChildSamples D I a k) T =
      empiricalLoss D (leftChildSamples D I a k) (T.subtreeAt 1) :=
    empiricalLoss_congr D _ fun i hi ↦ by
      rw [leftChildSamples_eq_filter, Finset.mem_filter] at hi
      exact (AxisAlignedTree.eval_subtreeAt_of_reachesNode hd1
        (AxisAlignedTree.reachesNode_leftChild_iff.mpr
          ⟨T.reachesNode_zero _, (hk_iff i hi.1).mpr hi.2⟩)).symm
  have heqR : empiricalLoss D (rightChildSamples D I a k) T =
      empiricalLoss D (rightChildSamples D I a k) (T.subtreeAt 2) :=
    empiricalLoss_congr D _ fun i hi ↦ by
      rw [rightChildSamples_eq_filter, Finset.mem_filter] at hi
      exact (AxisAlignedTree.eval_subtreeAt_of_reachesNode hd2
        (AxisAlignedTree.reachesNode_rightChild_iff.mpr ⟨T.reachesNode_zero _,
          lt_of_not_ge fun hle ↦ not_le_of_gt hi.2 ((hk_iff i hi.1).mp hle)⟩)).symm
  have hunion : empiricalLoss D I T = empiricalLoss D (leftChildSamples D I a k) T +
      empiricalLoss D (rightChildSamples D I a k) T := by
    rw [← empiricalLoss_union_disjoint D (disjoint_leftChildSamples_rightChildSamples D I a k),
      leftChildSamples_union_rightChildSamples]
  have hge : splitOptimalLoss D d I a k ≤ optimalLoss D d I := by
    rw [← hloss, hunion, heqL, heqR, splitOptimalLoss_def]
    exact Nat.add_le_add (optimalLoss_le_empiricalLoss D _ (by simp [hdepth1, hT]))
      (optimalLoss_le_empiricalLoss D _ (by simp [hdepth2, hT]))
  exact ⟨a, k, hk_mem, le_antisymm hge (optimalLoss_le_splitOptimalLoss D I a k hd)⟩

/-- Bellman root–subtree optimality equation: for $d \ge 1$, $V_d(\mathcal{I}) =
\min_{a \in [p]} V_d(\mathcal{I}, a)$. -/
theorem optimalLoss_eq_min_featureOptimalLoss {d : ℕ} (I : Finset (Fin n)) (hd : 1 ≤ d) :
    optimalLoss D d I =
      (Finset.univ.image (featureOptimalLoss D d I)).min' (Finset.univ_nonempty.image _) := by
  refine le_antisymm (Finset.le_min' _ _ _ fun v hv ↦ ?_) ?_
  · obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨k, _, hk⟩ := exists_mem_candidateIndices_eq_featureOptimalLoss D d I a
    rw [← hk]; exact optimalLoss_le_splitOptimalLoss D I a k hd
  · obtain ⟨a, k, hk_mem, hk_eq⟩ := exists_root_split_eq_optimalLoss D I hd
    calc (Finset.univ.image (featureOptimalLoss D d I)).min' (Finset.univ_nonempty.image _)
        ≤ featureOptimalLoss D d I a :=
          Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ a))
      _ ≤ splitOptimalLoss D d I a k := featureOptimalLoss_le_splitOptimalLoss D d I a hk_mem
      _ = optimalLoss D d I := hk_eq

/-- Bellman root–subtree optimality equation at depth $d + 1$ in joint $(a, k)$ form. -/
theorem optimalLoss_succ_eq_min_splitOptimalLoss (d : ℕ) (I : Finset (Fin n)) :
    optimalLoss D (d + 1) I = (Finset.univ.biUnion (fun a ↦
      (candidateIndices D I a).image (splitOptimalLoss D (d + 1) I a))).min'
      ⟨splitOptimalLoss D (d + 1) I 0 0, Finset.mem_biUnion.mpr
        ⟨0, Finset.mem_univ 0, Finset.mem_image_of_mem _ (zero_mem_candidateIndices D I 0)⟩⟩ := by
  refine le_antisymm (Finset.le_min' _ _ _ fun v hv ↦ ?_) ?_
  · obtain ⟨a, _, hv'⟩ := Finset.mem_biUnion.mp hv; obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hv'
    exact optimalLoss_le_splitOptimalLoss D I a k (Nat.succ_pos d)
  · obtain ⟨a, k, hk_mem, hk_eq⟩ := exists_root_split_eq_optimalLoss D I (Nat.succ_pos d)
    refine (Finset.min'_le _ _ ?_).trans hk_eq.le
    exact Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, Finset.mem_image_of_mem _ hk_mem⟩
end RootSubtreeDecomposition

end Papers.arxiv_2609_38194
