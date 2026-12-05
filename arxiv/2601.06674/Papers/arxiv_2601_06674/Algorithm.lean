module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christophe Gallesco, Caio Teodore Genovese
   Huss Oliveira, Daniel Yasumasa Takahashi, "Reduction and classification of higher-order
   Markov chains", arXiv:2601.06674 (v2), https://arxiv.org/abs/2601.06674, DOI:
   https://doi.org/10.1016/j.spl.2026.110787. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06674.BooleanMatrix
public import Papers.arxiv_2601_06674.Skeleton

/-!
# Context Trees and the Skeleton Determination Algorithm

This module formalizes full $|A|$-ary context trees, the leaf-to-tree suffix isomorphism, node
conditional transition probabilities $\hat{p}$ and binary transition vectors $t(\cdot)$, the
bottom-up skeleton determination algorithm with early stopping, its exact leaf-set and
skeleton-matrix correctness theorems, the selective sister-leaf pruning example, and the matrix
operation-count bounds from C. Gallesco, C. T. Genovese Huss Oliveira, and D. Y. Takahashi,
*Reduction and classification of higher-order Markov chains* (`arXiv:2601.06674v2`).

## Main declarations

* `Papers.arxiv_2601_06674.fullContextTree`, `Papers.arxiv_2601_06674.treeLeaves`,
  `Papers.arxiv_2601_06674.sisterLeavesAtDepth`, `Papers.arxiv_2601_06674.IsFullSuffixTree`,
  `Papers.arxiv_2601_06674.reconstructSuffixTree`,
  `Papers.arxiv_2601_06674.mem_iff_exists_treeLeaves_suffix`,
  `Papers.arxiv_2601_06674.reconstructSuffixTree_treeLeaves`,
  `Papers.arxiv_2601_06674.eq_iff_treeLeaves_eq_of_isFullSuffixTree`: full $|A|$-ary context
  trees of depth $m$, leaves, sister leaves, full $|A|$-ary suffix trees, and the canonical
  bijection between full $|A|$-ary suffix trees and their leaf sets via suffix closure.
* `Papers.arxiv_2601_06674.nodeTransitionVec`, `Papers.arxiv_2601_06674.nodeCondProb`,
  `Papers.arxiv_2601_06674.nodeCondProb_ofFn`,
  `Papers.arxiv_2601_06674.nodeCondProb_pos_iff_nodeTransitionVec_eq_one`,
  `Papers.arxiv_2601_06674.nodeCondProb_eq_one_of_forall_eq_one`,
  `Papers.arxiv_2601_06674.nodeCondProb_eq_zero_of_forall_eq_zero`,
  `Papers.arxiv_2601_06674.sampleTransitionVec`,
  `Papers.arxiv_2601_06674.sampleTransitionVec_eq_nodeTransitionVec`: binary node transition
  vectors $t(w) \in \mathbb{B}^A$, sample-path conditional transition probabilities $\hat{p}(w, a)$
  at time $n = m - 1$, indicator transition vectors $t_i = \mathbf{1}\{\hat{p}(w, a_i) > 0\}$, and
  identification with `nodeTransitionVec p w` under any full-support initial law.
* `Papers.arxiv_2601_06674.pruneDepthStep`,
  `Papers.arxiv_2601_06674.pruneDepthStep_one`,
  `Papers.arxiv_2601_06674.pruneDepthStep_sampleTransitionVec_eq`,
  `Papers.arxiv_2601_06674.skeletonAlgoLoop`,
  `Papers.arxiv_2601_06674.skeletonDeterminationTree`,
  `Papers.arxiv_2601_06674.isFullSuffixTree_skeletonDeterminationTree`,
  `Papers.arxiv_2601_06674.coe_treeLeaves_skeletonDeterminationTree_eq_skeleton`,
  `Papers.arxiv_2601_06674.mem_skeletonDeterminationTree_iff_exists_skeleton_suffix`,
  `Papers.arxiv_2601_06674.reconstructSuffixTree_skeletonDeterminationTree`,
  `Papers.arxiv_2601_06674.sup_length_treeLeaves_skeletonDeterminationTree`: the bottom-up
  sister-leaf pruning procedure with early stopping, equivalence with sample-path transition-vector
  pruning, and exact identification of its output tree with the suffix closure of $\mathcal{S}$,
  its leaf set with $\mathcal{S}$, and its leaf depth supremum with the skeleton order $K$.
* `Papers.arxiv_2601_06674.existsUnique_leaf_suffix_skeletonDeterminationTree`,
  `Papers.arxiv_2601_06674.skeletonMatrix_eq_sum_leaf_nodeTransitionVec`,
  `Papers.arxiv_2601_06674.skeletonMatrix_shiftAppend_eq_leaf_nodeTransitionVec`: unique
  leaf-suffix lookup for every $u \in A^K$ and exact recovery of the skeleton matrix $\mathbb{M}$
  from leaf transition vectors.
* `Papers.arxiv_2601_06674.pruningExampleKernel`,
  `Papers.arxiv_2601_06674.isOrderMarkovKernel_pruningExampleKernel`,
  `Papers.arxiv_2601_06674.pruneDepthStep_pruningExampleKernel_eq`,
  `Papers.arxiv_2601_06674.pruneDepthStep_pruningExampleKernel_spec`: explicit binary depth-$2$
  Markov kernel illustrating selective sister-leaf pruning.
* `Papers.arxiv_2601_06674.card_skeletonStateSpace`,
  `Papers.arxiv_2601_06674.naive_markov_classification_ops`,
  `Papers.arxiv_2601_06674.skeleton_tarjan_edges_le_reduced_card`,
  `Papers.arxiv_2601_06674.skeleton_naive_power_ops_le_reduced_card`,
  `Papers.arxiv_2601_06674.card_fullContextTree_lt_two_mul_pow`: cardinality and naive
  matrix-power / Tarjan edge operation bounds comparing $A^K$, $A^m$, and the context tree of
  depth $m$.

## Source correspondence

* `main.tex` (Section 3, lines 228–232, 242, 282):
  `Papers.arxiv_2601_06674.fullContextTree`, `Papers.arxiv_2601_06674.treeLeaves`,
  `Papers.arxiv_2601_06674.sisterLeavesAtDepth`, `Papers.arxiv_2601_06674.IsFullSuffixTree`,
  `Papers.arxiv_2601_06674.reconstructSuffixTree`,
  `Papers.arxiv_2601_06674.reconstructSuffixTree_treeLeaves`,
  `Papers.arxiv_2601_06674.eq_iff_treeLeaves_eq_of_isFullSuffixTree`.
* `main.tex` (Section 3, lines 235–244):
  `Papers.arxiv_2601_06674.nodeCondProb`, `Papers.arxiv_2601_06674.nodeTransitionVec`,
  `Papers.arxiv_2601_06674.nodeCondProb_ofFn`,
  `Papers.arxiv_2601_06674.nodeCondProb_pos_iff_nodeTransitionVec_eq_one`,
  `Papers.arxiv_2601_06674.nodeCondProb_eq_one_of_forall_eq_one`,
  `Papers.arxiv_2601_06674.nodeCondProb_eq_zero_of_forall_eq_zero`,
  `Papers.arxiv_2601_06674.sampleTransitionVec`,
  `Papers.arxiv_2601_06674.sampleTransitionVec_eq_nodeTransitionVec`.
* `main.tex` (Section 3, lines 248–282):
  `Papers.arxiv_2601_06674.pruneDepthStep`,
  `Papers.arxiv_2601_06674.pruneDepthStep_one`,
  `Papers.arxiv_2601_06674.pruneDepthStep_sampleTransitionVec_eq`,
  `Papers.arxiv_2601_06674.skeletonAlgoLoop`,
  `Papers.arxiv_2601_06674.skeletonDeterminationTree`,
  `Papers.arxiv_2601_06674.coe_treeLeaves_skeletonDeterminationTree_eq_skeleton`,
  `Papers.arxiv_2601_06674.reconstructSuffixTree_skeletonDeterminationTree`,
  `Papers.arxiv_2601_06674.existsUnique_leaf_suffix_skeletonDeterminationTree`,
  `Papers.arxiv_2601_06674.skeletonMatrix_eq_sum_leaf_nodeTransitionVec`.
* `main.tex` (, , lines 283–326):
  `Papers.arxiv_2601_06674.pruningExampleKernel`,
  `Papers.arxiv_2601_06674.pruneDepthStep_pruningExampleKernel_eq`,
  `Papers.arxiv_2601_06674.pruneDepthStep_pruningExampleKernel_spec`.
* `main.tex` (Section 5, lines 408–412):
  `Papers.arxiv_2601_06674.card_skeletonStateSpace`,
  `Papers.arxiv_2601_06674.naive_markov_classification_ops`,
  `Papers.arxiv_2601_06674.skeleton_tarjan_edges_le_reduced_card`,
  `Papers.arxiv_2601_06674.skeleton_naive_power_ops_le_reduced_card`,
  `Papers.arxiv_2601_06674.card_fullContextTree_lt_two_mul_pow`.
-/

public section

namespace Papers.arxiv_2601_06674

open MeasureTheory
open scoped ENNReal NNReal Matrix Papers.arxiv_2601_06674

private lemma boolSemifield_eq_iff_eq_one {x y : BoolSemifield} :
    x = y ↔ (x = 1 ↔ y = 1) := by
  rcases BoolSemifield.eq_zero_or_eq_one x with rfl | rfl <;>
    rcases BoolSemifield.eq_zero_or_eq_one y with rfl | rfl <;> simp

/-! ### Full $|A|$-ary Context Trees and the Leaf-Suffix Isomorphism -/

section ContextTree

/-- Full $|A|$-ary context tree of maximum depth `m` over a finite alphabet `A`, represented as the
finite set of all words `w : List A` of length at most `m` (with root `[]`). -/
def fullContextTree (A : Type*) [Fintype A] [DecidableEq A] (m : ℕ) : Finset (List A) :=
  (Finset.range (m + 1)).biUnion fun k ↦ Finset.univ.image (fun v : Fin k → A ↦ List.ofFn v)

theorem fullContextTree_def (A : Type*) [Fintype A] [DecidableEq A] (m : ℕ) :
    fullContextTree A m =
      (Finset.range (m + 1)).biUnion fun k ↦
        Finset.univ.image (fun v : Fin k → A ↦ List.ofFn v) := by
  unfold fullContextTree; rfl

@[simp]
theorem mem_fullContextTree_iff {A : Type*} [Fintype A] [DecidableEq A] {m : ℕ} {w : List A} :
    w ∈ fullContextTree A m ↔ w.length ≤ m := by
  rw [fullContextTree_def, Finset.mem_biUnion]
  constructor
  · rintro ⟨k, hk, hw⟩
    obtain ⟨v, -, rfl⟩ := Finset.mem_image.mp hw
    have hk' := Finset.mem_range.mp hk
    rw [List.length_ofFn]
    omega
  · intro hw
    exact ⟨w.length, Finset.mem_range.mpr (by omega),
      Finset.mem_image.mpr ⟨w.get, Finset.mem_univ _, List.ofFn_get w⟩⟩

/-- The empty context `[]` belongs to `fullContextTree A m` for every depth `m`. -/
theorem nil_mem_fullContextTree (A : Type*) [Fintype A] [DecidableEq A] (m : ℕ) :
    [] ∈ fullContextTree A m := by
  simp

/-- The cardinality of `fullContextTree A m` is $\sum_{k=0}^{m} |A|^k$. -/
theorem card_fullContextTree (A : Type*) [Fintype A] [DecidableEq A] (m : ℕ) :
    (fullContextTree A m).card = ∑ k ∈ Finset.range (m + 1), Fintype.card A ^ k := by
  rw [fullContextTree_def, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.card_image_of_injective _ List.ofFn_injective]
    simp
  · intro k₁ _ k₂ _ hne
    refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ hne ?_
    obtain ⟨v₁, -, rfl⟩ := Finset.mem_image.mp hw₁
    obtain ⟨v₂, -, heq⟩ := Finset.mem_image.mp hw₂
    simpa only [List.length_ofFn] using (congrArg List.length heq).symm

/-- Leaf set of a context tree `T : Finset (List A)`, consisting of all nodes `w ∈ T` that have no
child `a :: w` in `T`. -/
def treeLeaves (A : Type*) [Fintype A] [DecidableEq A] (T : Finset (List A)) : Finset (List A) :=
  T.filter fun w ↦ ∀ a : A, a :: w ∉ T

theorem treeLeaves_def (A : Type*) [Fintype A] [DecidableEq A] (T : Finset (List A)) :
    treeLeaves A T = T.filter fun w ↦ ∀ a : A, a :: w ∉ T := by
  unfold treeLeaves; rfl

@[simp]
theorem mem_treeLeaves_iff {A : Type*} [Fintype A] [DecidableEq A] {T : Finset (List A)}
    {w : List A} :
    w ∈ treeLeaves A T ↔ w ∈ T ∧ ∀ a : A, a :: w ∉ T :=
  Finset.mem_filter

/-- Every leaf of `T` belongs to `T`. -/
theorem treeLeaves_subset {A : Type*} [Fintype A] [DecidableEq A] (T : Finset (List A)) :
    treeLeaves A T ⊆ T :=
  Finset.filter_subset _ T

/-- A depth-`≥ 1` parent node `w : List A` has a full set of sister leaves `{a :: w | a : A}` at
depth `ℓ` in `T` if `1 ≤ w.length`, `(a :: w).length = ℓ`, and every child `a :: w` is a leaf of
`T`. -/
def sisterLeavesAtDepth (A : Type*) [Fintype A] [DecidableEq A] (T : Finset (List A)) (ℓ : ℕ)
    (w : List A) : Prop :=
  1 ≤ w.length ∧ w.length + 1 = ℓ ∧ ∀ a : A, a :: w ∈ treeLeaves A T

theorem sisterLeavesAtDepth_iff {A : Type*} [Fintype A] [DecidableEq A] {T : Finset (List A)}
    {ℓ : ℕ} {w : List A} :
    sisterLeavesAtDepth A T ℓ w ↔
      1 ≤ w.length ∧ w.length + 1 = ℓ ∧ ∀ a : A, a :: w ∈ treeLeaves A T :=
  Iff.rfl

/-- A finite set of words `T : Finset (List A)` is a full $|A|$-ary suffix tree of maximum depth
`m` if it contains the root `[]`, every node has length at most `m`, it is closed under taking
parent suffixes (`a :: w ∈ T → w ∈ T`), and every internal node has all `|A|` children. -/
def IsFullSuffixTree (A : Type*) (m : ℕ) (T : Finset (List A)) : Prop :=
  [] ∈ T ∧
    (∀ w ∈ T, w.length ≤ m) ∧
    (∀ a : A, ∀ w : List A, a :: w ∈ T → w ∈ T) ∧
    (∀ w ∈ T, (∃ a : A, a :: w ∈ T) → ∀ b : A, b :: w ∈ T)

theorem isFullSuffixTree_def (A : Type*) (m : ℕ) (T : Finset (List A)) :
    IsFullSuffixTree A m T ↔
      [] ∈ T ∧
        (∀ w ∈ T, w.length ≤ m) ∧
        (∀ a : A, ∀ w : List A, a :: w ∈ T → w ∈ T) ∧
        (∀ w ∈ T, (∃ a : A, a :: w ∈ T) → ∀ b : A, b :: w ∈ T) :=
  Iff.rfl

/-- `fullContextTree A m` is a full $|A|$-ary suffix tree of depth `m`. -/
theorem isFullSuffixTree_fullContextTree (A : Type*) [Fintype A] [DecidableEq A] (m : ℕ) :
    IsFullSuffixTree A m (fullContextTree A m) := by
  refine ⟨by simp, fun _ hw ↦ mem_fullContextTree_iff.mp hw, fun a w haw ↦ ?_,
    fun w _ ⟨a, haw⟩ b ↦ ?_⟩
  · rw [mem_fullContextTree_iff] at haw ⊢
    simp only [List.length_cons] at haw
    omega
  · rw [mem_fullContextTree_iff] at haw ⊢
    simpa only [List.length_cons] using haw

private lemma mem_of_isSuffix_of_suffixClosed {A : Type*} {T : Finset (List A)}
    (hsuf_closed : ∀ a : A, ∀ w : List A, a :: w ∈ T → w ∈ T) {w u : List A}
    (hu : u ∈ T) (hwu : w <:+ u) : w ∈ T := by
  obtain ⟨s, rfl⟩ := hwu
  induction s with
  | nil => simpa using hu
  | cons a s ih =>
    exact ih (hsuf_closed a (s ++ w) (by simpa only [List.cons_append] using hu))

private lemma exists_treeLeaves_suffix_aux {A : Type*} [Fintype A] [DecidableEq A] {m : ℕ}
    {T : Finset (List A)} (hlen : ∀ v ∈ T, v.length ≤ m) :
    ∀ (d : ℕ) {w : List A}, m - w.length ≤ d → w ∈ T → ∃ u ∈ treeLeaves A T, w <:+ u
  | 0, w, hd, hw => by
    refine ⟨w, mem_treeLeaves_iff.mpr ⟨hw, fun a haw ↦ ?_⟩, List.suffix_refl w⟩
    have h1 := hlen (a :: w) haw
    simp only [List.length_cons] at h1
    omega
  | d + 1, w, hd, hw => by
    by_cases hall : ∀ a : A, a :: w ∉ T
    · exact ⟨w, mem_treeLeaves_iff.mpr ⟨hw, hall⟩, List.suffix_refl w⟩
    · push Not at hall
      obtain ⟨a, haw⟩ := hall
      have haw_len := hlen (a :: w) haw
      simp only [List.length_cons] at haw_len
      obtain ⟨u, hu, hawu⟩ :=
        exists_treeLeaves_suffix_aux hlen d (w := a :: w) (by simp; omega) haw
      exact ⟨u, hu, (List.suffix_cons a w).trans hawu⟩

/-- In a full $|A|$-ary suffix tree `T`, a word `w` belongs to `T` if and only if `w` is a suffix
of some leaf of `T`. -/
theorem mem_iff_exists_treeLeaves_suffix {A : Type*} [Fintype A] [DecidableEq A] {m : ℕ}
    {T : Finset (List A)} (hT : IsFullSuffixTree A m T) {w : List A} :
    w ∈ T ↔ ∃ u ∈ treeLeaves A T, w <:+ u :=
  ⟨exists_treeLeaves_suffix_aux hT.2.1 (m - w.length) le_rfl,
    fun ⟨_, hu, hwu⟩ ↦ mem_of_isSuffix_of_suffixClosed hT.2.2.1 (mem_treeLeaves_iff.mp hu).1 hwu⟩

/-- Reconstruct a suffix tree inside `fullContextTree A m` from a candidate finite set `L` of
leaves by taking all suffixes of elements of `L` of length at most `m`. -/
def reconstructSuffixTree (A : Type*) [Fintype A] [DecidableEq A] (m : ℕ) (L : Finset (List A)) :
    Finset (List A) :=
  (fullContextTree A m).filter fun w ↦ ∃ u ∈ L, w <:+ u

theorem reconstructSuffixTree_def (A : Type*) [Fintype A] [DecidableEq A] (m : ℕ)
    (L : Finset (List A)) :
    reconstructSuffixTree A m L = (fullContextTree A m).filter fun w ↦ ∃ u ∈ L, w <:+ u := by
  unfold reconstructSuffixTree; rfl

@[simp]
theorem mem_reconstructSuffixTree_iff {A : Type*} [Fintype A] [DecidableEq A] {m : ℕ}
    {L : Finset (List A)} {w : List A} :
    w ∈ reconstructSuffixTree A m L ↔ w.length ≤ m ∧ ∃ u ∈ L, w <:+ u := by
  rw [reconstructSuffixTree_def, Finset.mem_filter, mem_fullContextTree_iff]

/-- Every full $|A|$-ary suffix tree of depth `m` is uniquely reconstructed from its leaf set via
`reconstructSuffixTree`. -/
@[simp]
theorem reconstructSuffixTree_treeLeaves {A : Type*} [Fintype A] [DecidableEq A] {m : ℕ}
    {T : Finset (List A)} (hT : IsFullSuffixTree A m T) :
    reconstructSuffixTree A m (treeLeaves A T) = T := by
  ext w
  rw [mem_reconstructSuffixTree_iff, ← mem_iff_exists_treeLeaves_suffix hT]
  exact ⟨fun h ↦ h.2, fun hw ↦ ⟨hT.2.1 w hw, hw⟩⟩

/-- Two full $|A|$-ary suffix trees of depth `m` are equal if and only if their leaf sets are
equal. -/
theorem eq_iff_treeLeaves_eq_of_isFullSuffixTree {A : Type*} [Fintype A] [DecidableEq A] {m : ℕ}
    {T₁ T₂ : Finset (List A)} (hT₁ : IsFullSuffixTree A m T₁) (hT₂ : IsFullSuffixTree A m T₂) :
    T₁ = T₂ ↔ treeLeaves A T₁ = treeLeaves A T₂ := by
  refine ⟨fun h ↦ h ▸ rfl, fun hL ↦ ?_⟩
  rw [← reconstructSuffixTree_treeLeaves hT₁, ← reconstructSuffixTree_treeLeaves hT₂, hL]

end ContextTree

/-! ### Node Conditional Probabilities $\hat{p}$ and Transition Vectors $t(\cdot)$ -/

section NodeTransition

/-- Binary transition vector $t(w) \in \mathbb{B}^A$ of a context node `w : List A` for an $m$-th
order kernel `p`, equal to `1` at `a` iff `w.length ≤ m` and `0 < p (z ++ w) a` for some prefix
`z : Fin (m - w.length) → A`. -/
noncomputable def nodeTransitionVec {A : Type*} {m : ℕ} (p : (Fin m → A) → A → ℝ)
    (w : List A) : A → BoolSemifield :=
  fun a ↦
    if hw : w.length ≤ m then
      @ite _ (∃ z : Fin (m - w.length) → A, 0 < p (joinListSuffix w hw z) a)
        (Classical.propDecidable _) 1 0
    else 0

theorem nodeTransitionVec_def {A : Type*} {m : ℕ} (p : (Fin m → A) → A → ℝ) (w : List A)
    (a : A) :
    nodeTransitionVec p w a =
      if hw : w.length ≤ m then
        @ite _ (∃ z : Fin (m - w.length) → A, 0 < p (joinListSuffix w hw z) a)
          (Classical.propDecidable _) 1 0
      else 0 := by
  unfold nodeTransitionVec; rfl

@[simp]
theorem nodeTransitionVec_eq_one_iff {A : Type*} {m : ℕ} {p : (Fin m → A) → A → ℝ} {w : List A}
    (hw : w.length ≤ m) {a : A} :
    nodeTransitionVec p w a = 1 ↔
      ∃ z : Fin (m - w.length) → A, 0 < p (joinListSuffix w hw z) a := by
  classical
  rw [nodeTransitionVec_def, dite_eq_left_of_eq_true (eq_true hw)]
  change (if ∃ z : Fin (m - w.length) → A, 0 < p (joinListSuffix w hw z) a then
      (1 : BoolSemifield) else 0) = 1 ↔ _
  split_ifs with h <;> simp [h]

/-- For an entrywise nonnegative kernel `p` and `w.length ≤ m`, `nodeTransitionVec p w a = 0` iff
`p (z ++ w) a = 0` for every prefix `z`. -/
theorem nodeTransitionVec_eq_zero_iff {A : Type*} {m : ℕ} {p : (Fin m → A) → A → ℝ}
    (hnonneg : ∀ x a, 0 ≤ p x a) {w : List A} (hw : w.length ≤ m) {a : A} :
    nodeTransitionVec p w a = 0 ↔
      ∀ z : Fin (m - w.length) → A, p (joinListSuffix w hw z) a = 0 := by
  rw [← BoolSemifield.ne_one_iff_eq_zero, ne_eq, nodeTransitionVec_eq_one_iff hw]
  push Not
  exact forall_congr' fun z ↦ ⟨fun h ↦ le_antisymm h (hnonneg _ a), fun h ↦ h.le⟩

private lemma joinListSuffix_ofFn_eq {A : Type*} {m : ℕ} (x : Fin m → A)
    (hw : (List.ofFn x).length ≤ m) (z : Fin (m - (List.ofFn x).length) → A) :
    joinListSuffix (List.ofFn x) hw z = x := by
  funext j
  rw [joinListSuffix_def, joinSuffix_def]
  dsimp only
  have hnot : ¬ j.1 < m - (List.ofFn x).length := by simp
  rw [dite_eq_right_of_eq_false (eq_false hnot)]
  simp

/-- At a full-length node `List.ofFn x`, `nodeTransitionVec p (List.ofFn x) a = 1` holds if and
only if `0 < p x a`. -/
theorem nodeTransitionVec_ofFn {A : Type*} {m : ℕ} (p : (Fin m → A) → A → ℝ)
    (x : Fin m → A) (a : A) :
    nodeTransitionVec p (List.ofFn x) a = 1 ↔ 0 < p x a := by
  have hw : (List.ofFn x).length ≤ m := by simp
  rw [nodeTransitionVec_eq_one_iff hw]
  refine ⟨fun ⟨z, hz⟩ ↦ by rwa [joinListSuffix_ofFn_eq x hw z] at hz, fun hpos ↦ ?_⟩
  let z₀ : Fin (m - (List.ofFn x).length) → A := fun i ↦ absurd i.2 (by simp)
  exact ⟨z₀, by rwa [joinListSuffix_ofFn_eq x hw z₀]⟩

private lemma joinListSuffix_injective {A : Type*} {m : ℕ} {w : List A} (hw : w.length ≤ m) :
    Function.Injective (joinListSuffix w hw) := by
  intro z₁ z₂ h
  simpa only [joinListSuffix_def, prefixWord_sub_joinSuffix] using
    congrArg (prefixWord (Nat.sub_le m w.length)) h

end NodeTransition

section MeasurableCoord

private lemma measurable_orderMarkovCoord' {A : Type*} [MeasurableSpace A] {m : ℕ} (hm : 1 ≤ m)
    (n : ℕ) : Measurable (orderMarkovCoord (A := A) hm n) := by
  have hEq : orderMarkovCoord (A := A) hm n =
      fun ω ↦ if hn : n < m then ω 0 ⟨n, hn⟩ else ω (n - (m - 1)) ⟨m - 1, by omega⟩ := by
    funext ω; exact orderMarkovCoord_def hm n ω
  rw [hEq]
  split_ifs with hn
  · exact (measurable_pi_apply (⟨n, hn⟩ : Fin m)).comp (measurable_pi_apply 0)
  · exact (measurable_pi_apply (⟨m - 1, by omega⟩ : Fin m)).comp
      (measurable_pi_apply (n - (m - 1)))

private lemma measurableSet_eval_zero_eq {A : Type*} [MeasurableSpace A]
    [MeasurableSingletonClass A] {m : ℕ} (x : Fin m → A) :
    MeasurableSet {ω : ℕ → (Fin m → A) | ω 0 = x} := by
  change MeasurableSet ((fun ω : ℕ → (Fin m → A) ↦ ω 0) ⁻¹' {x})
  exact measurable_pi_apply 0 (measurableSet_singleton x)

end MeasurableCoord

section NodeCondProb

variable {A : Type*} [Fintype A] [DecidableEq A] [MeasurableSpace A] [MeasurableSingletonClass A]
  {m : ℕ}

/-- Sample-path conditional transition probability $\hat{p}(w, a)$ at time $n = m - 1$ under the
canonical Markov-chain path law with initial distribution `ν`, conditioning on the trailing context
$(X_{m-|w|}, \dots, X_{m-1}) = w$ and observing $X_m = a$. -/
noncomputable def nodeCondProb (hm : 1 ≤ m) {p : (Fin m → A) → A → ℝ}
    (hp : IsOrderMarkovKernel p) (ν : Measure (Fin m → A)) (w : List A) (hw : w.length ≤ m)
    (a : A) : ℝ≥0∞ :=
  ProbabilityTheory.cond (TauCeti.Probability.markovChainLaw ν (reducedKernel p hp))
    {ω | ∀ j : Fin w.length,
      orderMarkovCoord hm (⟨m - w.length + j.1, by omega⟩ : Fin m).1 ω = w.get j}
    {ω | orderMarkovCoord hm m ω = a}

theorem nodeCondProb_def (hm : 1 ≤ m) {p : (Fin m → A) → A → ℝ}
    (hp : IsOrderMarkovKernel p) (ν : Measure (Fin m → A)) (w : List A) (hw : w.length ≤ m)
    (a : A) :
    nodeCondProb hm hp ν w hw a =
      ProbabilityTheory.cond (TauCeti.Probability.markovChainLaw ν (reducedKernel p hp))
        {ω | ∀ j : Fin w.length, orderMarkovCoord hm (m - w.length + j.1) ω = w.get j}
        {ω | orderMarkovCoord hm m ω = a} := by
  unfold nodeCondProb; rfl

private lemma markovChainLaw_eval_zero_singleton {p : (Fin m → A) → A → ℝ}
    (hp : IsOrderMarkovKernel p) (ν : Measure (Fin m → A)) (x : Fin m → A) :
    TauCeti.Probability.markovChainLaw ν (reducedKernel p hp) {ω | ω 0 = x} = ν {x} := by
  have hpre : {ω : ℕ → (Fin m → A) | ω 0 = x} =
      (fun ω : ℕ → (Fin m → A) ↦ ω 0) ⁻¹' ({x} : Set (Fin m → A)) := rfl
  rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton x),
    TauCeti.Probability.markovChainLaw_map_eval_zero]

private lemma markovChainLaw_eval_zero_inter_next (hm : 1 ≤ m) {p : (Fin m → A) → A → ℝ}
    (hp : IsOrderMarkovKernel p) (ν : Measure (Fin m → A)) [IsProbabilityMeasure ν]
    (x : Fin m → A) (a : A) :
    TauCeti.Probability.markovChainLaw ν (reducedKernel p hp)
        ({ω | ω 0 = x} ∩ {ω | orderMarkovCoord hm m ω = a}) =
      ν {x} * ENNReal.ofReal (p x a) := by
  set P := TauCeti.Probability.markovChainLaw ν (reducedKernel p hp)
  have hEx : {ω : ℕ → (Fin m → A) |
      ∀ j : Fin m, orderMarkovCoord hm (m - 1 - (m - 1) + j.1) ω = x j} = {ω | ω 0 = x} := by
    ext ω
    simp only [Nat.sub_self, zero_add, Set.mem_ofPred_eq, funext_iff]
    refine forall_congr' fun j ↦ ?_
    rw [orderMarkovCoord_def, dite_eq_left_of_eq_true (eq_true j.2)]
  by_cases hνx : ν {x} = 0
  · have hP0 : P {ω | ω 0 = x} = 0 := by
      rw [markovChainLaw_eval_zero_singleton hp ν x, hνx]
    rw [measure_mono_null Set.inter_subset_left hP0, hνx, zero_mul]
  · have hPEx : P {ω | ∀ j : Fin m, orderMarkovCoord hm (m - 1 - (m - 1) + j.1) ω = x j} ≠ 0 := by
      rwa [hEx, markovChainLaw_eval_zero_singleton hp ν x]
    have hcond := orderMarkovCoord_cond_eq hm hp ν (n := m - 1) le_rfl x a hPEx
    rw [hEx, show m - 1 + 1 = m by omega,
      ProbabilityTheory.cond_apply (measurableSet_eval_zero_eq x),
      markovChainLaw_eval_zero_singleton hp ν x] at hcond
    calc
      P ({ω | ω 0 = x} ∩ {ω | orderMarkovCoord hm m ω = a}) =
          ν {x} * ((ν {x})⁻¹ * P ({ω | ω 0 = x} ∩ {ω | orderMarkovCoord hm m ω = a})) := by
        rw [← mul_assoc, ENNReal.mul_inv_cancel hνx (measure_ne_top ν {x}), one_mul]
      _ = ν {x} * ENNReal.ofReal (p x a) := by rw [hcond]

/-- At a full-length word `List.ofFn x` whose state `x` has positive initial mass `ν {x} ≠ 0`, the
node conditional probability `nodeCondProb` recovers `ENNReal.ofReal (p x a)`. -/
theorem nodeCondProb_ofFn (hm : 1 ≤ m) {p : (Fin m → A) → A → ℝ}
    (hp : IsOrderMarkovKernel p) (ν : Measure (Fin m → A)) [IsProbabilityMeasure ν]
    (x : Fin m → A) (hw : (List.ofFn x).length ≤ m) (a : A) (hνx : ν {x} ≠ 0) :
    nodeCondProb hm hp ν (List.ofFn x) hw a = ENNReal.ofReal (p x a) := by
  have hEw : {ω : ℕ → (Fin m → A) |
      ∀ j : Fin (List.ofFn x).length,
        orderMarkovCoord hm (m - (List.ofFn x).length + j.1) ω = (List.ofFn x).get j} =
      {ω | ω 0 = x} := by
    ext ω
    simp only [List.length_ofFn, Nat.sub_self, zero_add, Set.mem_ofPred_eq, funext_iff]
    constructor
    · intro h j
      have hj := h ⟨j.1, by simp [j.2]⟩
      rw [orderMarkovCoord_def, dite_eq_left_of_eq_true (eq_true j.2)] at hj
      simpa using hj
    · intro h j
      have hjlt : j.1 < m := by simpa using j.2
      rw [orderMarkovCoord_def, dite_eq_left_of_eq_true (eq_true hjlt)]
      simpa using h ⟨j.1, hjlt⟩
  rw [nodeCondProb_def, hEw, ProbabilityTheory.cond_apply (measurableSet_eval_zero_eq x),
    markovChainLaw_eval_zero_singleton hp ν x, markovChainLaw_eval_zero_inter_next hm hp ν x a,
    ← mul_assoc, ENNReal.inv_mul_cancel hνx (measure_ne_top ν {x}), one_mul]

private lemma markovChainLaw_eval_zero_inter_next_any (hm : 1 ≤ m) {p : (Fin m → A) → A → ℝ}
    (hp : IsOrderMarkovKernel p) (ν : Measure (Fin m → A)) (x : Fin m → A) (a : A) :
    TauCeti.Probability.markovChainLaw ν (reducedKernel p hp)
        ({ω | ω 0 = x} ∩ {ω | orderMarkovCoord hm m ω = a}) =
      ν {x} * ENNReal.ofReal (p x a) := by
  have hmeas : MeasurableSet ({ω : ℕ → (Fin m → A) | ω 0 = x} ∩
      {ω | orderMarkovCoord hm m ω = a}) :=
    (measurableSet_eval_zero_eq x).inter
      ((measurable_orderMarkovCoord' hm m) (measurableSet_singleton a))
  rw [Measure.markovChainLaw_eq_comp,
    Measure.bind_apply hmeas (ProbabilityTheory.Kernel.aemeasurable _)]
  have hfn : (fun y : Fin m → A ↦ (reducedKernel p hp).markovChainKernel y
      ({ω : ℕ → (Fin m → A) | ω 0 = x} ∩ {ω | orderMarkovCoord hm m ω = a})) =
      Set.indicator ({x} : Set (Fin m → A)) (fun _ ↦ ENNReal.ofReal (p x a)) := by
    funext y
    rw [ProbabilityTheory.Kernel.markovChainKernel_apply]
    by_cases hyx : y = x
    · subst hyx
      rw [markovChainLaw_eval_zero_inter_next hm hp (Measure.dirac y) y a,
        Measure.dirac_apply' y (measurableSet_singleton y)]
      simp
    · have h0 : TauCeti.Probability.markovChainLaw (Measure.dirac y) (reducedKernel p hp)
          {ω | ω 0 = x} = 0 := by
        rw [markovChainLaw_eval_zero_singleton hp (Measure.dirac y) x,
          Measure.dirac_apply' y (measurableSet_singleton x)]
        simp [Ne.symm hyx]
      rw [measure_mono_null Set.inter_subset_left h0]
      simp [hyx]
  rw [hfn, lintegral_indicator (measurableSet_singleton x), lintegral_singleton, mul_comm]

private lemma nodeCondEvent_measures (hm : 1 ≤ m) {p : (Fin m → A) → A → ℝ}
    (hp : IsOrderMarkovKernel p) (ν : Measure (Fin m → A)) (w : List A) (hw : w.length ≤ m)
    (a : A) :
    let P := TauCeti.Probability.markovChainLaw ν (reducedKernel p hp)
    let Ew : Set (ℕ → (Fin m → A)) :=
      {ω | ∀ j : Fin w.length, orderMarkovCoord hm (m - w.length + j.1) ω = w.get j}
    let F : Set (ℕ → (Fin m → A)) := {ω | orderMarkovCoord hm m ω = a}
    MeasurableSet Ew ∧
      P Ew = ∑ z : Fin (m - w.length) → A, ν {joinListSuffix w hw z} ∧
      P (Ew ∩ F) = ∑ z : Fin (m - w.length) → A,
        ν {joinListSuffix w hw z} * ENNReal.ofReal (p (joinListSuffix w hw z) a) := by
  set P := TauCeti.Probability.markovChainLaw ν (reducedKernel p hp)
  set Ew : Set (ℕ → (Fin m → A)) :=
    {ω | ∀ j : Fin w.length, orderMarkovCoord hm (m - w.length + j.1) ω = w.get j}
  set F : Set (ℕ → (Fin m → A)) := {ω | orderMarkovCoord hm m ω = a}
  let S : Finset (Fin m → A) := Finset.univ.image (joinListSuffix w hw)
  have hEw_eq : Ew = ⋃ x ∈ S, {ω : ℕ → (Fin m → A) | ω 0 = x} := by
    ext ω
    simp only [Ew, S, Set.mem_iUnion, Finset.mem_image, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq]
    constructor
    · intro hω
      refine ⟨ω 0, ⟨prefixWord (Nat.sub_le m w.length) (ω 0), ?_⟩, rfl⟩
      have hsuf : suffixWord hw (ω 0) = w.get := by
        funext j
        have hjlt : m - w.length + j.1 < m := by omega
        have hj := hω j
        rw [orderMarkovCoord_def, dite_eq_left_of_eq_true (eq_true hjlt)] at hj
        simpa only [suffixWord_apply] using hj
      rw [joinListSuffix_def, ← hsuf, joinSuffix_prefixWord_suffixWord]
    · rintro ⟨_, ⟨z, rfl⟩, hω0⟩ j
      have hjlt : m - w.length + j.1 < m := by omega
      rw [orderMarkovCoord_def, dite_eq_left_of_eq_true (eq_true hjlt), hω0]
      simpa only [joinListSuffix_def, suffixWord_apply] using
        congrFun (suffixWord_joinSuffix hw z w.get) j
  have hdisj0 : (S : Set (Fin m → A)).PairwiseDisjoint
      (fun x ↦ ({ω : ℕ → (Fin m → A) | ω 0 = x} : Set (ℕ → (Fin m → A)))) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.symm.trans h₂)
  have hdisjF : (S : Set (Fin m → A)).PairwiseDisjoint
      (fun x ↦ ({ω : ℕ → (Fin m → A) | ω 0 = x} ∩ F : Set (ℕ → (Fin m → A)))) :=
    fun _ _ _ _ hne ↦ Set.disjoint_left.mpr fun _ h₁ h₂ ↦ hne (h₁.1.symm.trans h₂.1)
  have hmeasF : MeasurableSet F :=
    (measurable_orderMarkovCoord' hm m) (measurableSet_singleton a)
  have hmeasEw : MeasurableSet Ew := by
    rw [hEw_eq]
    exact S.measurableSet_biUnion fun x _ ↦ measurableSet_eval_zero_eq x
  have hPEw : P Ew = ∑ z : Fin (m - w.length) → A, ν {joinListSuffix w hw z} := by
    rw [hEw_eq, measure_biUnion_finset hdisj0 (fun x _ ↦ measurableSet_eval_zero_eq x),
      Finset.sum_image (fun _ _ _ _ h ↦ joinListSuffix_injective hw h)]
    exact Finset.sum_congr rfl fun z _ ↦ markovChainLaw_eval_zero_singleton hp ν _
  have hPEwF : P (Ew ∩ F) = ∑ z : Fin (m - w.length) → A,
      ν {joinListSuffix w hw z} * ENNReal.ofReal (p (joinListSuffix w hw z) a) := by
    have hinter : Ew ∩ F = ⋃ x ∈ S, ({ω : ℕ → (Fin m → A) | ω 0 = x} ∩ F) := by
      rw [hEw_eq, Set.iUnion₂_inter]
    rw [hinter, measure_biUnion_finset hdisjF
        (fun x _ ↦ (measurableSet_eval_zero_eq x).inter hmeasF),
      Finset.sum_image (fun _ _ _ _ h ↦ joinListSuffix_injective hw h)]
    exact Finset.sum_congr rfl fun z _ ↦ markovChainLaw_eval_zero_inter_next_any hm hp ν _ a
  exact ⟨hmeasEw, hPEw, hPEwF⟩

/-- Under any initial probability distribution `ν` with full support on $A^m$, the node conditional
probability `nodeCondProb hm hp ν w hw a` is strictly positive if and only if the binary node
transition vector satisfies `nodeTransitionVec p w a = 1`. -/
theorem nodeCondProb_pos_iff_nodeTransitionVec_eq_one (hm : 1 ≤ m) {p : (Fin m → A) → A → ℝ}
    (hp : IsOrderMarkovKernel p) (ν : Measure (Fin m → A)) [IsProbabilityMeasure ν]
    (hν : ∀ x : Fin m → A, ν {x} ≠ 0) {w : List A} (hw : w.length ≤ m) (a : A) :
    0 < nodeCondProb hm hp ν w hw a ↔ nodeTransitionVec p w a = 1 := by
  set P := TauCeti.Probability.markovChainLaw ν (reducedKernel p hp)
  set Ew : Set (ℕ → (Fin m → A)) :=
    {ω | ∀ j : Fin w.length, orderMarkovCoord hm (m - w.length + j.1) ω = w.get j}
  obtain ⟨hmeasEw, _, hPEwF⟩ := nodeCondEvent_measures hm hp ν w hw a
  have hinv_pos : 0 < (P Ew)⁻¹ :=
    pos_iff_ne_zero.mpr (ENNReal.inv_ne_zero.mpr (measure_ne_top P Ew))
  rw [nodeCondProb_def, ProbabilityTheory.cond_apply hmeasEw, ENNReal.mul_pos_iff,
    and_iff_right hinv_pos, pos_iff_ne_zero, hPEwF, ne_eq, Finset.sum_eq_zero_iff]
  push Not
  simp only [Finset.mem_univ, true_and, ← pos_iff_ne_zero, ENNReal.mul_pos_iff,
    ENNReal.ofReal_pos, nodeTransitionVec_eq_one_iff hw]
  exact exists_congr fun z ↦ and_iff_right (pos_iff_ne_zero.mpr (hν _))

/-- Under any full-support initial distribution `ν` on $A^m$ over a nonempty alphabet `A`, if
`p (joinListSuffix w hw z) a = 1` for all prefixes `z`, then `nodeCondProb hm hp ν w hw a = 1`. -/
theorem nodeCondProb_eq_one_of_forall_eq_one [Nonempty A] (hm : 1 ≤ m)
    {p : (Fin m → A) → A → ℝ} (hp : IsOrderMarkovKernel p) (ν : Measure (Fin m → A))
    [IsProbabilityMeasure ν] (hν : ∀ x : Fin m → A, ν {x} ≠ 0) {w : List A}
    (hw : w.length ≤ m) (a : A)
    (h1 : ∀ z : Fin (m - w.length) → A, p (joinListSuffix w hw z) a = 1) :
    nodeCondProb hm hp ν w hw a = 1 := by
  set P := TauCeti.Probability.markovChainLaw ν (reducedKernel p hp)
  set Ew : Set (ℕ → (Fin m → A)) :=
    {ω | ∀ j : Fin w.length, orderMarkovCoord hm (m - w.length + j.1) ω = w.get j}
  set F : Set (ℕ → (Fin m → A)) := {ω | orderMarkovCoord hm m ω = a}
  obtain ⟨hmeasEw, hPEw, hPEwF⟩ := nodeCondEvent_measures hm hp ν w hw a
  have hPEwF_eq : P (Ew ∩ F) = P Ew := by
    rw [hPEwF, hPEw]
    exact Finset.sum_congr rfl fun z _ ↦ by rw [h1 z, ENNReal.ofReal_one, mul_one]
  have hPEw_ne_zero : P Ew ≠ 0 := by
    rw [hPEw]
    let z₀ : Fin (m - w.length) → A := fun _ ↦ Classical.arbitrary A
    exact ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr (hν (joinListSuffix w hw z₀)))
      (Finset.single_le_sum (f := fun z ↦ ν {joinListSuffix w hw z})
        (fun _ _ ↦ zero_le) (Finset.mem_univ z₀)))
  rw [nodeCondProb_def, ProbabilityTheory.cond_apply hmeasEw, hPEwF_eq,
    ENNReal.inv_mul_cancel hPEw_ne_zero (measure_ne_top P Ew)]

/-- If `p (joinListSuffix w hw z) a = 0` for all prefixes `z`, then
`nodeCondProb hm hp ν w hw a = 0`. -/
theorem nodeCondProb_eq_zero_of_forall_eq_zero (hm : 1 ≤ m) {p : (Fin m → A) → A → ℝ}
    (hp : IsOrderMarkovKernel p) (ν : Measure (Fin m → A)) {w : List A} (hw : w.length ≤ m)
    (a : A) (h0 : ∀ z : Fin (m - w.length) → A, p (joinListSuffix w hw z) a = 0) :
    nodeCondProb hm hp ν w hw a = 0 := by
  obtain ⟨hmeasEw, _, hPEwF⟩ := nodeCondEvent_measures hm hp ν w hw a
  have hPEwF_zero : TauCeti.Probability.markovChainLaw ν (reducedKernel p hp)
      ({ω | ∀ j : Fin w.length, orderMarkovCoord hm (m - w.length + j.1) ω = w.get j} ∩
        {ω | orderMarkovCoord hm m ω = a}) = 0 := by
    rw [hPEwF]
    exact Finset.sum_eq_zero fun z _ ↦ by rw [h0 z, ENNReal.ofReal_zero, mul_zero]
  rw [nodeCondProb_def, ProbabilityTheory.cond_apply hmeasEw, hPEwF_zero, mul_zero]

/-- Sample-path binary transition vector $t(\chi_j) \in \mathbb{B}^A$ defined directly from the node
conditional transition probabilities $\hat{p}(\chi_j, a_i)$ via
$t_i = \mathbf{1}\{\hat{p}(\chi_j, a_i) > 0\}$. -/
noncomputable def sampleTransitionVec (hm : 1 ≤ m) {p : (Fin m → A) → A → ℝ}
    (hp : IsOrderMarkovKernel p) (ν : Measure (Fin m → A)) (w : List A) (hw : w.length ≤ m) :
    A → BoolSemifield :=
  fun a ↦ @ite _ (0 < nodeCondProb hm hp ν w hw a) (Classical.propDecidable _) 1 0

theorem sampleTransitionVec_def (hm : 1 ≤ m) {p : (Fin m → A) → A → ℝ}
    (hp : IsOrderMarkovKernel p) (ν : Measure (Fin m → A)) (w : List A) (hw : w.length ≤ m)
    (a : A) :
    sampleTransitionVec hm hp ν w hw a =
      @ite _ (0 < nodeCondProb hm hp ν w hw a) (Classical.propDecidable _) 1 0 := by
  unfold sampleTransitionVec; rfl

@[simp]
theorem sampleTransitionVec_eq_one_iff (hm : 1 ≤ m) {p : (Fin m → A) → A → ℝ}
    (hp : IsOrderMarkovKernel p) (ν : Measure (Fin m → A)) {w : List A} (hw : w.length ≤ m)
    {a : A} :
    sampleTransitionVec hm hp ν w hw a = 1 ↔ 0 < nodeCondProb hm hp ν w hw a := by
  rw [sampleTransitionVec_def]
  split_ifs with h <;> simp [h]

/-- Under any initial probability distribution `ν` with full support on $A^m$, the sample-path
transition vector `sampleTransitionVec hm hp ν w hw` coincides with `nodeTransitionVec p w`. -/
theorem sampleTransitionVec_eq_nodeTransitionVec (hm : 1 ≤ m) {p : (Fin m → A) → A → ℝ}
    (hp : IsOrderMarkovKernel p) (ν : Measure (Fin m → A)) [IsProbabilityMeasure ν]
    (hν : ∀ x : Fin m → A, ν {x} ≠ 0) {w : List A} (hw : w.length ≤ m) :
    sampleTransitionVec hm hp ν w hw = nodeTransitionVec p w := by
  funext a
  rw [boolSemifield_eq_iff_eq_one, sampleTransitionVec_eq_one_iff,
    nodeCondProb_pos_iff_nodeTransitionVec_eq_one hm hp ν hν hw a]

end NodeCondProb

/-! ### Skeleton Determination Algorithm and Exact Correctness -/

section ListDeterminationHelpers

variable {A : Type*} {m : ℕ}

private def IsListDetermined (p : (Fin m → A) → A → ℝ) (w : List A) (a : A) : Prop :=
  ∃ hw : w.length ≤ m,
    (∀ y : Fin (m - w.length) → A, p (joinListSuffix w hw y) a = 0) ∨
      (∀ y : Fin (m - w.length) → A, 0 < p (joinListSuffix w hw y) a)

private def snocPrefix {w : List A} (c : A) (z : Fin (m - (c :: w).length) → A) :
    Fin (m - w.length) → A :=
  fun i ↦ if hi : i.1 < m - (c :: w).length then z ⟨i.1, hi⟩ else c

private lemma joinListSuffix_snocPrefix {w : List A} {c : A} (hcw : (c :: w).length ≤ m)
    (z : Fin (m - (c :: w).length) → A) :
    joinListSuffix w (by simp at hcw; omega) (snocPrefix c z) =
      joinListSuffix (c :: w) hcw z := by
  have hcw' : w.length + 1 ≤ m := by simpa only [List.length_cons] using hcw
  funext j
  rw [joinListSuffix_def, joinListSuffix_def, joinSuffix_def, joinSuffix_def]
  simp only [snocPrefix, List.length_cons]
  by_cases hj1 : j.1 < m - (w.length + 1)
  · have hj2 : j.1 < m - w.length := by omega
    rw [dite_eq_left_of_eq_true (eq_true hj2), dite_eq_left_of_eq_true (eq_true hj1),
      dite_eq_left_of_eq_true (eq_true hj1)]
  · by_cases hj2 : j.1 < m - w.length
    · have hjeq : j.1 - (m - (w.length + 1)) = 0 := by omega
      rw [dite_eq_left_of_eq_true (eq_true hj2), dite_eq_right_of_eq_false (eq_false hj1),
        dite_eq_right_of_eq_false (eq_false hj1)]
      simp [hjeq]
    · rw [dite_eq_right_of_eq_false (eq_false hj2), dite_eq_right_of_eq_false (eq_false hj1)]
      have hidx : j.1 - (m - (w.length + 1)) = (j.1 - (m - w.length)) + 1 := by omega
      simp [hidx]

private lemma exists_joinListSuffix_cons_eq {w : List A} (hw1 : w.length + 1 ≤ m)
    (y : Fin (m - w.length) → A) :
    ∃ (c : A) (hcw : (c :: w).length ≤ m) (z : Fin (m - (c :: w).length) → A),
      joinListSuffix w (by omega) y = joinListSuffix (c :: w) hcw z := by
  let c : A := y ⟨m - w.length - 1, by omega⟩
  have hcw : (c :: w).length ≤ m := by simp; omega
  let z : Fin (m - (c :: w).length) → A :=
    fun i ↦ y ⟨i.1, by have hi := i.2; simp only [List.length_cons] at hi; omega⟩
  refine ⟨c, hcw, z, ?_⟩
  rw [← joinListSuffix_snocPrefix hcw z]
  congr 1
  funext i
  simp only [snocPrefix, List.length_cons]
  split_ifs with hi
  · rfl
  · exact congrArg y (Fin.ext (by dsimp; omega))

private lemma isListDetermined_cons {p : (Fin m → A) → A → ℝ} {w : List A} {c a : A}
    (hcw : (c :: w).length ≤ m) (h : IsListDetermined p w a) :
    IsListDetermined p (c :: w) a := by
  obtain ⟨hw, hzero | hpos⟩ := h
  · exact ⟨hcw, Or.inl fun z ↦ by rw [← joinListSuffix_snocPrefix hcw z]; exact hzero _⟩
  · exact ⟨hcw, Or.inr fun z ↦ by rw [← joinListSuffix_snocPrefix hcw z]; exact hpos _⟩

private lemma isListDetermined_of_length_eq {p : (Fin m → A) → A → ℝ}
    (hnonneg : ∀ x a, 0 ≤ p x a) {w : List A} (hw : w.length = m) (a : A) :
    IsListDetermined p w a := by
  have hle : w.length ≤ m := hw.le
  let z₀ : Fin (m - w.length) → A := fun i ↦ absurd i.2 (by omega)
  have hsub : Subsingleton (Fin (m - w.length) → A) :=
    ⟨fun f g ↦ funext fun i ↦ absurd i.2 (by omega)⟩
  rcases eq_or_lt_of_le (hnonneg (joinListSuffix w hle z₀) a) with h0 | hpos
  · exact ⟨hle, Or.inl fun y ↦ by rw [Subsingleton.elim y z₀]; exact h0.symm⟩
  · exact ⟨hle, Or.inr fun y ↦ by rw [Subsingleton.elim y z₀]; exact hpos⟩

private lemma suffixWord_eq_get_of_isSuffix_ofFn {k : ℕ} {u : Fin k → A} {w : List A}
    (hsuf : w <:+ List.ofFn u) :
    ∃ hwk : w.length ≤ k, suffixWord hwk u = w.get := by
  have hwk : w.length ≤ k := by simpa only [List.length_ofFn] using hsuf.length_le
  refine ⟨hwk, funext fun j ↦ ?_⟩
  obtain ⟨s, hs⟩ := hsuf
  have hslen : s.length = k - w.length := by
    have hlen := congrArg List.length hs
    simp only [List.length_append, List.length_ofFn] at hlen
    omega
  have hlt1 : k - w.length + j.1 < (List.ofFn u).length := by simp; omega
  have hlt2 : k - w.length + j.1 < (s ++ w).length := by rw [hs]; exact hlt1
  have hget : (List.ofFn u)[k - w.length + j.1]'hlt1 = (s ++ w)[k - w.length + j.1]'hlt2 := by
    simp only [hs]
  simp only [List.getElem_ofFn, suffixWord_apply] at hget ⊢
  rw [hget, List.getElem_append_right (by omega)]
  simp [hslen]

private lemma isListDetermined_iff_isSuffixDetermined {p : (Fin m → A) → A → ℝ} {x : Fin m → A}
    {w : List A} (hsuf : w <:+ List.ofFn x) {a : A} :
    IsListDetermined p w a ↔ IsSuffixDetermined p x a w.length := by
  obtain ⟨hw, hget⟩ := suffixWord_eq_get_of_isSuffix_ofFn hsuf
  rw [isSuffixDetermined_def]
  exact ⟨fun ⟨_, h⟩ ↦ ⟨hw, by simpa only [joinListSuffix_def, ← hget] using h⟩,
    fun ⟨_, h⟩ ↦ ⟨hw, by simpa only [joinListSuffix_def, hget] using h⟩⟩

private lemma isSuffix_wordSuffixList_of_le {i j : ℕ} (hij : i ≤ j) (hjm : j ≤ m)
    (x : Fin m → A) :
    wordSuffixList i x <:+ wordSuffixList j x := by
  rw [wordSuffixList_def, wordSuffixList_def, show m - i = (m - j) + (j - i) by omega,
    ← List.drop_drop]
  exact List.drop_suffix _ _

end ListDeterminationHelpers

section SkeletonSuffixHelpers

variable {A : Type*} [Fintype A] {m : ℕ}

private lemma exists_skeleton_suffix_cons_iff [Nonempty A] (hm : 1 ≤ m) {p : (Fin m → A) → A → ℝ}
    (hnonneg : ∀ x a, 0 ≤ p x a) {b : A} {w : List A} (hw1 : 1 ≤ w.length)
    (hbw : (b :: w).length ≤ m) :
    (∃ v ∈ skeleton p, (b :: w) <:+ v) ↔ ¬ ∀ a : A, IsListDetermined p w a := by
  have hw : w.length ≤ m := by simp at hbw; omega
  have hw_sub : (w.length - 1) + 1 ≤ m := by omega
  constructor
  · rintro ⟨v, hv, hbw_suf⟩ hall
    obtain ⟨x, rfl⟩ := (mem_skeleton_iff hm).mp hv
    have hτ : 1 + maxContextOrder p x ≤ m := by
      have := maxContextOrder_add_one_le_order hm p x; omega
    have hv_suf : wordSuffixList (1 + maxContextOrder p x) x <:+ List.ofFn x := by
      rw [wordSuffixList_def]; exact List.drop_suffix _ _
    have hw_suf_x : w <:+ List.ofFn x := ((List.suffix_cons b w).trans hbw_suf).trans hv_suf
    have hle : maxContextOrder p x ≤ w.length - 1 :=
      (maxContextOrder_le_iff hm (hnonneg x) hw_sub).mpr fun a ↦ by
        rw [show (w.length - 1) + 1 = w.length by omega]
        exact (isListDetermined_iff_isSuffixDetermined hw_suf_x).mp (hall a)
    have hlen := hbw_suf.length_le
    rw [wordSuffixList_length hτ, List.length_cons] at hlen
    omega
  · intro hnot
    let z₀ : Fin (m - (b :: w).length) → A := fun _ ↦ Classical.arbitrary A
    let x : Fin m → A := joinListSuffix (b :: w) hbw z₀
    have hbw_eq : wordSuffixList (b :: w).length x = b :: w :=
      wordSuffixList_joinListSuffix (b :: w) hbw z₀
    have hbw_suf_x : (b :: w) <:+ List.ofFn x := by
      rw [← hbw_eq, wordSuffixList_def]; exact List.drop_suffix _ _
    have hw_suf_x : w <:+ List.ofFn x := (List.suffix_cons b w).trans hbw_suf_x
    have hgt : w.length - 1 < maxContextOrder p x := by
      by_contra! hle
      exact hnot fun a ↦ (isListDetermined_iff_isSuffixDetermined hw_suf_x).mpr (by
        rw [show w.length = (w.length - 1) + 1 by omega]
        exact (maxContextOrder_le_iff hm (hnonneg x) hw_sub).mp hle a)
    have hτ : 1 + maxContextOrder p x ≤ m := by
      have := maxContextOrder_add_one_le_order hm p x; omega
    refine ⟨wordSuffixList (1 + maxContextOrder p x) x, (mem_skeleton_iff hm).mpr ⟨x, rfl⟩, ?_⟩
    rw [← hbw_eq]
    exact isSuffix_wordSuffixList_of_le (by simp; omega) hτ x

private lemma eq_of_mem_skeleton_of_isSuffix (hm : 1 ≤ m) {p : (Fin m → A) → A → ℝ}
    (hnonneg : ∀ x a, 0 ≤ p x a) {u v : List A} (hu : u ∈ skeleton p) (hv : v ∈ skeleton p)
    (huv : u <:+ v) : u = v := by
  obtain ⟨x, rfl⟩ := (mem_skeleton_iff hm).mp hu
  obtain ⟨y, rfl⟩ := (mem_skeleton_iff hm).mp hv
  have hτx : 1 + maxContextOrder p x ≤ m := by
    have := maxContextOrder_add_one_le_order hm p x; omega
  have hτy : 1 + maxContextOrder p y ≤ m := by
    have := maxContextOrder_add_one_le_order hm p y; omega
  have hu_suf_x : wordSuffixList (1 + maxContextOrder p x) x <:+ List.ofFn x := by
    rw [wordSuffixList_def]; exact List.drop_suffix _ _
  have hv_suf_y : wordSuffixList (1 + maxContextOrder p y) y <:+ List.ofFn y := by
    rw [wordSuffixList_def]; exact List.drop_suffix _ _
  have hu_suf_y : wordSuffixList (1 + maxContextOrder p x) x <:+ List.ofFn y := huv.trans hv_suf_y
  have hdet_y : ∀ a : A,
      IsSuffixDetermined p y a (wordSuffixList (1 + maxContextOrder p x) x).length :=
    fun a ↦ (isListDetermined_iff_isSuffixDetermined hu_suf_y).mp
      ((isListDetermined_iff_isSuffixDetermined hu_suf_x).mpr
        (by
          rw [wordSuffixList_length hτx, add_comm]
          exact isSuffixDetermined_maxContextOrder_add_one hm (hnonneg x) a))
  rw [wordSuffixList_length hτx, add_comm] at hdet_y
  have hle_yx : maxContextOrder p y ≤ maxContextOrder p x :=
    (maxContextOrder_le_iff hm (hnonneg y) (maxContextOrder_add_one_le_order hm p x)).mpr hdet_y
  obtain ⟨s, hs⟩ := huv
  have hs_nil : s = [] := by
    apply List.eq_nil_of_length_eq_zero
    have h := congrArg List.length hs
    rw [List.length_append, wordSuffixList_length hτx, wordSuffixList_length hτy] at h
    omega
  simpa only [hs_nil, List.nil_append] using hs

end SkeletonSuffixHelpers

section Algorithm

variable {A : Type*} [Fintype A] [DecidableEq A] {m : ℕ}

/-- Single depth-`ℓ` pruning step of the skeleton determination algorithm: removes every set of
sister leaves `{b :: w | b : A}` at depth `ℓ` whose transition vectors `nodeTransitionVec p` all
coincide. -/
noncomputable def pruneDepthStep (p : (Fin m → A) → A → ℝ) (ℓ : ℕ) (T : Finset (List A)) :
    Finset (List A) :=
  @Finset.filter (List A)
    (fun u ↦ ¬ ∃ (b : A) (w : List A),
      u = b :: w ∧ sisterLeavesAtDepth A T ℓ w ∧
        ∀ c₁ c₂ : A, nodeTransitionVec p (c₁ :: w) = nodeTransitionVec p (c₂ :: w))
    (Classical.decPred _) T

theorem pruneDepthStep_def (p : (Fin m → A) → A → ℝ) (ℓ : ℕ) (T : Finset (List A)) :
    pruneDepthStep p ℓ T =
      @Finset.filter (List A)
        (fun u ↦ ¬ ∃ (b : A) (w : List A),
          u = b :: w ∧ sisterLeavesAtDepth A T ℓ w ∧
            ∀ c₁ c₂ : A, nodeTransitionVec p (c₁ :: w) = nodeTransitionVec p (c₂ :: w))
        (Classical.decPred _) T := by
  unfold pruneDepthStep; rfl

@[simp]
theorem mem_pruneDepthStep_iff {p : (Fin m → A) → A → ℝ} {ℓ : ℕ} {T : Finset (List A)}
    {u : List A} :
    u ∈ pruneDepthStep p ℓ T ↔
      u ∈ T ∧ ¬ ∃ (b : A) (w : List A),
        u = b :: w ∧ sisterLeavesAtDepth A T ℓ w ∧
          ∀ c₁ c₂ : A, nodeTransitionVec p (c₁ :: w) = nodeTransitionVec p (c₂ :: w) :=
  @Finset.mem_filter _ _ (Classical.decPred _) T u

/-- Depth-`1` nodes have parent `[]` rather than a depth-`≥ 1` node, so `pruneDepthStep p 1 T`
never prunes any node. -/
theorem pruneDepthStep_one (p : (Fin m → A) → A → ℝ) (T : Finset (List A)) :
    pruneDepthStep p 1 T = T := by
  ext u
  rw [mem_pruneDepthStep_iff]
  refine ⟨fun h ↦ h.1, fun hu ↦ ⟨hu, ?_⟩⟩
  rintro ⟨_, _, _, hsis, _⟩
  obtain ⟨hw1, hlen, _⟩ := sisterLeavesAtDepth_iff.mp hsis
  omega

/-- Pruning depth `ℓ` in a tree `T` whose nodes all have length at most `m` using the sample-path
transition vectors `sampleTransitionVec hm hp ν` yields the exact same tree as
`pruneDepthStep p ℓ T` under any full-support initial distribution `ν`. -/
theorem pruneDepthStep_sampleTransitionVec_eq [MeasurableSpace A] [MeasurableSingletonClass A]
    (hm : 1 ≤ m) {p : (Fin m → A) → A → ℝ} (hp : IsOrderMarkovKernel p)
    (ν : Measure (Fin m → A)) [IsProbabilityMeasure ν] (hν : ∀ x : Fin m → A, ν {x} ≠ 0)
    (ℓ : ℕ) (T : Finset (List A)) (hT : ∀ u ∈ T, u.length ≤ m) :
    @Finset.filter (List A)
      (fun u ↦ ¬ ∃ (b : A) (w : List A),
        u = b :: w ∧ ∃ hsis : sisterLeavesAtDepth A T ℓ w,
          ∀ c₁ c₂ : A,
            sampleTransitionVec hm hp ν (c₁ :: w)
                (hT _ (treeLeaves_subset T ((sisterLeavesAtDepth_iff.mp hsis).2.2 c₁))) =
              sampleTransitionVec hm hp ν (c₂ :: w)
                (hT _ (treeLeaves_subset T ((sisterLeavesAtDepth_iff.mp hsis).2.2 c₂))))
      (Classical.decPred _) T =
    pruneDepthStep p ℓ T := by
  ext u
  rw [@Finset.mem_filter _ _ (Classical.decPred _), mem_pruneDepthStep_iff]
  refine and_congr_right fun _ ↦ not_congr ?_
  refine exists_congr fun b ↦ exists_congr fun w ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨hsis, hall⟩
    refine ⟨hsis, fun c₁ c₂ ↦ ?_⟩
    rw [← sampleTransitionVec_eq_nodeTransitionVec hm hp ν hν
          (hT _ (treeLeaves_subset T ((sisterLeavesAtDepth_iff.mp hsis).2.2 c₁))),
        ← sampleTransitionVec_eq_nodeTransitionVec hm hp ν hν
          (hT _ (treeLeaves_subset T ((sisterLeavesAtDepth_iff.mp hsis).2.2 c₂)))]
    exact hall c₁ c₂
  · rintro ⟨hsis, hall⟩
    refine ⟨hsis, fun c₁ c₂ ↦ ?_⟩
    rw [sampleTransitionVec_eq_nodeTransitionVec hm hp ν hν,
      sampleTransitionVec_eq_nodeTransitionVec hm hp ν hν]
    exact hall c₁ c₂

/-- Iterative bottom-up pruning loop of the skeleton determination algorithm, halting early if a
depth step leaves the tree unchanged. -/
noncomputable def skeletonAlgoLoop (p : (Fin m → A) → A → ℝ) :
    ℕ → Finset (List A) → Finset (List A)
  | 0, T => T
  | ℓ + 1, T =>
      let T' := pruneDepthStep p (ℓ + 1) T
      if T' = T then T else skeletonAlgoLoop p ℓ T'

@[simp]
theorem skeletonAlgoLoop_zero (p : (Fin m → A) → A → ℝ) (T : Finset (List A)) :
    skeletonAlgoLoop p 0 T = T := by
  unfold skeletonAlgoLoop; rfl

theorem skeletonAlgoLoop_succ (p : (Fin m → A) → A → ℝ) (ℓ : ℕ) (T : Finset (List A)) :
    skeletonAlgoLoop p (ℓ + 1) T =
      let T' := pruneDepthStep p (ℓ + 1) T
      if T' = T then T else skeletonAlgoLoop p ℓ T' := by
  conv_lhs => unfold skeletonAlgoLoop

/-- Reduced context tree produced by running the skeleton determination algorithm on
`fullContextTree A m` starting at depth `m`. -/
noncomputable def skeletonDeterminationTree (p : (Fin m → A) → A → ℝ) : Finset (List A) :=
  skeletonAlgoLoop p m (fullContextTree A m)

theorem skeletonDeterminationTree_def (p : (Fin m → A) → A → ℝ) :
    skeletonDeterminationTree p = skeletonAlgoLoop p m (fullContextTree A m) := by
  unfold skeletonDeterminationTree; rfl

private noncomputable def algoStageTree (p : (Fin m → A) → A → ℝ) (k : ℕ) : Finset (List A) :=
  @Finset.filter (List A)
    (fun u ↦ u.length ≤ k ∨ ∃ v ∈ skeleton p, u <:+ v)
    (Classical.decPred _) (fullContextTree A m)

private lemma mem_algoStageTree_iff {p : (Fin m → A) → A → ℝ} {k : ℕ} {u : List A} :
    u ∈ algoStageTree p k ↔
      u.length ≤ m ∧ (u.length ≤ k ∨ ∃ v ∈ skeleton p, u <:+ v) := by
  rw [algoStageTree, @Finset.mem_filter _ _ (Classical.decPred _), mem_fullContextTree_iff]

private lemma algoStageTree_top (p : (Fin m → A) → A → ℝ) :
    algoStageTree p m = fullContextTree A m := by
  ext u
  rw [mem_algoStageTree_iff, mem_fullContextTree_iff]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Or.inl h⟩⟩

private lemma sisterLeavesAtDepth_algoStageTree_iff [Nonempty A] (hm : 1 ≤ m)
    {p : (Fin m → A) → A → ℝ} (hnonneg : ∀ x a, 0 ≤ p x a) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k + 1 ≤ m) {w : List A} (hw : w.length = k) :
    sisterLeavesAtDepth A (algoStageTree p (k + 1)) (k + 1) w ↔
      ∀ (c : A) (a : A), IsListDetermined p (c :: w) a := by
  rw [sisterLeavesAtDepth_iff, and_iff_right (show 1 ≤ w.length by omega),
    and_iff_right (show w.length + 1 = k + 1 by omega)]
  constructor
  · intro hleaf c a
    by_cases hkm : k + 1 = m
    · exact isListDetermined_of_length_eq hnonneg (by simp [hw, hkm]) a
    · let d₀ : A := Classical.arbitrary A
      have hd_not : d₀ :: c :: w ∉ algoStageTree p (k + 1) :=
        (mem_treeLeaves_iff.mp (hleaf c)).2 d₀
      have hdcw_len : (d₀ :: c :: w).length ≤ m := by simp [hw]; omega
      rw [mem_algoStageTree_iff, not_and, not_or] at hd_not
      have hno_skel : ¬ ∃ v ∈ skeleton p, (d₀ :: c :: w) <:+ v := (hd_not hdcw_len).2
      rw [exists_skeleton_suffix_cons_iff hm hnonneg (by simp) hdcw_len] at hno_skel
      push Not at hno_skel
      exact hno_skel a
  · intro hdet c
    rw [mem_treeLeaves_iff]
    refine ⟨mem_algoStageTree_iff.mpr ⟨by simp [hw]; omega, Or.inl (by simp [hw])⟩, fun d hd ↦ ?_⟩
    obtain ⟨hdcw_len, hle | hskel⟩ := mem_algoStageTree_iff.mp hd
    · simp only [List.length_cons, hw] at hle; omega
    · exact ((exists_skeleton_suffix_cons_iff hm hnonneg (by simp) hdcw_len).mp hskel) (hdet c)

private lemma prune_cond_algoStageTree_iff [Nonempty A] (hm : 1 ≤ m) {p : (Fin m → A) → A → ℝ}
    (hnonneg : ∀ x a, 0 ≤ p x a) {k : ℕ} (hk1 : 1 ≤ k) (hk : k + 1 ≤ m) {w : List A}
    (hw : w.length = k) :
    (sisterLeavesAtDepth A (algoStageTree p (k + 1)) (k + 1) w ∧
        ∀ c₁ c₂ : A, nodeTransitionVec p (c₁ :: w) = nodeTransitionVec p (c₂ :: w)) ↔
      ∀ a : A, IsListDetermined p w a := by
  rw [sisterLeavesAtDepth_algoStageTree_iff hm hnonneg hk1 hk hw]
  have hw_le : w.length ≤ m := by omega
  constructor
  · rintro ⟨hdet_cw, hvec_eq⟩ a
    let c₀ : A := Classical.arbitrary A
    rcases BoolSemifield.eq_zero_or_eq_one (nodeTransitionVec p (c₀ :: w) a) with hv0 | hv1
    · refine ⟨hw_le, Or.inl fun y ↦ ?_⟩
      obtain ⟨c, hcw, z, hy_eq⟩ := exists_joinListSuffix_cons_eq (by omega) y
      have hvc : nodeTransitionVec p (c :: w) a = 0 := by rw [hvec_eq c c₀, hv0]
      rw [hy_eq]
      exact (nodeTransitionVec_eq_zero_iff hnonneg hcw).mp hvc z
    · refine ⟨hw_le, Or.inr fun y ↦ ?_⟩
      obtain ⟨c, hcw, z, hy_eq⟩ := exists_joinListSuffix_cons_eq (by omega) y
      have hvc : nodeTransitionVec p (c :: w) a = 1 := by rw [hvec_eq c c₀, hv1]
      obtain ⟨z₁, hz₁⟩ := (nodeTransitionVec_eq_one_iff hcw).mp hvc
      obtain ⟨hcw', hzero | hpos⟩ := hdet_cw c a
      · have heq : hcw' = hcw := Subsingleton.elim _ _
        subst heq; linarith [hzero z₁]
      · have heq : hcw' = hcw := Subsingleton.elim _ _
        subst heq; rw [hy_eq]; exact hpos z
  · intro hall
    refine ⟨fun c a ↦ isListDetermined_cons (by simp [hw]; omega) (hall a), fun c₁ c₂ ↦ ?_⟩
    funext a
    have hc₁ : (c₁ :: w).length ≤ m := by simp [hw]; omega
    have hc₂ : (c₂ :: w).length ≤ m := by simp [hw]; omega
    obtain ⟨_, hzero | hpos⟩ := hall a
    · rw [(nodeTransitionVec_eq_zero_iff hnonneg hc₁).mpr fun z ↦ by
          rw [← joinListSuffix_snocPrefix hc₁ z]; exact hzero _,
        (nodeTransitionVec_eq_zero_iff hnonneg hc₂).mpr fun z ↦ by
          rw [← joinListSuffix_snocPrefix hc₂ z]; exact hzero _]
    · let z₁ : Fin (m - (c₁ :: w).length) → A := fun _ ↦ Classical.arbitrary A
      let z₂ : Fin (m - (c₂ :: w).length) → A := fun _ ↦ Classical.arbitrary A
      rw [(nodeTransitionVec_eq_one_iff hc₁).mpr
          ⟨z₁, by rw [← joinListSuffix_snocPrefix hc₁ z₁]; exact hpos _⟩,
        (nodeTransitionVec_eq_one_iff hc₂).mpr
          ⟨z₂, by rw [← joinListSuffix_snocPrefix hc₂ z₂]; exact hpos _⟩]

private lemma pruneDepthStep_algoStageTree [Nonempty A] (hm : 1 ≤ m) {p : (Fin m → A) → A → ℝ}
    (hnonneg : ∀ x a, 0 ≤ p x a) {k : ℕ} (hk1 : 1 ≤ k) (hk : k + 1 ≤ m) :
    pruneDepthStep p (k + 1) (algoStageTree p (k + 1)) = algoStageTree p k := by
  ext u
  rw [mem_pruneDepthStep_iff, mem_algoStageTree_iff, mem_algoStageTree_iff]
  by_cases hulen : u.length = k + 1
  · rcases u with _ | ⟨b, w⟩
    · simp at hulen
    have hw : w.length = k := by simp at hulen; omega
    have hbw_le : (b :: w).length ≤ m := by omega
    have hnot_le_k : ¬ (b :: w).length ≤ k := by omega
    have hle_k1 : (b :: w).length ≤ k + 1 := by omega
    simp only [hbw_le, hle_k1, hnot_le_k, true_or, true_and, false_or, List.cons.injEq]
    exact ⟨fun hnot ↦ (exists_skeleton_suffix_cons_iff hm hnonneg (by omega) hbw_le).mpr fun hall ↦
        hnot ⟨b, w, ⟨rfl, rfl⟩, (prune_cond_algoStageTree_iff hm hnonneg hk1 hk hw).mpr hall⟩,
      fun hskel ⟨_, _, ⟨rfl, rfl⟩, hsis, hvec⟩ ↦
        ((exists_skeleton_suffix_cons_iff hm hnonneg (by omega) hbw_le).mp hskel)
          ((prune_cond_algoStageTree_iff hm hnonneg hk1 hk hw).mp ⟨hsis, hvec⟩)⟩
  · have hno_sis : ¬ ∃ (b : A) (w : List A),
        u = b :: w ∧ sisterLeavesAtDepth A (algoStageTree p (k + 1)) (k + 1) w ∧
          ∀ c₁ c₂ : A, nodeTransitionVec p (c₁ :: w) = nodeTransitionVec p (c₂ :: w) := by
      rintro ⟨b, w, rfl, hsis, -⟩
      exact hulen (sisterLeavesAtDepth_iff.mp hsis).2.1
    rw [and_iff_left hno_sis, show (u.length ≤ k + 1 ↔ u.length ≤ k) by omega]

private lemma algoStageTree_one_mem_iff [Nonempty A] (hm : 1 ≤ m) {p : (Fin m → A) → A → ℝ}
    {u : List A} :
    u ∈ algoStageTree p 1 ↔ ∃ v ∈ skeleton p, u <:+ v := by
  rw [mem_algoStageTree_iff]
  constructor
  · rintro ⟨-, hle | hskel⟩
    · rcases u with _ | ⟨b, _ | ⟨_, _⟩⟩
      · obtain ⟨v₀, hv₀⟩ := skeleton_nonempty p
        exact ⟨v₀, hv₀, List.nil_suffix⟩
      · let x : Fin m → A := fun _ ↦ b
        have hτ : 1 + maxContextOrder p x ≤ m := by
          have := maxContextOrder_add_one_le_order hm p x; omega
        have hb : wordSuffixList 1 x = [b] := by
          rw [wordSuffixList_eq_ofFn_suffixWord hm]
          apply List.ext_getElem
          · simp
          · intro k hk₁ hk₂
            have hk0 : k = 0 := by simp at hk₂; omega
            subst hk0
            simp [x]
        refine ⟨wordSuffixList (1 + maxContextOrder p x) x, (mem_skeleton_iff hm).mpr ⟨x, rfl⟩,
          ?_⟩
        rw [← hb]
        exact isSuffix_wordSuffixList_of_le (by omega) hτ x
      · simp only [List.length_cons] at hle; omega
    · exact hskel
  · rintro ⟨v, hv, huv⟩
    exact ⟨huv.length_le.trans (length_le_order_of_mem_skeleton hv), Or.inr ⟨v, hv, huv⟩⟩

private lemma skeletonAlgoLoop_algoStageTree [Nonempty A] (hm : 1 ≤ m) {p : (Fin m → A) → A → ℝ}
    (hnonneg : ∀ x a, 0 ≤ p x a) :
    ∀ k : ℕ, 1 ≤ k → k ≤ m → skeletonAlgoLoop p k (algoStageTree p k) = algoStageTree p 1
  | 0, hk1, _ => by omega
  | 1, _, _ => by
    rw [skeletonAlgoLoop_succ, pruneDepthStep_one]
    dsimp only
    split_ifs with hEq
    · rfl
    · exact absurd rfl hEq
  | k + 1 + 1, _, hk => by
    have hk1 : 1 ≤ k + 1 := by omega
    rw [skeletonAlgoLoop_succ, pruneDepthStep_algoStageTree hm hnonneg hk1 hk]
    dsimp only
    split_ifs with hEq
    · ext w
      rw [algoStageTree_one_mem_iff hm]
      constructor
      · intro hw
        obtain ⟨_, hwle | hskel⟩ := mem_algoStageTree_iff.mp hw
        · let a₀ : A := Classical.arbitrary A
          let u : List A := List.replicate (k + 2 - w.length) a₀ ++ w
          have hulen : u.length = k + 2 := by
            simp only [u, List.length_append, List.length_replicate]; omega
          have hu_mem : u ∈ algoStageTree p (k + 1) := by
            rw [hEq, mem_algoStageTree_iff]; exact ⟨by omega, Or.inl (by omega)⟩
          obtain ⟨-, hule | ⟨v, hv, huv⟩⟩ := mem_algoStageTree_iff.mp hu_mem
          · omega
          · exact ⟨v, hv, (List.suffix_append _ _).trans huv⟩
        · exact hskel
      · rintro ⟨v, hv, hwv⟩
        exact mem_algoStageTree_iff.mpr
          ⟨hwv.length_le.trans (length_le_order_of_mem_skeleton hv), Or.inr ⟨v, hv, hwv⟩⟩
    · exact skeletonAlgoLoop_algoStageTree hm hnonneg (k + 1) hk1 (by omega)

/-- Over a nonempty alphabet, when `1 ≤ m`, a word `w` belongs to `skeletonDeterminationTree p`
if and only if `w` is a suffix of some element of `skeleton p`. -/
theorem mem_skeletonDeterminationTree_iff_exists_skeleton_suffix [Nonempty A] (hm : 1 ≤ m)
    {p : (Fin m → A) → A → ℝ} (hnonneg : ∀ x a, 0 ≤ p x a) {w : List A} :
    w ∈ skeletonDeterminationTree p ↔ ∃ u ∈ skeleton p, w <:+ u := by
  rw [skeletonDeterminationTree_def, ← algoStageTree_top p,
    skeletonAlgoLoop_algoStageTree hm hnonneg m hm le_rfl, algoStageTree_one_mem_iff hm]

/-- Over a nonempty alphabet, when `1 ≤ m`, `skeletonDeterminationTree p` is a full $|A|$-ary
suffix tree of maximum depth `m`. -/
theorem isFullSuffixTree_skeletonDeterminationTree [Nonempty A] (hm : 1 ≤ m)
    {p : (Fin m → A) → A → ℝ} (hnonneg : ∀ x a, 0 ≤ p x a) :
    IsFullSuffixTree A m (skeletonDeterminationTree p) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mem_skeletonDeterminationTree_iff_exists_skeleton_suffix hm hnonneg]
    obtain ⟨u, hu⟩ := skeleton_nonempty p
    exact ⟨u, hu, List.nil_suffix⟩
  · intro w hw
    obtain ⟨u, hu, hwu⟩ :=
      (mem_skeletonDeterminationTree_iff_exists_skeleton_suffix hm hnonneg).mp hw
    exact hwu.length_le.trans (length_le_order_of_mem_skeleton hu)
  · intro a w haw
    rw [mem_skeletonDeterminationTree_iff_exists_skeleton_suffix hm hnonneg] at haw ⊢
    obtain ⟨u, hu, hawu⟩ := haw
    exact ⟨u, hu, (List.suffix_cons a w).trans hawu⟩
  · intro w _ ⟨a, haw⟩ b
    rw [mem_skeletonDeterminationTree_iff_exists_skeleton_suffix hm hnonneg] at haw ⊢
    by_cases hw0 : w = []
    · subst hw0
      exact (algoStageTree_one_mem_iff hm).mp
        (mem_algoStageTree_iff.mpr ⟨by simpa using hm, Or.inl (by simp)⟩)
    · have hw1 : 1 ≤ w.length := List.length_pos_of_ne_nil hw0
      obtain ⟨u, hu, hawu⟩ := haw
      have hlen_a : (a :: w).length ≤ m :=
        hawu.length_le.trans (length_le_order_of_mem_skeleton hu)
      have hlen_b : (b :: w).length ≤ m := by simpa only [List.length_cons] using hlen_a
      exact (exists_skeleton_suffix_cons_iff hm hnonneg hw1 hlen_b).mpr
        ((exists_skeleton_suffix_cons_iff hm hnonneg hw1 hlen_a).mp ⟨u, hu, hawu⟩)

/-- Over a nonempty alphabet, when `1 ≤ m`, the leaf set of `skeletonDeterminationTree p` equals
`skeleton p`. -/
theorem coe_treeLeaves_skeletonDeterminationTree_eq_skeleton [Nonempty A] (hm : 1 ≤ m)
    {p : (Fin m → A) → A → ℝ} (hnonneg : ∀ x a, 0 ≤ p x a) :
    (↑(treeLeaves A (skeletonDeterminationTree p)) : Set (List A)) = skeleton p := by
  ext w
  simp only [Finset.mem_coe, mem_treeLeaves_iff,
    mem_skeletonDeterminationTree_iff_exists_skeleton_suffix hm hnonneg]
  constructor
  · rintro ⟨⟨u, hu, s, rfl⟩, hno_child⟩
    rcases List.eq_nil_or_concat s with rfl | ⟨s', a, rfl⟩
    · simpa using hu
    · exfalso
      rw [List.concat_eq_append] at hu
      have haw_suf : (a :: w) <:+ ((s' ++ [a]) ++ w) := by
        rw [List.append_assoc, List.singleton_append]
        exact List.suffix_append s' (a :: w)
      exact hno_child a ⟨(s' ++ [a]) ++ w, hu, haw_suf⟩
  · intro hw
    refine ⟨⟨w, hw, List.suffix_refl w⟩, fun a ⟨u, hu, hawu⟩ ↦ ?_⟩
    have hw_eq_u :=
      eq_of_mem_skeleton_of_isSuffix hm hnonneg hw hu ((List.suffix_cons a w).trans hawu)
    subst hw_eq_u
    have hlen := hawu.length_le
    simp at hlen

/-- When `1 ≤ m`, membership in `treeLeaves A (skeletonDeterminationTree p)` coincides with
membership in `skeleton p`. -/
theorem mem_treeLeaves_skeletonDeterminationTree_iff [Nonempty A] (hm : 1 ≤ m)
    {p : (Fin m → A) → A → ℝ} (hnonneg : ∀ x a, 0 ≤ p x a) {w : List A} :
    w ∈ treeLeaves A (skeletonDeterminationTree p) ↔ w ∈ skeleton p := by
  rw [← Finset.mem_coe, coe_treeLeaves_skeletonDeterminationTree_eq_skeleton hm hnonneg]

/-- When `1 ≤ m`, `skeletonDeterminationTree p` is canonically isomorphic to `skeleton p` via
`reconstructSuffixTree` and `treeLeaves`. -/
theorem reconstructSuffixTree_skeletonDeterminationTree [Nonempty A] (hm : 1 ≤ m)
    {p : (Fin m → A) → A → ℝ} (hnonneg : ∀ x a, 0 ≤ p x a) :
    reconstructSuffixTree A m (treeLeaves A (skeletonDeterminationTree p)) =
      skeletonDeterminationTree p :=
  reconstructSuffixTree_treeLeaves (isFullSuffixTree_skeletonDeterminationTree hm hnonneg)

/-- Over a nonempty alphabet, when `1 ≤ m`, the maximum leaf depth of `skeletonDeterminationTree p`
equals `skeletonOrder p`. -/
theorem sup_length_treeLeaves_skeletonDeterminationTree [Nonempty A] (hm : 1 ≤ m)
    {p : (Fin m → A) → A → ℝ} (hnonneg : ∀ x a, 0 ≤ p x a) :
    (treeLeaves A (skeletonDeterminationTree p)).sup List.length = skeletonOrder p := by
  apply le_antisymm
  · exact Finset.sup_le fun w hw ↦ length_le_skeletonOrder_of_mem_skeleton hm
      ((mem_treeLeaves_skeletonDeterminationTree_iff hm hnonneg).mp hw)
  · obtain ⟨w, hw, hw_len⟩ := exists_mem_skeleton_length_eq_skeletonOrder hm p
    rw [← hw_len]
    exact Finset.le_sup (f := List.length)
      ((mem_treeLeaves_skeletonDeterminationTree_iff hm hnonneg).mpr hw)

/-! #### Recovering `skeletonMatrix p` from Leaf Transition Vectors -/

/-- When `1 ≤ m`, for every length-`K` word `u : Fin (skeletonOrder p) → A`, there exists a
unique leaf `w` of `skeletonDeterminationTree p` that is a suffix of `List.ofFn u`. -/
theorem existsUnique_leaf_suffix_skeletonDeterminationTree [Nonempty A] (hm : 1 ≤ m)
    {p : (Fin m → A) → A → ℝ} (hnonneg : ∀ x a, 0 ≤ p x a)
    (u : Fin (skeletonOrder p) → A) :
    ∃! w : List A,
      w ∈ treeLeaves A (skeletonDeterminationTree p) ∧ w <:+ List.ofFn u := by
  have hKle : skeletonOrder p ≤ m := skeletonOrder_le_order p
  let y₀ : Fin (m - skeletonOrder p) → A := fun _ ↦ Classical.arbitrary A
  let x : Fin m → A := joinSuffix hKle y₀ u
  have hτK : 1 + maxContextOrder p x ≤ skeletonOrder p :=
    maxContextOrder_add_one_le_skeletonOrder hm p x
  have hτm : 1 + maxContextOrder p x ≤ m := by
    have := maxContextOrder_add_one_le_order hm p x; omega
  let w₀ : List A := wordSuffixList (1 + maxContextOrder p x) x
  have hw₀_leaf : w₀ ∈ treeLeaves A (skeletonDeterminationTree p) :=
    (mem_treeLeaves_skeletonDeterminationTree_iff hm hnonneg).mpr
      ((mem_skeleton_iff hm).mpr ⟨x, rfl⟩)
  have hw₀_suf : w₀ <:+ List.ofFn u := by
    have heq : w₀ = wordSuffixList (1 + maxContextOrder p x) u := by
      dsimp only [w₀]
      rw [wordSuffixList_eq_ofFn_suffixWord hτm x, wordSuffixList_eq_ofFn_suffixWord hτK u,
        ← suffixWord_suffixWord hτK hKle x, suffixWord_joinSuffix hKle y₀ u]
    rw [heq, wordSuffixList_def]
    exact List.drop_suffix _ _
  refine ⟨w₀, ⟨hw₀_leaf, hw₀_suf⟩, ?_⟩
  rintro w ⟨hw_leaf, hw_suf⟩
  have hw₀_skel : w₀ ∈ skeleton p :=
    (mem_treeLeaves_skeletonDeterminationTree_iff hm hnonneg).mp hw₀_leaf
  have hw_skel : w ∈ skeleton p :=
    (mem_treeLeaves_skeletonDeterminationTree_iff hm hnonneg).mp hw_leaf
  obtain ⟨s₁, hs₁⟩ := hw_suf
  obtain ⟨s₂, hs₂⟩ := hw₀_suf
  rcases List.append_eq_append_iff.mp (hs₁.trans hs₂.symm) with
    ⟨t, -, hww₀⟩ | ⟨t, -, hw₀w⟩
  · exact (eq_of_mem_skeleton_of_isSuffix hm hnonneg hw₀_skel hw_skel ⟨t, hww₀.symm⟩).symm
  · exact eq_of_mem_skeleton_of_isSuffix hm hnonneg hw_skel hw₀_skel ⟨t, hw₀w.symm⟩

/-- When `1 ≤ m`, every entry `skeletonMatrix p u v` is recovered from the transition vector
`nodeTransitionVec p` at the unique leaf `w` of `skeletonDeterminationTree p` satisfying
`w <:+ List.ofFn u`. -/
theorem skeletonMatrix_eq_sum_leaf_nodeTransitionVec [Nonempty A] (hm : 1 ≤ m)
    {p : (Fin m → A) → A → ℝ} (hnonneg : ∀ x a, 0 ≤ p x a) {u v : Fin (skeletonOrder p) → A}
    {w : List A} (hw : w ∈ treeLeaves A (skeletonDeterminationTree p))
    (hsuf : w <:+ List.ofFn u) :
    skeletonMatrix p u v =
      ∑ a : A, if shiftAppend u a = v then nodeTransitionVec p w a else 0 := by
  have hw_skel : w ∈ skeleton p :=
    (mem_treeLeaves_skeletonDeterminationTree_iff hm hnonneg).mp hw
  have hKle : skeletonOrder p ≤ m := skeletonOrder_le_order p
  obtain ⟨hwK, hw_get_u⟩ := suffixWord_eq_get_of_isSuffix_ofFn hsuf
  have hwm : w.length ≤ m := hwK.trans hKle
  have hjoin_decomp : ∀ y : Fin (m - skeletonOrder p) → A,
      joinSuffix hKle y u =
        joinListSuffix w hwm (prefixWord (Nat.sub_le m w.length) (joinSuffix hKle y u)) := by
    intro y
    have hsuf_x : suffixWord hwm (joinSuffix hKle y u) = w.get := by
      rw [← suffixWord_suffixWord hwK hKle, suffixWord_joinSuffix, hw_get_u]
    rw [joinListSuffix_def, ← hsuf_x, joinSuffix_prefixWord_suffixWord]
  have hkey : ∀ a : A,
      (∀ y : Fin (m - skeletonOrder p) → A, 0 < p (joinSuffix hKle y u) a) ↔
        nodeTransitionVec p w a = 1 := by
    intro a
    rw [nodeTransitionVec_eq_one_iff hwm]
    obtain ⟨hwm', hzero | hpos⟩ := dichotomy_of_mem_skeleton hm hnonneg hw_skel a
    · have heq : hwm' = hwm := Subsingleton.elim _ _
      subst heq
      refine ⟨fun hall ↦ ?_, fun ⟨z, hz⟩ ↦ by linarith [hzero z]⟩
      let y₀ : Fin (m - skeletonOrder p) → A := fun _ ↦ Classical.arbitrary A
      exact ⟨prefixWord (Nat.sub_le m w.length) (joinSuffix hKle y₀ u),
        by rw [← hjoin_decomp y₀]; exact hall y₀⟩
    · have heq : hwm' = hwm := Subsingleton.elim _ _
      subst heq
      exact ⟨fun _ ↦ ⟨fun _ ↦ Classical.arbitrary A, hpos _⟩,
        fun _ y ↦ by rw [hjoin_decomp y]; exact hpos _⟩
  rw [boolSemifield_eq_iff_eq_one, skeletonMatrix_eq_one_iff, bool_sum_eq_one_iff]
  simp only [Finset.mem_univ, true_and]
  refine exists_congr fun a ↦ ?_
  by_cases hsh : shiftAppend u a = v <;> simp [hsh, hkey a]

/-- When `1 ≤ m`, `skeletonMatrix p u (shiftAppend u a)` equals the leaf transition vector entry
`nodeTransitionVec p w a` at the unique leaf suffix `w <:+ List.ofFn u`. -/
theorem skeletonMatrix_shiftAppend_eq_leaf_nodeTransitionVec [Nonempty A] (hm : 1 ≤ m)
    {p : (Fin m → A) → A → ℝ} (hnonneg : ∀ x a, 0 ≤ p x a)
    {u : Fin (skeletonOrder p) → A} {w : List A}
    (hw : w ∈ treeLeaves A (skeletonDeterminationTree p)) (hsuf : w <:+ List.ofFn u) (a : A) :
    skeletonMatrix p u (shiftAppend u a) = nodeTransitionVec p w a := by
  rw [skeletonMatrix_eq_sum_leaf_nodeTransitionVec hm hnonneg hw hsuf]
  simp [(shiftAppend_right_injective (one_le_skeletonOrder hm p) u).eq_iff]

end Algorithm

/-! ### Selective Sister-Leaf Pruning Illustration and Computational Cost Bounds -/

section PruningIllustration

/-- Explicit second-order binary Markov transition kernel on `Fin 2` with row probabilities
`[0, 1]`, `[3/10, 7/10]`, `[4/10, 6/10]`, and `[95/100, 5/100]` on `[0, 0]`, `[1, 0]`, `[0, 1]`,
and `[1, 1]`, illustrating selective sister-leaf pruning. -/
noncomputable def pruningExampleKernel (x : Fin 2 → Fin 2) (a : Fin 2) : ℝ :=
  match x 0, x 1, a with
  | 0, 0, 0 => 0
  | 0, 0, 1 => 1
  | 1, 0, 0 => 3 / 10
  | 1, 0, 1 => 7 / 10
  | 0, 1, 0 => 4 / 10
  | 0, 1, 1 => 6 / 10
  | 1, 1, 0 => 95 / 100
  | 1, 1, 1 => 5 / 100

/-- `pruningExampleKernel` is a genuine second-order Markov kernel on `Fin 2`. -/
theorem isOrderMarkovKernel_pruningExampleKernel : IsOrderMarkovKernel pruningExampleKernel := by
  rw [isOrderMarkovKernel_def]
  refine ⟨fun x a ↦ ?_, fun x ↦ ?_⟩
  · rcases Fin.exists_fin_two.mp ⟨x 0, rfl⟩ with h0 | h0 <;>
      rcases Fin.exists_fin_two.mp ⟨x 1, rfl⟩ with h1 | h1 <;>
      fin_cases a <;> norm_num [pruningExampleKernel, h0, h1]
  · rw [Fin.sum_univ_two]
    rcases Fin.exists_fin_two.mp ⟨x 0, rfl⟩ with h0 | h0 <;>
      rcases Fin.exists_fin_two.mp ⟨x 1, rfl⟩ with h1 | h1 <;>
      norm_num [pruningExampleKernel, h0, h1]

private lemma nodeTransitionVec_pruningExampleKernel_pair (b₁ b₂ a : Fin 2) :
    nodeTransitionVec pruningExampleKernel [b₁, b₂] a =
      if b₁ = 0 ∧ b₂ = 0 ∧ a = 0 then 0 else 1 := by
  let x : Fin 2 → Fin 2 := ![b₁, b₂]
  have hofFn : List.ofFn x = [b₁, b₂] := by simp [x]
  rw [← hofFn, boolSemifield_eq_iff_eq_one, nodeTransitionVec_ofFn]
  fin_cases b₁ <;> fin_cases b₂ <;> fin_cases a <;> norm_num [x, pruningExampleKernel]

/-- Pruning `fullContextTree (Fin 2) 2` at depth `2` under `pruningExampleKernel` yields exact node
set `{[], [0], [1], [0, 0], [1, 0]}`. -/
theorem pruneDepthStep_pruningExampleKernel_eq :
    pruneDepthStep pruningExampleKernel 2 (fullContextTree (Fin 2) 2) =
      ({[], [0], [1], [0, 0], [1, 0]} : Finset (List (Fin 2))) := by
  have hsis1 : sisterLeavesAtDepth (Fin 2) (fullContextTree (Fin 2) 2) 2 [1] ∧
      ∀ c₁ c₂ : Fin 2,
        nodeTransitionVec pruningExampleKernel (c₁ :: [1]) =
          nodeTransitionVec pruningExampleKernel (c₂ :: [1]) := by
    refine ⟨⟨by decide, rfl, fun c ↦ mem_treeLeaves_iff.mpr ⟨by simp, fun d hd ↦ ?_⟩⟩,
      fun c₁ c₂ ↦ ?_⟩
    · rw [mem_fullContextTree_iff] at hd; simp at hd
    · funext a
      fin_cases c₁ <;> fin_cases c₂ <;> fin_cases a <;>
        simp [nodeTransitionVec_pruningExampleKernel_pair]
  have hnot_sis0 : ¬ ∀ c₁ c₂ : Fin 2,
      nodeTransitionVec pruningExampleKernel (c₁ :: [0]) =
        nodeTransitionVec pruningExampleKernel (c₂ :: [0]) := by
    intro hall
    have h := congrFun (hall 0 1) 0
    simp [nodeTransitionVec_pruningExampleKernel_pair] at h
  ext u
  rw [mem_pruneDepthStep_iff, mem_fullContextTree_iff]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hulen, hnot⟩
    rcases u with _ | ⟨b₁, _ | ⟨b₂, _ | _⟩⟩
    · exact Or.inl rfl
    · fin_cases b₁
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
    · fin_cases b₁ <;> fin_cases b₂
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact absurd ⟨0, [1], rfl, hsis1⟩ hnot
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · exact absurd ⟨1, [1], rfl, hsis1⟩ hnot
    · simp at hulen
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact ⟨by simp, by rintro ⟨b, w, h, -⟩; simp at h⟩
    · exact ⟨by simp, by rintro ⟨b, w, h, ⟨hlen, -⟩, -⟩; cases h; simp at hlen⟩
    · exact ⟨by simp, by rintro ⟨b, w, h, ⟨hlen, -⟩, -⟩; cases h; simp at hlen⟩
    · exact ⟨by simp, by rintro ⟨b, w, h, -, hall⟩; cases h; exact hnot_sis0 hall⟩
    · exact ⟨by simp, by rintro ⟨b, w, h, -, hall⟩; cases h; exact hnot_sis0 hall⟩

/-- Depth-`2` pruning under `pruningExampleKernel` removes the sister leaves `[0, 1]` and `[1, 1]`,
turns `[1]` into a leaf, and retains `[0, 0]` and `[1, 0]`. -/
theorem pruneDepthStep_pruningExampleKernel_spec :
    [0, 1] ∉ pruneDepthStep pruningExampleKernel 2 (fullContextTree (Fin 2) 2) ∧
      [1, 1] ∉ pruneDepthStep pruningExampleKernel 2 (fullContextTree (Fin 2) 2) ∧
      [1] ∈ treeLeaves (Fin 2)
        (pruneDepthStep pruningExampleKernel 2 (fullContextTree (Fin 2) 2)) ∧
      [0, 0] ∈ pruneDepthStep pruningExampleKernel 2 (fullContextTree (Fin 2) 2) ∧
      [1, 0] ∈ pruneDepthStep pruningExampleKernel 2 (fullContextTree (Fin 2) 2) := by
  rw [pruneDepthStep_pruningExampleKernel_eq]
  refine ⟨by decide, by decide, mem_treeLeaves_iff.mpr ⟨by decide, fun a ↦ ?_⟩,
    by decide, by decide⟩
  fin_cases a <;> decide

end PruningIllustration

section CostBounds

/-- The state space `Fin (skeletonOrder p) → A` of the skeleton matrix $\mathbb{M}$ has cardinality
$|A|^K$. -/
theorem card_skeletonStateSpace {A : Type*} [Fintype A] {m : ℕ} (p : (Fin m → A) → A → ℝ) :
    Fintype.card (Fin (skeletonOrder p) → A) = Fintype.card A ^ skeletonOrder p := by
  simp

/-- Computing up to `B - 1` matrix powers of a `B × B` transition matrix (`B ^ 3` operations each)
and summing the `B` terms (`(B - 1) * B ^ 2` additions) requires `(B - 1) * B ^ 3 + (B - 1) * B ^ 2`
operations, bounded above by `B ^ 4` for `1 ≤ B`. -/
theorem naive_markov_classification_ops {B : ℕ} (hB : 1 ≤ B) :
    (B - 1) * B ^ 3 + (B - 1) * B ^ 2 ≤ B ^ 4 := by
  zify [hB]
  have hsq : (0 : ℤ) ≤ (B : ℤ) ^ 2 := sq_nonneg (B : ℤ)
  linarith [show ((B : ℤ) - 1) * (B : ℤ) ^ 3 + ((B : ℤ) - 1) * (B : ℤ) ^ 2 =
    (B : ℤ) ^ 4 - (B : ℤ) ^ 2 by ring]

/-- When `2 ≤ Fintype.card A` and `skeletonOrder p < m`, the directed-edge scale
`|A|^(K + 1)` of Tarjan's algorithm on the skeleton matrix $\mathbb{M}$ does not exceed the reduced
state cardinality $|A|^m$. -/
theorem skeleton_tarjan_edges_le_reduced_card {A : Type*} [Fintype A] {m : ℕ}
    {p : (Fin m → A) → A → ℝ} (hA : 2 ≤ Fintype.card A) (hK : skeletonOrder p < m) :
    Fintype.card A ^ (skeletonOrder p + 1) ≤ Fintype.card A ^ m :=
  Nat.pow_le_pow_right (by omega) hK

/-- When `4 * skeletonOrder p ≤ m` over a nonempty finite alphabet `A`, the quartic operation scale
`(|A|^K)^4` of naive matrix-power classification on $\mathbb{M}$ does not exceed the reduced state
cardinality $|A|^m$. -/
theorem skeleton_naive_power_ops_le_reduced_card {A : Type*} [Fintype A] [Nonempty A] {m : ℕ}
    {p : (Fin m → A) → A → ℝ} (hK : 4 * skeletonOrder p ≤ m) :
    (Fintype.card A ^ skeletonOrder p) ^ 4 ≤ Fintype.card A ^ m := by
  rw [← pow_mul, mul_comm]
  exact Nat.pow_le_pow_right Fintype.card_pos hK

/-- For any finite alphabet with `2 ≤ Fintype.card A`, `fullContextTree A m` has strictly fewer than
`2 * Fintype.card A ^ m` nodes. -/
theorem card_fullContextTree_lt_two_mul_pow {A : Type*} [Fintype A] [DecidableEq A] (m : ℕ)
    (hA : 2 ≤ Fintype.card A) :
    (fullContextTree A m).card < 2 * Fintype.card A ^ m := by
  rw [card_fullContextTree]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ]
    calc
      (∑ k ∈ Finset.range (m + 1), Fintype.card A ^ k) + Fintype.card A ^ (m + 1) <
          2 * Fintype.card A ^ m + Fintype.card A ^ (m + 1) :=
        Nat.add_lt_add_right ih _
      _ ≤ Fintype.card A * Fintype.card A ^ m + Fintype.card A ^ (m + 1) :=
        Nat.add_le_add_right (Nat.mul_le_mul_right _ hA) _
      _ = 2 * Fintype.card A ^ (m + 1) := by ring

end CostBounds

end Papers.arxiv_2601_06674
