module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Zhicong Lin, Yongzhou Wen, Sherry H. F. Yan, "Bijective proofs of several conjectures on
   Jacobi permutations", arXiv:2608.11771, https://arxiv.org/abs/2608.11771. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2608_11771.BinaryTree
public import Papers.arxiv_2608_11771.Standardization

/-!
# Order-Preserving Tree Relabeling and the `theta` Bijections (`arXiv:2608.11771`)

Order-preserving relabeling invariance under `BinaryTree.map`, the three `theta` bijections
(`lem_theta_andre1`, `lem_theta_andre2`, `lem_theta_simsun`), and concrete verification of
Figures 3 and 6 of Zhicong Lin, Yongzhou Wen, and Sherry H. F. Yan, *Bijective proofs of several
conjectures on Jacobi permutations* (`Jacobi-V0804.tex`,
Sections 3 and 4, lines 1499–1509 and 2555–2777).

## Main declarations

- **Relabeling invariance**: `IsIncBinTree.map_image`, `isIncBinTree_map_iff`, `theta_map`,
  `IsJacobiTree.map_image`, `IsAndreITree.map_image`, `IsAndreIITree.map_image`,
  `isSimsunTree_map_iff`.
- **`theta` bijections**: `lem_theta_andre1`, `lem_theta_andre1_stats`, `lem_theta_andre2`,
  `lem_theta_andre2_stats`, `isSimsunTree_theta_iff`, `lem_theta_simsun`, `lem_theta_simsun_stats`.
- **Concrete figure checks**: `fig2LeftTree` / `fig2RightTree` / `fig2_checks` /
  `fig2RightTree_eq_theta` (compiled Figure 3), and `fig3LeftTree` / `fig3RightTree` /
  `fig3_checks` (compiled Figure 6).

## Source correspondence

Sections 3 and 4 of `Jacobi-V0804.tex`:
- Lemma `thm-theta` (`eq-theta`, lines 1503–1508) and Figure 3
  (`fig:increasing-binary-tree-19-reference-proportion`).
- Lemma `lem-theta-andre2` (lines 2754–2760), Lemma `lem-theta-simsun` (lines 2770–2776), and
  Figure 6 (`fig:tree-psi`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_11771

/-! ### 4. Order-preserving relabeling invariance under `BinaryTree.map` -/

section MapRelabelingInvariance

private lemma strictMonoOn_inj' {f : ℕ → ℕ} {S : Finset ℕ}
    (hf : ∀ a ∈ S, ∀ b ∈ S, a < b → f a < f b) :
    ∀ a ∈ S, ∀ b ∈ S, f a = f b → a = b := fun a ha b hb hfab ↦ by
  rcases lt_trichotomy a b with h | rfl | h
  · exact absurd hfab (ne_of_lt (hf a ha b hb h))
  · rfl
  · exact absurd hfab.symm (ne_of_lt (hf b hb a ha h))

private lemma strictMonoOn_lt_iff' {f : ℕ → ℕ} {S : Finset ℕ}
    (hf : ∀ a ∈ S, ∀ b ∈ S, a < b → f a < f b) {a b : ℕ} (ha : a ∈ S) (hb : b ∈ S) :
    f a < f b ↔ a < b := by
  refine ⟨fun hlt ↦ ?_, hf a ha b hb⟩
  rcases lt_trichotomy a b with h | rfl | h
  · exact h
  · exact absurd hlt (lt_irrefl _)
  · exact absurd hlt (not_lt_of_gt (hf b hb a ha h))

private lemma map_nil (f : ℕ → ℕ) : (BinaryTree.nil : BinaryTree ℕ).map f = .nil := rfl
private lemma map_node (f : ℕ → ℕ) (v : ℕ) (l r : BinaryTree ℕ) :
    (BinaryTree.node v l r).map f = .node (f v) (l.map f) (r.map f) := rfl
private lemma map_eq_nil_iff {f : ℕ → ℕ} {T : BinaryTree ℕ} : T.map f = .nil ↔ T = .nil := by
  cases T <;> simp [map_nil, map_node]

@[simp] theorem inorder_map (f : ℕ → ℕ) (T : BinaryTree ℕ) :
    inorder (T.map f) = (inorder T).map f := by
  induction T with | nil => simp [map_nil] | node v l r ihl ihr => simp [map_node, ihl, ihr]
@[simp] theorem preorder_map (f : ℕ → ℕ) (T : BinaryTree ℕ) :
    preorder (T.map f) = (preorder T).map f := by
  induction T with | nil => simp [map_nil] | node v l r ihl ihr => simp [map_node, ihl, ihr]
@[simp] theorem labelSet_map (f : ℕ → ℕ) (T : BinaryTree ℕ) :
    labelSet (T.map f) = (labelSet T).image f := by
  induction T with
  | nil => simp [map_nil]
  | node v l r ihl ihr => simp [map_node, ihl, ihr, Finset.image_insert, Finset.image_union]
@[simp] theorem leftArm_map (f : ℕ → ℕ) (T : BinaryTree ℕ) :
    leftArm (T.map f) = (leftArm T).map f := by
  induction T with | nil => simp [map_nil] | node v l r ihl _ => simp [map_node, ihl]
@[simp] theorem rightArm_map (f : ℕ → ℕ) (T : BinaryTree ℕ) :
    rightArm (T.map f) = (rightArm T).map f := by
  induction T with | nil => simp [map_nil] | node v l r _ ihr => simp [map_node, ihr]
@[simp] theorem larm_map (f : ℕ → ℕ) (T : BinaryTree ℕ) : larm (T.map f) = larm T := by
  simp [larm_def]
@[simp] theorem leftEdgeCount_map (f : ℕ → ℕ) (T : BinaryTree ℕ) :
    leftEdgeCount (T.map f) = leftEdgeCount T := by
  induction T with
  | nil => simp [map_nil]
  | node v l r ihl ihr => simp [map_node, map_eq_nil_iff, ihl, ihr]
@[simp] theorem leftTops_map (f : ℕ → ℕ) (T : BinaryTree ℕ) :
    leftTops (T.map f) = (leftTops T).image f := by
  induction T with
  | nil => simp [map_nil]
  | node v l r ihl ihr =>
    rw [map_node, leftTops_node, ihl, ihr, leftTops_node]
    by_cases hl : l = .nil
    · subst hl; simp [map_nil]
    · have hml : l.map f ≠ .nil := mt map_eq_nil_iff.mp hl
      simp [hl, hml, Finset.image_union]
@[simp] theorem firstTree?_map (f : ℕ → ℕ) (T : BinaryTree ℕ) :
    firstTree? (T.map f) = (firstTree? T).map f := by simp [firstTree?_def, List.getLast?_map]
@[simp] theorem lastTree?_map (f : ℕ → ℕ) (T : BinaryTree ℕ) :
    lastTree? (T.map f) = (lastTree? T).map f := by simp [lastTree?_def, List.getLast?_map]
@[simp] theorem orcStar_map (f : ℕ → ℕ) (T : BinaryTree ℕ) :
    orcStar (T.map f) = orcStar T := by
  induction T with
  | nil => simp [map_nil]
  | node v l r ihl ihr => simp [map_node, map_eq_nil_iff, ihl, ihr]

theorem maxLabel_map {f : ℕ → ℕ} {T : BinaryTree ℕ} (hT : T ≠ .nil)
    (hf : ∀ a ∈ labelSet T, ∀ b ∈ labelSet T, a < b → f a < f b) :
    maxLabel (T.map f) = f (maxLabel T) := by
  refine le_antisymm ?_ ?_
  · have hm := maxLabel_mem (T := T.map f) (mt map_eq_nil_iff.mp hT)
    rw [labelSet_map] at hm; obtain ⟨x, hx, hxf⟩ := Finset.mem_image.mp hm; rw [← hxf]
    rcases eq_or_lt_of_le (le_maxLabel hx) with rfl | hlt
    · rfl
    · exact (hf x hx (maxLabel T) (maxLabel_mem hT) hlt).le
  · refine le_maxLabel ?_; rw [labelSet_map]; exact Finset.mem_image_of_mem f (maxLabel_mem hT)

theorem isDistinctLabels_map_iff {f : ℕ → ℕ} {T : BinaryTree ℕ}
    (hf : ∀ a ∈ labelSet T, ∀ b ∈ labelSet T, a < b → f a < f b) :
    isDistinctLabels (T.map f) ↔ isDistinctLabels T := by
  simp only [isDistinctLabels_def, inorder_map]
  exact ⟨fun h ↦ h.of_map f, fun h ↦ h.map_on fun a ha b hb ↦
    strictMonoOn_inj' hf a (mem_labelSet_iff_mem_inorder.mpr ha)
      b (mem_labelSet_iff_mem_inorder.mpr hb)⟩

theorem isHeapOrdered_map_iff {f : ℕ → ℕ} {T : BinaryTree ℕ}
    (hf : ∀ a ∈ labelSet T, ∀ b ∈ labelSet T, a < b → f a < f b) :
    isHeapOrdered (T.map f) ↔ isHeapOrdered T := by
  induction T with
  | nil => simp [map_nil]
  | node v l r ihl ihr =>
    rw [map_node, isHeapOrdered_node_iff, isHeapOrdered_node_iff]
    simp only [labelSet_map, Finset.mem_image]
    rw [ihl fun a ha b hb ↦ hf a (labelSet_left_subset v l r ha) b
        (labelSet_left_subset v l r hb),
      ihr fun a ha b hb ↦ hf a (labelSet_right_subset v l r ha) b
        (labelSet_right_subset v l r hb)]
    refine and_congr ?_ (and_congr ?_ Iff.rfl)
    · exact ⟨fun h x hx ↦ (strictMonoOn_lt_iff' hf (mem_labelSet_root v l r)
          (labelSet_left_subset v l r hx)).mp (h (f x) ⟨x, hx, rfl⟩),
        fun h _ ⟨x, hx, e⟩ ↦ e ▸ hf v (mem_labelSet_root v l r) x
          (labelSet_left_subset v l r hx) (h x hx)⟩
    · exact ⟨fun h x hx ↦ (strictMonoOn_lt_iff' hf (mem_labelSet_root v l r)
          (labelSet_right_subset v l r hx)).mp (h (f x) ⟨x, hx, rfl⟩),
        fun h _ ⟨x, hx, e⟩ ↦ e ▸ hf v (mem_labelSet_root v l r) x
          (labelSet_right_subset v l r hx) (h x hx)⟩

theorem IsIncBinTree.map_image {f : ℕ → ℕ} {S : Finset ℕ} {T : BinaryTree ℕ}
    (hT : IsIncBinTree S T) (hf : ∀ a ∈ S, ∀ b ∈ S, a < b → f a < f b) :
    IsIncBinTree (S.image f) (T.map f) := by
  have hfT : ∀ a ∈ labelSet T, ∀ b ∈ labelSet T, a < b → f a < f b := hT.labelSet_eq ▸ hf
  rw [isIncBinTree_def, isDistinctLabels_map_iff hfT, isHeapOrdered_map_iff hfT,
    labelSet_map, hT.labelSet_eq]
  exact ⟨hT.distinctLabels, hT.heapOrdered, rfl⟩

theorem isIncBinTree_map_iff {f : ℕ → ℕ} {S : Finset ℕ} {T : BinaryTree ℕ}
    (hsub : labelSet T ⊆ S) (hf : ∀ a ∈ S, ∀ b ∈ S, a < b → f a < f b) :
    IsIncBinTree (S.image f) (T.map f) ↔ IsIncBinTree S T := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_image hf⟩
  have hfT : ∀ a ∈ labelSet T, ∀ b ∈ labelSet T, a < b → f a < f b :=
    fun a ha b hb ↦ hf a (hsub ha) b (hsub hb)
  rw [isIncBinTree_def, isDistinctLabels_map_iff hfT, isHeapOrdered_map_iff hfT,
    labelSet_map] at h
  have hset : labelSet T = S := Finset.Subset.antisymm hsub fun x hx ↦ by
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.mp (h.2.2.symm ▸ Finset.mem_image_of_mem f hx)
    exact strictMonoOn_inj' hf y (hsub hy) x hx hyx ▸ hy
  exact (isIncBinTree_def S T).mpr ⟨h.1, h.2.1, hset⟩

theorem theta_map {f : ℕ → ℕ} {w : List ℕ} (hnd : w.Nodup)
    (hf : ∀ a ∈ w, ∀ b ∈ w, a < b → f a < f b) :
    theta (w.map f) = (theta w).map f := by
  have hT : IsIncBinTree w.toFinset (theta w) := isIncBinTree_theta_iff.mpr ⟨hnd, rfl⟩
  have hTm : IsIncBinTree (w.toFinset.image f) ((theta w).map f) :=
    hT.map_image fun a ha b hb ↦ hf a (List.mem_toFinset.mp ha) b (List.mem_toFinset.mp hb)
  have hin : inorder ((theta w).map f) = w.map f := by simp
  rw [← hin, hTm.theta_inorder]

theorem isJacobiSubtree_map_iff (f : ℕ → ℕ) (T : BinaryTree ℕ) :
    IsJacobiSubtree (T.map f) ↔ IsJacobiSubtree T := by
  induction T with | nil => simp [map_nil] | node v l r ihl ihr => simp [map_node, ihl, ihr]

theorem IsJacobiTree.map_image {f : ℕ → ℕ} {S : Finset ℕ} {T : BinaryTree ℕ}
    (hT : IsJacobiTree S T) (hf : ∀ a ∈ S, ∀ b ∈ S, a < b → f a < f b) :
    IsJacobiTree (S.image f) (T.map f) :=
  ⟨hT.incBinTree.map_image hf, (isJacobiSubtree_map_iff f T).mpr hT.subtree⟩

theorem isJacobiTree_map_iff {f : ℕ → ℕ} {S : Finset ℕ} {T : BinaryTree ℕ}
    (hsub : labelSet T ⊆ S) (hf : ∀ a ∈ S, ∀ b ∈ S, a < b → f a < f b) :
    IsJacobiTree (S.image f) (T.map f) ↔ IsJacobiTree S T := by
  rw [isJacobiTree_def, isJacobiTree_def, isIncBinTree_map_iff hsub hf, isJacobiSubtree_map_iff]

theorem isAndreNodeWith_map_iff {f : ℕ → ℕ} {rel : ℕ → ℕ → Prop} {T : BinaryTree ℕ}
    (hrel : ∀ a ∈ labelSet T, ∀ b ∈ labelSet T, rel (f a) (f b) ↔ rel a b) :
    IsAndreNodeWith rel (T.map f) ↔ IsAndreNodeWith rel T := by
  cases T with
  | nil => simp [map_nil]
  | node v l r =>
    rw [map_node, isAndreNodeWith_node_iff, isAndreNodeWith_node_iff]
    simp only [ne_eq, map_eq_nil_iff, labelSet_map, Finset.mem_image]
    refine or_congr Iff.rfl (and_congr Iff.rfl ⟨fun h a ha ↦ ?_, ?_⟩)
    · obtain ⟨_, ⟨b, hb, rfl⟩, hr⟩ := h (f a) ⟨a, ha, rfl⟩
      exact ⟨b, hb, (hrel a (labelSet_left_subset v l r ha) b
        (labelSet_right_subset v l r hb)).mp hr⟩
    · rintro h _ ⟨a, ha, rfl⟩
      obtain ⟨b, hb, hr⟩ := h a ha
      exact ⟨f b, ⟨b, hb, rfl⟩, (hrel a (labelSet_left_subset v l r ha) b
        (labelSet_right_subset v l r hb)).mpr hr⟩

theorem isAndreSubtreeWith_map_iff {f : ℕ → ℕ} {rel : ℕ → ℕ → Prop} {T : BinaryTree ℕ}
    (hrel : ∀ a ∈ labelSet T, ∀ b ∈ labelSet T, rel (f a) (f b) ↔ rel a b) :
    IsAndreSubtreeWith rel (T.map f) ↔ IsAndreSubtreeWith rel T := by
  induction T with
  | nil => simp [map_nil]
  | node v l r ihl ihr =>
    rw [map_node, isAndreSubtreeWith_node_iff, isAndreSubtreeWith_node_iff, ← map_node f v l r,
      isAndreNodeWith_map_iff hrel,
      ihl fun a ha b hb ↦ hrel a (labelSet_left_subset v l r ha) b
        (labelSet_left_subset v l r hb),
      ihr fun a ha b hb ↦ hrel a (labelSet_right_subset v l r ha) b
        (labelSet_right_subset v l r hb)]

theorem isAndreINode_map_iff {f : ℕ → ℕ} {T : BinaryTree ℕ}
    (hf : ∀ a ∈ labelSet T, ∀ b ∈ labelSet T, a < b → f a < f b) :
    IsAndreINode (T.map f) ↔ IsAndreINode T := by
  rw [isAndreINode_def, isAndreINode_def]
  exact isAndreNodeWith_map_iff fun a ha b hb ↦ strictMonoOn_lt_iff' hf ha hb
theorem isAndreISubtree_map_iff {f : ℕ → ℕ} {T : BinaryTree ℕ}
    (hf : ∀ a ∈ labelSet T, ∀ b ∈ labelSet T, a < b → f a < f b) :
    IsAndreISubtree (T.map f) ↔ IsAndreISubtree T := by
  rw [isAndreISubtree_def, isAndreISubtree_def]
  exact isAndreSubtreeWith_map_iff fun a ha b hb ↦ strictMonoOn_lt_iff' hf ha hb
theorem IsAndreITree.map_image {f : ℕ → ℕ} {S : Finset ℕ} {T : BinaryTree ℕ}
    (hT : IsAndreITree S T) (hf : ∀ a ∈ S, ∀ b ∈ S, a < b → f a < f b) :
    IsAndreITree (S.image f) (T.map f) :=
  ⟨hT.incBinTree.map_image hf,
    (isAndreISubtree_map_iff (hT.incBinTree.labelSet_eq ▸ hf)).mpr hT.subtree⟩
theorem isAndreITree_map_iff {f : ℕ → ℕ} {S : Finset ℕ} {T : BinaryTree ℕ}
    (hsub : labelSet T ⊆ S) (hf : ∀ a ∈ S, ∀ b ∈ S, a < b → f a < f b) :
    IsAndreITree (S.image f) (T.map f) ↔ IsAndreITree S T := by
  rw [isAndreITree_def, isAndreITree_def, isIncBinTree_map_iff hsub hf,
    isAndreISubtree_map_iff fun a ha b hb ↦ hf a (hsub ha) b (hsub hb)]

theorem isAndreIINode_map_iff {f : ℕ → ℕ} {T : BinaryTree ℕ}
    (hf : ∀ a ∈ labelSet T, ∀ b ∈ labelSet T, a < b → f a < f b) :
    IsAndreIINode (T.map f) ↔ IsAndreIINode T := by
  rw [isAndreIINode_def, isAndreIINode_def]
  exact isAndreNodeWith_map_iff fun a ha b hb ↦ strictMonoOn_lt_iff' hf hb ha
theorem isAndreIISubtree_map_iff {f : ℕ → ℕ} {T : BinaryTree ℕ}
    (hf : ∀ a ∈ labelSet T, ∀ b ∈ labelSet T, a < b → f a < f b) :
    IsAndreIISubtree (T.map f) ↔ IsAndreIISubtree T := by
  rw [isAndreIISubtree_def, isAndreIISubtree_def]
  exact isAndreSubtreeWith_map_iff fun a ha b hb ↦ strictMonoOn_lt_iff' hf hb ha
theorem IsAndreIITree.map_image {f : ℕ → ℕ} {S : Finset ℕ} {T : BinaryTree ℕ}
    (hT : IsAndreIITree S T) (hf : ∀ a ∈ S, ∀ b ∈ S, a < b → f a < f b) :
    IsAndreIITree (S.image f) (T.map f) :=
  ⟨hT.incBinTree.map_image hf,
    (isAndreIISubtree_map_iff (hT.incBinTree.labelSet_eq ▸ hf)).mpr hT.subtree⟩
theorem isAndreIITree_map_iff {f : ℕ → ℕ} {S : Finset ℕ} {T : BinaryTree ℕ}
    (hsub : labelSet T ⊆ S) (hf : ∀ a ∈ S, ∀ b ∈ S, a < b → f a < f b) :
    IsAndreIITree (S.image f) (T.map f) ↔ IsAndreIITree S T := by
  rw [isAndreIITree_def, isAndreIITree_def, isIncBinTree_map_iff hsub hf,
    isAndreIISubtree_map_iff fun a ha b hb ↦ hf a (hsub ha) b (hsub hb)]

theorem isSimsunSubtree_map_iff {f : ℕ → ℕ} {T : BinaryTree ℕ}
    (hf : ∀ a ∈ labelSet T, ∀ b ∈ labelSet T, a < b → f a < f b) :
    IsSimsunSubtree (T.map f) ↔ IsSimsunSubtree T := by
  induction T with
  | nil => simp [map_nil]
  | node v l r _ ihr =>
    rw [map_node, isSimsunSubtree_node_iff, isSimsunSubtree_node_iff,
      isAndreIISubtree_map_iff fun a ha b hb ↦
        hf a (labelSet_left_subset v l r ha) b (labelSet_left_subset v l r hb),
      ihr fun a ha b hb ↦
        hf a (labelSet_right_subset v l r ha) b (labelSet_right_subset v l r hb)]

theorem isSimsunTree_map_iff {f : ℕ → ℕ} {n m : ℕ} {T : BinaryTree ℕ}
    (hsub : labelSet T ⊆ posRange n)
    (hf : ∀ a ∈ posRange n, ∀ b ∈ posRange n, a < b → f a < f b)
    (him : (posRange n).image f = posRange m) :
    IsSimsunTree m (T.map f) ↔ IsSimsunTree n T := by
  rw [isSimsunTree_def, isSimsunTree_def, ← him, isIncBinTree_map_iff hsub hf,
    isSimsunSubtree_map_iff fun a ha b hb ↦ hf a (hsub ha) b (hsub hb)]

theorem IsJacobiTree.map_orderTransfer {S U : Finset ℕ} {T : BinaryTree ℕ}
    (hcard : S.card = U.card) (hT : IsJacobiTree S T) :
    IsJacobiTree U (T.map (orderTransfer S U hcard)) := by
  simpa only [orderTransfer_image hcard] using hT.map_image (orderTransfer_strictMono hcard)
theorem IsAndreITree.map_orderTransfer {S U : Finset ℕ} {T : BinaryTree ℕ}
    (hcard : S.card = U.card) (hT : IsAndreITree S T) :
    IsAndreITree U (T.map (orderTransfer S U hcard)) := by
  simpa only [orderTransfer_image hcard] using hT.map_image (orderTransfer_strictMono hcard)
theorem IsAndreIITree.map_orderTransfer {S U : Finset ℕ} {T : BinaryTree ℕ}
    (hcard : S.card = U.card) (hT : IsAndreIITree S T) :
    IsAndreIITree U (T.map (orderTransfer S U hcard)) := by
  simpa only [orderTransfer_image hcard] using hT.map_image (orderTransfer_strictMono hcard)

end MapRelabelingInvariance

/-! ### 5. The three `theta` bijections (`lem-theta`, `lem-theta-andre2`, `lem-theta-simsun`) -/

section ThetaBijections

theorem IsAndreITree.inorder_mem {S : Finset ℕ} {T : BinaryTree ℕ} (h : IsAndreITree S T) :
    inorder T ∈ andreIPerms S :=
  isAndreITree_theta_iff.mp (by rw [h.incBinTree.theta_inorder]; exact h)

/-- Lemma `thm-theta`: `theta` induces a bijection between André I permutations and André I
trees on any `S : Finset ℕ`, mapping `(desbot, first?)` to `(leftTops, firstTree?)`. -/
def lem_theta_andre1 (S : Finset ℕ) :
    { w : List ℕ // w ∈ andreIPerms S } ≃ { T : BinaryTree ℕ // IsAndreITree S T } where
  toFun := fun w ↦ ⟨theta w.1, isAndreITree_theta_iff.mpr w.2⟩
  invFun := fun T ↦ ⟨inorder T.1, T.2.inorder_mem⟩
  left_inv := fun w ↦ Subtype.ext (inorder_theta w.1)
  right_inv := fun T ↦ Subtype.ext T.2.incBinTree.theta_inorder

@[simp] theorem lem_theta_andre1_apply_coe (S : Finset ℕ)
    (w : { w : List ℕ // w ∈ andreIPerms S }) :
    (lem_theta_andre1 S w).1 = theta w.1 := by rw [lem_theta_andre1]; rfl
@[simp] theorem lem_theta_andre1_symm_apply_coe (S : Finset ℕ)
    (T : { T : BinaryTree ℕ // IsAndreITree S T }) :
    ((lem_theta_andre1 S).symm T).1 = inorder T.1 := by rw [lem_theta_andre1]; rfl

theorem lem_theta_andre1_stats (S : Finset ℕ) (w : { w : List ℕ // w ∈ andreIPerms S }) :
    leftTops (lem_theta_andre1 S w).1 = desbot w.1 ∧
      firstTree? (lem_theta_andre1 S w).1 = first? w.1 ∧
      leftEdgeCount (lem_theta_andre1 S w).1 = des w.1 := by
  have hnd : w.1.Nodup := (mem_andreIPerms_iff.mp w.2).1.1
  exact ⟨(desbot_eq_leftTops_theta hnd).symm, firstTree?_theta w.1,
    (des_eq_leftEdgeCount_theta hnd).symm⟩
theorem lem_theta_andre1_eq_desbot_first? (S : Finset ℕ)
    (w : { w : List ℕ // w ∈ andreIPerms S }) :
    (leftTops (lem_theta_andre1 S w).1, firstTree? (lem_theta_andre1 S w).1) =
      (desbot w.1, first? w.1) :=
  Prod.ext (lem_theta_andre1_stats S w).1 (lem_theta_andre1_stats S w).2.1
theorem card_andreIPerms_eq_card_andreITrees (S : Finset ℕ) :
    (andreIPerms S).card = (andreITrees S).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr ((lem_theta_andre1 S).trans
    (Equiv.subtypeEquivRight fun _ ↦ mem_andreITrees_iff.symm))

theorem IsAndreIITree.inorder_mem {S : Finset ℕ} {T : BinaryTree ℕ} (h : IsAndreIITree S T) :
    inorder T ∈ andreIIPerms S :=
  isAndreIITree_theta_iff.mp (by rw [h.incBinTree.theta_inorder]; exact h)

/-- Lemma `lem-theta-andre2`: `theta` induces a bijection between André II permutations and
André II trees on any `S : Finset ℕ`, preserving `last?` and `des` as `lastTree?` and
`leftEdgeCount`. -/
def lem_theta_andre2 (S : Finset ℕ) :
    { w : List ℕ // w ∈ andreIIPerms S } ≃ { T : BinaryTree ℕ // IsAndreIITree S T } where
  toFun := fun w ↦ ⟨theta w.1, isAndreIITree_theta_iff.mpr w.2⟩
  invFun := fun T ↦ ⟨inorder T.1, T.2.inorder_mem⟩
  left_inv := fun w ↦ Subtype.ext (inorder_theta w.1)
  right_inv := fun T ↦ Subtype.ext T.2.incBinTree.theta_inorder

@[simp] theorem lem_theta_andre2_apply_coe (S : Finset ℕ)
    (w : { w : List ℕ // w ∈ andreIIPerms S }) :
    (lem_theta_andre2 S w).1 = theta w.1 := by rw [lem_theta_andre2]; rfl
@[simp] theorem lem_theta_andre2_symm_apply_coe (S : Finset ℕ)
    (T : { T : BinaryTree ℕ // IsAndreIITree S T }) :
    ((lem_theta_andre2 S).symm T).1 = inorder T.1 := by rw [lem_theta_andre2]; rfl

theorem lem_theta_andre2_stats (S : Finset ℕ) (w : { w : List ℕ // w ∈ andreIIPerms S }) :
    lastTree? (lem_theta_andre2 S w).1 = last? w.1 ∧
      leftEdgeCount (lem_theta_andre2 S w).1 = des w.1 := by
  have hnd : w.1.Nodup := (mem_andreIIPerms_iff.mp w.2).1.1
  exact ⟨lastTree?_theta w.1, (des_eq_leftEdgeCount_theta hnd).symm⟩
theorem card_andreIIPerms_eq_card_andreIITrees (S : Finset ℕ) :
    (andreIIPerms S).card = (andreIITrees S).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr ((lem_theta_andre2 S).trans
    (Equiv.subtypeEquivRight fun _ ↦ mem_andreIITrees_iff.symm))

private lemma hasNoDoubleDescent_cons3 (a b c : ℕ) (rest : List ℕ) :
    hasNoDoubleDescent (a :: b :: c :: rest) ↔
      ¬ (b < a ∧ c < b) ∧ hasNoDoubleDescent (b :: c :: rest) := Iff.rfl

private lemma hasNoDoubleDescent_cons_cons_of_lt {c b : ℕ} {bs : List ℕ} (hcb : c < b) :
    hasNoDoubleDescent (c :: b :: bs) ↔ hasNoDoubleDescent (b :: bs) := by
  cases bs with
  | nil => simp
  | cons d ds => rw [hasNoDoubleDescent_cons3]; simp [not_lt_of_gt hcb]

private lemma hasNoDoubleDescent_append_singleton_cons :
    ∀ {α : List ℕ} {c b : ℕ} {bs : List ℕ}, c < b →
      (hasNoDoubleDescent (α ++ [c] ++ b :: bs) ↔
        hasNoDoubleDescent (α ++ [c]) ∧ hasNoDoubleDescent (b :: bs))
  | [], _, _, _, hcb => by simp [hasNoDoubleDescent_cons_cons_of_lt hcb]
  | [a], c, b, bs, hcb => by
    simp only [List.cons_append, List.nil_append]
    rw [hasNoDoubleDescent_cons3, hasNoDoubleDescent_cons_cons_of_lt hcb]
    simp [not_lt_of_gt hcb]
  | [a, a2], c, b, bs, hcb => by
    simp only [List.cons_append, List.nil_append]
    rw [hasNoDoubleDescent_cons3 a a2 c (b :: bs), hasNoDoubleDescent_cons3 a2 c b bs,
      hasNoDoubleDescent_cons_cons_of_lt hcb, hasNoDoubleDescent_cons3 a a2 c []]
    simp [not_lt_of_gt hcb]
  | a :: a2 :: a3 :: t, c, b, bs, hcb => by
    have ih := @hasNoDoubleDescent_append_singleton_cons (a2 :: a3 :: t) c b bs hcb
    simp only [List.cons_append] at ih ⊢
    rw [hasNoDoubleDescent_cons3, hasNoDoubleDescent_cons3, ih, and_assoc]

private lemma hasNoDoubleDescent_append_pair_iff :
    ∀ {α : List ℕ} {c m : ℕ}, (∀ a ∈ α, c < a) → m < c →
      (hasNoDoubleDescent (α ++ [c, m]) ↔ α = [])
  | [], _, _, _, _ => by simp
  | [a], c, m, ha, hmc => by simp [hasNoDoubleDescent_cons3, ha a List.mem_cons_self, hmc]
  | [a, b], c, m, ha, hmc => by
    simp [hasNoDoubleDescent_cons3, ha b (List.mem_cons_of_mem a List.mem_cons_self), hmc]
  | a :: b :: d :: ds, c, m, ha, hmc => by
    have ih := hasNoDoubleDescent_append_pair_iff (α := b :: d :: ds)
      (fun x hx ↦ ha x (List.mem_cons_of_mem a hx)) hmc
    simp only [List.cons_append] at ih ⊢
    rw [hasNoDoubleDescent_cons3]
    exact ⟨fun h ↦ absurd (ih.mp h.2) (List.cons_ne_nil b _), fun h ↦ by simp at h⟩

private lemma filter_le_eq_nil_of_forall_lt {l : List ℕ} {k : ℕ} (hk : ∀ x ∈ l, k < x) :
    l.filter (· ≤ k) = [] :=
  List.filter_eq_nil_iff.mpr fun x hx ↦ by simpa [decide_eq_true_eq] using not_le_of_gt (hk x hx)

private lemma filter_left_eq_nil_of_rel {α β : List ℕ} {k : ℕ}
    (hrel : ∀ a ∈ α, ∃ b ∈ β, b < a) (hβf : β.filter (· ≤ k) = []) :
    α.filter (· ≤ k) = [] :=
  List.filter_eq_nil_iff.mpr fun a ha' ↦ by
    obtain ⟨b, hb', hba⟩ := hrel a ha'
    have hkb : k < b := by
      by_contra hle; rw [not_lt] at hle
      have hm' : b ∈ β.filter (· ≤ k) := List.mem_filter.mpr ⟨hb', by simpa using hle⟩
      rw [hβf] at hm'; simp at hm'
    simpa [decide_eq_true_eq] using not_le_of_gt (lt_trans hkb hba)

private lemma hasNoDoubleDescent_filter_split_iff {α β tail : List ℕ} {c k : ℕ}
    (ha : ∀ a ∈ α, c < a) (hb : ∀ b ∈ β, c < b) (ht : tail.length ≤ 1)
    (himp : tail ≠ [] → β.filter (· ≤ k) = [] → α.filter (· ≤ k) = []) :
    hasNoDoubleDescent ((α ++ [c] ++ β).filter (· ≤ k) ++ tail) ↔
      hasNoDoubleDescent (α.filter (· ≤ k) ++ [c]) ∧
        hasNoDoubleDescent (β.filter (· ≤ k) ++ tail) := by
  have hdt : hasNoDoubleDescent tail := by
    rcases tail with _ | ⟨x, _ | ⟨y, ys⟩⟩ <;> simp at ht ⊢
  by_cases hck : c ≤ k
  · rw [List.filter_append, List.filter_append, show [c].filter (· ≤ k) = [c] by simp [hck]]
    cases hβf : β.filter (· ≤ k) with
    | nil =>
      cases tail with
      | nil => simp
      | cons t ts =>
        cases ts with
        | nil => rw [himp (List.cons_ne_nil t []) hβf]; simp
        | cons _ _ => simp at ht
    | cons b bs =>
      have hb' : b ∈ β := (List.mem_filter.mp (hβf ▸ List.mem_cons_self)).1
      rw [List.append_assoc]; simp only [List.cons_append]
      rw [hasNoDoubleDescent_append_singleton_cons (hb b hb')]
  · have hlt : k < c := lt_of_not_ge hck
    rw [filter_le_eq_nil_of_forall_lt fun x hx ↦ by
        simp only [List.mem_append, List.mem_singleton] at hx
        rcases hx with (hx | rfl) | hx
        · exact lt_trans hlt (ha x hx)
        · exact hlt
        · exact lt_trans hlt (hb x hx),
      filter_le_eq_nil_of_forall_lt fun a ha' ↦ lt_trans hlt (ha a ha'),
      filter_le_eq_nil_of_forall_lt fun b hb' ↦ lt_trans hlt (hb b hb')]
    simp [hdt]

private lemma forall_hasNoDoubleDescent_filter_append_singleton_iff :
    ∀ {u : List ℕ}, u.Nodup → ∀ {m : ℕ}, (∀ x ∈ u, m < x) →
      ((∀ k : ℕ, hasNoDoubleDescent (u.filter (· ≤ k) ++ [m])) ↔ IsAndreIIPerm u) := by
  intro u
  induction hn : u.length using Nat.strong_induction_on generalizing u with
  | ind n ih =>
    intro hnd m hm; subst hn
    cases u with
    | nil => simp
    | cons u0 ut =>
      cases ut with
      | nil =>
        simp only [isAndreIIPerm_singleton, iff_true]; intro k
        by_cases hk : u0 ≤ k <;> simp [hk]
      | cons u1 us =>
        let w := u0 :: u1 :: us
        have hge2 : 2 ≤ w.length := by simp [w]
        have hu : w ≠ [] := by simp [w]
        let p := splitMin w hu
        have happ : w = p.1 ++ [p.2.1] ++ p.2.2 := (splitMin_append w hu).symm
        have ha : ∀ a ∈ p.1, p.2.1 < a := fun _ ha' ↦ splitMin_lt_left hu ha'
        have hb : ∀ b ∈ p.2.2, p.2.1 < b := fun _ hb' ↦ splitMin_lt_right hu hnd hb'
        have hmc : m < p.2.1 := hm p.2.1 (splitMin_min_mem w hu)
        have hnd1 := splitMin_nodup_left hu hnd
        have hnd2 := splitMin_nodup_right hu hnd
        have hm2 : ∀ b ∈ p.2.2, m < b := fun b hb' ↦ hm b (by change b ∈ w; rw [happ]; simp [hb'])
        change (∀ k : ℕ, hasNoDoubleDescent (w.filter (· ≤ k) ++ [m])) ↔ IsAndreIIPerm w
        rw [isAndreIIPerm_split_iff hge2 hnd happ ha hb]
        constructor
        · intro hall
          have hrel : ∀ a ∈ p.1, ∃ b ∈ p.2.2, b < a := fun a ha' ↦ by
            by_contra hnone; push Not at hnone
            have hlt2 : ∀ b ∈ p.2.2, a < b := fun b hb' ↦ lt_of_le_of_ne (hnone b hb') fun e ↦ by
              subst e; have h2 := hnd
              rw [show u0 :: u1 :: us = p.1 ++ [p.2.1] ++ p.2.2 from happ, List.append_assoc,
                List.singleton_append, List.nodup_append] at h2
              exact h2.2.2 a ha' a (List.mem_cons_of_mem p.2.1 hb') rfl
            have hdd := hall a
            rw [happ, List.filter_append, List.filter_append,
              show [p.2.1].filter (· ≤ a) = [p.2.1] by simp [(ha a ha').le],
              filter_le_eq_nil_of_forall_lt hlt2, List.append_nil, List.append_assoc,
              List.singleton_append] at hdd
            have hemp := (hasNoDoubleDescent_append_pair_iff
              (fun x hx ↦ ha x (List.mem_filter.mp hx).1) hmc).mp hdd
            have hmem : a ∈ p.1.filter (· ≤ a) := List.mem_filter.mpr ⟨ha', by simp⟩
            rw [hemp] at hmem; simp at hmem
          have hβne : p.2.2 ≠ [] := by
            by_cases hα0 : p.1 = []
            · intro hβ0; rw [hα0, hβ0] at happ
              have hlen := congrArg List.length happ; simp at hlen; omega
            · obtain ⟨a, ha'⟩ := List.exists_mem_of_ne_nil p.1 hα0
              obtain ⟨b, hb', _⟩ := hrel a ha'; exact List.ne_nil_of_mem hb'
          have hsp : ∀ k : ℕ,
              hasNoDoubleDescent (p.1.filter (· ≤ k) ++ [p.2.1]) ∧
                hasNoDoubleDescent (p.2.2.filter (· ≤ k) ++ [m]) := fun k ↦
            (hasNoDoubleDescent_filter_split_iff ha hb (by simp)
              (fun _ ↦ filter_left_eq_nil_of_rel hrel)).mp (happ ▸ hall k)
          exact ⟨(ih _ (splitMin_length_left_lt w hu) rfl hnd1 ha).mp fun k ↦ (hsp k).1,
            (ih _ (splitMin_length_right_lt w hu) rfl hnd2 hm2).mp fun k ↦ (hsp k).2,
            hβne, hrel⟩
        · rintro ⟨hα, hβ, _, hrel⟩ k; rw [happ]
          exact (hasNoDoubleDescent_filter_split_iff ha hb (by simp)
            (fun _ ↦ filter_left_eq_nil_of_rel hrel)).mpr
            ⟨(ih _ (splitMin_length_left_lt w hu) rfl hnd1 ha).mpr hα k,
              (ih _ (splitMin_length_right_lt w hu) rfl hnd2 hm2).mpr hβ k⟩

theorem isSimsunSubtree_theta_iff :
    ∀ {w : List ℕ}, w.Nodup →
      (IsSimsunSubtree (theta w) ↔ ∀ k : ℕ, hasNoDoubleDescent (w.filter (· ≤ k))) := by
  intro w
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    intro hnd; subst hn; by_cases hw : w = []
    · subst hw; simp
    · let p := splitMin w hw
      have happ : w = p.1 ++ [p.2.1] ++ p.2.2 := (splitMin_append w hw).symm
      have ha : ∀ a ∈ p.1, p.2.1 < a := fun _ ha' ↦ splitMin_lt_left hw ha'
      have hb : ∀ b ∈ p.2.2, p.2.1 < b := fun _ hb' ↦ splitMin_lt_right hw hnd hb'
      rw [theta_ne_nil hw]; dsimp only
      rw [isSimsunSubtree_node_iff, isAndreIISubtree_theta_iff (splitMin_nodup_left hw hnd),
        ← forall_hasNoDoubleDescent_filter_append_singleton_iff (splitMin_nodup_left hw hnd) ha,
        ih _ (splitMin_length_right_lt w hw) rfl (splitMin_nodup_right hw hnd)]
      have hiff : ∀ k : ℕ,
          hasNoDoubleDescent (w.filter (· ≤ k)) ↔
            hasNoDoubleDescent (p.1.filter (· ≤ k) ++ [p.2.1]) ∧
              hasNoDoubleDescent (p.2.2.filter (· ≤ k)) := fun k ↦ by
        conv_lhs => rw [← List.append_nil (w.filter (· ≤ k)), happ]
        simpa only [List.append_nil] using
          hasNoDoubleDescent_filter_split_iff (tail := []) ha hb (by simp) fun h ↦ absurd rfl h
      exact ⟨fun ⟨h1, h2⟩ k ↦ (hiff k).mpr ⟨h1 k, h2 k⟩,
        fun hall ↦ ⟨fun k ↦ ((hiff k).mp (hall k)).1, fun k ↦ ((hiff k).mp (hall k)).2⟩⟩

@[simp, grind =] theorem isSimsunTree_theta_iff {n : ℕ} {w : List ℕ} :
    IsSimsunTree n (theta w) ↔ w ∈ simsunPerms n := by
  rw [isSimsunTree_def, isIncBinTree_theta_iff, mem_simsunPerms_iff, isSimsunPerm_def]
  refine ⟨fun ⟨hp, hsub⟩ ↦ ⟨hp, fun k _ _ ↦ (isSimsunSubtree_theta_iff hp.1).mp hsub k⟩,
    fun ⟨hp, hsim⟩ ↦ ⟨hp, (isSimsunSubtree_theta_iff hp.1).mpr fun k ↦ ?_⟩⟩
  by_cases hk0 : k = 0
  · subst hk0
    rw [filter_le_eq_nil_of_forall_lt fun x hx ↦ (mem_posRange_iff.mp ((hp.mem_iff x).mp hx)).1]
    simp
  · by_cases hkn : k ≤ n
    · exact hsim k (Nat.pos_of_ne_zero hk0) hkn
    · have hfilt : w.filter (· ≤ k) = w := List.filter_eq_self.mpr fun x hx ↦ by
        simp [le_trans (mem_posRange_iff.mp ((hp.mem_iff x).mp hx)).2 (Nat.le_of_not_ge hkn)]
      by_cases hn0 : n = 0
      · subst hn0; have hnil : w = [] := List.eq_nil_of_length_eq_zero
          (by simpa using hp.length_eq)
        subst hnil; simp
      · have hfn : w.filter (· ≤ n) = w := List.filter_eq_self.mpr fun x hx ↦ by
          simp [(mem_posRange_iff.mp ((hp.mem_iff x).mp hx)).2]
        rw [hfilt, ← hfn]; exact hsim n (Nat.pos_of_ne_zero hn0) le_rfl

theorem IsSimsunTree.inorder_mem {n : ℕ} {T : BinaryTree ℕ} (h : IsSimsunTree n T) :
    inorder T ∈ simsunPerms n :=
  isSimsunTree_theta_iff.mp (by rw [h.incBinTree.theta_inorder]; exact h)

/-- Lemma `lem-theta-simsun`: `theta` restricts to a bijection between Simsun permutations
`\mathcal{RS}_n` and Simsun trees `\mathsf{ST}_n`, preserving `last?` and `des` as `lastTree?`
and `leftEdgeCount`. -/
def lem_theta_simsun (n : ℕ) :
    { w : List ℕ // w ∈ simsunPerms n } ≃ { T : BinaryTree ℕ // IsSimsunTree n T } where
  toFun := fun w ↦ ⟨theta w.1, isSimsunTree_theta_iff.mpr w.2⟩
  invFun := fun T ↦ ⟨inorder T.1, T.2.inorder_mem⟩
  left_inv := fun w ↦ Subtype.ext (inorder_theta w.1)
  right_inv := fun T ↦ Subtype.ext T.2.incBinTree.theta_inorder

@[simp] theorem lem_theta_simsun_apply_coe (n : ℕ)
    (w : { w : List ℕ // w ∈ simsunPerms n }) :
    (lem_theta_simsun n w).1 = theta w.1 := by rw [lem_theta_simsun]; rfl
@[simp] theorem lem_theta_simsun_symm_apply_coe (n : ℕ)
    (T : { T : BinaryTree ℕ // IsSimsunTree n T }) :
    ((lem_theta_simsun n).symm T).1 = inorder T.1 := by rw [lem_theta_simsun]; rfl

theorem lem_theta_simsun_stats (n : ℕ) (w : { w : List ℕ // w ∈ simsunPerms n }) :
    lastTree? (lem_theta_simsun n w).1 = last? w.1 ∧
      leftEdgeCount (lem_theta_simsun n w).1 = des w.1 := by
  have hnd : w.1.Nodup := (mem_simsunPerms_iff.mp w.2).1.1
  exact ⟨lastTree?_theta w.1, (des_eq_leftEdgeCount_theta hnd).symm⟩
theorem card_simsunPerms_eq_card_simsunTrees (n : ℕ) :
    (simsunPerms n).card = (simsunTrees n).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr ((lem_theta_simsun n).trans
    (Equiv.subtypeEquivRight fun _ ↦ mem_simsunTrees_iff.symm))

end ThetaBijections

/-! ### 6. Concrete verification checks for Figures 3 and 6 -/

section ConcreteFigureChecks

/-- The left Jacobi tree `T` on `{1, ..., 19}` in compiled Figure 3
(`fig:increasing-binary-tree-19-reference-proportion`). -/
@[expose] def fig2LeftTree : BinaryTree ℕ :=
  .node 1
    (.node 2
      (.node 4
        (.node 5
          (.node 12 .nil (.node 16 .nil .nil))
          (.node 13
            (.node 15 .nil (.node 19 .nil .nil))
            (.node 17 .nil (.node 18 .nil .nil))))
        (.node 6
          (.node 9 .nil (.node 10 (.node 11 .nil (.node 14 .nil .nil)) .nil))
          .nil))
      (.node 3 .nil .nil))
    (.node 7 .nil (.node 8 .nil .nil))

/-- The right André I tree `T'` on `{1, ..., 19}` in compiled Figure 3
(`fig:increasing-binary-tree-19-reference-proportion`). -/
@[expose] def fig2RightTree : BinaryTree ℕ :=
  .node 1
    (.node 5
      (.node 12 .nil (.node 16 .nil .nil))
      (.node 17 .nil (.node 18 .nil .nil)))
    (.node 2
      (.node 3 .nil .nil)
      (.node 4
        (.node 6
          (.node 9 .nil .nil)
          (.node 10 (.node 11 .nil .nil) (.node 14 .nil .nil)))
        (.node 7 .nil
          (.node 8 .nil (.node 13 (.node 15 .nil .nil) (.node 19 .nil .nil))))))

/-- Exact verification of compiled Figure 3 (`fig2LeftTree` and `fig2RightTree`) statistics and
classes. -/
theorem fig2_checks :
    IsJacobiTree (posRange 19) fig2LeftTree ∧
      leftArm fig2LeftTree = [1, 2, 4, 5, 12] ∧
      rightArm fig2LeftTree = [1, 7, 8] ∧
      larm fig2LeftTree = 5 ∧
      orcStar fig2LeftTree = 0 ∧
      leftTops fig2LeftTree = {1, 2, 4, 5, 6, 10, 13} ∧
      firstTree? fig2LeftTree = some 12 ∧
      leftEdgeCount fig2LeftTree = 7 ∧
      maxLabel fig2LeftTree = 19 ∧
      IsAndreITree (posRange 19) fig2RightTree ∧
      larm fig2RightTree = 3 ∧
      orcStar fig2RightTree = 6 ∧
      leftTops fig2RightTree = {1, 2, 4, 5, 6, 10, 13} ∧
      firstTree? fig2RightTree = some 12 ∧
      leftEdgeCount fig2RightTree = 7 := by decide

/-- Exact correspondence with `theta` for compiled Figure 3 right tree `T'`. -/
theorem fig2RightTree_eq_theta :
    fig2RightTree =
      theta [12, 16, 5, 17, 18, 1, 3, 2, 9, 6, 11, 10, 14, 4, 7, 8, 15, 13, 19] := by
  have h1 : IsIncBinTree (posRange 19) fig2RightTree := by decide
  have h2 : inorder fig2RightTree =
      [12, 16, 5, 17, 18, 1, 3, 2, 9, 6, 11, 10, 14, 4, 7, 8, 15, 13, 19] := by decide
  rw [← h2, h1.theta_inorder]

/-- The left André II tree on `{0, 1, ..., 9}` in compiled Figure 6 (`fig:tree-psi`). -/
@[expose] def fig3LeftTree : BinaryTree ℕ :=
  .node 0
    (.node 2 (.node 8 .nil (.node 9 .nil .nil)) (.node 7 .nil .nil))
    (.node 1 (.node 4 .nil .nil) (.node 3 (.node 6 .nil .nil) (.node 5 .nil .nil)))

/-- The right Simsun tree on `{1, ..., 9}` in compiled Figure 6 (`fig:tree-psi`). -/
@[expose] def fig3RightTree : BinaryTree ℕ :=
  .node 1
    (.node 2 (.node 8 .nil (.node 9 .nil .nil)) (.node 7 .nil .nil))
    (.node 3 (.node 4 .nil .nil) (.node 5 (.node 6 .nil .nil) .nil))

/-- Exact verification of compiled Figure 6 (`fig3LeftTree` and `fig3RightTree`) statistics and
classes. -/
theorem fig3_checks :
    IsAndreIITree (insert 0 (posRange 9)) fig3LeftTree ∧
      leftEdgeCount fig3LeftTree = 4 ∧
      lastTree? fig3LeftTree = some 5 ∧
      IsSimsunTree 9 fig3RightTree ∧
      leftEdgeCount fig3RightTree = 4 ∧
      lastTree? fig3RightTree = some 5 ∧
      fig3RightTree = theta [8, 9, 2, 7, 1, 4, 3, 6, 5] := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  have h1 : IsIncBinTree (posRange 9) fig3RightTree := by decide
  have h2 : inorder fig3RightTree = [8, 9, 2, 7, 1, 4, 3, 6, 5] := by decide
  rw [← h2, h1.theta_inorder]

end ConcreteFigureChecks

end Papers.arxiv_2608_11771
