module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Zhicong Lin, Yongzhou Wen, Sherry H. F. Yan, "Bijective proofs of several conjectures on
   Jacobi permutations", arXiv:2608.11771, https://arxiv.org/abs/2608.11771. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2608_11771.ThetaBijections
public import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Jeu de Taquin Bijection `psi` and Simsun Equidistribution (`arXiv:2608.11771`, Section 4.1)

Formalizes Section 4.1 and the second identity of Theorem `thm-main2` (`eq-equidistribution`) of
Zhicong Lin, Yongzhou Wen, and Sherry H. F. Yan, *Bijective proofs of several conjectures on
Jacobi permutations* (`Jacobi-V0804.tex`, Section 1 lines 384–389
and Section 4.1 lines 2555–2800) under standard Lean axioms.

## Main declarations

- **Jeu de taquin tree bijection**: `psiSlide`, `psi`, `psiPush`, `psiInv`, `psi_psiInv`,
  `IsAndreIITree.psiInv_psi`, `IsAndreIITree.isSimsunTree_psi`, `IsSimsunTree.isAndreIITree_psiInv`,
  `lem_psi`, `lem_psi_stats`, `card_andreIITrees_insert_zero_eq_card_simsunTrees`,
  `fig_tree_psi_checks`.
- **Label-decrement and permutation bijections**: `lambdaShift`, `lambdaShiftInv`, `lambdaEquiv`,
  `thetaSimsun`, `thetaSimsunInv`, `thetaSimsunEquiv`, `card_andreIIPermsN_eq_card_simsunPerms`,
  `ne_nil_of_mem_andreIIPermsN`, `ne_nil_of_mem_simsunPerms`, `thetaSimsun_stats`,
  `fig_perm_thetaSimsun_checks`.
- **Bivariate equidistribution and boundary witnesses**: `eq_equidistribution_second`,
  `eq_equidistribution_second_mvPolynomial`, `thetaSimsun_line2796_sign_counterexample`,
  `eq_equidistribution_second_n_one_boundary`.

## Source correspondence

Sections 1 and 4.1 of `Jacobi-V0804.tex`:
- Figure `fig:tree-psi` (lines 2561–2746): `fig_tree_psi_checks`, `fig_perm_thetaSimsun_checks`.
- Jeu de taquin map $\psi$ and Lemma `lem-psi` (lines 2778–2789): `psiSlide`, `psi`, `psiPush`,
  `psiInv`, `lem_psi`, `lem_psi_stats`.
- Label-decrement map $\lambda$, composite bijection $\Theta = \theta^{-1} \circ \psi \circ
  \lambda \circ \theta$, and the proof of the second identity of `eq-equidistribution` in Theorem
  `thm-main2` (lines 384–389, 2791–2799): `lambdaShift`, `lambdaEquiv`, `thetaSimsun`,
  `thetaSimsunEquiv`, `thetaSimsun_stats`, `eq_equidistribution_second`,
  `eq_equidistribution_second_mvPolynomial`.

## Formalization Notes

Two minor statement notes from `arXiv:2608.11771` (`Jacobi-V0804.tex`):
1. **Sign in the last-letter relation on line 2796**: The proof of the second identity of
   `eq-equidistribution` writes $\mathrm{last}(\pi) = \mathrm{last}(\Theta(\pi)) - 1$. Because
   $\lambda$ decreases every node label by $1$ while $\theta$, $\psi$, and $\theta^{-1}$ preserve
   $\mathrm{last}$, one has $\mathrm{last}(\Theta(\pi)) = \mathrm{last}(\pi) - 1$, i.e.,
   $\mathrm{last}(\pi) = \mathrm{last}(\Theta(\pi)) + 1$ (`thetaSimsun_stats`), which is the
   relation yielding $n + 1 - \mathrm{last}(\pi) = n - \mathrm{last}(\Theta(\pi))$ in
   `eq-equidistribution`. A concrete `n = 2` check (`\pi = [1, 2]`, `\Theta(\pi) = [1]`) is
   recorded in `thetaSimsun_line2796_sign_counterexample`.
2. **Lower bound `n ≥ 2` for the second identity of `eq-equidistribution` (lines 385–387, 2791)**:
   Theorem `thm-main2` states $n \ge 1$ for both identities of `eq-equidistribution`, whereas its
   proof on line 2791 explicitly sets $n \ge 2$. At $n = 1$, the index $n - 1 = 0$ lies outside the
   domain $m \ge 1$ of $\mathcal{RS}_m$ (line 306), and the unique empty word in `simsunPerms 0` has
   no last letter (`eq_equidistribution_second_n_one_boundary`).
-/

public section

namespace Papers.arxiv_2608_11771

/-! ### 1. Jeu de taquin bijection `psi` and Lemma `lem-psi` (`Jacobi-V0804.tex`, lines 2778–2789)

For an André II tree `T` on `{0, 1, ..., n}`, removing the root label `0` and sliding labels up
along the right chain (`psiSlide`) deletes the bottom rightmost leaf and produces a Simsun tree on
`{1, ..., n}`, with explicit inverse `psiInv` pushing labels down the right chain under root `0`. -/

section JeuDeTaquinPsi

/-- Right-arm jeu de taquin slide: attaches left subtree `l` at the root of `r` while sliding
labels up along the right arm of `r` and deleting the bottom rightmost leaf. -/
@[expose] def psiSlide (l : BinaryTree ℕ) : BinaryTree ℕ → BinaryTree ℕ
  | .nil => .nil
  | .node rv rl rr => .node rv l (psiSlide rl rr)

@[simp] theorem psiSlide_nil (l : BinaryTree ℕ) : psiSlide l .nil = .nil := rfl

@[simp] theorem psiSlide_node (l : BinaryTree ℕ) (rv : ℕ) (rl rr : BinaryTree ℕ) :
    psiSlide l (.node rv rl rr) = .node rv l (psiSlide rl rr) := rfl

/-- Schützenberger-type jeu de taquin map on binary trees: removes the root label and slides
labels up along the right arm via `psiSlide`. -/
@[expose] def psi : BinaryTree ℕ → BinaryTree ℕ
  | .nil => .nil
  | .node _ l r => psiSlide l r

@[simp] theorem psi_nil : psi .nil = .nil := rfl

@[simp] theorem psi_node (v : ℕ) (l r : BinaryTree ℕ) : psi (.node v l r) = psiSlide l r := rfl

/-- Auxiliary right-arm push operation extracting the root's left subtree and pushing each
right-arm label one step down with a fresh leaf at the bottom of the right arm. -/
@[expose] def psiPush : BinaryTree ℕ → BinaryTree ℕ × BinaryTree ℕ
  | .nil => (.nil, .nil)
  | .node v l r =>
    let p := psiPush r
    (l, .node v p.1 p.2)

@[simp] theorem psiPush_nil : psiPush .nil = (.nil, .nil) := rfl

@[simp] theorem psiPush_node (v : ℕ) (l r : BinaryTree ℕ) :
    psiPush (.node v l r) = (l, .node v (psiPush r).1 (psiPush r).2) := rfl

/-- Inverse jeu de taquin map inserting root label `0` above the pushed right arm of `U`. -/
@[expose] def psiInv (U : BinaryTree ℕ) : BinaryTree ℕ :=
  let p := psiPush U
  .node 0 p.1 p.2

theorem psiInv_def (U : BinaryTree ℕ) : psiInv U = .node 0 (psiPush U).1 (psiPush U).2 := rfl

/-- Concrete verification of `psi` and `psiInv` on compiled Figure 6 (`fig3LeftTree` and
`fig3RightTree`). -/
theorem fig_tree_psi_checks :
    psi fig3LeftTree = fig3RightTree ∧ psiInv fig3RightTree = fig3LeftTree := by decide

private lemma psiSlide_psiPush (U : BinaryTree ℕ) :
    psiSlide (psiPush U).1 (psiPush U).2 = U := by
  induction U with
  | nil => rfl
  | node v l r _ ihr => simp [ihr]

/-- Applying `psi` after `psiInv` is the identity on all binary trees on `ℕ`. -/
@[simp] theorem psi_psiInv (U : BinaryTree ℕ) : psi (psiInv U) = U :=
  psiSlide_psiPush U

private lemma left_eq_nil_of_isAndreIINode_right_nil {v : ℕ} {l : BinaryTree ℕ}
    (h : IsAndreIINode (.node v l .nil)) : l = .nil := by
  rw [isAndreIINode_node_iff] at h
  rcases h with ⟨hl, _⟩ | ⟨hr, _⟩
  · exact hl
  · exact absurd rfl hr

private lemma psiPush_psiSlide_of_isAndreIISubtree :
    ∀ {r : BinaryTree ℕ} {v : ℕ} {l : BinaryTree ℕ},
      IsAndreIISubtree (.node v l r) → psiPush (psiSlide l r) = (l, r)
  | .nil, _, l, h => by
    have hl := left_eq_nil_of_isAndreIINode_right_nil ((isAndreIISubtree_node_iff _ _ _).mp h).1
    subst hl; rfl
  | .node rv rl rr, _, l, h => by
    have hr : IsAndreIISubtree (.node rv rl rr) := ((isAndreIISubtree_node_iff _ _ _).mp h).2.2
    have ih := psiPush_psiSlide_of_isAndreIISubtree hr
    simp [ih]

private lemma labelSet_psiSlide_of_isAndreIISubtree :
    ∀ {r : BinaryTree ℕ} {v : ℕ} {l : BinaryTree ℕ},
      IsAndreIISubtree (.node v l r) → labelSet (psiSlide l r) = labelSet l ∪ labelSet r
  | .nil, _, l, h => by
    have hl := left_eq_nil_of_isAndreIINode_right_nil ((isAndreIISubtree_node_iff _ _ _).mp h).1
    subst hl; simp
  | .node rv rl rr, _, l, h => by
    have hr : IsAndreIISubtree (.node rv rl rr) := ((isAndreIISubtree_node_iff _ _ _).mp h).2.2
    have ih := labelSet_psiSlide_of_isAndreIISubtree hr
    ext x
    simp only [psiSlide_node, labelSet_node, ih, Finset.mem_insert, Finset.mem_union]
    tauto

private lemma isDistinctLabels_psiSlide_of_isAndreIISubtree :
    ∀ {r : BinaryTree ℕ} {v : ℕ} {l : BinaryTree ℕ},
      isDistinctLabels (.node v l r) → IsAndreIISubtree (.node v l r) →
        isDistinctLabels (psiSlide l r)
  | .nil, _, _, _, _ => isDistinctLabels_nil
  | .node rv rl rr, v, l, hd, ha => by
    obtain ⟨hdl, hdr, _, _, hdisj⟩ := isDistinctLabels_node_iff.mp hd
    obtain ⟨_, _, hrv_rl, hrv_rr, _⟩ := isDistinctLabels_node_iff.mp hdr
    have har : IsAndreIISubtree (.node rv rl rr) := ((isAndreIISubtree_node_iff _ _ _).mp ha).2.2
    have hlset := labelSet_psiSlide_of_isAndreIISubtree har
    rw [psiSlide_node, isDistinctLabels_node_iff]
    refine ⟨hdl, isDistinctLabels_psiSlide_of_isAndreIISubtree hdr har, ?_, ?_, ?_⟩
    · exact fun h ↦ Finset.disjoint_left.mp hdisj h (mem_labelSet_root rv rl rr)
    · rw [hlset, Finset.mem_union]; exact not_or.mpr ⟨hrv_rl, hrv_rr⟩
    · rw [hlset]
      exact hdisj.mono_right fun x hx ↦ by
        simp only [labelSet_node, Finset.mem_insert, Finset.mem_union] at hx ⊢
        exact Or.inr hx

private lemma isHeapOrdered_and_isSimsunSubtree_psiSlide :
    ∀ {r : BinaryTree ℕ} {v : ℕ} {l : BinaryTree ℕ},
      isHeapOrdered (.node v l r) → IsAndreIISubtree (.node v l r) →
        isHeapOrdered (psiSlide l r) ∧ IsSimsunSubtree (psiSlide l r)
  | .nil, _, _, _, _ => ⟨isHeapOrdered_nil, isSimsunSubtree_nil⟩
  | .node rv rl rr, v, l, hh, ha => by
    obtain ⟨_, _, hhl, hhr⟩ := (isHeapOrdered_node_iff v l (.node rv rl rr)).mp hh
    obtain ⟨hnode, hal, har⟩ := (isAndreIISubtree_node_iff v l (.node rv rl rr)).mp ha
    obtain ⟨ih_heap, ih_sim⟩ := isHeapOrdered_and_isSimsunSubtree_psiSlide hhr har
    have hlset := labelSet_psiSlide_of_isAndreIISubtree har
    rw [psiSlide_node, isHeapOrdered_node_iff, isSimsunSubtree_node_iff]
    refine ⟨⟨?_, ?_, hhl, ih_heap⟩, hal, ih_sim⟩
    · intro x hx
      rw [isAndreIINode_node_iff] at hnode
      rcases hnode with ⟨_, hnil⟩ | ⟨_, hrel⟩
      · exact absurd hnil (by simp)
      · obtain ⟨b, hb, hbx⟩ := hrel x hx
        exact lt_of_le_of_lt (isHeapOrdered_root_le_mem hhr hb) hbx
    · intro y hy
      rw [hlset, Finset.mem_union] at hy
      exact hy.elim (isHeapOrdered_lt_left hhr) (isHeapOrdered_lt_right hhr)

private lemma andreIITree_insert_zero_root_eq {n : ℕ} {T : BinaryTree ℕ}
    (hT : IsAndreIITree (insert 0 (posRange n)) T) :
    ∃ l r : BinaryTree ℕ, T = .node 0 l r := by
  cases T with
  | nil =>
    have hemp := isAndreIITree_nil_iff.mp hT
    simp at hemp
  | node v l r =>
    have hv0 : v ≤ 0 := hT.incBinTree.root_le_mem (Finset.mem_insert_self 0 (posRange n))
    obtain rfl : v = 0 := Nat.eq_zero_of_le_zero hv0
    exact ⟨l, r, rfl⟩

/-- Applying `psiInv` after `psi` recovers any André II tree on `insert 0 (posRange n)`. -/
theorem IsAndreIITree.psiInv_psi {n : ℕ} {T : BinaryTree ℕ}
    (hT : IsAndreIITree (insert 0 (posRange n)) T) : psiInv (psi T) = T := by
  obtain ⟨l, r, rfl⟩ := andreIITree_insert_zero_root_eq hT
  rw [psi_node, psiInv_def, psiPush_psiSlide_of_isAndreIISubtree hT.subtree]

/-- Applying `psi` to an André II tree on `insert 0 (posRange n)` yields a Simsun tree on
`{1, ..., n}`. -/
theorem IsAndreIITree.isSimsunTree_psi {n : ℕ} {T : BinaryTree ℕ}
    (hT : IsAndreIITree (insert 0 (posRange n)) T) : IsSimsunTree n (psi T) := by
  obtain ⟨l, r, rfl⟩ := andreIITree_insert_zero_root_eq hT
  have hd := isDistinctLabels_psiSlide_of_isAndreIISubtree hT.incBinTree.distinctLabels hT.subtree
  obtain ⟨hh, hsim⟩ := isHeapOrdered_and_isSimsunSubtree_psiSlide hT.incBinTree.heapOrdered
    hT.subtree
  have hlset : labelSet (psiSlide l r) = posRange n := by
    rw [labelSet_psiSlide_of_isAndreIISubtree hT.subtree]
    have hset := hT.incBinTree.labelSet_eq
    rw [labelSet_node] at hset
    have h0l : 0 ∉ labelSet l := hT.incBinTree.notMem_left
    have h0r : 0 ∉ labelSet r := hT.incBinTree.notMem_right
    have h0p : 0 ∉ posRange n := by simp
    ext x
    have hx := Finset.ext_iff.mp hset x
    simp only [Finset.mem_insert, Finset.mem_union] at hx ⊢
    rcases eq_or_ne x 0 with rfl | hne
    · simp [h0l, h0r, h0p]
    · simpa [hne] using hx
  exact ⟨⟨hd, hh, hlset⟩, hsim⟩

private lemma labelSet_psiPush_union (U : BinaryTree ℕ) :
    labelSet (psiPush U).1 ∪ labelSet (psiPush U).2 = labelSet U := by
  induction U with
  | nil => simp
  | node v l r _ ihr =>
    ext x
    simp only [psiPush_node, labelSet_node, ihr, Finset.mem_union, Finset.mem_insert]
    tauto

private lemma psiPush_node_props :
    ∀ {U : BinaryTree ℕ} {v₀ : ℕ},
      isDistinctLabels U → isHeapOrdered U → IsSimsunSubtree U →
      (∀ x ∈ labelSet U, v₀ < x) →
        isDistinctLabels (.node v₀ (psiPush U).1 (psiPush U).2) ∧
          isHeapOrdered (.node v₀ (psiPush U).1 (psiPush U).2) ∧
          IsAndreIISubtree (.node v₀ (psiPush U).1 (psiPush U).2)
  | .nil, v₀, _, _, _, _ => by simp [isDistinctLabels_node_iff]
  | .node v l r, v₀, hd, hh, hsim, hv₀ => by
    obtain ⟨hdl, hdr, hvl, _, hdisj⟩ := isDistinctLabels_node_iff.mp hd
    obtain ⟨hhl_lt, hhr_lt, hhl, hhr⟩ := (isHeapOrdered_node_iff v l r).mp hh
    obtain ⟨hal, hsim_r⟩ := (isSimsunSubtree_node_iff v l r).mp hsim
    obtain ⟨ih_d, ih_h, ih_a⟩ := psiPush_node_props hdr hhr hsim_r hhr_lt
    let R' := BinaryTree.node v (psiPush r).1 (psiPush r).2
    have hR'_set : labelSet R' = insert v (labelSet r) := by
      simp [R', labelSet_psiPush_union]
    have hv₀_l : ∀ x ∈ labelSet l, v₀ < x := fun x hx ↦ hv₀ x (labelSet_left_subset v l r hx)
    have hv₀_R : ∀ x ∈ labelSet R', v₀ < x := fun x hx ↦ by
      rw [hR'_set, Finset.mem_insert] at hx
      exact hx.elim (fun e ↦ e ▸ hv₀ v (mem_labelSet_root v l r))
        fun hxr ↦ hv₀ x (labelSet_right_subset v l r hxr)
    simp only [psiPush_node]
    refine ⟨?_, ?_, ?_⟩
    · rw [isDistinctLabels_node_iff]
      refine ⟨hdl, ih_d, fun h ↦ lt_irrefl v₀ (hv₀_l v₀ h),
        fun h ↦ lt_irrefl v₀ (hv₀_R v₀ h), ?_⟩
      rw [hR'_set]
      exact Finset.disjoint_left.mpr fun x hxl hxR ↦ by
        rcases Finset.mem_insert.mp hxR with rfl | hxr
        · exact hvl hxl
        · exact Finset.disjoint_left.mp hdisj hxl hxr
    · rw [isHeapOrdered_node_iff]
      exact ⟨hv₀_l, hv₀_R, hhl, ih_h⟩
    · rw [isAndreIISubtree_node_iff, isAndreIINode_node_iff]
      refine ⟨Or.inr ⟨by simp, fun a ha ↦ ⟨v, ?_, hhl_lt a ha⟩⟩, hal, ih_a⟩
      rw [hR'_set]; exact Finset.mem_insert_self v _

/-- Applying `psiInv` to a Simsun tree on `{1, ..., n}` yields an André II tree on
`insert 0 (posRange n)`. -/
theorem IsSimsunTree.isAndreIITree_psiInv {n : ℕ} {U : BinaryTree ℕ}
    (hU : IsSimsunTree n U) : IsAndreIITree (insert 0 (posRange n)) (psiInv U) := by
  have h0 : ∀ x ∈ labelSet U, 0 < x := fun x hx ↦ by
    rw [hU.incBinTree.labelSet_eq, mem_posRange_iff] at hx
    omega
  obtain ⟨hd, hh, ha⟩ := psiPush_node_props hU.incBinTree.distinctLabels
    hU.incBinTree.heapOrdered hU.subtree h0
  have hlset : labelSet (psiInv U) = insert 0 (posRange n) := by
    rw [psiInv_def, labelSet_node, labelSet_psiPush_union, hU.incBinTree.labelSet_eq]
  exact ⟨⟨hd, hh, hlset⟩, ha⟩

/-- The jeu de taquin map `psi` induces an explicit bijection between André II trees on
`insert 0 (posRange n)` and Simsun trees on `{1, ..., n}`. -/
def lem_psi (n : ℕ) :
    { T : BinaryTree ℕ // IsAndreIITree (insert 0 (posRange n)) T } ≃
      { U : BinaryTree ℕ // IsSimsunTree n U } where
  toFun := fun T ↦ ⟨psi T.1, T.2.isSimsunTree_psi⟩
  invFun := fun U ↦ ⟨psiInv U.1, U.2.isAndreIITree_psiInv⟩
  left_inv := fun T ↦ Subtype.ext T.2.psiInv_psi
  right_inv := fun U ↦ Subtype.ext (psi_psiInv U.1)

@[simp] theorem lem_psi_apply_coe (n : ℕ)
    (T : { T : BinaryTree ℕ // IsAndreIITree (insert 0 (posRange n)) T }) :
    (lem_psi n T).1 = psi T.1 := by rw [lem_psi]; rfl

@[simp] theorem lem_psi_symm_apply_coe (n : ℕ)
    (U : { U : BinaryTree ℕ // IsSimsunTree n U }) :
    ((lem_psi n).symm U).1 = psiInv U.1 := by rw [lem_psi]; rfl

private lemma lastTree?_psiSlide_of_ne_nil :
    ∀ {r : BinaryTree ℕ} (l : BinaryTree ℕ), r ≠ .nil → lastTree? (psiSlide l r) = lastTree? r
  | .nil, _, hr => absurd rfl hr
  | .node rv rl .nil, l, _ => by simp
  | .node rv rl (.node rrv rrl rrr), l, _ => by
    let rr := BinaryTree.node rrv rrl rrr
    have hrr : rr ≠ .nil := by simp [rr]
    have hps : psiSlide rl rr ≠ .nil := by simp [rr]
    change lastTree? (psiSlide l (.node rv rl rr)) = lastTree? (.node rv rl rr)
    simp only [psiSlide_node, lastTree?_node, hps, hrr, ↓reduceIte]
    exact lastTree?_psiSlide_of_ne_nil rl hrr

private lemma leftEdgeCount_psi_of_isAndreIISubtree :
    ∀ {T : BinaryTree ℕ}, IsAndreIISubtree T → leftEdgeCount (psi T) = leftEdgeCount T
  | .nil, _ => rfl
  | .node v l .nil, h => by
    have hl := left_eq_nil_of_isAndreIINode_right_nil ((isAndreIISubtree_node_iff _ _ _).mp h).1
    subst hl; simp
  | .node v l (.node rv rl rr), h => by
    have har : IsAndreIISubtree (.node rv rl rr) := ((isAndreIISubtree_node_iff _ _ _).mp h).2.2
    have ih := leftEdgeCount_psi_of_isAndreIISubtree har
    rw [psi_node, psiSlide_node, leftEdgeCount_node, ← psi_node rv rl rr, ih,
      leftEdgeCount_node v l (.node rv rl rr)]

/-- For `1 ≤ n`, the jeu de taquin bijection `lem_psi n` preserves both `lastTree?` and
`leftEdgeCount`. -/
theorem lem_psi_stats {n : ℕ} (hn : 1 ≤ n)
    (T : { T : BinaryTree ℕ // IsAndreIITree (insert 0 (posRange n)) T }) :
    lastTree? (lem_psi n T).1 = lastTree? T.1 ∧
      leftEdgeCount (lem_psi n T).1 = leftEdgeCount T.1 := by
  refine ⟨?_, leftEdgeCount_psi_of_isAndreIISubtree T.2.subtree⟩
  obtain ⟨l, r, hT⟩ := andreIITree_insert_zero_root_eq T.2
  have hpsi_ne : psi T.1 ≠ .nil := by
    have hU := T.2.isSimsunTree_psi
    intro hnil
    have hemp := hU.incBinTree.labelSet_eq
    rw [hnil, labelSet_nil] at hemp
    have h1 : 1 ∈ posRange n := mem_posRange_iff.mpr ⟨le_rfl, hn⟩
    rw [← hemp] at h1; simp at h1
  have hr_ne : r ≠ .nil := by
    intro hr; rw [hT, hr, psi_node, psiSlide_nil] at hpsi_ne; exact hpsi_ne rfl
  rw [lem_psi_apply_coe, hT, psi_node, lastTree?_psiSlide_of_ne_nil l hr_ne]
  simp [hr_ne]

/-- The number of André II trees on `insert 0 (posRange n)` equals the number of Simsun trees on
`{1, ..., n}`. -/
theorem card_andreIITrees_insert_zero_eq_card_simsunTrees (n : ℕ) :
    (andreIITrees (insert 0 (posRange n))).card = (simsunTrees n).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr ((Equiv.subtypeEquivRight fun _ ↦ mem_andreIITrees_iff).trans
    ((lem_psi n).trans (Equiv.subtypeEquivRight fun _ ↦ mem_simsunTrees_iff.symm)))

end JeuDeTaquinPsi

/-! ### 2. Label-decrement bijection `lambdaShift` and permutation bijection `thetaSimsun`

Section 4.1 (`Jacobi-V0804.tex`, lines 2791–2799) defines the tree relabeling map `\lambda`
decreasing each node label by `1` and the composite permutation bijection
`\Theta = \theta^{-1} \circ \psi \circ \lambda \circ \theta` from `\mathcal{A}^{\mathrm{II}}_n` to
`\mathcal{RS}_{n-1}`. As noted in the module header, line 2796 contains a clerical sign typo
writing `\mathrm{last}(\pi) = \mathrm{last}(\Theta(\pi)) - 1`; the true relation proved in
`thetaSimsun_stats` is `\mathrm{last}(\pi) = \mathrm{last}(\Theta(\pi)) + 1` (disproved for `- 1`
at `n = 2`, `\pi = [1, 2]` in `thetaSimsun_line2796_sign_counterexample`), which yields
`n + 1 - \mathrm{last}(\pi) = n - \mathrm{last}(\Theta(\pi))`. -/

section ThetaSimsunBijection

/-- Label-decrement map decreasing every node label of a binary tree by `1`. -/
@[expose] def lambdaShift (T : BinaryTree ℕ) : BinaryTree ℕ := T.map (· - 1)

/-- Inverse label-increment map increasing every node label of a binary tree by `1`. -/
@[expose] def lambdaShiftInv (T : BinaryTree ℕ) : BinaryTree ℕ := T.map (· + 1)

@[simp] theorem lastTree?_lambdaShift (T : BinaryTree ℕ) :
    lastTree? (lambdaShift T) = (lastTree? T).map (· - 1) :=
  lastTree?_map (· - 1) T

@[simp] theorem leftEdgeCount_lambdaShift (T : BinaryTree ℕ) :
    leftEdgeCount (lambdaShift T) = leftEdgeCount T :=
  leftEdgeCount_map (· - 1) T

@[simp] theorem lastTree?_lambdaShiftInv (T : BinaryTree ℕ) :
    lastTree? (lambdaShiftInv T) = (lastTree? T).map (· + 1) :=
  lastTree?_map (· + 1) T

@[simp] theorem leftEdgeCount_lambdaShiftInv (T : BinaryTree ℕ) :
    leftEdgeCount (lambdaShiftInv T) = leftEdgeCount T :=
  leftEdgeCount_map (· + 1) T

private lemma image_sub_one_posRange {n : ℕ} (hn : 1 ≤ n) :
    (posRange n).image (· - 1) = insert 0 (posRange (n - 1)) := by
  ext x
  simp only [Finset.mem_image, mem_posRange_iff, Finset.mem_insert]
  constructor
  · rintro ⟨y, ⟨hy1, hyn⟩, rfl⟩
    rcases eq_or_lt_of_le hy1 with rfl | hlt
    · exact Or.inl rfl
    · exact Or.inr ⟨by omega, by omega⟩
  · rintro (rfl | ⟨hx1, hxn⟩)
    · exact ⟨1, ⟨le_rfl, hn⟩, rfl⟩
    · exact ⟨x + 1, ⟨by omega, by omega⟩, by omega⟩

private lemma image_add_one_insert_zero_posRange {n : ℕ} (hn : 1 ≤ n) :
    (insert 0 (posRange (n - 1))).image (· + 1) = posRange n := by
  ext y
  simp only [Finset.mem_image, Finset.mem_insert, mem_posRange_iff]
  constructor
  · rintro ⟨x, rfl | ⟨hx1, hxn⟩, rfl⟩
    · exact ⟨le_rfl, hn⟩
    · exact ⟨by omega, by omega⟩
  · rintro ⟨hy1, hyn⟩
    rcases eq_or_lt_of_le hy1 with rfl | hlt
    · exact ⟨0, Or.inl rfl, rfl⟩
    · exact ⟨y - 1, Or.inr ⟨by omega, by omega⟩, by omega⟩

private lemma map_comp_eq_self {f g : ℕ → ℕ} :
    ∀ {T : BinaryTree ℕ}, (∀ x ∈ labelSet T, g (f x) = x) → (T.map f).map g = T
  | .nil, _ => rfl
  | .node v l r, h => by
    have hv : g (f v) = v := h v (mem_labelSet_root v l r)
    have hl := map_comp_eq_self fun x hx ↦ h x (labelSet_left_subset v l r hx)
    have hr := map_comp_eq_self fun x hx ↦ h x (labelSet_right_subset v l r hx)
    change BinaryTree.node (g (f v)) ((l.map f).map g) ((r.map f).map g) = .node v l r
    rw [hv, hl, hr]

/-- For `1 ≤ n`, decreasing every node label by `1` induces an explicit bijection between André II
trees on `posRange n` and André II trees on `insert 0 (posRange (n - 1))`. -/
def lambdaEquiv {n : ℕ} (hn : 1 ≤ n) :
    { T : BinaryTree ℕ // IsAndreIITree (posRange n) T } ≃
      { T' : BinaryTree ℕ // IsAndreIITree (insert 0 (posRange (n - 1))) T' } where
  toFun := fun T ↦ ⟨lambdaShift T.1, by
    rw [← image_sub_one_posRange hn]
    exact T.2.map_image fun a ha b hb hlt ↦ by
      have ha1 := (mem_posRange_iff.mp ha).1
      have hb1 := (mem_posRange_iff.mp hb).1
      omega⟩
  invFun := fun T' ↦ ⟨lambdaShiftInv T'.1, by
    rw [← image_add_one_insert_zero_posRange hn]
    exact T'.2.map_image fun a _ b _ hlt ↦ by omega⟩
  left_inv := fun T ↦ Subtype.ext <| map_comp_eq_self fun x hx ↦ by
    rw [T.2.incBinTree.labelSet_eq, mem_posRange_iff] at hx; omega
  right_inv := fun T' ↦ Subtype.ext <| map_comp_eq_self fun _ _ ↦ rfl

@[simp] theorem lambdaEquiv_apply_coe {n : ℕ} (hn : 1 ≤ n)
    (T : { T : BinaryTree ℕ // IsAndreIITree (posRange n) T }) :
    (lambdaEquiv hn T).1 = lambdaShift T.1 := by rw [lambdaEquiv]; rfl

@[simp] theorem lambdaEquiv_symm_apply_coe {n : ℕ} (hn : 1 ≤ n)
    (T' : { T' : BinaryTree ℕ // IsAndreIITree (insert 0 (posRange (n - 1))) T' }) :
    ((lambdaEquiv hn).symm T').1 = lambdaShiftInv T'.1 := by rw [lambdaEquiv]; rfl

/-- Composite permutation map `inorder ∘ psi ∘ lambdaShift ∘ theta` sending an André II
permutation of `{1, ..., n}` to a Simsun permutation of `{1, ..., n - 1}`. -/
@[expose] def thetaSimsun (w : List ℕ) : List ℕ := inorder (psi (lambdaShift (theta w)))

/-- Inverse permutation map `inorder ∘ lambdaShiftInv ∘ psiInv ∘ theta` sending a Simsun
permutation of `{1, ..., n - 1}` to an André II permutation of `{1, ..., n}`. -/
@[expose] def thetaSimsunInv (u : List ℕ) : List ℕ := inorder (lambdaShiftInv (psiInv (theta u)))

/-- Concrete verification of `thetaSimsun` on the `n = 10` André II permutation obtained by
shifting `inorder fig3LeftTree` (from compiled Figure 6, `fig:tree-psi`) by `+ 1`. -/
theorem fig_perm_thetaSimsun_checks :
    let w₀ := inorder (fig3LeftTree.map (· + 1))
    w₀ = [9, 10, 3, 8, 1, 5, 2, 7, 4, 6] ∧
      w₀ ∈ andreIIPermsN 10 ∧
      thetaSimsun w₀ = [8, 9, 2, 7, 1, 4, 3, 6, 5] ∧
      thetaSimsun w₀ ∈ simsunPerms 9 ∧
      last? w₀ = some 6 ∧
      last? (thetaSimsun w₀) = some 5 ∧
      des w₀ = 4 ∧
      des (thetaSimsun w₀) = 4 := by
  have hinc : IsIncBinTree (posRange 10) (fig3LeftTree.map (· + 1)) := by decide
  have hth : theta (inorder (fig3LeftTree.map (· + 1))) = fig3LeftTree.map (· + 1) :=
    hinc.theta_inorder
  have hts : thetaSimsun (inorder (fig3LeftTree.map (· + 1))) = [8, 9, 2, 7, 1, 4, 3, 6, 5] := by
    rw [thetaSimsun, hth]; decide
  dsimp only
  rw [hts]
  simp only [mem_andreIIPermsN_iff, mem_simsunPerms_iff]
  decide

/-- For `1 ≤ n`, `thetaSimsun` induces a bijection between `andreIIPermsN n` and
`simsunPerms (n - 1)` by composing `lem_theta_andre2`, `lambdaEquiv`, `lem_psi`, and
`(lem_theta_simsun (n - 1)).symm`. -/
def thetaSimsunEquiv {n : ℕ} (hn : 1 ≤ n) :
    { w : List ℕ // w ∈ andreIIPermsN n } ≃ { u : List ℕ // u ∈ simsunPerms (n - 1) } :=
  (Equiv.subtypeEquivRight fun _ ↦ by rw [andreIIPermsN_def]).trans
    ((((lem_theta_andre2 (posRange n)).trans (lambdaEquiv hn)).trans (lem_psi (n - 1))).trans
      (lem_theta_simsun (n - 1)).symm)

@[simp] theorem thetaSimsunEquiv_apply_coe {n : ℕ} (hn : 1 ≤ n)
    (w : { w : List ℕ // w ∈ andreIIPermsN n }) :
    (thetaSimsunEquiv hn w).1 = thetaSimsun w.1 := by
  simp [thetaSimsunEquiv, thetaSimsun]

@[simp] theorem thetaSimsunEquiv_symm_apply_coe {n : ℕ} (hn : 1 ≤ n)
    (u : { u : List ℕ // u ∈ simsunPerms (n - 1) }) :
    ((thetaSimsunEquiv hn).symm u).1 = thetaSimsunInv u.1 := by
  simp [thetaSimsunEquiv, thetaSimsunInv]

/-- For `1 ≤ n`, the cardinality of `andreIIPermsN n` equals the cardinality of
`simsunPerms (n - 1)`. -/
theorem card_andreIIPermsN_eq_card_simsunPerms {n : ℕ} (hn : 1 ≤ n) :
    (andreIIPermsN n).card = (simsunPerms (n - 1)).card := by
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr (thetaSimsunEquiv hn)

/-- Every permutation in `andreIIPermsN n` is nonempty when `1 ≤ n`. -/
theorem ne_nil_of_mem_andreIIPermsN {n : ℕ} (hn : 1 ≤ n) {w : List ℕ}
    (hw : w ∈ andreIIPermsN n) : w ≠ [] :=
  (mem_andreIIPermsN_iff.mp hw).1.ne_nil_of_nonempty ⟨1, mem_posRange_iff.mpr ⟨le_rfl, hn⟩⟩

/-- Every permutation in `simsunPerms m` is nonempty when `1 ≤ m`. -/
theorem ne_nil_of_mem_simsunPerms {m : ℕ} (hm : 1 ≤ m) {u : List ℕ}
    (hu : u ∈ simsunPerms m) : u ≠ [] :=
  (mem_simsunPerms_iff.mp hu).1.ne_nil_of_nonempty ⟨1, mem_posRange_iff.mpr ⟨le_rfl, hm⟩⟩

private lemma lastLetter_mem_posRange_of_isPermOf {n : ℕ} {w : List ℕ}
    (hp : IsPermOf (posRange n) w) (hw : w ≠ []) :
    1 ≤ lastLetter w hw ∧ lastLetter w hw ≤ n :=
  mem_posRange_iff.mp ((hp.mem_iff _).mp (List.getLast_mem hw))

/-- For `2 ≤ n` and any `w` in `andreIIPermsN n` with image `u = thetaSimsunEquiv _ w` in
`simsunPerms (n - 1)`, both `w` and `u` are nonempty, `lastLetter w.1 _ = lastLetter u.1 _ + 1`,
`n + 1 - lastLetter w.1 _ = n - lastLetter u.1 _`, `last? w.1 = (last? u.1).map (· + 1)`, and
`des w.1 = des u.1`. -/
theorem thetaSimsun_stats {n : ℕ} (hn : 2 ≤ n)
    (w : { w : List ℕ // w ∈ andreIIPermsN n }) :
    let u := thetaSimsunEquiv (by omega : 1 ≤ n) w
    let hw := ne_nil_of_mem_andreIIPermsN (by omega : 1 ≤ n) w.2
    let hu := ne_nil_of_mem_simsunPerms (by omega : 1 ≤ n - 1) u.2
    lastLetter w.1 hw = lastLetter u.1 hu + 1 ∧
      n + 1 - lastLetter w.1 hw = n - lastLetter u.1 hu ∧
      last? w.1 = (last? u.1).map (· + 1) ∧
      des w.1 = des u.1 := by
  intro u hw hu
  let w' : { w : List ℕ // w ∈ andreIIPerms (posRange n) } :=
    ⟨w.1, by rw [← andreIIPermsN_def]; exact w.2⟩
  let T := lem_theta_andre2 (posRange n) w'
  let T' := lambdaEquiv (by omega : 1 ≤ n) T
  let U := lem_psi (n - 1) T'
  have hT_stats := lem_theta_andre2_stats (posRange n) w'
  have hpsi_stats := lem_psi_stats (by omega : 1 ≤ n - 1) T'
  have hU_eq : lem_theta_simsun (n - 1) u = U := (lem_theta_simsun (n - 1)).apply_symm_apply U
  have hsim_stats := lem_theta_simsun_stats (n - 1) u
  rw [hU_eq] at hsim_stats
  have hlast_u : last? u.1 = (last? w.1).map (· - 1) := by
    rw [← hsim_stats.1, hpsi_stats.1, lambdaEquiv_apply_coe, lastTree?_lambdaShift, hT_stats.1]
  have hdes : des w.1 = des u.1 := by
    rw [← hsim_stats.2, hpsi_stats.2, lambdaEquiv_apply_coe, leftEdgeCount_lambdaShift, hT_stats.2]
  have hw_bounds := lastLetter_mem_posRange_of_isPermOf (mem_andreIIPermsN_iff.mp w.2).1 hw
  have hsub : lastLetter u.1 hu = lastLetter w.1 hw - 1 := by
    rw [last?_eq_some_lastLetter hu, last?_eq_some_lastLetter hw] at hlast_u
    exact Option.some.inj hlast_u
  have hlast_eq : lastLetter w.1 hw = lastLetter u.1 hu + 1 := by omega
  have hlast_opt : last? w.1 = (last? u.1).map (· + 1) := by
    rw [last?_eq_some_lastLetter hw, last?_eq_some_lastLetter hu, Option.map_some, hlast_eq]
  exact ⟨hlast_eq, by omega, hlast_opt, hdes⟩

/-- Concrete evaluation at `n = 2` on `[1, 2] ∈ andreIIPermsN 2`: `thetaSimsun [1, 2] = [1]` lies
in `simsunPerms 1` with `lastLetter [1, 2] _ = 2` and `lastLetter [1] _ = 1`, witnessing that
`lastLetter [1, 2] _` equals `lastLetter [1] _ + 1` rather than `lastLetter [1] _ - 1` (both in
`ℕ` and in `ℤ`). -/
theorem thetaSimsun_line2796_sign_counterexample :
    [1, 2] ∈ andreIIPermsN 2 ∧
      thetaSimsun [1, 2] = [1] ∧
      [1] ∈ simsunPerms 1 ∧
      lastLetter [1, 2] (List.cons_ne_nil 1 [2]) = 2 ∧
      lastLetter [1] (List.cons_ne_nil 1 []) = 1 ∧
      lastLetter [1, 2] (List.cons_ne_nil 1 [2]) ≠
        lastLetter [1] (List.cons_ne_nil 1 []) - 1 ∧
      (lastLetter [1, 2] (List.cons_ne_nil 1 [2]) : ℤ) ≠
        (lastLetter [1] (List.cons_ne_nil 1 []) : ℤ) - 1 ∧
      lastLetter [1, 2] (List.cons_ne_nil 1 [2]) =
        lastLetter [1] (List.cons_ne_nil 1 []) + 1 := by
  let t₂ : BinaryTree ℕ := .node 1 .nil (.node 2 .nil .nil)
  have hinc : IsIncBinTree (posRange 2) t₂ := by decide
  have hin : inorder t₂ = [1, 2] := by decide
  have hth : theta [1, 2] = t₂ := by rw [← hin, hinc.theta_inorder]
  have hts : thetaSimsun [1, 2] = [1] := by rw [thetaSimsun, hth]; decide
  rw [hts]
  simp only [mem_andreIIPermsN_iff, mem_simsunPerms_iff]
  decide

/-- Boundary behavior at `n = 1`: `andreIIPermsN 1 = {[1]}`, whereas `simsunPerms (1 - 1) = {[]}`
consists solely of the empty permutation `[]`, for which `last? [] = none`. -/
theorem eq_equidistribution_second_n_one_boundary :
    andreIIPermsN 1 = {[1]} ∧
      simsunPerms (1 - 1) = {[]} ∧
      ∀ u ∈ simsunPerms (1 - 1), u = [] ∧ last? u = none := by
  refine ⟨base_perms_eval.2.2.2.2.1, base_perms_eval.2.2.2.2.2, ?_⟩
  intro u hu
  rw [show 1 - 1 = 0 from rfl, base_perms_eval.2.2.2.2.2, Finset.mem_singleton] at hu
  subst hu
  exact ⟨rfl, rfl⟩

end ThetaSimsunBijection

/-! ### 3. Second identity of `eq-equidistribution` (`Jacobi-V0804.tex`, lines 387, 2791–2799)

Combining `thetaSimsunEquiv` with `thetaSimsun_stats` establishes the bivariate generating
polynomial identity between `(des, n + 1 - last)` on `andreIIPermsN n` and `(des, n - last)` on
`simsunPerms (n - 1)` for all `n ≥ 2`. -/

section SecondEquidistribution

/-- For `2 ≤ n` and any commutative semiring `R` with elements `q, t : R`, the bivariate sum of
`q ^ des w * t ^ (n + 1 - lastLetter w)` over `andreIIPermsN n` equals the sum of
`q ^ des u * t ^ (n - lastLetter u)` over `simsunPerms (n - 1)`. -/
theorem eq_equidistribution_second {R : Type*} [CommSemiring R] (q t : R) {n : ℕ} (hn : 2 ≤ n) :
    ∑ w ∈ (andreIIPermsN n).attach,
        q ^ des w.1 *
          t ^ (n + 1 - lastLetter w.1 (ne_nil_of_mem_andreIIPermsN (by omega) w.2)) =
      ∑ u ∈ (simsunPerms (n - 1)).attach,
        q ^ des u.1 *
          t ^ (n - lastLetter u.1 (ne_nil_of_mem_simsunPerms (by omega) u.2)) := by
  have hn1 : 1 ≤ n := by omega
  refine Finset.sum_bij (fun w _ ↦ thetaSimsunEquiv hn1 w)
    (fun _ _ ↦ Finset.mem_attach _ _)
    (fun _ _ _ _ h ↦ (thetaSimsunEquiv hn1).injective h)
    (fun u _ ↦ ⟨(thetaSimsunEquiv hn1).symm u, Finset.mem_attach _ _,
      (thetaSimsunEquiv hn1).apply_symm_apply u⟩)
    fun w _ ↦ ?_
  obtain ⟨_, hsub, _, hdes⟩ := thetaSimsun_stats hn w
  rw [hdes, hsub]

/-- Specialization of `eq_equidistribution_second` to `MvPolynomial (Fin 2) ℤ` in indeterminates
`X 0` and `X 1` for all `2 ≤ n`. -/
theorem eq_equidistribution_second_mvPolynomial {n : ℕ} (hn : 2 ≤ n) :
    ∑ w ∈ (andreIIPermsN n).attach,
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ des w.1 *
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ^
            (n + 1 - lastLetter w.1 (ne_nil_of_mem_andreIIPermsN (by omega) w.2)) =
      ∑ u ∈ (simsunPerms (n - 1)).attach,
        (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ^ des u.1 *
          (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ^
            (n - lastLetter u.1 (ne_nil_of_mem_simsunPerms (by omega) u.2)) :=
  eq_equidistribution_second (MvPolynomial.X 0) (MvPolynomial.X 1) hn

end SecondEquidistribution

end Papers.arxiv_2608_11771
