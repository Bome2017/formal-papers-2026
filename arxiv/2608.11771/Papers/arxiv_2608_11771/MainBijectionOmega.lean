module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Zhicong Lin, Yongzhou Wen, Sherry H. F. Yan, "Bijective proofs of several conjectures on
   Jacobi permutations", arXiv:2608.11771, https://arxiv.org/abs/2608.11771. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Mathlib.Algebra.MvPolynomial.Basic
public import Papers.arxiv_2608_11771.GeneratingFunction
public import Papers.arxiv_2608_11771.PhiTransform
public import Papers.arxiv_2608_11771.ThetaBijections

/-!
# The Recursive Tree Bijection `\Phi` and Main Bijection `\Omega` (`arXiv:2608.11771`)

Tree representation `xi` of Jacobi permutations, recursive tree bijection `phiMap` (`\Phi`) from
Jacobi trees to André I trees, composite permutation bijection `omegaMain`
(`\Omega = \theta^{-1} \circ \Phi \circ \xi`) from Jacobi permutations to André I permutations,
preservation of `(ascbot, last?)` onto `(desbot, first?)`, the multivariate set-valued generating
polynomial identity, and the refined and unrefined equidistributions of ascents and descents,
proved under standard Lean axioms for Zhicong Lin, Yongzhou Wen, and Sherry H. F. Yan,
*Bijective proofs of several conjectures on Jacobi permutations*
(`Jacobi-V0804.tex`, Section 1, lines 340–376, and Section 3,
lines 1455–1518 and 1995–2545).

## Main declarations

- **Tree representation of Jacobi permutations**: `xi`, `xiInv`, `xi_example_19`, `xiInv_xi`,
  `IsIncBinTree.xi_xiInv`, `isJacobiTree_xi_iff`, `lem_xi`, `lem_xi_stats`, `lem_xi_eq_pair`,
  `card_jacobiPerms_eq_card_jacobiTrees`.
- **Recursive tree bijection `\Phi`**: `phiMap`, `phiMapInv`, `figPhiDecompL`, `figPhiDecompR`,
  `figPhiDecompPhiR`, `fig_Phi_decomp_checks`, `phiMap_figPhiT0_eq_fig2RightTree`, `lem_Phi`,
  `phiMapInv_phiMap`, `phiMap_injective_on_jacobiTrees`, `thm_Phi`, `thm_Phi_stats`.
- **Composite bijection `\Omega` and equidistributions**: `omegaMain`, `omegaMainInv`,
  `omegaMain_example_19`, `omegaMainEquiv`, `thm_main`, `thm_main_guarded`,
  `ne_nil_of_mem_jacobiPermsN`, `ne_nil_of_mem_andreIPermsN`, `setWeightMonomial`, `eq_Omega`,
  `conjecture_3`, `conjecture_3_guarded`, `eq_J_last_right`.

## Source correspondence

`Jacobi-V0804.tex`:
- Section 1, line 344 (`eq-J-last`, second equality
  $j^{\mathrm{asc}}_{n,k} = a^{\mathrm{des}}_{n,k}$):
  `eq_J_last_right`.
- Section 1, lines 357–358 (`con3`, Conjecture 3): `conjecture_3`, `conjecture_3_guarded`.
- Section 1, lines 365–375 (`thm-main`, `eq-omega`, `eq-Omega`), and Section 3, lines 2541–2543:
  `omegaMain`, `omegaMainEquiv`, `thm_main`, `thm_main_guarded`, `setWeightMonomial`, `eq_Omega`.
- Section 3, lines 1455–1493 (`thm-xi`, `eq-xi`): `xi`, `xiInv`, `xi_example_19`,
  `isJacobiTree_xi_iff`, `lem_xi`, `lem_xi_stats`, `lem_xi_eq_pair`,
  `card_jacobiPerms_eq_card_jacobiTrees`.
- Section 3, lines 1512–1517 (`thm-Phi`, `eq-Phi`) and lines 1995–2537
  (`fig:Phi-RL-decomposition`, `lem-Phi`, `eq:lefttop-first`): `phiMap`, `phiMapInv`,
  `figPhiDecompL`, `figPhiDecompR`, `figPhiDecompPhiR`, `fig_Phi_decomp_checks`,
  `phiMap_figPhiT0_eq_fig2RightTree`, `lem_Phi`, `phiMapInv_phiMap`, `thm_Phi`, `thm_Phi_stats`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_11771

/-! ### 1. Tree representation `xi` of Jacobi permutations (`thm-xi`, `eq-xi`, lines 1455–1493) -/

section XiBijection

private lemma subtype_val_ext {α : Type*} {p : α → Prop} {x y : Subtype p} (h : x.1 = y.1) :
    x = y := by
  cases x; cases y; cases h; rfl

/-- Fuel-bounded structural helper for `xi`, enabling direct kernel reduction. -/
@[expose] def xiAux : ℕ → List ℕ → BinaryTree ℕ
  | 0, _ => .nil
  | _ + 1, [] => .nil
  | fuel + 1, x :: xs =>
    let p := splitMin (x :: xs) (List.cons_ne_nil x xs)
    .node p.2.1 (xiAux fuel p.2.2) (xiAux fuel p.1)

private lemma xiAux_eq_of_le :
    ∀ {fuel₁ fuel₂ : ℕ} {w : List ℕ},
      w.length ≤ fuel₁ → w.length ≤ fuel₂ → xiAux fuel₁ w = xiAux fuel₂ w
  | 0, fuel₂, w, hf₁, _ => by
    rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hf₁)]
    cases fuel₂ <;> rfl
  | _ + 1, 0, w, _, hf₂ => by
    rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero hf₂)]; rfl
  | _ + 1, _ + 1, [], _, _ => rfl
  | f₁ + 1, f₂ + 1, x :: xs, hf₁, hf₂ => by
    have hr := splitMin_length_right_lt (x :: xs) (List.cons_ne_nil x xs)
    have hl := splitMin_length_left_lt (x :: xs) (List.cons_ne_nil x xs)
    simp only [List.length_cons] at hf₁ hf₂ hr hl
    dsimp only [xiAux]
    congr 1
    · exact xiAux_eq_of_le (by omega) (by omega)
    · exact xiAux_eq_of_le (by omega) (by omega)

/-- Recursive map sending a word `w : List ℕ` to a binary tree by placing `min(w)` at the root,
attaching `xi v` as the left subtree, and attaching `xi u` as the right subtree for the minimum
split `w = u ++ [min(w)] ++ v`. -/
@[expose] def xi (w : List ℕ) : BinaryTree ℕ :=
  xiAux w.length w

@[simp, grind =] theorem xi_nil : xi [] = .nil := rfl

theorem xi_ne_nil {w : List ℕ} (hw : w ≠ []) :
    xi w = let p := splitMin w hw; .node p.2.1 (xi p.2.2) (xi p.1) := by
  cases w with
  | nil => exact absurd rfl hw
  | cons x xs =>
    have hr := splitMin_length_right_lt (x :: xs) (List.cons_ne_nil x xs)
    have hl := splitMin_length_left_lt (x :: xs) (List.cons_ne_nil x xs)
    simp only [List.length_cons] at hr hl
    dsimp only [xi, List.length_cons, xiAux]
    congr 1
    · exact xiAux_eq_of_le (by omega) le_rfl
    · exact xiAux_eq_of_le (by omega) le_rfl

@[simp, grind =] theorem xi_singleton (a : ℕ) : xi [a] = .node a .nil .nil := rfl

@[simp, grind =] theorem xi_eq_nil_iff {w : List ℕ} : xi w = .nil ↔ w = [] := by
  by_cases hw : w = []
  · subst hw; simp
  · rw [xi_ne_nil hw]; simp [hw]

theorem xi_ne_nil_iff {w : List ℕ} : xi w ≠ .nil ↔ w ≠ [] := xi_eq_nil_iff.not

/-- Explicit characterization of `xi w` on a duplicate-free word split around its minimum. -/
theorem xi_split {w α β : List ℕ} {m : ℕ} (hw : w ≠ []) (hnd : w.Nodup)
    (happ : w = α ++ [m] ++ β) (ha : ∀ a ∈ α, m < a) (hb : ∀ b ∈ β, m < b) :
    xi w = .node m (xi β) (xi α) := by
  rw [xi_ne_nil hw, (splitMin_eq_iff hw hnd).mpr ⟨happ, ha, hb⟩]

theorem xi_append_singleton_append {α β : List ℕ} {m : ℕ}
    (hnd : (α ++ [m] ++ β).Nodup) (ha : ∀ a ∈ α, m < a) (hb : ∀ b ∈ β, m < b) :
    xi (α ++ [m] ++ β) = .node m (xi β) (xi α) :=
  xi_split (by simp) hnd rfl ha hb

/-- Inverse traversal of `xi`, reading the right subtree, the root label, and then the left
subtree. -/
@[expose] def xiInv : BinaryTree ℕ → List ℕ
  | .nil => []
  | .node m l r => xiInv r ++ [m] ++ xiInv l

@[simp, grind =] theorem xiInv_nil : xiInv .nil = [] := rfl

@[simp, grind =] theorem xiInv_node (m : ℕ) (l r : BinaryTree ℕ) :
    xiInv (.node m l r) = xiInv r ++ [m] ++ xiInv l := rfl

@[simp, grind =] theorem xiInv_eq_nil_iff {T : BinaryTree ℕ} :
    xiInv T = [] ↔ T = .nil := by cases T <;> simp

@[simp] theorem xiInv_length (T : BinaryTree ℕ) : (xiInv T).length = T.numNodes := by
  induction T with
  | nil => simp
  | node _ _ _ ihl ihr => simp [ihl, ihr]; omega

@[simp] theorem xiInv_toFinset (T : BinaryTree ℕ) : (xiInv T).toFinset = labelSet T := by
  induction T with
  | nil => simp
  | node v l r ihl ihr =>
    ext x; simp only [xiInv_node, List.toFinset_append, List.toFinset_cons, List.toFinset_nil,
      insert_empty_eq, Finset.mem_union, Finset.mem_singleton, ihl, ihr, labelSet_node,
      Finset.mem_insert]; tauto

private lemma mem_labelSet_iff_mem_xiInv {T : BinaryTree ℕ} {x : ℕ} :
    x ∈ labelSet T ↔ x ∈ xiInv T := by
  rw [← xiInv_toFinset, List.mem_toFinset]

private lemma xiInv_perm_inorder : ∀ T : BinaryTree ℕ, (xiInv T).Perm (inorder T)
  | .nil => List.Perm.refl _
  | .node v l r => by
    rw [xiInv_node, inorder_node, List.append_assoc, List.singleton_append,
      List.append_assoc, List.singleton_append]
    have hp1 : (xiInv r ++ v :: xiInv l).Perm (inorder r ++ v :: inorder l) :=
      (xiInv_perm_inorder r).append ((xiInv_perm_inorder l).cons v)
    have hp2 : (inorder r ++ v :: inorder l).Perm ((v :: inorder l) ++ inorder r) :=
      List.perm_append_comm
    have hp3 : (inorder l ++ v :: inorder r).Perm (v :: (inorder l ++ inorder r)) :=
      List.perm_middle
    exact hp1.trans (hp2.trans hp3.symm)

private lemma isDistinctLabels_iff_xiInv_nodup (T : BinaryTree ℕ) :
    isDistinctLabels T ↔ (xiInv T).Nodup := by
  rw [isDistinctLabels_def]
  exact (xiInv_perm_inorder T).symm.nodup_iff

/-- Concrete verification of `xi` and `xiInv` on the running length-`19` Jacobi permutation
example. -/
theorem xi_example_19 :
    xi [8, 7, 1, 3, 2, 6, 10, 14, 11, 9, 4, 18, 17, 13, 19, 15, 5, 16, 12] = figPhiT0 ∧
      xiInv figPhiT0 =
        [8, 7, 1, 3, 2, 6, 10, 14, 11, 9, 4, 18, 17, 13, 19, 15, 5, 16, 12] := by
  decide

/-- Left-inverse identity `xiInv (xi w) = w` for all words `w : List ℕ`. -/
@[simp, grind =] theorem xiInv_xi (w : List ℕ) : xiInv (xi w) = w := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind k ih =>
    subst hn; by_cases hw : w = []
    · subst hw; simp
    · rw [xi_ne_nil hw]; dsimp only
      rw [xiInv_node, ih _ (splitMin_length_left_lt w hw) _ rfl,
        ih _ (splitMin_length_right_lt w hw) _ rfl, splitMin_append w hw]

@[simp, grind =] theorem labelSet_xi (w : List ℕ) : labelSet (xi w) = w.toFinset := by
  rw [← xiInv_toFinset, xiInv_xi]

@[simp] theorem numNodes_xi (w : List ℕ) : (xi w).numNodes = w.length := by
  rw [← xiInv_length, xiInv_xi]

@[simp, grind =] theorem isDistinctLabels_xi_iff (w : List ℕ) :
    isDistinctLabels (xi w) ↔ w.Nodup := by
  rw [isDistinctLabels_iff_xiInv_nodup, xiInv_xi]

private lemma isHeapOrdered_xi : ∀ {w : List ℕ}, w.Nodup → isHeapOrdered (xi w) := by
  intro w
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind k ih =>
    intro hnd; subst hn; by_cases hw : w = []
    · subst hw; simp
    · rw [xi_ne_nil hw]; dsimp only
      rw [isHeapOrdered_node_iff, labelSet_xi, labelSet_xi]
      exact ⟨fun b hb ↦ splitMin_lt_right hw hnd (List.mem_toFinset.mp hb),
        fun a ha ↦ splitMin_lt_left hw (List.mem_toFinset.mp ha),
        ih _ (splitMin_length_right_lt w hw) rfl (splitMin_nodup_right hw hnd),
        ih _ (splitMin_length_left_lt w hw) rfl (splitMin_nodup_left hw hnd)⟩

@[simp, grind =] theorem isIncBinTree_xi_iff {S : Finset ℕ} {w : List ℕ} :
    IsIncBinTree S (xi w) ↔ IsPermOf S w := by
  rw [isIncBinTree_def, isDistinctLabels_xi_iff, labelSet_xi, isPermOf_def]
  exact ⟨fun ⟨hnd, _, hset⟩ ↦ ⟨hnd, hset⟩, fun ⟨hnd, hset⟩ ↦ ⟨hnd, isHeapOrdered_xi hnd, hset⟩⟩

private lemma xi_xiInv_of_distinct_heap {T : BinaryTree ℕ} (hd : isDistinctLabels T)
    (hh : isHeapOrdered T) : xi (xiInv T) = T := by
  induction T with
  | nil => simp
  | node v l r ihl ihr =>
    have hnd : (xiInv r ++ [v] ++ xiInv l).Nodup :=
      xiInv_node v l r ▸ (isDistinctLabels_iff_xiInv_nodup (.node v l r)).mp hd
    rw [xiInv_node, xi_append_singleton_append hnd
        (fun a ha ↦ isHeapOrdered_lt_right hh (mem_labelSet_iff_mem_xiInv.mpr ha))
        (fun b hb ↦ isHeapOrdered_lt_left hh (mem_labelSet_iff_mem_xiInv.mpr hb)),
      ihl (isDistinctLabels_left hd) (isHeapOrdered_left hh),
      ihr (isDistinctLabels_right hd) (isHeapOrdered_right hh)]

/-- Right-inverse identity `xi (xiInv T) = T` on increasing binary trees. -/
theorem IsIncBinTree.xi_xiInv {S : Finset ℕ} {T : BinaryTree ℕ} (hT : IsIncBinTree S T) :
    xi (xiInv T) = T :=
  xi_xiInv_of_distinct_heap hT.distinctLabels hT.heapOrdered

private lemma even_numNodes_iff_even_rightArm_of_isJacobiSubtree :
    ∀ {U : BinaryTree ℕ}, IsJacobiSubtree U → (Even U.numNodes ↔ Even (rightArm U).length)
  | .nil, _ => by simp
  | .node v l r, h => by
    rcases (isJacobiSubtree_node_iff v l r).mp h with ⟨hl_arm, hl, hr⟩
    rcases (even_numNodes_iff_even_rightArm_of_isJacobiSubtree hl).mpr hl_arm with ⟨k, hk⟩
    have ihr := even_numNodes_iff_even_rightArm_of_isJacobiSubtree hr
    simp only [BinaryTree.numNodes, rightArm_node, List.length_cons, hk]
    have h1 : Even (k + k + r.numNodes + 1) ↔ ¬ Even r.numNodes := by
      constructor
      · rintro ⟨j, hj⟩ ⟨m, hm⟩; omega
      · intro hne; rcases Nat.not_even_iff_odd.mp hne with ⟨m, hm⟩; exact ⟨k + m + 1, by omega⟩
    have h2 : Even ((rightArm r).length + 1) ↔ ¬ Even (rightArm r).length := by
      constructor
      · rintro ⟨j, hj⟩ ⟨m, hm⟩; omega
      · intro hne; rcases Nat.not_even_iff_odd.mp hne with ⟨m, hm⟩; exact ⟨m + 1, by omega⟩
    rw [h1, h2, ihr]

private lemma isJacobiSubtree_xi_iff :
    ∀ {w : List ℕ}, w.Nodup → (IsJacobiSubtree (xi w) ↔ IsJacobiPerm w) := by
  intro w
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind k ih =>
    intro hnd; subst hn; by_cases hw : w = []
    · subst hw; simp
    · rw [xi_ne_nil hw]; dsimp only
      rw [isJacobiSubtree_node_iff, isJacobiPerm_ne_nil_iff hw]
      have ihr := ih _ (splitMin_length_right_lt w hw) rfl (splitMin_nodup_right hw hnd)
      have ihl := ih _ (splitMin_length_left_lt w hw) rfl (splitMin_nodup_left hw hnd)
      constructor
      · rintro ⟨harm, hsub_r, hsub_l⟩
        have hev : Even (splitMin w hw).2.2.length := by
          rw [← numNodes_xi]
          exact (even_numNodes_iff_even_rightArm_of_isJacobiSubtree hsub_r).mpr harm
        exact ⟨hnd, ihl.mp hsub_l, ihr.mp hsub_r, hev⟩
      · rintro ⟨_, hj_l, hj_r, hev⟩
        have hsub_r : IsJacobiSubtree (xi (splitMin w hw).2.2) := ihr.mpr hj_r
        have harm : Even (rightArm (xi (splitMin w hw).2.2)).length :=
          (even_numNodes_iff_even_rightArm_of_isJacobiSubtree hsub_r).mp
            (by rwa [numNodes_xi])
        exact ⟨harm, hsub_r, ihl.mpr hj_l⟩

/-- The tree `xi w` is a Jacobi tree on `S` if and only if `w` is a Jacobi permutation of `S`. -/
@[simp, grind =] theorem isJacobiTree_xi_iff {S : Finset ℕ} {w : List ℕ} :
    IsJacobiTree S (xi w) ↔ w ∈ jacobiPerms S := by
  rw [isJacobiTree_def, isIncBinTree_xi_iff, mem_jacobiPerms_iff]
  exact ⟨fun ⟨hp, hs⟩ ↦ ⟨hp, (isJacobiSubtree_xi_iff hp.1).mp hs⟩,
    fun ⟨hp, hj⟩ ↦ ⟨hp, (isJacobiSubtree_xi_iff hp.1).mpr hj⟩⟩

/-- For any Jacobi tree `T` on `S`, `xiInv T` is a Jacobi permutation of `S`. -/
theorem IsJacobiTree.xiInv_mem {S : Finset ℕ} {T : BinaryTree ℕ} (hT : IsJacobiTree S T) :
    xiInv T ∈ jacobiPerms S :=
  isJacobiTree_xi_iff.mp (by rw [hT.incBinTree.xi_xiInv]; exact hT)

/-- On any heap-ordered binary tree `T`, the ascent-bottom set of `xiInv T` equals `leftTops T`. -/
theorem ascbot_xiInv_eq_leftTops {T : BinaryTree ℕ} (h : isHeapOrdered T) :
    ascbot (xiInv T) = leftTops T := by
  induction T with
  | nil => simp
  | node v l r ihl ihr =>
    rw [xiInv_node,
      ascbot_split_min (fun a ha ↦ isHeapOrdered_lt_right h (mem_labelSet_iff_mem_xiInv.mpr ha))
        (fun b hb ↦ isHeapOrdered_lt_left h (mem_labelSet_iff_mem_xiInv.mpr hb)),
      ihl (isHeapOrdered_left h), ihr (isHeapOrdered_right h), leftTops_node,
      Finset.union_comm (leftTops r) (leftTops l)]
    simp

/-- For any duplicate-free word `w`, `ascbot w` equals `leftTops (xi w)`. -/
theorem ascbot_eq_leftTops_xi {w : List ℕ} (hnd : w.Nodup) :
    ascbot w = leftTops (xi w) := by
  conv_lhs => rw [← xiInv_xi w]
  exact ascbot_xiInv_eq_leftTops (isHeapOrdered_xi hnd)

/-- For any binary tree `T`, `firstTree? T` equals `last? (xiInv T)`. -/
theorem firstTree?_eq_last?_xiInv (T : BinaryTree ℕ) :
    firstTree? T = last? (xiInv T) := by
  induction T with
  | nil => simp
  | node v l r ihl _ =>
    rw [firstTree?_node, xiInv_node, last?_append_singleton_append, ihl]; simp

@[simp, grind =] theorem firstTree?_xi (w : List ℕ) : firstTree? (xi w) = last? w := by
  rw [firstTree?_eq_last?_xiInv, xiInv_xi]

/-- Bijection induced by `xi` between Jacobi permutations of `S` and Jacobi trees on `S`. -/
def lem_xi (S : Finset ℕ) :
    { w : List ℕ // w ∈ jacobiPerms S } ≃ { T : BinaryTree ℕ // IsJacobiTree S T } where
  toFun w := ⟨xi w.1, isJacobiTree_xi_iff.mpr w.2⟩
  invFun T := ⟨xiInv T.1, T.2.xiInv_mem⟩
  left_inv w := subtype_val_ext (xiInv_xi w.1)
  right_inv T := subtype_val_ext T.2.incBinTree.xi_xiInv

@[simp] theorem lem_xi_apply_coe (S : Finset ℕ) (w : { w : List ℕ // w ∈ jacobiPerms S }) :
    (lem_xi S w).1 = xi w.1 := by
  rw [lem_xi]; rfl

@[simp] theorem lem_xi_symm_apply_coe (S : Finset ℕ)
    (T : { T : BinaryTree ℕ // IsJacobiTree S T }) :
    ((lem_xi S).symm T).1 = xiInv T.1 := by
  rw [lem_xi]; rfl

/-- The bijection `lem_xi` maps `(ascbot, last?)` on Jacobi permutations to
`(leftTops, firstTree?)` on Jacobi trees. -/
theorem lem_xi_stats (S : Finset ℕ) (w : { w : List ℕ // w ∈ jacobiPerms S }) :
    ascbot w.1 = leftTops (lem_xi S w).1 ∧ last? w.1 = firstTree? (lem_xi S w).1 :=
  ⟨ascbot_eq_leftTops_xi (mem_jacobiPerms_iff.mp w.2).1.1, (firstTree?_xi w.1).symm⟩

/-- Tuple form of statistic preservation under `lem_xi`. -/
theorem lem_xi_eq_pair (S : Finset ℕ) (w : { w : List ℕ // w ∈ jacobiPerms S }) :
    (ascbot w.1, last? w.1) = (leftTops (lem_xi S w).1, firstTree? (lem_xi S w).1) :=
  Prod.ext (lem_xi_stats S w).1 (lem_xi_stats S w).2

/-- Equinumerosity of Jacobi permutations of `S` and Jacobi trees on `S`. -/
theorem card_jacobiPerms_eq_card_jacobiTrees (S : Finset ℕ) :
    (jacobiPerms S).card = (jacobiTrees S).card :=
  Finset.card_bij (fun w _ ↦ xi w)
    (fun _ hw ↦ mem_jacobiTrees_iff.mpr (isJacobiTree_xi_iff.mpr hw))
    (fun _ _ _ _ h ↦ by simpa only [xiInv_xi] using congrArg xiInv h)
    (fun T hT ↦
      let hJ := mem_jacobiTrees_iff.mp hT
      ⟨xiInv T, hJ.xiInv_mem, hJ.incBinTree.xi_xiInv⟩)

end XiBijection

/-! ### 2. Recursive tree bijection `phiMap` (`\Phi`, `fig:Phi-RL-decomposition`, `lem-Phi`,
`thm-Phi`, lines 1512–1517 and 1995–2537) -/

section PhiMapBijection

private lemma numNodes_node_eq (v : ℕ) (l r : BinaryTree ℕ) :
    (BinaryTree.node v l r).numNodes = l.numNodes + r.numNodes + 1 := rfl

/-- Fuel-bounded structural helper for `phiMap`, enabling direct kernel reduction. -/
@[expose] def phiMapAux : ℕ → BinaryTree ℕ → BinaryTree ℕ
  | 0, _ => .nil
  | _ + 1, .nil => .nil
  | fuel + 1, .node v l r =>
    match phiTransform (.node v l r) with
    | .nil => .nil
    | .node x L R => .node x (phiMapAux fuel L) (phiMapAux fuel R)

private lemma phiMapAux_eq_of_le :
    ∀ {fuel₁ fuel₂ : ℕ} {T : BinaryTree ℕ},
      T.numNodes ≤ fuel₁ → T.numNodes ≤ fuel₂ → phiMapAux fuel₁ T = phiMapAux fuel₂ T
  | 0, fuel₂, T, hf₁, _ => by
    cases T with
    | nil => cases fuel₂ <;> rfl
    | node v l r => rw [numNodes_node_eq] at hf₁; omega
  | _ + 1, 0, T, _, hf₂ => by
    cases T with
    | nil => rfl
    | node v l r => rw [numNodes_node_eq] at hf₂; omega
  | _ + 1, _ + 1, .nil, _, _ => rfl
  | f₁ + 1, f₂ + 1, .node v l r, hf₁, hf₂ => by
    obtain ⟨L, R, hphi⟩ := exists_phiTransform_node v l r
    have hn : (BinaryTree.node v L R).numNodes = (BinaryTree.node v l r).numNodes :=
      hphi ▸ numNodes_phiTransform (.node v l r)
    rw [numNodes_node_eq, numNodes_node_eq] at hn
    rw [numNodes_node_eq] at hf₁ hf₂
    dsimp only [phiMapAux]
    rw [hphi]
    dsimp only
    congr 1
    · exact phiMapAux_eq_of_le (by omega) (by omega)
    · exact phiMapAux_eq_of_le (by omega) (by omega)

/-- Recursive tree map `\Phi` transforming a Jacobi tree into an André I tree by applying the
root-repair transformation `phiTransform` and recursing on both root subtrees. -/
@[expose] def phiMap (T : BinaryTree ℕ) : BinaryTree ℕ :=
  phiMapAux T.numNodes T

@[simp, grind =] theorem phiMap_nil : phiMap .nil = .nil := rfl

/-- Unfolding rule for `phiMap T` when `phiTransform T = .node x L R`. -/
theorem phiMap_of_phiTransform_eq_node {T L R : BinaryTree ℕ} {x : ℕ}
    (h : phiTransform T = .node x L R) :
    phiMap T = .node x (phiMap L) (phiMap R) := by
  cases T with
  | nil => simp at h
  | node v l r =>
    have hn : (BinaryTree.node x L R).numNodes = (BinaryTree.node v l r).numNodes :=
      h ▸ numNodes_phiTransform (.node v l r)
    rw [numNodes_node_eq, numNodes_node_eq] at hn
    change phiMapAux (l.numNodes + r.numNodes + 1) (.node v l r) =
      .node x (phiMapAux L.numNodes L) (phiMapAux R.numNodes R)
    dsimp only [phiMapAux]
    rw [h]
    dsimp only
    congr 1
    · exact phiMapAux_eq_of_le (by omega) le_rfl
    · exact phiMapAux_eq_of_le (by omega) le_rfl

@[simp, grind =] theorem phiMap_eq_nil_iff {T : BinaryTree ℕ} : phiMap T = .nil ↔ T = .nil := by
  cases T with
  | nil => simp
  | node v l r =>
    obtain ⟨L, R, h⟩ := exists_phiTransform_node v l r
    simp [phiMap_of_phiTransform_eq_node h]

theorem phiMap_ne_nil_iff {T : BinaryTree ℕ} : phiMap T ≠ .nil ↔ T ≠ .nil :=
  phiMap_eq_nil_iff.not

@[simp] theorem numNodes_phiMap (T : BinaryTree ℕ) : (phiMap T).numNodes = T.numNodes := by
  induction hn : T.numNodes using Nat.strong_induction_on generalizing T with
  | ind n ih =>
    subst hn
    cases T with
    | nil => simp
    | node v l r =>
      obtain ⟨L, R, hphi⟩ := exists_phiTransform_node v l r
      have hn' : (BinaryTree.node v L R).numNodes = (BinaryTree.node v l r).numNodes :=
        hphi ▸ numNodes_phiTransform (.node v l r)
      rw [numNodes_node_eq, numNodes_node_eq] at hn'
      have hL : L.numNodes < (BinaryTree.node v l r).numNodes := by rw [numNodes_node_eq]; omega
      have hR : R.numNodes < (BinaryTree.node v l r).numNodes := by rw [numNodes_node_eq]; omega
      rw [phiMap_of_phiTransform_eq_node hphi, numNodes_node_eq, numNodes_node_eq,
        ih L.numNodes hL L rfl, ih R.numNodes hR R rfl]
      omega

/-- Explicit inverse tree map to `phiMap`, recursively inverting the left and right subtrees and
applying `phiTransformInv` at the root. -/
@[expose] def phiMapInv : BinaryTree ℕ → BinaryTree ℕ
  | .nil => .nil
  | .node x L' R' => phiTransformInv (.node x (phiMapInv L') (phiMapInv R'))

@[simp, grind =] theorem phiMapInv_nil : phiMapInv .nil = .nil := rfl

@[simp] theorem phiMapInv_node (x : ℕ) (L' R' : BinaryTree ℕ) :
    phiMapInv (.node x L' R') = phiTransformInv (.node x (phiMapInv L') (phiMapInv R')) := rfl

/-- Left subtree `L` of `phiTransform figPhiT0` in the recursive decomposition example on
`{1, ..., 19}`. -/
@[expose] def figPhiDecompL : BinaryTree ℕ :=
  .node 5 (.node 12 .nil (.node 16 .nil .nil)) (.node 17 .nil (.node 18 .nil .nil))

/-- Right subtree `R` of `phiTransform figPhiT0` in the recursive decomposition example on
`{1, ..., 19}`. -/
@[expose] def figPhiDecompR : BinaryTree ℕ :=
  .node 2
    (.node 3 .nil (.node 4
      (.node 6
        (.node 9 .nil (.node 10 (.node 11 .nil (.node 14 .nil .nil)) .nil))
        (.node 13 (.node 15 .nil (.node 19 .nil .nil)) .nil))
      .nil))
    (.node 7 .nil (.node 8 .nil .nil))

/-- Transformed right subtree `phiMap figPhiDecompR` in the recursive decomposition example on
`{1, ..., 19}`. -/
@[expose] def figPhiDecompPhiR : BinaryTree ℕ :=
  .node 2
    (.node 3 .nil .nil)
    (.node 4
      (.node 6
        (.node 9 .nil .nil)
        (.node 10 (.node 11 .nil .nil) (.node 14 .nil .nil)))
      (.node 7 .nil
        (.node 8 .nil (.node 13 (.node 15 .nil .nil) (.node 19 .nil .nil)))))

/-- Concrete verification by kernel reduction of the recursive `(L, R)` decomposition of `phiMap`
and its inverse `phiMapInv` on `figPhiT0` for `{1, ..., 19}`. -/
theorem fig_Phi_decomp_checks :
    phiTransform figPhiT0 = .node 1 figPhiDecompL figPhiDecompR ∧
      phiMap figPhiDecompL = figPhiDecompL ∧
      phiMap figPhiDecompR = figPhiDecompPhiR ∧
      phiMap figPhiT0 = .node 1 figPhiDecompL figPhiDecompPhiR ∧
      phiMapInv (.node 1 figPhiDecompL figPhiDecompPhiR) = figPhiT0 := by
  decide

/-- Exact identification of `phiMap figPhiT0` with the André I tree `fig2RightTree` (compiled
Figure 3) and recovery via `phiMapInv fig2RightTree = figPhiT0`. -/
theorem phiMap_figPhiT0_eq_fig2RightTree :
    phiMap figPhiT0 = fig2RightTree ∧ phiMapInv fig2RightTree = figPhiT0 := by
  have h1 : IsIncBinTree (posRange 19) (.node 1 figPhiDecompL figPhiDecompPhiR) := by decide
  have h2 : inorder (.node 1 figPhiDecompL figPhiDecompPhiR) =
      [12, 16, 5, 17, 18, 1, 3, 2, 9, 6, 11, 10, 14, 4, 7, 8, 15, 13, 19] := by decide
  have heq : .node 1 figPhiDecompL figPhiDecompPhiR = fig2RightTree := by
    rw [fig2RightTree_eq_theta, ← h2, h1.theta_inorder]
  exact ⟨fig_Phi_decomp_checks.2.2.2.1.trans heq, heq ▸ fig_Phi_decomp_checks.2.2.2.2⟩

/-- For any Jacobi tree `T` on `S`, `phiMap T` is an André I tree on `S` preserving both
`leftTops` and `firstTree?`. -/
theorem lem_Phi {S : Finset ℕ} {T : BinaryTree ℕ} (hT : IsJacobiTree S T) :
    IsAndreITree S (phiMap T) ∧
      leftTops (phiMap T) = leftTops T ∧
      firstTree? (phiMap T) = firstTree? T := by
  induction hn : S.card using Nat.strong_induction_on generalizing S T with
  | ind n ih =>
    subst hn
    cases T with
    | nil =>
      rcases isJacobiTree_nil_iff.mp hT with rfl
      simp
    | node v l r =>
      obtain ⟨L, R, hphi⟩ := exists_phiTransform_node v l r
      obtain ⟨hJL, hJR, hcL, hcR, hS⟩ := hT.phiTransform_subtrees hphi
      have hinc_phi : IsIncBinTree S (.node v L R) := hphi ▸ hT.isIncBinTree_phiTransform
      have handre_root : IsAndreINode (.node v L R) := hphi ▸ hT.isAndreINode_phiTransform
      have htops_phi : leftTops (.node v L R) = leftTops (.node v l r) :=
        hphi ▸ hT.leftTops_phiTransform
      have hfirst_phi : firstTree? (.node v L R) = firstTree? (.node v l r) :=
        hphi ▸ hT.firstTree?_phiTransform
      obtain ⟨ihL_A, ihL_tops, ihL_first⟩ := ih _ hcL hJL rfl
      obtain ⟨ihR_A, ihR_tops, _⟩ := ih _ hcR hJR rfl
      have hlabL : labelSet (phiMap L) = labelSet L := ihL_A.incBinTree.labelSet_eq
      have hlabR : labelSet (phiMap R) = labelSet R := ihR_A.incBinTree.labelSet_eq
      have hinc' : IsIncBinTree S (.node v (phiMap L) (phiMap R)) :=
        isIncBinTree_node_split ihL_A.incBinTree ihR_A.incBinTree hinc_phi.disjoint
          hinc_phi.notMem_left hinc_phi.notMem_right
          (fun _ hx ↦ hinc_phi.root_lt_left hx)
          (fun _ hx ↦ hinc_phi.root_lt_right hx) hS
      have handre' : IsAndreINode (.node v (phiMap L) (phiMap R)) := by
        rw [isAndreINode_node_iff, phiMap_eq_nil_iff, ne_eq, phiMap_eq_nil_iff, hlabL, hlabR,
          ← isAndreINode_node_iff v L R]
        exact handre_root
      rw [phiMap_of_phiTransform_eq_node hphi]
      refine ⟨⟨hinc', (isAndreISubtree_node_iff v _ _).mpr ⟨handre', ihL_A.subtree,
        ihR_A.subtree⟩⟩, ?_, ?_⟩
      · rw [leftTops_node, ihL_tops, ihR_tops, ← htops_phi, leftTops_node]
        simp only [phiMap_eq_nil_iff]
      · rw [firstTree?_node, ihL_first, ← hfirst_phi, firstTree?_node]
        simp only [phiMap_eq_nil_iff]

/-- Left-inverse property `phiMapInv (phiMap T) = T` for every Jacobi tree `T` on `S`. -/
theorem phiMapInv_phiMap {S : Finset ℕ} {T : BinaryTree ℕ} (hT : IsJacobiTree S T) :
    phiMapInv (phiMap T) = T := by
  induction hn : S.card using Nat.strong_induction_on generalizing S T with
  | ind n ih =>
    subst hn
    cases T with
    | nil => simp
    | node v l r =>
      obtain ⟨L, R, hphi⟩ := exists_phiTransform_node v l r
      obtain ⟨hJL, hJR, hcL, hcR, _⟩ := hT.phiTransform_subtrees hphi
      rw [phiMap_of_phiTransform_eq_node hphi, phiMapInv_node,
        ih _ hcL hJL rfl, ih _ hcR hJR rfl, ← hphi, phiTransformInv_phiTransform hT]

/-- Injectivity of `phiMap` across Jacobi trees. -/
theorem phiMap_injective_on_jacobiTrees {S S' : Finset ℕ} {T T' : BinaryTree ℕ}
    (hT : IsJacobiTree S T) (hT' : IsJacobiTree S' T') (heq : phiMap T = phiMap T') :
    T = T' := by
  rw [← phiMapInv_phiMap hT, ← phiMapInv_phiMap hT', heq]

/-- Equinumerosity of Jacobi trees and André I trees on any `S : Finset ℕ`. -/
theorem card_jacobiTrees_eq_card_andreITrees (S : Finset ℕ) :
    (jacobiTrees S).card = (andreITrees S).card := by
  rw [← card_jacobiPerms_eq_card_jacobiTrees, card_jacobiPerms_eq_card_andreIPerms,
    card_andreIPerms_eq_card_andreITrees]

private lemma image_phiMap_jacobiTrees (S : Finset ℕ) :
    (jacobiTrees S).image phiMap = andreITrees S := by
  refine Finset.eq_of_subset_of_card_le (fun T' hT' ↦ ?_) ?_
  · obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hT'
    exact mem_andreITrees_iff.mpr (lem_Phi (mem_jacobiTrees_iff.mp hT)).1
  · rw [Finset.card_image_of_injOn fun T₁ hT₁ T₂ hT₂ h ↦
        phiMap_injective_on_jacobiTrees (mem_jacobiTrees_iff.mp hT₁)
          (mem_jacobiTrees_iff.mp hT₂) h,
      card_jacobiTrees_eq_card_andreITrees]

/-- Surjectivity of `phiMap` from Jacobi trees on `S` onto André I trees on `S`. -/
theorem IsAndreITree.exists_jacobiTree_phiMap {S : Finset ℕ} {T' : BinaryTree ℕ}
    (hT' : IsAndreITree S T') : ∃ T, IsJacobiTree S T ∧ phiMap T = T' := by
  have hm : T' ∈ (jacobiTrees S).image phiMap := by
    rw [image_phiMap_jacobiTrees]; exact mem_andreITrees_iff.mpr hT'
  obtain ⟨T, hT, hphi⟩ := Finset.mem_image.mp hm
  exact ⟨T, mem_jacobiTrees_iff.mp hT, hphi⟩

/-- For any André I tree `T'` on `S`, `phiMapInv T'` is a Jacobi tree on `S`. -/
theorem IsAndreITree.isJacobiTree_phiMapInv {S : Finset ℕ} {T' : BinaryTree ℕ}
    (hT' : IsAndreITree S T') : IsJacobiTree S (phiMapInv T') := by
  obtain ⟨T, hT, rfl⟩ := hT'.exists_jacobiTree_phiMap
  rwa [phiMapInv_phiMap hT]

/-- Right-inverse property `phiMap (phiMapInv T') = T'` for every André I tree `T'` on `S`. -/
theorem IsAndreITree.phiMap_phiMapInv {S : Finset ℕ} {T' : BinaryTree ℕ}
    (hT' : IsAndreITree S T') : phiMap (phiMapInv T') = T' := by
  obtain ⟨T, hT, rfl⟩ := hT'.exists_jacobiTree_phiMap
  rw [phiMapInv_phiMap hT]

/-- Bijection between Jacobi trees on `S` and André I trees on `S` induced by `phiMap`. -/
def thm_Phi (S : Finset ℕ) :
    { T : BinaryTree ℕ // IsJacobiTree S T } ≃ { T' : BinaryTree ℕ // IsAndreITree S T' } where
  toFun T := ⟨phiMap T.1, (lem_Phi T.2).1⟩
  invFun T' := ⟨phiMapInv T'.1, T'.2.isJacobiTree_phiMapInv⟩
  left_inv T := subtype_val_ext (phiMapInv_phiMap T.2)
  right_inv T' := subtype_val_ext T'.2.phiMap_phiMapInv

@[simp] theorem thm_Phi_apply_coe (S : Finset ℕ) (T : { T : BinaryTree ℕ // IsJacobiTree S T }) :
    (thm_Phi S T).1 = phiMap T.1 := by
  rw [thm_Phi]; rfl

@[simp] theorem thm_Phi_symm_apply_coe (S : Finset ℕ)
    (T' : { T' : BinaryTree ℕ // IsAndreITree S T' }) :
    ((thm_Phi S).symm T').1 = phiMapInv T'.1 := by
  rw [thm_Phi]; rfl

/-- Preservation of `(leftTops, firstTree?)` under the tree bijection `thm_Phi S`. -/
theorem thm_Phi_stats (S : Finset ℕ) (T : { T : BinaryTree ℕ // IsJacobiTree S T }) :
    (leftTops T.1, firstTree? T.1) =
      (leftTops (thm_Phi S T).1, firstTree? (thm_Phi S T).1) :=
  Prod.ext (lem_Phi T.2).2.1.symm (lem_Phi T.2).2.2.symm

end PhiMapBijection

/-! ### 3. Composite bijection `\Omega`, `thm-main`, `eq-Omega`, `con3`, and `eq-J-last`
(lines 343–344, 357–358, 365–375, and 2541–2543) -/

section MainOmegaBijection

/-- Composite map `\Omega = \theta^{-1} \circ \Phi \circ \xi` sending a Jacobi permutation to an
André I permutation. -/
@[expose] def omegaMain (w : List ℕ) : List ℕ := inorder (phiMap (xi w))

theorem omegaMain_def (w : List ℕ) : omegaMain w = inorder (phiMap (xi w)) := rfl

/-- Explicit inverse map `\Omega^{-1} = \xi^{-1} \circ \Phi^{-1} \circ \theta` sending an André I
permutation to a Jacobi permutation. -/
@[expose] def omegaMainInv (w' : List ℕ) : List ℕ := xiInv (phiMapInv (theta w'))

theorem omegaMainInv_def (w' : List ℕ) : omegaMainInv w' = xiInv (phiMapInv (theta w')) := rfl

/-- Concrete verification of `omegaMain` and `omegaMainInv` on the length-`19` running example. -/
theorem omegaMain_example_19 :
    omegaMain [8, 7, 1, 3, 2, 6, 10, 14, 11, 9, 4, 18, 17, 13, 19, 15, 5, 16, 12] =
        [12, 16, 5, 17, 18, 1, 3, 2, 9, 6, 11, 10, 14, 4, 7, 8, 15, 13, 19] ∧
      omegaMainInv [12, 16, 5, 17, 18, 1, 3, 2, 9, 6, 11, 10, 14, 4, 7, 8, 15, 13, 19] =
        [8, 7, 1, 3, 2, 6, 10, 14, 11, 9, 4, 18, 17, 13, 19, 15, 5, 16, 12] := by
  refine ⟨by decide, ?_⟩
  rw [omegaMainInv_def, ← fig2RightTree_eq_theta, phiMap_figPhiT0_eq_fig2RightTree.2]
  exact xi_example_19.2

/-- Bijection `\Omega = \theta^{-1} \circ \Phi \circ \xi` between Jacobi permutations of `S` and
André I permutations of `S`. -/
def omegaMainEquiv (S : Finset ℕ) :
    { w : List ℕ // w ∈ jacobiPerms S } ≃ { w' : List ℕ // w' ∈ andreIPerms S } :=
  (lem_xi S).trans ((thm_Phi S).trans (lem_theta_andre1 S).symm)

@[simp] theorem omegaMainEquiv_apply_coe (S : Finset ℕ)
    (w : { w : List ℕ // w ∈ jacobiPerms S }) :
    (omegaMainEquiv S w).1 = omegaMain w.1 := by
  simp [omegaMainEquiv, omegaMain_def]

@[simp] theorem omegaMainEquiv_symm_apply_coe (S : Finset ℕ)
    (w' : { w' : List ℕ // w' ∈ andreIPerms S }) :
    ((omegaMainEquiv S).symm w').1 = omegaMainInv w'.1 := by
  simp [omegaMainEquiv, omegaMainInv_def]

/-- Main statistic-preserving property of `omegaMainEquiv`: for any finite set `S : Finset ℕ` and
any Jacobi permutation `w` of `S`, `(ascbot w, last? w)` equals
`(desbot (\Omega w), first? (\Omega w))`. -/
theorem thm_main (S : Finset ℕ) (w : { w : List ℕ // w ∈ jacobiPerms S }) :
    (ascbot w.1, last? w.1) = (desbot (omegaMainEquiv S w).1, first? (omegaMainEquiv S w).1) := by
  have htheta := lem_theta_andre1_eq_desbot_first? S (omegaMainEquiv S w)
  have hcancel : lem_theta_andre1 S (omegaMainEquiv S w) = thm_Phi S (lem_xi S w) := by
    dsimp only [omegaMainEquiv, Equiv.trans_apply]
    exact (lem_theta_andre1 S).apply_symm_apply _
  rw [hcancel] at htheta
  exact (lem_xi_eq_pair S w).trans ((thm_Phi_stats S (lem_xi S w)).trans htheta)

/-- Nonemptiness of any Jacobi permutation of a nonempty finite set `S`. -/
theorem ne_nil_of_mem_jacobiPerms {S : Finset ℕ} (hS : S.Nonempty) {w : List ℕ}
    (hw : w ∈ jacobiPerms S) : w ≠ [] :=
  (mem_jacobiPerms_iff.mp hw).1.ne_nil_of_nonempty hS

/-- Nonemptiness of any André I permutation of a nonempty finite set `S`. -/
theorem ne_nil_of_mem_andreIPerms {S : Finset ℕ} (hS : S.Nonempty) {w : List ℕ}
    (hw : w ∈ andreIPerms S) : w ≠ [] :=
  (mem_andreIPerms_iff.mp hw).1.ne_nil_of_nonempty hS

/-- Guarded version of `thm_main` for nonempty `S : Finset ℕ` using `lastLetter` and
`firstLetter`. -/
theorem thm_main_guarded {S : Finset ℕ} (hS : S.Nonempty)
    (w : { w : List ℕ // w ∈ jacobiPerms S }) :
    (ascbot w.1, lastLetter w.1 (ne_nil_of_mem_jacobiPerms hS w.2)) =
      (desbot (omegaMainEquiv S w).1,
        firstLetter (omegaMainEquiv S w).1
          (ne_nil_of_mem_andreIPerms hS (omegaMainEquiv S w).2)) := by
  have h := thm_main S w
  have h1 : ascbot w.1 = desbot (omegaMainEquiv S w).1 := congrArg Prod.fst h
  have h2 : last? w.1 = first? (omegaMainEquiv S w).1 := congrArg Prod.snd h
  rw [last?_eq_some_lastLetter (ne_nil_of_mem_jacobiPerms hS w.2),
    first?_eq_some_firstLetter (ne_nil_of_mem_andreIPerms hS (omegaMainEquiv S w).2)] at h2
  exact Prod.ext h1 (Option.some.inj h2)

/-- Nonemptiness of any Jacobi permutation in `jacobiPermsN n` for `1 ≤ n`. -/
theorem ne_nil_of_mem_jacobiPermsN {n : ℕ} (hn : 1 ≤ n) {w : List ℕ}
    (hw : w ∈ jacobiPermsN n) : w ≠ [] :=
  ne_nil_of_mem_jacobiPerms ⟨1, mem_posRange_iff.mpr ⟨le_rfl, hn⟩⟩
    (by rwa [← jacobiPermsN_def])

/-- Nonemptiness of any André I permutation in `andreIPermsN n` for `1 ≤ n`. -/
theorem ne_nil_of_mem_andreIPermsN {n : ℕ} (hn : 1 ≤ n) {w : List ℕ}
    (hw : w ∈ andreIPermsN n) : w ≠ [] :=
  ne_nil_of_mem_andreIPerms ⟨1, mem_posRange_iff.mpr ⟨le_rfl, hn⟩⟩
    (by rwa [← andreIPermsN_def])

/-- Set-valued weight monomial `q^A t^k = (∏ i ∈ A, q_i) * t^k` in `MvPolynomial (Option ℕ) ℤ`,
encoding `q_i` as `MvPolynomial.X (some i)` and `t` as `MvPolynomial.X none`. -/
noncomputable def setWeightMonomial (A : Finset ℕ) (k : ℕ) : MvPolynomial (Option ℕ) ℤ :=
  (∏ i ∈ A, MvPolynomial.X (some i)) * MvPolynomial.X none ^ k

theorem setWeightMonomial_def (A : Finset ℕ) (k : ℕ) :
    setWeightMonomial A k = (∏ i ∈ A, MvPolynomial.X (some i)) * MvPolynomial.X none ^ k := by
  rw [setWeightMonomial]

@[simp] theorem setWeightMonomial_empty (k : ℕ) :
    setWeightMonomial ∅ k = MvPolynomial.X none ^ k := by
  simp [setWeightMonomial_def]

private def omegaMainEquivN (n : ℕ) :
    { w : List ℕ // w ∈ jacobiPermsN n } ≃ { w' : List ℕ // w' ∈ andreIPermsN n } where
  toFun w :=
    let y := omegaMainEquiv (posRange n) ⟨w.1, by rw [← jacobiPermsN_def]; exact w.2⟩
    ⟨y.1, by rw [andreIPermsN_def]; exact y.2⟩
  invFun w' :=
    let x := (omegaMainEquiv (posRange n)).symm ⟨w'.1, by rw [← andreIPermsN_def]; exact w'.2⟩
    ⟨x.1, by rw [jacobiPermsN_def]; exact x.2⟩
  left_inv w := subtype_val_ext <|
    congrArg Subtype.val ((omegaMainEquiv (posRange n)).symm_apply_apply
      ⟨w.1, by rw [← jacobiPermsN_def]; exact w.2⟩)
  right_inv w' := subtype_val_ext <|
    congrArg Subtype.val ((omegaMainEquiv (posRange n)).apply_symm_apply
      ⟨w'.1, by rw [← andreIPermsN_def]; exact w'.2⟩)

@[simp] private lemma omegaMainEquivN_apply_coe (n : ℕ)
    (w : { w : List ℕ // w ∈ jacobiPermsN n }) :
    (omegaMainEquivN n w).1 = omegaMain w.1 := by
  simp [omegaMainEquivN]

/-- Multivariate set-valued generating polynomial identity equating the joint distribution of
`(ascbot, lastLetter)` on `jacobiPermsN n` with `(desbot, firstLetter)` on `andreIPermsN n` for all
`1 ≤ n`. -/
theorem eq_Omega {n : ℕ} (hn : 1 ≤ n) :
    ∑ w ∈ (jacobiPermsN n).attach,
        setWeightMonomial (ascbot w.1) (lastLetter w.1 (ne_nil_of_mem_jacobiPermsN hn w.2)) =
      ∑ w ∈ (andreIPermsN n).attach,
        setWeightMonomial (desbot w.1) (firstLetter w.1 (ne_nil_of_mem_andreIPermsN hn w.2)) := by
  refine Finset.sum_equiv (omegaMainEquivN n) (fun _ ↦ by simp) fun w _ ↦ ?_
  have hS : (posRange n).Nonempty := ⟨1, mem_posRange_iff.mpr ⟨le_rfl, hn⟩⟩
  have hg := thm_main_guarded hS ⟨w.1, by rw [← jacobiPermsN_def]; exact w.2⟩
  have h1 : ascbot w.1 = desbot (omegaMainEquivN n w).1 := by
    simpa only [omegaMainEquiv_apply_coe, omegaMainEquivN_apply_coe] using congrArg Prod.fst hg
  have h2 : lastLetter w.1 (ne_nil_of_mem_jacobiPermsN hn w.2) =
      firstLetter (omegaMainEquivN n w).1
        (ne_nil_of_mem_andreIPermsN hn (omegaMainEquivN n w).2) := by
    have hfl := congrArg Prod.snd (thm_main (posRange n)
      ⟨w.1, by rw [← jacobiPermsN_def]; exact w.2⟩)
    rw [omegaMainEquiv_apply_coe, ← omegaMainEquivN_apply_coe n w,
      last?_eq_some_lastLetter (ne_nil_of_mem_jacobiPermsN hn w.2),
      first?_eq_some_firstLetter
        (ne_nil_of_mem_andreIPermsN hn (omegaMainEquivN n w).2)] at hfl
    exact Option.some.inj hfl
  rw [h1, h2]

/-- Joint equidistribution of `(asc, last?)` on Jacobi permutations of `{1, ..., n}` with
`(des, first?)` on André I permutations of `{1, ..., n}`: `jAscLast n i k = aDesFirst n i k` for
all `n, i, k : ℕ`. -/
theorem conjecture_3 (n i k : ℕ) : jAscLast n i k = aDesFirst n i k := by
  rw [jAscLast_def, aDesFirst_def]
  refine Finset.card_bij (fun w _ ↦ omegaMain w) (fun w hw ↦ ?_)
    (fun w₁ hw₁ w₂ hw₂ h ↦ ?_) (fun w' hw' ↦ ?_)
  · obtain ⟨hw_jac, hasc, hlast⟩ := Finset.mem_filter.mp hw
    let u : { x : List ℕ // x ∈ jacobiPermsN n } := ⟨w, hw_jac⟩
    have hm := thm_main (posRange n) ⟨w, by rw [← jacobiPermsN_def]; exact hw_jac⟩
    have hbot : ascbot w = desbot (omegaMain w) := by
      simpa only [omegaMainEquiv_apply_coe] using congrArg Prod.fst hm
    have hfl : last? w = first? (omegaMain w) := by
      simpa only [omegaMainEquiv_apply_coe] using congrArg Prod.snd hm
    have hmem : omegaMain w ∈ andreIPermsN n := by
      simpa only [omegaMainEquivN_apply_coe] using (omegaMainEquivN n u).2
    refine Finset.mem_filter.mpr ⟨hmem, ?_, hfl.symm.trans hlast⟩
    rw [des_def, ← hbot, ← asc_def, hasc]
  · have heq : omegaMainEquivN n ⟨w₁, (Finset.mem_filter.mp hw₁).1⟩ =
        omegaMainEquivN n ⟨w₂, (Finset.mem_filter.mp hw₂).1⟩ :=
      subtype_val_ext (by simpa only [omegaMainEquivN_apply_coe] using h)
    exact congrArg Subtype.val ((omegaMainEquivN n).injective heq)
  · obtain ⟨hw'_and, hdes, hfirst⟩ := Finset.mem_filter.mp hw'
    let w := (omegaMainEquivN n).symm ⟨w', hw'_and⟩
    have hom : omegaMain w.1 = w' := by
      simpa only [omegaMainEquivN_apply_coe] using
        congrArg Subtype.val ((omegaMainEquivN n).apply_symm_apply ⟨w', hw'_and⟩)
    have hm := thm_main (posRange n) ⟨w.1, by rw [← jacobiPermsN_def]; exact w.2⟩
    have hbot : ascbot w.1 = desbot w' := by
      simpa only [omegaMainEquiv_apply_coe, hom] using congrArg Prod.fst hm
    have hfl : last? w.1 = first? w' := by
      simpa only [omegaMainEquiv_apply_coe, hom] using congrArg Prod.snd hm
    refine ⟨w.1, Finset.mem_filter.mpr ⟨w.2, ?_, hfl.trans hfirst⟩, hom⟩
    rw [asc_def, hbot, ← des_def, hdes]

/-- Guarded formulation of the joint `(asc, lastLetter)` and `(des, firstLetter)` equidistribution
for `1 ≤ n`. -/
theorem conjecture_3_guarded {n : ℕ} (hn : 1 ≤ n) (i k : ℕ) :
    ((jacobiPermsN n).attach.filter fun w ↦
        asc w.1 = i ∧ lastLetter w.1 (ne_nil_of_mem_jacobiPermsN hn w.2) = k).card =
      ((andreIPermsN n).attach.filter fun w ↦
        des w.1 = i ∧ firstLetter w.1 (ne_nil_of_mem_andreIPermsN hn w.2) = k).card := by
  have hL : ((jacobiPermsN n).attach.filter fun w ↦
      asc w.1 = i ∧ lastLetter w.1 (ne_nil_of_mem_jacobiPermsN hn w.2) = k).card =
        jAscLast n i k := by
    rw [jAscLast_def]
    refine Finset.card_bij (fun w _ ↦ w.1) (fun w hw ↦ ?_)
      (fun _ _ _ _ h ↦ subtype_val_ext h) (fun w hw ↦ ?_)
    · obtain ⟨_, hasc, hlast⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨w.2, hasc,
        (last?_eq_some_lastLetter (ne_nil_of_mem_jacobiPermsN hn w.2)).trans
          (congrArg some hlast)⟩
    · obtain ⟨hw_mem, hasc, hlast⟩ := Finset.mem_filter.mp hw
      refine ⟨⟨w, hw_mem⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hasc, ?_⟩, rfl⟩
      rw [last?_eq_some_lastLetter (ne_nil_of_mem_jacobiPermsN hn hw_mem)] at hlast
      exact Option.some.inj hlast
  have hR : ((andreIPermsN n).attach.filter fun w ↦
      des w.1 = i ∧ firstLetter w.1 (ne_nil_of_mem_andreIPermsN hn w.2) = k).card =
        aDesFirst n i k := by
    rw [aDesFirst_def]
    refine Finset.card_bij (fun w _ ↦ w.1) (fun w hw ↦ ?_)
      (fun _ _ _ _ h ↦ subtype_val_ext h) (fun w hw ↦ ?_)
    · obtain ⟨_, hdes, hfirst⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨w.2, hdes,
        (first?_eq_some_firstLetter (ne_nil_of_mem_andreIPermsN hn w.2)).trans
          (congrArg some hfirst)⟩
    · obtain ⟨hw_mem, hdes, hfirst⟩ := Finset.mem_filter.mp hw
      refine ⟨⟨w, hw_mem⟩, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hdes, ?_⟩, rfl⟩
      rw [first?_eq_some_firstLetter (ne_nil_of_mem_andreIPermsN hn hw_mem)] at hfirst
      exact Option.some.inj hfirst
  rw [hL, hR, conjecture_3]

/-- Equidistribution of the ascent statistic `asc` on Jacobi permutations of `{1, ..., n}` with the
descent statistic `des` on André I permutations of `{1, ..., n}`: `jAsc n k = aDes n k` for all
`n, k : ℕ`. -/
theorem eq_J_last_right (n k : ℕ) : jAsc n k = aDes n k := by
  rw [jAsc_def, aDes_def]
  refine Finset.card_bij (fun w _ ↦ omegaMain w) (fun w hw ↦ ?_)
    (fun w₁ hw₁ w₂ hw₂ h ↦ ?_) (fun w' hw' ↦ ?_)
  · obtain ⟨hw_jac, hasc⟩ := Finset.mem_filter.mp hw
    let u : { x : List ℕ // x ∈ jacobiPermsN n } := ⟨w, hw_jac⟩
    have hm := thm_main (posRange n) ⟨w, by rw [← jacobiPermsN_def]; exact hw_jac⟩
    have hbot : ascbot w = desbot (omegaMain w) := by
      simpa only [omegaMainEquiv_apply_coe] using congrArg Prod.fst hm
    have hmem : omegaMain w ∈ andreIPermsN n := by
      simpa only [omegaMainEquivN_apply_coe] using (omegaMainEquivN n u).2
    refine Finset.mem_filter.mpr ⟨hmem, ?_⟩
    rw [des_def, ← hbot, ← asc_def, hasc]
  · have heq : omegaMainEquivN n ⟨w₁, (Finset.mem_filter.mp hw₁).1⟩ =
        omegaMainEquivN n ⟨w₂, (Finset.mem_filter.mp hw₂).1⟩ :=
      subtype_val_ext (by simpa only [omegaMainEquivN_apply_coe] using h)
    exact congrArg Subtype.val ((omegaMainEquivN n).injective heq)
  · obtain ⟨hw'_and, hdes⟩ := Finset.mem_filter.mp hw'
    let w := (omegaMainEquivN n).symm ⟨w', hw'_and⟩
    have hom : omegaMain w.1 = w' := by
      simpa only [omegaMainEquivN_apply_coe] using
        congrArg Subtype.val ((omegaMainEquivN n).apply_symm_apply ⟨w', hw'_and⟩)
    have hm := thm_main (posRange n) ⟨w.1, by rw [← jacobiPermsN_def]; exact w.2⟩
    have hbot : ascbot w.1 = desbot w' := by
      simpa only [omegaMainEquiv_apply_coe, hom] using congrArg Prod.fst hm
    refine ⟨w.1, Finset.mem_filter.mpr ⟨w.2, ?_⟩, hom⟩
    rw [asc_def, hbot, ← des_def, hdes]

end MainOmegaBijection

end Papers.arxiv_2608_11771
