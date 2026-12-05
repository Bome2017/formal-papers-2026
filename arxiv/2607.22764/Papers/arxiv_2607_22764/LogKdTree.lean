module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Russell A. Brown, "A Comparison of Two
   Dynamic k-d Trees", arXiv:2607.22764, https://arxiv.org/abs/2607.22764. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.DataStructure.AVLTree.Basic
public import CslibFrontier.DataStructure.AVLTree.Erase
public import Papers.arxiv_2607_22764.SuperKey

import Mathlib.Tactic.Linarith

/-!
# Logarithmic k-d Tree Structure and Invariants

This module formalizes the logarithmic `k`-d tree key-to-multiple-values map described in
Section 2 of Russell A. Brown, *A Comparison of Two Dynamic k-d Trees* (`arXiv:2607.22764`),
built directly over `Cslib.DataStructure.AVLTree` (from `CslibFrontier`) and `BinaryTree`
(from `Mathlib`).

## Main definitions

- `SizeBound`: the logarithmic size invariant `|T_i| = 0 ∨ 2^(i-2) < |T_i| ≤ 2^i` with the
  special cases `i = 0` (`|T_0| ∈ {0, 1}`) and `i = 1` (`|T_1| ∈ {0, 1, 2}`)
  (Equation 1, `main.tex:138-145`).
- `HalfFull`: the post-rebuild half-full size guarantee `2^(i-1) < |T_i| ≤ 2^i` (or `|T_0| = 1`).
- `NonFullBound`: the non-full tree predicate `2^(i-2) < |T_i| < 2^i` (Equation 8,
  `main.tex:212-216`).
- `LogKdTree`: combined AVL dictionary, array of static `k`-d trees, AVL `k`-d index map, and
  per-tuple value `TreeSet` (`Finset β`) (`main.tex:116-134`).
- `LogKdTree.Valid`: full structural invariant coupling the AVL dictionary, static `k`-d trees,
  size bounds, cross-references, and value sets.
- `LogKdTree.firstEmpty`, `LogKdTree.sumSizes` (Equation 2, `main.tex:151`),
  `LogKdTree.firstNonFull`: tree-array scan primitives.

## Main results

- `sizeBound_iff`: uniform characterization `SizeBound i s ↔ s = 0 ∨ (2^i < 4 * s ∧ s ≤ 2^i)`.
- `LogKdTree.Valid.disjoint_trees_of_ne`: distinct static trees store disjoint tuple sets
  (preventing redundant cross-tree insertion, `main.tex:133`).
- `LogKdTree.Valid.lookup_via_avl_iff`: single-tree search via the AVL `k`-d index field
  (`main.tex:131`).
- `LogKdTree.Valid.avl_numNodes_eq_totalTuples`: the AVL dictionary size equals the sum of
  all static `k`-d tree sizes.
- `LogKdTree.Valid.avl_cachedHeight_le_two_mul_log`: logarithmic AVL height via
  `Cslib.DataStructure.AVLTree.Valid.cachedHeight_le_two_mul_log`.
- `LogKdTree.Valid.index_le_log_add_two`: sharp logarithmic bound `i ≤ Nat.log 2 n + 2` on
  every nonempty static tree index.
-/

public section

namespace Papers.arxiv_2607_22764

open Cslib.DataStructure

section SizeInvariants

/-- Equation (1) (`main.tex:138-145`): size constraint on static `k`-d tree `T_i`.
Nonempty `T_0` contains `1` tuple; nonempty `T_1` contains `1` or `2` tuples; and for `i ≥ 2`,
nonempty `T_i` satisfies `2^(i - 2) < |T_i| ≤ 2^i`. -/
def SizeBound (i s : ℕ) : Prop :=
  match i with
  | 0 => s = 0 ∨ s = 1
  | 1 => s = 0 ∨ (1 ≤ s ∧ s ≤ 2)
  | _ => s = 0 ∨ (2 ^ (i - 2) < s ∧ s ≤ 2 ^ i)

/-- Uniform arithmetic characterization of Equation (1): `|T_i| = 0` or
`2^i < 4 * |T_i|` and `|T_i| ≤ 2^i` (corresponding to `2^(i - 2) < |T_i| ≤ 2^i` over `ℚ`). -/
theorem sizeBound_iff (i s : ℕ) :
    SizeBound i s ↔ s = 0 ∨ (2 ^ i < 4 * s ∧ s ≤ 2 ^ i) := by
  match i with
  | 0 => simp only [SizeBound, pow_zero]; omega
  | 1 => simp only [SizeBound, pow_one]; omega
  | i + 2 =>
    simp only [SizeBound, Nat.add_sub_cancel]
    have hpow : 2 ^ (i + 2) = 4 * 2 ^ i := by ring
    rw [hpow]
    omega

/-- An empty static tree (`|T_i| = 0`) satisfies Equation (1) at every index `i`. -/
@[simp]
theorem sizeBound_zero (i : ℕ) : SizeBound i 0 := by
  rw [sizeBound_iff]
  exact Or.inl rfl

/-- A full static tree (`|T_i| = 2^i`) satisfies Equation (1) at every index `i`. -/
theorem sizeBound_pow (i : ℕ) : SizeBound i (2 ^ i) := by
  rw [sizeBound_iff]
  right
  have hpos : 0 < 2 ^ i := Nat.two_pow_pos i
  exact ⟨by omega, le_rfl⟩

theorem SizeBound.le_pow {i s : ℕ} (h : SizeBound i s) : s ≤ 2 ^ i := by
  rw [sizeBound_iff] at h
  rcases h with rfl | ⟨_, hle⟩
  · exact Nat.zero_le _
  · exact hle

theorem SizeBound.four_mul_gt_pow {i s : ℕ} (h : SizeBound i s) (hs : 0 < s) :
    2 ^ i < 4 * s := by
  rw [sizeBound_iff] at h
  rcases h with rfl | ⟨hgt, _⟩
  · omega
  · exact hgt

theorem SizeBound.gt_pow_sub_two {i s : ℕ} (h : SizeBound i s) (hi : 2 ≤ i) (hs : 0 < s) :
    2 ^ (i - 2) < s := by
  have h4 := h.four_mul_gt_pow hs
  have hpow : 2 ^ i = 4 * 2 ^ (i - 2) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [Nat.add_sub_cancel]
    ring
  omega

/-- Half-full post-rebuild bound: `s = 1` for `i = 0`, and `2^(i - 1) < s ≤ 2^i` for `i ≥ 1`. -/
def HalfFull (i s : ℕ) : Prop :=
  if i = 0 then s = 1 else 2 ^ (i - 1) < s ∧ s ≤ 2 ^ i

theorem sizeBound_zero_idx_iff {s : ℕ} : SizeBound 0 s ↔ s = 0 ∨ s = 1 := Iff.rfl

theorem sizeBound_one_idx_iff {s : ℕ} : SizeBound 1 s ↔ s = 0 ∨ (1 ≤ s ∧ s ≤ 2) := Iff.rfl

theorem halfFull_zero_iff {s : ℕ} : HalfFull 0 s ↔ s = 1 := by
  simp [HalfFull]

theorem halfFull_of_ne_zero_iff {i s : ℕ} (hi : i ≠ 0) :
    HalfFull i s ↔ 2 ^ (i - 1) < s ∧ s ≤ 2 ^ i := by
  simp [HalfFull, hi]

theorem HalfFull.sizeBound {i s : ℕ} (h : HalfFull i s) : SizeBound i s := by
  rw [sizeBound_iff]
  right
  unfold HalfFull at h
  split_ifs at h with hi
  · subst hi; simp [h]
  · have hpow : 2 ^ i = 2 * 2 ^ (i - 1) := by
      cases i with
      | zero => exact absurd rfl hi
      | succ m => simp [pow_succ, mul_comm]
    omega

theorem HalfFull.pos {i s : ℕ} (h : HalfFull i s) : 0 < s := by
  unfold HalfFull at h
  split_ifs at h
  · omega
  · have := Nat.two_pow_pos (i - 1); omega

/-- Equation (8) (`main.tex:212-216`): non-full static `k`-d tree condition for the improved
insertion algorithm (`2^(i - 2) < |T_i| < 2^i`, with `T_0` never non-full and `T_1` non-full
iff `|T_1| = 1`). -/
@[expose] def NonFullBound (i s : ℕ) : Prop :=
  match i with
  | 0 => False
  | 1 => s = 1
  | _ => 2 ^ (i - 2) < s ∧ s < 2 ^ i

/-- Decidable instance for `NonFullBound`. -/
instance instDecidableNonFullBound (i s : ℕ) : Decidable (NonFullBound i s) :=
  match i with
  | 0 => isFalse id
  | 1 => inferInstanceAs (Decidable (s = 1))
  | n + 2 => inferInstanceAs (Decidable (2 ^ (n + 2 - 2) < s ∧ s < 2 ^ (n + 2)))

@[simp]
theorem not_nonFullBound_zero (s : ℕ) : ¬ NonFullBound 0 s := id

/-- Under Equation (1), a tree `T_i` satisfies Equation (8) iff it is nonempty and strictly
smaller than its capacity `2^i`. -/
theorem nonFullBound_iff_of_sizeBound {i s : ℕ} (h : SizeBound i s) :
    NonFullBound i s ↔ 0 < s ∧ s < 2 ^ i := by
  match i with
  | 0 =>
    simp only [NonFullBound, pow_zero, false_iff]
    omega
  | 1 =>
    simp only [NonFullBound, pow_one]
    omega
  | i + 2 =>
    simp only [NonFullBound, Nat.add_sub_cancel]
    rw [sizeBound_iff] at h
    have hpow : 2 ^ (i + 2) = 4 * 2 ^ i := by ring
    constructor
    · intro ⟨hlo, hhi⟩
      exact ⟨by have := Nat.two_pow_pos i; omega, hhi⟩
    · intro ⟨hpos, hhi⟩
      rcases h with rfl | ⟨h4, _⟩
      · omega
      · exact ⟨by omega, hhi⟩

/-- Inserting one tuple into a non-full tree preserves Equation (1). -/
theorem NonFullBound.sizeBound_succ {i s : ℕ} (h : NonFullBound i s) :
    SizeBound i (s + 1) := by
  match i with
  | 0 => exact h.elim
  | 1 =>
    simp only [NonFullBound] at h
    subst h
    rw [sizeBound_iff]
    right
    norm_num
  | i + 2 =>
    simp only [NonFullBound, Nat.add_sub_cancel] at h
    rw [sizeBound_iff]
    right
    have hpow : 2 ^ (i + 2) = 4 * 2 ^ i := by ring
    omega

/-- If `T_i` satisfies Equation (1) and is not non-full, then `T_i` is either empty (`0`) or
completely full (`2^i`). -/
theorem eq_zero_or_eq_pow_of_not_nonFullBound {i s : ℕ} (h : SizeBound i s)
    (hnf : ¬ NonFullBound i s) : s = 0 ∨ s = 2 ^ i := by
  rw [nonFullBound_iff_of_sizeBound h] at hnf
  have hle := h.le_pow
  omega

end SizeInvariants

section TreeArrayHelpers

variable {γ : Type*}

/-- Update a list of binary trees at index `i`, extending with `.nil` slots when `L.length ≤ i`. -/
def setTreeList (L : List (BinaryTree γ)) (i : ℕ) (t : BinaryTree γ) : List (BinaryTree γ) :=
  (L ++ List.replicate (i + 1 - L.length) (.nil : BinaryTree γ)).set i t

theorem length_setTreeList (L : List (BinaryTree γ)) (i : ℕ) (t : BinaryTree γ) :
    (setTreeList L i t).length = max L.length (i + 1) := by
  simp only [setTreeList, List.length_set, List.length_append, List.length_replicate]
  omega

theorem getD_setTreeList (L : List (BinaryTree γ)) (i j : ℕ) (t : BinaryTree γ) :
    (setTreeList L i t).getD j .nil = if j = i then t else L.getD j .nil := by
  set P := L ++ List.replicate (i + 1 - L.length) (.nil : BinaryTree γ)
  have hPlen : P.length = max L.length (i + 1) := by
    simp only [P, List.length_append, List.length_replicate]
    omega
  have hiP : i < P.length := by omega
  have hPgetD : ∀ m, P.getD m .nil = L.getD m .nil := by
    intro m
    simp only [List.getD_eq_getElem?_getD]
    by_cases hm : m < L.length
    · rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem hm,
        Option.getD_some, Option.getD_some]
      exact List.getElem_append_left hm
    · by_cases hmP : m < P.length
      · rw [List.getElem?_eq_getElem hmP, List.getElem?_eq_none (Nat.le_of_not_lt hm),
          Option.getD_some, Option.getD_none, List.getElem_append_right (Nat.le_of_not_lt hm)]
        simp
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt hmP),
          List.getElem?_eq_none (Nat.le_of_not_lt hm)]
  change (P.set i t).getD j .nil = _
  split_ifs with hji
  · subst hji
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [List.length_set]; exact hiP),
      Option.getD_some, List.getElem_set_self]
  · rw [← hPgetD j]
    simp only [List.getD_eq_getElem?_getD]
    by_cases hjP : j < P.length
    · rw [List.getElem?_eq_getElem (by rw [List.length_set]; exact hjP),
        List.getElem?_eq_getElem hjP, Option.getD_some, Option.getD_some,
        List.getElem_set_ne (Ne.symm hji)]
    · rw [List.getElem?_eq_none (by rw [List.length_set]; omega),
        List.getElem?_eq_none (Nat.le_of_not_lt hjP)]

/-- Replace every slot at index `< i` with `.nil`, preserving all slots `≥ i`. -/
def clearPrefixList (L : List (BinaryTree γ)) (i : ℕ) : List (BinaryTree γ) :=
  L.mapIdx (fun j t ↦ if j < i then .nil else t)

theorem length_clearPrefixList (L : List (BinaryTree γ)) (i : ℕ) :
    (clearPrefixList L i).length = L.length :=
  List.length_mapIdx ..

theorem getD_clearPrefixList (L : List (BinaryTree γ)) (i j : ℕ) :
    (clearPrefixList L i).getD j .nil = if j < i then .nil else L.getD j .nil := by
  simp only [List.getD_eq_getElem?_getD]
  by_cases hj : j < L.length
  · rw [List.getElem?_eq_getElem (by rw [length_clearPrefixList]; exact hj),
      List.getElem?_eq_getElem hj, Option.getD_some, Option.getD_some]
    unfold clearPrefixList
    simp [List.getElem_mapIdx]
  · rw [List.getElem?_eq_none (by rw [length_clearPrefixList]; omega),
      List.getElem?_eq_none (Nat.le_of_not_lt hj), Option.getD_none]
    simp

/-- Least index `i : ℕ` where `L.getD i .nil` is empty (`numNodes = 0`). -/
def listFirstEmpty : List (BinaryTree γ) → ℕ
  | [] => 0
  | t :: ts => if t.numNodes = 0 then 0 else listFirstEmpty ts + 1

@[simp]
theorem listFirstEmpty_nil : listFirstEmpty ([] : List (BinaryTree γ)) = 0 := by rfl

@[simp]
theorem listFirstEmpty_cons (t : BinaryTree γ) (ts : List (BinaryTree γ)) :
    listFirstEmpty (t :: ts) = if t.numNodes = 0 then 0 else listFirstEmpty ts + 1 := by rfl

theorem listFirstEmpty_le_length (L : List (BinaryTree γ)) :
    listFirstEmpty L ≤ L.length := by
  induction L with
  | nil => simp [listFirstEmpty]
  | cons t ts ih =>
    simp only [listFirstEmpty, List.length_cons]
    split_ifs <;> omega

theorem getD_listFirstEmpty_numNodes (L : List (BinaryTree γ)) :
    (L.getD (listFirstEmpty L) .nil).numNodes = 0 := by
  induction L with
  | nil => simp [listFirstEmpty, BinaryTree.numNodes]
  | cons t ts ih =>
    simp only [listFirstEmpty]
    split_ifs with h
    · simpa using h
    · simpa using ih

theorem getD_lt_listFirstEmpty_pos {L : List (BinaryTree γ)} {j : ℕ}
    (hj : j < listFirstEmpty L) : 0 < (L.getD j .nil).numNodes := by
  induction L generalizing j with
  | nil => simp [listFirstEmpty] at hj
  | cons t ts ih =>
    simp only [listFirstEmpty] at hj
    split_ifs at hj with h
    · omega
    · cases j with
      | zero => simpa using Nat.pos_of_ne_zero h
      | succ j' => exact ih (by omega)

/-- Scan from index `base` for the first slot satisfying `NonFullBound`. -/
def listFirstNonFullAux (base : ℕ) : List (BinaryTree γ) → Option ℕ
  | [] => none
  | t :: ts =>
      if NonFullBound base t.numNodes then some base
      else listFirstNonFullAux (base + 1) ts

/-- First index `i` in `L` whose tree satisfies Equation (8) (`NonFullBound`). -/
def listFirstNonFull (L : List (BinaryTree γ)) : Option ℕ :=
  listFirstNonFullAux 0 L

private theorem listFirstNonFullAux_some {base : ℕ} {L : List (BinaryTree γ)} {i : ℕ}
    (h : listFirstNonFullAux base L = some i) :
    base ≤ i ∧ i < base + L.length ∧
      NonFullBound i (L.getD (i - base) .nil).numNodes ∧
      ∀ j, base ≤ j → j < i → ¬ NonFullBound j (L.getD (j - base) .nil).numNodes := by
  induction L generalizing base with
  | nil => simp [listFirstNonFullAux] at h
  | cons t ts ih =>
    simp only [listFirstNonFullAux] at h
    split_ifs at h with hnf
    · cases h
      refine ⟨le_rfl, by simp, by simpa using hnf, fun j h1 h2 ↦ by omega⟩
    · obtain ⟨hge, hlt, hspec, hmin⟩ := ih h
      refine ⟨by omega, by simp; omega, ?_, ?_⟩
      · have hsub : i - base = (i - (base + 1)) + 1 := by omega
        rw [hsub]
        simpa using hspec
      · intro j hj1 hj2
        by_cases hjb : j = base
        · subst hjb; simpa using hnf
        · have hsub : j - base = (j - (base + 1)) + 1 := by omega
          rw [hsub]
          exact hmin j (by omega) hj2

private theorem listFirstNonFullAux_none {base : ℕ} {L : List (BinaryTree γ)}
    (h : listFirstNonFullAux base L = none) (j : ℕ) (hj : base ≤ j) :
    ¬ NonFullBound j (L.getD (j - base) .nil).numNodes := by
  induction L generalizing base j with
  | nil =>
    simp only [List.getD_nil, BinaryTree.numNodes]
    cases j with
    | zero => exact not_nonFullBound_zero 0
    | succ m =>
      cases m with
      | zero => simp [NonFullBound]
      | succ m' => simp [NonFullBound]
  | cons t ts ih =>
    simp only [listFirstNonFullAux] at h
    split_ifs at h with hnf
    by_cases hjb : j = base
    · subst hjb; simpa using hnf
    · have hsub : j - base = (j - (base + 1)) + 1 := by omega
      rw [hsub]
      exact ih h j (by omega)

theorem listFirstNonFull_some {L : List (BinaryTree γ)} {i : ℕ}
    (h : listFirstNonFull L = some i) :
    i < L.length ∧ NonFullBound i (L.getD i .nil).numNodes ∧
      ∀ j < i, ¬ NonFullBound j (L.getD j .nil).numNodes := by
  obtain ⟨_, hlt, hnf, hmin⟩ := listFirstNonFullAux_some h
  exact ⟨by simpa using hlt, by simpa using hnf,
    fun j hj ↦ by simpa using hmin j (Nat.zero_le _) hj⟩

theorem listFirstNonFull_none {L : List (BinaryTree γ)}
    (h : listFirstNonFull L = none) (j : ℕ) :
    ¬ NonFullBound j (L.getD j .nil).numNodes := by
  simpa using listFirstNonFullAux_none h j (Nat.zero_le _)

end TreeArrayHelpers

section LogKdTreeStructure

variable {k : ℕ} {α β : Type*}

/-- A logarithmic `k`-d tree key-to-multiple-values map (`main.tex:116-134`, Figure 1):
- `avl`: AVL-tree dictionary storing the active `k`-tuples under the primary super-key
  (`Cslib.DataStructure.AVLTree` from `CslibFrontier`).
- `trees`: array of static `k`-d trees `T_0, T_1, ...` (`Mathlib`'s `BinaryTree`).
- `kdIndex`: each AVL node's `k`-d index field pointing to the unique static tree `T_i`
  containing the tuple.
- `values`: each `k`-d node's associated `TreeSet` (`Finset β`) of values. -/
@[ext]
structure LogKdTree (k : ℕ) (α β : Type*) where
  /-- AVL-tree dictionary storing the active `k`-tuples under the primary super-key. -/
  avl : AVLTree (Lex (Fin k → α))
  /-- Array of static `k`-d trees `T_0, T_1, ...`. -/
  trees : List (BinaryTree (Lex (Fin k → α)))
  /-- Each AVL node's `k`-d index pointer to the unique static tree `T_i` containing the tuple. -/
  kdIndex : Lex (Fin k → α) → Option ℕ
  /-- Each `k`-d node's associated `TreeSet` (`Finset β`) of values. -/
  values : Lex (Fin k → α) → Finset β

namespace LogKdTree

/-- The `i`-th static `k`-d tree `T_i` (returning `.nil` past the current array length). -/
def treeAt (T : LogKdTree k α β) (i : ℕ) : BinaryTree (Lex (Fin k → α)) :=
  T.trees.getD i .nil

/-- Size `|T_i|` of the `i`-th static `k`-d tree. -/
def treeSize (T : LogKdTree k α β) (i : ℕ) : ℕ :=
  (T.treeAt i).numNodes

/-- Total number of `k`-tuples stored across all static trees `T_0, T_1, ...`. -/
def totalTuples (T : LogKdTree k α β) : ℕ :=
  ∑ i ∈ Finset.range T.trees.length, T.treeSize i

/-- Index of the first empty static tree `T_i` (`|T_i| = 0`), scanning from `T_0`
(`main.tex:149`). -/
def firstEmpty (T : LogKdTree k α β) : ℕ :=
  listFirstEmpty T.trees

/-- Accumulated size `s = ∑_{j=0}^{i-1} |T_j|` of static trees preceding `T_i`
(Equation 2, `main.tex:151`). -/
def sumSizes (T : LogKdTree k α β) (i : ℕ) : ℕ :=
  ∑ j ∈ Finset.range i, T.treeSize j

/-- First non-full static tree index `i` satisfying Equation (8), scanning from `T_0`
(`main.tex:212-216`). -/
def firstNonFull (T : LogKdTree k α β) : Option ℕ :=
  listFirstNonFull T.trees

/-- The empty logarithmic `k`-d tree. -/
def empty : LogKdTree k α β :=
  ⟨.nil, [], fun _ ↦ none, fun _ ↦ ∅⟩

@[simp]
theorem treeAt_mk (a : AVLTree (Lex (Fin k → α))) (ts : List (BinaryTree (Lex (Fin k → α))))
    (idx : Lex (Fin k → α) → Option ℕ) (vals : Lex (Fin k → α) → Finset β) (i : ℕ) :
    (LogKdTree.mk a ts idx vals).treeAt i = ts.getD i .nil := by rfl

theorem treeSize_eq_numNodes (T : LogKdTree k α β) (i : ℕ) :
    T.treeSize i = (T.treeAt i).numNodes := by rfl

theorem sumSizes_eq (T : LogKdTree k α β) (i : ℕ) :
    T.sumSizes i = ∑ j ∈ Finset.range i, T.treeSize j := by rfl

theorem firstEmpty_eq (T : LogKdTree k α β) :
    T.firstEmpty = listFirstEmpty T.trees := by rfl

theorem firstNonFull_eq (T : LogKdTree k α β) :
    T.firstNonFull = listFirstNonFull T.trees := by rfl

@[simp]
theorem avl_empty : (empty (k := k) (α := α) (β := β)).avl = .nil := by rfl

@[simp]
theorem trees_empty : (empty (k := k) (α := α) (β := β)).trees = [] := by rfl

@[simp]
theorem kdIndex_empty (x : Lex (Fin k → α)) :
    (empty (k := k) (α := α) (β := β)).kdIndex x = none := by rfl

@[simp]
theorem values_empty (x : Lex (Fin k → α)) :
    (empty (k := k) (α := α) (β := β)).values x = ∅ := by rfl

theorem treeAt_with_values (T : LogKdTree k α β) (vals : Lex (Fin k → α) → Finset β) (i : ℕ) :
    ({ T with values := vals } : LogKdTree k α β).treeAt i = T.treeAt i := by
  cases T; rfl

theorem treeSize_with_values (T : LogKdTree k α β) (vals : Lex (Fin k → α) → Finset β) (i : ℕ) :
    ({ T with values := vals } : LogKdTree k α β).treeSize i = T.treeSize i := by
  cases T; rfl

theorem mem_avl_insert_iff [LinearOrder α] (x y : Lex (Fin k → α))
    (t : AVLTree (Lex (Fin k → α))) :
    y ∈ (AVLTree.insert x t).elements ↔ y = x ∨ y ∈ t.elements := by
  rw [AVLTree.elements_insert]
  exact @Finset.mem_insert _ LinearOrder.toDecidableEq _ _ _

theorem mem_avl_erase_iff [LinearOrder α] {t : AVLTree (Lex (Fin k → α))} (ht : t.Ordered)
    (x y : Lex (Fin k → α)) :
    y ∈ (AVLTree.erase x t).elements ↔ y ≠ x ∧ y ∈ t.elements := by
  rw [AVLTree.elements_erase ht x]
  exact @Finset.mem_erase _ LinearOrder.toDecidableEq _ _ _

theorem treeAt_eq_nil_of_treeSize_zero {T : LogKdTree k α β} {i : ℕ}
    (h0 : T.treeSize i = 0) : T.treeAt i = .nil := by
  rw [treeSize_eq_numNodes] at h0
  cases ht : T.treeAt i with
  | nil => rfl
  | node a l r => simp [ht, BinaryTree.numNodes] at h0

theorem treeAt_firstEmpty (T : LogKdTree k α β) : T.treeAt T.firstEmpty = .nil :=
  treeAt_eq_nil_of_treeSize_zero (getD_listFirstEmpty_numNodes T.trees)

theorem firstNonFull_some {T : LogKdTree k α β} {i : ℕ} (h : T.firstNonFull = some i) :
    NonFullBound i (T.treeSize i) ∧ ∀ j < i, ¬ NonFullBound j (T.treeSize j) := by
  obtain ⟨_, hnf, hmin⟩ := listFirstNonFull_some (firstNonFull_eq T ▸ h)
  exact ⟨hnf, hmin⟩

theorem firstNonFull_none {T : LogKdTree k α β} (h : T.firstNonFull = none) (j : ℕ) :
    ¬ NonFullBound j (T.treeSize j) :=
  listFirstNonFull_none (firstNonFull_eq T ▸ h) j

@[simp]
theorem treeAt_empty (i : ℕ) : (empty (k := k) (α := α) (β := β)).treeAt i = .nil := by
  simp [empty, treeAt]

@[simp]
theorem treeSize_empty (i : ℕ) : (empty (k := k) (α := α) (β := β)).treeSize i = 0 := by
  simp [treeSize, BinaryTree.numNodes]

@[simp]
theorem totalTuples_empty : (empty (k := k) (α := α) (β := β)).totalTuples = 0 := by
  simp [empty, totalTuples]

theorem treeAt_eq_nil_of_ge {T : LogKdTree k α β} {i : ℕ} (hi : T.trees.length ≤ i) :
    T.treeAt i = .nil := by
  simp only [treeAt, List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none]

theorem treeSize_eq_zero_of_ge {T : LogKdTree k α β} {i : ℕ} (hi : T.trees.length ≤ i) :
    T.treeSize i = 0 := by
  simp [treeSize, treeAt_eq_nil_of_ge hi, BinaryTree.numNodes]

theorem treeSize_firstEmpty (T : LogKdTree k α β) : T.treeSize T.firstEmpty = 0 :=
  getD_listFirstEmpty_numNodes T.trees

theorem treeSize_pos_of_lt_firstEmpty {T : LogKdTree k α β} {j : ℕ} (hj : j < T.firstEmpty) :
    0 < T.treeSize j :=
  getD_lt_listFirstEmpty_pos hj

theorem firstEmpty_le_length (T : LogKdTree k α β) : T.firstEmpty ≤ T.trees.length :=
  listFirstEmpty_le_length T.trees

theorem totalTuples_eq_sum_of_ge {T : LogKdTree k α β} {N : ℕ} (hN : T.trees.length ≤ N) :
    T.totalTuples = ∑ i ∈ Finset.range N, T.treeSize i := by
  unfold totalTuples
  apply Finset.sum_subset (Finset.range_mono hN)
  intro i _ hi
  rw [Finset.mem_range] at hi
  exact treeSize_eq_zero_of_ge (Nat.le_of_not_lt hi)

/-- Every static tree size is bounded by `totalTuples`. -/
theorem treeSize_le_totalTuples (T : LogKdTree k α β) (i : ℕ) :
    T.treeSize i ≤ T.totalTuples := by
  by_cases hi : i < T.trees.length
  · unfold totalTuples
    rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hi)]
    exact Nat.le_add_right _ _
  · rw [treeSize_eq_zero_of_ge (Nat.le_of_not_lt hi)]
    exact Nat.zero_le _

variable [NeZero k] [LinearOrder α]

/-- Full structural invariant of a logarithmic `k`-d tree (`main.tex:116-146`):
1. `avlValid`: the AVL dictionary is ordered, height-consistent, and `±1`-balanced.
2. `kdOrdered`: every static tree `T_i` satisfies the cyclic `k`-d ordering invariant.
3. `sizeInv`: every static tree `T_i` satisfies Equation (1) (`SizeBound`).
4. `indexSound`: `kdIndex x = some i` iff `x` is stored in `T_i`.
5. `avlSync`: `x` is in the AVL dictionary iff `kdIndex x` is `some _`.
6. `valuesSync`: the `TreeSet` of values for `x` is nonempty iff `kdIndex x` is `some _`. -/
structure Valid (T : LogKdTree k α β) : Prop where
  avlValid : T.avl.Valid
  kdOrdered : ∀ i, KdOrdered 0 (T.treeAt i)
  sizeInv : ∀ i, SizeBound i (T.treeSize i)
  indexSound : ∀ x i, T.kdIndex x = some i ↔ x ∈ kdElements (T.treeAt i)
  avlSync : ∀ x, x ∈ T.avl.elements ↔ (T.kdIndex x).isSome
  valuesSync : ∀ x, (T.values x).Nonempty ↔ (T.kdIndex x).isSome

/-- The empty logarithmic `k`-d tree is valid. -/
theorem valid_empty : Valid (empty (k := k) (α := α) (β := β)) := by
  refine ⟨AVLTree.valid_nil, fun _ ↦ by simp, fun _ ↦ by simp, ?_, ?_, ?_⟩
  · intro x i; simp [empty, treeAt]
  · intro x; simp [empty]
  · intro x; simp [empty]

namespace Valid

variable {T : LogKdTree k α β}

/-- The AVL dictionary prevents redundant cross-tree insertion: distinct static `k`-d trees
store pairwise disjoint tuple sets (`main.tex:133`). -/
theorem disjoint_trees_of_ne (hT : T.Valid) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (kdElements (T.treeAt i)) (kdElements (T.treeAt j)) := by
  rw [Finset.disjoint_left]
  intro x hxi hxj
  have hi := (hT.indexSound x i).mpr hxi
  have hj := (hT.indexSound x j).mpr hxj
  exact hij (Option.some.inj (hi.symm.trans hj))

/-- Single-tree search via the AVL `k`-d index field (`main.tex:131`): a tuple is stored in the
AVL dictionary iff its `kdIndex` identifies a unique static tree `T_i` where `kdContains`
succeeds. -/
theorem lookup_via_avl_iff (hT : T.Valid) (x : Lex (Fin k → α)) :
    x ∈ T.avl.elements ↔ ∃ i, T.kdIndex x = some i ∧ kdContains 0 x (T.treeAt i) = true := by
  rw [hT.avlSync, Option.isSome_iff_exists]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, hi, (kdContains_eq_true (hT.kdOrdered i) x).mpr ((hT.indexSound x i).mp hi)⟩
  · rintro ⟨i, hi, _⟩
    exact ⟨i, hi⟩

/-- The set of tuples stored in the AVL dictionary is the disjoint union of the tuple sets
of all static trees `T_0, ..., T_{m-1}`. -/
theorem avl_elements_eq_biUnion (hT : T.Valid) :
    T.avl.elements =
      (Finset.range T.trees.length).biUnion (fun i ↦ kdElements (T.treeAt i)) := by
  ext x
  rw [hT.avlSync, Option.isSome_iff_exists, Finset.mem_biUnion]
  constructor
  · rintro ⟨i, hi⟩
    have hx : x ∈ kdElements (T.treeAt i) := (hT.indexSound x i).mp hi
    have hlt : i < T.trees.length := by
      by_contra hge
      rw [treeAt_eq_nil_of_ge (Nat.le_of_not_lt hge), kdElements_nil] at hx
      exact Finset.notMem_empty x hx
    exact ⟨i, Finset.mem_range.mpr hlt, hx⟩
  · rintro ⟨i, _, hx⟩
    exact ⟨i, (hT.indexSound x i).mpr hx⟩

/-- The number of nodes in the AVL dictionary equals the total number of `k`-tuples stored
across all static `k`-d trees. -/
theorem avl_numNodes_eq_totalTuples (hT : T.Valid) :
    T.avl.numNodes = T.totalTuples := by
  rw [← AVLTree.card_elements hT.avlValid.ordered, hT.avl_elements_eq_biUnion,
    Finset.card_biUnion]
  · unfold totalTuples treeSize
    apply Finset.sum_congr rfl
    intro i _
    exact card_kdElements (hT.kdOrdered i)
  · intro i _ j _ hij
    exact hT.disjoint_trees_of_ne hij

/-- Logarithmic AVL dictionary height bound inherited directly from `CslibFrontier`:
`T.avl.cachedHeight ≤ 2 * Nat.log 2 (T.totalTuples + 1)`. -/
theorem avl_cachedHeight_le_two_mul_log (hT : T.Valid) :
    T.avl.cachedHeight ≤ 2 * Nat.log 2 (T.totalTuples + 1) := by
  have h := hT.avlValid.cachedHeight_le_two_mul_log
  rwa [AVLTree.card_elements hT.avlValid.ordered, hT.avl_numNodes_eq_totalTuples] at h

/-- Every nonempty static tree `T_i` satisfies `2^i < 4 * totalTuples`. -/
theorem two_pow_lt_four_mul_totalTuples (hT : T.Valid) {i : ℕ} (hne : 0 < T.treeSize i) :
    2 ^ i < 4 * T.totalTuples :=
  lt_of_lt_of_le ((hT.sizeInv i).four_mul_gt_pow hne)
    (Nat.mul_le_mul_left 4 (treeSize_le_totalTuples T i))

/-- Sharp logarithmic bound on active static-tree indices: every nonempty static tree `T_i`
satisfies `i ≤ Nat.log 2 T.totalTuples + 2` (tight e.g. when `totalTuples = 3` and `|T_3| = 3`). -/
theorem index_le_log_add_two (hT : T.Valid) {i : ℕ} (hne : 0 < T.treeSize i) :
    i ≤ Nat.log 2 T.totalTuples + 2 := by
  by_cases hi : i < 2
  · omega
  · have hge2 : 2 ≤ i := Nat.le_of_not_lt hi
    have hlt : 2 ^ (i - 2) < T.totalTuples :=
      lt_of_lt_of_le ((hT.sizeInv i).gt_pow_sub_two hge2 hne) (treeSize_le_totalTuples T i)
    have hlog : i - 2 ≤ Nat.log 2 T.totalTuples :=
      Nat.le_log_of_pow_le (by decide) (le_of_lt hlt)
    omega

/-- Number of nonempty static trees is at most `Nat.log 2 T.totalTuples + 3`. -/
theorem card_nonempty_trees_le (hT : T.Valid) :
    ((Finset.range T.trees.length).filter (fun i ↦ 0 < T.treeSize i)).card ≤
      Nat.log 2 T.totalTuples + 3 := by
  have hsub :
      (Finset.range T.trees.length).filter (fun i ↦ 0 < T.treeSize i) ⊆
        Finset.range (Nat.log 2 T.totalTuples + 3) := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_range]
    have := hT.index_le_log_add_two hi.2
    omega
  exact (Finset.card_le_card hsub).trans (by simp)

end Valid

end LogKdTree

end LogKdTreeStructure

end Papers.arxiv_2607_22764
