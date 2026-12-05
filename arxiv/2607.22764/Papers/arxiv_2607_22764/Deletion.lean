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

public import CslibFrontier.DataStructure.AVLTree.Erase
public import Papers.arxiv_2607_22764.LogKdTree

import Mathlib.Tactic.Linarith

/-!
# Efficient Deletion and Optional Rebalancing for a Logarithmic k-d Tree

This module formalizes Sections 2.2 and 2.3 of Russell A. Brown,
*A Comparison of Two Dynamic k-d Trees* (`arXiv:2607.22764`), covering the Overmars–van Leeuwen
efficient deletion algorithm (Cases 1–4 and Equations 3–7, `main.tex:156-195`) and optional
single-tree rebalancing modes (`main.tex:196-203`), using `Cslib.DataStructure.AVLTree.erase`
from `CslibFrontier`.

## Main definitions

- `RebalanceMode`: the three deletion rebalancing configurations benchmarked in Section 2.3
  (`none`, `allCases`, `cases1And4`, `main.tex:203`).
- `LogKdTree.delete`: efficient deletion from a logarithmic `k`-d tree multimap implementing
  Cases 1, 2a, 2b, 3, and 4 (`main.tex:159-194`).

## Main results

- `delete_case1_eq_pow_sub_two`: if `|T_i'| ≯ 2^(i - 2)` after deleting one node from `T_i`,
  then `|T_i'| = 2^(i - 2)` (`main.tex:163`).
- `delete_case2a_eq_T1less2`, `delete_case2a_eq_T1less1`, `delete_case2b_eq_T1greater`,
  `delete_case3_eq_T2less2`, `delete_case3_eq_T2less1`, `delete_case4_swap_sizeBound`:
  formal proofs of Equations (3)–(7) and Case 4 (`main.tex:165-194`), together with post-rebuild
  half-fullness.
- `LogKdTree.valid_delete`: full invariant preservation for all three `RebalanceMode`s.
- `LogKdTree.values_delete`, `LogKdTree.avl_elements_delete`: exact multimap and AVL semantics.
- `LogKdTree.delete_allCases_eq_cases1And4`: rebalancing before Cases 2 and 3 is strictly
  redundant (`main.tex:201`).
- `LogKdTree.height_delete_none_case1_le`, `LogKdTree.height_delete_none_case4_le`: without
  rebalancing, Cases 1 and 4 never increase tree height (`main.tex:199`).
-/

public section

namespace Papers.arxiv_2607_22764

open Cslib.DataStructure

section DeletionArithmetic

/-- Special cases `i = 0` and `i = 1`: deleting one tuple from `T_0` or `T_1` always preserves
Equation (1) without rebuilding (`main.tex:145`). -/
theorem delete_lt_two_sizeBound {i s : ℕ} (hi : i < 2) (hs : SizeBound i s) :
    SizeBound i (s - 1) := by
  match i with
  | 0 => rw [sizeBound_zero_idx_iff] at hs ⊢; omega
  | 1 => rw [sizeBound_one_idx_iff] at hs ⊢; omega

/-- Case 1 boundary (`main.tex:163`): if `i ≥ 2`, `T_i` was nonempty and satisfied Equation (1)
prior to deleting one node, and the new size `s - 1` is not strictly greater than `2^(i - 2)`,
then `s - 1 = 2^(i - 2)`. -/
theorem delete_case1_eq_pow_sub_two {i s : ℕ} (hi : 2 ≤ i) (hpos : 0 < s)
    (hs : SizeBound i s) (hnot : ¬ (2 ^ (i - 2) < s - 1)) :
    s - 1 = 2 ^ (i - 2) := by
  have hgt := hs.gt_pow_sub_two hi hpos
  omega

/-- Case 1 (`main.tex:163`): if `2^(i - 2) < s - 1`, then `s - 1` still satisfies Equation (1)
for `T_i` without rebuilding. -/
theorem delete_case1_sizeBound {i s : ℕ} (hi : 2 ≤ i) (hs : SizeBound i s)
    (hgt : 2 ^ (i - 2) < s - 1) : SizeBound i (s - 1) := by
  rw [sizeBound_iff]
  right
  have hle := hs.le_pow
  have hpow : 2 ^ i = 4 * 2 ^ (i - 2) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [Nat.add_sub_cancel]; ring
  omega

/-- Case 2a, Equation (3) (`main.tex:167`): if `|T_i| = 2^(i - 2)` and `|T_{i - 1}| ≤ 2^(i - 2)`,
then `|T_{i - 1}| + |T_i| ≤ 2 * 2^(i - 2)`. -/
theorem delete_case2a_eq_T1less2 {i s₁ m : ℕ} (hm : m = 2 ^ (i - 2)) (h1 : s₁ ≤ 2 ^ (i - 2)) :
    s₁ + m ≤ 2 * 2 ^ (i - 2) := by
  omega

/-- Case 2a, Equation (4) (`main.tex:172`) and post-rebuild half-fullness: if `i ≥ 2`,
`m = 2^(i - 2)`, and `0 < s₁ ≤ 2^(i - 2)`, then `s₁ + m ≤ 2^(i - 1)` and
`HalfFull (i - 1) (s₁ + m)` (hence `SizeBound (i - 1) (s₁ + m)`). -/
theorem delete_case2a_eq_T1less1 {i s₁ m : ℕ} (hi : 2 ≤ i) (hm : m = 2 ^ (i - 2))
    (h1pos : 0 < s₁) (h1le : s₁ ≤ 2 ^ (i - 2)) :
    s₁ + m ≤ 2 ^ (i - 1) ∧ HalfFull (i - 1) (s₁ + m) := by
  have hpow : 2 ^ (i - 1) = 2 * 2 ^ (i - 2) := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hi
    have h1 : m' + 2 - 1 = m' + 1 := by omega
    have h2 : m' + 2 - 2 = m' := by omega
    rw [h1, h2, pow_succ, mul_comm]
  have hle : s₁ + m ≤ 2 ^ (i - 1) := by omega
  refine ⟨hle, ?_⟩
  rw [halfFull_of_ne_zero_iff (by omega)]
  have hsub : i - 1 - 1 = i - 2 := by omega
  rw [hsub]
  exact ⟨by omega, hle⟩

/-- Case 2b, Equation (5) (`main.tex:177`) and post-rebuild half-fullness: if `i ≥ 2`,
`m = 2^(i - 2)`, `SizeBound (i - 1) s₁`, and `s₁ > 2^(i - 2)`, then
`2^(i - 1) < s₁ + m ≤ 3 * 2^(i - 2) < 2^i`, so `HalfFull i (s₁ + m)` and `SizeBound i (s₁ + m)`. -/
theorem delete_case2b_eq_T1greater {i s₁ m : ℕ} (hi : 2 ≤ i) (hm : m = 2 ^ (i - 2))
    (hs₁ : SizeBound (i - 1) s₁) (h1gt : 2 ^ (i - 2) < s₁) :
    2 ^ (i - 1) < s₁ + m ∧ s₁ + m ≤ 3 * 2 ^ (i - 2) ∧ HalfFull i (s₁ + m) := by
  have hle1 : s₁ ≤ 2 ^ (i - 1) := hs₁.le_pow
  have hpow1 : 2 ^ (i - 1) = 2 * 2 ^ (i - 2) := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hi
    have h1 : m' + 2 - 1 = m' + 1 := by omega
    have h2 : m' + 2 - 2 = m' := by omega
    rw [h1, h2, pow_succ, mul_comm]
  have hpow0 : 2 ^ i = 4 * 2 ^ (i - 2) := by
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hi
    rw [Nat.add_sub_cancel]; ring
  have hgt : 2 ^ (i - 1) < s₁ + m := by omega
  have hle3 : s₁ + m ≤ 3 * 2 ^ (i - 2) := by omega
  refine ⟨hgt, hle3, ?_⟩
  rw [halfFull_of_ne_zero_iff (by omega)]
  exact ⟨hgt, by omega⟩

/-- Case 3, Equation (6) (`main.tex:184`): if `m = 2^(i - 2)` and `SizeBound (i - 2) s₂`,
then `s₂ + m ≤ 2 * 2^(i - 2)`. -/
theorem delete_case3_eq_T2less2 {i s₂ m : ℕ} (hm : m = 2 ^ (i - 2))
    (hs₂ : SizeBound (i - 2) s₂) : s₂ + m ≤ 2 * 2 ^ (i - 2) := by
  have hle := hs₂.le_pow
  omega

/-- Case 3, Equation (7) (`main.tex:189`) and post-rebuild half-fullness: if `i ≥ 2`,
`m = 2^(i - 2)`, `0 < s₂`, and `SizeBound (i - 2) s₂`, then `s₂ + m ≤ 2^(i - 1)` and
`HalfFull (i - 1) (s₂ + m)` (hence `SizeBound (i - 1) (s₂ + m)`). -/
theorem delete_case3_eq_T2less1 {i s₂ m : ℕ} (hi : 2 ≤ i) (hm : m = 2 ^ (i - 2))
    (h2pos : 0 < s₂) (hs₂ : SizeBound (i - 2) s₂) :
    s₂ + m ≤ 2 ^ (i - 1) ∧ HalfFull (i - 1) (s₂ + m) :=
  delete_case2a_eq_T1less1 hi hm h2pos hs₂.le_pow

/-- Case 4 (`main.tex:194`): when `|T_i| = 2^(i - 2)` and `|T_{i - 1}| = |T_{i - 2}| = 0`,
swapping `T_i` into slot `i - 2` produces a full tree satisfying `HalfFull (i - 2)` and
Equation (1) (`SizeBound (i - 2)`). -/
theorem delete_case4_swap_sizeBound (i : ℕ) :
    HalfFull (i - 2) (2 ^ (i - 2)) ∧ SizeBound (i - 2) (2 ^ (i - 2)) := by
  have hhf : HalfFull (i - 2) (2 ^ (i - 2)) := by
    by_cases h0 : i - 2 = 0
    · rw [h0, halfFull_zero_iff]; rfl
    · rw [halfFull_of_ne_zero_iff h0]
      have hpow : 2 ^ (i - 2) = 2 * 2 ^ (i - 2 - 1) := by
        cases hm : i - 2 with
        | zero => exact absurd hm h0
        | succ n => simp [pow_succ, mul_comm]
      have hpos : 0 < 2 ^ (i - 2 - 1) := Nat.two_pow_pos _
      omega
  exact ⟨hhf, hhf.sizeBound⟩

end DeletionArithmetic

section DeletionAlgorithm

variable {k : ℕ} [NeZero k] {α β : Type*} [LinearOrder α] [DecidableEq β]

/-- Optional single-tree rebalancing configurations after deletion from a logarithmic `k`-d tree
(`main.tex:203`):
- `none`: do not rebalance after deletion.
- `allCases`: rebalance the modified static tree after deletion for Cases 1 through 4.
- `cases1And4`: rebalance only for Cases 1 and 4 (and `i < 2`). -/
inductive RebalanceMode where
  | none
  | allCases
  | cases1And4
  deriving DecidableEq, Repr

/-- Optionally rebalance a static `k`-d tree depending on a Boolean flag. -/
noncomputable def maybeRebalance (doRebal : Bool) (t : BinaryTree (Lex (Fin k → α))) :
    BinaryTree (Lex (Fin k → α)) :=
  if doRebal then kdRebalance 0 t else t

@[simp]
theorem kdElements_maybeRebalance (b : Bool) (t : BinaryTree (Lex (Fin k → α))) :
    kdElements (maybeRebalance b t) = kdElements t := by
  unfold maybeRebalance
  split_ifs
  · exact kdElements_kdRebalance 0 t
  · rfl

theorem kdOrdered_maybeRebalance (b : Bool) {t : BinaryTree (Lex (Fin k → α))}
    (ht : KdOrdered 0 t) : KdOrdered 0 (maybeRebalance b t) := by
  unfold maybeRebalance
  split_ifs
  · exact kdOrdered_kdRebalance 0 t
  · exact ht

theorem numNodes_maybeRebalance (b : Bool) {t : BinaryTree (Lex (Fin k → α))}
    (ht : KdOrdered 0 t) : (maybeRebalance b t).numNodes = t.numNodes := by
  unfold maybeRebalance
  split_ifs
  · exact numNodes_kdRebalance ht
  · rfl

namespace LogKdTree

/-- Efficient deletion algorithm for a logarithmic `k`-d tree multimap (`main.tex:156-203`):
1. Look up `x` in the AVL dictionary (`T.kdIndex x`). If absent, return `T` unchanged.
2. Erase `v` from `T.values x`. If the remaining `TreeSet` is nonempty, keep `avl`, `trees`,
   and `kdIndex` unchanged (`main.tex:159`).
3. Otherwise delete `x` from `T.avl` and from `T_i`, and dispatch on `i < 2` or Cases 1–4
   (`main.tex:161-194`) with optional rebalancing controlled by `mode` (`main.tex:203`). -/
noncomputable def delete (T : LogKdTree k α β) (mode : RebalanceMode)
    (x : Lex (Fin k → α)) (v : β) : LogKdTree k α β :=
  match T.kdIndex x with
  | none => T
  | some i =>
      let newVals := (T.values x).erase v
      if newVals.Nonempty then
        { T with values := updateKey T.values x newVals }
      else
        let avl' := AVLTree.erase x T.avl
        let values' := updateKey T.values x ∅
        let idxBase := updateKey T.kdIndex x none
        let ti0 := kdDelete 0 x (T.treeAt i)
        let tiPre := maybeRebalance (mode == .allCases) ti0
        let tiFinal := maybeRebalance (mode != .none) ti0
        if i < 2 then
          { avl := avl'
            trees := setTreeList T.trees i tiFinal
            kdIndex := idxBase
            values := values' }
        else if tiPre.numNodes > 2 ^ (i - 2) then
          -- Case 1 (`main.tex:163`): `|T_i| > 2^(i - 2)`, no cross-tree rebuild
          { avl := avl'
            trees := setTreeList T.trees i tiFinal
            kdIndex := idxBase
            values := values' }
        else if T.treeSize (i - 1) ≠ 0 then
          -- Case 2 (`main.tex:165-180`): harvest `T_{i-1}` and `T_i`, rebuild into `i-1` or `i`
          let harvested := kdElements (T.treeAt (i - 1)) ∪ kdElements tiPre
          let newTree := buildKdTree 0 harvested
          let target := if T.treeSize (i - 1) ≤ 2 ^ (i - 2) then i - 1 else i
          let cleared := setTreeList (setTreeList T.trees i .nil) (i - 1) .nil
          { avl := avl'
            trees := setTreeList cleared target newTree
            kdIndex := fun y ↦ if y ∈ harvested then some target else idxBase y
            values := values' }
        else if T.treeSize (i - 2) ≠ 0 then
          -- Case 3 (`main.tex:182-192`): harvest `T_{i-2}` and `T_i`, rebuild into `T_{i-1}`
          let harvested := kdElements (T.treeAt (i - 2)) ∪ kdElements tiPre
          let newTree := buildKdTree 0 harvested
          let cleared := setTreeList (setTreeList T.trees i .nil) (i - 2) .nil
          { avl := avl'
            trees := setTreeList cleared (i - 1) newTree
            kdIndex := fun y ↦ if y ∈ harvested then some (i - 1) else idxBase y
            values := values' }
        else
          -- Case 4 (`main.tex:194`): swap `T_i` into `T_{i-2}` without rebuilding
          let swapped := setTreeList (setTreeList T.trees i .nil) (i - 2) tiFinal
          { avl := avl'
            trees := swapped
            kdIndex := fun y ↦ if y ∈ kdElements tiFinal then some (i - 2) else idxBase y
            values := values' }

/-- Rebalancing the modified static tree before harvesting in Cases 2 and 3 is completely
redundant (`main.tex:201`): `delete .allCases` and `delete .cases1And4` produce the identical
logarithmic `k`-d tree on every valid input. -/
theorem delete_allCases_eq_cases1And4 {T : LogKdTree k α β} (hT : T.Valid)
    (x : Lex (Fin k → α)) (v : β) :
    T.delete .allCases x v = T.delete .cases1And4 x v := by
  unfold delete
  cases hx : T.kdIndex x with
  | none => rfl
  | some i =>
    dsimp only
    by_cases hne : ((T.values x).erase v).Nonempty
    · simp only [hne, ↓reduceIte]
    · simp only [hne, ↓reduceIte]
      have hOrd : KdOrdered 0 (kdDelete 0 x (T.treeAt i)) :=
        kdOrdered_kdDelete (hT.kdOrdered i) x
      have hNum : (maybeRebalance true (kdDelete 0 x (T.treeAt i))).numNodes =
          (maybeRebalance false (kdDelete 0 x (T.treeAt i))).numNodes := by
        rw [numNodes_maybeRebalance true hOrd, numNodes_maybeRebalance false hOrd]
      have hEl : kdElements (maybeRebalance true (kdDelete 0 x (T.treeAt i))) =
          kdElements (maybeRebalance false (kdDelete 0 x (T.treeAt i))) := by
        rw [kdElements_maybeRebalance, kdElements_maybeRebalance]
      have hAll : (RebalanceMode.allCases == .allCases) = true := rfl
      have hC14 : (RebalanceMode.cases1And4 == .allCases) = false := rfl
      have hNe1 : (RebalanceMode.allCases != .none) = true := rfl
      have hNe2 : (RebalanceMode.cases1And4 != .none) = true := rfl
      rw [hAll, hC14, hNe1, hNe2, hNum, hEl]

/-- Erasing a value that leaves the tuple's `TreeSet` nonempty leaves the AVL tree, all static
`k`-d trees, and all `kdIndex` fields unchanged (`main.tex:159`). -/
theorem delete_of_nonempty_erase {T : LogKdTree k α β} {x : Lex (Fin k → α)} {i : ℕ} {v : β}
    (mode : RebalanceMode) (hx : T.kdIndex x = some i) (hne : ((T.values x).erase v).Nonempty) :
    T.delete mode x v = { T with values := updateKey T.values x ((T.values x).erase v) } := by
  simp [delete, hx, hne]

/-- Exact multimap erasure semantics of `delete`: removes `v` from `T.values x` and leaves all
other tuples' value sets unchanged. -/
theorem values_delete {T : LogKdTree k α β} (hT : T.Valid) (mode : RebalanceMode)
    (x : Lex (Fin k → α)) (v : β) (y : Lex (Fin k → α)) :
    (T.delete mode x v).values y =
      if y = x then (T.values x).erase v else T.values y := by
  unfold delete
  cases hx : T.kdIndex x with
  | none =>
    dsimp only
    have hempty : T.values x = ∅ := by
      by_contra hne
      have hsome := (hT.valuesSync x).mp (Finset.nonempty_iff_ne_empty.mpr hne)
      simp [hx] at hsome
    by_cases hyx : y = x
    · subst hyx; simp [hempty]
    · simp [hyx]
  | some i =>
    dsimp only
    by_cases hne : ((T.values x).erase v).Nonempty
    · simp only [hne, ↓reduceIte]
      by_cases hyx : y = x
      · subst hyx; simp
      · simp [hyx, updateKey_of_ne _ _ hyx]
    · simp only [hne, ↓reduceIte]
      have hempty : (T.values x).erase v = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hval : updateKey T.values x ∅ y =
          if y = x then (T.values x).erase v else T.values y := by
        by_cases hyx : y = x
        · subst hyx; simp [hempty]
        · simp [hyx, updateKey_of_ne _ _ hyx]
      by_cases hi2 : i < 2
      · simp only [hi2, ↓reduceIte]; exact hval
      · simp only [hi2, ↓reduceIte]
        by_cases h1 : (maybeRebalance (mode == .allCases) (kdDelete 0 x (T.treeAt i))).numNodes >
            2 ^ (i - 2)
        · simp only [h1, ↓reduceIte]; exact hval
        · simp only [h1, ↓reduceIte]
          by_cases h2 : T.treeSize (i - 1) ≠ 0
          · simp only [eq_true h2, ↓reduceIte]; exact hval
          · simp only [h2, ↓reduceIte]
            by_cases h3 : T.treeSize (i - 2) ≠ 0
            · simp only [eq_true h3, ↓reduceIte]; exact hval
            · simp only [h3, ↓reduceIte]; exact hval

/-- Exact AVL dictionary semantics of `delete`: a tuple remains in the AVL tree iff its
post-deletion value `TreeSet` is nonempty. -/
theorem avl_elements_delete {T : LogKdTree k α β} (hT : T.Valid) (mode : RebalanceMode)
    (x : Lex (Fin k → α)) (v : β) (y : Lex (Fin k → α)) :
    y ∈ (T.delete mode x v).avl.elements ↔ ((T.delete mode x v).values y).Nonempty := by
  rw [values_delete hT mode x v y]
  unfold delete
  cases hx : T.kdIndex x with
  | none =>
    dsimp only
    rw [hT.avlSync, ← hT.valuesSync]
    by_cases hyx : y = x
    · subst hyx
      have hempty : T.values y = ∅ := by
        by_contra hne
        have hsome := (hT.valuesSync y).mp (Finset.nonempty_iff_ne_empty.mpr hne)
        simp [hx] at hsome
      simp [hempty]
    · simp [hyx]
  | some i =>
    dsimp only
    by_cases hne : ((T.values x).erase v).Nonempty
    · simp only [hne, ↓reduceIte]
      rw [hT.avlSync, ← hT.valuesSync]
      by_cases hyx : y = x
      · subst hyx
        simp only [↓reduceIte, hne, iff_true]
        exact (hT.valuesSync y).mpr (by simp [hx])
      · simp [hyx]
    · simp only [hne, ↓reduceIte]
      have hAvlEq : y ∈ (AVLTree.erase x T.avl).elements ↔
          (if y = x then (T.values x).erase v else T.values y).Nonempty := by
        rw [mem_avl_erase_iff hT.avlValid.ordered, hT.avlSync, ← hT.valuesSync]
        by_cases hyx : y = x
        · subst hyx; simp [hne]
        · simp [hyx]
      by_cases hi2 : i < 2
      · simp only [hi2, ↓reduceIte]; exact hAvlEq
      · simp only [hi2, ↓reduceIte]
        by_cases h1 : (maybeRebalance (mode == .allCases) (kdDelete 0 x (T.treeAt i))).numNodes >
            2 ^ (i - 2)
        · simp only [h1, ↓reduceIte]; exact hAvlEq
        · simp only [h1, ↓reduceIte]
          by_cases h2 : T.treeSize (i - 1) ≠ 0
          · simp only [eq_true h2, ↓reduceIte]; exact hAvlEq
          · simp only [h2, ↓reduceIte]
            by_cases h3 : T.treeSize (i - 2) ≠ 0
            · simp only [eq_true h3, ↓reduceIte]; exact hAvlEq
            · simp only [h3, ↓reduceIte]; exact hAvlEq

/-- Complete correctness theorem for efficient deletion (`main.tex:156-203`):
preserves `LogKdTree.Valid` across all cases (`i < 2`, Case 1, Case 2a, Case 2b, Case 3, Case 4)
and all three `RebalanceMode`s (`none`, `allCases`, `cases1And4`). -/
theorem valid_delete {T : LogKdTree k α β} (hT : T.Valid) (mode : RebalanceMode)
    (x : Lex (Fin k → α)) (v : β) : (T.delete mode x v).Valid := by
  unfold delete
  cases hx : T.kdIndex x with
  | none => exact hT
  | some i =>
    dsimp only
    by_cases hne : ((T.values x).erase v).Nonempty
    · simp only [hne, ↓reduceIte]
      refine ⟨hT.avlValid, fun j ↦ by rw [treeAt_with_values]; exact hT.kdOrdered j,
        fun j ↦ by rw [treeSize_with_values]; exact hT.sizeInv j,
        fun y j ↦ by rw [treeAt_with_values]; exact hT.indexSound y j, hT.avlSync, ?_⟩
      intro y
      by_cases hyx : y = x
      · subst hyx; simp [hx, hne]
      · simp [updateKey_of_ne _ _ hyx, hT.valuesSync y]
    · simp only [hne, ↓reduceIte]
      set avl' := AVLTree.erase x T.avl
      set values' := updateKey T.values x ∅
      set idxBase := updateKey T.kdIndex x none
      set ti0 := kdDelete 0 x (T.treeAt i)
      set tiPre := maybeRebalance (mode == .allCases) ti0
      set tiFinal := maybeRebalance (mode != .none) ti0
      have hTreeGetD : ∀ j, T.trees.getD j .nil = T.treeAt j := fun j ↦ by
        cases T; exact (treeAt_mk _ _ _ _ j).symm
      have hxMemI : x ∈ kdElements (T.treeAt i) := (hT.indexSound x i).mp hx
      have hTiPos : 0 < T.treeSize i := by
        rw [treeSize_eq_numNodes, ← card_kdElements (hT.kdOrdered i)]
        exact Finset.card_pos.mpr ⟨x, hxMemI⟩
      have hOrd0 : KdOrdered 0 ti0 := kdOrdered_kdDelete (hT.kdOrdered i) x
      have hEl0 : kdElements ti0 = (kdElements (T.treeAt i)).erase x :=
        kdElements_kdDelete (hT.kdOrdered i) x
      have hNum0 : ti0.numNodes = T.treeSize i - 1 := by
        rw [treeSize_eq_numNodes]
        exact numNodes_kdDelete_of_mem (hT.kdOrdered i) hxMemI
      have hOrdFinal : KdOrdered 0 tiFinal := kdOrdered_maybeRebalance _ hOrd0
      have hElPre : kdElements tiPre = (kdElements (T.treeAt i)).erase x := by
        rw [kdElements_maybeRebalance, hEl0]
      have hElFinal : kdElements tiFinal = (kdElements (T.treeAt i)).erase x := by
        rw [kdElements_maybeRebalance, hEl0]
      have hNumPre : tiPre.numNodes = T.treeSize i - 1 := by
        rw [numNodes_maybeRebalance _ hOrd0, hNum0]
      have hNumFinal : tiFinal.numNodes = T.treeSize i - 1 := by
        rw [numNodes_maybeRebalance _ hOrd0, hNum0]
      have hAvlValid : avl'.Valid := AVLTree.valid_erase hT.avlValid x
      have hAvlSyncBase : ∀ y, y ∈ avl'.elements ↔ (idxBase y).isSome := by
        intro y
        rw [mem_avl_erase_iff hT.avlValid.ordered, hT.avlSync]
        by_cases hyx : y = x
        · subst hyx; simp [idxBase]
        · simp [idxBase, hyx, updateKey_of_ne _ _ hyx]
      have hValSyncBase : ∀ y, (values' y).Nonempty ↔ (idxBase y).isSome := by
        intro y
        by_cases hyx : y = x
        · subst hyx; simp [values', idxBase]
        · simp [values', idxBase, updateKey_of_ne _ _ hyx, hT.valuesSync y]
      have hIndexBase : ∀ y j, idxBase y = some j ↔
          y ∈ kdElements
            ((LogKdTree.mk avl' (setTreeList T.trees i tiFinal) idxBase values').treeAt j) := by
        intro y j
        rw [treeAt_mk, getD_setTreeList, hTreeGetD]
        by_cases hyx : y = x
        · subst hyx
          simp only [idxBase, updateKey_self, reduceCtorEq, false_iff]
          split_ifs with hji
          · rw [hElFinal]; exact Finset.notMem_erase _ _
          · intro hmem
            have := (hT.indexSound y j).mpr hmem
            rw [hx] at this
            exact hji (Option.some.inj this).symm
        · simp only [idxBase, updateKey_of_ne _ _ hyx]
          split_ifs with hji
          · subst hji
            rw [hElFinal, Finset.mem_erase, and_iff_right hyx]
            exact hT.indexSound y j
          · exact hT.indexSound y j
      -- Helper for two-slot rebuild cases (Cases 2a, 2b, 3):
      have hRebuildValid : ∀ (otherIdx targetIdx : ℕ),
          otherIdx ≠ i →
          (targetIdx = i ∨ targetIdx = otherIdx ∨ T.treeSize targetIdx = 0) →
          SizeBound targetIdx (T.treeSize otherIdx + tiPre.numNodes) →
          let harvested := kdElements (T.treeAt otherIdx) ∪ kdElements tiPre
          let newTree := buildKdTree 0 harvested
          let cleared := setTreeList (setTreeList T.trees i .nil) otherIdx .nil
          Valid
            { avl := avl'
              trees := setTreeList cleared targetIdx newTree
              kdIndex := fun y ↦ if y ∈ harvested then some targetIdx else idxBase y
              values := values' } := by
        intro otherIdx targetIdx hneOI hTgtSlot hTgtSB
        dsimp only
        set harvested := kdElements (T.treeAt otherIdx) ∪ kdElements tiPre
        set newTree := buildKdTree 0 harvested
        set cleared := setTreeList (setTreeList T.trees i .nil) otherIdx .nil
        set R : LogKdTree k α β :=
          { avl := avl'
            trees := setTreeList cleared targetIdx newTree
            kdIndex := fun y ↦ if y ∈ harvested then some targetIdx else idxBase y
            values := values' }
        have hDisj : Disjoint (kdElements (T.treeAt otherIdx)) (kdElements tiPre) := by
          rw [hElPre]
          exact Disjoint.mono_right (Finset.erase_subset _ _) (hT.disjoint_trees_of_ne hneOI)
        have hHarvCard : harvested.card = T.treeSize otherIdx + tiPre.numNodes := by
          rw [Finset.card_union_of_disjoint hDisj, card_kdElements (hT.kdOrdered otherIdx),
            hElPre, Finset.card_erase_of_mem hxMemI, card_kdElements (hT.kdOrdered i), hNumPre,
            treeSize_eq_numNodes, treeSize_eq_numNodes]
        have hNewSize : newTree.numNodes = T.treeSize otherIdx + tiPre.numNodes := by
          rw [numNodes_buildKdTree, hHarvCard]
        have hTreeAtR : ∀ j, R.treeAt j =
            if j = targetIdx then newTree
            else if j = otherIdx then .nil
            else if j = i then .nil
            else T.treeAt j := by
          intro j
          change (LogKdTree.mk _ (setTreeList cleared targetIdx newTree) _ _).treeAt j = _
          rw [treeAt_mk, getD_setTreeList, getD_setTreeList, getD_setTreeList, hTreeGetD]
        have hxNotHarv : x ∉ harvested := by
          simp only [harvested, Finset.mem_union, hElPre, Finset.mem_erase, not_or]
          refine ⟨fun hmem ↦
            hneOI (Option.some.inj (((hT.indexSound x otherIdx).mpr hmem).symm.trans hx)),
            fun h ↦ h.1 rfl⟩
        have hHarvIsSome : ∀ y ∈ harvested, (idxBase y).isSome := by
          intro y hy
          have hyx : y ≠ x := fun h ↦ hxNotHarv (h ▸ hy)
          simp only [idxBase, updateKey_of_ne _ _ hyx]
          rcases Finset.mem_union.mp hy with hyO | hyI
          · rw [(hT.indexSound y otherIdx).mpr hyO]; rfl
          · rw [hElPre] at hyI
            rw [(hT.indexSound y i).mpr (Finset.mem_of_mem_erase hyI)]; rfl
        have hEmptyTarget : targetIdx ≠ i → targetIdx ≠ otherIdx → T.treeAt targetIdx = .nil := by
          intro h1 h2
          rcases hTgtSlot with rfl | rfl | h0
          · exact absurd rfl h1
          · exact absurd rfl h2
          · exact treeAt_eq_nil_of_treeSize_zero h0
        refine ⟨hAvlValid, ?_, ?_, ?_, ?_, ?_⟩
        · intro j
          rw [hTreeAtR j]
          split_ifs
          · exact kdOrdered_buildKdTree 0 harvested
          · exact kdOrdered_nil 0
          · exact kdOrdered_nil 0
          · exact hT.kdOrdered j
        · intro j
          rw [treeSize_eq_numNodes, hTreeAtR j]
          split_ifs with hjt
          · subst hjt; rw [hNewSize]; exact hTgtSB
          · simp [BinaryTree.numNodes]
          · simp [BinaryTree.numNodes]
          · rw [← treeSize_eq_numNodes]; exact hT.sizeInv j
        · intro y j
          rw [hTreeAtR j]
          change (if y ∈ harvested then some targetIdx else idxBase y) = some j ↔ _
          by_cases hy : y ∈ harvested
          · simp only [hy, ↓reduceIte]
            split_ifs with hjt hjo hji
            · subst hjt; simp [newTree, kdElements_buildKdTree, hy]
            · simp only [Option.some.injEq, kdElements_nil, Finset.notMem_empty, iff_false]
              exact Ne.symm hjt
            · simp only [Option.some.injEq, kdElements_nil, Finset.notMem_empty, iff_false]
              exact Ne.symm hjt
            · simp only [Option.some.injEq]
              constructor
              · intro h; exact absurd h.symm hjt
              · intro hyj
                have hyIdx : T.kdIndex y = some j := (hT.indexSound y j).mpr hyj
                rcases Finset.mem_union.mp hy with hyO | hyI
                · exact absurd
                    (Option.some.inj (hyIdx.symm.trans ((hT.indexSound y otherIdx).mpr hyO))) hjo
                · rw [hElPre] at hyI
                  exact absurd
                    (Option.some.inj
                      (hyIdx.symm.trans ((hT.indexSound y i).mpr (Finset.mem_of_mem_erase hyI))))
                    hji
          · simp only [hy, ↓reduceIte]
            have hyx_or : y = x ∨ (T.kdIndex y ≠ some otherIdx ∧ T.kdIndex y ≠ some i) := by
              by_cases hyx : y = x
              · exact Or.inl hyx
              · right
                constructor
                · intro hO
                  exact hy (Finset.mem_union_left _ ((hT.indexSound y otherIdx).mp hO))
                · intro hI
                  exact hy (Finset.mem_union_right _
                    (hElPre ▸ Finset.mem_erase.mpr ⟨hyx, (hT.indexSound y i).mp hI⟩))
            split_ifs with hjt hjo hji
            · subst hjt
              simp only [newTree, kdElements_buildKdTree, hy, iff_false]
              intro hIdx
              rcases hyx_or with rfl | ⟨hnoO, hnoI⟩
              · simp [idxBase] at hIdx
              · have hyx : y ≠ x := fun h ↦ by simp [idxBase, h] at hIdx
                simp only [idxBase, updateKey_of_ne _ _ hyx] at hIdx
                have hneTi : j ≠ i := fun h ↦ hnoI (h ▸ hIdx)
                have hneTo : j ≠ otherIdx := fun h ↦ hnoO (h ▸ hIdx)
                have hmem := (hT.indexSound y j).mp hIdx
                rw [hEmptyTarget hneTi hneTo, kdElements_nil] at hmem
                exact Finset.notMem_empty y hmem
            · subst hjo
              simp only [kdElements_nil, Finset.notMem_empty, iff_false]
              intro hIdx
              rcases hyx_or with rfl | ⟨hnoO, _⟩
              · simp [idxBase] at hIdx
              · have hyx : y ≠ x := fun h ↦ by simp [idxBase, h] at hIdx
                simp only [idxBase, updateKey_of_ne _ _ hyx] at hIdx
                exact hnoO hIdx
            · subst hji
              simp only [kdElements_nil, Finset.notMem_empty, iff_false]
              intro hIdx
              rcases hyx_or with rfl | ⟨_, hnoI⟩
              · simp [idxBase] at hIdx
              · have hyx : y ≠ x := fun h ↦ by simp [idxBase, h] at hIdx
                simp only [idxBase, updateKey_of_ne _ _ hyx] at hIdx
                exact hnoI hIdx
            · by_cases hyx : y = x
              · subst hyx
                simp only [idxBase, updateKey_self, reduceCtorEq, false_iff]
                intro hmem
                exact hji (Option.some.inj (((hT.indexSound y j).mpr hmem).symm.trans hx))
              · simp only [idxBase, updateKey_of_ne _ _ hyx]
                exact hT.indexSound y j
        · intro y
          change y ∈ avl'.elements ↔
            (if y ∈ harvested then some targetIdx else idxBase y).isSome
          rw [hAvlSyncBase y]
          by_cases hy : y ∈ harvested
          · simp [hy, hHarvIsSome y hy]
          · simp [hy]
        · intro y
          change (values' y).Nonempty ↔
            (if y ∈ harvested then some targetIdx else idxBase y).isSome
          rw [hValSyncBase y]
          by_cases hy : y ∈ harvested
          · simp [hy, hHarvIsSome y hy]
          · simp [hy]
      -- Dispatch on the 5 branches of `delete`
      by_cases hi2 : i < 2
      · -- `i < 2`
        simp only [hi2, ↓reduceIte]
        refine ⟨hAvlValid, ?_, ?_, hIndexBase, hAvlSyncBase, hValSyncBase⟩
        · intro j
          rw [treeAt_mk, getD_setTreeList, hTreeGetD]
          split_ifs
          · exact hOrdFinal
          · exact hT.kdOrdered j
        · intro j
          rw [treeSize_eq_numNodes, treeAt_mk, getD_setTreeList, hTreeGetD]
          split_ifs with hji
          · subst hji; rw [hNumFinal]; exact delete_lt_two_sizeBound hi2 (hT.sizeInv j)
          · rw [← treeSize_eq_numNodes]; exact hT.sizeInv j
      · simp only [hi2, ↓reduceIte]
        have hge2 : 2 ≤ i := Nat.le_of_not_lt hi2
        by_cases hcase1 : tiPre.numNodes > 2 ^ (i - 2)
        · -- Case 1: `|T_i'| > 2^(i - 2)`
          simp only [hcase1, ↓reduceIte]
          refine ⟨hAvlValid, ?_, ?_, hIndexBase, hAvlSyncBase, hValSyncBase⟩
          · intro j
            rw [treeAt_mk, getD_setTreeList, hTreeGetD]
            split_ifs
            · exact hOrdFinal
            · exact hT.kdOrdered j
          · intro j
            rw [treeSize_eq_numNodes, treeAt_mk, getD_setTreeList, hTreeGetD]
            split_ifs with hji
            · subst hji; rw [hNumFinal]
              exact delete_case1_sizeBound hge2 (hT.sizeInv j) (hNumPre ▸ hcase1)
            · rw [← treeSize_eq_numNodes]; exact hT.sizeInv j
        · simp only [hcase1, ↓reduceIte]
          have hmEq : tiPre.numNodes = 2 ^ (i - 2) := by
            rw [hNumPre]
            exact delete_case1_eq_pow_sub_two hge2 hTiPos (hT.sizeInv i)
              (by rw [← hNumPre]; exact hcase1)
          by_cases hcase2 : T.treeSize (i - 1) ≠ 0
          · -- Case 2: `|T_i'| = 2^(i - 2)` and `|T_{i-1}| ≠ 0`
            simp only [eq_true hcase2, ↓reduceIte]
            have h1pos : 0 < T.treeSize (i - 1) := Nat.pos_of_ne_zero hcase2
            by_cases hle1 : T.treeSize (i - 1) ≤ 2 ^ (i - 2)
            · have hSB : SizeBound (i - 1) (T.treeSize (i - 1) + tiPre.numNodes) :=
                (delete_case2a_eq_T1less1 hge2 hmEq h1pos hle1).2.sizeBound
              have h := hRebuildValid (i - 1) (i - 1) (by omega) (Or.inr (Or.inl rfl)) hSB
              simpa only [hle1, ↓reduceIte] using h
            · have hgt1 : 2 ^ (i - 2) < T.treeSize (i - 1) := Nat.lt_of_not_ge hle1
              have hSB : SizeBound i (T.treeSize (i - 1) + tiPre.numNodes) :=
                (delete_case2b_eq_T1greater hge2 hmEq (hT.sizeInv (i - 1)) hgt1).2.2.sizeBound
              have h := hRebuildValid (i - 1) i (by omega) (Or.inl rfl) hSB
              simpa only [hle1, ↓reduceIte] using h
          · simp only [hcase2, ↓reduceIte]
            have h1z : T.treeSize (i - 1) = 0 := not_not.mp hcase2
            by_cases hcase3 : T.treeSize (i - 2) ≠ 0
            · -- Case 3: `|T_i'| = 2^(i - 2)`, `|T_{i-1}| = 0`, `|T_{i-2}| ≠ 0`
              simp only [eq_true hcase3, ↓reduceIte]
              have h2pos : 0 < T.treeSize (i - 2) := Nat.pos_of_ne_zero hcase3
              have hSB : SizeBound (i - 1) (T.treeSize (i - 2) + tiPre.numNodes) :=
                (delete_case3_eq_T2less1 hge2 hmEq h2pos (hT.sizeInv (i - 2))).2.sizeBound
              exact hRebuildValid (i - 2) (i - 1) (by omega) (Or.inr (Or.inr h1z)) hSB
            · -- Case 4: `|T_i'| = 2^(i - 2)`, `|T_{i-1}| = |T_{i-2}| = 0`, swap into `T_{i-2}`
              simp only [hcase3, ↓reduceIte]
              have h2z : T.treeSize (i - 2) = 0 := not_not.mp hcase3
              have hmEqF : tiFinal.numNodes = 2 ^ (i - 2) := by
                rw [hNumFinal, ← hNumPre]; exact hmEq
              have hEmpty2 : T.treeAt (i - 2) = .nil := treeAt_eq_nil_of_treeSize_zero h2z
              set swapped := setTreeList (setTreeList T.trees i .nil) (i - 2) tiFinal
              set S4 : LogKdTree k α β :=
                { avl := avl'
                  trees := swapped
                  kdIndex := fun y ↦ if y ∈ kdElements tiFinal then some (i - 2) else idxBase y
                  values := values' }
              have hTreeAt4 : ∀ j, S4.treeAt j =
                  if j = i - 2 then tiFinal else if j = i then .nil else T.treeAt j := by
                intro j
                change (LogKdTree.mk _ swapped _ _).treeAt j = _
                rw [treeAt_mk, getD_setTreeList, getD_setTreeList, hTreeGetD]
              have hFinalIsSome : ∀ y ∈ kdElements tiFinal, (idxBase y).isSome := by
                intro y hy
                rw [hElFinal, Finset.mem_erase] at hy
                simp only [idxBase, updateKey_of_ne _ _ hy.1]
                rw [(hT.indexSound y i).mpr hy.2]; rfl
              refine ⟨hAvlValid, ?_, ?_, ?_, ?_, ?_⟩
              · intro j
                rw [hTreeAt4 j]
                split_ifs
                · exact hOrdFinal
                · exact kdOrdered_nil 0
                · exact hT.kdOrdered j
              · intro j
                rw [treeSize_eq_numNodes, hTreeAt4 j]
                split_ifs with hj2
                · subst hj2; rw [hmEqF]; exact (delete_case4_swap_sizeBound i).2
                · simp [BinaryTree.numNodes]
                · rw [← treeSize_eq_numNodes]; exact hT.sizeInv j
              · intro y j
                rw [hTreeAt4 j]
                change (if y ∈ kdElements tiFinal then some (i - 2) else idxBase y) = some j ↔ _
                by_cases hy : y ∈ kdElements tiFinal
                · simp only [hy, ↓reduceIte]
                  split_ifs with hj2 hji
                  · subst hj2; simp [hy]
                  · simp only [Option.some.injEq, kdElements_nil, Finset.notMem_empty, iff_false]
                    exact Ne.symm hj2
                  · simp only [Option.some.injEq]
                    constructor
                    · intro h; exact absurd h.symm hj2
                    · intro hyj
                      rw [hElFinal] at hy
                      have h1 := (hT.indexSound y j).mpr hyj
                      have h2 := (hT.indexSound y i).mpr (Finset.mem_of_mem_erase hy)
                      exact absurd (Option.some.inj (h1.symm.trans h2)) hji
                · simp only [hy, ↓reduceIte]
                  split_ifs with hj2 hji
                  · subst hj2
                    simp only [hy, iff_false]
                    intro hIdx
                    by_cases hyx : y = x
                    · subst hyx; simp [idxBase] at hIdx
                    · simp only [idxBase, updateKey_of_ne _ _ hyx] at hIdx
                      have hmem := (hT.indexSound y (i - 2)).mp hIdx
                      rw [hEmpty2, kdElements_nil] at hmem
                      exact Finset.notMem_empty y hmem
                  · subst hji
                    simp only [kdElements_nil, Finset.notMem_empty, iff_false]
                    intro hIdx
                    by_cases hyx : y = x
                    · subst hyx; simp [idxBase] at hIdx
                    · simp only [idxBase, updateKey_of_ne _ _ hyx] at hIdx
                      exact hy
                        (hElFinal ▸ Finset.mem_erase.mpr ⟨hyx, (hT.indexSound y j).mp hIdx⟩)
                  · by_cases hyx : y = x
                    · subst hyx
                      simp only [idxBase, updateKey_self, reduceCtorEq, false_iff]
                      intro hmem
                      exact hji (Option.some.inj (((hT.indexSound y j).mpr hmem).symm.trans hx))
                    · simp only [idxBase, updateKey_of_ne _ _ hyx]
                      exact hT.indexSound y j
              · intro y
                change y ∈ avl'.elements ↔
                  (if y ∈ kdElements tiFinal then some (i - 2) else idxBase y).isSome
                rw [hAvlSyncBase y]
                by_cases hy : y ∈ kdElements tiFinal
                · simp [hy, hFinalIsSome y hy]
                · simp [hy]
              · intro y
                change (values' y).Nonempty ↔
                  (if y ∈ kdElements tiFinal then some (i - 2) else idxBase y).isSome
                rw [hValSyncBase y]
                by_cases hy : y ∈ kdElements tiFinal
                · simp [hy, hFinalIsSome y hy]
                · simp [hy]

/-- Section 2.3 height guarantee (`main.tex:199`): without rebalancing, Case 1 deletion never
increases the height of `T_i`. -/
theorem height_delete_none_case1_le {T : LogKdTree k α β} (hT : T.Valid)
    {x : Lex (Fin k → α)} {i : ℕ} {v : β}
    (hx : T.kdIndex x = some i) (hempty : ¬ ((T.values x).erase v).Nonempty)
    (hcase1 : i < 2 ∨ T.treeSize i - 1 > 2 ^ (i - 2)) :
    ((T.delete .none x v).treeAt i).height ≤ (T.treeAt i).height := by
  have hNum0 : (kdDelete 0 x (T.treeAt i)).numNodes = T.treeSize i - 1 := by
    rw [treeSize_eq_numNodes]
    exact numNodes_kdDelete_of_mem (hT.kdOrdered i) ((hT.indexSound x i).mp hx)
  have hB1 : (RebalanceMode.none == .allCases) = false := rfl
  have hB2 : (RebalanceMode.none != .none) = false := rfl
  have htree : (T.delete .none x v).treeAt i = kdDelete 0 x (T.treeAt i) := by
    unfold delete
    rw [hx]
    dsimp only
    simp only [hempty, ↓reduceIte, hB1, hB2, maybeRebalance, Bool.false_eq_true]
    rcases hcase1 with hi2 | hgt
    · simp only [hi2, ↓reduceIte, treeAt_mk, getD_setTreeList]
    · by_cases hi2 : i < 2
      · simp only [hi2, ↓reduceIte, treeAt_mk, getD_setTreeList]
      · simp only [hi2, ↓reduceIte, hNum0, hgt, treeAt_mk, getD_setTreeList]
  rw [htree]
  exact height_kdDelete_le 0 x (T.treeAt i)

/-- Section 2.3 height guarantee (`main.tex:199`): without rebalancing, Case 4 swaps `T_i` into
`T_{i - 2}` with height at most the prior height of `T_i`. -/
theorem height_delete_none_case4_le {T : LogKdTree k α β} (hT : T.Valid)
    {x : Lex (Fin k → α)} {i : ℕ} {v : β}
    (hx : T.kdIndex x = some i) (hempty : ¬ ((T.values x).erase v).Nonempty)
    (hi2 : 2 ≤ i) (hnot1 : ¬ (T.treeSize i - 1 > 2 ^ (i - 2)))
    (h1 : T.treeSize (i - 1) = 0) (h2 : T.treeSize (i - 2) = 0) :
    ((T.delete .none x v).treeAt (i - 2)).height ≤ (T.treeAt i).height := by
  have hNum0 : (kdDelete 0 x (T.treeAt i)).numNodes = T.treeSize i - 1 := by
    rw [treeSize_eq_numNodes]
    exact numNodes_kdDelete_of_mem (hT.kdOrdered i) ((hT.indexSound x i).mp hx)
  have hB1 : (RebalanceMode.none == .allCases) = false := rfl
  have hB2 : (RebalanceMode.none != .none) = false := rfl
  have hnotLt : ¬ (i < 2) := by omega
  have htree : (T.delete .none x v).treeAt (i - 2) = kdDelete 0 x (T.treeAt i) := by
    unfold delete
    rw [hx]
    dsimp only
    simp only [hempty, hnotLt, hB1, hB2, maybeRebalance, Bool.false_eq_true, hNum0, hnot1,
      h1, h2, ne_eq, not_true_eq_false, ↓reduceIte, treeAt_mk, getD_setTreeList]
  rw [htree]
  exact height_kdDelete_le 0 x (T.treeAt i)

/-- Deleting an absent tuple leaves every static tree size unchanged. -/
theorem treeSize_delete_of_none {T : LogKdTree k α β} (mode : RebalanceMode)
    {x : Lex (Fin k → α)} (hx : T.kdIndex x = none) (v : β) (j : ℕ) :
    (T.delete mode x v).treeSize j = T.treeSize j := by
  simp [delete, hx]

/-- Erasing a value that leaves `T.values x` nonempty leaves every static tree size unchanged. -/
theorem treeSize_delete_of_nonempty_erase {T : LogKdTree k α β} (mode : RebalanceMode)
    {x : Lex (Fin k → α)} {i : ℕ} {v : β} (hx : T.kdIndex x = some i)
    (hne : ((T.values x).erase v).Nonempty) (j : ℕ) :
    (T.delete mode x v).treeSize j = T.treeSize j := by
  rw [delete_of_nonempty_erase mode hx hne, treeSize_eq_numNodes, treeSize_eq_numNodes]
  cases T
  simp

/-- Exact static tree sizes after Case 1 (or `i < 2`) deletion. -/
theorem treeSize_delete_case1 {T : LogKdTree k α β} (hT : T.Valid) (mode : RebalanceMode)
    {x : Lex (Fin k → α)} {i : ℕ} {v : β} (hx : T.kdIndex x = some i)
    (hempty : ¬ ((T.values x).erase v).Nonempty)
    (hcase1 : i < 2 ∨ T.treeSize i - 1 > 2 ^ (i - 2)) (j : ℕ) :
    (T.delete mode x v).treeSize j = if j = i then T.treeSize i - 1 else T.treeSize j := by
  have hOrd0 : KdOrdered 0 (kdDelete 0 x (T.treeAt i)) := kdOrdered_kdDelete (hT.kdOrdered i) x
  have hNum0 : (kdDelete 0 x (T.treeAt i)).numNodes = T.treeSize i - 1 := by
    rw [treeSize_eq_numNodes]
    exact numNodes_kdDelete_of_mem (hT.kdOrdered i) ((hT.indexSound x i).mp hx)
  have hNumPre : (maybeRebalance (mode == .allCases) (kdDelete 0 x (T.treeAt i))).numNodes =
      T.treeSize i - 1 := by rw [numNodes_maybeRebalance _ hOrd0, hNum0]
  have hNumFinal : (maybeRebalance (mode != .none) (kdDelete 0 x (T.treeAt i))).numNodes =
      T.treeSize i - 1 := by rw [numNodes_maybeRebalance _ hOrd0, hNum0]
  have hTget : T.trees.getD j .nil = T.treeAt j := by
    cases T; exact (treeAt_mk _ _ _ _ j).symm
  have htree : (T.delete mode x v).treeAt j =
      if j = i then maybeRebalance (mode != .none) (kdDelete 0 x (T.treeAt i)) else T.treeAt j := by
    unfold delete
    rw [hx]; dsimp only
    simp only [hempty, ↓reduceIte]
    rcases hcase1 with hi2 | hgt
    · simp only [hi2, ↓reduceIte, treeAt_mk, getD_setTreeList, hTget]
    · by_cases hi2 : i < 2
      · simp only [hi2, ↓reduceIte, treeAt_mk, getD_setTreeList, hTget]
      · simp only [hi2, ↓reduceIte, hNumPre, hgt, treeAt_mk, getD_setTreeList, hTget]
  rw [treeSize_eq_numNodes, htree]
  split_ifs
  · exact hNumFinal
  · rw [treeSize_eq_numNodes]

omit [DecidableEq β] in
private theorem delete_rebalance_facts {T : LogKdTree k α β} (hT : T.Valid)
    (b : Bool) {x : Lex (Fin k → α)} {i : ℕ} (hx : T.kdIndex x = some i) :
    (maybeRebalance b (kdDelete 0 x (T.treeAt i))).numNodes = T.treeSize i - 1 ∧
      kdElements (maybeRebalance b (kdDelete 0 x (T.treeAt i))) =
        (kdElements (T.treeAt i)).erase x ∧
      ∀ r, r ≠ i →
        (kdElements (T.treeAt r) ∪
          kdElements (maybeRebalance b (kdDelete 0 x (T.treeAt i)))).card =
        T.treeSize r + (T.treeSize i - 1) := by
  have hxMemI : x ∈ kdElements (T.treeAt i) := (hT.indexSound x i).mp hx
  have hOrd0 : KdOrdered 0 (kdDelete 0 x (T.treeAt i)) := kdOrdered_kdDelete (hT.kdOrdered i) x
  have hNum0 : (kdDelete 0 x (T.treeAt i)).numNodes = T.treeSize i - 1 := by
    rw [treeSize_eq_numNodes]
    exact numNodes_kdDelete_of_mem (hT.kdOrdered i) hxMemI
  have hNum : (maybeRebalance b (kdDelete 0 x (T.treeAt i))).numNodes = T.treeSize i - 1 := by
    rw [numNodes_maybeRebalance _ hOrd0, hNum0]
  have hEl : kdElements (maybeRebalance b (kdDelete 0 x (T.treeAt i))) =
      (kdElements (T.treeAt i)).erase x := by
    rw [kdElements_maybeRebalance, kdElements_kdDelete (hT.kdOrdered i) x]
  refine ⟨hNum, hEl, fun r hri ↦ ?_⟩
  have hDisj : Disjoint (kdElements (T.treeAt r))
      (kdElements (maybeRebalance b (kdDelete 0 x (T.treeAt i)))) := by
    rw [hEl]
    exact Disjoint.mono_right (Finset.erase_subset _ _) (hT.disjoint_trees_of_ne hri)
  rw [Finset.card_union_of_disjoint hDisj, card_kdElements (hT.kdOrdered r), hEl,
    Finset.card_erase_of_mem hxMemI, card_kdElements (hT.kdOrdered i),
    treeSize_eq_numNodes, treeSize_eq_numNodes]

/-- Exact static tree sizes after Case 2a deletion (`|T_{i-1}| ≤ 2^(i - 2)`,
rebuilt into `T_{i-1}`). -/
theorem treeSize_delete_case2a {T : LogKdTree k α β} (hT : T.Valid) (mode : RebalanceMode)
    {x : Lex (Fin k → α)} {i : ℕ} {v : β} (hx : T.kdIndex x = some i)
    (hempty : ¬ ((T.values x).erase v).Nonempty) (hi2 : 2 ≤ i)
    (hnot1 : ¬ (T.treeSize i - 1 > 2 ^ (i - 2)))
    (h1ne : T.treeSize (i - 1) ≠ 0) (hle1 : T.treeSize (i - 1) ≤ 2 ^ (i - 2)) (j : ℕ) :
    (T.delete mode x v).treeSize j =
      if j = i - 1 then T.treeSize (i - 1) + (T.treeSize i - 1)
      else if j = i then 0 else T.treeSize j := by
  obtain ⟨hNumPre, _, hCardAll⟩ := delete_rebalance_facts hT (mode == .allCases) hx
  have hCard := hCardAll (i - 1) (by omega)
  have hTget : T.trees.getD j .nil = T.treeAt j := by
    cases T; exact (treeAt_mk _ _ _ _ j).symm
  have hnotLt : ¬ (i < 2) := by omega
  have htree : (T.delete mode x v).treeAt j =
      if j = i - 1 then
        buildKdTree 0 (kdElements (T.treeAt (i - 1)) ∪
          kdElements (maybeRebalance (mode == .allCases) (kdDelete 0 x (T.treeAt i))))
      else if j = i then .nil else T.treeAt j := by
    unfold delete
    rw [hx]; dsimp only
    simp only [hempty, hnotLt, hNumPre, hnot1, h1ne, hle1, ne_eq, not_false_eq_true, ↓reduceIte,
      treeAt_mk, getD_setTreeList, hTget]
    split_ifs <;> rfl
  rw [treeSize_eq_numNodes, htree]
  split_ifs
  · rw [numNodes_buildKdTree, hCard]
  · simp [BinaryTree.numNodes]
  · rw [treeSize_eq_numNodes]

/-- Exact static tree sizes after Case 2b deletion (`|T_{i-1}| > 2^(i - 2)`, rebuilt into `T_i`). -/
theorem treeSize_delete_case2b {T : LogKdTree k α β} (hT : T.Valid) (mode : RebalanceMode)
    {x : Lex (Fin k → α)} {i : ℕ} {v : β} (hx : T.kdIndex x = some i)
    (hempty : ¬ ((T.values x).erase v).Nonempty) (hi2 : 2 ≤ i)
    (hnot1 : ¬ (T.treeSize i - 1 > 2 ^ (i - 2)))
    (h1ne : T.treeSize (i - 1) ≠ 0) (hgt1 : ¬ (T.treeSize (i - 1) ≤ 2 ^ (i - 2))) (j : ℕ) :
    (T.delete mode x v).treeSize j =
      if j = i then T.treeSize (i - 1) + (T.treeSize i - 1)
      else if j = i - 1 then 0 else T.treeSize j := by
  obtain ⟨hNumPre, _, hCardAll⟩ := delete_rebalance_facts hT (mode == .allCases) hx
  have hCard := hCardAll (i - 1) (by omega)
  have hTget : T.trees.getD j .nil = T.treeAt j := by
    cases T; exact (treeAt_mk _ _ _ _ j).symm
  have hnotLt : ¬ (i < 2) := by omega
  have htree : (T.delete mode x v).treeAt j =
      if j = i then
        buildKdTree 0 (kdElements (T.treeAt (i - 1)) ∪
          kdElements (maybeRebalance (mode == .allCases) (kdDelete 0 x (T.treeAt i))))
      else if j = i - 1 then .nil else T.treeAt j := by
    unfold delete
    rw [hx]; dsimp only
    simp only [hempty, hnotLt, hNumPre, hnot1, h1ne, hgt1, ne_eq, not_false_eq_true, ↓reduceIte,
      treeAt_mk, getD_setTreeList, hTget]
    split_ifs <;> rfl
  rw [treeSize_eq_numNodes, htree]
  split_ifs
  · rw [numNodes_buildKdTree, hCard]
  · simp [BinaryTree.numNodes]
  · rw [treeSize_eq_numNodes]

/-- Exact static tree sizes after Case 3 deletion (`|T_{i-1}| = 0`, `|T_{i-2}| ≠ 0`,
rebuilt into `T_{i-1}`). -/
theorem treeSize_delete_case3 {T : LogKdTree k α β} (hT : T.Valid) (mode : RebalanceMode)
    {x : Lex (Fin k → α)} {i : ℕ} {v : β} (hx : T.kdIndex x = some i)
    (hempty : ¬ ((T.values x).erase v).Nonempty) (hi2 : 2 ≤ i)
    (hnot1 : ¬ (T.treeSize i - 1 > 2 ^ (i - 2)))
    (h1z : T.treeSize (i - 1) = 0) (h2ne : T.treeSize (i - 2) ≠ 0) (j : ℕ) :
    (T.delete mode x v).treeSize j =
      if j = i - 1 then T.treeSize (i - 2) + (T.treeSize i - 1)
      else if j = i - 2 then 0
      else if j = i then 0 else T.treeSize j := by
  obtain ⟨hNumPre, _, hCardAll⟩ := delete_rebalance_facts hT (mode == .allCases) hx
  have hCard := hCardAll (i - 2) (by omega)
  have hTget : T.trees.getD j .nil = T.treeAt j := by
    cases T; exact (treeAt_mk _ _ _ _ j).symm
  have hnotLt : ¬ (i < 2) := by omega
  have htree : (T.delete mode x v).treeAt j =
      if j = i - 1 then
        buildKdTree 0 (kdElements (T.treeAt (i - 2)) ∪
          kdElements (maybeRebalance (mode == .allCases) (kdDelete 0 x (T.treeAt i))))
      else if j = i - 2 then .nil
      else if j = i then .nil else T.treeAt j := by
    unfold delete
    rw [hx]; dsimp only
    simp only [hempty, hnotLt, hNumPre, hnot1, h1z, h2ne, ne_eq, not_true_eq_false,
      not_false_eq_true, ↓reduceIte, treeAt_mk, getD_setTreeList, hTget]
  rw [treeSize_eq_numNodes, htree]
  split_ifs
  · rw [numNodes_buildKdTree, hCard]
  · simp [BinaryTree.numNodes]
  · simp [BinaryTree.numNodes]
  · rw [treeSize_eq_numNodes]

/-- Exact static tree sizes after Case 4 deletion (`|T_{i-1}| = |T_{i-2}| = 0`, swap `T_i` into
`T_{i-2}`). -/
theorem treeSize_delete_case4 {T : LogKdTree k α β} (hT : T.Valid) (mode : RebalanceMode)
    {x : Lex (Fin k → α)} {i : ℕ} {v : β} (hx : T.kdIndex x = some i)
    (hempty : ¬ ((T.values x).erase v).Nonempty) (hi2 : 2 ≤ i)
    (hnot1 : ¬ (T.treeSize i - 1 > 2 ^ (i - 2)))
    (h1z : T.treeSize (i - 1) = 0) (h2z : T.treeSize (i - 2) = 0) (j : ℕ) :
    (T.delete mode x v).treeSize j =
      if j = i - 2 then T.treeSize i - 1
      else if j = i then 0 else T.treeSize j := by
  have hNumPre := (delete_rebalance_facts hT (mode == .allCases) hx).1
  have hNumFinal := (delete_rebalance_facts hT (mode != .none) hx).1
  have hTget : T.trees.getD j .nil = T.treeAt j := by
    cases T; exact (treeAt_mk _ _ _ _ j).symm
  have hnotLt : ¬ (i < 2) := by omega
  have htree : (T.delete mode x v).treeAt j =
      if j = i - 2 then maybeRebalance (mode != .none) (kdDelete 0 x (T.treeAt i))
      else if j = i then .nil else T.treeAt j := by
    unfold delete
    rw [hx]; dsimp only
    simp only [hempty, hnotLt, hNumPre, hnot1, h1z, h2z, ne_eq, not_true_eq_false, ↓reduceIte,
      treeAt_mk, getD_setTreeList, hTget]
  rw [treeSize_eq_numNodes, htree]
  split_ifs
  · exact hNumFinal
  · simp [BinaryTree.numNodes]
  · rw [treeSize_eq_numNodes]

end LogKdTree

end DeletionAlgorithm

end Papers.arxiv_2607_22764
