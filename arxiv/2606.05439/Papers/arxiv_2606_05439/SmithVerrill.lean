module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo Blanco, Robert Dougherty-Bliss,
   Natalya Ter-Saakov, Doron Zeilberger, "In How Many Ways can a Rectangle be Rectangled?",
   arXiv:2606.05439, https://arxiv.org/abs/2606.05439. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2606_05439.Automaton

import Mathlib.Tactic.Ring

/-!
# Smith–Verrill Recursive Transfer Matrices and Rational Generating Functions

This module formalizes, under standard Lean axioms, the Smith–Verrill recursive block-matrix
enumeration of rectangular tilings and the resulting explicit rational generating functions from
Blanco, Dougherty-Bliss, Ter-Saakov, and Zeilberger, *In How Many Ways can a Rectangle be
Rectangled?* (`arXiv:2606.05439`).

For each grid height `m ≥ 1`, Smith and Verrill define symmetric `2 ^ (m - 1) × 2 ^ (m - 1)`
integer matrices `M_m` and `B_m` by simultaneous `2 × 2` block recursion. Indexing rows and columns
by binary masks of the `m - 1` interior horizontal grid lines, we prove that `(M_m)_{S₁, S₂}` counts
all vertical wall subsets `V'` forming a legal follower transition between horizontal profiles `S₁`
and `S₂` in the cross-section grammar, while `B_m` counts those containing the bottom vertical
segment. This yields `#(grammarWords m n) = 1 · M_m ^ (n - 1) · 1ᵀ` (`m, n ≥ 1`), fast
`O(k · 2 ^ k)` block-tree evaluations for `3 × n` (`1 ≤ n ≤ 11`) and `6 × 6` (`535236230270`), the
resolvent identity `F_m(X) = 1 + X · 1 · (I - X M_m)⁻¹ · 1ᵀ`, and the explicit rational generating
functions `F_2(X), F_3(X), F_4(X), F_5(X)` proved via integer Krylov recurrences.

## Main declarations

* `finTwoPowSuccEquiv`, `finTwoPowSplitEquiv`: binary-block equivalences for `Fin (2 ^ (k + 1))`.
* `svBlockM`, `svBlockB`, `svMatrixM`, `svMatrixB`, `onesVec`: Smith–Verrill recursive matrices,
  block recurrences (`svMatrixM_one`, `svMatrixB_one`, `svMatrixM_succ`, `svMatrixB_succ`), and
  symmetry (`svMatrixM_transpose`, `svMatrixB_transpose`).
* `horizOfMask`, `horizOfMaskEquiv`, `svBlockM_apply_eq_card`, `svBlockB_apply_eq_card`,
  `card_grammarWords_eq_svMatrixM`, `card_grammarWords_eq_svMatrixM_mulVec`: combinatorial entry
  counts and grammar-word enumeration via `M_m`.
* `sv_three_seq`, `sv_six_six`, `card_grammarWords_three_seq`, `card_grammarWords_six_six`: exact
  numerical counts for `3 × n` (`1 ≤ n ≤ 11`) and `6 × 6`.
* `svSeriesZ`, `svSeries`, `svSeriesZ_eq_one_add_resolvent`, `svSeries_eq_one_add_resolvent`,
  `numPoly2`..`numPoly5`, `denPoly2`..`denPoly5`, `svSeries_two_eq`..`svSeries_five_eq`: resolvent
  generating series and explicit rational functions for `2 ≤ m ≤ 5`.

## Source correspondence

* Exact `6 × 6` count `535236230270` (`recto3.tex`, line 136) and `3 × n` sequence (`recto3.tex`,
  line 155): `sv_six_six`, `card_grammarWords_six_six`, `sv_three_seq`,
  `card_grammarWords_three_seq`.
* Smith–Verrill recursive matrices `M_m`, `B_m` and `a(m, n) = 1 · M_m ^ (n - 1) · 1ᵀ`
  (`recto3.tex`, lines 194–205): `svBlockM`, `svBlockB`, `svMatrixM`, `svMatrixB`, `svMatrixM_one`,
  `svMatrixB_one`, `svMatrixM_succ`, `svMatrixB_succ`, `card_grammarWords_eq_svMatrixM`.
* Resolvent `F_m(x) = 1 + x · 1 · (I - x M_m)⁻¹ · 1ᵀ` (`recto3.tex`, lines 209–216) and explicit
  rational functions `F_2`–`F_5` (`recto3.tex`, lines 221–246): `svSeries_eq_one_add_resolvent`,
  `grammarSeries_eq_one_add_resolvent`, `svSeries_two_eq`..`svSeries_five_eq`.

## Formalization Notes

None.
-/

public section

open scoped Finset Matrix

namespace Papers.arxiv_2606_05439

/-! ### Part 1: Smith–Verrill Recursive Matrices `M_m` and `B_m` -/

/-- Canonical equivalence splitting `Fin (2 ^ (k + 1))` into its lower and upper halves of size
`2 ^ k`. -/
def finTwoPowSuccEquiv (k : ℕ) : Fin (2 ^ k) ⊕ Fin (2 ^ k) ≃ Fin (2 ^ (k + 1)) where
  toFun
    | Sum.inl i => ⟨i.val, by have hi := i.isLt; rw [pow_succ]; omega⟩
    | Sum.inr i => ⟨2 ^ k + i.val, by have hi := i.isLt; rw [pow_succ]; omega⟩
  invFun j :=
    if h : j.val < 2 ^ k then Sum.inl ⟨j.val, h⟩
    else Sum.inr ⟨j.val - 2 ^ k, by
      have hj : j.val < 2 ^ k * 2 := by simpa [pow_succ] using j.isLt
      omega⟩
  left_inv
    | Sum.inl i => by simp [i.isLt]
    | Sum.inr i => by
        have hnot : ¬ (2 ^ k + i.val < 2 ^ k) := by omega
        simp [hnot]
  right_inv j := by
    by_cases h : j.val < 2 ^ k
    · simp [h]
    · simp only [h, dite_false]; ext; dsimp; omega

@[simp, grind =]
theorem finTwoPowSuccEquiv_inl_val (k : ℕ) (i : Fin (2 ^ k)) :
    (finTwoPowSuccEquiv k (Sum.inl i)).val = i.val := by rfl

@[simp, grind =]
theorem finTwoPowSuccEquiv_inr_val (k : ℕ) (i : Fin (2 ^ k)) :
    (finTwoPowSuccEquiv k (Sum.inr i)).val = 2 ^ k + i.val := by rfl

/-- Canonical binary-block equivalence `Fin (2 ^ (m - 1)) ⊕ Fin (2 ^ (m - 1)) ≃ Fin (2 ^ m)` for
`1 ≤ m`. -/
def finTwoPowSplitEquiv {m : ℕ} (hm : 1 ≤ m) :
    Fin (2 ^ (m - 1)) ⊕ Fin (2 ^ (m - 1)) ≃ Fin (2 ^ m) :=
  (finTwoPowSuccEquiv (m - 1)).trans (finCongr (by rw [Nat.sub_add_cancel hm]))

@[simp, grind =]
theorem finTwoPowSplitEquiv_inl_val {m : ℕ} (hm : 1 ≤ m) (i : Fin (2 ^ (m - 1))) :
    (finTwoPowSplitEquiv hm (Sum.inl i)).val = i.val := by simp [finTwoPowSplitEquiv]

@[simp, grind =]
theorem finTwoPowSplitEquiv_inr_val {m : ℕ} (hm : 1 ≤ m) (i : Fin (2 ^ (m - 1))) :
    (finTwoPowSplitEquiv hm (Sum.inr i)).val = 2 ^ (m - 1) + i.val := by simp [finTwoPowSplitEquiv]

private def svBlockPair :
    ∀ k : ℕ, Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℤ × Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℤ
  | 0 => (fun _ _ ↦ 2, fun _ _ ↦ 1)
  | k + 1 =>
      let p := svBlockPair k
      ((Matrix.fromBlocks p.1 p.2 p.2 (2 • p.1)).reindex
          (finTwoPowSuccEquiv k) (finTwoPowSuccEquiv k),
        (Matrix.fromBlocks p.2 p.2 p.2 p.1).reindex
          (finTwoPowSuccEquiv k) (finTwoPowSuccEquiv k))

/-- 0-indexed Smith–Verrill transfer matrix `svBlockM k` of order `2 ^ k × 2 ^ k`. -/
def svBlockM (k : ℕ) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℤ := (svBlockPair k).1

/-- 0-indexed Smith–Verrill auxiliary block matrix `svBlockB k` of order `2 ^ k × 2 ^ k`. -/
def svBlockB (k : ℕ) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℤ := (svBlockPair k).2

/-- Base case `svBlockM 0 = (2)`. -/
@[simp] theorem svBlockM_zero : svBlockM 0 = fun _ _ ↦ 2 := by rfl

/-- Base case `svBlockB 0 = (1)`. -/
@[simp] theorem svBlockB_zero : svBlockB 0 = fun _ _ ↦ 1 := by rfl

/-- Block recurrence for `svBlockM (k + 1)`. -/
theorem svBlockM_succ (k : ℕ) :
    svBlockM (k + 1) =
      (Matrix.fromBlocks (svBlockM k) (svBlockB k) (svBlockB k) (2 • svBlockM k)).reindex
        (finTwoPowSuccEquiv k) (finTwoPowSuccEquiv k) := by rfl

/-- Block recurrence for `svBlockB (k + 1)`. -/
theorem svBlockB_succ (k : ℕ) :
    svBlockB (k + 1) =
      (Matrix.fromBlocks (svBlockB k) (svBlockB k) (svBlockB k) (svBlockM k)).reindex
        (finTwoPowSuccEquiv k) (finTwoPowSuccEquiv k) := by rfl

private lemma svBlockPair_transpose :
    ∀ k : ℕ, (svBlockM k).transpose = svBlockM k ∧ (svBlockB k).transpose = svBlockB k
  | 0 => ⟨Matrix.ext fun _ _ ↦ rfl, Matrix.ext fun _ _ ↦ rfl⟩
  | k + 1 => by
      rcases svBlockPair_transpose k with ⟨hM, hB⟩
      exact ⟨by rw [svBlockM_succ, Matrix.transpose_reindex, Matrix.fromBlocks_transpose,
          Matrix.transpose_smul, hM, hB],
        by rw [svBlockB_succ, Matrix.transpose_reindex, Matrix.fromBlocks_transpose, hM, hB]⟩

/-- Every `svBlockM k` is symmetric. -/
@[simp] theorem svBlockM_transpose (k : ℕ) : (svBlockM k).transpose = svBlockM k :=
  (svBlockPair_transpose k).1

/-- Every `svBlockB k` is symmetric. -/
@[simp] theorem svBlockB_transpose (k : ℕ) : (svBlockB k).transpose = svBlockB k :=
  (svBlockPair_transpose k).2

/-- 1-indexed Smith–Verrill transfer matrix `M_m` of size `2 ^ (m - 1) × 2 ^ (m - 1)`. -/
def svMatrixM (m : ℕ) : Matrix (Fin (2 ^ (m - 1))) (Fin (2 ^ (m - 1))) ℤ := svBlockM (m - 1)

/-- Unfolding lemma for `svMatrixM`. -/
theorem svMatrixM_def (m : ℕ) : svMatrixM m = svBlockM (m - 1) := by rfl

/-- 1-indexed Smith–Verrill auxiliary matrix `B_m` of size `2 ^ (m - 1) × 2 ^ (m - 1)`. -/
def svMatrixB (m : ℕ) : Matrix (Fin (2 ^ (m - 1))) (Fin (2 ^ (m - 1))) ℤ := svBlockB (m - 1)

/-- Unfolding lemma for `svMatrixB`. -/
theorem svMatrixB_def (m : ℕ) : svMatrixB m = svBlockB (m - 1) := by rfl

/-- The all-ones integer vector `(1, …, 1) ∈ ℤ ^ N`. -/
def onesVec (N : ℕ) : Fin N → ℤ := fun _ ↦ 1

/-- Unfolding lemma for `onesVec`. -/
theorem onesVec_def (N : ℕ) : onesVec N = fun _ ↦ 1 := by rfl

@[simp, grind =] theorem onesVec_apply (N : ℕ) (i : Fin N) : onesVec N i = 1 := by rfl

/-- Base case `M_1 = (2)`. -/
@[simp] theorem svMatrixM_one : svMatrixM 1 = fun _ _ ↦ 2 := by rfl

/-- Base case `B_1 = (1)`. -/
@[simp] theorem svMatrixB_one : svMatrixB 1 = fun _ _ ↦ 1 := by rfl

/-- Smith–Verrill block recurrence for `M_{m + 1}` (`1 ≤ m`). -/
theorem svMatrixM_succ {m : ℕ} (hm : 1 ≤ m) :
    svMatrixM (m + 1) =
      (Matrix.fromBlocks (svMatrixM m) (svMatrixB m) (svMatrixB m) (2 • svMatrixM m)).reindex
        (finTwoPowSplitEquiv hm) (finTwoPowSplitEquiv hm) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have heq : finTwoPowSplitEquiv hm = finTwoPowSuccEquiv k := by
    ext x; cases x <;> simp [finTwoPowSplitEquiv]
  rw [heq]; rfl

/-- Smith–Verrill block recurrence for `B_{m + 1}` (`1 ≤ m`). -/
theorem svMatrixB_succ {m : ℕ} (hm : 1 ≤ m) :
    svMatrixB (m + 1) =
      (Matrix.fromBlocks (svMatrixB m) (svMatrixB m) (svMatrixB m) (svMatrixM m)).reindex
        (finTwoPowSplitEquiv hm) (finTwoPowSplitEquiv hm) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  have heq : finTwoPowSplitEquiv hm = finTwoPowSuccEquiv k := by
    ext x; cases x <;> simp [finTwoPowSplitEquiv]
  rw [heq]; rfl

/-- Symmetry of the Smith–Verrill matrix `M_m`. -/
@[simp] theorem svMatrixM_transpose (m : ℕ) : (svMatrixM m).transpose = svMatrixM m :=
  svBlockM_transpose (m - 1)

/-- Symmetry of the Smith–Verrill matrix `B_m`. -/
@[simp] theorem svMatrixB_transpose (m : ℕ) : (svMatrixB m).transpose = svMatrixB m :=
  svBlockB_transpose (m - 1)

/-! ### Part 2: Exact Grammar Enumeration via `M_m` -/

private lemma testBit_lt_two_pow_aux : ∀ {k m : ℕ}, m < 2 ^ k → m.testBit k = false
  | 0, m, hm => by
      have hm0 : m = 0 := by simpa using hm
      subst hm0; rfl
  | k + 1, m, hm => by
      rw [Nat.testBit_succ]; exact testBit_lt_two_pow_aux (by rw [pow_succ] at hm; omega)

private lemma testBit_two_pow_add_self : ∀ {k m : ℕ}, m < 2 ^ k → (2 ^ k + m).testBit k = true
  | 0, m, hm => by
      have hm0 : m = 0 := by simpa using hm
      subst hm0; rfl
  | k + 1, m, hm => by
      rw [Nat.testBit_succ]
      have hdiv : (2 ^ (k + 1) + m) / 2 = 2 ^ k + m / 2 := by rw [pow_succ]; omega
      rw [hdiv]; exact testBit_two_pow_add_self (by rw [pow_succ] at hm; omega)

private lemma testBit_two_pow_add_lt :
    ∀ {j k : ℕ}, j < k → ∀ m : ℕ, (2 ^ k + m).testBit j = m.testBit j
  | 0, k, hj, m => by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hj
      simp only [Nat.testBit_zero, pow_succ, Nat.add_comm _ m, Nat.add_mul_mod_self_right]
  | j + 1, k, hj, m => by
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' (Nat.one_le_of_lt hj)
      rw [Nat.testBit_succ, Nat.testBit_succ]
      have hdiv : (2 ^ (k' + 1) + m) / 2 = 2 ^ k' + m / 2 := by rw [pow_succ]; omega
      rw [hdiv]; exact testBit_two_pow_add_lt (by omega) (m / 2)

/-- Maps a binary mask `S : Fin (2 ^ k)` to the horizontal edge subset of `Fin (k + 2)` containing
`0`, `Fin.last (k + 1)`, and `i + 1` for each `i : Fin k` with `S.val.testBit i.val = true`. -/
def horizOfMask (k : ℕ) (S : Fin (2 ^ k)) : Finset (Fin (k + 2)) :=
  insert 0 (insert (Fin.last (k + 1))
    ((Finset.univ.filter fun i : Fin k ↦ S.val.testBit i.val).image
      fun i : Fin k ↦ ⟨i.val + 1, by omega⟩))

/-- Unfolding lemma for `horizOfMask`. -/
theorem horizOfMask_def (k : ℕ) (S : Fin (2 ^ k)) :
    horizOfMask k S = insert 0 (insert (Fin.last (k + 1))
      ((Finset.univ.filter fun i : Fin k ↦ S.val.testBit i.val).image
        fun i : Fin k ↦ ⟨i.val + 1, by omega⟩)) := by rfl

@[simp] theorem zero_mem_horizOfMask (k : ℕ) (S : Fin (2 ^ k)) :
    (0 : Fin (k + 2)) ∈ horizOfMask k S := Finset.mem_insert_self _ _

@[simp] theorem last_mem_horizOfMask (k : ℕ) (S : Fin (2 ^ k)) :
    Fin.last (k + 1) ∈ horizOfMask k S := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)

@[simp, grind =]
theorem interior_mem_horizOfMask_iff (k : ℕ) (S : Fin (2 ^ k)) (i : Fin k) :
    (⟨i.val + 1, by omega⟩ : Fin (k + 2)) ∈ horizOfMask k S ↔ S.val.testBit i.val = true := by
  rw [horizOfMask_def, Finset.mem_insert, Finset.mem_insert, Finset.mem_image]
  have hne0 : (⟨i.val + 1, by omega⟩ : Fin (k + 2)) ≠ 0 :=
    fun h ↦ by have := congrArg Fin.val h; dsimp at this; omega
  have hnelast : (⟨i.val + 1, by omega⟩ : Fin (k + 2)) ≠ Fin.last (k + 1) :=
    fun h ↦ by have := congrArg Fin.val h; simp only [Fin.val_last] at this; omega
  simp only [hne0, hnelast, false_or, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨j, hj, hjeq⟩ ↦ ?_, fun hi ↦ ⟨i, hi, rfl⟩⟩
  have hij : j = i := Fin.ext (by have := congrArg Fin.val hjeq; dsimp at this; omega)
  exact hij ▸ hj

/-- `horizOfMask k` is injective. -/
theorem horizOfMask_injective (k : ℕ) : Function.Injective (horizOfMask k) := by
  intro S₁ S₂ h; apply Fin.ext; apply Nat.eq_of_testBit_eq; intro j
  by_cases hj : j < k
  · let i : Fin k := ⟨j, hj⟩
    have hmem := congrArg ((⟨i.val + 1, by omega⟩ : Fin (k + 2)) ∈ ·) h
    simp only [interior_mem_horizOfMask_iff] at hmem
    exact Bool.eq_iff_iff.mpr (Eq.to_iff hmem)
  · have hle : 2 ^ k ≤ 2 ^ j := Nat.pow_le_pow_right (by omega) (by omega)
    rw [testBit_lt_two_pow_aux (lt_of_lt_of_le S₁.isLt hle),
      testBit_lt_two_pow_aux (lt_of_lt_of_le S₂.isLt hle)]

private def maskOfHoriz : ∀ k : ℕ, Finset (Fin (k + 2)) → Fin (2 ^ k)
  | 0, _ => ⟨0, Nat.one_pos⟩
  | k + 1, H =>
      let H₀ : Finset (Fin (k + 2)) := insert (Fin.last (k + 1))
        (Finset.univ.filter fun y : Fin (k + 2) ↦ (⟨y.val, by omega⟩ : Fin (k + 3)) ∈ H)
      if (⟨k + 1, by omega⟩ : Fin (k + 3)) ∈ H then
        finTwoPowSuccEquiv k (Sum.inr (maskOfHoriz k H₀))
      else finTwoPowSuccEquiv k (Sum.inl (maskOfHoriz k H₀))

private def extendHoriz (k : ℕ) (H : Finset (Fin (k + 2))) (b : Bool) : Finset (Fin (k + 3)) :=
  Finset.univ.filter fun y : Fin (k + 3) ↦
    if hy : y.val ≤ k then (⟨y.val, by omega⟩ : Fin (k + 2)) ∈ H
    else if y.val = k + 1 then b = true else true

private lemma mem_extendHoriz_of_le {k : ℕ} {H : Finset (Fin (k + 2))} {b : Bool}
    {y : Fin (k + 3)} (hy : y.val ≤ k) :
    y ∈ extendHoriz k H b ↔ (⟨y.val, by omega⟩ : Fin (k + 2)) ∈ H := by
  simp only [extendHoriz, Finset.mem_filter, Finset.mem_univ, true_and, hy, ↓reduceDIte]

private lemma mem_extendHoriz_mid {k : ℕ} {H : Finset (Fin (k + 2))} {b : Bool} :
    (⟨k + 1, by omega⟩ : Fin (k + 3)) ∈ extendHoriz k H b ↔ b = true := by
  have hnot : ¬ (k + 1 ≤ k) := by omega
  simp [extendHoriz, hnot]

private lemma last_mem_extendHoriz (k : ℕ) (H : Finset (Fin (k + 2))) (b : Bool) :
    Fin.last (k + 2) ∈ extendHoriz k H b := by
  have hnot1 : ¬ (k + 2 ≤ k) := by omega
  simp [extendHoriz, hnot1]

private lemma horizOfMask_succ_bool (k : ℕ) (S : Fin (2 ^ k)) (b : Bool) :
    horizOfMask (k + 1) (finTwoPowSuccEquiv k (if b then Sum.inr S else Sum.inl S)) =
      extendHoriz k (horizOfMask k S) b := by
  ext y
  by_cases hy0 : y = 0
  · subst hy0
    exact iff_of_true (zero_mem_horizOfMask _ _)
      ((mem_extendHoriz_of_le (Nat.zero_le k)).mpr (zero_mem_horizOfMask k S))
  · by_cases hyk : y.val ≤ k
    · have hy_pos : 0 < y.val := Nat.pos_of_ne_zero fun h ↦ hy0 (Fin.ext h)
      let j : Fin (k + 1) := ⟨y.val - 1, by omega⟩
      let i : Fin k := ⟨y.val - 1, by omega⟩
      have hL : y ∈ horizOfMask (k + 1)
          (finTwoPowSuccEquiv k (if b then Sum.inr S else Sum.inl S)) ↔
          (finTwoPowSuccEquiv k (if b then Sum.inr S else Sum.inl S)).val.testBit j.val = true := by
        have hyj : y = ⟨j.val + 1, by omega⟩ := Fin.ext (by dsimp [j]; omega)
        rw [hyj, interior_mem_horizOfMask_iff]
      have hR : (⟨y.val, by omega⟩ : Fin (k + 2)) ∈ horizOfMask k S ↔
          S.val.testBit i.val = true := by
        have hyi : (⟨y.val, by omega⟩ : Fin (k + 2)) = ⟨i.val + 1, by omega⟩ :=
          Fin.ext (by dsimp [i]; omega)
        rw [hyi, interior_mem_horizOfMask_iff]
      have hbit : (finTwoPowSuccEquiv k (if b then Sum.inr S else Sum.inl S)).val.testBit j.val =
          S.val.testBit i.val := by
        cases b
        · rfl
        · dsimp only [ite_true, finTwoPowSuccEquiv_inr_val, j, i]
          exact testBit_two_pow_add_lt (by omega) S.val
      rw [hL, mem_extendHoriz_of_le hyk, hR, hbit]
    · by_cases hy1 : y.val = k + 1
      · let j : Fin (k + 1) := ⟨k, by omega⟩
        have hyj : y = ⟨j.val + 1, by omega⟩ := Fin.ext hy1
        have hyeq : y = ⟨k + 1, by omega⟩ := Fin.ext hy1
        have hL : y ∈ horizOfMask (k + 1)
            (finTwoPowSuccEquiv k (if b then Sum.inr S else Sum.inl S)) ↔ b = true := by
          rw [hyj, interior_mem_horizOfMask_iff]
          cases b <;> simp [j, testBit_lt_two_pow_aux S.isLt, testBit_two_pow_add_self S.isLt]
        exact hL.trans (by rw [hyeq, mem_extendHoriz_mid])
      · have hylast : y = Fin.last (k + 2) := Fin.ext (by simp; omega)
        subst hylast; exact iff_of_true (last_mem_horizOfMask _ _) (last_mem_extendHoriz _ _ _)

private lemma horizOfMask_maskOfHoriz :
    ∀ (k : ℕ) {H : Finset (Fin (k + 2))},
      (0 : Fin (k + 2)) ∈ H → Fin.last (k + 1) ∈ H → horizOfMask k (maskOfHoriz k H) = H
  | 0, H, h0, hlast => by
      ext y; fin_cases y
      · exact iff_of_true (zero_mem_horizOfMask 0 _) h0
      · exact iff_of_true (last_mem_horizOfMask 0 _) hlast
  | k + 1, H, h0, hlast => by
      let H₀ : Finset (Fin (k + 2)) := insert (Fin.last (k + 1))
        (Finset.univ.filter fun y : Fin (k + 2) ↦ (⟨y.val, by omega⟩ : Fin (k + 3)) ∈ H)
      let b : Bool := decide ((⟨k + 1, by omega⟩ : Fin (k + 3)) ∈ H)
      have h0' : (0 : Fin (k + 2)) ∈ H₀ :=
        Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩)
      have hmask : maskOfHoriz (k + 1) H = finTwoPowSuccEquiv k
          (if b then Sum.inr (maskOfHoriz k H₀) else Sum.inl (maskOfHoriz k H₀)) := by
        change (if (⟨k + 1, by omega⟩ : Fin (k + 3)) ∈ H then
            finTwoPowSuccEquiv k (Sum.inr (maskOfHoriz k H₀))
          else finTwoPowSuccEquiv k (Sum.inl (maskOfHoriz k H₀))) = _
        by_cases hm : (⟨k + 1, by omega⟩ : Fin (k + 3)) ∈ H <;>
          simp only [hm, ↓reduceIte, b, decide_true, decide_false, Bool.false_eq_true]
      rw [hmask, horizOfMask_succ_bool, horizOfMask_maskOfHoriz k h0' (Finset.mem_insert_self _ _)]
      ext y
      by_cases hyk : y.val ≤ k
      · rw [mem_extendHoriz_of_le hyk]
        have hne : (⟨y.val, by omega⟩ : Fin (k + 2)) ≠ Fin.last (k + 1) :=
          fun h ↦ by have := congrArg Fin.val h; simp only [Fin.val_last] at this; omega
        simp [H₀, hne]
      · by_cases hy1 : y.val = k + 1
        · have hk3 : k + 1 < k + 3 := by omega
          have hyeq : y = ⟨k + 1, hk3⟩ := Fin.ext hy1
          subst hyeq; simp [mem_extendHoriz_mid, b]
        · have hylast : y = Fin.last (k + 2) := Fin.ext (by simp; omega)
          subst hylast; exact iff_of_true (last_mem_extendHoriz _ _ _) hlast

private lemma maskOfHoriz_horizOfMask (k : ℕ) (S : Fin (2 ^ k)) :
    maskOfHoriz k (horizOfMask k S) = S :=
  horizOfMask_injective k
    (horizOfMask_maskOfHoriz k (zero_mem_horizOfMask k S) (last_mem_horizOfMask k S))

/-- Canonical equivalence between binary masks `Fin (2 ^ k)` and horizontal edge subsets of
`Fin (k + 2)` containing both boundary edges `0` and `Fin.last (k + 1)`. -/
def horizOfMaskEquiv (k : ℕ) :
    Fin (2 ^ k) ≃ {H : Finset (Fin (k + 2)) // (0 : Fin (k + 2)) ∈ H ∧ Fin.last (k + 1) ∈ H} where
  toFun S := ⟨horizOfMask k S, zero_mem_horizOfMask k S, last_mem_horizOfMask k S⟩
  invFun H := maskOfHoriz k H.1
  left_inv := maskOfHoriz_horizOfMask k
  right_inv H := Subtype.ext (horizOfMask_maskOfHoriz k H.2.1 H.2.2)

@[simp] theorem horizOfMaskEquiv_apply_coe (k : ℕ) (S : Fin (2 ^ k)) :
    (horizOfMaskEquiv k S : Finset (Fin (k + 2))) = horizOfMask k S := by rfl

private def liftVert (k : ℕ) (V₀ : Finset (Fin (k + 1))) (c : Bool) : Finset (Fin (k + 2)) :=
  Finset.univ.filter fun i : Fin (k + 2) ↦
    if hi : i.val < k + 1 then (⟨i.val, hi⟩ : Fin (k + 1)) ∈ V₀ else c = true

private lemma cast_mem_liftVert_iff (k : ℕ) (V₀ : Finset (Fin (k + 1))) (c : Bool)
    (i : Fin (k + 1)) (h : i.val < k + 2) :
    (⟨i.val, h⟩ : Fin (k + 2)) ∈ liftVert k V₀ c ↔ i ∈ V₀ := by
  simp only [liftVert, Finset.mem_filter, Finset.mem_univ, true_and, i.isLt, ↓reduceDIte, Fin.eta]

private lemma last_mem_liftVert_iff {k : ℕ} {V₀ : Finset (Fin (k + 1))} {c : Bool} :
    Fin.last (k + 1) ∈ liftVert k V₀ c ↔ c = true := by simp [liftVert]

private def vertSplitEquiv (k : ℕ) : Finset (Fin (k + 1)) × Bool ≃ Finset (Fin (k + 2)) where
  toFun p := liftVert k p.1 p.2
  invFun V' := (Finset.univ.filter fun i : Fin (k + 1) ↦ (⟨i.val, by omega⟩ : Fin (k + 2)) ∈ V',
    decide (Fin.last (k + 1) ∈ V'))
  left_inv := fun ⟨V₀, c⟩ ↦ Prod.ext
    (Finset.ext fun i ↦ by simp [cast_mem_liftVert_iff k V₀ c i]) (by simp [last_mem_liftVert_iff])
  right_inv V' := by
    ext i; by_cases hi : i.val < k + 1
    · simpa only [Fin.eta, Finset.mem_filter, Finset.mem_univ, true_and] using
        cast_mem_liftVert_iff k
          (Finset.univ.filter fun j : Fin (k + 1) ↦ (⟨j.val, by omega⟩ : Fin (k + 2)) ∈ V')
          (decide (Fin.last (k + 1) ∈ V')) ⟨i.val, hi⟩ i.isLt
    · have hilast : i = Fin.last (k + 1) := Fin.ext (by simp; omega)
      subst hilast; simp [last_mem_liftVert_iff]

private lemma card_filter_liftVert (k : ℕ) (P : Finset (Fin (k + 2)) → Prop) [DecidablePred P] :
    #(Finset.univ.filter P) =
      #(Finset.univ.filter fun p : Finset (Fin (k + 1)) × Bool ↦ P (liftVert k p.1 p.2)) := by
  refine Finset.card_bij (fun V' _ ↦ (vertSplitEquiv k).symm V') ?_
    (fun _ _ _ _ h ↦ (vertSplitEquiv k).symm.injective h)
    fun p hp ↦ ⟨vertSplitEquiv k p,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩,
      (vertSplitEquiv k).symm_apply_apply p⟩
  intro V' hV'; rw [Finset.mem_filter] at hV' ⊢
  have heq : liftVert k ((vertSplitEquiv k).symm V').1 ((vertSplitEquiv k).symm V').2 = V' :=
    (vertSplitEquiv k).apply_symm_apply V'
  exact ⟨Finset.mem_univ _, heq.symm ▸ hV'.2⟩

private def bottomCompat (b₁ b₂ a c : Bool) : Prop :=
  (a ≠ c → b₁ = true ∧ b₂ = true) ∧ (a = false ∧ c = false → (b₂ = true ↔ b₁ = true))

private instance instDecidableBottomCompat (b₁ b₂ a c : Bool) :
    Decidable (bottomCompat b₁ b₂ a c) := inferInstanceAs (Decidable (_ ∧ _))

private lemma isLegalFollower_extend_iff {k : ℕ} {H₁ H₂ : Finset (Fin (k + 2))}
    (hlast₁ : Fin.last (k + 1) ∈ H₁) (hlast₂ : Fin.last (k + 1) ∈ H₂)
    (b₁ b₂ : Bool) (V₀ : Finset (Fin (k + 1))) (c : Bool) :
    IsLegalFollower ⟨Finset.univ, extendHoriz k H₁ b₁⟩ ⟨liftVert k V₀ c, extendHoriz k H₂ b₂⟩ ↔
      IsLegalFollower ⟨Finset.univ, H₁⟩ ⟨V₀, H₂⟩ ∧
        bottomCompat b₁ b₂ (decide (Fin.last k ∈ V₀)) c := by
  have habv_le : ∀ (n : ℕ) (hn : n ≤ k),
      (∃ h : 0 < n, (⟨n - 1, by omega⟩ : Fin (k + 2)) ∈ liftVert k V₀ c) ↔
        (∃ h : 0 < n, (⟨n - 1, by omega⟩ : Fin (k + 1)) ∈ V₀) :=
    fun n hn ↦ exists_congr fun _ ↦ cast_mem_liftVert_iff k V₀ c ⟨n - 1, by omega⟩ (by omega)
  have hbel_le : ∀ (n : ℕ) (hn : n ≤ k),
      (∃ h : n < k + 2, (⟨n, h⟩ : Fin (k + 2)) ∈ liftVert k V₀ c) ↔
        (∃ h : n < k + 1, (⟨n, h⟩ : Fin (k + 1)) ∈ V₀) := fun n hn ↦ by
    have h1 : n < k + 2 := by omega
    have h2 : n < k + 1 := by omega
    simp only [h1, h2, exists_true_left]; exact cast_mem_liftVert_iff k V₀ c ⟨n, h2⟩ h1
  have habv_mid :
      (∃ h : 0 < k + 1, (⟨(k + 1) - 1, by omega⟩ : Fin (k + 2)) ∈ liftVert k V₀ c) ↔
        decide (Fin.last k ∈ V₀) = true := by
    simp only [Nat.zero_lt_succ, exists_true_left, Nat.add_sub_cancel, decide_eq_true_eq]
    exact cast_mem_liftVert_iff k V₀ c (Fin.last k) (by omega)
  have hbel_mid :
      (∃ h : k + 1 < k + 2, (⟨k + 1, h⟩ : Fin (k + 2)) ∈ liftVert k V₀ c) ↔ c = true := by
    simp only [Nat.lt_succ_self, exists_true_left]; exact last_mem_liftVert_iff
  rw [isLegalFollower_iff_local, isLegalFollower_iff_local]
  constructor
  · intro h'; refine ⟨fun z ↦ ?_, ?_⟩
    · dsimp only; by_cases hz : z.val ≤ k
      · have hy := h' ⟨z.val, by omega⟩; dsimp only at hy
        have hH₁ := mem_extendHoriz_of_le (H := H₁) (b := b₁) (y := ⟨z.val, by omega⟩) hz
        have hH₂ := mem_extendHoriz_of_le (H := H₂) (b := b₂) (y := ⟨z.val, by omega⟩) hz
        simp only [Fin.eta] at hH₁ hH₂
        rwa [habv_le z.val hz, hbel_le z.val hz, hH₁, hH₂] at hy
      · have hzlast : z = Fin.last (k + 1) := Fin.ext (by simp; omega)
        subst hzlast; exact ⟨fun _ ↦ ⟨hlast₁, hlast₂⟩, fun _ ↦ iff_of_true hlast₂ hlast₁⟩
    · have hy := h' ⟨k + 1, by omega⟩; dsimp only at hy
      rw [habv_mid, hbel_mid, mem_extendHoriz_mid, mem_extendHoriz_mid] at hy
      exact ⟨fun hne ↦ hy.1 fun hiff ↦ hne (Bool.eq_iff_iff.mpr hiff),
        fun ⟨ha, hc⟩ ↦ hy.2 (by simp [ha, hc])⟩
  · rintro ⟨h, hcompat⟩ y; dsimp only; by_cases hyk : y.val ≤ k
    · have hz := h ⟨y.val, by omega⟩; dsimp only at hz
      rwa [habv_le y.val hyk, hbel_le y.val hyk, mem_extendHoriz_of_le hyk,
        mem_extendHoriz_of_le hyk]
    · by_cases hy1 : y.val = k + 1
      · have hk3 : k + 1 < k + 3 := by omega
        have hyeq : y = ⟨k + 1, hk3⟩ := Fin.ext hy1
        subst hyeq; dsimp only
        rw [habv_mid, hbel_mid, mem_extendHoriz_mid, mem_extendHoriz_mid]
        refine ⟨fun hne ↦ hcompat.1 fun heq ↦ hne (heq ▸ Iff.rfl), fun ⟨ha, hc⟩ ↦ hcompat.2 ?_⟩
        simp only [Bool.not_eq_true] at ha hc; exact ⟨ha, hc⟩
      · have hylast : y = Fin.last (k + 2) := Fin.ext (by simp; omega)
        subst hylast
        exact ⟨fun _ ↦ ⟨last_mem_extendHoriz k H₁ b₁, last_mem_extendHoriz k H₂ b₂⟩,
          fun _ ↦ iff_of_true (last_mem_extendHoriz k H₂ b₂) (last_mem_extendHoriz k H₁ b₁)⟩

private def legalVertsM (k : ℕ) (S₁ S₂ : Fin (2 ^ k)) : Finset (Finset (Fin (k + 1))) :=
  Finset.univ.filter fun V' : Finset (Fin (k + 1)) ↦
    IsLegalFollower ⟨Finset.univ, horizOfMask k S₁⟩ ⟨V', horizOfMask k S₂⟩

private def legalVertsB (k : ℕ) (S₁ S₂ : Fin (2 ^ k)) : Finset (Finset (Fin (k + 1))) :=
  Finset.univ.filter fun V' : Finset (Fin (k + 1)) ↦
    Fin.last k ∈ V' ∧ IsLegalFollower ⟨Finset.univ, horizOfMask k S₁⟩ ⟨V', horizOfMask k S₂⟩

private lemma card_legalVertsM_succ (k : ℕ) (S₁ S₂ : Fin (2 ^ k)) (b₁ b₂ : Bool) :
    #(legalVertsM (k + 1)
        (finTwoPowSuccEquiv k (if b₁ then Sum.inr S₁ else Sum.inl S₁))
        (finTwoPowSuccEquiv k (if b₂ then Sum.inr S₂ else Sum.inl S₂))) =
      #(Finset.univ.filter fun p : Finset (Fin (k + 1)) × Bool ↦
        p.1 ∈ legalVertsM k S₁ S₂ ∧ bottomCompat b₁ b₂ (decide (Fin.last k ∈ p.1)) p.2) := by
  change #(Finset.univ.filter fun V' : Finset (Fin (k + 2)) ↦
      IsLegalFollower ⟨Finset.univ, horizOfMask (k + 1) _⟩ ⟨V', horizOfMask (k + 1) _⟩) = _
  rw [horizOfMask_succ_bool, horizOfMask_succ_bool, card_filter_liftVert]
  congr 1; ext ⟨V₀, c⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, legalVertsM,
    isLegalFollower_extend_iff (last_mem_horizOfMask k S₁) (last_mem_horizOfMask k S₂)]

private lemma card_legalVertsB_succ (k : ℕ) (S₁ S₂ : Fin (2 ^ k)) (b₁ b₂ : Bool) :
    #(legalVertsB (k + 1)
        (finTwoPowSuccEquiv k (if b₁ then Sum.inr S₁ else Sum.inl S₁))
        (finTwoPowSuccEquiv k (if b₂ then Sum.inr S₂ else Sum.inl S₂))) =
      #(Finset.univ.filter fun p : Finset (Fin (k + 1)) × Bool ↦
        p.2 = true ∧ p.1 ∈ legalVertsM k S₁ S₂ ∧
          bottomCompat b₁ b₂ (decide (Fin.last k ∈ p.1)) p.2) := by
  change #(Finset.univ.filter fun V' : Finset (Fin (k + 2)) ↦
      Fin.last (k + 1) ∈ V' ∧
        IsLegalFollower ⟨Finset.univ, horizOfMask (k + 1) _⟩ ⟨V', horizOfMask (k + 1) _⟩) = _
  rw [horizOfMask_succ_bool, horizOfMask_succ_bool, card_filter_liftVert]
  congr 1; ext ⟨V₀, c⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, legalVertsM, last_mem_liftVert_iff,
    isLegalFollower_extend_iff (last_mem_horizOfMask k S₁) (last_mem_horizOfMask k S₂)]

private lemma bottomCompat_ff (a c : Bool) : bottomCompat false false a c ↔ c = a := by
  cases a <;> cases c <;> decide

private lemma bottomCompat_diff (b a c : Bool) :
    bottomCompat b (!b) a c ↔ a = true ∧ c = true := by cases b <;> cases a <;> cases c <;> decide

private lemma bottomCompat_tt (a c : Bool) : bottomCompat true true a c ↔ True := by
  cases a <;> cases c <;> decide

private lemma card_pair_eq_self {α : Type*} [Fintype α] [DecidableEq α]
    (s : Finset α) (f : α → Bool) :
    #(Finset.univ.filter fun p : α × Bool ↦ p.1 ∈ s ∧ p.2 = f p.1) = #s := by
  refine Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ (Finset.mem_filter.mp hp).2.1) ?_
    fun a ha ↦ ⟨(a, f a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, rfl⟩, rfl⟩
  rintro ⟨a₁, c₁⟩ h₁ ⟨a₂, c₂⟩ h₂ (rfl : a₁ = a₂)
  exact Prod.ext rfl ((Finset.mem_filter.mp h₁).2.2.trans (Finset.mem_filter.mp h₂).2.2.symm)

private lemma card_pair_both {α : Type*} [Fintype α] [DecidableEq α] (s : Finset α) :
    #(Finset.univ.filter fun p : α × Bool ↦ p.1 ∈ s) = 2 * #s := by
  have heq : (Finset.univ.filter fun p : α × Bool ↦ p.1 ∈ s) = s ×ˢ Finset.univ := by
    ext ⟨a, c⟩; simp
  rw [heq, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]

private lemma card_pair_last_true (k : ℕ) (S₁ S₂ : Fin (2 ^ k)) :
    #(Finset.univ.filter fun p : Finset (Fin (k + 1)) × Bool ↦
        p.1 ∈ legalVertsM k S₁ S₂ ∧ (decide (Fin.last k ∈ p.1) = true ∧ p.2 = true)) =
      #(legalVertsB k S₁ S₂) := by
  have heq : (Finset.univ.filter fun p : Finset (Fin (k + 1)) × Bool ↦
      p.1 ∈ legalVertsM k S₁ S₂ ∧ (decide (Fin.last k ∈ p.1) = true ∧ p.2 = true)) =
    (Finset.univ.filter fun p : Finset (Fin (k + 1)) × Bool ↦
      p.1 ∈ legalVertsB k S₁ S₂ ∧ p.2 = true) := by
    ext ⟨V₀, c⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, legalVertsM, legalVertsB,
      decide_eq_true_eq]; tauto
  rw [heq]; exact card_pair_eq_self (legalVertsB k S₁ S₂) (fun _ ↦ true)

private lemma card_legalVerts_diff (k : ℕ) (S₁ S₂ : Fin (2 ^ k)) (b : Bool) :
    #(legalVertsM (k + 1) (finTwoPowSuccEquiv k (if b then Sum.inr S₁ else Sum.inl S₁))
        (finTwoPowSuccEquiv k (if !b then Sum.inr S₂ else Sum.inl S₂))) =
      #(legalVertsB k S₁ S₂) ∧
    #(legalVertsB (k + 1) (finTwoPowSuccEquiv k (if b then Sum.inr S₁ else Sum.inl S₁))
        (finTwoPowSuccEquiv k (if !b then Sum.inr S₂ else Sum.inl S₂))) =
      #(legalVertsB k S₁ S₂) := by
  refine ⟨?_, ?_⟩
  · rw [card_legalVertsM_succ]; simp only [bottomCompat_diff]; exact card_pair_last_true k S₁ S₂
  · rw [card_legalVertsB_succ]; simp only [bottomCompat_diff]
    have hf : (Finset.univ.filter fun p : Finset (Fin (k + 1)) × Bool ↦
        p.2 = true ∧ p.1 ∈ legalVertsM k S₁ S₂ ∧
          (decide (Fin.last k ∈ p.1) = true ∧ p.2 = true)) =
      (Finset.univ.filter fun p : Finset (Fin (k + 1)) × Bool ↦
        p.1 ∈ legalVertsM k S₁ S₂ ∧ (decide (Fin.last k ∈ p.1) = true ∧ p.2 = true)) := by
      ext ⟨V₀, c⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; tauto
    rw [hf, card_pair_last_true]

private lemma svBlockPair_apply_eq_card :
    ∀ (k : ℕ) (S₁ S₂ : Fin (2 ^ k)),
      svBlockM k S₁ S₂ = (#(legalVertsM k S₁ S₂) : ℤ) ∧
        svBlockB k S₁ S₂ = (#(legalVertsB k S₁ S₂) : ℤ)
  | 0, S₁, S₂ => by
      have hall : ∀ V' : Finset (Fin 1),
          IsLegalFollower ⟨Finset.univ, horizOfMask 0 S₁⟩ ⟨V', horizOfMask 0 S₂⟩ := by
        intro V'; rw [isLegalFollower_iff_local]; intro y; fin_cases y
        · exact ⟨fun _ ↦ ⟨zero_mem_horizOfMask 0 S₁, zero_mem_horizOfMask 0 S₂⟩,
            fun _ ↦ iff_of_true (zero_mem_horizOfMask 0 S₂) (zero_mem_horizOfMask 0 S₁)⟩
        · exact ⟨fun _ ↦ ⟨last_mem_horizOfMask 0 S₁, last_mem_horizOfMask 0 S₂⟩,
            fun _ ↦ iff_of_true (last_mem_horizOfMask 0 S₂) (last_mem_horizOfMask 0 S₁)⟩
      refine ⟨?_, ?_⟩
      · have hM : legalVertsM 0 S₁ S₂ = Finset.univ := Finset.ext fun V' ↦ by
          simp only [legalVertsM, Finset.mem_filter, Finset.mem_univ, true_and]
          exact iff_of_true (hall V') trivial
        rw [svBlockM_zero, hM, Finset.card_univ, Fintype.card_finset, Fintype.card_fin]; rfl
      · have hB : legalVertsB 0 S₁ S₂ = {{0}} := Finset.ext fun V' ↦ by
          simp only [legalVertsB, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_singleton]
          exact ⟨fun ⟨h0, _⟩ ↦ by ext x; fin_cases x; simpa using h0,
            fun hV ↦ ⟨hV ▸ Finset.mem_singleton_self 0, hall V'⟩⟩
        rw [svBlockB_zero, hB, Finset.card_singleton]; rfl
  | k + 1, S₁', S₂' => by
      obtain ⟨x₁, rfl⟩ := (finTwoPowSuccEquiv k).surjective S₁'
      obtain ⟨x₂, rfl⟩ := (finTwoPowSuccEquiv k).surjective S₂'
      rw [svBlockM_succ, svBlockB_succ, Matrix.reindex_apply, Matrix.reindex_apply,
        Matrix.submatrix_apply, Matrix.submatrix_apply,
        Equiv.symm_apply_apply, Equiv.symm_apply_apply]
      rcases x₁ with S₁ | S₁ <;> rcases x₂ with S₂ | S₂
      · rcases svBlockPair_apply_eq_card k S₁ S₂ with ⟨ihM, ihB⟩
        refine ⟨?_, ?_⟩
        · rw [Matrix.fromBlocks_apply₁₁, ihM]; refine congrArg Nat.cast (Eq.symm ?_)
          have h := card_legalVertsM_succ k S₁ S₂ false false
          simp only [Bool.false_eq_true, ite_false, bottomCompat_ff] at h
          exact h.trans (card_pair_eq_self (legalVertsM k S₁ S₂)
            (fun V₀ ↦ decide (Fin.last k ∈ V₀)))
        · rw [Matrix.fromBlocks_apply₁₁, ihB]; refine congrArg Nat.cast (Eq.symm ?_)
          have h := card_legalVertsB_succ k S₁ S₂ false false
          simp only [Bool.false_eq_true, ite_false, bottomCompat_ff] at h
          have hf : (Finset.univ.filter fun p : Finset (Fin (k + 1)) × Bool ↦
              p.2 = true ∧ p.1 ∈ legalVertsM k S₁ S₂ ∧ p.2 = decide (Fin.last k ∈ p.1)) =
            (Finset.univ.filter fun p : Finset (Fin (k + 1)) × Bool ↦
              p.1 ∈ legalVertsM k S₁ S₂ ∧ (decide (Fin.last k ∈ p.1) = true ∧ p.2 = true)) := by
            ext ⟨V₀, c⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; grind
          rw [h, hf, card_pair_last_true]
      · rcases svBlockPair_apply_eq_card k S₁ S₂ with ⟨_, ihB⟩
        rcases card_legalVerts_diff k S₁ S₂ false with ⟨hM, hB⟩
        simp only [Bool.not_false, Bool.false_eq_true, ite_false, ite_true] at hM hB
        simp [Matrix.fromBlocks_apply₁₂, ihB, hM, hB]
      · rcases svBlockPair_apply_eq_card k S₁ S₂ with ⟨_, ihB⟩
        rcases card_legalVerts_diff k S₁ S₂ true with ⟨hM, hB⟩
        simp only [Bool.not_true, Bool.false_eq_true, ite_false, ite_true] at hM hB
        simp [Matrix.fromBlocks_apply₂₁, ihB, hM, hB]
      · rcases svBlockPair_apply_eq_card k S₁ S₂ with ⟨ihM, _⟩
        refine ⟨?_, ?_⟩
        · rw [Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, nsmul_eq_mul, ihM]
          have h := card_legalVertsM_succ k S₁ S₂ true true
          simp only [ite_true, bottomCompat_tt, and_true] at h
          rw [h, card_pair_both, Nat.cast_mul, Nat.cast_ofNat]
        · rw [Matrix.fromBlocks_apply₂₂, ihM]; refine congrArg Nat.cast (Eq.symm ?_)
          have h := card_legalVertsB_succ k S₁ S₂ true true
          simp only [ite_true, bottomCompat_tt, and_true] at h
          have hf : (Finset.univ.filter fun p : Finset (Fin (k + 1)) × Bool ↦
              p.2 = true ∧ p.1 ∈ legalVertsM k S₁ S₂) =
            (Finset.univ.filter fun p : Finset (Fin (k + 1)) × Bool ↦
              p.1 ∈ legalVertsM k S₁ S₂ ∧ p.2 = true) := by
            ext ⟨V₀, c⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_comm]
          rw [h, hf]; exact card_pair_eq_self (legalVertsM k S₁ S₂) (fun _ ↦ true)

/-- Combinatorial interpretation of `svBlockM k S₁ S₂`: it counts all vertical edge subsets `V'`
forming a legal follower transition from horizontal profile `horizOfMask k S₁` to
`horizOfMask k S₂`. -/
theorem svBlockM_apply_eq_card (k : ℕ) (S₁ S₂ : Fin (2 ^ k)) :
    svBlockM k S₁ S₂ =
      (#(Finset.univ.filter fun V' : Finset (Fin (k + 1)) ↦
          IsLegalFollower ⟨Finset.univ, horizOfMask k S₁⟩ ⟨V', horizOfMask k S₂⟩) : ℤ) :=
  (svBlockPair_apply_eq_card k S₁ S₂).1

/-- Combinatorial interpretation of `svBlockB k S₁ S₂`: it counts all vertical edge subsets `V'`
containing `Fin.last k` that form a legal follower transition from `horizOfMask k S₁` to
`horizOfMask k S₂`. -/
theorem svBlockB_apply_eq_card (k : ℕ) (S₁ S₂ : Fin (2 ^ k)) :
    svBlockB k S₁ S₂ =
      (#(Finset.univ.filter fun V' : Finset (Fin (k + 1)) ↦
          Fin.last k ∈ V' ∧
            IsLegalFollower ⟨Finset.univ, horizOfMask k S₁⟩ ⟨V', horizOfMask k S₂⟩) : ℤ) :=
  (svBlockPair_apply_eq_card k S₁ S₂).2

private def wordsEndingWith (k r : ℕ) (S : Fin (2 ^ k)) : Finset (Fin (r + 1) → Letter (k + 1)) :=
  (grammarWords (k + 1) (r + 1)).filter fun w ↦ (w (Fin.last r)).horiz = horizOfMask k S

private def truncWord {m r : ℕ} (w : Fin (r + 2) → Letter m) : Fin (r + 1) → Letter m :=
  fun i ↦ w ⟨i.val, by omega⟩

private def snocWord {m r : ℕ} (w₀ : Fin (r + 1) → Letter m) (L : Letter m) :
    Fin (r + 2) → Letter m := fun i ↦ if hi : i.val < r + 1 then w₀ ⟨i.val, hi⟩ else L

private lemma truncWord_snocWord {m r : ℕ} (w₀ : Fin (r + 1) → Letter m) (L : Letter m) :
    truncWord (snocWord w₀ L) = w₀ := by funext i; simp [truncWord, snocWord, i.isLt]

private lemma snocWord_last {m r : ℕ} (w₀ : Fin (r + 1) → Letter m) (L : Letter m) :
    snocWord w₀ L (Fin.last (r + 1)) = L := by simp [snocWord]

private lemma snocWord_truncWord {m r : ℕ} (w : Fin (r + 2) → Letter m) :
    snocWord (truncWord w) (w (Fin.last (r + 1))) = w := by
  funext i; by_cases hi : i.val < r + 1
  · simp [snocWord, truncWord, hi]
  · have hilast : i = Fin.last (r + 1) := Fin.ext (by simp; omega)
    subst hilast; simp [snocWord]

private lemma snocWord_mem_grammarWords_iff {m r : ℕ} (w₀ : Fin (r + 1) → Letter m) (L : Letter m) :
    snocWord w₀ L ∈ grammarWords m (r + 2) ↔
      w₀ ∈ grammarWords m (r + 1) ∧ L ∈ followers (w₀ (Fin.last r)) := by
  rw [mem_grammarWords_iff, mem_grammarWords_iff, isGrammarWord_def, isGrammarWord_def]
  constructor
  · rintro ⟨h0, hstep⟩
    refine ⟨⟨fun _ ↦ by simpa [snocWord, Nat.zero_lt_succ] using h0 (Nat.zero_lt_succ (r + 1)),
      fun j hj ↦ ?_⟩, ?_⟩
    · simpa [snocWord, j.isLt, hj] using hstep ⟨j.val, by omega⟩ (by dsimp; omega)
    · simpa [snocWord, Nat.lt_succ_self r, Nat.lt_irrefl (r + 1), Fin.last] using
        hstep ⟨r, by omega⟩ (by dsimp; omega)
  · rintro ⟨⟨h0, hstep⟩, hlast⟩
    refine ⟨fun _ ↦ by simpa [snocWord, Nat.zero_lt_succ] using h0 (Nat.zero_lt_succ r),
      fun j hj ↦ ?_⟩
    by_cases hjr : j.val + 1 < r + 1
    · have hlt1 : j.val < r + 1 := by omega
      simpa [snocWord, hlt1, hjr] using hstep ⟨j.val, hlt1⟩ hjr
    · have hjeq : j.val = r := by omega
      simpa [snocWord, hjeq, Nat.lt_succ_self r, Nat.lt_irrefl (r + 1), Fin.last] using hlast

private lemma endHoriz_mem_masks {k r : ℕ} {w : Fin (r + 1) → Letter (k + 1)}
    (hw : w ∈ grammarWords (k + 1) (r + 1)) :
    ∃! S : Fin (2 ^ k), (w (Fin.last r)).horiz = horizOfMask k S := by
  have halef := mem_alefBet_of_mem_grammarWords (Nat.le_add_left 1 k) hw (Fin.last r)
  rcases (mem_alefBet_iff (Nat.le_add_left 1 k)).mp halef with ⟨h0, hlast, _⟩
  exact ⟨maskOfHoriz k (w (Fin.last r)).horiz, (horizOfMask_maskOfHoriz k h0 hlast).symm,
    fun S hS ↦ by rw [hS, maskOfHoriz_horizOfMask]⟩

private lemma card_wordsEndingWith (k : ℕ) :
    ∀ (r : ℕ) (S : Fin (2 ^ k)),
      (#(wordsEndingWith k r S) : ℤ) = (onesVec (2 ^ k) ᵥ* (svBlockM k ^ r)) S
  | 0, S => by
      have hsing : wordsEndingWith k 0 S = {fun _ ↦ ⟨Finset.univ, horizOfMask k S⟩} := by
        ext w; simp only [wordsEndingWith, Finset.mem_filter, mem_grammarWords_iff,
          isGrammarWord_def, Finset.mem_singleton]
        refine ⟨fun ⟨⟨h0, _⟩, hhor⟩ ↦ ?_, fun h ↦ ?_⟩
        · have hw0 := mem_startingLetters_iff.mp (h0 Nat.zero_lt_one)
          funext i; have hi : i = 0 := Fin.ext (by omega)
          subst hi; exact Letter.ext hw0.1 hhor
        · subst h; exact ⟨⟨fun _ ↦ mem_startingLetters_iff.mpr
            ⟨rfl, zero_mem_horizOfMask k S, last_mem_horizOfMask k S⟩,
            fun _ hj ↦ absurd hj (by omega)⟩, rfl⟩
      rw [hsing, Finset.card_singleton, Nat.cast_one, pow_zero, Matrix.vecMul_one, onesVec_apply]
  | r + 1, S₂ => by
      rw [pow_succ, ← Matrix.vecMul_vecMul, Matrix.vecMul_apply]
      have hpart : wordsEndingWith k (r + 1) S₂ = Finset.univ.biUnion fun S₁ : Fin (2 ^ k) ↦
          (wordsEndingWith k r S₁ ×ˢ legalVertsM k S₁ S₂).image
            fun p ↦ snocWord p.1 ⟨p.2, horizOfMask k S₂⟩ := by
        ext w; simp only [wordsEndingWith, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ,
          true_and, Finset.mem_image, Finset.mem_product, legalVertsM]
        refine ⟨fun ⟨hw, hhor⟩ ↦ ?_, fun ⟨S₁, ⟨w₀, V'⟩, ⟨⟨hw₀, hS₁⟩, hfol⟩, heq⟩ ↦ ?_⟩
        · have hw_eq := snocWord_truncWord w
          have hgw := (snocWord_mem_grammarWords_iff (truncWord w) (w (Fin.last (r + 1)))).mp
            (hw_eq.symm ▸ hw)
          rcases endHoriz_mem_masks hgw.1 with ⟨S₁, hS₁, _⟩
          refine ⟨S₁, ⟨truncWord w, (w (Fin.last (r + 1))).vert⟩, ⟨⟨hgw.1, hS₁⟩, ?_⟩, ?_⟩
          · have hL : w (Fin.last (r + 1)) = ⟨(w (Fin.last (r + 1))).vert, horizOfMask k S₂⟩ :=
              Letter.ext rfl hhor
            exact (isLegalFollower_iff_of_horiz_eq hS₁).mp (mem_followers_iff.mp (hL ▸ hgw.2))
          · dsimp only
            have hL : (⟨(w (Fin.last (r + 1))).vert, horizOfMask k S₂⟩ : Letter (k + 1)) =
                w (Fin.last (r + 1)) := Letter.ext rfl hhor.symm
            rw [hL, hw_eq]
        · subst heq; exact ⟨(snocWord_mem_grammarWords_iff w₀ ⟨V', horizOfMask k S₂⟩).mpr
            ⟨hw₀, mem_followers_iff.mpr ((isLegalFollower_iff_of_horiz_eq hS₁.symm).mp hfol)⟩,
            by rw [snocWord_last]⟩
      have hdisj :
          ((Finset.univ : Finset (Fin (2 ^ k))) : Set (Fin (2 ^ k))).PairwiseDisjoint fun S₁ ↦
            (wordsEndingWith k r S₁ ×ˢ legalVertsM k S₁ S₂).image
              fun p ↦ snocWord p.1 ⟨p.2, horizOfMask k S₂⟩ := by
        intro S₁ _ S₁' _ hne; simp only [Function.onFun, Finset.disjoint_left]; intro w hw₁ hw₂
        rcases Finset.mem_image.mp hw₁ with ⟨⟨w₁, V₁⟩, hp₁, rfl⟩
        rcases Finset.mem_image.mp hw₂ with ⟨⟨w₂, V₂⟩, hp₂, heq⟩
        have hw12 : w₁ = w₂ := by simpa [truncWord_snocWord] using (congrArg truncWord heq).symm
        subst hw12
        exact hne (horizOfMask_injective k ((Finset.mem_filter.mp (Finset.mem_product.mp hp₁).1).2
          |>.symm.trans (Finset.mem_filter.mp (Finset.mem_product.mp hp₂).1).2))
      rw [hpart, Finset.card_biUnion hdisj, Nat.cast_sum, dotProduct]
      refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
      have hinj : Function.Injective
          fun p : (Fin (r + 1) → Letter (k + 1)) × Finset (Fin (k + 1)) ↦
            snocWord p.1 ⟨p.2, horizOfMask k S₂⟩ := by
        rintro ⟨w₁, V₁⟩ ⟨w₂, V₂⟩ h
        refine Prod.ext (by simpa [truncWord_snocWord] using congrArg truncWord h) ?_
        simpa [snocWord_last] using congrArg (fun w ↦ (w (Fin.last (r + 1))).vert) h
      rw [Finset.card_image_of_injective _ hinj, Finset.card_product, Nat.cast_mul,
        card_wordsEndingWith k r S₁, Matrix.col_apply, svBlockM_apply_eq_card]; rfl

private lemma card_grammarWords_succ_eq_svBlockM (k r : ℕ) :
    (#(grammarWords (k + 1) (r + 1)) : ℤ) =
      dotProduct (onesVec (2 ^ k) ᵥ* (svBlockM k ^ r)) (onesVec (2 ^ k)) := by
  have hpart : grammarWords (k + 1) (r + 1) = Finset.univ.biUnion (wordsEndingWith k r) := by
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, wordsEndingWith, Finset.mem_filter]
    exact ⟨fun hw ↦ let ⟨S, hS, _⟩ := endHoriz_mem_masks hw; ⟨S, hw, hS⟩, fun ⟨_, hw, _⟩ ↦ hw⟩
  have hdisj : ((Finset.univ : Finset (Fin (2 ^ k))) : Set (Fin (2 ^ k))).PairwiseDisjoint
      (wordsEndingWith k r) := by
    intro S₁ _ S₂ _ hne; simp only [Function.onFun, Finset.disjoint_left]
    exact fun _ hw₁ hw₂ ↦ hne (horizOfMask_injective k
      ((Finset.mem_filter.mp hw₁).2.symm.trans (Finset.mem_filter.mp hw₂).2))
  rw [hpart, Finset.card_biUnion hdisj, Nat.cast_sum, dotProduct]
  exact Finset.sum_congr rfl fun S _ ↦ by rw [card_wordsEndingWith, onesVec_apply, mul_one]

/-- Smith–Verrill grammar-word enumeration formula (`1 ≤ m`, `1 ≤ n`): the number of legal
`n`-letter grammar words of height `m` equals `1 · M_m ^ (n - 1) · 1ᵀ`. -/
theorem card_grammarWords_eq_svMatrixM {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (#(grammarWords m n) : ℤ) =
      dotProduct (onesVec (2 ^ (m - 1)) ᵥ* (svMatrixM m ^ (n - 1))) (onesVec (2 ^ (m - 1))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hn
  exact card_grammarWords_succ_eq_svBlockM k r

/-- Matrix-vector (`mulVec`) form of the Smith–Verrill grammar-word enumeration formula. -/
theorem card_grammarWords_eq_svMatrixM_mulVec {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    (#(grammarWords m n) : ℤ) =
      dotProduct (onesVec (2 ^ (m - 1))) ((svMatrixM m ^ (n - 1)) *ᵥ onesVec (2 ^ (m - 1))) := by
  rw [card_grammarWords_eq_svMatrixM hm hn, Matrix.dotProduct_mulVec]

/-! ### Part 3: Fast Block-Tree Evaluation and Exact Numerical Counts -/

private abbrev BinVec : ℕ → Type
  | 0 => ℤ
  | k + 1 => BinVec k × BinVec k

private def toVec : ∀ k : ℕ, BinVec k → (Fin (2 ^ k) → ℤ)
  | 0, x => fun _ ↦ x
  | k + 1, (u, v) => Sum.elim (toVec k u) (toVec k v) ∘ (finTwoPowSuccEquiv k).symm

private def binZero : ∀ k : ℕ, BinVec k | 0 => 0 | k + 1 => (binZero k, binZero k)
private def binOnes : ∀ k : ℕ, BinVec k | 0 => 1 | k + 1 => (binOnes k, binOnes k)

private def binAdd : ∀ k : ℕ, BinVec k → BinVec k → BinVec k
  | 0, x, y => x + y
  | k + 1, (u₁, v₁), (u₂, v₂) => (binAdd k u₁ u₂, binAdd k v₁ v₂)

private def binSmul : ∀ k : ℕ, ℤ → BinVec k → BinVec k
  | 0, c, x => c * x
  | k + 1, c, (u, v) => (binSmul k c u, binSmul k c v)

private def binSum : ∀ k : ℕ, BinVec k → ℤ
  | 0, x => x
  | k + 1, (u, v) => binSum k u + binSum k v

private def binIsZero : ∀ k : ℕ, BinVec k → Bool
  | 0, x => decide (x = 0)
  | k + 1, (u, v) => binIsZero k u && binIsZero k v

private def binMulMB : ∀ k : ℕ, BinVec k → BinVec k × BinVec k
  | 0, x => (2 * x, x)
  | k + 1, (u, v) =>
      let p₁ := binMulMB k u; let p₂ := binMulMB k v
      ((binAdd k p₁.1 p₂.2, binAdd k p₁.2 (binSmul k 2 p₂.1)),
        (binAdd k p₁.2 p₂.2, binAdd k p₁.2 p₂.1))

private lemma toVec_binZero : ∀ k : ℕ, toVec k (binZero k) = 0
  | 0 => rfl
  | k + 1 => funext fun i ↦ by
      dsimp only [binZero, toVec, Function.comp_apply]; rw [toVec_binZero k]
      cases (finTwoPowSuccEquiv k).symm i <;> rfl

private lemma toVec_binOnes : ∀ k : ℕ, toVec k (binOnes k) = onesVec (2 ^ k)
  | 0 => rfl
  | k + 1 => funext fun i ↦ by
      dsimp only [binOnes, toVec, Function.comp_apply]; rw [toVec_binOnes k]
      cases (finTwoPowSuccEquiv k).symm i <;> rfl

private lemma toVec_binAdd :
    ∀ (k : ℕ) (x y : BinVec k), toVec k (binAdd k x y) = toVec k x + toVec k y
  | 0, _, _ => rfl
  | k + 1, (u₁, v₁), (u₂, v₂) => funext fun i ↦ by
      dsimp only [binAdd, toVec, Function.comp_apply, Pi.add_apply]
      rw [toVec_binAdd k u₁ u₂, toVec_binAdd k v₁ v₂]
      cases (finTwoPowSuccEquiv k).symm i <;> rfl

private lemma toVec_binSmul :
    ∀ (k : ℕ) (c : ℤ) (x : BinVec k), toVec k (binSmul k c x) = c • toVec k x
  | 0, _, _ => rfl
  | k + 1, c, (u, v) => funext fun i ↦ by
      dsimp only [binSmul, toVec, Function.comp_apply, Pi.smul_apply]
      rw [toVec_binSmul k c u, toVec_binSmul k c v]
      cases (finTwoPowSuccEquiv k).symm i <;> rfl

private lemma binIsZero_eq_true_iff :
    ∀ (k : ℕ) (x : BinVec k), binIsZero k x = true ↔ toVec k x = 0
  | 0, x => by
      simp only [binIsZero, decide_eq_true_eq, toVec]
      exact ⟨fun h ↦ by subst h; rfl, fun h ↦ congrFun h 0⟩
  | k + 1, (u, v) => by
      simp only [binIsZero, Bool.and_eq_true, binIsZero_eq_true_iff k u, binIsZero_eq_true_iff k v]
      refine ⟨fun ⟨hu, hv⟩ ↦ funext fun i ↦ ?_, fun h ↦
        ⟨funext fun i ↦ by simpa [toVec] using congrFun h (finTwoPowSuccEquiv k (Sum.inl i)),
          funext fun i ↦ by simpa [toVec] using congrFun h (finTwoPowSuccEquiv k (Sum.inr i))⟩⟩
      dsimp only [toVec, Function.comp_apply]; rw [hu, hv]
      cases (finTwoPowSuccEquiv k).symm i <;> rfl

private lemma binSum_eq_dotProduct :
    ∀ (k : ℕ) (x : BinVec k), binSum k x = dotProduct (onesVec (2 ^ k)) (toVec k x)
  | 0, x => by simp [binSum, dotProduct, toVec]
  | k + 1, (u, v) => by
      rw [binSum, binSum_eq_dotProduct k u, binSum_eq_dotProduct k v]
      simp only [dotProduct, onesVec_apply, one_mul]
      rw [← (finTwoPowSuccEquiv k).sum_comp]; simp [toVec, Fintype.sum_sum_type]

private lemma reindex_mulVec_comp_symm {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α α ℤ) (e : α ≃ β) (w : α → ℤ) :
    (A.reindex e e) *ᵥ (w ∘ e.symm) = (A *ᵥ w) ∘ e.symm := funext fun b ↦ by
  simp only [Matrix.mulVec, dotProduct, Matrix.reindex_apply, Matrix.submatrix_apply,
    Function.comp_apply]
  exact e.symm.sum_comp fun a ↦ A (e.symm b) a * w a

private lemma toVec_binMulMB :
    ∀ (k : ℕ) (x : BinVec k),
      toVec k (binMulMB k x).1 = svBlockM k *ᵥ toVec k x ∧
        toVec k (binMulMB k x).2 = svBlockB k *ᵥ toVec k x
  | 0, x => ⟨funext fun i ↦ by fin_cases i; simp [binMulMB, toVec, Matrix.mulVec, dotProduct],
      funext fun i ↦ by fin_cases i; simp [binMulMB, toVec, Matrix.mulVec, dotProduct]⟩
  | k + 1, (u, v) => by
      rcases toVec_binMulMB k u with ⟨hMu, hBu⟩; rcases toVec_binMulMB k v with ⟨hMv, hBv⟩
      refine ⟨?_, ?_⟩
      · dsimp only [binMulMB]; rw [svBlockM_succ]; dsimp only [toVec]
        rw [reindex_mulVec_comp_symm, Matrix.fromBlocks_mulVec]; funext i
        dsimp only [Function.comp_apply]
        rw [toVec_binAdd, toVec_binAdd, toVec_binSmul, hMu, hBu, hMv, hBv, Matrix.smul_mulVec]
        simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]
        cases (finTwoPowSuccEquiv k).symm i <;> simp [two_mul]
      · dsimp only [binMulMB]; rw [svBlockB_succ]; dsimp only [toVec]
        rw [reindex_mulVec_comp_symm, Matrix.fromBlocks_mulVec]; funext i
        dsimp only [Function.comp_apply]
        rw [toVec_binAdd, toVec_binAdd, hBu, hMv, hBv]
        simp only [Sum.elim_comp_inl, Sum.elim_comp_inr]

private def binPowVec (k : ℕ) : ℕ → BinVec k
  | 0 => binOnes k
  | r + 1 => (binMulMB k (binPowVec k r)).1

private lemma toVec_binPowVec (k : ℕ) :
    ∀ r : ℕ, toVec k (binPowVec k r) = (svBlockM k ^ r) *ᵥ onesVec (2 ^ k)
  | 0 => by rw [binPowVec, toVec_binOnes, pow_zero, Matrix.one_mulVec]
  | r + 1 => by
      rw [binPowVec, (toVec_binMulMB k (binPowVec k r)).1, toVec_binPowVec k r,
        Matrix.mulVec_mulVec, ← pow_succ']

private def binEval (k r : ℕ) : ℤ := binSum k (binPowVec k r)

private lemma binEval_eq_dotProduct (k r : ℕ) :
    binEval k r = dotProduct (onesVec (2 ^ k) ᵥ* (svBlockM k ^ r)) (onesVec (2 ^ k)) := by
  rw [binEval, binSum_eq_dotProduct, toVec_binPowVec, Matrix.dotProduct_mulVec]

/-- Exact Smith–Verrill evaluation of the `3 × n` rectangular tiling counts for `1 ≤ n ≤ 11`. -/
theorem sv_three_seq :
    (List.range 11).map (fun r ↦ dotProduct (onesVec 4 ᵥ* (svMatrixM 3 ^ r)) (onesVec 4)) =
      [4, 34, 322, 3164, 31484, 314662, 3149674, 31544384, 315981452, 3165414034,
        31710994234] := by
  have heq : (fun r ↦ dotProduct (onesVec 4 ᵥ* (svMatrixM 3 ^ r)) (onesVec 4)) = binEval 2 :=
    funext fun r ↦ (binEval_eq_dotProduct 2 r).symm
  rw [heq]; decide

/-- Exact Smith–Verrill evaluation of the `6 × 6` rectangular tiling count `535236230270`. -/
theorem sv_six_six : dotProduct (onesVec 32 ᵥ* (svMatrixM 6 ^ 5)) (onesVec 32) = 535236230270 := by
  trans binEval 5 5
  · exact (binEval_eq_dotProduct 5 5).symm
  · decide

/-- Exact grammar-word sequence for `3 × n` grids (`1 ≤ n ≤ 11`). -/
theorem card_grammarWords_three_seq :
    (List.range 11).map (fun r ↦ (#(grammarWords 3 (r + 1)) : ℤ)) =
      [4, 34, 322, 3164, 31484, 314662, 3149674, 31544384, 315981452, 3165414034,
        31710994234] := by
  have heq : (fun r ↦ (#(grammarWords 3 (r + 1)) : ℤ)) =
      fun r ↦ dotProduct (onesVec 4 ᵥ* (svMatrixM 3 ^ r)) (onesVec 4) :=
    funext fun _ ↦ card_grammarWords_eq_svMatrixM (by omega) (by omega)
  rw [heq, sv_three_seq]

/-- There are `535236230270` legal `6`-letter grammar words of height `6`. -/
theorem card_grammarWords_six_six : #(grammarWords 6 6) = 535236230270 := by
  have h := card_grammarWords_eq_svMatrixM (m := 6) (n := 6) (by omega) (by omega)
  change (#(grammarWords 6 6) : ℤ) = dotProduct (onesVec 32 ᵥ* (svMatrixM 6 ^ 5)) (onesVec 32) at h
  rw [sv_six_six] at h; exact_mod_cast h

/-! ### Part 4: Generating Series Resolvent and Explicit Rational Functions `F_2, F_3, F_4, F_5` -/

/-- Integer Smith–Verrill formal power series `F_m(X) ∈ ℤ⟦X⟧` with constant term `1` and `n`-th
coefficient `1 · M_m ^ (n - 1) · 1ᵀ` for `n ≥ 1`. -/
def svSeriesZ (m : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦
    if n = 0 then 1
    else dotProduct (onesVec (2 ^ (m - 1)) ᵥ* (svMatrixM m ^ (n - 1))) (onesVec (2 ^ (m - 1)))

/-- Unfolding lemma for `svSeriesZ`. -/
theorem svSeriesZ_def (m : ℕ) : svSeriesZ m = PowerSeries.mk fun n ↦
    if n = 0 then 1
    else dotProduct (onesVec (2 ^ (m - 1)) ᵥ* (svMatrixM m ^ (n - 1)))
      (onesVec (2 ^ (m - 1))) := by rfl

@[simp] theorem coeff_svSeriesZ_zero (m : ℕ) : PowerSeries.coeff 0 (svSeriesZ m) = 1 := by
  simp [svSeriesZ]

@[simp] theorem coeff_svSeriesZ_succ (m n : ℕ) :
    PowerSeries.coeff (n + 1) (svSeriesZ m) =
      dotProduct (onesVec (2 ^ (m - 1)) ᵥ* (svMatrixM m ^ n)) (onesVec (2 ^ (m - 1))) := by
  simp [svSeriesZ]

/-- Rational Smith–Verrill formal power series `F_m(X) ∈ ℚ⟦X⟧`. -/
noncomputable def svSeries (m : ℕ) : PowerSeries ℚ := (svSeriesZ m).map (Int.castRingHom ℚ)

/-- Unfolding lemma for `svSeries`. -/
theorem svSeries_def (m : ℕ) : svSeries m = (svSeriesZ m).map (Int.castRingHom ℚ) := by rfl

@[simp] theorem coeff_svSeries_zero (m : ℕ) : PowerSeries.coeff 0 (svSeries m) = 1 := by
  simp [svSeries]

@[simp] theorem coeff_svSeries_succ (m n : ℕ) :
    PowerSeries.coeff (n + 1) (svSeries m) =
      ((dotProduct (onesVec (2 ^ (m - 1)) ᵥ* (svMatrixM m ^ n))
        (onesVec (2 ^ (m - 1))) : ℤ) : ℚ) := by simp [svSeries]

/-- For `1 ≤ m`, `svSeriesZ m` is the ordinary generating series of `#(grammarWords m n)`. -/
theorem svSeriesZ_eq_mk_card_grammarWords {m : ℕ} (hm : 1 ≤ m) :
    svSeriesZ m = PowerSeries.mk fun n ↦ (#(grammarWords m n) : ℤ) := by
  ext n; cases n with
  | zero => simp
  | succ r =>
      rw [coeff_svSeriesZ_succ, PowerSeries.coeff_mk,
        card_grammarWords_eq_svMatrixM hm (Nat.succ_pos r)]; rfl

/-- Matrix resolvent formula for `svSeriesZ m` over `ℤ⟦X⟧`:
`F_m(X) = 1 + X · 1 · (I - X M_m)⁻¹ · 1ᵀ`. -/
theorem svSeriesZ_eq_one_add_resolvent (m : ℕ) :
    svSeriesZ m = 1 + PowerSeries.X *
      dotProduct ((PowerSeries.C ∘ onesVec (2 ^ (m - 1))) ᵥ*
        ((1 - (PowerSeries.X : PowerSeries ℤ) • (svMatrixM m).map PowerSeries.C)⁻¹))
        (PowerSeries.C ∘ onesVec (2 ^ (m - 1))) := by
  rw [inv_one_sub_X_smul_map_C]; ext n; cases n with
  | zero => simp
  | succ r =>
      rw [coeff_svSeriesZ_succ, map_add, PowerSeries.coeff_one,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero r), zero_add,
        PowerSeries.coeff_succ_X_mul]
      simp only [dotProduct, Matrix.vecMul, Function.comp_apply, onesVec_apply, map_one, one_mul,
        mul_one, map_sum, coeff_matrixGeomSeries]

/-- Matrix resolvent formula for `svSeries m` over `ℚ⟦X⟧`:
`F_m(X) = 1 + X · 1 · (I - X M_m)⁻¹ · 1ᵀ`. -/
theorem svSeries_eq_one_add_resolvent (m : ℕ) :
    svSeries m = 1 + PowerSeries.X *
      dotProduct ((fun i ↦ PowerSeries.C ((onesVec (2 ^ (m - 1)) i : ℚ))) ᵥ*
        ((1 - (PowerSeries.X : PowerSeries ℚ) •
          ((svMatrixM m).map (Int.castRingHom ℚ)).map PowerSeries.C)⁻¹))
        (fun i ↦ PowerSeries.C ((onesVec (2 ^ (m - 1)) i : ℚ))) := by
  rw [inv_one_sub_X_smul_map_C]; ext n; cases n with
  | zero => simp
  | succ r =>
      rw [coeff_svSeries_succ, map_add, PowerSeries.coeff_one,
        ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero r), zero_add,
        PowerSeries.coeff_succ_X_mul]
      have hpow : ((svMatrixM m).map (Int.castRingHom ℚ)) ^ r =
          (svMatrixM m ^ r).map (Int.castRingHom ℚ) :=
        ((Int.castRingHom ℚ).mapMatrix.map_pow (svMatrixM m) r).symm
      simp only [dotProduct, Matrix.vecMul, onesVec_apply, Int.cast_one, map_one, one_mul, mul_one,
        map_sum, coeff_matrixGeomSeries, hpow, Matrix.map_apply, eq_intCast, Int.cast_sum]

/-- For `1 ≤ m`, the rational generating series of `#(grammarWords m n)` equals
`1 + X · 1 · (I - X M_m)⁻¹ · 1ᵀ`. -/
theorem grammarSeries_eq_one_add_resolvent {m : ℕ} (hm : 1 ≤ m) :
    (PowerSeries.mk fun n ↦ (#(grammarWords m n) : ℚ)) = 1 + PowerSeries.X *
      dotProduct ((fun i ↦ PowerSeries.C ((onesVec (2 ^ (m - 1)) i : ℚ))) ᵥ*
        ((1 - (PowerSeries.X : PowerSeries ℚ) •
          ((svMatrixM m).map (Int.castRingHom ℚ)).map PowerSeries.C)⁻¹))
        (fun i ↦ PowerSeries.C ((onesVec (2 ^ (m - 1)) i : ℚ))) := by
  rw [← svSeries_eq_one_add_resolvent, svSeries_def, svSeriesZ_eq_mk_card_grammarWords hm]
  ext n; simp

private noncomputable def polyOfList : List ℤ → Polynomial ℤ
  | [] => 0
  | c :: cs => Polynomial.C c + Polynomial.X * polyOfList cs

private def convAt : List ℤ → (ℕ → ℤ) → ℕ → ℤ
  | [], _, _ => 0
  | c :: _, seq, 0 => c * seq 0
  | c :: cs, seq, n + 1 => c * seq (n + 1) + convAt cs seq n

private lemma getD_eq_zero_of_le : ∀ (bs : List ℤ) (n : ℕ), bs.length ≤ n → bs.getD n 0 = 0
  | [], _, _ => rfl
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: bs, n + 1, h => getD_eq_zero_of_le bs n (by simpa using h)

private lemma coeff_polyOfList :
    ∀ (cs : List ℤ) (n : ℕ), PowerSeries.coeff n (polyOfList cs : PowerSeries ℤ) = cs.getD n 0
  | [], _ => by simp [polyOfList]
  | _ :: _, 0 => by simp [polyOfList]
  | c :: cs, n + 1 => by
      simp only [polyOfList, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C,
        Polynomial.coe_X, map_add, PowerSeries.coeff_succ_X_mul]
      have hC : PowerSeries.coeff (n + 1) (PowerSeries.C c : PowerSeries ℤ) = 0 := by
        rw [PowerSeries.coeff_C]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero n)
      rw [hC, zero_add, coeff_polyOfList cs n]; rfl

private lemma coeff_polyOfList_mul (g : PowerSeries ℤ) :
    ∀ (cs : List ℤ) (n : ℕ), PowerSeries.coeff n ((polyOfList cs : PowerSeries ℤ) * g) =
      convAt cs (fun r ↦ PowerSeries.coeff r g) n
  | [], _ => by simp [polyOfList, convAt]
  | c :: cs, 0 => by
      simp only [polyOfList, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C,
        Polynomial.coe_X, add_mul, mul_assoc, map_add, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_X,
        zero_mul, add_zero, convAt]
  | c :: cs, n + 1 => by
      simp only [polyOfList, Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C,
        Polynomial.coe_X, add_mul, mul_assoc, map_add, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, coeff_polyOfList_mul g cs n, convAt]

private def binCoeff (k : ℕ) : ℕ → ℤ | 0 => 1 | r + 1 => binEval k r

private lemma coeff_svSeriesZ_eq_binCoeff (k : ℕ) :
    (fun r ↦ PowerSeries.coeff r (svSeriesZ (k + 1))) = binCoeff k := by
  funext r; cases r with
  | zero => simp [binCoeff]
  | succ n => rw [coeff_svSeriesZ_succ, binCoeff, binEval_eq_dotProduct]; rfl

private def binKrylov (k : ℕ) : List ℤ → BinVec k × BinVec k
  | [] => (binZero k, binOnes k)
  | c :: cs =>
      let p := binKrylov k cs
      (binAdd k (binSmul k c p.2) p.1, (binMulMB k p.2).1)

private lemma toVec_binKrylov_snd (k : ℕ) :
    ∀ cs : List ℤ, toVec k (binKrylov k cs).2 = (svBlockM k ^ cs.length) *ᵥ onesVec (2 ^ k)
  | [] => by simp [binKrylov, toVec_binOnes]
  | _ :: cs => by
      simp only [binKrylov, List.length_cons]
      rw [(toVec_binMulMB k (binKrylov k cs).2).1, toVec_binKrylov_snd k cs,
        Matrix.mulVec_mulVec, ← pow_succ']

private lemma convAt_binCoeff_tail (k : ℕ) :
    ∀ (cs : List ℤ) (r : ℕ), convAt cs (binCoeff k) (cs.length + r) =
      dotProduct (onesVec (2 ^ k) ᵥ* (svBlockM k ^ r)) (toVec k (binKrylov k cs).1)
  | [], _ => by simp [convAt, binKrylov, toVec_binZero]
  | c :: cs, r => by
      have hlen : (c :: cs).length + r = cs.length + r + 1 := by simp [Nat.add_right_comm]
      rw [hlen, convAt, convAt_binCoeff_tail k cs r, binCoeff, binEval_eq_dotProduct]
      simp only [binKrylov]
      rw [toVec_binAdd, dotProduct_add, toVec_binSmul, dotProduct_smul, smul_eq_mul,
        toVec_binKrylov_snd, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← pow_add,
        Nat.add_comm r cs.length]

private def binCheckRational (k : ℕ) (cs bs : List ℤ) : Bool :=
  decide (bs.length ≤ cs.length) && binIsZero k (binKrylov k cs).1 &&
    (List.range cs.length).all fun n ↦ decide (convAt cs (binCoeff k) n = bs.getD n 0)

private lemma polyOfList_mul_svSeriesZ_eq {k : ℕ} {cs bs : List ℤ}
    (hcheck : binCheckRational k cs bs = true) :
    (polyOfList cs : PowerSeries ℤ) * svSeriesZ (k + 1) = (polyOfList bs : PowerSeries ℤ) := by
  simp only [binCheckRational, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hcheck
  rcases hcheck with ⟨⟨hlen, hzero_bool⟩, hinit⟩
  have hzero := (binIsZero_eq_true_iff k _).mp hzero_bool
  ext n; rw [coeff_polyOfList_mul, coeff_svSeriesZ_eq_binCoeff, coeff_polyOfList]
  by_cases hn : n < cs.length
  · exact hinit n hn
  · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hn)
    rw [convAt_binCoeff_tail, hzero, dotProduct_zero,
      getD_eq_zero_of_le bs _ (le_trans hlen (Nat.le_add_right _ _))]

private lemma ratSeries_mul_eq_of_krylov {k : ℕ} {cs bs : List ℤ} {P Q : Polynomial ℚ}
    (hcheck : binCheckRational k cs bs = true)
    (hP : Polynomial.map (Int.castRingHom ℚ) (polyOfList cs) = P)
    (hQ : Polynomial.map (Int.castRingHom ℚ) (polyOfList bs) = Q) :
    (P : PowerSeries ℚ) * svSeries (k + 1) = (Q : PowerSeries ℚ) := by
  have hZ := congrArg (PowerSeries.map (Int.castRingHom ℚ)) (polyOfList_mul_svSeriesZ_eq hcheck)
  rw [map_mul, ← Polynomial.polynomial_map_coe, ← Polynomial.polynomial_map_coe, hP, hQ] at hZ
  exact hZ

/-- Numerator polynomial `3 X ^ 2 - 4 X + 1` of `F_2(X)`. -/
noncomputable def numPoly2 : Polynomial ℚ := 3 * Polynomial.X ^ 2 - 4 * Polynomial.X + 1

/-- Unfolding lemma for `numPoly2`. -/
theorem numPoly2_def : numPoly2 = 3 * Polynomial.X ^ 2 - 4 * Polynomial.X + 1 := by rfl

/-- Denominator polynomial `7 X ^ 2 - 6 X + 1` of `F_2(X)`. -/
noncomputable def denPoly2 : Polynomial ℚ := 7 * Polynomial.X ^ 2 - 6 * Polynomial.X + 1

/-- Unfolding lemma for `denPoly2`. -/
theorem denPoly2_def : denPoly2 = 7 * Polynomial.X ^ 2 - 6 * Polynomial.X + 1 := by rfl

/-- Numerator polynomial `19 X ^ 3 - 29 X ^ 2 + 11 X - 1` of `F_3(X)`. -/
noncomputable def numPoly3 : Polynomial ℚ :=
  19 * Polynomial.X ^ 3 - 29 * Polynomial.X ^ 2 + 11 * Polynomial.X - 1

/-- Unfolding lemma for `numPoly3`. -/
theorem numPoly3_def :
    numPoly3 = 19 * Polynomial.X ^ 3 - 29 * Polynomial.X ^ 2 + 11 * Polynomial.X - 1 := by rfl

/-- Denominator polynomial `51 X ^ 3 - 55 X ^ 2 + 15 X - 1` of `F_3(X)`. -/
noncomputable def denPoly3 : Polynomial ℚ :=
  51 * Polynomial.X ^ 3 - 55 * Polynomial.X ^ 2 + 15 * Polynomial.X - 1

/-- Unfolding lemma for `denPoly3`. -/
theorem denPoly3_def :
    denPoly3 = 51 * Polynomial.X ^ 3 - 55 * Polynomial.X ^ 2 + 15 * Polynomial.X - 1 := by rfl

/-- Numerator polynomial `3832 X ^ 6 - 8492 X ^ 5 + 6722 X ^ 4 - 2468 X ^ 3 + 441 X ^ 2 - 36 X + 1`
of `F_4(X)`. -/
noncomputable def numPoly4 : Polynomial ℚ :=
  3832 * Polynomial.X ^ 6 - 8492 * Polynomial.X ^ 5 + 6722 * Polynomial.X ^ 4 -
    2468 * Polynomial.X ^ 3 + 441 * Polynomial.X ^ 2 - 36 * Polynomial.X + 1

/-- Unfolding lemma for `numPoly4`. -/
theorem numPoly4_def : numPoly4 =
    3832 * Polynomial.X ^ 6 - 8492 * Polynomial.X ^ 5 + 6722 * Polynomial.X ^ 4 -
      2468 * Polynomial.X ^ 3 + 441 * Polynomial.X ^ 2 - 36 * Polynomial.X + 1 := by rfl

/-- Denominator polynomial
`11680 X ^ 6 - 20980 X ^ 5 + 13840 X ^ 4 - 4280 X ^ 3 + 645 X ^ 2 - 44 X + 1` of `F_4(X)`. -/
noncomputable def denPoly4 : Polynomial ℚ :=
  11680 * Polynomial.X ^ 6 - 20980 * Polynomial.X ^ 5 + 13840 * Polynomial.X ^ 4 -
    4280 * Polynomial.X ^ 3 + 645 * Polynomial.X ^ 2 - 44 * Polynomial.X + 1

/-- Unfolding lemma for `denPoly4`. -/
theorem denPoly4_def : denPoly4 =
    11680 * Polynomial.X ^ 6 - 20980 * Polynomial.X ^ 5 + 13840 * Polynomial.X ^ 4 -
      4280 * Polynomial.X ^ 3 + 645 * Polynomial.X ^ 2 - 44 * Polynomial.X + 1 := by rfl

/-- Numerator polynomial `N_5(X)` of degree `10` for `F_5(X)`. -/
noncomputable def numPoly5 : Polynomial ℚ :=
  39672144 * Polynomial.X ^ 10 - 110891556 * Polynomial.X ^ 9 +
    124284414 * Polynomial.X ^ 8 - 74544838 * Polynomial.X ^ 7 +
    26669637 * Polynomial.X ^ 6 - 5961522 * Polynomial.X ^ 5 +
    841659 * Polynomial.X ^ 4 - 73608 * Polynomial.X ^ 3 +
    3769 * Polynomial.X ^ 2 - 100 * Polynomial.X + 1

/-- Unfolding lemma for `numPoly5`. -/
theorem numPoly5_def : numPoly5 =
    39672144 * Polynomial.X ^ 10 - 110891556 * Polynomial.X ^ 9 +
      124284414 * Polynomial.X ^ 8 - 74544838 * Polynomial.X ^ 7 +
      26669637 * Polynomial.X ^ 6 - 5961522 * Polynomial.X ^ 5 +
      841659 * Polynomial.X ^ 4 - 73608 * Polynomial.X ^ 3 +
      3769 * Polynomial.X ^ 2 - 100 * Polynomial.X + 1 := by rfl

/-- Denominator polynomial `D_5(X)` of degree `10` for `F_5(X)`. -/
noncomputable def denPoly5 : Polynomial ℚ :=
  135762480 * Polynomial.X ^ 10 - 326041524 * Polynomial.X ^ 9 +
    320708934 * Polynomial.X ^ 8 - 170972730 * Polynomial.X ^ 7 +
    54776249 * Polynomial.X ^ 6 - 11002298 * Polynomial.X ^ 5 +
    1395665 * Polynomial.X ^ 4 - 109292 * Polynomial.X ^ 3 +
    4975 * Polynomial.X ^ 2 - 116 * Polynomial.X + 1

/-- Unfolding lemma for `denPoly5`. -/
theorem denPoly5_def : denPoly5 =
    135762480 * Polynomial.X ^ 10 - 326041524 * Polynomial.X ^ 9 +
      320708934 * Polynomial.X ^ 8 - 170972730 * Polynomial.X ^ 7 +
      54776249 * Polynomial.X ^ 6 - 11002298 * Polynomial.X ^ 5 +
      1395665 * Polynomial.X ^ 4 - 109292 * Polynomial.X ^ 3 +
      4975 * Polynomial.X ^ 2 - 116 * Polynomial.X + 1 := by rfl

private lemma isUnit_of_constantCoeff {P : Polynomial ℚ}
    (h : PowerSeries.constantCoeff (P : PowerSeries ℚ) ≠ 0) : IsUnit (P : PowerSeries ℚ) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (IsUnit.mk0 _ h)

private lemma svSeries_eq_of_mul {m : ℕ} {P Q : Polynomial ℚ}
    (h0 : PowerSeries.constantCoeff (P : PowerSeries ℚ) ≠ 0)
    (hmul : (P : PowerSeries ℚ) * svSeries m = (Q : PowerSeries ℚ)) :
    svSeries m = (Q : PowerSeries ℚ) * (P : PowerSeries ℚ)⁻¹ :=
  (PowerSeries.eq_mul_inv_iff_mul_eq h0).mpr (by rw [mul_comm]; exact hmul)

/-- `denPoly2` is a unit in `ℚ⟦X⟧`. -/
theorem isUnit_denPoly2 : IsUnit (denPoly2 : PowerSeries ℚ) :=
  isUnit_of_constantCoeff (by simp [denPoly2])

/-- Polynomial-series identity `(7 X ^ 2 - 6 X + 1) · F_2(X) = 3 X ^ 2 - 4 X + 1`. -/
theorem denPoly2_mul_svSeries :
    (denPoly2 : PowerSeries ℚ) * svSeries 2 = (numPoly2 : PowerSeries ℚ) :=
  ratSeries_mul_eq_of_krylov (cs := [1, -6, 7]) (bs := [1, -4, 3]) (by decide)
    (by simp [polyOfList, denPoly2]; ring) (by simp [polyOfList, numPoly2]; ring)

/-- Explicit rational generating function `F_2(X) = (3 X ^ 2 - 4 X + 1) / (7 X ^ 2 - 6 X + 1)`. -/
theorem svSeries_two_eq :
    svSeries 2 = (numPoly2 : PowerSeries ℚ) * (denPoly2 : PowerSeries ℚ)⁻¹ :=
  svSeries_eq_of_mul (by simp [denPoly2]) denPoly2_mul_svSeries

/-- `denPoly3` is a unit in `ℚ⟦X⟧`. -/
theorem isUnit_denPoly3 : IsUnit (denPoly3 : PowerSeries ℚ) :=
  isUnit_of_constantCoeff (by simp [denPoly3])

/-- Polynomial-series identity
`(51 X ^ 3 - 55 X ^ 2 + 15 X - 1) · F_3(X) = 19 X ^ 3 - 29 X ^ 2 + 11 X - 1`. -/
theorem denPoly3_mul_svSeries :
    (denPoly3 : PowerSeries ℚ) * svSeries 3 = (numPoly3 : PowerSeries ℚ) :=
  ratSeries_mul_eq_of_krylov (cs := [-1, 15, -55, 51]) (bs := [-1, 11, -29, 19]) (by decide)
    (by simp [polyOfList, denPoly3]; ring) (by simp [polyOfList, numPoly3]; ring)

/-- Explicit rational generating function
`F_3(X) = (19 X ^ 3 - 29 X ^ 2 + 11 X - 1) / (51 X ^ 3 - 55 X ^ 2 + 15 X - 1)`. -/
theorem svSeries_three_eq :
    svSeries 3 = (numPoly3 : PowerSeries ℚ) * (denPoly3 : PowerSeries ℚ)⁻¹ :=
  svSeries_eq_of_mul (by simp [denPoly3]) denPoly3_mul_svSeries

/-- `denPoly4` is a unit in `ℚ⟦X⟧`. -/
theorem isUnit_denPoly4 : IsUnit (denPoly4 : PowerSeries ℚ) :=
  isUnit_of_constantCoeff (by simp [denPoly4])

/-- Polynomial-series identity `denPoly4 · F_4(X) = numPoly4`. -/
theorem denPoly4_mul_svSeries :
    (denPoly4 : PowerSeries ℚ) * svSeries 4 = (numPoly4 : PowerSeries ℚ) :=
  ratSeries_mul_eq_of_krylov
    (cs := [1, -44, 645, -4280, 13840, -20980, 11680])
    (bs := [1, -36, 441, -2468, 6722, -8492, 3832]) (by decide)
    (by simp [polyOfList, denPoly4]; ring) (by simp [polyOfList, numPoly4]; ring)

/-- Explicit rational generating function `F_4(X) = numPoly4 / denPoly4`. -/
theorem svSeries_four_eq :
    svSeries 4 = (numPoly4 : PowerSeries ℚ) * (denPoly4 : PowerSeries ℚ)⁻¹ :=
  svSeries_eq_of_mul (by simp [denPoly4]) denPoly4_mul_svSeries

/-- `denPoly5` is a unit in `ℚ⟦X⟧`. -/
theorem isUnit_denPoly5 : IsUnit (denPoly5 : PowerSeries ℚ) :=
  isUnit_of_constantCoeff (by simp [denPoly5])

/-- Polynomial-series identity `D_5(X) · F_5(X) = N_5(X)`. -/
theorem denPoly5_mul_svSeries :
    (denPoly5 : PowerSeries ℚ) * svSeries 5 = (numPoly5 : PowerSeries ℚ) :=
  ratSeries_mul_eq_of_krylov
    (cs := [1, -116, 4975, -109292, 1395665, -11002298, 54776249, -170972730, 320708934,
      -326041524, 135762480])
    (bs := [1, -100, 3769, -73608, 841659, -5961522, 26669637, -74544838, 124284414,
      -110891556, 39672144]) (by decide)
    (by simp [polyOfList, denPoly5]; ring) (by simp [polyOfList, numPoly5]; ring)

/-- Explicit rational generating function `F_5(X) = N_5(X) / D_5(X)`. -/
theorem svSeries_five_eq :
    svSeries 5 = (numPoly5 : PowerSeries ℚ) * (denPoly5 : PowerSeries ℚ)⁻¹ :=
  svSeries_eq_of_mul (by simp [denPoly5]) denPoly5_mul_svSeries

end Papers.arxiv_2606_05439
