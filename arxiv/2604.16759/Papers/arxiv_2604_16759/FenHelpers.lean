module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Liang, Muxi Li, "A Weak Solution of
   Inverse Treblecross", arXiv:2604.16759, https://arxiv.org/abs/2604.16759. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import «Papers».arxiv_2604_16759.SingleAndExtraReductions

import Mathlib.Tactic.IntervalCases

/-!
# FEN Board Transition Helpers and Modular Reduction Shortcuts

This module provides reusable `Step` characterizations and Conway-equivalence shortcuts on the
FEN board constructors `emptyBoard`, `singleX`, and `betweenX`, used in Section 4
(`mainthm.tex`) and Section 5 (`openprob_new.tex`) of *A Weak Solution of Inverse Treblecross*
(`arXiv:2604.16759v2`).

## Main declarations

- FEN list identities: `emptyBoard_succ`, `emptyBoard_cons`, `emptyBoard_one`, `emptyBoard_two`,
  `singleX_zero_left`, `singleX_zero_right`, `betweenX_zero_left`, `betweenX_zero_right`,
  `betweenX_ends_zero`.
- `Papers.«arxiv-2604.16759».step_reverse`: reflection invariance of single moves `Step`.
- `Papers.«arxiv-2604.16759».step_emptyBoard`, `Papers.«arxiv-2604.16759».step_emptyBoard_iff`:
  move characterization on `[a]`.
- `Papers.«arxiv-2604.16759».step_singleX_left`, `Papers.«arxiv-2604.16759».step_singleX_right`,
  `Papers.«arxiv-2604.16759».step_singleX_iff`: move characterization on `[a X b]`.
- `Papers.«arxiv-2604.16759».step_betweenX_left`,
  `Papers.«arxiv-2604.16759».step_betweenX_middle`,
  `Papers.«arxiv-2604.16759».step_betweenX_right`,
  `Papers.«arxiv-2604.16759».step_betweenX_ends_iff`: move constructors and `[X m X]` moves.
- `Papers.«arxiv-2604.16759».equiv_XX_emptyBoard`,
  `Papers.«arxiv-2604.16759».equiv_append_XX_append`,
  `Papers.«arxiv-2604.16759».equiv_XX_emptyBoard_X`,
  `Papers.«arxiv-2604.16759».equiv_X_emptyBoard_XX`,
  `Papers.«arxiv-2604.16759».equiv_singleX_XX_mid`,
  `Papers.«arxiv-2604.16759».equiv_mid_XX_singleX`,
  `Papers.«arxiv-2604.16759».equiv_X_mid_XX_X`: FEN specialization shortcuts of Lemmas 3.1/3.3.

## Source correspondence

- `note.tex` (Section 2), `reduce.tex` (Section 3), and `mainthm.tex` (Section 4).
-/

public section

namespace Papers.arxiv_2604_16759

open SetTheory

/-! ### 1. FEN List Identities and `HasThreeInARow` Helpers -/

theorem emptyBoard_succ (n : ℕ) : emptyBoard (n + 1) = emptyBoard n ++ [false] :=
  List.replicate_succ'

theorem emptyBoard_cons (n : ℕ) : emptyBoard (n + 1) = false :: emptyBoard n :=
  List.replicate_succ

theorem emptyBoard_pred_succ {n : ℕ} (hn : 1 ≤ n) :
    emptyBoard n = emptyBoard (n - 1) ++ [false] := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simpa using emptyBoard_succ k

theorem emptyBoard_pred_cons {n : ℕ} (hn : 1 ≤ n) :
    emptyBoard n = false :: emptyBoard (n - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hn)
  simpa using emptyBoard_cons k

theorem emptyBoard_one : emptyBoard 1 = [false] := rfl

theorem emptyBoard_two : emptyBoard 2 = [false, false] := rfl

theorem singleX_zero_left (b : ℕ) : singleX 0 b = [true] ++ emptyBoard b := rfl

theorem singleX_zero_right (a : ℕ) : singleX a 0 = emptyBoard a ++ [true] := by
  simp [singleX]

theorem betweenX_zero_left (m b : ℕ) :
    betweenX 0 m b = [true] ++ emptyBoard m ++ [true] ++ emptyBoard b := rfl

theorem betweenX_zero_right (a m : ℕ) :
    betweenX a m 0 = emptyBoard a ++ [true] ++ emptyBoard m ++ [true] := by
  simp [betweenX]

theorem betweenX_ends_zero (m : ℕ) : betweenX 0 m 0 = [true] ++ emptyBoard m ++ [true] := by
  simp [betweenX]

theorem hasThreeInARow_false_cons (b : Board) :
    HasThreeInARow (false :: b) ↔ HasThreeInARow b := by
  rw [hasThreeInARow_iff, hasThreeInARow_iff]
  constructor
  · rintro ⟨i, hi, h0, h1, h2⟩
    rcases i with _ | i'
    · simp at h0
    · exact ⟨i', by simp only [List.length_cons] at hi; omega, h0, h1, h2⟩
  · rintro ⟨i, hi, h0, h1, h2⟩
    exact ⟨i + 1, by simp only [List.length_cons]; omega, h0, h1, h2⟩

theorem hasThreeInARow_append_false (w : Board) :
    HasThreeInARow (w ++ [false]) ↔ HasThreeInARow w := by
  have h1 := hasThreeInARow_reverse (w ++ [false])
  have h2 := hasThreeInARow_reverse w
  rw [show (w ++ [false]).reverse = false :: w.reverse by simp,
    hasThreeInARow_false_cons] at h1
  exact h1.symm.trans h2

theorem hasThreeInARow_append_X1X (w : Board) :
    HasThreeInARow (w ++ [true, false, true]) ↔ HasThreeInARow (w ++ [true]) := by
  have h1 := hasThreeInARow_reverse (w ++ [true, false, true])
  have h2 := hasThreeInARow_reverse (w ++ [true])
  rw [show (w ++ [true, false, true]).reverse = [true, false, true] ++ w.reverse by simp,
    hasThreeInARow_X1X_append] at h1
  rw [show (w ++ [true]).reverse = [true] ++ w.reverse by simp] at h2
  exact h1.symm.trans h2

theorem hasThreeInARow_append_X2X (w : Board) :
    HasThreeInARow (w ++ [true, false, false, true]) ↔
      HasThreeInARow (w ++ [true, false, false]) := by
  have h1 := hasThreeInARow_reverse (w ++ [true, false, false, true])
  have h2 := hasThreeInARow_reverse (w ++ [true, false, false])
  rw [show (w ++ [true, false, false, true]).reverse =
      [true, false, false, true] ++ w.reverse by simp,
    hasThreeInARow_X2X_append] at h1
  rw [show (w ++ [true, false, false]).reverse = [false, false, true] ++ w.reverse by simp] at h2
  exact h1.symm.trans h2

/-! ### 2. Single-Move `Step` Reflection and FEN Characterizations -/

private theorem reverse_set_eq (w : Board) {i : ℕ} (hi : i < w.length) (b : Bool) :
    w.reverse.set (w.length - 1 - i) b = (w.set i b).reverse := by
  apply List.ext_getElem
  · simp
  · intro k hk1 hk2
    have hlen : k < w.length := by simpa using hk1
    simp only [List.getElem_reverse, List.getElem_set, List.length_set]
    split_ifs with h1 h2 h2
    · rfl
    · omega
    · omega
    · rfl

/-- Single moves commute with spatial reflection `List.reverse`. -/
theorem step_reverse {w v : Board} (h : Step w v) : Step w.reverse v.reverse := by
  rw [step_iff] at h ⊢
  rcases h with ⟨m, rfl⟩
  have hset := reverse_set_eq w m.1.2 true
  refine ⟨mkLegalMove (w.length - 1 - m.1.1) (by simp; omega)
    (by
      rw [List.getElem_reverse]
      have hid : w.length - 1 - (w.length - 1 - m.1.1) = m.1.1 := by omega
      have h0 : w[m.1.1] = false := m.2.1
      simpa [hid] using h0)
    (by
      rw [hset, hasThreeInARow_reverse]
      exact m.2.2), hset⟩

/-- Setting position `i` of `emptyBoard a` to `true` yields `singleX i (a - 1 - i)`. -/
theorem set_emptyBoard {a i : ℕ} (hi : i < a) :
    (emptyBoard a).set i true = singleX i (a - 1 - i) := by
  have ha : emptyBoard a = emptyBoard i ++ ([false] ++ emptyBoard (a - 1 - i)) := by
    rw [← emptyBoard_one, ← emptyBoard_add, ← emptyBoard_add]
    exact congrArg emptyBoard (by omega)
  rw [ha, List.set_append_right _ _ (by simp), emptyBoard_length, Nat.sub_self]
  simp [singleX, List.append_assoc]

/-- Playing at index `a₁` on `emptyBoard a` when `a₁ + a₂ + 1 = a`
transitions to `singleX a₁ a₂`. -/
theorem step_emptyBoard {a₁ a₂ a : ℕ} (h : a₁ + a₂ + 1 = a) :
    Step (emptyBoard a) (singleX a₁ a₂) := by
  have hset : (emptyBoard a).set a₁ true = singleX a₁ a₂ := by
    rw [set_emptyBoard (by omega), show a - 1 - a₁ = a₂ by omega]
  rw [step_iff]
  refine ⟨mkLegalMove a₁ (by simp; omega)
    (by simp [emptyBoard, List.getElem_replicate])
    (by rw [hset]; exact isValidBoard_singleX a₁ a₂), hset⟩

/-- Every legal move from `emptyBoard a` goes to `singleX a₁ a₂` with `a₁ + a₂ + 1 = a`. -/
theorem step_emptyBoard_iff (a : ℕ) (v : Board) :
    Step (emptyBoard a) v ↔ ∃ a₁ a₂ : ℕ, a₁ + a₂ + 1 = a ∧ v = singleX a₁ a₂ := by
  rw [step_iff]
  constructor
  · rintro ⟨m, rfl⟩
    have hm : m.1.1 < a := by simpa using m.1.2
    refine ⟨m.1.1, a - 1 - m.1.1, by omega, set_emptyBoard hm⟩
  · rintro ⟨a₁, a₂, h, rfl⟩
    exact (step_iff _ _).mp (step_emptyBoard h)

/-- Playing in the left empty block of `singleX a b` gives `betweenX a₁ a₂ b`. -/
theorem step_singleX_left {a₁ a₂ a b : ℕ} (h : a₁ + a₂ + 1 = a) :
    Step (singleX a b) (betweenX a₁ a₂ b) := by
  have hset : (singleX a b).set a₁ true = betweenX a₁ a₂ b := by
    simp only [singleX, List.append_assoc, List.set_append,
      show a₁ < (emptyBoard a).length by simp; omega, ↓reduceIte]
    rw [set_emptyBoard (by omega), show a - 1 - a₁ = a₂ by omega]
    simp [betweenX, singleX, List.append_assoc]
  rw [step_iff]
  refine ⟨mkLegalMove a₁ (by simp; omega)
    (by
      simp only [singleX, List.append_assoc, List.getElem_append_left
        (show a₁ < (emptyBoard a).length by simp; omega)]
      simp [emptyBoard])
    (by rw [hset]; exact isValidBoard_betweenX a₁ a₂ b), hset⟩

/-- Playing in the right empty block of `singleX a b` gives `betweenX a b₁ b₂`. -/
theorem step_singleX_right {a b₁ b₂ b : ℕ} (h : b₁ + b₂ + 1 = b) :
    Step (singleX a b) (betweenX a b₁ b₂) := by
  have hrev := step_reverse (step_singleX_left (a := b) (b := a) (a₁ := b₂) (a₂ := b₁)
    (by omega))
  simpa using hrev

/-- Every legal move from `singleX a b` plays either in `a` or in `b`. -/
theorem step_singleX_iff (a b : ℕ) (v : Board) :
    Step (singleX a b) v ↔
      (∃ a₁ a₂ : ℕ, a₁ + a₂ + 1 = a ∧ v = betweenX a₁ a₂ b) ∨
      (∃ b₁ b₂ : ℕ, b₁ + b₂ + 1 = b ∧ v = betweenX a b₁ b₂) := by
  rw [step_iff]
  constructor
  · rintro ⟨m, rfl⟩
    have hm : m.1.1 < a + 1 + b := by simpa using m.1.2
    by_cases hlt : m.1.1 < a
    · refine Or.inl ⟨m.1.1, a - 1 - m.1.1, by omega, ?_⟩
      simp only [singleX, List.append_assoc, List.set_append,
        show m.1.1 < (emptyBoard a).length by simp; omega, ↓reduceIte]
      rw [set_emptyBoard hlt]
      simp [betweenX, singleX, List.append_assoc]
    · have hne : m.1.1 ≠ a := by
        intro heq
        have h0 : (singleX a b)[m.1.1] = false := m.2.1
        simp [heq, singleX, emptyBoard, List.append_assoc] at h0
      have hgt : a + 1 ≤ m.1.1 := by omega
      let b₁ := m.1.1 - (a + 1)
      have hb₁ : b₁ < b := by omega
      refine Or.inr ⟨b₁, b - 1 - b₁, by omega, ?_⟩
      have hset := set_append_mid_right (emptyBoard a) [true] (emptyBoard b) m.1.1
        (by simp; omega) true
      simp only [singleX, emptyBoard_length, List.length_cons, List.length_nil] at hset ⊢
      rw [hset, set_emptyBoard hb₁]
      simp [betweenX, singleX, List.append_assoc, b₁]
  · rintro (⟨a₁, a₂, h, rfl⟩ | ⟨b₁, b₂, h, rfl⟩)
    · exact (step_iff _ _).mp (step_singleX_left h)
    · exact (step_iff _ _).mp (step_singleX_right h)

/-- Playing in the left empty block of `betweenX a m b` when valid. -/
theorem step_betweenX_left {a m b a₁ a₂ : ℕ} (h : a₁ + a₂ + 1 = a)
    (hv : IsValidBoard (emptyBoard a₁ ++ [true] ++ emptyBoard a₂ ++ [true] ++
      emptyBoard m ++ [true] ++ emptyBoard b)) :
    Step (betweenX a m b) (emptyBoard a₁ ++ [true] ++ emptyBoard a₂ ++ [true] ++
      emptyBoard m ++ [true] ++ emptyBoard b) := by
  have hset : (betweenX a m b).set a₁ true = emptyBoard a₁ ++ [true] ++ emptyBoard a₂ ++
      [true] ++ emptyBoard m ++ [true] ++ emptyBoard b := by
    simp only [betweenX, List.append_assoc, List.set_append,
      show a₁ < (emptyBoard a).length by simp; omega, ↓reduceIte]
    rw [set_emptyBoard (by omega), show a - 1 - a₁ = a₂ by omega]
    simp [singleX, List.append_assoc]
  rw [step_iff]
  refine ⟨mkLegalMove a₁ (by simp; omega)
    (by
      simp only [betweenX, List.append_assoc, List.getElem_append_left
        (show a₁ < (emptyBoard a).length by simp; omega)]
      simp [emptyBoard])
    (by rw [hset]; exact hv), hset⟩

/-- Playing in the middle empty block of `betweenX a m b` when valid. -/
theorem step_betweenX_middle {a m b m₁ m₂ : ℕ} (h : m₁ + m₂ + 1 = m)
    (hv : IsValidBoard (emptyBoard a ++ [true] ++ emptyBoard m₁ ++ [true] ++
      emptyBoard m₂ ++ [true] ++ emptyBoard b)) :
    Step (betweenX a m b) (emptyBoard a ++ [true] ++ emptyBoard m₁ ++ [true] ++
      emptyBoard m₂ ++ [true] ++ emptyBoard b) := by
  have hm : emptyBoard m = emptyBoard m₁ ++ [false] ++ emptyBoard m₂ := by
    rw [← emptyBoard_one, ← emptyBoard_add, ← emptyBoard_add]
    exact congrArg emptyBoard (by omega)
  have hsplit : betweenX a m b =
      (emptyBoard a ++ [true] ++ emptyBoard m₁) ++
        ([false] ++ (emptyBoard m₂ ++ [true] ++ emptyBoard b)) := by
    rw [betweenX_def, hm]; simp [List.append_assoc]
  have hlen : (emptyBoard a ++ [true] ++ emptyBoard m₁).length = a + 1 + m₁ := by
    simp; omega
  have hset : (betweenX a m b).set (a + 1 + m₁) true =
      emptyBoard a ++ [true] ++ emptyBoard m₁ ++ [true] ++
        emptyBoard m₂ ++ [true] ++ emptyBoard b := by
    rw [hsplit, List.set_append_right _ _ (by rw [hlen]), hlen, Nat.sub_self]
    simp [List.append_assoc]
  rw [step_iff]
  refine ⟨mkLegalMove (a + 1 + m₁) (by simp; omega)
    (by
      have helem : (betweenX a m b)[a + 1 + m₁]'(by simp; omega) =
          ([false] ++ (emptyBoard m₂ ++ [true] ++ emptyBoard b))[0] := by
        simp only [hsplit]
        rw [List.getElem_append_right (by omega)]
        have hsub : a + 1 + m₁ - (emptyBoard a ++ [true] ++ emptyBoard m₁).length = 0 := by
          omega
        simp only [hsub]
      exact helem)
    (by rw [hset]; exact hv), hset⟩

/-- Playing in the right empty block of `betweenX a m b` when valid. -/
theorem step_betweenX_right {a m b b₁ b₂ : ℕ} (h : b₁ + b₂ + 1 = b)
    (hv : IsValidBoard (emptyBoard a ++ [true] ++ emptyBoard m ++ [true] ++
      emptyBoard b₁ ++ [true] ++ emptyBoard b₂)) :
    Step (betweenX a m b) (emptyBoard a ++ [true] ++ emptyBoard m ++ [true] ++
      emptyBoard b₁ ++ [true] ++ emptyBoard b₂) := by
  have hrev := step_reverse (step_betweenX_left (a := b) (m := m) (b := a)
    (a₁ := b₂) (a₂ := b₁) (by omega)
    (by
      rw [isValidBoard_iff, ← hasThreeInARow_reverse]
      rw [isValidBoard_iff] at hv
      simpa [List.append_assoc] using hv))
  simpa [List.append_assoc] using hrev

private theorem isValidBoard_threeX_ends {m₁ m₂ : ℕ} (hne : 1 ≤ m₁ ∨ 1 ≤ m₂) :
    IsValidBoard ([true] ++ emptyBoard m₁ ++ [true] ++ emptyBoard m₂ ++ [true]) := by
  rw [isValidBoard_iff, hasThreeInARow_iff]
  rintro ⟨i, hi, h0, h1, h2⟩
  have hlen : ([true] ++ emptyBoard m₁ ++ [true] ++ emptyBoard m₂ ++ [true]).length =
      3 + m₁ + m₂ := by simp; omega
  have hmem (k : ℕ) (hk : k < ([true] ++ emptyBoard m₁ ++ [true] ++ emptyBoard m₂ ++ [true]).length)
      (ht : ([true] ++ emptyBoard m₁ ++ [true] ++ emptyBoard m₂ ++ [true])[k] = true) :
      k = 0 ∨ k = 1 + m₁ ∨ k = 2 + m₁ + m₂ := by
    simp only [emptyBoard, List.append_assoc, List.getElem_append, List.length_cons,
      List.length_nil, List.length_replicate] at ht hk
    split_ifs at ht with hA hB hC hD
    · omega
    · simp at ht
    · omega
    · simp at ht
    · omega
  rcases hmem i (by omega) h0 with h0' | h0' | h0' <;>
    rcases hmem (i + 1) (by omega) h1 with h1' | h1' | h1' <;>
    rcases hmem (i + 2) (by omega) h2 with h2' | h2' | h2' <;> omega

/-- Every legal move from `[X m X]` (`betweenX 0 m 0`) splits `m` with at least one non-empty side.
-/
theorem step_betweenX_ends_iff (m : ℕ) (v : Board) :
    Step (betweenX 0 m 0) v ↔
      ∃ m₁ m₂ : ℕ, m₁ + m₂ + 1 = m ∧ (1 ≤ m₁ ∨ 1 ≤ m₂) ∧
        v = [true] ++ emptyBoard m₁ ++ [true] ++ emptyBoard m₂ ++ [true] := by
  constructor
  · rw [step_iff]
    rintro ⟨m', rfl⟩
    let j : ℕ := m'.1.1
    have hm' : j < 1 + m + 1 := by simpa [j] using m'.1.2
    have hm0 : (betweenX 0 m 0)[j]'(by simp; omega) = false := m'.2.1
    have hm3 : ¬HasThreeInARow ((betweenX 0 m 0).set j true) := m'.2.2
    have hgt0 : j ≠ 0 := by
      intro heq
      have h0 := hm0
      simp [heq, betweenX] at h0
    have hltlast : j ≠ m + 1 := by
      intro heq
      have h0 : (betweenX 0 m 0)[j]'(by simp; omega) = false := hm0
      simp only [heq, betweenX_ends_zero, List.append_assoc] at h0
      rw [List.getElem_append_right (by simp)] at h0
      simp [emptyBoard] at h0
    let m₁ := j - 1
    let m₂ := m - 1 - m₁
    have hm1 : m₁ < m := by omega
    have hset : (betweenX 0 m 0).set j true =
        [true] ++ emptyBoard m₁ ++ [true] ++ emptyBoard m₂ ++ [true] := by
      have hj : j = m₁ + 1 := by omega
      rw [betweenX_ends_zero, hj]
      change (true :: (emptyBoard m ++ [true])).set (m₁ + 1) true = _
      rw [List.set_cons_succ, List.set_append]
      simp only [emptyBoard_length, hm1, ↓reduceIte]
      rw [set_emptyBoard hm1]
      simp [singleX, List.append_assoc, m₂]
    have hne : 1 ≤ m₁ ∨ 1 ≤ m₂ := by
      by_contra hnone
      have hm10 : m₁ = 0 := by omega
      have hm20 : m₂ = 0 := by omega
      apply hm3
      rw [hset, hm10, hm20]
      exact ⟨0, by simp, fun k hk ↦ by interval_cases k <;> rfl⟩
    exact ⟨m₁, m₂, by omega, hne, hset⟩
  · rintro ⟨m₁, m₂, h, hne, rfl⟩
    simpa [List.append_assoc] using step_betweenX_middle (a := 0) (b := 0) h
      (by simpa [List.append_assoc] using isValidBoard_threeX_ends hne)

/-! ### 3. Conway Equivalence Shortcuts on FEN Boards -/

theorem equiv_emptyBoard_zero : (treblecrossGame (emptyBoard 0)).Equiv 0 :=
  equiv_zero_of_isEmpty ⟨fun m ↦ Fin.elim0 m.1⟩

theorem equiv_singleX_zero : (treblecrossGame (singleX 0 0)).Equiv 0 := by
  refine equiv_zero_of_isEmpty ⟨fun m ↦ ?_⟩
  have hm := m.1.2
  simp only [singleX_length, Nat.zero_add] at hm
  have h0 : (singleX 0 0)[0] = false := by
    have := m.2.1
    simpa [show m.1.1 = 0 by omega] using this
  cases h0

theorem equiv_XX_zero : (treblecrossGame [true, true]).Equiv 0 := by
  refine equiv_zero_of_isEmpty ⟨fun m ↦ ?_⟩
  have hm := m.1.2
  simp only [List.length_cons, List.length_nil] at hm
  have hcase : m.1.1 = 0 ∨ m.1.1 = 1 := by omega
  rcases hcase with h | h <;>
    · have h0 : ([true, true])[m.1.1] = false := m.2.1
      simp [h] at h0

theorem equiv_add_emptyBoard_zero (w : Board) :
    (treblecrossGame w).Equiv (treblecrossGame w + treblecrossGame (emptyBoard 0)) :=
  (PGame.add_zero_equiv (treblecrossGame w)).symm.trans
    ((PGame.Equiv.refl _).add_congr equiv_emptyBoard_zero.symm)

theorem equiv_emptyBoard_zero_add (w : Board) :
    (treblecrossGame w).Equiv (treblecrossGame (emptyBoard 0) + treblecrossGame w) :=
  (PGame.zero_add_equiv (treblecrossGame w)).symm.trans
    (equiv_emptyBoard_zero.symm.add_congr (PGame.Equiv.refl _))

/-- `[X X n] ≃ [n - 1]` for `1 ≤ n`. -/
theorem equiv_XX_emptyBoard {n : ℕ} (hn : 1 ≤ n) :
    (treblecrossGame ([true, true] ++ emptyBoard n)).Equiv
      (treblecrossGame (emptyBoard (n - 1))) := by
  rw [emptyBoard_pred_cons hn]
  exact (relabelling_XX1_append (emptyBoard (n - 1))).equiv

/-- `[n X X] ≃ [n - 1]` for `1 ≤ n`. -/
theorem equiv_emptyBoard_XX {n : ℕ} (hn : 1 ≤ n) :
    (treblecrossGame (emptyBoard n ++ [true, true])).Equiv
      (treblecrossGame (emptyBoard (n - 1))) := by
  have hrev := equiv_reverse (emptyBoard n ++ [true, true])
  have h1 : (emptyBoard n ++ [true, true]).reverse = [true, true] ++ emptyBoard n := by simp
  rw [h1] at hrev
  exact hrev.symm.trans (equiv_XX_emptyBoard hn)

/-- `[a X X b] ≃ [a - 1] + [b - 1]` for `1 ≤ a`, `1 ≤ b`. -/
theorem equiv_append_XX_append {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (treblecrossGame (emptyBoard a ++ [true, true] ++ emptyBoard b)).Equiv
      (treblecrossGame (emptyBoard (a - 1)) + treblecrossGame (emptyBoard (b - 1))) := by
  have hlist : emptyBoard a ++ [true, true] ++ emptyBoard b =
      emptyBoard (a - 1) ++ [false, true, true, false] ++ emptyBoard (b - 1) := by
    rw [emptyBoard_pred_succ ha, emptyBoard_pred_cons hb]; simp
  have hv : IsValidBoard
      (emptyBoard (a - 1) ++ [false, true, true, false] ++ emptyBoard (b - 1)) := by
    rw [isValidBoard_iff, hasThreeInARow_append_1XX1_append]
    rintro (h | h)
    · exact isValidBoard_emptyBoard (a - 1) h
    · exact isValidBoard_emptyBoard (b - 1) h
  rw [hlist]
  exact (relabelling_append_1XX1_append hv).equiv

/-- `[X 1 X n] ≃ [X n]`. -/
theorem equiv_X1X_emptyBoard (n : ℕ) :
    (treblecrossGame ([true, false, true] ++ emptyBoard n)).Equiv
      (treblecrossGame (singleX 0 n)) :=
  (relabelling_X1X_append (emptyBoard n)).equiv

/-- `[n X 1 X] ≃ [n X]`. -/
theorem equiv_emptyBoard_X1X (n : ℕ) :
    (treblecrossGame (emptyBoard n ++ [true, false, true])).Equiv
      (treblecrossGame (singleX n 0)) := by
  rw [singleX_zero_right]
  exact (relabelling_append_X1X (emptyBoard n)).equiv

/-- `[a X 1 X b] ≃ [a X] + [X b]`. -/
theorem equiv_singleX_X1X_append (a b : ℕ) :
    (treblecrossGame (emptyBoard a ++ [true, false, true] ++ emptyBoard b)).Equiv
      (treblecrossGame (singleX a 0) + treblecrossGame (singleX 0 b)) := by
  have hv : IsValidBoard (emptyBoard a ++ [true, false, true] ++ emptyBoard b) := by
    simpa [betweenX, emptyBoard_one, List.append_assoc] using isValidBoard_betweenX a 1 b
  simpa [singleX_zero_left, singleX_zero_right] using
    (relabelling_append_X1X_append hv).equiv

/-- `[X X m X b] ≃ [(m - 1) X b]` for `1 ≤ m`. -/
theorem equiv_XX_emptyBoard_X {m b : ℕ} (hm : 1 ≤ m) :
    (treblecrossGame ([true, true] ++ emptyBoard m ++ [true] ++ emptyBoard b)).Equiv
      (treblecrossGame (singleX (m - 1) b)) := by
  have hlist : [true, true] ++ emptyBoard m ++ [true] ++ emptyBoard b =
      [true, true, false] ++ singleX (m - 1) b := by
    rw [emptyBoard_pred_cons hm]; simp [singleX]
  rw [hlist]
  exact (relabelling_XX1_append (singleX (m - 1) b)).equiv

/-- `[a X m X X] ≃ [a X (m - 1)]` for `1 ≤ m`. -/
theorem equiv_X_emptyBoard_XX {a m : ℕ} (hm : 1 ≤ m) :
    (treblecrossGame (emptyBoard a ++ [true] ++ emptyBoard m ++ [true, true])).Equiv
      (treblecrossGame (singleX a (m - 1))) := by
  have hrev := equiv_reverse (emptyBoard a ++ [true] ++ emptyBoard m ++ [true, true])
  have h1 : (emptyBoard a ++ [true] ++ emptyBoard m ++ [true, true]).reverse =
      [true, true] ++ emptyBoard m ++ [true] ++ emptyBoard a := by
    simp [List.append_assoc]
  rw [h1] at hrev
  have hrevR := equiv_reverse (singleX a (m - 1))
  rw [singleX_reverse] at hrevR
  exact hrev.symm.trans ((equiv_XX_emptyBoard_X hm).trans hrevR)

/-- `[a X X m X b] ≃ [a - 1] + [(m - 1) X b]` for `1 ≤ a`, `1 ≤ m`. -/
theorem equiv_singleX_XX_mid {a m b : ℕ} (ha : 1 ≤ a) (hm : 1 ≤ m) :
    (treblecrossGame (emptyBoard a ++ [true, true] ++ emptyBoard m ++ [true] ++ emptyBoard b)).Equiv
      (treblecrossGame (emptyBoard (a - 1)) + treblecrossGame (singleX (m - 1) b)) := by
  have hlist : emptyBoard a ++ [true, true] ++ emptyBoard m ++ [true] ++ emptyBoard b =
      emptyBoard (a - 1) ++ [false, true, true, false] ++ singleX (m - 1) b := by
    rw [emptyBoard_pred_succ ha, emptyBoard_pred_cons hm]; simp [singleX]
  have hv : IsValidBoard
      (emptyBoard (a - 1) ++ [false, true, true, false] ++ singleX (m - 1) b) := by
    rw [isValidBoard_iff, hasThreeInARow_append_1XX1_append]
    rintro (h | h)
    · exact isValidBoard_emptyBoard (a - 1) h
    · exact isValidBoard_singleX (m - 1) b h
  rw [hlist]
  exact (relabelling_append_1XX1_append hv).equiv

/-- `[a X m X X b] ≃ [a X (m - 1)] + [b - 1]` for `1 ≤ m`, `1 ≤ b`. -/
theorem equiv_mid_XX_singleX {a m b : ℕ} (hm : 1 ≤ m) (hb : 1 ≤ b) :
    (treblecrossGame (emptyBoard a ++ [true] ++ emptyBoard m ++ [true, true] ++ emptyBoard b)).Equiv
      (treblecrossGame (singleX a (m - 1)) + treblecrossGame (emptyBoard (b - 1))) := by
  have hlist : emptyBoard a ++ [true] ++ emptyBoard m ++ [true, true] ++ emptyBoard b =
      singleX a (m - 1) ++ [false, true, true, false] ++ emptyBoard (b - 1) := by
    rw [emptyBoard_pred_succ hm, emptyBoard_pred_cons hb]; simp [singleX]
  have hv : IsValidBoard
      (singleX a (m - 1) ++ [false, true, true, false] ++ emptyBoard (b - 1)) := by
    rw [isValidBoard_iff, hasThreeInARow_append_1XX1_append]
    rintro (h | h)
    · exact isValidBoard_singleX a (m - 1) h
    · exact isValidBoard_emptyBoard (b - 1) h
  rw [hlist]
  exact (relabelling_append_1XX1_append hv).equiv

/-- `[X 1 X m X] ≃ [X m X]`. -/
theorem equiv_X1X_emptyBoard_X (m : ℕ) :
    (treblecrossGame ([true, false, true] ++ emptyBoard m ++ [true])).Equiv
      (treblecrossGame (betweenX 0 m 0)) := by
  have h1 : [true, false, true] ++ emptyBoard m ++ [true] =
      [true, false, true] ++ (emptyBoard m ++ [true]) := by simp
  have h2 : betweenX 0 m 0 = [true] ++ (emptyBoard m ++ [true]) := by
    rw [betweenX_ends_zero]; simp
  rw [h1, h2]
  exact (relabelling_X1X_append (emptyBoard m ++ [true])).equiv

/-- `[X a X X b X] ≃ [X (a - 1)] + [(b - 1) X]` for `1 ≤ a`, `1 ≤ b`. -/
theorem equiv_X_mid_XX_X {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (treblecrossGame ([true] ++ emptyBoard a ++ [true, true] ++ emptyBoard b ++ [true])).Equiv
      (treblecrossGame (singleX 0 (a - 1)) + treblecrossGame (singleX (b - 1) 0)) := by
  have hlist : [true] ++ emptyBoard a ++ [true, true] ++ emptyBoard b ++ [true] =
      singleX 0 (a - 1) ++ [false, true, true, false] ++ singleX (b - 1) 0 := by
    rw [emptyBoard_pred_succ ha, emptyBoard_pred_cons hb]; simp [singleX]
  have hv : IsValidBoard
      (singleX 0 (a - 1) ++ [false, true, true, false] ++ singleX (b - 1) 0) := by
    rw [isValidBoard_iff, hasThreeInARow_append_1XX1_append]
    rintro (h | h)
    · exact isValidBoard_singleX 0 (a - 1) h
    · exact isValidBoard_singleX (b - 1) 0 h
  rw [hlist]
  exact (relabelling_append_1XX1_append hv).equiv

/-- `[X a X 1 X b] ≃ [X a X] + [X b]`. -/
theorem equiv_X_emptyBoard_X1X_emptyBoard (a b : ℕ) :
    (treblecrossGame ([true] ++ emptyBoard a ++ [true, false, true] ++ emptyBoard b)).Equiv
      (treblecrossGame (betweenX 0 a 0) + treblecrossGame (singleX 0 b)) := by
  have hv : IsValidBoard (singleX 0 a ++ [true, false, true] ++ emptyBoard b) := by
    rw [isValidBoard_iff, hasThreeInARow_append_X1X_append]
    rintro (h | h)
    · rw [singleX_zero_left, ← betweenX_ends_zero] at h
      exact isValidBoard_betweenX 0 a 0 h
    · exact isValidBoard_singleX 0 b h
  have hlist : [true] ++ emptyBoard a ++ [true, false, true] ++ emptyBoard b =
      singleX 0 a ++ [true, false, true] ++ emptyBoard b := by
    simp [singleX]
  rw [hlist]
  simpa [singleX_zero_left, singleX_zero_right, betweenX_ends_zero, List.append_assoc] using
    (relabelling_append_X1X_append hv).equiv

end Papers.arxiv_2604_16759
