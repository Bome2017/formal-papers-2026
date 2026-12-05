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

public import «Papers».arxiv_2604_16759.Reductions

import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith

/-!
# Single Positions and Distance-2 / Gap-4 Simplifications

This module formalizes the remainder of Section 3 (`reduce.tex`) of *A Weak Solution of Inverse
Treblecross* (`arXiv:2604.16759v2`):

1. **Single positions (`reduce.tex`, Remark, lines 30–32)**: `IsReducible`, `IsSingle`,
   `ContainsXXOrX1X`, the guarded equivalence `isSingle_iff_not_containsXXOrX1X` (requiring
   `w ≠ [true, true]`), and the terminal counterexample `single_remark_XX_counterexample`.
2. **Distance-2 and gap-4 simplifications (`reduce.tex`, Lemma `redrule3`, lines 37–44)**:
   - `[X 2 X w] ≃ᵣ [2 X w]` (`relabelling_X2X_append`),
   - `[w X 2 X] ≃ᵣ [w X 2]` (`relabelling_append_X2X`),
   - `[w X 4 X v] ≃ [w X 2] + [2 X v]` (`equiv_append_X4X_append`).

## Main declarations

- `Papers.«arxiv-2604.16759».IsReducible`, `Papers.«arxiv-2604.16759».IsSingle`,
  `Papers.«arxiv-2604.16759».ContainsXXOrX1X`,
  `Papers.«arxiv-2604.16759».isSingle_iff_not_containsXXOrX1X`,
  `Papers.«arxiv-2604.16759».single_remark_XX_counterexample`: Section 3 single-position remark.
- `Papers.«arxiv-2604.16759».relabelling_X2X_append`,
  `Papers.«arxiv-2604.16759».relabelling_append_X2X`,
  `Papers.«arxiv-2604.16759».equiv_append_X4X_append`,
  `Papers.«arxiv-2604.16759».lemma_3_3`: Lemma `redrule3`.

## Source correspondence

- `reduce.tex` (Section 3, lines 28–53): Remark on single positions (`reduce.tex:30-32`) and Lemma
  `redrule3` (`reduce.tex:37-44`).

## Formalization notes

- The Section 3 Remark (`reduce.tex`, lines 30–32, `arXiv:2604.16759v2`) states that a position is
  single iff it contains no subsequence `XX` or `X1X`; the valid terminal board `[XX]`
  (`[true, true]`) contains `XX` yet matches none of the reduction templates of Lemma `redrule`
  (`single_remark_XX_counterexample`).
-/

public section

namespace Papers.arxiv_2604_16759

open SetTheory

/-! ### 1. Single Positions (`reduce.tex`, Section 3 Remark) -/

/-- A board is *reducible* if it matches one of the six board-shortening templates of Lemma 3.1. -/
def IsReducible (w : Board) : Prop :=
  (∃ u, w = [true, false, true] ++ u) ∨
  (∃ u, w = u ++ [true, false, true]) ∨
  (∃ u v, w = u ++ [true, false, true] ++ v) ∨
  (∃ u, w = [true, true, false] ++ u) ∨
  (∃ u, w = u ++ [false, true, true]) ∨
  (∃ u v, w = u ++ [false, true, true, false] ++ v)

/-- A board is *single* if it cannot be reduced by Lemma 3.1 (`reduce.tex`, line 28). -/
def IsSingle (w : Board) : Prop := ¬IsReducible w

/-- A board contains a contiguous `XX` or `X1X` pattern. -/
def ContainsXXOrX1X (w : Board) : Prop :=
  (∃ u v, w = u ++ [true, true] ++ v) ∨
  (∃ u v, w = u ++ [true, false, true] ++ v)

theorem isReducible_iff (w : Board) :
    IsReducible w ↔
      (∃ u, w = [true, false, true] ++ u) ∨
      (∃ u, w = u ++ [true, false, true]) ∨
      (∃ u v, w = u ++ [true, false, true] ++ v) ∨
      (∃ u, w = [true, true, false] ++ u) ∨
      (∃ u, w = u ++ [false, true, true]) ∨
      (∃ u v, w = u ++ [false, true, true, false] ++ v) := Iff.rfl

theorem isSingle_iff (w : Board) : IsSingle w ↔ ¬IsReducible w := Iff.rfl

theorem containsXXOrX1X_iff (w : Board) :
    ContainsXXOrX1X w ↔
      (∃ u v, w = u ++ [true, true] ++ v) ∨
      (∃ u v, w = u ++ [true, false, true] ++ v) := Iff.rfl

/-- **Section 3 Remark** (`reduce.tex`, lines 30–32, with length-2 terminal guard `w ≠ [XX]`):
a valid board other than `[XX]` is single if and only if it contains no contiguous `XX` or
`X1X`. -/
theorem isSingle_iff_not_containsXXOrX1X {w : Board} (hv : IsValidBoard w)
    (hne : w ≠ [true, true]) :
    IsSingle w ↔ ¬ContainsXXOrX1X w := by
  simp only [isSingle_iff, isReducible_iff, containsXXOrX1X_iff, not_iff_not]
  constructor
  · rintro (⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, v, rfl⟩ | ⟨u, rfl⟩ | ⟨u, rfl⟩ | ⟨u, v, rfl⟩)
    · exact Or.inr ⟨[], u, rfl⟩
    · exact Or.inr ⟨u, [], by simp⟩
    · exact Or.inr ⟨u, v, rfl⟩
    · exact Or.inl ⟨[], false :: u, rfl⟩
    · exact Or.inl ⟨u ++ [false], [], by simp⟩
    · exact Or.inl ⟨u ++ [false], false :: v, by simp⟩
  · rintro (⟨u, v, rfl⟩ | ⟨u, v, rfl⟩)
    · rcases hu : u.reverse with _ | ⟨b, u'⟩
      · have hunil : u = [] := List.reverse_eq_nil_iff.mp hu
        subst hunil
        rcases v with _ | ⟨c, v'⟩
        · exact absurd rfl hne
        · cases c
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨v', rfl⟩)))
          · exfalso; apply hv
            rw [hasThreeInARow_iff]
            exact ⟨0, by simp, rfl, rfl, rfl⟩
      · have hueq : u = u'.reverse ++ [b] := by
          simpa using congrArg List.reverse hu
        subst hueq
        cases b
        · rcases v with _ | ⟨c, v'⟩
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨u'.reverse, by simp⟩))))
          · cases c
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨u'.reverse, v', by simp⟩))))
            · exfalso
              have hlist : u'.reverse ++ [false] ++ [true, true] ++ true :: v' =
                  u'.reverse ++ (false :: true :: true :: true :: v') := by simp
              rw [isValidBoard_iff, hlist] at hv
              apply hv
              refine ⟨u'.reverse.length + 1, by simp; omega, fun j hj ↦ ?_⟩
              rw [List.getElem?_append_right (by omega)]
              have hsub : u'.reverse.length + 1 + j - u'.reverse.length = j + 1 := by omega
              rw [hsub]
              interval_cases j <;> rfl
        · exfalso
          have hlist : u'.reverse ++ [true] ++ [true, true] ++ v =
              u'.reverse ++ (true :: true :: true :: v) := by simp
          rw [isValidBoard_iff, hlist] at hv
          apply hv
          refine ⟨u'.reverse.length, by simp, fun j hj ↦ ?_⟩
          rw [List.getElem?_append_right (by omega)]
          have hsub : u'.reverse.length + j - u'.reverse.length = j := by omega
          rw [hsub]
          interval_cases j <;> rfl
    · exact Or.inr (Or.inr (Or.inl ⟨u, v, rfl⟩))

/-- Counterexample for the **Section 3 Remark** (`reduce.tex`, lines 30–32, `arXiv:2604.16759v2`):
`[XX]` (`[true, true]`) is a valid terminal board containing `XX` that matches none of the six
reduction patterns of Lemma `redrule`. -/
theorem single_remark_XX_counterexample :
    IsValidBoard [true, true] ∧ ContainsXXOrX1X [true, true] ∧ IsSingle [true, true] := by
  refine ⟨by rw [isValidBoard_iff, hasThreeInARow_iff]; rintro ⟨i, hi, _⟩; simp at hi,
    Or.inl ⟨[], [], rfl⟩, ?_⟩
  rw [isSingle_iff, isReducible_iff]
  rintro (⟨u, h⟩ | ⟨u, h⟩ | ⟨u, v, h⟩ | ⟨u, h⟩ | ⟨u, h⟩ | ⟨u, v, h⟩) <;>
    have hlen := congrArg List.length h <;> simp at hlen <;> omega

/-! ### 2. Distance-2 and Gap-4 Simplifications (`reduce.tex`, Lemma `redrule3`) -/

private theorem hasThreeInARow_false_cons (b : Board) :
    HasThreeInARow (false :: b) ↔ HasThreeInARow b := by
  rw [hasThreeInARow_iff, hasThreeInARow_iff]
  constructor
  · rintro ⟨i, hi, h0, h1, h2⟩
    rcases i with _ | i'
    · simp at h0
    · exact ⟨i', by simp only [List.length_cons] at hi; omega, h0, h1, h2⟩
  · rintro ⟨i, hi, h0, h1, h2⟩
    exact ⟨i + 1, by simp only [List.length_cons]; omega, h0, h1, h2⟩

private theorem hasThreeInARow_XX_vs_1XX (b : Board) :
    HasThreeInARow ([true, true] ++ b) ↔ HasThreeInARow ([false, true, true] ++ b) := by
  rw [show ([false, true, true] ++ b) = false :: ([true, true] ++ b) from rfl,
    hasThreeInARow_false_cons]

private theorem move_XX_ge_three {b : Board} (m : LegalMove ([true, true] ++ b)) :
    3 ≤ m.1.1 := by
  by_contra hlt
  have hlen : m.1.1 < 2 + b.length := by have h := m.1.2; simp at h; omega
  have hcase : m.1.1 = 0 ∨ m.1.1 = 1 ∨ m.1.1 = 2 := by omega
  rcases hcase with hm | hm | hm
  · have h0 : ([true, true] ++ b)[0] = false := by simpa [hm] using m.2.1
    cases h0
  · have h0 : ([true, true] ++ b)[1] = false := by simpa [hm] using m.2.1
    cases h0
  · apply m.2.2
    change HasThreeInARow (([true, true] ++ b).set m.1.1 true)
    rw [hm, hasThreeInARow_iff]
    exact ⟨0, by simp; omega, rfl, rfl, by rw [List.getElem_set_self]⟩

private theorem move_1XX_ge_four {b : Board} (m : LegalMove ([false, true, true] ++ b)) :
    4 ≤ m.1.1 := by
  by_contra hlt
  have hlen : m.1.1 < 3 + b.length := by have h := m.1.2; simp at h; omega
  have hcase : m.1.1 = 0 ∨ m.1.1 = 1 ∨ m.1.1 = 2 ∨ m.1.1 = 3 := by omega
  rcases hcase with hm | hm | hm | hm
  · apply m.2.2
    change HasThreeInARow (([false, true, true] ++ b).set m.1.1 true)
    rw [hm, hasThreeInARow_iff]
    exact ⟨0, by simp, rfl, rfl, rfl⟩
  · have h0 : ([false, true, true] ++ b)[1] = false := by simpa [hm] using m.2.1
    cases h0
  · have h0 : ([false, true, true] ++ b)[2] = false := by simpa [hm] using m.2.1
    cases h0
  · apply m.2.2
    change HasThreeInARow (([false, true, true] ++ b).set m.1.1 true)
    rw [hm, hasThreeInARow_iff]
    exact ⟨1, by simp; omega, rfl, rfl, by rw [List.getElem_set_self]⟩

private def moveEquiv_XX_vs_1XX (b : Board) :
    LegalMove ([true, true] ++ b) ≃ LegalMove ([false, true, true] ++ b) where
  toFun m :=
    have h3 := move_XX_ge_three m
    have hm : m.1.1 < 2 + b.length := by have h := m.1.2; simp at h; omega
    let k := m.1.1 - 2
    have hk : m.1.1 = k + 2 := by omega
    mkLegalMove (k + 3) (by simp; omega)
      (by
        have h0 : ([true, true] ++ b)[k + 2]'(by simp; omega) = false := by
          simpa [hk] using m.2.1
        exact h0)
      (by
        intro h3'
        apply m.2.2
        change HasThreeInARow (([true, true] ++ b).set m.1.1 true)
        rw [hk, show ([true, true] ++ b).set (k + 2) true = [true, true] ++ b.set k true from rfl,
          hasThreeInARow_XX_vs_1XX]
        exact h3')
  invFun m :=
    have h4 := move_1XX_ge_four m
    have hm : m.1.1 < 3 + b.length := by have h := m.1.2; simp at h; omega
    let k := m.1.1 - 3
    have hk : m.1.1 = k + 3 := by omega
    mkLegalMove (k + 2) (by simp; omega)
      (by
        have h0 : ([false, true, true] ++ b)[k + 3]'(by simp; omega) = false := by
          simpa [hk] using m.2.1
        exact h0)
      (by
        intro h3'
        apply m.2.2
        change HasThreeInARow (([false, true, true] ++ b).set m.1.1 true)
        rw [show ([true, true] ++ b).set (k + 2) true = [true, true] ++ b.set k true from rfl,
          hasThreeInARow_XX_vs_1XX] at h3'
        rw [hk]
        exact h3')
  left_inv m := by
    have h3 := move_XX_ge_three m
    apply Subtype.ext; apply Fin.ext; dsimp [mkLegalMove]; omega
  right_inv m := by
    have h4 := move_1XX_ge_four m
    apply Subtype.ext; apply Fin.ext; dsimp [mkLegalMove]; omega

private noncomputable def relabelling_XX_vs_1XX (w : Board) :
    PGame.Relabelling (treblecrossGame ([true, true] ++ w))
      (treblecrossGame ([false, true, true] ++ w)) :=
  relabelling_of_moveEquiv (fun b ↦ [true, true] ++ b) (fun b ↦ [false, true, true] ++ b)
    moveEquiv_XX_vs_1XX
    (fun b m ↦ by
      have h3 := move_XX_ge_three m
      have hm : m.1.1 < 2 + b.length := by have h := m.1.2; simp at h; omega
      let k := m.1.1 - 2
      have hk : m.1.1 = k + 2 := by omega
      have hb0 : b[k] = false := by
        have h0 : ([true, true] ++ b)[k + 2]'(by simp; omega) = false := by
          simpa [hk] using m.2.1
        exact h0
      have hlt := emptyCount_set_true_lt ⟨k, by omega⟩ hb0
      dsimp only at hlt
      refine ⟨b.set k true, ?_, ?_, ?_⟩
      · simp only [emptyCount_append]; omega
      · rw [hk]; rfl
      · rfl) w

private theorem move_X2X_ge_one {w : Board} (m : LegalMove ([true, false, false, true] ++ w)) :
    1 ≤ m.1.1 ∧ m.1.1 ≠ 3 := by
  have h0 := m.2.1
  constructor
  · by_contra hlt
    have hm : m.1.1 = 0 := by omega
    simp [hm] at h0
  · intro heq
    simp [heq] at h0

private theorem move_2X_ne_two {w : Board} (m : LegalMove ([false, false, true] ++ w)) :
    m.1.1 ≠ 2 := by
  have h0 := m.2.1
  intro heq
  simp [heq] at h0

private def moveEquiv_X2X_append (w : Board) :
    LegalMove ([true, false, false, true] ++ w) ≃ LegalMove ([false, false, true] ++ w) where
  toFun m :=
    have hne := move_X2X_ge_one m
    have hm : m.1.1 < 4 + w.length := by have h := m.1.2; simp at h; omega
    mkLegalMove (m.1.1 - 1) (by simp; omega)
      (by
        by_cases hlt : m.1.1 < 4
        · have hcase : m.1.1 = 1 ∨ m.1.1 = 2 := by omega
          rcases hcase with heq | heq <;> simp [heq]
        · let k := m.1.1 - 4
          have hk : m.1.1 = k + 4 := by omega
          have h0 : ([true, false, false, true] ++ w)[k + 4]'(by simp; omega) = false := by
            simpa [hk] using m.2.1
          have hsub : m.1.1 - 1 = k + 3 := by omega
          simpa [hsub] using h0)
      (by
        intro h3
        apply m.2.2
        change HasThreeInARow (([true, false, false, true] ++ w).set m.1.1 true)
        by_cases hlt : m.1.1 < 4
        · have hcase : m.1.1 = 1 ∨ m.1.1 = 2 := by omega
          rcases hcase with heq | heq
          · have h3' : HasThreeInARow ([true, false, true] ++ w) := by simpa [heq] using h3
            rw [heq, show ([true, false, false, true] ++ w).set 1 true =
              [true, true, false, true] ++ w from rfl]
            rw [hasThreeInARow_iff] at h3' ⊢
            rcases h3' with ⟨i, hi, hc0, hc1, hc2⟩
            rcases i with _ | _ | i'
            · simp at hc1
            · simp at hc0
            · exact ⟨i' + 3, by simp at hi ⊢; omega, hc0, hc1, hc2⟩
          · have h3' : HasThreeInARow ([false, true, true] ++ w) := by simpa [heq] using h3
            rw [heq, show ([true, false, false, true] ++ w).set 2 true =
              [true, false, true, true] ++ w from rfl, hasThreeInARow_X1XX_append]
            exact h3'
        · let k := m.1.1 - 4
          have hk : m.1.1 = k + 4 := by omega
          have hsub : m.1.1 - 1 = k + 3 := by omega
          have h3' : HasThreeInARow ([false, false, true] ++ w.set k true) := by
            simpa [hsub] using h3
          rw [hk, show ([true, false, false, true] ++ w).set (k + 4) true =
            [true, false, false, true] ++ w.set k true from rfl, hasThreeInARow_X2X_append]
          exact h3')
  invFun m :=
    have hne := move_2X_ne_two m
    have hm : m.1.1 < 3 + w.length := by have h := m.1.2; simp at h; omega
    mkLegalMove (m.1.1 + 1) (by simp; omega)
      (by
        by_cases hlt : m.1.1 < 3
        · have hcase : m.1.1 = 0 ∨ m.1.1 = 1 := by omega
          rcases hcase with heq | heq <;> simp [heq]
        · let k := m.1.1 - 3
          have hk : m.1.1 = k + 3 := by omega
          have h0 : ([false, false, true] ++ w)[k + 3]'(by simp; omega) = false := by
            simpa [hk] using m.2.1
          simpa [hk] using h0)
      (by
        intro h3
        apply m.2.2
        change HasThreeInARow (([false, false, true] ++ w).set m.1.1 true)
        by_cases hlt : m.1.1 < 3
        · have hcase : m.1.1 = 0 ∨ m.1.1 = 1 := by omega
          rcases hcase with heq | heq
          · have h3' : HasThreeInARow ([true, true, false, true] ++ w) := by
              simpa [heq] using h3
            rw [heq, show ([false, false, true] ++ w).set 0 true =
              [true, false, true] ++ w from rfl]
            rw [hasThreeInARow_iff] at h3' ⊢
            rcases h3' with ⟨i, hi, hc0, hc1, hc2⟩
            rcases i with _ | _ | _ | i'
            · simp at hc2
            · simp at hc1
            · simp at hc0
            · exact ⟨i' + 2, by simp at hi ⊢; omega, hc0, hc1, hc2⟩
          · have h3' : HasThreeInARow ([true, false, true, true] ++ w) := by
              simpa [heq] using h3
            rw [hasThreeInARow_X1XX_append] at h3'
            simpa [heq] using h3'
        · let k := m.1.1 - 3
          have hk : m.1.1 = k + 3 := by omega
          have h3' : HasThreeInARow ([true, false, false, true] ++ w.set k true) := by
            simpa [hk] using h3
          rw [hasThreeInARow_X2X_append] at h3'
          simpa [hk] using h3')
  left_inv m := by
    have hne := move_X2X_ge_one m
    apply Subtype.ext; apply Fin.ext; dsimp [mkLegalMove]; omega
  right_inv m := by
    apply Subtype.ext; apply Fin.ext; dsimp [mkLegalMove]

private noncomputable def relabellingOfEq {x₁ x₂ y₁ y₂ : PGame.{0}}
    (hx : x₁ = x₂) (hy : y₁ = y₂) (r : PGame.Relabelling x₂ y₂) : PGame.Relabelling x₁ y₁ :=
  hx ▸ hy ▸ r

/-- **Lemma `redrule3` (1)** (`reduce.tex`, line 40): `[X 2 X w] ≃ᵣ [2 X w]`. -/
noncomputable def relabelling_X2X_append (w : Board) :
    PGame.Relabelling (treblecrossGame ([true, false, false, true] ++ w))
      (treblecrossGame ([false, false, true] ++ w)) :=
  WellFounded.fix (C := fun b ↦
      PGame.Relabelling (treblecrossGame ([true, false, false, true] ++ b))
        (treblecrossGame ([false, false, true] ++ b)))
    (InvImage.wf emptyCount wellFounded_lt)
    (fun b ih ↦ by
      rw [treblecrossGame_def ([true, false, false, true] ++ b),
        treblecrossGame_def ([false, false, true] ++ b)]
      refine PGame.Relabelling.mk (moveEquiv_X2X_append b) (moveEquiv_X2X_append b)
        (fun m ↦ ?_) (fun m ↦ ?_)
      · change PGame.Relabelling
          (treblecrossGame (([true, false, false, true] ++ b).set m.1.1 true))
          (treblecrossGame
            (([false, false, true] ++ b).set ((moveEquiv_X2X_append b) m).1.1 true))
        have hne := move_X2X_ge_one m
        have hm : m.1.1 < 4 + b.length := by have h := m.1.2; simp at h; omega
        have hmval : ((moveEquiv_X2X_append b) m).1.1 = m.1.1 - 1 := rfl
        by_cases hlt : m.1.1 < 4
        · if heq : m.1.1 = 1 then
            rw [heq, hmval, heq]
            have rL : PGame.Relabelling (treblecrossGame ([true, true, false, true] ++ b))
                (treblecrossGame ([true] ++ b)) :=
              relabelling_XX1_append ([true] ++ b)
            have rR : PGame.Relabelling (treblecrossGame ([true, false, true] ++ b))
                (treblecrossGame ([true] ++ b)) :=
              relabelling_X1X_append b
            exact rL.trans rR.symm
          else
            have heq2 : m.1.1 = 2 := by omega
            rw [heq2, hmval, heq2]
            have rL : PGame.Relabelling (treblecrossGame ([true, false, true, true] ++ b))
                (treblecrossGame ([true, true] ++ b)) :=
              relabelling_X1X_append ([true] ++ b)
            exact rL.trans (relabelling_XX_vs_1XX b)
        · let k := m.1.1 - 4
          have hk : m.1.1 = k + 4 := by omega
          have hsub : m.1.1 - 1 = k + 3 := by omega
          have hb0 : b[k] = false := by
            have h0 : ([true, false, false, true] ++ b)[k + 4]'(by simp; omega) = false := by
              simpa [hk] using m.2.1
            exact h0
          have hlt_ec := emptyCount_set_true_lt ⟨k, by omega⟩ hb0
          dsimp only at hlt_ec
          rw [hk, hmval, hsub]
          exact relabellingOfEq
            (congrArg treblecrossGame rfl)
            (congrArg treblecrossGame rfl)
            (ih (b.set k true) hlt_ec)
      · change PGame.Relabelling
          (treblecrossGame (([true, false, false, true] ++ b).set
            ((moveEquiv_X2X_append b).symm m).1.1 true))
          (treblecrossGame (([false, false, true] ++ b).set m.1.1 true))
        have hne := move_2X_ne_two m
        have hm : m.1.1 < 3 + b.length := by have h := m.1.2; simp at h; omega
        have hmval : ((moveEquiv_X2X_append b).symm m).1.1 = m.1.1 + 1 := rfl
        by_cases hlt : m.1.1 < 3
        · if heq : m.1.1 = 0 then
            rw [hmval, heq]
            have rL : PGame.Relabelling (treblecrossGame ([true, true, false, true] ++ b))
                (treblecrossGame ([true] ++ b)) :=
              relabelling_XX1_append ([true] ++ b)
            have rR : PGame.Relabelling (treblecrossGame ([true, false, true] ++ b))
                (treblecrossGame ([true] ++ b)) :=
              relabelling_X1X_append b
            exact rL.trans rR.symm
          else
            have heq2 : m.1.1 = 1 := by omega
            rw [hmval, heq2]
            have rL : PGame.Relabelling (treblecrossGame ([true, false, true, true] ++ b))
                (treblecrossGame ([true, true] ++ b)) :=
              relabelling_X1X_append ([true] ++ b)
            exact rL.trans (relabelling_XX_vs_1XX b)
        · let k := m.1.1 - 3
          have hk : m.1.1 = k + 3 := by omega
          have hb0 : b[k] = false := by
            have h0 : ([false, false, true] ++ b)[k + 3]'(by simp; omega) = false := by
              simpa [hk] using m.2.1
            exact h0
          have hlt_ec := emptyCount_set_true_lt ⟨k, by omega⟩ hb0
          dsimp only at hlt_ec
          rw [hmval, hk]
          exact ih (b.set k true) hlt_ec) w

/-- **Lemma `redrule3` (2)** (`reduce.tex`, line 41): `[w X 2 X] ≃ᵣ [w X 2]`. -/
noncomputable def relabelling_append_X2X (w : Board) :
    PGame.Relabelling (treblecrossGame (w ++ [true, false, false, true]))
      (treblecrossGame (w ++ [true, false, false])) := by
  have hrev1 : (w ++ [true, false, false, true]).reverse =
      [true, false, false, true] ++ w.reverse := by simp
  have hrev2 : (w ++ [true, false, false]).reverse = [false, false, true] ++ w.reverse := by simp
  refine (relabelling_reverse (w ++ [true, false, false, true])).symm.trans ?_
  rw [hrev1]
  refine (relabelling_X2X_append w.reverse).trans ?_
  rw [← hrev2]
  exact relabelling_reverse (w ++ [true, false, false])

private theorem equiv_add_of_step_matching {a b c : Board}
    (habc : ∀ m : LegalMove a,
      (∃ m₁ : LegalMove b, (treblecrossGame (a.set m.1 true)).Equiv
        (treblecrossGame (b.set m₁.1 true) + treblecrossGame c)) ∨
      (∃ m₂ : LegalMove c, (treblecrossGame (a.set m.1 true)).Equiv
        (treblecrossGame b + treblecrossGame (c.set m₂.1 true))))
    (hba : ∀ m₁ : LegalMove b, ∃ m : LegalMove a,
      (treblecrossGame (b.set m₁.1 true) + treblecrossGame c).Equiv
        (treblecrossGame (a.set m.1 true)))
    (hca : ∀ m₂ : LegalMove c, ∃ m : LegalMove a,
      (treblecrossGame b + treblecrossGame (c.set m₂.1 true)).Equiv
        (treblecrossGame (a.set m.1 true))) :
    (treblecrossGame a).Equiv (treblecrossGame b + treblecrossGame c) := by
  let gA : PGame.{0} := PGame.mk (LegalMove a) (LegalMove a)
    (fun m ↦ treblecrossGame (a.set m.1 true)) (fun m ↦ treblecrossGame (a.set m.1 true))
  let gB : PGame.{0} := PGame.mk (LegalMove b) (LegalMove b)
    (fun m ↦ treblecrossGame (b.set m.1 true)) (fun m ↦ treblecrossGame (b.set m.1 true))
  let gC : PGame.{0} := PGame.mk (LegalMove c) (LegalMove c)
    (fun m ↦ treblecrossGame (c.set m.1 true)) (fun m ↦ treblecrossGame (c.set m.1 true))
  have hga : treblecrossGame a = gA := treblecrossGame_def a
  have hgb : treblecrossGame b = gB := treblecrossGame_def b
  have hgc : treblecrossGame c = gC := treblecrossGame_def c
  have hx : IsOptionSymmetric gA := by rw [← hga]; exact isOptionSymmetric_treblecrossGame a
  have hy : IsOptionSymmetric (gB + gC) := by
    rw [← hgb, ← hgc]
    exact isOptionSymmetric_add (isOptionSymmetric_treblecrossGame b)
      (isOptionSymmetric_treblecrossGame c)
  rw [hga, hgb, hgc]
  refine equiv_of_option_matching hx hy ?_ ?_
  · intro m
    let mA : LegalMove a := m
    rcases habc mA with ⟨m₁, h₁⟩ | ⟨m₂, h₂⟩
    · let m₁' : gB.LeftMoves := m₁
      refine ⟨(PGame.toLeftMovesAdd (x := gB) (y := gC)).symm (Sum.inl m₁'), ?_⟩
      rw [PGame.add_moveLeft_inl, ← hgc]
      exact h₁
    · let m₂' : gC.LeftMoves := m₂
      refine ⟨(PGame.toLeftMovesAdd (x := gB) (y := gC)).symm (Sum.inr m₂'), ?_⟩
      rw [PGame.add_moveLeft_inr, ← hgb]
      exact h₂
  · intro i
    obtain ⟨s, rfl⟩ := (PGame.toLeftMovesAdd (x := gB) (y := gC)).symm.surjective i
    rcases s with m₁ | m₂
    · let m₁' : LegalMove b := m₁
      obtain ⟨m, hm⟩ := hba m₁'
      let mA : gA.LeftMoves := m
      refine ⟨mA, ?_⟩
      rw [PGame.add_moveLeft_inl, ← hgc]
      exact hm
    · let m₂' : LegalMove c := m₂
      obtain ⟨m, hm⟩ := hca m₂'
      let mA : gA.LeftMoves := m
      refine ⟨mA, ?_⟩
      rw [PGame.add_moveLeft_inr, ← hgb]
      exact hm

private theorem hasThreeInARow_append_X1X (w : Board) :
    HasThreeInARow (w ++ [true, false, true]) ↔ HasThreeInARow (w ++ [true]) := by
  have h1 := hasThreeInARow_reverse (w ++ [true, false, true])
  have h2 := hasThreeInARow_reverse (w ++ [true])
  rw [show (w ++ [true, false, true]).reverse = [true, false, true] ++ w.reverse by simp,
    hasThreeInARow_X1X_append] at h1
  rw [show (w ++ [true]).reverse = [true] ++ w.reverse by simp] at h2
  exact h1.symm.trans h2

private theorem hasThreeInARow_append_X2X (w : Board) :
    HasThreeInARow (w ++ [true, false, false, true]) ↔
      HasThreeInARow (w ++ [true, false, false]) := by
  have h1 := hasThreeInARow_reverse (w ++ [true, false, false, true])
  have h2 := hasThreeInARow_reverse (w ++ [true, false, false])
  rw [show (w ++ [true, false, false, true]).reverse =
      [true, false, false, true] ++ w.reverse by simp,
    hasThreeInARow_X2X_append] at h1
  rw [show (w ++ [true, false, false]).reverse = [false, false, true] ++ w.reverse by simp] at h2
  exact h1.symm.trans h2

private theorem hasThreeInARow_append_XX3X_append (w v : Board) :
    HasThreeInARow (w ++ [true, true, false, false, false, true] ++ v) ↔
      HasThreeInARow (w ++ [true, true, false]) ∨ HasThreeInARow ([false, false, true] ++ v) := by
  simp only [hasThreeInARow_def, HasKInARow]
  constructor
  · rintro ⟨i, hi, h⟩
    simp only [List.length_append, List.length_cons, List.length_nil] at hi
    by_cases hleft : i ≤ w.length
    · refine Or.inl ⟨i, by simp; omega, fun j hj ↦ ?_⟩
      have h' := h j hj
      by_cases hij : i + j < w.length
      · rw [List.append_assoc, List.getElem?_append_left hij] at h'
        rw [List.getElem?_append_left hij]
        exact h'
      · rw [List.append_assoc, List.getElem?_append_right (by omega)] at h'
        rw [List.getElem?_append_right (by omega)]
        rcases show i + j - w.length = 0 ∨ i + j - w.length = 1 ∨ i + j - w.length = 2
            by omega with h0 | h0 | h0 <;> simp [h0] at h' ⊢
    · have hge : w.length + 3 ≤ i := by
        by_contra hlt
        have hcase : i = w.length + 1 ∨ i = w.length + 2 := by omega
        rcases hcase with rfl | rfl
        · have h' := h 1 (by omega)
          rw [List.append_assoc, List.getElem?_append_right (by omega)] at h'
          simp [show w.length + 1 + 1 - w.length = 2 by omega] at h'
        · have h' := h 0 (by omega)
          rw [List.append_assoc, List.getElem?_append_right (by omega)] at h'
          simp [show w.length + 2 + 0 - w.length = 2 by omega] at h'
      refine Or.inr ⟨i - (w.length + 3), by simp; omega, fun j hj ↦ ?_⟩
      have h' := h j hj
      rw [List.append_assoc, List.getElem?_append_right (by omega)] at h'
      have hsub : i + j - w.length = (i - (w.length + 3) + j) + 3 := by omega
      rw [hsub] at h'
      simpa using h'
  · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
    · simp only [List.length_append, List.length_cons, List.length_nil] at hi
      refine ⟨i, by simp; omega, fun j hj ↦ ?_⟩
      have h' := h j hj
      by_cases hij : i + j < w.length
      · rw [List.getElem?_append_left hij] at h'
        rw [List.append_assoc, List.getElem?_append_left hij]
        exact h'
      · rw [List.getElem?_append_right (by omega)] at h'
        rw [List.append_assoc, List.getElem?_append_right (by omega)]
        rcases show i + j - w.length = 0 ∨ i + j - w.length = 1 ∨ i + j - w.length = 2
            by omega with h0 | h0 | h0 <;> simp [h0] at h' ⊢
    · simp only [List.length_append, List.length_cons, List.length_nil] at hi
      refine ⟨w.length + 3 + i, by simp; omega, fun j hj ↦ ?_⟩
      have h' := h j hj
      rw [List.append_assoc, List.getElem?_append_right (by omega)]
      have hsub : w.length + 3 + i + j - w.length = (i + j) + 3 := by omega
      rw [hsub]
      simpa using h'

private theorem hasThreeInARow_append_X3XX_append (w v : Board) :
    HasThreeInARow (w ++ [true, false, false, false, true, true] ++ v) ↔
      HasThreeInARow (w ++ [true, false, false]) ∨ HasThreeInARow ([false, true, true] ++ v) := by
  have hrev := hasThreeInARow_reverse (w ++ [true, false, false, false, true, true] ++ v)
  have hrevL : (w ++ [true, false, false, false, true, true] ++ v).reverse =
      v.reverse ++ [true, true, false, false, false, true] ++ w.reverse := by simp
  rw [hrevL, hasThreeInARow_append_XX3X_append] at hrev
  rw [← hrev, or_comm]
  have h1 := hasThreeInARow_reverse (w ++ [true, false, false])
  have h2 := hasThreeInARow_reverse ([false, true, true] ++ v)
  have h1' : (w ++ [true, false, false]).reverse = [false, false, true] ++ w.reverse := by simp
  have h2' : ([false, true, true] ++ v).reverse = v.reverse ++ [true, true, false] := by simp
  rw [h1'] at h1
  rw [h2'] at h2
  rw [← h1, ← h2]

private theorem equiv_XX3X_match (w v : Board)
    (hvalid : ¬HasThreeInARow (w ++ [true, true, false, false, false, true] ++ v)) :
    (treblecrossGame (w ++ [true, true, false, false, false, true] ++ v)).Equiv
      (treblecrossGame (w ++ [true, true, false]) +
        treblecrossGame ([false, false, true] ++ v)) := by
  have hsub : ¬HasThreeInARow (w ++ [true, true, false]) ∧
      ¬HasThreeInARow ([false, false, true] ++ v) := by
    rwa [hasThreeInARow_append_XX3X_append, not_or] at hvalid
  rcases hw : w.reverse with _ | ⟨b, u'⟩
  · have hwnil : w = [] := List.reverse_eq_nil_iff.mp hw
    subst hwnil
    have hL : (treblecrossGame ([true, true, false, false, false, true] ++ v)).Equiv
        (treblecrossGame ([false, false, true] ++ v)) := by
      rw [show ([true, true, false, false, false, true] ++ v) =
          [true, true, false] ++ ([false, false, true] ++ v) from rfl]
      exact (relabelling_XX1_append ([false, false, true] ++ v)).equiv
    have hZ : (treblecrossGame [true, true, false]).Equiv 0 := by
      have r1 := (relabelling_XX1_append []).equiv
      have r2 : (treblecrossGame []).Equiv 0 := equiv_zero_of_isEmpty ⟨fun m ↦ Fin.elim0 m.1⟩
      exact r1.trans r2
    have hR : (treblecrossGame ([] ++ [true, true, false]) +
          treblecrossGame ([false, false, true] ++ v)).Equiv
        (treblecrossGame ([false, false, true] ++ v)) := by
      have hadd := hZ.add_congr (PGame.Equiv.refl (treblecrossGame ([false, false, true] ++ v)))
      exact hadd.trans (PGame.zero_add_equiv _)
    exact hL.trans hR.symm
  · have hweq : w = u'.reverse ++ [b] := by simpa using congrArg List.reverse hw
    subst hweq
    cases b
    · have hL : (treblecrossGame ((u'.reverse ++ [false]) ++
          [true, true, false, false, false, true] ++ v)).Equiv
          (treblecrossGame u'.reverse + treblecrossGame ([false, false, true] ++ v)) := by
        have hlist : (u'.reverse ++ [false]) ++ [true, true, false, false, false, true] ++ v =
            u'.reverse ++ [false, true, true, false] ++ ([false, false, true] ++ v) := by
          simp
        rw [hlist] at hvalid ⊢
        exact (relabelling_append_1XX1_append hvalid).equiv
      have h1 : (treblecrossGame ((u'.reverse ++ [false]) ++ [true, true, false])).Equiv
          (treblecrossGame u'.reverse) := by
        have hlist : (u'.reverse ++ [false]) ++ [true, true, false] =
            u'.reverse ++ [false, true, true, false] ++ [] := by simp
        rw [hlist]
        have hv1 : IsValidBoard (u'.reverse ++ [false, true, true, false] ++ []) := by
          rw [← hlist]; exact hsub.1
        have r1 := (relabelling_append_1XX1_append hv1).equiv
        have r2 : (treblecrossGame []).Equiv 0 := equiv_zero_of_isEmpty ⟨fun m ↦ Fin.elim0 m.1⟩
        exact r1.trans ((PGame.Equiv.refl _).add_congr r2 |>.trans (PGame.add_zero_equiv _))
      have hR : (treblecrossGame ((u'.reverse ++ [false]) ++ [true, true, false]) +
            treblecrossGame ([false, false, true] ++ v)).Equiv
          (treblecrossGame u'.reverse + treblecrossGame ([false, false, true] ++ v)) :=
        h1.add_congr (PGame.Equiv.refl _)
      exact hL.trans hR.symm
    · exfalso
      apply hsub.1
      rw [hasThreeInARow_iff]
      refine ⟨u'.reverse.length, by simp, ?_, ?_, ?_⟩ <;> simp

private theorem equiv_X3XX_match (w v : Board)
    (hvalid : ¬HasThreeInARow (w ++ [true, false, false, false, true, true] ++ v)) :
    (treblecrossGame (w ++ [true, false, false, false, true, true] ++ v)).Equiv
      (treblecrossGame (w ++ [true, false, false]) +
        treblecrossGame ([false, true, true] ++ v)) := by
  have hrevvalid : ¬HasThreeInARow (v.reverse ++ [true, true, false, false, false, true] ++
      w.reverse) := by
    have h1 := hasThreeInARow_reverse (w ++ [true, false, false, false, true, true] ++ v)
    simpa [List.append_assoc] using h1.mp.mt hvalid
  have heq := equiv_XX3X_match v.reverse w.reverse hrevvalid
  have hL : (treblecrossGame (w ++ [true, false, false, false, true, true] ++ v)).Equiv
      (treblecrossGame (v.reverse ++ [true, true, false, false, false, true] ++ w.reverse)) := by
    have hrev := equiv_reverse (w ++ [true, false, false, false, true, true] ++ v)
    simpa [List.append_assoc] using hrev.symm
  have hR1 : (treblecrossGame ([false, true, true] ++ v)).Equiv
      (treblecrossGame (v.reverse ++ [true, true, false])) := by
    simpa using (equiv_reverse ([false, true, true] ++ v)).symm
  have hR2 : (treblecrossGame (w ++ [true, false, false])).Equiv
      (treblecrossGame ([false, false, true] ++ w.reverse)) := by
    simpa using (equiv_reverse (w ++ [true, false, false])).symm
  have hcomm : (treblecrossGame (v.reverse ++ [true, true, false]) +
        treblecrossGame ([false, false, true] ++ w.reverse)).Equiv
      (treblecrossGame ([false, false, true] ++ w.reverse) +
        treblecrossGame (v.reverse ++ [true, true, false])) :=
    PGame.add_comm_equiv _ _
  exact hL.trans (heq.trans (hcomm.trans (hR2.symm.add_congr hR1.symm)))

private theorem equiv_append_X4X_append_aux (n : ℕ) :
    ∀ w v : Board, emptyCount w + emptyCount v ≤ n →
      IsValidBoard (w ++ [true, false, false, false, false, true] ++ v) →
      (treblecrossGame (w ++ [true, false, false, false, false, true] ++ v)).Equiv
        (treblecrossGame (w ++ [true, false, false]) +
          treblecrossGame ([false, false, true] ++ v)) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro w v hle hv
    have hsub : ¬HasThreeInARow (w ++ [true, false, false]) ∧
        ¬HasThreeInARow ([false, false, true] ++ v) := by
      rwa [isValidBoard_iff, hasThreeInARow_append_X4X_append, not_or] at hv
    refine equiv_add_of_step_matching ?_ ?_ ?_
    · intro m
      have hm := m.1.2
      simp only [List.length_append, List.length_cons, List.length_nil] at hm
      by_cases hlt : m.1.1 < w.length
      · have hw0 : w[m.1.1] = false := by
          have h0 : (w ++ [true, false, false, false, false, true] ++ v)[m.1.1] = false := m.2.1
          simp only [List.append_assoc] at h0
          rw [List.getElem_append_left hlt] at h0
          exact h0
        have hsetL : (w ++ [true, false, false, false, false, true] ++ v).set m.1.1 true =
            w.set m.1.1 true ++ [true, false, false, false, false, true] ++ v := by
          simp only [List.append_assoc, List.set_append, hlt, ↓reduceIte]
        have hset1 : (w ++ [true, false, false]).set m.1.1 true =
            w.set m.1.1 true ++ [true, false, false] := by
          simp only [List.set_append, hlt, ↓reduceIte]
        have hval : IsValidBoard
            (w.set m.1.1 true ++ [true, false, false, false, false, true] ++ v) := by
          rw [← hsetL]; exact m.2.2
        have hsub' := hval
        rw [isValidBoard_iff, hasThreeInARow_append_X4X_append, not_or] at hsub'
        refine Or.inl ⟨mkLegalMove m.1.1 (by simp; omega)
          (by rw [List.getElem_append_left hlt]; exact hw0)
          (by rw [hset1]; exact hsub'.1), ?_⟩
        simp only [mkLegalMove_val]
        rw [hsetL, hset1]
        have hlt_ec := emptyCount_set_true_lt ⟨m.1.1, hlt⟩ hw0
        dsimp only at hlt_ec
        exact ih (emptyCount (w.set m.1.1 true) + emptyCount v) (by omega)
          (w.set m.1.1 true) v le_rfl hval
      · by_cases hge : w.length + 6 ≤ m.1.1
        · let k := m.1.1 - (w.length + 6)
          have hklt : k < v.length := by omega
          have hv0 : v[k] = false := by
            have h0 : (w ++ [true, false, false, false, false, true] ++ v)[m.1.1] = false := m.2.1
            rw [getElem_append_mid_right m.1.2 (by simp; omega)] at h0
            convert h0 using 2
          have hsetL : (w ++ [true, false, false, false, false, true] ++ v).set m.1.1 true =
              w ++ [true, false, false, false, false, true] ++ v.set k true := by
            rw [set_append_mid_right w [true, false, false, false, false, true] v m.1.1
              (by simp; omega)]
            congr 2
          have hset2 : ([false, false, true] ++ v).set (k + 3) true =
              [false, false, true] ++ v.set k true := rfl
          have hval : IsValidBoard
              (w ++ [true, false, false, false, false, true] ++ v.set k true) := by
            rw [← hsetL]; exact m.2.2
          have hsub' := hval
          rw [isValidBoard_iff, hasThreeInARow_append_X4X_append, not_or] at hsub'
          refine Or.inr ⟨mkLegalMove (k + 3) (by simp; omega)
            (by simpa using hv0)
            (by rw [hset2]; exact hsub'.2), ?_⟩
          simp only [mkLegalMove_val]
          rw [hsetL, hset2]
          have hlt_ec := emptyCount_set_true_lt ⟨k, hklt⟩ hv0
          dsimp only at hlt_ec
          exact ih (emptyCount w + emptyCount (v.set k true)) (by omega)
            w (v.set k true) le_rfl hval
        · have hcase : m.1.1 = w.length ∨ m.1.1 = w.length + 1 ∨ m.1.1 = w.length + 2 ∨
              m.1.1 = w.length + 3 ∨ m.1.1 = w.length + 4 ∨ m.1.1 = w.length + 5 := by omega
          rcases hcase with heq | heq | heq | heq | heq | heq
          · exfalso
            have h1 := getElem_append_mid_at (w := w)
              (mid := [true, false, false, false, false, true]) (v := v) (k := 0) (by decide)
            have h0 : (w ++ [true, false, false, false, false, true] ++ v)[w.length + 0]'(by simp) =
                false := by
              simpa [heq] using m.2.1
            rw [h1] at h0; cases h0
          · have hsetL : (w ++ [true, false, false, false, false, true] ++ v).set
                (w.length + 1) true = w ++ [true, true, false, false, false, true] ++ v := by
              simp only [List.append_assoc, List.set_append,
                show ¬(w.length + 1 < w.length) by omega, ↓reduceIte]
              have h1 : w.length + 1 - w.length = 1 := by omega
              rw [h1]; rfl
            have hset1 : (w ++ [true, false, false]).set (w.length + 1) true =
                w ++ [true, true, false] := by
              simp only [List.set_append, show ¬(w.length + 1 < w.length) by omega, ↓reduceIte]
              have h1 : w.length + 1 - w.length = 1 := by omega
              rw [h1]; rfl
            have hval : ¬HasThreeInARow (w ++ [true, true, false, false, false, true] ++ v) := by
              have h2 := m.2.2
              change ¬HasThreeInARow
                ((w ++ [true, false, false, false, false, true] ++ v).set m.1.1 true) at h2
              rwa [heq, hsetL] at h2
            have hval1 : ¬HasThreeInARow (w ++ [true, true, false]) :=
              fun h ↦ hval ((hasThreeInARow_append_XX3X_append w v).mpr (Or.inl h))
            refine Or.inl ⟨mkLegalMove (w.length + 1) (by simp)
              (by rw [List.getElem_append_right (by omega)]; simp)
              (by rw [hset1]; exact hval1), ?_⟩
            simp only [mkLegalMove_val]
            rw [heq, hsetL, hset1]
            exact equiv_XX3X_match w v hval
          · have hsetL : (w ++ [true, false, false, false, false, true] ++ v).set
                (w.length + 2) true = w ++ [true, false, true, false, false, true] ++ v := by
              simp only [List.append_assoc, List.set_append,
                show ¬(w.length + 2 < w.length) by omega, ↓reduceIte]
              have h1 : w.length + 2 - w.length = 2 := by omega
              rw [h1]; rfl
            have hset1 : (w ++ [true, false, false]).set (w.length + 2) true =
                w ++ [true, false, true] := by
              simp only [List.set_append, show ¬(w.length + 2 < w.length) by omega, ↓reduceIte]
              have h1 : w.length + 2 - w.length = 2 := by omega
              rw [h1]; rfl
            have hval : ¬HasThreeInARow (w ++ [true, false, true, false, false, true] ++ v) := by
              have h2 := m.2.2
              change ¬HasThreeInARow
                ((w ++ [true, false, false, false, false, true] ++ v).set m.1.1 true) at h2
              rwa [heq, hsetL] at h2
            have hval1 : ¬HasThreeInARow (w ++ [true, false, true]) := by
              have hlist : w ++ [true, false, true, false, false, true] ++ v =
                  w ++ [true, false, true] ++ ([false, false, true] ++ v) := by simp
              rw [hlist, hasThreeInARow_append_X1X_append, not_or] at hval
              rw [hasThreeInARow_append_X1X]
              exact hval.1
            refine Or.inl ⟨mkLegalMove (w.length + 2) (by simp)
              (by rw [List.getElem_append_right (by omega)]; simp)
              (by rw [hset1]; exact hval1), ?_⟩
            simp only [mkLegalMove_val]
            rw [heq, hsetL, hset1]
            have hlist : w ++ [true, false, true, false, false, true] ++ v =
                w ++ [true, false, true] ++ ([false, false, true] ++ v) := by simp
            have hv' : IsValidBoard (w ++ [true, false, true] ++ ([false, false, true] ++ v)) := by
              rw [← hlist]; exact hval
            have rL : (treblecrossGame (w ++ [true, false, true] ++
                  ([false, false, true] ++ v))).Equiv
                (treblecrossGame (w ++ [true]) +
                  treblecrossGame ([true, false, false, true] ++ v)) := by
              simpa [List.append_assoc] using (relabelling_append_X1X_append hv').equiv
            have r1 : (treblecrossGame (w ++ [true, false, true])).Equiv
                (treblecrossGame (w ++ [true])) :=
              (relabelling_append_X1X w).equiv
            have r2 : (treblecrossGame ([true, false, false, true] ++ v)).Equiv
                (treblecrossGame ([false, false, true] ++ v)) :=
              (relabelling_X2X_append v).equiv
            rw [hlist]
            exact rL.trans (r1.symm.add_congr r2)
          · have hsetL : (w ++ [true, false, false, false, false, true] ++ v).set
                (w.length + 3) true = w ++ [true, false, false, true, false, true] ++ v := by
              simp only [List.append_assoc, List.set_append,
                show ¬(w.length + 3 < w.length) by omega, ↓reduceIte]
              have h1 : w.length + 3 - w.length = 3 := by omega
              rw [h1]; rfl
            have hset2 : ([false, false, true] ++ v).set 0 true = [true, false, true] ++ v := rfl
            have hval : ¬HasThreeInARow (w ++ [true, false, false, true, false, true] ++ v) := by
              have h2 := m.2.2
              change ¬HasThreeInARow
                ((w ++ [true, false, false, false, false, true] ++ v).set m.1.1 true) at h2
              rwa [heq, hsetL] at h2
            have hval2 : ¬HasThreeInARow ([true, false, true] ++ v) := by
              have hlist : w ++ [true, false, false, true, false, true] ++ v =
                  (w ++ [true, false, false]) ++ [true, false, true] ++ v := by simp
              rw [hlist, hasThreeInARow_append_X1X_append, not_or] at hval
              rw [hasThreeInARow_X1X_append]
              exact hval.2
            refine Or.inr ⟨mkLegalMove 0 (by simp) rfl (by rw [hset2]; exact hval2), ?_⟩
            simp only [mkLegalMove_val]
            rw [heq, hsetL, hset2]
            have hlist : w ++ [true, false, false, true, false, true] ++ v =
                (w ++ [true, false, false]) ++ [true, false, true] ++ v := by simp
            have hv' : IsValidBoard ((w ++ [true, false, false]) ++ [true, false, true] ++ v) := by
              rw [← hlist]; exact hval
            have rL : (treblecrossGame ((w ++ [true, false, false]) ++
                  [true, false, true] ++ v)).Equiv
                (treblecrossGame (w ++ [true, false, false, true]) +
                  treblecrossGame ([true] ++ v)) := by
              simpa [List.append_assoc] using (relabelling_append_X1X_append hv').equiv
            have r1 : (treblecrossGame (w ++ [true, false, false, true])).Equiv
                (treblecrossGame (w ++ [true, false, false])) :=
              (relabelling_append_X2X w).equiv
            have r2 : (treblecrossGame ([true, false, true] ++ v)).Equiv
                (treblecrossGame ([true] ++ v)) :=
              (relabelling_X1X_append v).equiv
            rw [hlist]
            exact rL.trans (r1.add_congr r2.symm)
          · have hsetL : (w ++ [true, false, false, false, false, true] ++ v).set
                (w.length + 4) true = w ++ [true, false, false, false, true, true] ++ v := by
              simp only [List.append_assoc, List.set_append,
                show ¬(w.length + 4 < w.length) by omega, ↓reduceIte]
              have h1 : w.length + 4 - w.length = 4 := by omega
              rw [h1]; rfl
            have hset2 : ([false, false, true] ++ v).set 1 true = [false, true, true] ++ v := rfl
            have hval : ¬HasThreeInARow (w ++ [true, false, false, false, true, true] ++ v) := by
              have h2 := m.2.2
              change ¬HasThreeInARow
                ((w ++ [true, false, false, false, false, true] ++ v).set m.1.1 true) at h2
              rwa [heq, hsetL] at h2
            have hval2 : ¬HasThreeInARow ([false, true, true] ++ v) :=
              fun h ↦ hval ((hasThreeInARow_append_X3XX_append w v).mpr (Or.inr h))
            refine Or.inr ⟨mkLegalMove 1 (by simp) rfl (by rw [hset2]; exact hval2), ?_⟩
            simp only [mkLegalMove_val]
            rw [heq, hsetL, hset2]
            exact equiv_X3XX_match w v hval
          · exfalso
            have h1 := getElem_append_mid_at (w := w)
              (mid := [true, false, false, false, false, true]) (v := v) (k := 5) (by decide)
            have h0 : (w ++ [true, false, false, false, false, true] ++ v)[w.length + 5]'(by simp) =
                false := by
              simpa [heq] using m.2.1
            rw [h1] at h0; cases h0
    · intro m₁
      have hm1 := m₁.1.2
      simp only [List.length_append, List.length_cons, List.length_nil] at hm1
      by_cases hlt : m₁.1.1 < w.length
      · have hw0 : w[m₁.1.1] = false := by
          have h0 : (w ++ [true, false, false])[m₁.1.1] = false := m₁.2.1
          rw [List.getElem_append_left hlt] at h0
          exact h0
        have hsetL : (w ++ [true, false, false, false, false, true] ++ v).set m₁.1.1 true =
            w.set m₁.1.1 true ++ [true, false, false, false, false, true] ++ v := by
          simp only [List.append_assoc, List.set_append, hlt, ↓reduceIte]
        have hset1 : (w ++ [true, false, false]).set m₁.1.1 true =
            w.set m₁.1.1 true ++ [true, false, false] := by
          simp only [List.set_append, hlt, ↓reduceIte]
        have hval : IsValidBoard
            (w.set m₁.1.1 true ++ [true, false, false, false, false, true] ++ v) := by
          rw [isValidBoard_iff, hasThreeInARow_append_X4X_append, not_or]
          refine ⟨?_, hsub.2⟩
          rw [← hset1]; exact m₁.2.2
        refine ⟨mkLegalMove m₁.1.1 (by simp; omega)
          (by simp only [List.append_assoc]; rw [List.getElem_append_left hlt]; exact hw0)
          (by rw [hsetL]; exact hval), ?_⟩
        simp only [mkLegalMove_val]
        rw [hsetL, hset1]
        have hlt_ec := emptyCount_set_true_lt ⟨m₁.1.1, hlt⟩ hw0
        dsimp only at hlt_ec
        exact (ih (emptyCount (w.set m₁.1.1 true) + emptyCount v) (by omega)
          (w.set m₁.1.1 true) v le_rfl hval).symm
      · have hcase : m₁.1.1 = w.length ∨ m₁.1.1 = w.length + 1 ∨ m₁.1.1 = w.length + 2 := by
          omega
        rcases hcase with heq | heq | heq
        · exfalso
          have h0 : (w ++ [true, false, false])[w.length]'(by simp) = false := by
            simpa [heq] using m₁.2.1
          rw [List.getElem_append_right (by omega)] at h0
          simp at h0
        · have hsetL : (w ++ [true, false, false, false, false, true] ++ v).set
              (w.length + 1) true = w ++ [true, true, false, false, false, true] ++ v := by
            simp only [List.append_assoc, List.set_append,
              show ¬(w.length + 1 < w.length) by omega, ↓reduceIte]
            have h1 : w.length + 1 - w.length = 1 := by omega
            rw [h1]; rfl
          have hset1 : (w ++ [true, false, false]).set m₁.1.1 true =
              w ++ [true, true, false] := by
            rw [heq]
            simp only [List.set_append, show ¬(w.length + 1 < w.length) by omega, ↓reduceIte]
            have h1 : w.length + 1 - w.length = 1 := by omega
            rw [h1]; rfl
          have hval : ¬HasThreeInARow (w ++ [true, true, false, false, false, true] ++ v) := by
            rw [hasThreeInARow_append_XX3X_append, not_or]
            refine ⟨?_, hsub.2⟩
            rw [← hset1]; exact m₁.2.2
          refine ⟨mkLegalMove (w.length + 1) (by simp)
            (by simp only [List.append_assoc]; rw [List.getElem_append_right (by omega)]; simp)
            (by rw [hsetL]; exact hval), ?_⟩
          simp only [mkLegalMove_val]
          rw [hsetL, hset1]
          exact (equiv_XX3X_match w v hval).symm
        · have hsetL : (w ++ [true, false, false, false, false, true] ++ v).set
              (w.length + 2) true = w ++ [true, false, true, false, false, true] ++ v := by
            simp only [List.append_assoc, List.set_append,
              show ¬(w.length + 2 < w.length) by omega, ↓reduceIte]
            have h1 : w.length + 2 - w.length = 2 := by omega
            rw [h1]; rfl
          have hset1 : (w ++ [true, false, false]).set m₁.1.1 true =
              w ++ [true, false, true] := by
            rw [heq]
            simp only [List.set_append, show ¬(w.length + 2 < w.length) by omega, ↓reduceIte]
            have h1 : w.length + 2 - w.length = 2 := by omega
            rw [h1]; rfl
          have hval : IsValidBoard
              (w ++ [true, false, true] ++ ([false, false, true] ++ v)) := by
            rw [isValidBoard_iff, hasThreeInARow_append_X1X_append, not_or]
            refine ⟨?_, ?_⟩
            · have h1 : ¬HasThreeInARow (w ++ [true, false, true]) := by
                rw [← hset1]; exact m₁.2.2
              rwa [hasThreeInARow_append_X1X] at h1
            · rw [show [true] ++ ([false, false, true] ++ v) =
                [true, false, false, true] ++ v from rfl, hasThreeInARow_X2X_append]
              exact hsub.2
          have hvalL : ¬HasThreeInARow
              (w ++ [true, false, true, false, false, true] ++ v) := by
            rw [show w ++ [true, false, true, false, false, true] ++ v =
              w ++ [true, false, true] ++ ([false, false, true] ++ v) by simp]
            exact hval
          refine ⟨mkLegalMove (w.length + 2) (by simp)
            (by simp only [List.append_assoc]; rw [List.getElem_append_right (by omega)]; simp)
            (by rw [hsetL]; exact hvalL), ?_⟩
          simp only [mkLegalMove_val]
          rw [hsetL, hset1]
          have hlist : w ++ [true, false, true, false, false, true] ++ v =
              w ++ [true, false, true] ++ ([false, false, true] ++ v) := by simp
          have rL : (treblecrossGame (w ++ [true, false, true] ++
                ([false, false, true] ++ v))).Equiv
              (treblecrossGame (w ++ [true]) +
                treblecrossGame ([true, false, false, true] ++ v)) := by
            simpa [List.append_assoc] using (relabelling_append_X1X_append hval).equiv
          have r1 : (treblecrossGame (w ++ [true, false, true])).Equiv
              (treblecrossGame (w ++ [true])) :=
            (relabelling_append_X1X w).equiv
          have r2 : (treblecrossGame ([true, false, false, true] ++ v)).Equiv
              (treblecrossGame ([false, false, true] ++ v)) :=
            (relabelling_X2X_append v).equiv
          rw [hlist]
          exact (r1.add_congr r2.symm).trans rL.symm
    · intro m₂
      have hm2 := m₂.1.2
      simp only [List.length_append, List.length_cons, List.length_nil] at hm2
      by_cases hlt : m₂.1.1 < 3
      · have hcase : m₂.1.1 = 0 ∨ m₂.1.1 = 1 ∨ m₂.1.1 = 2 := by omega
        rcases hcase with heq | heq | heq
        · have hsetL : (w ++ [true, false, false, false, false, true] ++ v).set
              (w.length + 3) true = w ++ [true, false, false, true, false, true] ++ v := by
            simp only [List.append_assoc, List.set_append,
              show ¬(w.length + 3 < w.length) by omega, ↓reduceIte]
            have h1 : w.length + 3 - w.length = 3 := by omega
            rw [h1]; rfl
          have hset2 : ([false, false, true] ++ v).set m₂.1.1 true =
              [true, false, true] ++ v := by
            rw [heq]; rfl
          have hval : IsValidBoard
              ((w ++ [true, false, false]) ++ [true, false, true] ++ v) := by
            rw [isValidBoard_iff, hasThreeInARow_append_X1X_append, not_or]
            refine ⟨?_, ?_⟩
            · rw [List.append_assoc,
                show [true, false, false] ++ [true] = [true, false, false, true] from rfl,
                hasThreeInARow_append_X2X]
              exact hsub.1
            · have h2 : ¬HasThreeInARow ([true, false, true] ++ v) := by
                rw [← hset2]; exact m₂.2.2
              rwa [hasThreeInARow_X1X_append] at h2
          have hvalL : ¬HasThreeInARow
              (w ++ [true, false, false, true, false, true] ++ v) := by
            rw [show w ++ [true, false, false, true, false, true] ++ v =
              (w ++ [true, false, false]) ++ [true, false, true] ++ v by simp]
            exact hval
          refine ⟨mkLegalMove (w.length + 3) (by simp)
            (by simp only [List.append_assoc]; rw [List.getElem_append_right (by omega)]; simp)
            (by rw [hsetL]; exact hvalL), ?_⟩
          simp only [mkLegalMove_val]
          rw [hsetL, hset2]
          have hlist : w ++ [true, false, false, true, false, true] ++ v =
              (w ++ [true, false, false]) ++ [true, false, true] ++ v := by simp
          have rL : (treblecrossGame ((w ++ [true, false, false]) ++
                [true, false, true] ++ v)).Equiv
              (treblecrossGame (w ++ [true, false, false, true]) +
                treblecrossGame ([true] ++ v)) := by
            simpa [List.append_assoc] using (relabelling_append_X1X_append hval).equiv
          have r1 : (treblecrossGame (w ++ [true, false, false, true])).Equiv
              (treblecrossGame (w ++ [true, false, false])) :=
            (relabelling_append_X2X w).equiv
          have r2 : (treblecrossGame ([true, false, true] ++ v)).Equiv
              (treblecrossGame ([true] ++ v)) :=
            (relabelling_X1X_append v).equiv
          rw [hlist]
          exact (r1.symm.add_congr r2).trans rL.symm
        · have hsetL : (w ++ [true, false, false, false, false, true] ++ v).set
              (w.length + 4) true = w ++ [true, false, false, false, true, true] ++ v := by
            simp only [List.append_assoc, List.set_append,
              show ¬(w.length + 4 < w.length) by omega, ↓reduceIte]
            have h1 : w.length + 4 - w.length = 4 := by omega
            rw [h1]; rfl
          have hset2 : ([false, false, true] ++ v).set m₂.1.1 true =
              [false, true, true] ++ v := by
            rw [heq]; rfl
          have hval : ¬HasThreeInARow
              (w ++ [true, false, false, false, true, true] ++ v) := by
            rw [hasThreeInARow_append_X3XX_append, not_or]
            refine ⟨hsub.1, ?_⟩
            rw [← hset2]; exact m₂.2.2
          refine ⟨mkLegalMove (w.length + 4) (by simp)
            (by simp only [List.append_assoc]; rw [List.getElem_append_right (by omega)]; simp)
            (by rw [hsetL]; exact hval), ?_⟩
          simp only [mkLegalMove_val]
          rw [hsetL, hset2]
          exact (equiv_X3XX_match w v hval).symm
        · exfalso
          have h0 := m₂.2.1
          simp [heq] at h0
      · let k := m₂.1.1 - 3
        have hk : m₂.1.1 = k + 3 := by omega
        have hklt : k < v.length := by omega
        have hv0 : v[k] = false := by
          have h0 : ([false, false, true] ++ v)[k + 3]'(by simp; omega) = false := by
            simpa [hk] using m₂.2.1
          exact h0
        have hsetL : (w ++ [true, false, false, false, false, true] ++ v).set
            (w.length + 6 + k) true =
            w ++ [true, false, false, false, false, true] ++ v.set k true := by
          rw [set_append_mid_right w [true, false, false, false, false, true] v _ (by simp)]
          congr 2; simp
        have hset2 : ([false, false, true] ++ v).set m₂.1.1 true =
            [false, false, true] ++ v.set k true := by
          rw [hk]; rfl
        have hval : IsValidBoard
            (w ++ [true, false, false, false, false, true] ++ v.set k true) := by
          rw [isValidBoard_iff, hasThreeInARow_append_X4X_append, not_or]
          refine ⟨hsub.1, ?_⟩
          rw [← hset2]; exact m₂.2.2
        refine ⟨mkLegalMove (w.length + 6 + k) (by simp; omega)
          (by
            rw [getElem_append_mid_right (by simp; omega) (by simp)]
            convert hv0 using 2; simp)
          (by rw [hsetL]; exact hval), ?_⟩
        simp only [mkLegalMove_val]
        rw [hsetL, hset2]
        have hlt_ec := emptyCount_set_true_lt ⟨k, hklt⟩ hv0
        dsimp only at hlt_ec
        exact (ih (emptyCount w + emptyCount (v.set k true)) (by omega)
          w (v.set k true) le_rfl hval).symm

/-- **Lemma `redrule3` (3)** (`reduce.tex`, line 42): `[w X 4 X v] ≃ [w X 2] + [2 X v]`. -/
theorem equiv_append_X4X_append {w v : Board}
    (hv : IsValidBoard (w ++ [true, false, false, false, false, true] ++ v)) :
    (treblecrossGame (w ++ [true, false, false, false, false, true] ++ v)).Equiv
      (treblecrossGame (w ++ [true, false, false]) +
        treblecrossGame ([false, false, true] ++ v)) :=
  equiv_append_X4X_append_aux (emptyCount w + emptyCount v) w v le_rfl hv

/-- **Lemma `redrule3`** (`reduce.tex`, lines 37–44): distance-2 and gap-4 simplifications. -/
theorem lemma_3_3 :
    (∀ w, (treblecrossGame ([true, false, false, true] ++ w)).Equiv
      (treblecrossGame ([false, false, true] ++ w))) ∧
    (∀ w, (treblecrossGame (w ++ [true, false, false, true])).Equiv
      (treblecrossGame (w ++ [true, false, false]))) ∧
    (∀ w v, IsValidBoard (w ++ [true, false, false, false, false, true] ++ v) →
      (treblecrossGame (w ++ [true, false, false, false, false, true] ++ v)).Equiv
        (treblecrossGame (w ++ [true, false, false]) +
          treblecrossGame ([false, false, true] ++ v))) :=
  ⟨fun w ↦ (relabelling_X2X_append w).equiv,
   fun w ↦ (relabelling_append_X2X w).equiv,
   fun _ _ hv ↦ equiv_append_X4X_append hv⟩

end Papers.arxiv_2604_16759
