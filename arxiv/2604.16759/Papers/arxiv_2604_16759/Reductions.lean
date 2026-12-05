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

public import «Papers».arxiv_2604_16759.GameUtils

/-!
# Board-Shortening Reduction Rules in Inverse Treblecross

This module formalizes Lemma 3.1 (`redrule`) from Section 3 (`reduce.tex`) of *A Weak Solution
of Inverse Treblecross* (`arXiv:2604.16759v2`), establishing structural `PGame.Relabelling` and
Conway equivalence for all six board-shortening templates:
- `[X 1 X w] = [X w]` (`relabelling_X1X_append`),
- `[w X 1 X] = [w X]` (`relabelling_append_X1X`),
- `[w X 1 X v] = [w X] \oplus [X v]` (`relabelling_append_X1X_append`),
- `[X X 1 w] = [w]` (`relabelling_XX1_append`),
- `[w 1 X X] = [w]` (`relabelling_append_1XX`),
- `[w 1 X X 1 v] = [w] \oplus [v]` (`relabelling_append_1XX1_append`).

## Main declarations

- `Papers.«arxiv-2604.16759».relabelling_X1X_append`,
  `Papers.«arxiv-2604.16759».relabelling_append_X1X`,
  `Papers.«arxiv-2604.16759».relabelling_append_X1X_append`,
  `Papers.«arxiv-2604.16759».relabelling_XX1_append`,
  `Papers.«arxiv-2604.16759».relabelling_append_1XX`,
  `Papers.«arxiv-2604.16759».relabelling_append_1XX1_append`: structural relabellings.
- `Papers.«arxiv-2604.16759».lemma_3_1`: bundled Conway equivalences for Lemma 3.1 (`redrule`).

## Source correspondence

- `reduce.tex` (Section 3, lines 7–26): Lemma 3.1 (`redrule`).
-/

public section

namespace Papers.arxiv_2604_16759

open SetTheory

/-! ### Lemma 3.1 (`redrule`): Board-Shortening Reduction Rules -/

private theorem move_X1X_ge_three {w : Board} (m : LegalMove ([true, false, true] ++ w)) :
    3 ≤ m.1.1 := by
  by_contra hlt
  have hcase : m.1.1 = 0 ∨ m.1.1 = 1 ∨ m.1.1 = 2 := by omega
  rcases hcase with hm | hm | hm
  · have h0 : ([true, false, true] ++ w)[0] = false := by simpa [hm] using m.2.1
    cases h0
  · apply m.2.2
    change HasThreeInARow (([true, false, true] ++ w).set m.1.1 true)
    rw [hm, hasThreeInARow_iff]
    exact ⟨0, by simp, rfl, rfl, rfl⟩
  · have h0 : ([true, false, true] ++ w)[2] = false := by simpa [hm] using m.2.1
    cases h0

private theorem move_X1X_pos_rhs {w : Board} (m : LegalMove ([true] ++ w)) :
    1 ≤ m.1.1 := by
  by_contra hlt
  have hm : m.1.1 = 0 := by omega
  have h0 : ([true] ++ w)[0] = false := by simpa [hm] using m.2.1
  cases h0

private def moveEquiv_X1X_append (w : Board) :
    LegalMove ([true, false, true] ++ w) ≃ LegalMove ([true] ++ w) where
  toFun m :=
    have h3 := move_X1X_ge_three m
    have hm : m.1.1 < 3 + w.length := by have h := m.1.2; simp at h; omega
    let k := m.1.1 - 3
    have hk : m.1.1 = k + 3 := by omega
    mkLegalMove (k + 1) (by simp; omega)
      (by
        have h0 : ([true, false, true] ++ w)[k + 3]'(by simp; omega) = false := by
          simpa [hk] using m.2.1
        exact h0)
      (by
        intro h3'
        apply m.2.2
        change HasThreeInARow (([true, false, true] ++ w).set m.1.1 true)
        rw [hk, show ([true, false, true] ++ w).set (k + 3) true =
          [true, false, true] ++ w.set k true from rfl, hasThreeInARow_X1X_append]
        exact h3')
  invFun m :=
    have h1 := move_X1X_pos_rhs m
    have hm : m.1.1 < 1 + w.length := by have h := m.1.2; simp at h; omega
    let k := m.1.1 - 1
    have hk : m.1.1 = k + 1 := by omega
    mkLegalMove (k + 3) (by simp; omega)
      (by
        have h0 : ([true] ++ w)[k + 1]'(by simp; omega) = false := by
          simpa [hk] using m.2.1
        exact h0)
      (by
        intro h3'
        apply m.2.2
        change HasThreeInARow (([true] ++ w).set m.1.1 true)
        rw [show ([true, false, true] ++ w).set (k + 3) true =
          [true, false, true] ++ w.set k true from rfl, hasThreeInARow_X1X_append] at h3'
        rw [hk]
        exact h3')
  left_inv m := by
    have h3 := move_X1X_ge_three m
    apply Subtype.ext; apply Fin.ext; dsimp [mkLegalMove]; omega
  right_inv m := by
    have h1 := move_X1X_pos_rhs m
    apply Subtype.ext; apply Fin.ext; dsimp [mkLegalMove]; omega

/-- **Lemma 3.1 (1)** (`redrule`): `[X 1 X w] ≃ᵣ [X w]`. -/
noncomputable def relabelling_X1X_append (w : Board) :
    PGame.Relabelling (treblecrossGame ([true, false, true] ++ w))
      (treblecrossGame ([true] ++ w)) :=
  relabelling_of_moveEquiv (fun b ↦ [true, false, true] ++ b) (fun b ↦ [true] ++ b)
    moveEquiv_X1X_append
    (fun b m ↦ by
      have h3 := move_X1X_ge_three m
      have hm : m.1.1 < 3 + b.length := by have h := m.1.2; simp at h; omega
      let k := m.1.1 - 3
      have hk : m.1.1 = k + 3 := by omega
      have hb0 : b[k] = false := by
        have h0 : ([true, false, true] ++ b)[k + 3]'(by simp; omega) = false := by
          simpa [hk] using m.2.1
        exact h0
      have hlt := emptyCount_set_true_lt ⟨k, by omega⟩ hb0
      dsimp only at hlt
      refine ⟨b.set k true, ?_, ?_, ?_⟩
      · simp only [emptyCount_append]; omega
      · rw [hk]; rfl
      · rfl) w

/-- **Lemma 3.1 (2)** (`redrule`): `[w X 1 X] ≃ᵣ [w X]`. -/
noncomputable def relabelling_append_X1X (w : Board) :
    PGame.Relabelling (treblecrossGame (w ++ [true, false, true]))
      (treblecrossGame (w ++ [true])) := by
  have hrev1 : (w ++ [true, false, true]).reverse = [true, false, true] ++ w.reverse := by simp
  have hrev2 : (w ++ [true]).reverse = [true] ++ w.reverse := by simp
  refine (relabelling_reverse (w ++ [true, false, true])).symm.trans ?_
  rw [hrev1]
  refine (relabelling_X1X_append w.reverse).trans ?_
  rw [← hrev2]
  exact relabelling_reverse (w ++ [true])

private theorem move_append_X1X_append_cases {w v : Board}
    (m : LegalMove (w ++ [true, false, true] ++ v)) :
    m.1.1 < w.length ∨ w.length + 2 < m.1.1 := by
  by_contra h
  have hrange : m.1.1 = w.length ∨ m.1.1 = w.length + 1 ∨ m.1.1 = w.length + 2 := by omega
  rcases hrange with heq | heq | heq
  · have h1 := getElem_append_mid_at (w := w) (mid := [true, false, true]) (v := v)
      (k := 0) (by decide)
    have h0 : (w ++ [true, false, true] ++ v)[w.length + 0]'(by simp) = false := by
      simpa [heq] using m.2.1
    rw [h1] at h0; cases h0
  · apply m.2.2
    change HasThreeInARow ((w ++ [true, false, true] ++ v).set m.1.1 true)
    rw [hasThreeInARow_iff]
    refine ⟨w.length, by simp, ?_, ?_, ?_⟩
    · rw [List.getElem_set_ne (by omega)]
      exact getElem_append_mid_at (mid := [true, false, true]) (k := 0) (by decide)
    · simp only [List.getElem_set, heq, ↓reduceIte]
    · rw [List.getElem_set_ne (by omega)]
      exact getElem_append_mid_at (mid := [true, false, true]) (k := 2) (by decide)
  · have h1 := getElem_append_mid_at (w := w) (mid := [true, false, true]) (v := v)
      (k := 2) (by decide)
    have h0 : (w ++ [true, false, true] ++ v)[w.length + 2]'(by simp) = false := by
      simpa [heq] using m.2.1
    rw [h1] at h0; cases h0

private theorem move_append_true_lt {w : Board} (m : LegalMove (w ++ [true])) :
    m.1.1 < w.length := by
  by_contra hge
  have hm := m.1.2
  have heq : m.1.1 = w.length := by simp at hm; omega
  have h0 : (w ++ [true])[w.length]'(by simp) = false := by
    simpa [heq] using m.2.1
  simp at h0

private def moveEquiv_append_X1X_append (w v : Board)
    (hv : IsValidBoard (w ++ [true, false, true] ++ v)) :
    LegalMove (w ++ [true, false, true] ++ v) ≃
      LegalMove (w ++ [true]) ⊕ LegalMove ([true] ++ v) where
  toFun m :=
    if hlt : m.1.1 < w.length then
      Sum.inl (mkLegalMove m.1.1 (by simp; omega)
        (by
          have h0 : (w ++ [true, false, true] ++ v)[m.1.1] = false := m.2.1
          simp only [List.append_assoc, List.getElem_append_left hlt] at h0
          rw [List.getElem_append_left hlt]
          exact h0)
        (by
          intro h3
          apply m.2.2
          change HasThreeInARow ((w ++ [true, false, true] ++ v).set m.1.1 true)
          have hset : (w ++ [true, false, true] ++ v).set m.1.1 true =
              w.set m.1.1 true ++ [true, false, true] ++ v := by
            simp only [List.append_assoc, List.set_append, hlt, ↓reduceIte]
          rw [hset, hasThreeInARow_append_X1X_append]
          have hset' : (w ++ [true]).set m.1.1 true = w.set m.1.1 true ++ [true] := by
            simp only [List.set_append, hlt, ↓reduceIte]
          rw [hset'] at h3
          exact Or.inl h3))
    else
      have hgt : w.length + 2 < m.1.1 :=
        (move_append_X1X_append_cases m).resolve_left hlt
      have hm : m.1.1 < w.length + 3 + v.length := by have h := m.1.2; simp at h; omega
      let k := m.1.1 - (w.length + 3)
      Sum.inr (mkLegalMove (k + 1) (by simp; omega)
        (by
          have h0 : (w ++ [true, false, true] ++ v)[m.1.1] = false := m.2.1
          rw [getElem_append_mid_right m.1.2 (by simp; omega)] at h0
          exact h0)
        (by
          intro h3
          apply m.2.2
          change HasThreeInARow ((w ++ [true, false, true] ++ v).set m.1.1 true)
          have hset1 : (w ++ [true, false, true] ++ v).set m.1.1 true =
              w ++ [true, false, true] ++ v.set k true := by
            rw [set_append_mid_right w [true, false, true] v m.1.1 (by simp; omega)]
            rfl
          rw [hset1, hasThreeInARow_append_X1X_append]
          exact Or.inr h3))
  invFun s :=
    have hv' : ¬HasThreeInARow (w ++ [true]) ∧ ¬HasThreeInARow ([true] ++ v) := by
      rw [isValidBoard_iff, hasThreeInARow_append_X1X_append, not_or] at hv
      exact hv
    match s with
    | Sum.inl m₁ =>
      have hlt : m₁.1.1 < w.length := move_append_true_lt m₁
      mkLegalMove m₁.1.1 (by simp; omega)
        (by
          have h0 : (w ++ [true])[m₁.1.1] = false := m₁.2.1
          rw [List.getElem_append_left hlt] at h0
          simp only [List.append_assoc, List.getElem_append_left hlt]
          exact h0)
        (by
          intro h3
          have hset1 : (w ++ [true, false, true] ++ v).set m₁.1.1 true =
              w.set m₁.1.1 true ++ [true, false, true] ++ v := by
            simp only [List.append_assoc, List.set_append, hlt, ↓reduceIte]
          have hset2 : (w ++ [true]).set m₁.1.1 true = w.set m₁.1.1 true ++ [true] := by
            simp only [List.set_append, hlt, ↓reduceIte]
          rw [hset1, hasThreeInARow_append_X1X_append] at h3
          rcases h3 with h3 | h3
          · rw [← hset2] at h3; exact m₁.2.2 h3
          · exact hv'.2 h3)
    | Sum.inr m₂ =>
      have h1 := move_X1X_pos_rhs m₂
      have hm : m₂.1.1 < 1 + v.length := by have h := m₂.1.2; simp at h; omega
      let k := m₂.1.1 - 1
      have hk : m₂.1.1 = k + 1 := by omega
      mkLegalMove (w.length + 3 + k) (by simp; omega)
        (by
          rw [getElem_append_mid_right (by simp; omega) (by simp)]
          have hv0 : v[k]'(by omega) = false := by
            have h0 : ([true] ++ v)[k + 1]'(by simp; omega) = false := by
              simpa [hk] using m₂.2.1
            exact h0
          convert hv0 using 2
          simp)
        (by
          intro h3
          have hset1 : (w ++ [true, false, true] ++ v).set (w.length + 3 + k) true =
              w ++ [true, false, true] ++ v.set k true := by
            rw [set_append_mid_right w [true, false, true] v _ (by simp)]
            congr 2; simp
          have hset2 : ([true] ++ v).set m₂.1.1 true = [true] ++ v.set k true := by
            rw [hk]; rfl
          rw [hset1, hasThreeInARow_append_X1X_append] at h3
          rcases h3 with h3 | h3
          · exact hv'.1 h3
          · rw [← hset2] at h3; exact m₂.2.2 h3)
  left_inv m := by
    apply Subtype.ext; apply Fin.ext
    by_cases hlt : m.1.1 < w.length
    · dsimp [mkLegalMove]; simp only [hlt, ↓reduceDIte]
    · have hgt : w.length + 2 < m.1.1 := (move_append_X1X_append_cases m).resolve_left hlt
      dsimp [mkLegalMove]; simp only [hlt, ↓reduceDIte]; dsimp [mkLegalMove]; omega
  right_inv s := by
    rcases s with m₁ | m₂
    · have hlt := move_append_true_lt m₁
      dsimp [mkLegalMove]
      simp only [hlt, ↓reduceDIte]
      congr 1
    · have h1 := move_X1X_pos_rhs m₂
      have hnot : ¬(w.length + 3 + (m₂.1.1 - 1) < w.length) := by omega
      dsimp [mkLegalMove]
      simp only [hnot, ↓reduceDIte]
      congr 1; apply Subtype.ext; apply Fin.ext; dsimp [mkLegalMove]; omega

/-- **Lemma 3.1 (3)** (`redrule`): `[w X 1 X v] ≃ᵣ [w X] + [X v]`. -/
noncomputable def relabelling_append_X1X_append {w v : Board}
    (hv : IsValidBoard (w ++ [true, false, true] ++ v)) :
    PGame.Relabelling (treblecrossGame (w ++ [true, false, true] ++ v))
      (treblecrossGame (w ++ [true]) + treblecrossGame ([true] ++ v)) :=
  relabelling_add_of_moveEquiv_valid
    (fun a b ↦ a ++ [true, false, true] ++ b) (fun a ↦ a ++ [true]) (fun b ↦ [true] ++ b)
    moveEquiv_append_X1X_append
    (fun a b hvab m m₁ hem ↦ by
      by_cases hlt : m.1.1 < a.length
      · have hm1 : m₁.1.1 = m.1.1 := by
          simp only [moveEquiv_append_X1X_append, Equiv.coe_fn_mk, hlt, ↓reduceDIte] at hem
          injection hem with h'
          exact (congrArg (fun x : LegalMove (a ++ [true]) ↦ x.1.1) h').symm
        have ha0 : a[m.1.1] = false := by
          have h0 : (a ++ [true, false, true] ++ b)[m.1.1] = false := m.2.1
          simp only [List.append_assoc, List.getElem_append_left hlt] at h0
          exact h0
        have hlt' := emptyCount_set_true_lt ⟨m.1.1, hlt⟩ ha0
        dsimp only at hlt'
        refine ⟨a.set m.1.1 true, ?_, ?_, ?_, ?_⟩
        · have hset : (a ++ [true, false, true] ++ b).set m.1.1 true =
              a.set m.1.1 true ++ [true, false, true] ++ b := by
            simp only [List.append_assoc, List.set_append, hlt, ↓reduceIte]
          rw [← hset]; exact m.2.2
        · simp only [emptyCount_append]; omega
        · simp only [List.append_assoc, List.set_append, hlt, ↓reduceIte]
        · rw [hm1]; simp only [List.set_append, hlt, ↓reduceIte]
      · exfalso
        simp only [moveEquiv_append_X1X_append, Equiv.coe_fn_mk, hlt, ↓reduceDIte] at hem
        cases hem)
    (fun a b hvab m m₂ hem ↦ by
      by_cases hlt : m.1.1 < a.length
      · exfalso
        simp only [moveEquiv_append_X1X_append, Equiv.coe_fn_mk, hlt, ↓reduceDIte] at hem
        cases hem
      · have hgt : a.length + 2 < m.1.1 := (move_append_X1X_append_cases m).resolve_left hlt
        have hm : m.1.1 < a.length + 3 + b.length := by have h := m.1.2; simp at h; omega
        let k := m.1.1 - (a.length + 3)
        have hklt : k < b.length := by omega
        have hm2 : m₂.1.1 = k + 1 := by
          simp only [moveEquiv_append_X1X_append, Equiv.coe_fn_mk, hlt, ↓reduceDIte] at hem
          injection hem with h'
          exact (congrArg (fun x : LegalMove ([true] ++ b) ↦ x.1.1) h').symm
        have hb0 : b[k] = false := by
          have h0 : (a ++ [true, false, true] ++ b)[m.1.1] = false := m.2.1
          rw [getElem_append_mid_right m.1.2 (by simp; omega)] at h0
          exact h0
        have hlt' := emptyCount_set_true_lt ⟨k, hklt⟩ hb0
        dsimp only at hlt'
        refine ⟨b.set k true, ?_, ?_, ?_, ?_⟩
        · have hset : (a ++ [true, false, true] ++ b).set m.1.1 true =
              a ++ [true, false, true] ++ b.set k true := by
            rw [set_append_mid_right a [true, false, true] b m.1.1 (by simp; omega)]
            rfl
          rw [← hset]; exact m.2.2
        · simp only [emptyCount_append]; omega
        · rw [set_append_mid_right a [true, false, true] b m.1.1 (by simp; omega)]
          rfl
        · rw [hm2]; rfl) hv

private theorem move_XX1_ge_three {w : Board} (m : LegalMove ([true, true, false] ++ w)) :
    3 ≤ m.1.1 := by
  by_contra hlt
  have hcase : m.1.1 = 0 ∨ m.1.1 = 1 ∨ m.1.1 = 2 := by omega
  rcases hcase with hm | hm | hm
  · have h0 : ([true, true, false] ++ w)[0] = false := by simpa [hm] using m.2.1
    cases h0
  · have h0 : ([true, true, false] ++ w)[1] = false := by simpa [hm] using m.2.1
    cases h0
  · apply m.2.2
    change HasThreeInARow (([true, true, false] ++ w).set m.1.1 true)
    rw [hm, hasThreeInARow_iff]
    exact ⟨0, by simp, rfl, rfl, rfl⟩

private def moveEquiv_XX1_append (w : Board) :
    LegalMove ([true, true, false] ++ w) ≃ LegalMove w where
  toFun m :=
    have h3 := move_XX1_ge_three m
    have hm : m.1.1 < 3 + w.length := by have h := m.1.2; simp at h; omega
    let k := m.1.1 - 3
    have hk : m.1.1 = k + 3 := by omega
    mkLegalMove k (by omega)
      (by
        have h0 : ([true, true, false] ++ w)[k + 3]'(by simp; omega) = false := by
          simpa [hk] using m.2.1
        exact h0)
      (by
        intro h3'
        apply m.2.2
        change HasThreeInARow (([true, true, false] ++ w).set m.1.1 true)
        rw [hk, show ([true, true, false] ++ w).set (k + 3) true =
          [true, true, false] ++ w.set k true from rfl, hasThreeInARow_XX1_append]
        exact h3')
  invFun m :=
    mkLegalMove (m.1.1 + 3) (by simp)
      (by simpa using m.2.1)
      (by
        intro h3'
        apply m.2.2
        change HasThreeInARow (w.set m.1.1 true)
        rw [show ([true, true, false] ++ w).set (m.1.1 + 3) true =
          [true, true, false] ++ w.set m.1.1 true from rfl, hasThreeInARow_XX1_append] at h3'
        exact h3')
  left_inv m := by
    have h3 := move_XX1_ge_three m
    apply Subtype.ext; apply Fin.ext; dsimp [mkLegalMove]; omega
  right_inv m := by
    apply Subtype.ext; apply Fin.ext; dsimp [mkLegalMove]; omega

/-- **Lemma 3.1 (4)** (`redrule`): `[X X 1 w] ≃ᵣ [w]`. -/
noncomputable def relabelling_XX1_append (w : Board) :
    PGame.Relabelling (treblecrossGame ([true, true, false] ++ w)) (treblecrossGame w) :=
  relabelling_of_moveEquiv (fun b ↦ [true, true, false] ++ b) id
    moveEquiv_XX1_append
    (fun b m ↦ by
      have h3 := move_XX1_ge_three m
      have hm : m.1.1 < 3 + b.length := by have h := m.1.2; simp at h; omega
      let k := m.1.1 - 3
      have hk : m.1.1 = k + 3 := by omega
      have hb0 : b[k] = false := by
        have h0 : ([true, true, false] ++ b)[k + 3]'(by simp; omega) = false := by
          simpa [hk] using m.2.1
        exact h0
      have hlt := emptyCount_set_true_lt ⟨k, by omega⟩ hb0
      dsimp only at hlt
      refine ⟨b.set k true, ?_, ?_, ?_⟩
      · simp only [emptyCount_append]; omega
      · rw [hk]; rfl
      · rfl) w

/-- **Lemma 3.1 (5)** (`redrule`): `[w 1 X X] ≃ᵣ [w]`. -/
noncomputable def relabelling_append_1XX (w : Board) :
    PGame.Relabelling (treblecrossGame (w ++ [false, true, true])) (treblecrossGame w) := by
  have hrev1 : (w ++ [false, true, true]).reverse = [true, true, false] ++ w.reverse := by simp
  refine (relabelling_reverse (w ++ [false, true, true])).symm.trans ?_
  rw [hrev1]
  exact (relabelling_XX1_append w.reverse).trans (relabelling_reverse w)

private theorem move_append_1XX1_append_cases {w v : Board}
    (m : LegalMove (w ++ [false, true, true, false] ++ v)) :
    m.1.1 < w.length ∨ w.length + 3 < m.1.1 := by
  by_contra h
  have hrange : m.1.1 = w.length ∨ m.1.1 = w.length + 1 ∨
      m.1.1 = w.length + 2 ∨ m.1.1 = w.length + 3 := by omega
  rcases hrange with heq | heq | heq | heq
  · apply m.2.2
    change HasThreeInARow ((w ++ [false, true, true, false] ++ v).set m.1.1 true)
    rw [hasThreeInARow_iff]
    refine ⟨w.length, by simp, ?_, ?_, ?_⟩
    · simp only [List.getElem_set, heq, ↓reduceIte]
    · rw [List.getElem_set_ne (by omega)]
      exact getElem_append_mid_at (mid := [false, true, true, false]) (k := 1) (by decide)
    · rw [List.getElem_set_ne (by omega)]
      exact getElem_append_mid_at (mid := [false, true, true, false]) (k := 2) (by decide)
  · have h1 := getElem_append_mid_at (w := w) (mid := [false, true, true, false]) (v := v)
      (k := 1) (by decide)
    have h0 : (w ++ [false, true, true, false] ++ v)[w.length + 1]'(by simp) = false := by
      simpa [heq] using m.2.1
    rw [h1] at h0; cases h0
  · have h1 := getElem_append_mid_at (w := w) (mid := [false, true, true, false]) (v := v)
      (k := 2) (by decide)
    have h0 : (w ++ [false, true, true, false] ++ v)[w.length + 2]'(by simp) = false := by
      simpa [heq] using m.2.1
    rw [h1] at h0; cases h0
  · apply m.2.2
    change HasThreeInARow ((w ++ [false, true, true, false] ++ v).set m.1.1 true)
    rw [hasThreeInARow_iff]
    refine ⟨w.length + 1, by simp; omega, ?_, ?_, ?_⟩
    · rw [List.getElem_set_ne (by omega)]
      exact getElem_append_mid_at (mid := [false, true, true, false]) (k := 1) (by decide)
    · rw [List.getElem_set_ne (by omega)]
      exact getElem_append_mid_at (mid := [false, true, true, false]) (k := 2) (by decide)
    · simp only [List.getElem_set, show m.1.1 = w.length + 1 + 2 by omega, ↓reduceIte]

private def moveEquiv_append_1XX1_append (w v : Board)
    (hv : IsValidBoard (w ++ [false, true, true, false] ++ v)) :
    LegalMove (w ++ [false, true, true, false] ++ v) ≃ LegalMove w ⊕ LegalMove v where
  toFun m :=
    if hlt : m.1.1 < w.length then
      Sum.inl (mkLegalMove m.1.1 hlt
        (by
          have h0 : (w ++ [false, true, true, false] ++ v)[m.1.1] = false := m.2.1
          simp only [List.append_assoc, List.getElem_append_left hlt] at h0
          exact h0)
        (by
          intro h3
          apply m.2.2
          change HasThreeInARow ((w ++ [false, true, true, false] ++ v).set m.1.1 true)
          have hset : (w ++ [false, true, true, false] ++ v).set m.1.1 true =
              w.set m.1.1 true ++ [false, true, true, false] ++ v := by
            simp only [List.append_assoc, List.set_append, hlt, ↓reduceIte]
          rw [hset, hasThreeInARow_append_1XX1_append]
          exact Or.inl h3))
    else
      have hgt : w.length + 3 < m.1.1 :=
        (move_append_1XX1_append_cases m).resolve_left hlt
      have hm : m.1.1 < w.length + 4 + v.length := by have h := m.1.2; simp at h; omega
      Sum.inr (mkLegalMove (m.1.1 - (w.length + 4)) (by omega)
        (by
          have h0 : (w ++ [false, true, true, false] ++ v)[m.1.1] = false := m.2.1
          rw [getElem_append_mid_right m.1.2 (by simp; omega)] at h0
          exact h0)
        (by
          intro h3
          apply m.2.2
          change HasThreeInARow ((w ++ [false, true, true, false] ++ v).set m.1.1 true)
          have hset1 : (w ++ [false, true, true, false] ++ v).set m.1.1 true =
              w ++ [false, true, true, false] ++ v.set (m.1.1 - (w.length + 4)) true := by
            rw [set_append_mid_right w [false, true, true, false] v m.1.1 (by simp; omega)]
            rfl
          rw [hset1, hasThreeInARow_append_1XX1_append]
          exact Or.inr h3))
  invFun s :=
    have hv' : ¬HasThreeInARow w ∧ ¬HasThreeInARow v := by
      rw [isValidBoard_iff, hasThreeInARow_append_1XX1_append, not_or] at hv
      exact hv
    match s with
    | Sum.inl m₁ =>
      have hm1 : m₁.1.1 < w.length := m₁.1.2
      mkLegalMove m₁.1.1 (by simp; omega)
        (by
          have h0 : w[m₁.1.1] = false := m₁.2.1
          simp only [List.append_assoc, List.getElem_append_left hm1]
          exact h0)
        (by
          intro h3
          have hset : (w ++ [false, true, true, false] ++ v).set m₁.1.1 true =
              w.set m₁.1.1 true ++ [false, true, true, false] ++ v := by
            simp only [List.append_assoc, List.set_append, hm1, ↓reduceIte]
          rw [hset, hasThreeInARow_append_1XX1_append] at h3
          rcases h3 with h3 | h3
          · exact m₁.2.2 h3
          · exact hv'.2 h3)
    | Sum.inr m₂ =>
      mkLegalMove (w.length + 4 + m₂.1.1) (by have h := m₂.1.2; simp; omega)
        (by
          rw [getElem_append_mid_right (by have h := m₂.1.2; simp; omega) (by simp)]
          convert m₂.2.1 using 2
          simp)
        (by
          intro h3
          have hset1 : (w ++ [false, true, true, false] ++ v).set (w.length + 4 + m₂.1.1) true =
              w ++ [false, true, true, false] ++ v.set m₂.1.1 true := by
            rw [set_append_mid_right w [false, true, true, false] v _ (by simp)]
            congr 2; simp
          rw [hset1, hasThreeInARow_append_1XX1_append] at h3
          rcases h3 with h3 | h3
          · exact hv'.1 h3
          · exact m₂.2.2 h3)
  left_inv m := by
    apply Subtype.ext; apply Fin.ext
    by_cases hlt : m.1.1 < w.length
    · dsimp [mkLegalMove]; simp only [hlt, ↓reduceDIte]
    · have hgt : w.length + 3 < m.1.1 := (move_append_1XX1_append_cases m).resolve_left hlt
      dsimp [mkLegalMove]; simp only [hlt, ↓reduceDIte]; omega
  right_inv s := by
    rcases s with m₁ | m₂
    · dsimp [mkLegalMove]
      simp only [m₁.1.2, ↓reduceDIte]
      congr 1
    · have hnot : ¬(w.length + 4 + m₂.1.1 < w.length) := by omega
      dsimp [mkLegalMove]
      simp only [hnot, ↓reduceDIte]
      congr 1; apply Subtype.ext; apply Fin.ext; dsimp [mkLegalMove]; omega

/-- **Lemma 3.1 (6)** (`redrule`): `[w 1 X X 1 v] ≃ᵣ [w] + [v]`. -/
noncomputable def relabelling_append_1XX1_append {w v : Board}
    (hv : IsValidBoard (w ++ [false, true, true, false] ++ v)) :
    PGame.Relabelling (treblecrossGame (w ++ [false, true, true, false] ++ v))
      (treblecrossGame w + treblecrossGame v) :=
  relabelling_add_of_moveEquiv_valid
    (fun a b ↦ a ++ [false, true, true, false] ++ b) id id
    moveEquiv_append_1XX1_append
    (fun a b hvab m m₁ hem ↦ by
      by_cases hlt : m.1.1 < a.length
      · have hm1 : m₁.1.1 = m.1.1 := by
          simp only [moveEquiv_append_1XX1_append, Equiv.coe_fn_mk, hlt, ↓reduceDIte] at hem
          injection hem with h'
          exact (congrArg (fun x : LegalMove a ↦ x.1.1) h').symm
        have ha0 : a[m.1.1] = false := by
          have h0 : (a ++ [false, true, true, false] ++ b)[m.1.1] = false := m.2.1
          simp only [List.append_assoc, List.getElem_append_left hlt] at h0
          exact h0
        have hlt' := emptyCount_set_true_lt ⟨m.1.1, hlt⟩ ha0
        dsimp only at hlt'
        refine ⟨a.set m.1.1 true, ?_, ?_, ?_, ?_⟩
        · have hset : (a ++ [false, true, true, false] ++ b).set m.1.1 true =
              a.set m.1.1 true ++ [false, true, true, false] ++ b := by
            simp only [List.append_assoc, List.set_append, hlt, ↓reduceIte]
          rw [← hset]; exact m.2.2
        · simp only [emptyCount_append]; omega
        · simp only [List.append_assoc, List.set_append, hlt, ↓reduceIte]
        · rw [hm1]; rfl
      · exfalso
        simp only [moveEquiv_append_1XX1_append, Equiv.coe_fn_mk, hlt, ↓reduceDIte] at hem
        cases hem)
    (fun a b hvab m m₂ hem ↦ by
      by_cases hlt : m.1.1 < a.length
      · exfalso
        simp only [moveEquiv_append_1XX1_append, Equiv.coe_fn_mk, hlt, ↓reduceDIte] at hem
        cases hem
      · have hgt : a.length + 3 < m.1.1 := (move_append_1XX1_append_cases m).resolve_left hlt
        have hm : m.1.1 < a.length + 4 + b.length := by have h := m.1.2; simp at h; omega
        let k := m.1.1 - (a.length + 4)
        have hklt : k < b.length := by omega
        have hm2 : m₂.1.1 = k := by
          simp only [moveEquiv_append_1XX1_append, Equiv.coe_fn_mk, hlt, ↓reduceDIte] at hem
          injection hem with h'
          exact (congrArg (fun x : LegalMove b ↦ x.1.1) h').symm
        have hb0 : b[k] = false := by
          have h0 : (a ++ [false, true, true, false] ++ b)[m.1.1] = false := m.2.1
          rw [getElem_append_mid_right m.1.2 (by simp; omega)] at h0
          exact h0
        have hlt' := emptyCount_set_true_lt ⟨k, hklt⟩ hb0
        dsimp only at hlt'
        refine ⟨b.set k true, ?_, ?_, ?_, ?_⟩
        · have hset : (a ++ [false, true, true, false] ++ b).set m.1.1 true =
              a ++ [false, true, true, false] ++ b.set k true := by
            rw [set_append_mid_right a [false, true, true, false] b m.1.1 (by simp; omega)]
            rfl
          rw [← hset]; exact m.2.2
        · simp only [emptyCount_append]; omega
        · rw [set_append_mid_right a [false, true, true, false] b m.1.1 (by simp; omega)]
          rfl
        · rw [hm2]; rfl) hv

/-- **Lemma 3.1** (`redrule`, `reduce.tex`): all six board-shortening Conway equivalences. -/
theorem lemma_3_1 :
    (∀ w, (treblecrossGame ([true, false, true] ++ w)).Equiv (treblecrossGame ([true] ++ w))) ∧
    (∀ w, (treblecrossGame (w ++ [true, false, true])).Equiv (treblecrossGame (w ++ [true]))) ∧
    (∀ w v, IsValidBoard (w ++ [true, false, true] ++ v) →
      (treblecrossGame (w ++ [true, false, true] ++ v)).Equiv
        (treblecrossGame (w ++ [true]) + treblecrossGame ([true] ++ v))) ∧
    (∀ w, (treblecrossGame ([true, true, false] ++ w)).Equiv (treblecrossGame w)) ∧
    (∀ w, (treblecrossGame (w ++ [false, true, true])).Equiv (treblecrossGame w)) ∧
    (∀ w v, IsValidBoard (w ++ [false, true, true, false] ++ v) →
      (treblecrossGame (w ++ [false, true, true, false] ++ v)).Equiv
        (treblecrossGame w + treblecrossGame v)) :=
  ⟨fun w ↦ (relabelling_X1X_append w).equiv,
   fun w ↦ (relabelling_append_X1X w).equiv,
   fun _ _ hv ↦ (relabelling_append_X1X_append hv).equiv,
   fun w ↦ (relabelling_XX1_append w).equiv,
   fun w ↦ (relabelling_append_1XX w).equiv,
   fun _ _ hv ↦ (relabelling_append_1XX1_append hv).equiv⟩

end Papers.arxiv_2604_16759
