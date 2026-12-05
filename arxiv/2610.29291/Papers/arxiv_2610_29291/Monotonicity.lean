module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Spencer Daugherty, Michaela Fahnestock,
   Shawn Huxtable, Michael Larson, Nourah Al Munayes, Storey Peacock, "Counting and constructing
   Latin tableaux", arXiv:2610.29291v1, https://arxiv.org/abs/2610.29291v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_29291.EnumerationSpecial
public import Mathlib.LinearAlgebra.Matrix.Permanent

import PaperLib.Combinatorics.Hall.Permutation

/-!
# Comparing Counts of Latin Tableaux

Monotonicity inequalities and permanent-sum recursions for the number `ltCount lam` of Latin
tableaux of shape `lam`, formalizing Section 5 (and the `(7, 5, 4, 3, 3)` witness from Table 2)
of Daugherty et al. (`arXiv:2610.29291`) under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2610_29291.latinTableauInsertRowOneEquiv`,
  `Papers.arxiv_2610_29291.ltCount_insertRow_one_le`,
  `Papers.arxiv_2610_29291.isLatin_of_isLatin_insertRow_one`:
  **Proposition 5.1**, appending a single-box bottom row (`lam.insertRow 1`) bijects Latin
  tableaux onto fillings of `lam` avoiding `1` in column `0`, yielding
  `ltCount (lam.insertRow 1) ≤ ltCount lam`.
- `Papers.arxiv_2610_29291.exists_eraseFirstRow_eq_of_rowLen_zero_ge`:
  **Proposition 5.2**, extending any Latin tableau on `lam.eraseFirstRow` to `lam` via Hall's
  marriage theorem whenever `lam.rowLen i + i ≤ lam.rowLen 0` for all `1 ≤ i < lam.colLen 0`.
- `Papers.arxiv_2610_29291.ltCount_le_of_eraseFirstRow_rowLen_zero_ge`,
  `Papers.arxiv_2610_29291.ltCount_le_insertRow`,
  `Papers.arxiv_2610_29291.diagram5433`,
  `Papers.arxiv_2610_29291.isLatin_diagram5433`,
  `Papers.arxiv_2610_29291.isLatin_insertRow_diagram5433`,
  `Papers.arxiv_2610_29291.diagram75433`,
  `Papers.arxiv_2610_29291.isLatin_diagram75433`:
  **Corollary 5.3** and the infinite Latin family `(k, 5, 4, 3, 3)` (`diagram5433.insertRow k`)
  for `k ≥ 7`, including the smallest shape `(7, 5, 4, 3, 3)` of size `22` from Table 2.
- `Papers.arxiv_2610_29291.eraseRow`,
  `Papers.arxiv_2610_29291.eraseRowTableau`,
  `Papers.arxiv_2610_29291.availMatrix`,
  `Papers.arxiv_2610_29291.ltCount_eq_sum_permanent_availMatrix`:
  **Lemma 5.4**, permanent-sum expansion of `ltCount lam` over Latin tableaux of `eraseRow lam r`
  weighted by the permanent of the availability matrix.
- `Papers.arxiv_2610_29291.addBoxFirstRow`,
  `Papers.arxiv_2610_29291.ltCount_le_addBoxFirstRow`,
  `Papers.arxiv_2610_29291.isLatin_addBoxFirstRow`:
  **Proposition 5.5**, adding one box to the top row weakly increases `ltCount`.

## Source correspondence

Corresponds to Section 5 and Table 2 of Daugherty et al. (`arXiv:2610.29291`).
-/

public section

namespace Papers.arxiv_2610_29291

open scoped BigOperators Finset
open YoungDiagram (IsLatin IsWide LatinTableau ltCount ltCount_def isLatin_iff_ltCount_pos)

/-! ### Proposition 5.1: Deleting or Appending a Single-Box Bottom Row -/

private theorem mem_insertRow_one {lam : YoungDiagram} {c : ℕ × ℕ} :
    c ∈ lam.insertRow 1 ↔ c ∈ lam ∨ c = (lam.colLen 0, 0) := by
  rcases c with ⟨i, j⟩
  rw [YoungDiagram.mem_insertRow_iff]
  constructor
  · rintro (h | ⟨hj, hi⟩)
    · exact Or.inl h
    · have hj0 : j = 0 := Nat.lt_one_iff.mp hj
      subst hj0
      exact Or.inr (Prod.ext (by simpa using hi) rfl)
  · rintro (h | h)
    · exact Or.inl h
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
      exact Or.inr ⟨Nat.one_pos, rfl⟩

private theorem rowLen_insertRow_one (lam : YoungDiagram) (i : ℕ) :
    (lam.insertRow 1).rowLen i =
      if i < lam.colLen 0 then lam.rowLen i else if i = lam.colLen 0 then 1 else 0 := by
  rcases i with _ | i
  · rw [YoungDiagram.rowLen_insertRow_zero]
    by_cases h0 : 0 < lam.colLen 0
    · have h1 : 1 ≤ lam.rowLen 0 :=
        YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr h0)
      simp [h0, max_eq_left h1]
    · have h0' : lam.colLen 0 = 0 := Nat.eq_zero_of_not_pos h0
      have hr0 : lam.rowLen 0 = 0 := YoungDiagram.rowLen_eq_zero_of_colLen_le h0'.le
      simp [h0', hr0]
  · rw [YoungDiagram.rowLen_insertRow_succ_eq_max]
    by_cases hi : i + 1 < lam.colLen 0
    · have hmem : 1 ≤ lam.rowLen (i + 1) :=
        YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hi)
      have hanti : lam.rowLen (i + 1) ≤ lam.rowLen i := lam.rowLen_anti i (i + 1) (Nat.le_succ i)
      have hmin : min 1 (lam.rowLen i) = 1 := min_eq_left (hmem.trans hanti)
      simp [hi, hmin, max_eq_right hmem]
    · by_cases heq : i + 1 = lam.colLen 0
      · have hi0 : i < lam.colLen 0 := by omega
        have h1 : 1 ≤ lam.rowLen i :=
          YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hi0)
        have h0 : lam.rowLen (i + 1) = 0 := YoungDiagram.rowLen_eq_zero_of_colLen_le heq.symm.le
        rw [min_eq_left h1, h0]
        simp [heq]
      · have hge : lam.colLen 0 ≤ i := by omega
        have hr1 : lam.rowLen i = 0 := YoungDiagram.rowLen_eq_zero_of_colLen_le hge
        have hr2 : lam.rowLen (i + 1) = 0 := YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)
        simp [hi, heq, hr1, hr2]

/-- In any Latin tableau of shape `lam.insertRow 1`, the single-box bottom row `(lam.colLen 0, 0)`
must contain the entry `1`. -/
theorem val_insertRow_one_bottom {lam : YoungDiagram} (S : LatinTableau (lam.insertRow 1)) :
    S.val (lam.colLen 0) 0 = 1 := by
  have hmem : (lam.colLen 0, 0) ∈ lam.insertRow 1 := mem_insertRow_one.mpr (Or.inr rfl)
  have hIcc := S.val_mem_Icc_rowLen hmem
  rw [rowLen_insertRow_one] at hIcc
  simp only [lt_irrefl, ↓reduceIte, Finset.mem_Icc] at hIcc
  omega

/-- Bijection between Latin tableaux of shape `lam.insertRow 1` and Latin tableaux of shape `lam`
whose first column does not contain `1`, obtained by deleting or restoring the forced entry `1` in
the bottom cell `(lam.colLen 0, 0)`. -/
def latinTableauInsertRowOneEquiv (lam : YoungDiagram) :
    LatinTableau (lam.insertRow 1) ≃
      {T : LatinTableau lam // ∀ i < lam.colLen 0, T.val i 0 ≠ 1} where
  toFun S :=
    ⟨LatinTableau.mkOfRowIcc
      (fun i j ↦ if (i, j) ∈ lam then S.val i j else 0)
      (fun i j hij ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hij)
      (fun i j hij ↦ by
        simp only [hij, ↓reduceIte]
        have hi : i < lam.colLen 0 := YoungDiagram.lt_colLen_zero_of_mem hij
        have hmem' : (i, j) ∈ lam.insertRow 1 := mem_insertRow_one.mpr (Or.inl hij)
        have hIcc := S.val_mem_Icc_rowLen hmem'
        simpa [rowLen_insertRow_one, hi] using hIcc)
      (fun i j₁ hj₁ j₂ hj₂ heq ↦ by
        have hj₁' : (i, j₁) ∈ lam := hj₁
        have hj₂' : (i, j₂) ∈ lam := hj₂
        simp only [hj₁', hj₂', ↓reduceIte] at heq
        exact S.row_injOn i (mem_insertRow_one.mpr (Or.inl hj₁'))
          (mem_insertRow_one.mpr (Or.inl hj₂')) heq)
      (fun j i₁ hi₁ i₂ hi₂ heq ↦ by
        have hi₁' : (i₁, j) ∈ lam := hi₁
        have hi₂' : (i₂, j) ∈ lam := hi₂
        simp only [hi₁', hi₂', ↓reduceIte] at heq
        exact S.col_injOn j (mem_insertRow_one.mpr (Or.inl hi₁'))
          (mem_insertRow_one.mpr (Or.inl hi₂')) heq),
      fun i hi ↦ by
        have hmem_i : (i, 0) ∈ lam := YoungDiagram.mem_iff_lt_colLen.mpr hi
        have hne := S.col_ne (mem_insertRow_one.mpr (Or.inl hmem_i))
          (mem_insertRow_one.mpr (Or.inr rfl)) (by omega)
        rw [val_insertRow_one_bottom S] at hne
        exact fun h ↦ hne (((ite_eq_left hmem_i).symm.trans
          (LatinTableau.mkOfRowIcc_val (fun i j ↦ if (i, j) ∈ lam then S.val i j else 0)
            _ _ _ _ i 0).symm).trans h)⟩
  invFun T :=
    LatinTableau.mkOfRowIcc
      (fun i j ↦
        if (i, j) ∈ lam then T.1.val i j
        else if i = lam.colLen 0 ∧ j = 0 then 1
        else 0)
      (fun i j hij ↦ by
        rw [mem_insertRow_one, not_or, Prod.mk.injEq] at hij
        simp [hij.1, hij.2])
      (fun i j hij ↦ by
        rcases mem_insertRow_one.mp hij with hmem | heq
        · have hi : i < lam.colLen 0 := YoungDiagram.lt_colLen_zero_of_mem hmem
          simp only [hmem, ↓reduceIte, rowLen_insertRow_one, hi]
          exact T.1.val_mem_Icc_rowLen hmem
        · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
          have hnot : (lam.colLen 0, 0) ∉ lam := by
            rw [YoungDiagram.mem_iff_lt_colLen]
            exact lt_irrefl _
          simp [hnot, rowLen_insertRow_one])
      (fun i j₁ hj₁ j₂ hj₂ heq ↦ by
        have hj₁' : (i, j₁) ∈ lam.insertRow 1 := hj₁
        have hj₂' : (i, j₂) ∈ lam.insertRow 1 := hj₂
        rcases mem_insertRow_one.mp hj₁' with h₁ | h₁ <;>
          rcases mem_insertRow_one.mp hj₂' with h₂ | h₂
        · simp only [h₁, h₂, ↓reduceIte] at heq
          exact T.1.row_injOn i h₁ h₂ heq
        · rcases Prod.mk.inj h₂ with ⟨rfl, rfl⟩
          exact absurd (YoungDiagram.lt_colLen_zero_of_mem h₁) (lt_irrefl _)
        · rcases Prod.mk.inj h₁ with ⟨rfl, rfl⟩
          exact absurd (YoungDiagram.lt_colLen_zero_of_mem h₂) (lt_irrefl _)
        · rcases Prod.mk.inj h₁ with ⟨_, rfl⟩
          rcases Prod.mk.inj h₂ with ⟨_, rfl⟩
          rfl)
      (fun j i₁ hi₁ i₂ hi₂ heq ↦ by
        have hi₁' : (i₁, j) ∈ lam.insertRow 1 := hi₁
        have hi₂' : (i₂, j) ∈ lam.insertRow 1 := hi₂
        have hnot_bot : (lam.colLen 0, 0) ∉ lam := by
          rw [YoungDiagram.mem_iff_lt_colLen]
          exact lt_irrefl _
        rcases mem_insertRow_one.mp hi₁' with h₁ | h₁ <;>
          rcases mem_insertRow_one.mp hi₂' with h₂ | h₂
        · simp only [h₁, h₂, ↓reduceIte] at heq
          exact T.1.col_injOn j h₁ h₂ heq
        · rcases Prod.mk.inj h₂ with ⟨rfl, rfl⟩
          simp only [h₁, hnot_bot, and_self, ↓reduceIte] at heq
          exact absurd heq (T.2 i₁ (YoungDiagram.mem_iff_lt_colLen.mp h₁))
        · rcases Prod.mk.inj h₁ with ⟨rfl, rfl⟩
          simp only [h₂, hnot_bot, and_self, ↓reduceIte] at heq
          exact absurd heq.symm (T.2 i₂ (YoungDiagram.mem_iff_lt_colLen.mp h₂))
        · rcases Prod.mk.inj h₁ with ⟨rfl, _⟩
          rcases Prod.mk.inj h₂ with ⟨rfl, _⟩
          rfl)
  left_inv S := by
    ext i j
    refine (LatinTableau.mkOfRowIcc_val _ _ _ _ _ i j).trans ?_
    by_cases hmem : (i, j) ∈ lam
    · simp only [hmem, ↓reduceIte]
      exact (LatinTableau.mkOfRowIcc_val _ _ _ _ _ i j).trans (by simp [hmem])
    · by_cases hbot : i = lam.colLen 0 ∧ j = 0
      · rcases hbot with ⟨rfl, rfl⟩
        simp [hmem, val_insertRow_one_bottom S]
      · have hnot : (i, j) ∉ lam.insertRow 1 := by
          rw [mem_insertRow_one, not_or, Prod.mk.injEq]
          exact ⟨hmem, hbot⟩
        simp [hmem, hbot, S.val_eq_zero_of_notMem i j hnot]
  right_inv T := by
    ext i j
    refine (LatinTableau.mkOfRowIcc_val _ _ _ _ _ i j).trans ?_
    by_cases hmem : (i, j) ∈ lam
    · simp only [hmem, ↓reduceIte]
      exact (LatinTableau.mkOfRowIcc_val _ _ _ _ _ i j).trans (by simp [hmem])
    · simp [hmem, T.1.val_eq_zero_of_notMem i j hmem]

/-- The number of Latin tableaux of `lam.insertRow 1` equals the number of Latin tableaux of
`lam` avoiding `1` in column `0`. -/
theorem ltCount_insertRow_one_eq (lam : YoungDiagram) :
    ltCount (lam.insertRow 1) =
      Fintype.card {T : LatinTableau lam // ∀ i < lam.colLen 0, T.val i 0 ≠ 1} := by
  rw [ltCount_def]
  exact Fintype.card_congr (latinTableauInsertRowOneEquiv lam)

/-- Appending a single-box bottom row never increases the count of Latin tableaux:
`ltCount (lam.insertRow 1) ≤ ltCount lam`. -/
theorem ltCount_insertRow_one_le (lam : YoungDiagram) :
    ltCount (lam.insertRow 1) ≤ ltCount lam := by
  rw [ltCount_insertRow_one_eq, ltCount_def]
  exact Fintype.card_subtype_le _

/-- If `lam.insertRow 1` is Latin, then `lam` is also Latin (with `1` avoidable in column `0`). -/
theorem isLatin_of_isLatin_insertRow_one {lam : YoungDiagram}
    (h : IsLatin (lam.insertRow 1)) : IsLatin lam := by
  rcases YoungDiagram.isLatin_iff.mp h with ⟨S⟩
  exact YoungDiagram.isLatin_iff.mpr ⟨(latinTableauInsertRowOneEquiv lam S).1⟩

/-! ### Proposition 5.2 and Corollary 5.3: Extending by a Long Top Row via Hall's Theorem -/

/-- Every Latin tableau `T` on `lam.eraseFirstRow` extends to a Latin tableau `S` on `lam`
satisfying `eraseFirstRowTableau S = T` whenever the top row of `lam` satisfies
`lam.rowLen i + i ≤ lam.rowLen 0` for all `1 ≤ i < lam.colLen 0`. -/
theorem exists_eraseFirstRow_eq_of_rowLen_zero_ge {lam : YoungDiagram}
    (h : ∀ i : ℕ, 1 ≤ i → i < lam.colLen 0 → lam.rowLen i + i ≤ lam.rowLen 0)
    (T : LatinTableau lam.eraseFirstRow) :
    ∃ S : LatinTableau lam, eraseFirstRowTableau S = T := by
  classical
  set m := lam.rowLen 0
  let avail : Fin m → Finset (Fin m) := fun j ↦
    Finset.univ.filter fun v ↦
      ∀ i < lam.eraseFirstRow.colLen j.val, T.val i j.val ≠ v.val + 1
  have hHall : ∀ I : Finset (Fin m), I.card ≤ (I.biUnion avail).card := by
    intro I
    by_contra! hlt
    let B : Finset (Fin m) := I.biUnion avail
    let M : Finset (Fin m) := Finset.univ \ B
    have hB_lt : B.card < I.card := hlt
    have hMB : M.card + B.card = m := by
      simpa [M, Finset.card_univ, Fintype.card_fin] using
        Finset.card_sdiff_add_card_eq_card (Finset.subset_univ B)
    have hIm : I.card ≤ m := by
      simpa [Fintype.card_fin] using I.card_le_univ
    have hIpos : 0 < I.card := by omega
    have hMpos : 0 < M.card := by omega
    have hIM : m + 1 ≤ I.card + M.card := by omega
    have hMne : M.Nonempty := Finset.card_pos.mp hMpos
    let w₀ : Fin m := M.max' hMne
    let w : ℕ := w₀.val + 1
    have hw_pos : 1 ≤ w := Nat.succ_pos _
    have hM_le_w : M.card ≤ w := by
      have hsub : M.image Fin.val ⊆ Finset.range w := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨u, hu, rfl⟩
        have hle : u.val ≤ w₀.val := Fin.le_def.mp (Finset.le_max' M u hu)
        exact Finset.mem_range.mpr (by omega)
      calc M.card = (M.image Fin.val).card :=
            (Finset.card_image_of_injective M Fin.val_injective).symm
        _ ≤ (Finset.range w).card := Finset.card_le_card hsub
        _ = w := Finset.card_range w
    have hw₀_mem : w₀ ∈ M := Finset.max'_mem M hMne
    have hw₀_notB : w₀ ∉ B := (Finset.mem_sdiff.mp hw₀_mem).2
    let F : Finset (ℕ × ℕ) :=
      lam.eraseFirstRow.cells.filter fun c ↦ T.val c.1 c.2 = w
    have hI_sub : I.image Fin.val ⊆ F.image Prod.snd := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
      have hnot_avail : w₀ ∉ avail j := fun ha ↦
        hw₀_notB (Finset.mem_biUnion.mpr ⟨j, hj, ha⟩)
      simp only [avail, Finset.mem_filter, Finset.mem_univ, true_and] at hnot_avail
      push Not at hnot_avail
      rcases hnot_avail with ⟨i, hi, hval⟩
      refine Finset.mem_image.mpr ⟨(i, j.val), Finset.mem_filter.mpr
        ⟨(YoungDiagram.mem_cells _).mpr (YoungDiagram.mem_iff_lt_colLen.mpr hi), hval⟩, rfl⟩
    have hF_card : F.card = lam.eraseFirstRow.colLen (w - 1) := by
      simpa [F, YoungDiagram.rowLen_transpose] using T.count_eq w hw_pos
    have hI_le_col : I.card ≤ lam.eraseFirstRow.colLen (w - 1) := by
      calc I.card = (I.image Fin.val).card :=
            (Finset.card_image_of_injective I Fin.val_injective).symm
        _ ≤ (F.image Prod.snd).card := Finset.card_le_card hI_sub
        _ ≤ F.card := Finset.card_image_le
        _ = lam.eraseFirstRow.colLen (w - 1) := hF_card
    rw [YoungDiagram.colLen_eraseFirstRow] at hI_le_col
    set r := lam.colLen (w - 1)
    have hr2 : 2 ≤ r := by omega
    have hr_le_col0 : r ≤ lam.colLen 0 := lam.colLen_anti 0 (w - 1) (Nat.zero_le _)
    have hmem_rw : (r - 1, w - 1) ∈ lam :=
      YoungDiagram.mem_iff_lt_colLen.mpr (by omega)
    have hw_le_row : w ≤ lam.rowLen (r - 1) := by
      have hlt_row := YoungDiagram.mem_iff_lt_rowLen.mp hmem_rw
      omega
    have hbound := h (r - 1) (by omega) (by omega)
    omega
  obtain ⟨σ, hσ⟩ := (Equiv.Perm.all_card_le_biUnion_card_iff_exists avail).mp hHall
  let sval : ℕ → ℕ → ℕ := fun i j ↦
    if i = 0 then
      if hj : j < m then (σ ⟨j, hj⟩).val + 1 else 0
    else
      T.val (i - 1) j
  let S : LatinTableau lam :=
    LatinTableau.mkOfRowIcc sval
      (fun i j hij ↦ by
        dsimp only [sval]
        by_cases hi : i = 0
        · subst hi
          have hnj : ¬ j < m := by
            simpa [m, YoungDiagram.mem_iff_lt_rowLen] using hij
          simp [hnj]
        · simp only [hi, ↓reduceIte]
          have hnot : (i - 1, j) ∉ lam.eraseFirstRow := by
            rw [YoungDiagram.mem_eraseFirstRow]
            simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)] using hij
          exact T.val_eq_zero_of_notMem (i - 1) j hnot)
      (fun i j hij ↦ by
        dsimp only [sval]
        by_cases hi : i = 0
        · subst hi
          have hj : j < m := YoungDiagram.mem_iff_lt_rowLen.mp hij
          simp only [↓reduceIte, hj, Finset.mem_Icc]
          exact ⟨Nat.succ_pos _, (σ ⟨j, hj⟩).isLt⟩
        · simp only [hi, ↓reduceIte]
          have hmem' : (i - 1, j) ∈ lam.eraseFirstRow := by
            rw [YoungDiagram.mem_eraseFirstRow]
            simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)] using hij
          have hIcc := T.val_mem_Icc_rowLen hmem'
          rwa [YoungDiagram.rowLen_eraseFirstRow,
            Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)] at hIcc)
      (fun i j₁ hj₁ j₂ hj₂ heq ↦ by
        have hj₁' : (i, j₁) ∈ lam := hj₁
        have hj₂' : (i, j₂) ∈ lam := hj₂
        dsimp only [sval] at heq
        by_cases hi : i = 0
        · subst hi
          have h₁ : j₁ < m := YoungDiagram.mem_iff_lt_rowLen.mp hj₁'
          have h₂ : j₂ < m := YoungDiagram.mem_iff_lt_rowLen.mp hj₂'
          simp only [↓reduceIte, h₁, h₂] at heq
          have hfin : (⟨j₁, h₁⟩ : Fin m) = ⟨j₂, h₂⟩ :=
            σ.injective (Fin.ext (Nat.succ.inj heq))
          exact congrArg Fin.val hfin
        · simp only [hi, ↓reduceIte] at heq
          have hm₁ : (i - 1, j₁) ∈ lam.eraseFirstRow := by
            rw [YoungDiagram.mem_eraseFirstRow]
            simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)] using hj₁'
          have hm₂ : (i - 1, j₂) ∈ lam.eraseFirstRow := by
            rw [YoungDiagram.mem_eraseFirstRow]
            simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)] using hj₂'
          exact T.row_injOn (i - 1) hm₁ hm₂ heq)
      (fun j i₁ hi₁ i₂ hi₂ heq ↦ by
        have hi₁' : (i₁, j) ∈ lam := hi₁
        have hi₂' : (i₂, j) ∈ lam := hi₂
        dsimp only [sval] at heq
        by_cases h1 : i₁ = 0 <;> by_cases h2 : i₂ = 0
        · omega
        · subst h1
          have hj : j < m := YoungDiagram.mem_iff_lt_rowLen.mp hi₁'
          simp only [↓reduceIte, hj, h2] at heq
          have hm₂ : (i₂ - 1, j) ∈ lam.eraseFirstRow := by
            rw [YoungDiagram.mem_eraseFirstRow]
            simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero h2)] using hi₂'
          have hcol₂ : i₂ - 1 < lam.eraseFirstRow.colLen j :=
            YoungDiagram.mem_iff_lt_colLen.mp hm₂
          have hav := (Finset.mem_filter.mp (hσ ⟨j, hj⟩)).2 (i₂ - 1) hcol₂
          exact absurd heq.symm hav
        · subst h2
          have hj : j < m := YoungDiagram.mem_iff_lt_rowLen.mp hi₂'
          simp only [h1, ↓reduceIte, hj] at heq
          have hm₁ : (i₁ - 1, j) ∈ lam.eraseFirstRow := by
            rw [YoungDiagram.mem_eraseFirstRow]
            simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero h1)] using hi₁'
          have hcol₁ : i₁ - 1 < lam.eraseFirstRow.colLen j :=
            YoungDiagram.mem_iff_lt_colLen.mp hm₁
          have hav := (Finset.mem_filter.mp (hσ ⟨j, hj⟩)).2 (i₁ - 1) hcol₁
          exact absurd heq hav
        · simp only [h1, h2, ↓reduceIte] at heq
          have hm₁ : (i₁ - 1, j) ∈ lam.eraseFirstRow := by
            rw [YoungDiagram.mem_eraseFirstRow]
            simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero h1)] using hi₁'
          have hm₂ : (i₂ - 1, j) ∈ lam.eraseFirstRow := by
            rw [YoungDiagram.mem_eraseFirstRow]
            simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero h2)] using hi₂'
          have hinj := T.col_injOn j hm₁ hm₂ heq
          omega)
  refine ⟨S, ?_⟩
  ext i j
  rw [eraseFirstRowTableau_val]
  by_cases hij : (i, j) ∈ lam.eraseFirstRow
  · rw [ite_eq_left hij]
    exact (LatinTableau.mkOfRowIcc_val _ _ _ _ _ (i + 1) j).trans (by simp [sval])
  · simp [hij, T.val_eq_zero_of_notMem i j hij]

/-- If `lam.rowLen i + i ≤ lam.rowLen 0` for all `1 ≤ i < lam.colLen 0`, then erasing the top row
is surjective on Latin tableaux, so `ltCount lam.eraseFirstRow ≤ ltCount lam`. -/
theorem ltCount_le_of_eraseFirstRow_rowLen_zero_ge {lam : YoungDiagram}
    (h : ∀ i : ℕ, 1 ≤ i → i < lam.colLen 0 → lam.rowLen i + i ≤ lam.rowLen 0) :
    ltCount lam.eraseFirstRow ≤ ltCount lam := by
  rw [ltCount_def, ltCount_def]
  exact Fintype.card_le_of_surjective eraseFirstRowTableau
    (exists_eraseFirstRow_eq_of_rowLen_zero_ge h)

/-- Prepending a top row of length `m` satisfying `μ.rowLen i + i + 1 ≤ m` for every row `i` of `μ`
weakly increases `ltCount`: `ltCount μ ≤ ltCount (μ.insertRow m)`. -/
theorem ltCount_le_insertRow {μ : YoungDiagram} {m : ℕ}
    (h : ∀ i < μ.colLen 0, μ.rowLen i + i + 1 ≤ m) :
    ltCount μ ≤ ltCount (μ.insertRow m) := by
  have hm : μ.rowLen 0 ≤ m := by
    rcases Nat.eq_zero_or_pos (μ.colLen 0) with h0 | hpos
    · rw [YoungDiagram.rowLen_eq_zero_of_colLen_le h0.le]
      exact Nat.zero_le m
    · have := h 0 hpos
      omega
  have hle := ltCount_le_of_eraseFirstRow_rowLen_zero_ge (lam := μ.insertRow m) ?_
  · rwa [YoungDiagram.eraseFirstRow_insertRow_of_rowLen_zero_le hm] at hle
  · intro i hi1 hilt
    rw [YoungDiagram.colLen_insertRow] at hilt
    by_cases hm0 : 0 < m
    · simp only [hm0, ↓reduceIte] at hilt
      rw [show i = (i - 1) + 1 by omega, YoungDiagram.rowLen_insertRow_zero_of_le hm,
        YoungDiagram.rowLen_insertRow_succ hm]
      have hspec := h (i - 1) (by omega)
      omega
    · simp only [hm0, ↓reduceIte] at hilt
      have hpos : 0 < μ.colLen 0 := by omega
      have h1 : 1 ≤ μ.rowLen 0 :=
        YoungDiagram.mem_iff_lt_rowLen.mp (YoungDiagram.mem_iff_lt_colLen.mpr hpos)
      omega

/-- If `μ` is Latin and `m` satisfies `μ.rowLen i + i + 1 ≤ m` for all `i < μ.colLen 0`, then
`μ.insertRow m` is also Latin. -/
theorem isLatin_insertRow {μ : YoungDiagram} {m : ℕ}
    (h : ∀ i < μ.colLen 0, μ.rowLen i + i + 1 ≤ m) (hμ : IsLatin μ) :
    IsLatin (μ.insertRow m) := by
  rw [isLatin_iff_ltCount_pos] at hμ ⊢
  exact hμ.trans_le (ltCount_le_insertRow h)

/-! ### The `(k, 5, 4, 3, 3)` Latin Family and `(7, 5, 4, 3, 3)` Witness -/

/-- The Young diagram `(5, 4, 3, 3)` of size `15`. -/
@[expose] def diagram5433 : YoungDiagram :=
  YoungDiagram.ofRowLensFin ![5, 4, 3, 3] (Fin.antitone_iff_succ_le.mpr (by decide))

/-- Unfolded definition of `diagram5433`. -/
theorem diagram5433_def :
    diagram5433 =
      YoungDiagram.ofRowLensFin ![5, 4, 3, 3] (Fin.antitone_iff_succ_le.mpr (by decide)) :=
  rfl

/-- Row lengths of `diagram5433`. -/
@[simp]
theorem rowLen_diagram5433 (i : ℕ) :
    diagram5433.rowLen i =
      if i = 0 then 5 else if i = 1 then 4 else if i = 2 then 3 else if i = 3 then 3 else 0 := by
  rcases i with _ | _ | _ | _ | i
  · exact YoungDiagram.rowLen_ofRowLensFin ![5, 4, 3, 3] _ ⟨0, by decide⟩
  · exact YoungDiagram.rowLen_ofRowLensFin ![5, 4, 3, 3] _ ⟨1, by decide⟩
  · exact YoungDiagram.rowLen_ofRowLensFin ![5, 4, 3, 3] _ ⟨2, by decide⟩
  · exact YoungDiagram.rowLen_ofRowLensFin ![5, 4, 3, 3] _ ⟨3, by decide⟩
  · exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le ![5, 4, 3, 3] _ (by omega : 4 ≤ i + 4)

/-- Number of parts of `diagram5433`. -/
@[simp]
theorem colLen_zero_diagram5433 : diagram5433.colLen 0 = 4 := by
  refine eq_of_forall_lt_iff fun i ↦ ?_
  rw [← YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen, rowLen_diagram5433]
  rcases Nat.lt_or_ge i 4 with hi | hi
  · interval_cases i <;> decide
  · split_ifs <;> omega

/-- Number of boxes in `diagram5433`. -/
@[simp]
theorem card_diagram5433 : diagram5433.card = 15 := by
  rw [diagram5433_def, YoungDiagram.card_ofRowLensFin]
  decide

private def val5433 : ℕ → ℕ → ℕ
  | 0, 0 => 4 | 0, 1 => 5 | 0, 2 => 3 | 0, 3 => 1 | 0, 4 => 2
  | 1, 0 => 2 | 1, 1 => 1 | 1, 2 => 4 | 1, 3 => 3
  | 2, 0 => 1 | 2, 1 => 3 | 2, 2 => 2
  | 3, 0 => 3 | 3, 1 => 2 | 3, 2 => 1
  | _, _ => 0

/-- Explicit Latin tableau of shape `(5, 4, 3, 3)` with rows `[4, 5, 3, 1, 2]`, `[2, 1, 4, 3]`,
`[1, 3, 2]`, and `[3, 2, 1]`. -/
def tableau5433 : LatinTableau diagram5433 :=
  LatinTableau.mkOfRowIcc val5433
    (fun i j hij ↦ by
      rw [YoungDiagram.mem_iff_lt_rowLen, rowLen_diagram5433] at hij
      rcases Nat.lt_or_ge i 4 with hi | hi
      · rcases Nat.lt_or_ge j 5 with hj | hj
        · interval_cases i <;> interval_cases j <;> simp_all [val5433]
        · interval_cases i <;> (rcases j with _ | _ | _ | _ | _ | j <;> first | omega | rfl)
      · rcases i with _ | _ | _ | _ | i <;> first | omega | rfl)
    (fun i j hij ↦ by
      have hi : i < 4 := by
        simpa [colLen_zero_diagram5433] using YoungDiagram.lt_colLen_zero_of_mem hij
      have hj : j < 5 := by
        have hle := diagram5433.rowLen_anti 0 i (Nat.zero_le _)
        have hlt := YoungDiagram.mem_iff_lt_rowLen.mp hij
        simp only [rowLen_diagram5433 0, ↓reduceIte] at hle
        omega
      rw [YoungDiagram.mem_iff_lt_rowLen] at hij
      interval_cases i <;> interval_cases j <;> simp_all [val5433])
    (fun i j₁ hj₁ j₂ hj₂ heq ↦ by
      have hj₁' : (i, j₁) ∈ diagram5433 := hj₁
      have hj₂' : (i, j₂) ∈ diagram5433 := hj₂
      have hi : i < 4 := by
        simpa [colLen_zero_diagram5433] using YoungDiagram.lt_colLen_zero_of_mem hj₁'
      have h1 : j₁ < 5 := by
        have hlt := YoungDiagram.mem_iff_lt_rowLen.mp hj₁'
        have hle := diagram5433.rowLen_anti 0 i (Nat.zero_le _)
        simp only [rowLen_diagram5433 0, ↓reduceIte] at hle
        omega
      have h2 : j₂ < 5 := by
        have hlt := YoungDiagram.mem_iff_lt_rowLen.mp hj₂'
        have hle := diagram5433.rowLen_anti 0 i (Nat.zero_le _)
        simp only [rowLen_diagram5433 0, ↓reduceIte] at hle
        omega
      rw [YoungDiagram.mem_iff_lt_rowLen] at hj₁' hj₂'
      interval_cases i <;> interval_cases j₁ <;> interval_cases j₂ <;> simp_all [val5433])
    (fun j i₁ hi₁ i₂ hi₂ heq ↦ by
      have hi₁' : (i₁, j) ∈ diagram5433 := hi₁
      have hi₂' : (i₂, j) ∈ diagram5433 := hi₂
      have h1 : i₁ < 4 := by
        simpa [colLen_zero_diagram5433] using YoungDiagram.lt_colLen_zero_of_mem hi₁'
      have h2 : i₂ < 4 := by
        simpa [colLen_zero_diagram5433] using YoungDiagram.lt_colLen_zero_of_mem hi₂'
      have hj : j < 5 := by
        have hlt := YoungDiagram.mem_iff_lt_rowLen.mp hi₁'
        have hle := diagram5433.rowLen_anti 0 i₁ (Nat.zero_le _)
        simp only [rowLen_diagram5433 0, ↓reduceIte] at hle
        omega
      rw [YoungDiagram.mem_iff_lt_rowLen] at hi₁' hi₂'
      interval_cases j <;> interval_cases i₁ <;> interval_cases i₂ <;> simp_all [val5433])

/-- The partition `(5, 4, 3, 3)` is Latin. -/
theorem isLatin_diagram5433 : IsLatin diagram5433 :=
  YoungDiagram.isLatin_iff.mpr ⟨tableau5433⟩

/-- For every `k ≥ 7`, the partition `(k, 5, 4, 3, 3)` is Latin. -/
theorem isLatin_insertRow_diagram5433 {k : ℕ} (hk : 7 ≤ k) :
    IsLatin (diagram5433.insertRow k) := by
  refine isLatin_insertRow (fun i hi ↦ ?_) isLatin_diagram5433
  rw [colLen_zero_diagram5433] at hi
  interval_cases i <;> simp [rowLen_diagram5433] <;> omega

/-- For every `k ≥ 7`, the partition `(k, 5, 4, 3, 3)` is wide. -/
theorem isWide_insertRow_diagram5433 {k : ℕ} (hk : 7 ≤ k) :
    IsWide (diagram5433.insertRow k) :=
  (isLatin_insertRow_diagram5433 hk).isWide

/-- The Young diagram `(7, 5, 4, 3, 3)` of size `22`. -/
@[expose] def diagram75433 : YoungDiagram :=
  diagram5433.insertRow 7

/-- Unfolded definition of `diagram75433`. -/
theorem diagram75433_def : diagram75433 = diagram5433.insertRow 7 :=
  rfl

/-- Number of boxes in `diagram75433` is `22`. -/
@[simp]
theorem card_diagram75433 : diagram75433.card = 22 := by
  simp [diagram75433_def]

/-- The partition `(7, 5, 4, 3, 3)` of size `22` is Latin. -/
theorem isLatin_diagram75433 : IsLatin diagram75433 :=
  isLatin_insertRow_diagram5433 le_rfl

/-- The partition `(7, 5, 4, 3, 3)` of size `22` is wide. -/
theorem isWide_diagram75433 : IsWide diagram75433 :=
  isLatin_diagram75433.isWide

/-! ### Row Deletion `λ^{(r)}`, Availability Matrix, and Lemma 5.4 -/

/-- Antitonicity of the row lengths obtained by deleting row `r` of `lam`. -/
theorem eraseRow_anti (lam : YoungDiagram) (r : ℕ) :
    Antitone (fun i : Fin (lam.colLen 0) ↦
      if i.val < r then lam.rowLen i.val else lam.rowLen (i.val + 1)) := by
  intro a b hab
  have hab' : a.val ≤ b.val := Fin.le_def.mp hab
  dsimp only
  split_ifs with hb ha ha
  · exact lam.rowLen_anti a.val b.val hab'
  · omega
  · exact lam.rowLen_anti a.val (b.val + 1) (by omega)
  · exact lam.rowLen_anti (a.val + 1) (b.val + 1) (by omega)

/-- The Young diagram `lam^{(r)}` obtained from `lam` by deleting row `r` (0-indexed) and shifting
all subsequent rows up by `1`. -/
@[expose] def eraseRow (lam : YoungDiagram) (r : ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLensFin
    (fun i : Fin (lam.colLen 0) ↦ if i.val < r then lam.rowLen i.val else lam.rowLen (i.val + 1))
    (eraseRow_anti lam r)

/-- Unfolded definition of `eraseRow` via `YoungDiagram.ofRowLensFin`. -/
theorem eraseRow_def (lam : YoungDiagram) (r : ℕ) :
    eraseRow lam r =
      YoungDiagram.ofRowLensFin
        (fun i : Fin (lam.colLen 0) ↦
          if i.val < r then lam.rowLen i.val else lam.rowLen (i.val + 1))
        (eraseRow_anti lam r) :=
  rfl

/-- Row lengths of `eraseRow lam r`: `lam.rowLen i` for `i < r` and `lam.rowLen (i + 1)` for
`i ≥ r`. -/
@[simp]
theorem rowLen_eraseRow (lam : YoungDiagram) (r i : ℕ) :
    (eraseRow lam r).rowLen i = if i < r then lam.rowLen i else lam.rowLen (i + 1) := by
  by_cases hi : i < lam.colLen 0
  · exact YoungDiagram.rowLen_ofRowLensFin _ (eraseRow_anti lam r) ⟨i, hi⟩
  · rw [eraseRow_def,
      YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ (eraseRow_anti lam r) (by omega)]
    have h1 : lam.rowLen i = 0 := YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)
    have h2 : lam.rowLen (i + 1) = 0 := YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega)
    simp [h1, h2]

/-- Cell membership in `eraseRow lam r`. -/
@[simp]
theorem mem_eraseRow {lam : YoungDiagram} {r : ℕ} {c : ℕ × ℕ} :
    c ∈ eraseRow lam r ↔ (if c.1 < r then c.1 else c.1 + 1, c.2) ∈ lam := by
  rcases c with ⟨i, j⟩
  rw [YoungDiagram.mem_iff_lt_rowLen, YoungDiagram.mem_iff_lt_rowLen, rowLen_eraseRow]
  split_ifs <;> rfl

/-- Column lengths of `eraseRow lam r`: decremented by `1` when `(r, j) ∈ lam`, and unchanged
otherwise. -/
@[simp]
theorem colLen_eraseRow (lam : YoungDiagram) (r j : ℕ) :
    (eraseRow lam r).colLen j = if (r, j) ∈ lam then lam.colLen j - 1 else lam.colLen j := by
  refine eq_of_forall_lt_iff fun i ↦ ?_
  rw [← YoungDiagram.mem_iff_lt_colLen, mem_eraseRow, YoungDiagram.mem_iff_lt_colLen]
  by_cases hrj : (r, j) ∈ lam
  · have hlt : r < lam.colLen j := YoungDiagram.mem_iff_lt_colLen.mp hrj
    simp only [hrj, ↓reduceIte]
    split_ifs <;> omega
  · have hge : lam.colLen j ≤ r := by
      simpa [YoungDiagram.mem_iff_lt_colLen] using hrj
    simp only [hrj, ↓reduceIte]
    split_ifs <;> omega

/-- Deleting row `0` via `eraseRow` agrees with `YoungDiagram.eraseFirstRow`. -/
theorem eraseRow_zero_eq_eraseFirstRow (lam : YoungDiagram) :
    eraseRow lam 0 = lam.eraseFirstRow :=
  YoungDiagram.rowLen_injective <| funext fun i ↦ by simp

/-- Delete row `r` from a Latin tableau `T : LatinTableau lam`, shifting rows below `r` up by `1`
to obtain a Latin tableau of shape `eraseRow lam r`. -/
@[expose] def eraseRowTableau {lam : YoungDiagram} (r : ℕ) (T : LatinTableau lam) :
    LatinTableau (eraseRow lam r) :=
  LatinTableau.mkOfRowIcc
    (fun i j ↦
      if (i, j) ∈ eraseRow lam r then
        T.val (if i < r then i else i + 1) j
      else 0)
    (fun i j hij ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hij)
    (fun i j hij ↦ by
      simp only [hij, ↓reduceIte, rowLen_eraseRow]
      have hmem : (if i < r then i else i + 1, j) ∈ lam := mem_eraseRow.mp hij
      have hIcc := T.val_mem_Icc_rowLen hmem
      split_ifs at hIcc ⊢ <;> exact hIcc)
    (fun i j₁ hj₁ j₂ hj₂ heq ↦ by
      have hj₁' : (i, j₁) ∈ eraseRow lam r := hj₁
      have hj₂' : (i, j₂) ∈ eraseRow lam r := hj₂
      simp only [hj₁', hj₂', ↓reduceIte] at heq
      exact T.row_injOn (if i < r then i else i + 1) (mem_eraseRow.mp hj₁')
        (mem_eraseRow.mp hj₂') heq)
    (fun j i₁ hi₁ i₂ hi₂ heq ↦ by
      have hi₁' : (i₁, j) ∈ eraseRow lam r := hi₁
      have hi₂' : (i₂, j) ∈ eraseRow lam r := hi₂
      simp only [hi₁', hi₂', ↓reduceIte] at heq
      have hcol := T.col_injOn j (mem_eraseRow.mp hi₁') (mem_eraseRow.mp hi₂') heq
      split_ifs at hcol <;> omega)

/-- Entrywise formula for `eraseRowTableau`. -/
@[simp]
theorem eraseRowTableau_val {lam : YoungDiagram} (r : ℕ) (T : LatinTableau lam) (i j : ℕ) :
    (eraseRowTableau r T).val i j =
      if (i, j) ∈ eraseRow lam r then
        T.val (if i < r then i else i + 1) j
      else 0 :=
  LatinTableau.mkOfRowIcc_val _ _ _ _ _ i j

/-- The `m × m` `(0, 1)` **availability matrix** `A_m(T)` of a Latin tableau `T : LatinTableau μ`,
whose `(c, v)`-entry is `1` when value `v.val + 1` does not appear in column `c.val` of `T`, and
`0` otherwise. -/
@[expose] def availMatrix {μ : YoungDiagram} (m : ℕ) (T : LatinTableau μ) :
    Matrix (Fin m) (Fin m) ℕ :=
  fun c v ↦ if ∃ i < μ.colLen c.val, T.val i c.val = v.val + 1 then 0 else 1

/-- Unfolded definition of `availMatrix`. -/
theorem availMatrix_def {μ : YoungDiagram} (m : ℕ) (T : LatinTableau μ) :
    availMatrix m T =
      (fun c v : Fin m ↦ if ∃ i < μ.colLen c.val, T.val i c.val = v.val + 1 then 0 else 1) :=
  rfl

/-- Entrywise formula for `availMatrix`. -/
@[simp]
theorem availMatrix_apply {μ : YoungDiagram} (m : ℕ) (T : LatinTableau μ) (c v : Fin m) :
    availMatrix m T c v =
      if ∃ i < μ.colLen c.val, T.val i c.val = v.val + 1 then 0 else 1 :=
  rfl

/-- Entry `(c, v)` of `availMatrix m T` equals `1` if and only if value `v.val + 1` avoids column
`c.val` of `T`. -/
theorem availMatrix_eq_one_iff {μ : YoungDiagram} {m : ℕ} (T : LatinTableau μ) (c v : Fin m) :
    availMatrix m T c v = 1 ↔ ∀ i < μ.colLen c.val, T.val i c.val ≠ v.val + 1 := by
  rw [availMatrix_apply]
  split_ifs with h
  · simp only [false_iff]
    push Not
    exact h
  · simp only [true_iff]
    push Not at h
    exact h

/-- Every entry of `availMatrix m T` is `0` or `1`. -/
theorem availMatrix_eq_zero_or_one {μ : YoungDiagram} (m : ℕ) (T : LatinTableau μ) (c v : Fin m) :
    availMatrix m T c v = 0 ∨ availMatrix m T c v = 1 := by
  rw [availMatrix_apply]
  split_ifs <;> simp

/-- The permanent of `availMatrix m T` equals the number of permutations `σ : Equiv.Perm (Fin m)`
selecting an available symbol `σ c` in every column `c`. -/
theorem permanent_availMatrix_eq_card {μ : YoungDiagram} (m : ℕ) (T : LatinTableau μ) :
    Matrix.permanent (availMatrix m T) =
      Fintype.card {σ : Equiv.Perm (Fin m) // ∀ c : Fin m, availMatrix m T c (σ c) = 1} := by
  classical
  have hswap : Matrix.permanent (availMatrix m T) =
      ∑ σ : Equiv.Perm (Fin m), ∏ c : Fin m, availMatrix m T c (σ c) := by
    rw [Matrix.permanent]
    refine Fintype.sum_equiv (Equiv.inv (Equiv.Perm (Fin m))) _ _ fun σ ↦ ?_
    refine Fintype.prod_equiv σ _ _ fun c ↦ ?_
    simp
  rw [hswap, Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  split_ifs with h1
  · exact Finset.prod_eq_one fun c _ ↦ h1 c
  · push Not at h1
    rcases h1 with ⟨c, hc⟩
    have hc0 : availMatrix m T c (σ c) = 0 := by
      rcases availMatrix_eq_zero_or_one m T c (σ c) with h0 | h1'
      · exact h0
      · exact absurd h1' hc
    exact Finset.prod_eq_zero (Finset.mem_univ c) hc0

/-- Bijection between the fiber `{S : LatinTableau lam // eraseRowTableau r S = T}` of row-`r`
deletion and conflict-free permutations of `Fin (lam.rowLen r)` encoded by
`availMatrix (lam.rowLen r) T`. -/
noncomputable def eraseRowFiberEquiv (lam : YoungDiagram) (r : ℕ)
    (T : LatinTableau (eraseRow lam r)) :
    {S : LatinTableau lam // eraseRowTableau r S = T} ≃
      {σ : Equiv.Perm (Fin (lam.rowLen r)) //
        ∀ c : Fin (lam.rowLen r), availMatrix (lam.rowLen r) T c (σ c) = 1} where
  toFun S := by
    let m := lam.rowLen r
    have hmem_r : ∀ c : Fin m, (r, c.val) ∈ lam := fun c ↦
      YoungDiagram.mem_iff_lt_rowLen.mpr c.isLt
    let f : Fin m → Fin m := fun c ↦
      ⟨S.1.val r c.val - 1, by
        rcases Finset.mem_Icc.mp (S.1.val_mem_Icc_rowLen (hmem_r c)) with ⟨h1, h2⟩
        omega⟩
    have hf_inj : Function.Injective f := fun c₁ c₂ heq ↦ by
      have hval := congrArg Fin.val heq
      dsimp only [f] at hval
      have h1 := (Finset.mem_Icc.mp (S.1.val_mem_Icc_rowLen (hmem_r c₁))).1
      have h2 := (Finset.mem_Icc.mp (S.1.val_mem_Icc_rowLen (hmem_r c₂))).1
      have hS_eq : S.1.val r c₁.val = S.1.val r c₂.val := by omega
      exact Fin.ext (S.1.row_injOn r (hmem_r c₁) (hmem_r c₂) hS_eq)
    let σ : Equiv.Perm (Fin m) :=
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, rfl⟩)
    refine ⟨σ, fun c ↦ ?_⟩
    rw [availMatrix_eq_one_iff]
    intro i hi
    have hmem_e : (i, c.val) ∈ eraseRow lam r := YoungDiagram.mem_iff_lt_colLen.mpr hi
    have hS_eq : T.val i c.val = (eraseRowTableau r S.1).val i c.val :=
      congrArg (fun X : LatinTableau (eraseRow lam r) ↦ X.val i c.val) S.2.symm
    have hT_eq : T.val i c.val = S.1.val (if i < r then i else i + 1) c.val := by
      rw [hS_eq, eraseRowTableau_val, ite_eq_left hmem_e]
    have hσ_eq : (σ c).val + 1 = S.1.val r c.val := by
      change S.1.val r c.val - 1 + 1 = S.1.val r c.val
      have h1 := (Finset.mem_Icc.mp (S.1.val_mem_Icc_rowLen (hmem_r c))).1
      omega
    rw [hT_eq, hσ_eq]
    have hne : (if i < r then i else i + 1) ≠ r := by split_ifs <;> omega
    exact S.1.col_ne (mem_eraseRow.mp hmem_e) (hmem_r c) hne
  invFun σ := by
    let sval : ℕ → ℕ → ℕ := fun i j ↦
      if i = r then
        if hj : j < lam.rowLen r then (σ.1 ⟨j, hj⟩).val + 1 else 0
      else if i < r then
        T.val i j
      else
        T.val (i - 1) j
    refine ⟨LatinTableau.mkOfRowIcc sval
      (fun i j hij ↦ by
        dsimp only [sval]
        by_cases hir : i = r
        · subst hir
          have hnj : ¬ j < lam.rowLen i := by
            simpa [YoungDiagram.mem_iff_lt_rowLen] using hij
          simp [hnj]
        · by_cases hilt : i < r
          · have hnot : (i, j) ∉ eraseRow lam r := by
              simp only [mem_eraseRow, hilt, ↓reduceIte]
              exact hij
            simp [hir, hilt, T.val_eq_zero_of_notMem i j hnot]
          · have hnot : (i - 1, j) ∉ eraseRow lam r := by
              simp only [mem_eraseRow, show ¬ i - 1 < r by omega, ↓reduceIte]
              simpa [Nat.sub_add_cancel (by omega : 1 ≤ i)] using hij
            simp [hir, hilt, T.val_eq_zero_of_notMem (i - 1) j hnot])
      (fun i j hij ↦ by
        dsimp only [sval]
        by_cases hir : i = r
        · subst hir
          have hj : j < lam.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp hij
          simp only [↓reduceIte, hj, Finset.mem_Icc]
          exact ⟨Nat.succ_pos _, (σ.1 ⟨j, hj⟩).isLt⟩
        · by_cases hilt : i < r
          · simp only [hir, hilt, ↓reduceIte]
            have hmem' : (i, j) ∈ eraseRow lam r := by
              simp only [mem_eraseRow, hilt, ↓reduceIte]
              exact hij
            simpa [rowLen_eraseRow, hilt] using T.val_mem_Icc_rowLen hmem'
          · simp only [hir, hilt, ↓reduceIte]
            have h1 : 1 ≤ i := by omega
            have hnl : ¬ i - 1 < r := by omega
            have hmem' : (i - 1, j) ∈ eraseRow lam r := by
              simp only [mem_eraseRow, hnl, ↓reduceIte, Nat.sub_add_cancel h1]
              exact hij
            have hIcc := T.val_mem_Icc_rowLen hmem'
            simpa [rowLen_eraseRow, hnl, Nat.sub_add_cancel h1] using hIcc)
      (fun i j₁ hj₁ j₂ hj₂ heq ↦ by
        have hj₁' : (i, j₁) ∈ lam := hj₁
        have hj₂' : (i, j₂) ∈ lam := hj₂
        dsimp only [sval] at heq
        by_cases hir : i = r
        · subst hir
          have h₁ : j₁ < lam.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp hj₁'
          have h₂ : j₂ < lam.rowLen i := YoungDiagram.mem_iff_lt_rowLen.mp hj₂'
          simp only [↓reduceIte, h₁, h₂] at heq
          have hfin : (⟨j₁, h₁⟩ : Fin (lam.rowLen i)) = ⟨j₂, h₂⟩ :=
            σ.1.injective (Fin.ext (Nat.succ.inj heq))
          exact congrArg Fin.val hfin
        · by_cases hilt : i < r
          · simp only [hir, hilt, ↓reduceIte] at heq
            have hm₁ : (i, j₁) ∈ eraseRow lam r := by
              simp only [mem_eraseRow, hilt, ↓reduceIte]; exact hj₁'
            have hm₂ : (i, j₂) ∈ eraseRow lam r := by
              simp only [mem_eraseRow, hilt, ↓reduceIte]; exact hj₂'
            exact T.row_injOn i hm₁ hm₂ heq
          · simp only [hir, hilt, ↓reduceIte] at heq
            have h1 : 1 ≤ i := by omega
            have hnl : ¬ i - 1 < r := by omega
            have hm₁ : (i - 1, j₁) ∈ eraseRow lam r := by
              simp only [mem_eraseRow, hnl, ↓reduceIte, Nat.sub_add_cancel h1]; exact hj₁'
            have hm₂ : (i - 1, j₂) ∈ eraseRow lam r := by
              simp only [mem_eraseRow, hnl, ↓reduceIte, Nat.sub_add_cancel h1]; exact hj₂'
            exact T.row_injOn (i - 1) hm₁ hm₂ heq)
      (fun j i₁ hi₁ i₂ hi₂ heq ↦ by
        have hi₁' : (i₁, j) ∈ lam := hi₁
        have hi₂' : (i₂, j) ∈ lam := hi₂
        dsimp only [sval] at heq
        by_cases h1r : i₁ = r <;> by_cases h2r : i₂ = r
        · omega
        · subst h1r
          have hj : j < lam.rowLen i₁ := YoungDiagram.mem_iff_lt_rowLen.mp hi₁'
          have hav := (availMatrix_eq_one_iff T ⟨j, hj⟩ (σ.1 ⟨j, hj⟩)).mp (σ.2 ⟨j, hj⟩)
          by_cases h2lt : i₂ < i₁
          · simp only [↓reduceIte, hj, h2r, h2lt] at heq
            have hm₂ : (i₂, j) ∈ eraseRow lam i₁ := by
              simp only [mem_eraseRow, h2lt, ↓reduceIte]; exact hi₂'
            exact absurd heq.symm (hav i₂ (YoungDiagram.mem_iff_lt_colLen.mp hm₂))
          · simp only [↓reduceIte, hj, h2r, h2lt] at heq
            have hm₂ : (i₂ - 1, j) ∈ eraseRow lam i₁ := by
              simp only [mem_eraseRow, show ¬ i₂ - 1 < i₁ by omega, ↓reduceIte,
                Nat.sub_add_cancel (by omega : 1 ≤ i₂)]
              exact hi₂'
            exact absurd heq.symm (hav (i₂ - 1) (YoungDiagram.mem_iff_lt_colLen.mp hm₂))
        · subst h2r
          have hj : j < lam.rowLen i₂ := YoungDiagram.mem_iff_lt_rowLen.mp hi₂'
          have hav := (availMatrix_eq_one_iff T ⟨j, hj⟩ (σ.1 ⟨j, hj⟩)).mp (σ.2 ⟨j, hj⟩)
          by_cases h1lt : i₁ < i₂
          · simp only [h1r, h1lt, ↓reduceIte, hj] at heq
            have hm₁ : (i₁, j) ∈ eraseRow lam i₂ := by
              simp only [mem_eraseRow, h1lt, ↓reduceIte]; exact hi₁'
            exact absurd heq (hav i₁ (YoungDiagram.mem_iff_lt_colLen.mp hm₁))
          · simp only [h1r, h1lt, ↓reduceIte, hj] at heq
            have hm₁ : (i₁ - 1, j) ∈ eraseRow lam i₂ := by
              simp only [mem_eraseRow, show ¬ i₁ - 1 < i₂ by omega, ↓reduceIte,
                Nat.sub_add_cancel (by omega : 1 ≤ i₁)]
              exact hi₁'
            exact absurd heq (hav (i₁ - 1) (YoungDiagram.mem_iff_lt_colLen.mp hm₁))
        · by_cases h1lt : i₁ < r <;> by_cases h2lt : i₂ < r
          · simp only [h1r, h2r, h1lt, h2lt, ↓reduceIte] at heq
            have hm₁ : (i₁, j) ∈ eraseRow lam r := by
              simp only [mem_eraseRow, h1lt, ↓reduceIte]; exact hi₁'
            have hm₂ : (i₂, j) ∈ eraseRow lam r := by
              simp only [mem_eraseRow, h2lt, ↓reduceIte]; exact hi₂'
            exact T.col_injOn j hm₁ hm₂ heq
          · simp only [h1r, h2r, h1lt, h2lt, ↓reduceIte] at heq
            have hm₁ : (i₁, j) ∈ eraseRow lam r := by
              simp only [mem_eraseRow, h1lt, ↓reduceIte]; exact hi₁'
            have hm₂ : (i₂ - 1, j) ∈ eraseRow lam r := by
              simp only [mem_eraseRow, show ¬ i₂ - 1 < r by omega, ↓reduceIte,
                Nat.sub_add_cancel (by omega : 1 ≤ i₂)]
              exact hi₂'
            have hcol := T.col_injOn j hm₁ hm₂ heq
            omega
          · simp only [h1r, h2r, h1lt, h2lt, ↓reduceIte] at heq
            have hm₁ : (i₁ - 1, j) ∈ eraseRow lam r := by
              simp only [mem_eraseRow, show ¬ i₁ - 1 < r by omega, ↓reduceIte,
                Nat.sub_add_cancel (by omega : 1 ≤ i₁)]
              exact hi₁'
            have hm₂ : (i₂, j) ∈ eraseRow lam r := by
              simp only [mem_eraseRow, h2lt, ↓reduceIte]; exact hi₂'
            have hcol := T.col_injOn j hm₁ hm₂ heq
            omega
          · simp only [h1r, h2r, h1lt, h2lt, ↓reduceIte] at heq
            have hm₁ : (i₁ - 1, j) ∈ eraseRow lam r := by
              simp only [mem_eraseRow, show ¬ i₁ - 1 < r by omega, ↓reduceIte,
                Nat.sub_add_cancel (by omega : 1 ≤ i₁)]
              exact hi₁'
            have hm₂ : (i₂ - 1, j) ∈ eraseRow lam r := by
              simp only [mem_eraseRow, show ¬ i₂ - 1 < r by omega, ↓reduceIte,
                Nat.sub_add_cancel (by omega : 1 ≤ i₂)]
              exact hi₂'
            have hcol := T.col_injOn j hm₁ hm₂ heq
            omega), ?_⟩
    ext i j
    rw [eraseRowTableau_val]
    by_cases hij : (i, j) ∈ eraseRow lam r
    · rw [ite_eq_left hij]
      refine (LatinTableau.mkOfRowIcc_val _ _ _ _ _ _ j).trans ?_
      dsimp only [sval]
      by_cases hilt : i < r
      · have hne : i ≠ r := by omega
        simp [hilt, hne]
      · have hne : i + 1 ≠ r := by omega
        have hnlt : ¬ i + 1 < r := by omega
        simp [hilt, hne, hnlt]
    · simp [hij, T.val_eq_zero_of_notMem i j hij]
  left_inv S := by
    ext i j
    refine (LatinTableau.mkOfRowIcc_val _ _ _ _ _ i j).trans ?_
    by_cases hir : i = r
    · subst hir
      by_cases hj : j < lam.rowLen i
      · simp only [↓reduceIte, hj, ↓reduceDIte, Equiv.ofBijective_apply]
        have h1 := (Finset.mem_Icc.mp
          (S.1.val_mem_Icc_rowLen (YoungDiagram.mem_iff_lt_rowLen.mpr hj))).1
        omega
      · have hnot : (i, j) ∉ lam := by simpa [YoungDiagram.mem_iff_lt_rowLen] using hj
        simp [hj, S.1.val_eq_zero_of_notMem i j hnot]
    · by_cases hilt : i < r
      · simp only [hir, hilt, ↓reduceIte, ← S.2, eraseRowTableau_val]
        by_cases hmem : (i, j) ∈ eraseRow lam r
        · simp [hmem]
        · have hnot : (i, j) ∉ lam := by
            simpa only [mem_eraseRow, hilt, ↓reduceIte] using hmem
          simp [hmem, S.1.val_eq_zero_of_notMem i j hnot]
      · simp only [hir, hilt, ↓reduceIte, ← S.2, eraseRowTableau_val]
        have h1 : 1 ≤ i := by omega
        have hnl : ¬ i - 1 < r := by omega
        by_cases hmem : (i - 1, j) ∈ eraseRow lam r
        · simp [hmem, hnl, Nat.sub_add_cancel h1]
        · have hnot : (i, j) ∉ lam := by
            simpa only [mem_eraseRow, hnl, ↓reduceIte, Nat.sub_add_cancel h1] using hmem
          simp [hmem, S.1.val_eq_zero_of_notMem i j hnot]
  right_inv σ := by
    ext c
    simp only [Equiv.ofBijective_apply]
    refine (congrArg (· - 1) (LatinTableau.mkOfRowIcc_val _ _ _ _ _ r c.val)).trans ?_
    simp [c.isLt]

/-- Recursive permanent-sum formula for `ltCount lam` by expanding along row `r`:
`ltCount lam` equals the sum of `Matrix.permanent (availMatrix (lam.rowLen r) T)` over all
`T : LatinTableau (eraseRow lam r)`. -/
theorem ltCount_eq_sum_permanent_availMatrix (lam : YoungDiagram) (r : ℕ) :
    ltCount lam =
      ∑ T : LatinTableau (eraseRow lam r), Matrix.permanent (availMatrix (lam.rowLen r) T) := by
  classical
  rw [ltCount_def,
    Fintype.card_congr (Equiv.sigmaFiberEquiv (eraseRowTableau (lam := lam) r)).symm,
    Fintype.card_sigma]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [permanent_availMatrix_eq_card]
  exact Fintype.card_congr (eraseRowFiberEquiv lam r T)

/-! ### Proposition 5.5: Adding One Box to the Top Row -/

/-- Antitonicity of increasing the top row of `μ` by `1` while leaving lower rows unchanged. -/
theorem addBoxFirstRow_anti (μ : YoungDiagram) :
    Antitone (fun i : Fin (μ.colLen 0 + 1) ↦
      if i.val = 0 then μ.rowLen 0 + 1 else μ.rowLen i.val) := by
  intro a b hab
  have hab' : a.val ≤ b.val := Fin.le_def.mp hab
  dsimp only
  split_ifs with hb ha ha
  · exact le_rfl
  · omega
  · exact (μ.rowLen_anti 0 b.val (Nat.zero_le _)).trans (Nat.le_succ _)
  · exact μ.rowLen_anti a.val b.val hab'

/-- The Young diagram `(μ_1 + 1, μ_2, ..., μ_ℓ)` obtained from `μ` by adding one box to row `0`. -/
@[expose] def addBoxFirstRow (μ : YoungDiagram) : YoungDiagram :=
  YoungDiagram.ofRowLensFin
    (fun i : Fin (μ.colLen 0 + 1) ↦ if i.val = 0 then μ.rowLen 0 + 1 else μ.rowLen i.val)
    (addBoxFirstRow_anti μ)

/-- Unfolded definition of `addBoxFirstRow` via `YoungDiagram.ofRowLensFin`. -/
theorem addBoxFirstRow_def (μ : YoungDiagram) :
    addBoxFirstRow μ =
      YoungDiagram.ofRowLensFin
        (fun i : Fin (μ.colLen 0 + 1) ↦ if i.val = 0 then μ.rowLen 0 + 1 else μ.rowLen i.val)
        (addBoxFirstRow_anti μ) :=
  rfl

/-- Row lengths of `addBoxFirstRow μ`: `μ.rowLen 0 + 1` at row `0` and `μ.rowLen i` for `i ≥ 1`. -/
@[simp]
theorem rowLen_addBoxFirstRow (μ : YoungDiagram) (i : ℕ) :
    (addBoxFirstRow μ).rowLen i = if i = 0 then μ.rowLen 0 + 1 else μ.rowLen i := by
  by_cases hi : i < μ.colLen 0 + 1
  · exact YoungDiagram.rowLen_ofRowLensFin _ (addBoxFirstRow_anti μ) ⟨i, hi⟩
  · rw [addBoxFirstRow_def,
      YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le _ (addBoxFirstRow_anti μ) (by omega)]
    have hi0 : i ≠ 0 := by omega
    simp [hi0, YoungDiagram.rowLen_eq_zero_of_colLen_le (by omega : μ.colLen 0 ≤ i)]

/-- Number of boxes in `addBoxFirstRow μ` is `μ.card + 1`. -/
@[simp]
theorem card_addBoxFirstRow (μ : YoungDiagram) :
    (addBoxFirstRow μ).card = μ.card + 1 := by
  have herase : (addBoxFirstRow μ).eraseFirstRow = μ.eraseFirstRow :=
    YoungDiagram.rowLen_injective <| funext fun i ↦ by simp
  have h1 := YoungDiagram.card_eraseFirstRow_add_rowLen_zero (addBoxFirstRow μ)
  have h2 := YoungDiagram.card_eraseFirstRow_add_rowLen_zero μ
  rw [herase, rowLen_addBoxFirstRow] at h1
  simp only [↓reduceIte] at h1
  omega

/-- Deleting row `0` from `addBoxFirstRow μ` yields `eraseRow μ 0`. -/
@[simp]
theorem eraseRow_addBoxFirstRow_zero (μ : YoungDiagram) :
    eraseRow (addBoxFirstRow μ) 0 = eraseRow μ 0 :=
  YoungDiagram.rowLen_injective <| funext fun i ↦ by simp

/-- On the upper-left `m × m` block, `availMatrix (m + 1) T` agrees with `availMatrix m T`. -/
@[simp]
theorem availMatrix_castSucc_castSucc {ν : YoungDiagram} (m : ℕ) (T : LatinTableau ν)
    (c v : Fin m) :
    availMatrix (m + 1) T c.castSucc v.castSucc = availMatrix m T c v :=
  rfl

/-- For any `T : LatinTableau (eraseRow μ 0)`, symbol `μ.rowLen 0 + 1` never appears in `T`, so
the last column of `availMatrix (μ.rowLen 0 + 1) T` consists entirely of `1`s. -/
theorem availMatrix_eraseRow_zero_last_right (μ : YoungDiagram) (T : LatinTableau (eraseRow μ 0))
    (c : Fin (μ.rowLen 0 + 1)) :
    availMatrix (μ.rowLen 0 + 1) T c (Fin.last (μ.rowLen 0)) = 1 := by
  rw [availMatrix_eq_one_iff]
  intro i hi
  have hmem : (i, c.val) ∈ eraseRow μ 0 := YoungDiagram.mem_iff_lt_colLen.mpr hi
  have hle : T.val i c.val ≤ (eraseRow μ 0).rowLen i :=
    (Finset.mem_Icc.mp (T.val_mem_Icc_rowLen hmem)).2
  have hrow_le : (eraseRow μ 0).rowLen i ≤ μ.rowLen 0 := by
    rw [rowLen_eraseRow]
    simp only [Nat.not_lt_zero, ↓reduceIte]
    exact μ.rowLen_anti 0 (i + 1) (Nat.zero_le _)
  simp only [Fin.val_last]
  omega

/-- For any `T : LatinTableau (eraseRow μ 0)`, column `μ.rowLen 0` of `eraseRow μ 0` is empty, so
the last row of `availMatrix (μ.rowLen 0 + 1) T` consists entirely of `1`s. -/
theorem availMatrix_eraseRow_zero_last_left (μ : YoungDiagram) (T : LatinTableau (eraseRow μ 0))
    (v : Fin (μ.rowLen 0 + 1)) :
    availMatrix (μ.rowLen 0 + 1) T (Fin.last (μ.rowLen 0)) v = 1 := by
  rw [availMatrix_eq_one_iff]
  intro i hi
  have hmem : (i, μ.rowLen 0) ∈ eraseRow μ 0 := by
    simpa [Fin.val_last] using YoungDiagram.mem_iff_lt_colLen.mpr hi
  have hlt : μ.rowLen 0 < μ.rowLen (i + 1) := by
    simpa [rowLen_eraseRow] using YoungDiagram.mem_iff_lt_rowLen.mp hmem
  exact absurd hlt (not_lt.mpr (μ.rowLen_anti 0 (i + 1) (Nat.zero_le _)))

private def extendPermLast {m : ℕ} (σ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) where
  toFun x := if hx : x.val < m then (σ ⟨x.val, hx⟩).castSucc else Fin.last m
  invFun x := if hx : x.val < m then (σ.symm ⟨x.val, hx⟩).castSucc else Fin.last m
  left_inv x := by
    by_cases hx : x.val < m
    · simp [hx, (σ ⟨x.val, hx⟩).isLt]
    · have hlast : x = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
      subst hlast
      simp
  right_inv x := by
    by_cases hx : x.val < m
    · simp [hx, (σ.symm ⟨x.val, hx⟩).isLt]
    · have hlast : x = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
      subst hlast
      simp

private theorem extendPermLast_injective (m : ℕ) :
    Function.Injective (extendPermLast (m := m)) := by
  intro σ₁ σ₂ heq
  ext c
  have hc := congrArg (fun τ : Equiv.Perm (Fin (m + 1)) ↦ τ c.castSucc) heq
  simp only [extendPermLast, Equiv.coe_fn_mk, Fin.val_castSucc, c.isLt, ↓reduceDIte] at hc
  exact congrArg Fin.val (Fin.castSucc_injective m hc)

/-- For any `T : LatinTableau (eraseRow μ 0)`, the permanent of `availMatrix (μ.rowLen 0) T` is at
most the permanent of `availMatrix (μ.rowLen 0 + 1) T`, by pairing each permutation `σ` with its
extension fixing `Fin.last (μ.rowLen 0)`. -/
theorem permanent_availMatrix_le_succ_eraseRow_zero (μ : YoungDiagram)
    (T : LatinTableau (eraseRow μ 0)) :
    Matrix.permanent (availMatrix (μ.rowLen 0) T) ≤
      Matrix.permanent (availMatrix (μ.rowLen 0 + 1) T) := by
  let m := μ.rowLen 0
  rw [permanent_availMatrix_eq_card, permanent_availMatrix_eq_card]
  refine Fintype.card_le_of_injective
    (fun σ ↦ ⟨extendPermLast σ.1, fun c ↦ ?_⟩)
    (fun σ₁ σ₂ heq ↦ Subtype.ext (extendPermLast_injective m (congrArg Subtype.val heq)))
  by_cases hc : c.val < m
  · let c₀ : Fin m := ⟨c.val, hc⟩
    have hc_eq : c = c₀.castSucc := Fin.ext rfl
    rw [hc_eq]
    have hext : extendPermLast σ.1 c₀.castSucc = (σ.1 c₀).castSucc := by
      dsimp only [extendPermLast, Equiv.coe_fn_mk, Fin.val_castSucc]
      rw [dite_eq_left (show c₀.val < μ.rowLen 0 from c₀.isLt)]
    rw [hext, availMatrix_castSucc_castSucc]
    exact σ.2 c₀
  · have hlast : c = Fin.last m := Fin.ext (by simp only [Fin.val_last]; omega)
    subst hlast
    have hext : extendPermLast σ.1 (Fin.last m) = Fin.last m := by
      dsimp only [extendPermLast, Equiv.coe_fn_mk, Fin.val_last, m]
      rw [dite_eq_right (lt_irrefl (μ.rowLen 0))]
    rw [hext]
    exact availMatrix_eraseRow_zero_last_left μ T (Fin.last m)

private theorem sum_permanent_availMatrix_congr {μ₁ μ₂ : YoungDiagram} (h : μ₁ = μ₂) (m : ℕ) :
    (∑ T : LatinTableau μ₁, Matrix.permanent (availMatrix m T)) =
      ∑ T : LatinTableau μ₂, Matrix.permanent (availMatrix m T) := by
  subst h
  rfl

/-- Adding one box to the top row of any Young diagram `μ` weakly increases the number of Latin
tableaux: `ltCount μ ≤ ltCount (addBoxFirstRow μ)`. -/
theorem ltCount_le_addBoxFirstRow (μ : YoungDiagram) :
    ltCount μ ≤ ltCount (addBoxFirstRow μ) := by
  rw [ltCount_eq_sum_permanent_availMatrix μ 0,
    ltCount_eq_sum_permanent_availMatrix (addBoxFirstRow μ) 0,
    rowLen_addBoxFirstRow, ite_eq_left rfl,
    sum_permanent_availMatrix_congr (eraseRow_addBoxFirstRow_zero μ)]
  exact Finset.sum_le_sum fun T _ ↦ permanent_availMatrix_le_succ_eraseRow_zero μ T

/-- If `μ` is Latin, then adding one box to the top row preserves Latinness:
`IsLatin (addBoxFirstRow μ)`. -/
theorem isLatin_addBoxFirstRow {μ : YoungDiagram} (h : IsLatin μ) :
    IsLatin (addBoxFirstRow μ) := by
  rw [isLatin_iff_ltCount_pos] at h ⊢
  exact h.trans_le (ltCount_le_addBoxFirstRow μ)

end Papers.arxiv_2610_29291
