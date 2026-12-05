module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aled Williams, "Measuring Sudoku
   Difficulty: Formulation, Propagation and Uniqueness Certification", arXiv:2610.37411,
   https://arxiv.org/abs/2610.37411. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_37411.SudokuDefs
public import Papers.arxiv_2610_37411.AssignmentModel
public import Mathlib.Logic.Relation

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Naked and Hidden Singles Propagation and Assignment LP Exactness

Formalization of Section 4.6 (`sec:singles`, `lem:singles`: Provan's theorem, singles special
case, and `n ^ 4` step bound), Section 7.7 (`U = 81 - C` when no initial single holds), and
Appendix B.4 (`app:features`: deterministic synchronous singles closure and feature summaries)
of Williams (`arXiv:2610.37411`).

## Main declarations

- Generalized `n^2 × n^2` Sudoku and assignment LP relaxation: `CellGen`, `SudokuGridGen`,
  `SudokuPuzzleGen`, `IsCompletedGridGen`, `IsCompletionGen`, `HasUniqueCompletionGen`,
  `emptyCellsGen`, `blockOfCellGen`, `ShareUnitGen`, `rowCellsGen`, `colCellsGen`,
  `blockCellsGen`, `AssignmentVarGen`, `AssignmentLPFeasibleGen`, `assignmentOfGridGen`, and
  the `9 × 9` specialization bridges `isCompletionGen_three_iff`,
  `hasUniqueCompletionGen_three_iff`, `assignmentLPFeasibleGen_three_iff`.
- Singles rules and stepwise trace: `candidatesGen`, `IsNakedSingle`, `IsHiddenSingleInUnit`,
  `IsHiddenSingle`, `applySingle`, `SinglesStep`, `SinglesSteps`, and soundness for both grid
  completions and assignment LP feasible vectors.
- Provan's singles theorem and `n ^ 4` bound: `puzzleOfGridGen`, `prop_singles_gen`,
  `lem_singles`, `SinglesSteps.le_card_emptyCellsGen`, `SinglesSteps.le_pow_four`.
- Synchronous deterministic closure: `cellSingleDigitsGen`, `proposedDigitAtGen`,
  `singlesRoundStep`, `singlesRunGen`, `singlesClosureGen`, `singlesRoundsGen`,
  `singlesClosure`, `singlesRounds`, `newlyFilledCount`, `unresolvedCells`, `unresolvedCount`,
  `remainingCandidateMass`, `prop_singles_of_singlesClosureGen`,
  `singlesClosure_eq_self_of_no_initial_single`, and a concrete non-vacuity witness.

## Source correspondence

- Section 4.6 (`sec:singles`, `lem:singles`), Section 7.7 (`U = 81 - C`), and Appendix B.4
  (`app:features`) of `paper.tex` (`arXiv:2610.37411`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_37411

/-! ### Generalized `n^2 × n^2` Sudoku, units, and assignment LP relaxation -/

/-- A cell index `(i, j)` in a generalized `n^2 × n^2` Sudoku grid. -/
abbrev CellGen (n : ℕ) : Type := Fin (n ^ 2) × Fin (n ^ 2)

/-- A generalized `n^2 × n^2` completed or candidate Sudoku grid over `Fin (n ^ 2)`. -/
abbrev SudokuGridGen (n : ℕ) : Type := Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) (Fin (n ^ 2))

/-- A generalized `n^2 × n^2` partial Sudoku puzzle (`some d` for clues, `none` for blanks). -/
abbrev SudokuPuzzleGen (n : ℕ) : Type :=
  Matrix (Fin (n ^ 2)) (Fin (n ^ 2)) (Option (Fin (n ^ 2)))

/-- A generalized `n^2 × n^2` grid is completed iff it satisfies `Matrix.IsSudokuMatrixFinSq`. -/
def IsCompletedGridGen (n : ℕ) (z : SudokuGridGen n) : Prop :=
  z.IsSudokuMatrixFinSq

lemma isCompletedGridGen_def (n : ℕ) (z : SudokuGridGen n) :
    IsCompletedGridGen n z = z.IsSudokuMatrixFinSq := rfl

@[simp, grind =]
lemma isCompletedGridGen_iff {n : ℕ} {z : SudokuGridGen n} :
    IsCompletedGridGen n z ↔ z.IsSudokuMatrixFinSq := Iff.rfl

/-- Decidability of `IsCompletedGridGen`. -/
instance decidableIsCompletedGridGen (n : ℕ) (z : SudokuGridGen n) :
    Decidable (IsCompletedGridGen n z) :=
  inferInstanceAs (Decidable z.IsSudokuMatrixFinSq)

/-- Every row of a generalized completed Sudoku grid is bijective. -/
lemma IsCompletedGridGen.row_bijective {n : ℕ} {z : SudokuGridGen n}
    (hz : IsCompletedGridGen n z) (i : Fin (n ^ 2)) : Function.Bijective (z i) :=
  Finite.injective_iff_bijective.mp (hz.row_injective i)

/-- Every column of a generalized completed Sudoku grid is bijective. -/
lemma IsCompletedGridGen.col_bijective {n : ℕ} {z : SudokuGridGen n}
    (hz : IsCompletedGridGen n z) (j : Fin (n ^ 2)) : Function.Bijective (fun i ↦ z i j) :=
  Finite.injective_iff_bijective.mp (hz.col_injective j)

/-- Every `n × n` sub-block of a generalized completed Sudoku grid is bijective. -/
lemma IsCompletedGridGen.block_bijective {n : ℕ} {z : SudokuGridGen n}
    (hz : IsCompletedGridGen n z) (k l : Fin n) :
    Function.Bijective fun p : Fin n × Fin n ↦
      z (Matrix.sudokuBlockEquiv n (k, p.1)) (Matrix.sudokuBlockEquiv n (l, p.2)) :=
  (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨hz.subblock_injective k l, by simp [sq]⟩

/-- A generalized grid `z` completes `P` iff it is a Sudoku grid agreeing with all clues. -/
def IsCompletionGen (n : ℕ) (P : SudokuPuzzleGen n) (z : SudokuGridGen n) : Prop :=
  IsCompletedGridGen n z ∧ ∀ i j d, P i j = some d → z i j = d

lemma isCompletionGen_def (n : ℕ) (P : SudokuPuzzleGen n) (z : SudokuGridGen n) :
    IsCompletionGen n P z = (IsCompletedGridGen n z ∧ ∀ i j d, P i j = some d → z i j = d) := rfl

@[simp, grind =]
lemma isCompletionGen_iff {n : ℕ} {P : SudokuPuzzleGen n} {z : SudokuGridGen n} :
    IsCompletionGen n P z ↔ IsCompletedGridGen n z ∧ ∀ i j d, P i j = some d → z i j = d :=
  Iff.rfl

/-- `zbar` is the unique completion of the generalized puzzle `P`. -/
def HasUniqueCompletionGen (n : ℕ) (P : SudokuPuzzleGen n) (zbar : SudokuGridGen n) : Prop :=
  IsCompletionGen n P zbar ∧ ∀ z : SudokuGridGen n, IsCompletionGen n P z → z = zbar

lemma hasUniqueCompletionGen_def (n : ℕ) (P : SudokuPuzzleGen n) (zbar : SudokuGridGen n) :
    HasUniqueCompletionGen n P zbar =
      (IsCompletionGen n P zbar ∧ ∀ z : SudokuGridGen n, IsCompletionGen n P z → z = zbar) := rfl

@[simp, grind =]
lemma hasUniqueCompletionGen_iff {n : ℕ} {P : SudokuPuzzleGen n} {zbar : SudokuGridGen n} :
    HasUniqueCompletionGen n P zbar ↔
      IsCompletionGen n P zbar ∧ ∀ z : SudokuGridGen n, IsCompletionGen n P z → z = zbar :=
  Iff.rfl

/-- Finite set of empty (`none`) cells in a generalized puzzle `Q`. -/
def emptyCellsGen (n : ℕ) (Q : SudokuPuzzleGen n) : Finset (CellGen n) :=
  Finset.univ.filter fun c : CellGen n ↦ Q c.1 c.2 = none

lemma emptyCellsGen_def (n : ℕ) (Q : SudokuPuzzleGen n) :
    emptyCellsGen n Q = Finset.univ.filter fun c : CellGen n ↦ Q c.1 c.2 = none := rfl

@[simp, grind =]
lemma mem_emptyCellsGen_iff {n : ℕ} {Q : SudokuPuzzleGen n} {c : CellGen n} :
    c ∈ emptyCellsGen n Q ↔ Q c.1 c.2 = none := by
  simp [emptyCellsGen]

lemma card_emptyCellsGen_le (n : ℕ) (Q : SudokuPuzzleGen n) :
    (emptyCellsGen n Q).card ≤ n ^ 4 := by
  have hle : (emptyCellsGen n Q).card ≤ Fintype.card (CellGen n) := Finset.card_le_univ _
  have hcard : Fintype.card (CellGen n) = n ^ 4 := by
    simp only [Fintype.card_prod, Fintype.card_fin]
    ring
  omega

/-- Block coordinates `(a, b) : Fin n × Fin n` of a cell in a generalized `n^2 × n^2` grid. -/
def blockOfCellGen (n : ℕ) (c : CellGen n) : Fin n × Fin n :=
  (((Matrix.sudokuBlockEquiv n).symm c.1).1, ((Matrix.sudokuBlockEquiv n).symm c.2).1)

lemma blockOfCellGen_def (n : ℕ) (c : CellGen n) :
    blockOfCellGen n c =
      (((Matrix.sudokuBlockEquiv n).symm c.1).1, ((Matrix.sudokuBlockEquiv n).symm c.2).1) := rfl

@[simp, grind =]
lemma blockOfCellGen_sudokuBlockEquiv (n : ℕ) (k i l j : Fin n) :
    blockOfCellGen n (Matrix.sudokuBlockEquiv n (k, i), Matrix.sudokuBlockEquiv n (l, j)) =
      (k, l) := by
  simp only [blockOfCellGen, Equiv.symm_apply_apply]

/-- Two cells share a unit (row, column, or `n × n` block) in an `n^2 × n^2` grid. -/
def ShareUnitGen (n : ℕ) (u v : CellGen n) : Prop :=
  u.1 = v.1 ∨ u.2 = v.2 ∨ blockOfCellGen n u = blockOfCellGen n v

lemma shareUnitGen_def (n : ℕ) (u v : CellGen n) :
    ShareUnitGen n u v = (u.1 = v.1 ∨ u.2 = v.2 ∨ blockOfCellGen n u = blockOfCellGen n v) := rfl

@[simp, grind =]
lemma shareUnitGen_iff {n : ℕ} {u v : CellGen n} :
    ShareUnitGen n u v ↔ u.1 = v.1 ∨ u.2 = v.2 ∨ blockOfCellGen n u = blockOfCellGen n v :=
  Iff.rfl

/-- Decidability of `ShareUnitGen`. -/
instance decidableShareUnitGen (n : ℕ) (u v : CellGen n) : Decidable (ShareUnitGen n u v) :=
  inferInstanceAs (Decidable (u.1 = v.1 ∨ u.2 = v.2 ∨ blockOfCellGen n u = blockOfCellGen n v))

lemma ShareUnitGen.symm {n : ℕ} {u v : CellGen n} (h : ShareUnitGen n u v) :
    ShareUnitGen n v u := by
  rcases h with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr h.symm)

lemma IsCompletedGridGen.ne_of_shareUnitGen {n : ℕ} {z : SudokuGridGen n}
    (hz : IsCompletedGridGen n z) {u v : CellGen n} (hne : u ≠ v) (hu : ShareUnitGen n u v) :
    z u.1 u.2 ≠ z v.1 v.2 := by
  rcases hu with hr | hc | hb
  · intro heq
    exact hne (Prod.ext hr (hz.row_injective u.1 (heq.trans (by rw [hr]))))
  · intro heq
    exact hne (Prod.ext (hz.col_injective u.2 (heq.trans (by rw [hc]))) hc)
  · intro heq
    apply hne
    obtain ⟨⟨ku, iu⟩, hku⟩ := (Matrix.sudokuBlockEquiv n).surjective u.1
    obtain ⟨⟨lu, ju⟩, hlu⟩ := (Matrix.sudokuBlockEquiv n).surjective u.2
    obtain ⟨⟨kv, iv⟩, hkv⟩ := (Matrix.sudokuBlockEquiv n).surjective v.1
    obtain ⟨⟨lv, jv⟩, hlv⟩ := (Matrix.sudokuBlockEquiv n).surjective v.2
    have hbu : blockOfCellGen n u = (ku, lu) := by
      have h' : u = (Matrix.sudokuBlockEquiv n (ku, iu), Matrix.sudokuBlockEquiv n (lu, ju)) :=
        Prod.ext hku.symm hlu.symm
      rw [h', blockOfCellGen_sudokuBlockEquiv]
    have hbv : blockOfCellGen n v = (kv, lv) := by
      have h' : v = (Matrix.sudokuBlockEquiv n (kv, iv), Matrix.sudokuBlockEquiv n (lv, jv)) :=
        Prod.ext hkv.symm hlv.symm
      rw [h', blockOfCellGen_sudokuBlockEquiv]
    rw [hbu, hbv] at hb
    rcases Prod.mk.inj hb with ⟨hk, hl⟩
    subst hk hl
    have heq' : z (Matrix.sudokuBlockEquiv n (ku, iu)) (Matrix.sudokuBlockEquiv n (lu, ju)) =
        z (Matrix.sudokuBlockEquiv n (ku, iv)) (Matrix.sudokuBlockEquiv n (lu, jv)) := by
      simpa [hku, hlu, hkv, hlv] using heq
    have hp := hz.subblock_injective ku lu (a₁ := (iu, ju)) (a₂ := (iv, jv)) heq'
    rcases Prod.mk.inj hp with ⟨hi, hj⟩
    subst hi hj
    exact Prod.ext (hku.symm.trans hkv) (hlu.symm.trans hlv)

/-- The finite set of cells in row `i` of an `n^2 × n^2` grid. -/
def rowCellsGen (n : ℕ) (i : Fin (n ^ 2)) : Finset (CellGen n) :=
  Finset.univ.filter fun c : CellGen n ↦ c.1 = i

lemma rowCellsGen_def (n : ℕ) (i : Fin (n ^ 2)) :
    rowCellsGen n i = Finset.univ.filter fun c : CellGen n ↦ c.1 = i := rfl

@[simp, grind =]
lemma mem_rowCellsGen_iff {n : ℕ} {i : Fin (n ^ 2)} {c : CellGen n} :
    c ∈ rowCellsGen n i ↔ c.1 = i := by
  simp [rowCellsGen]

/-- The finite set of cells in column `j` of an `n^2 × n^2` grid. -/
def colCellsGen (n : ℕ) (j : Fin (n ^ 2)) : Finset (CellGen n) :=
  Finset.univ.filter fun c : CellGen n ↦ c.2 = j

lemma colCellsGen_def (n : ℕ) (j : Fin (n ^ 2)) :
    colCellsGen n j = Finset.univ.filter fun c : CellGen n ↦ c.2 = j := rfl

@[simp, grind =]
lemma mem_colCellsGen_iff {n : ℕ} {j : Fin (n ^ 2)} {c : CellGen n} :
    c ∈ colCellsGen n j ↔ c.2 = j := by
  simp [colCellsGen]

/-- The finite set of cells in block `(k, l)` of an `n^2 × n^2` grid. -/
def blockCellsGen (n : ℕ) (k l : Fin n) : Finset (CellGen n) :=
  Finset.univ.filter fun c : CellGen n ↦ blockOfCellGen n c = (k, l)

lemma blockCellsGen_def (n : ℕ) (k l : Fin n) :
    blockCellsGen n k l =
      Finset.univ.filter fun c : CellGen n ↦ blockOfCellGen n c = (k, l) := rfl

@[simp, grind =]
lemma mem_blockCellsGen_iff {n : ℕ} {k l : Fin n} {c : CellGen n} :
    c ∈ blockCellsGen n k l ↔ blockOfCellGen n c = (k, l) := by
  simp [blockCellsGen]

/-- Generalized continuous assignment tensor over
`Fin (n ^ 2) → Fin (n ^ 2) → Fin (n ^ 2) → ℝ`. -/
abbrev AssignmentVarGen (n : ℕ) : Type := Fin (n ^ 2) → Fin (n ^ 2) → Fin (n ^ 2) → ℝ

/-- Generalized assignment Sudoku linear equalities over `ℝ`. -/
def AssignmentSatisfiesSudokuGen (n : ℕ) (x : AssignmentVarGen n) : Prop :=
  (∀ j k : Fin (n ^ 2), ∑ i : Fin (n ^ 2), x i j k = 1) ∧
  (∀ i k : Fin (n ^ 2), ∑ j : Fin (n ^ 2), x i j k = 1) ∧
  (∀ a b : Fin n, ∀ k : Fin (n ^ 2),
    ∑ p : Fin n × Fin n,
      x (Matrix.sudokuBlockEquiv n (a, p.1)) (Matrix.sudokuBlockEquiv n (b, p.2)) k = 1) ∧
  (∀ i j : Fin (n ^ 2), ∑ k : Fin (n ^ 2), x i j k = 1)

lemma assignmentSatisfiesSudokuGen_def (n : ℕ) (x : AssignmentVarGen n) :
    AssignmentSatisfiesSudokuGen n x =
      ((∀ j k : Fin (n ^ 2), ∑ i : Fin (n ^ 2), x i j k = 1) ∧
       (∀ i k : Fin (n ^ 2), ∑ j : Fin (n ^ 2), x i j k = 1) ∧
       (∀ a b : Fin n, ∀ k : Fin (n ^ 2),
         ∑ p : Fin n × Fin n,
           x (Matrix.sudokuBlockEquiv n (a, p.1)) (Matrix.sudokuBlockEquiv n (b, p.2)) k = 1) ∧
       (∀ i j : Fin (n ^ 2), ∑ k : Fin (n ^ 2), x i j k = 1)) := rfl

@[simp, grind =]
lemma assignmentSatisfiesSudokuGen_iff {n : ℕ} {x : AssignmentVarGen n} :
    AssignmentSatisfiesSudokuGen n x ↔
      (∀ j k : Fin (n ^ 2), ∑ i : Fin (n ^ 2), x i j k = 1) ∧
      (∀ i k : Fin (n ^ 2), ∑ j : Fin (n ^ 2), x i j k = 1) ∧
      (∀ a b : Fin n, ∀ k : Fin (n ^ 2),
        ∑ p : Fin n × Fin n,
          x (Matrix.sudokuBlockEquiv n (a, p.1)) (Matrix.sudokuBlockEquiv n (b, p.2)) k = 1) ∧
      (∀ i j : Fin (n ^ 2), ∑ k : Fin (n ^ 2), x i j k = 1) := Iff.rfl

/-- Generalized assignment clue equalities `x_{ijd} = 1` whenever `P i j = some d`. -/
def AssignmentSatisfiesCluesGen (n : ℕ) (P : SudokuPuzzleGen n) (x : AssignmentVarGen n) : Prop :=
  ∀ i j d : Fin (n ^ 2), P i j = some d → x i j d = 1

lemma assignmentSatisfiesCluesGen_def (n : ℕ) (P : SudokuPuzzleGen n) (x : AssignmentVarGen n) :
    AssignmentSatisfiesCluesGen n P x =
      ∀ i j d : Fin (n ^ 2), P i j = some d → x i j d = 1 := rfl

@[simp, grind =]
lemma assignmentSatisfiesCluesGen_iff {n : ℕ} {P : SudokuPuzzleGen n} {x : AssignmentVarGen n} :
    AssignmentSatisfiesCluesGen n P x ↔
      ∀ i j d : Fin (n ^ 2), P i j = some d → x i j d = 1 := Iff.rfl

/-- Generalized continuous LP relaxation feasibility (`0 ≤ x_{ijk} ≤ 1`). -/
def AssignmentLPFeasibleGen (n : ℕ) (P : SudokuPuzzleGen n) (x : AssignmentVarGen n) : Prop :=
  (∀ i j k : Fin (n ^ 2), 0 ≤ x i j k ∧ x i j k ≤ 1) ∧
  AssignmentSatisfiesSudokuGen n x ∧ AssignmentSatisfiesCluesGen n P x

lemma assignmentLPFeasibleGen_def (n : ℕ) (P : SudokuPuzzleGen n) (x : AssignmentVarGen n) :
    AssignmentLPFeasibleGen n P x =
      ((∀ i j k : Fin (n ^ 2), 0 ≤ x i j k ∧ x i j k ≤ 1) ∧
       AssignmentSatisfiesSudokuGen n x ∧ AssignmentSatisfiesCluesGen n P x) := rfl

@[simp, grind =]
lemma assignmentLPFeasibleGen_iff {n : ℕ} {P : SudokuPuzzleGen n} {x : AssignmentVarGen n} :
    AssignmentLPFeasibleGen n P x ↔
      (∀ i j k : Fin (n ^ 2), 0 ≤ x i j k ∧ x i j k ≤ 1) ∧
      AssignmentSatisfiesSudokuGen n x ∧ AssignmentSatisfiesCluesGen n P x := Iff.rfl

/-- Canonical indicator assignment vector of a generalized Sudoku grid `z`. -/
def assignmentOfGridGen (n : ℕ) (z : SudokuGridGen n) : AssignmentVarGen n :=
  fun i j k ↦ z.sudokuIndicatorFinSq (R := ℝ) k i j

lemma assignmentOfGridGen_def (n : ℕ) (z : SudokuGridGen n) :
    assignmentOfGridGen n z = fun i j k ↦ z.sudokuIndicatorFinSq (R := ℝ) k i j := rfl

@[simp, grind =]
lemma assignmentOfGridGen_apply (n : ℕ) (z : SudokuGridGen n) (i j k : Fin (n ^ 2)) :
    assignmentOfGridGen n z i j k = if z i j = k then 1 else 0 := rfl

lemma assignmentOfGridGen_eq_one_iff (n : ℕ) (z : SudokuGridGen n) (i j k : Fin (n ^ 2)) :
    assignmentOfGridGen n z i j k = 1 ↔ z i j = k := by
  rw [assignmentOfGridGen_apply]
  split_ifs with h <;> simp [h]

private lemma sum_eq_one_of_bijective_gen {α β : Type*} [Fintype α] [DecidableEq β]
    {f : α → β} (hf : Function.Bijective f) (y : β) :
    (∑ x : α, if f x = y then (1 : ℝ) else 0) = 1 := by
  classical
  obtain ⟨x0, hx0⟩ := hf.2 y
  rw [Finset.sum_eq_single x0]
  · simp [hx0]
  · intro x _ hne
    have : f x ≠ y := fun h ↦ hne (hf.1 (h.trans hx0.symm))
    simp [this]
  · intro hm
    exact absurd (Finset.mem_univ x0) hm

lemma IsCompletionGen.assignmentLPFeasibleGen {n : ℕ} {P : SudokuPuzzleGen n}
    {z : SudokuGridGen n} (hz : IsCompletionGen n P z) :
    AssignmentLPFeasibleGen n P (assignmentOfGridGen n z) := by
  refine ⟨fun i j k ↦ ?_, ⟨fun j k ↦ ?_, fun i k ↦ ?_, fun a b k ↦ ?_, fun i j ↦ ?_⟩, ?_⟩
  · rw [assignmentOfGridGen_apply]
    split_ifs <;> norm_num
  · simpa [assignmentOfGridGen_apply] using sum_eq_one_of_bijective_gen (hz.1.col_bijective j) k
  · simpa [assignmentOfGridGen_apply] using sum_eq_one_of_bijective_gen (hz.1.row_bijective i) k
  · simpa [assignmentOfGridGen_apply] using
      sum_eq_one_of_bijective_gen (hz.1.block_bijective a b) k
  · simp only [assignmentOfGridGen_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  · intro i j d hp
    exact (assignmentOfGridGen_eq_one_iff n z i j d).mpr (hz.2 i j d hp)

/-- `9 × 9` specialization bridge for `IsCompletionGen`. -/
lemma isCompletionGen_three_iff (P : SudokuPuzzle) (z : SudokuGrid) :
    IsCompletionGen 3 P z ↔ IsCompletion P z := Iff.rfl

/-- `9 × 9` specialization bridge for `HasUniqueCompletionGen`. -/
lemma hasUniqueCompletionGen_three_iff (P : SudokuPuzzle) (zbar : SudokuGrid) :
    HasUniqueCompletionGen 3 P zbar ↔ HasUniqueCompletion P zbar := Iff.rfl

/-- `9 × 9` specialization bridge for `AssignmentLPFeasibleGen`. -/
lemma assignmentLPFeasibleGen_three_iff (P : SudokuPuzzle) (x : AssignmentVar) :
    AssignmentLPFeasibleGen 3 P x ↔ AssignmentLPFeasible P x := Iff.rfl

/-! ### Unit sums and LP forcing helpers -/

private lemma sum_rowCellsGen {n : ℕ} (f : CellGen n → ℝ) (i : Fin (n ^ 2)) :
    ∑ c ∈ rowCellsGen n i, f c = ∑ j : Fin (n ^ 2), f (i, j) := by
  refine Finset.sum_bij (fun c _ ↦ c.2) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro c₁ hc₁ c₂ hc₂ h
    rw [mem_rowCellsGen_iff] at hc₁ hc₂
    exact Prod.ext (hc₁.trans hc₂.symm) h
  · intro j _
    exact ⟨(i, j), mem_rowCellsGen_iff.mpr rfl, rfl⟩
  · intro c hc
    rw [mem_rowCellsGen_iff] at hc
    rw [← hc]

private lemma sum_colCellsGen {n : ℕ} (f : CellGen n → ℝ) (j : Fin (n ^ 2)) :
    ∑ c ∈ colCellsGen n j, f c = ∑ i : Fin (n ^ 2), f (i, j) := by
  refine Finset.sum_bij (fun c _ ↦ c.1) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro c₁ hc₁ c₂ hc₂ h
    rw [mem_colCellsGen_iff] at hc₁ hc₂
    exact Prod.ext h (hc₁.trans hc₂.symm)
  · intro i _
    exact ⟨(i, j), mem_colCellsGen_iff.mpr rfl, rfl⟩
  · intro c hc
    rw [mem_colCellsGen_iff] at hc
    rw [← hc]

private lemma sum_blockCellsGen {n : ℕ} (f : CellGen n → ℝ) (k l : Fin n) :
    ∑ c ∈ blockCellsGen n k l, f c =
      ∑ p : Fin n × Fin n,
        f (Matrix.sudokuBlockEquiv n (k, p.1), Matrix.sudokuBlockEquiv n (l, p.2)) := by
  refine Finset.sum_bij
    (fun c _ ↦ (((Matrix.sudokuBlockEquiv n).symm c.1).2,
      ((Matrix.sudokuBlockEquiv n).symm c.2).2))
    (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
  · intro c₁ hc₁ c₂ hc₂ h
    rw [mem_blockCellsGen_iff] at hc₁ hc₂
    have hb1 : (((Matrix.sudokuBlockEquiv n).symm c₁.1).1,
        ((Matrix.sudokuBlockEquiv n).symm c₁.2).1) = (k, l) := hc₁
    have hb2 : (((Matrix.sudokuBlockEquiv n).symm c₂.1).1,
        ((Matrix.sudokuBlockEquiv n).symm c₂.2).1) = (k, l) := hc₂
    have h1 := Prod.ext ((Prod.mk.inj hb1).1.trans (Prod.mk.inj hb2).1.symm) (Prod.mk.inj h).1
    have h2 := Prod.ext ((Prod.mk.inj hb1).2.trans (Prod.mk.inj hb2).2.symm) (Prod.mk.inj h).2
    exact Prod.ext ((Matrix.sudokuBlockEquiv n).symm.injective h1)
      ((Matrix.sudokuBlockEquiv n).symm.injective h2)
  · intro p _
    refine ⟨(Matrix.sudokuBlockEquiv n (k, p.1), Matrix.sudokuBlockEquiv n (l, p.2)),
      mem_blockCellsGen_iff.mpr (blockOfCellGen_sudokuBlockEquiv n k p.1 l p.2), ?_⟩
    simp only [Equiv.symm_apply_apply]
  · intro c hc
    rw [mem_blockCellsGen_iff, blockOfCellGen_def] at hc
    rcases Prod.mk.inj hc with ⟨hk, hl⟩
    congr 1
    exact Prod.ext
      (by rw [← hk]; exact ((Matrix.sudokuBlockEquiv n).apply_symm_apply c.1).symm)
      (by rw [← hl]; exact ((Matrix.sudokuBlockEquiv n).apply_symm_apply c.2).symm)

private lemma eq_zero_of_sum_eq_one {α : Type*} {s : Finset α}
    {f : α → ℝ} (hf : ∀ a ∈ s, 0 ≤ f a) (hsum : ∑ a ∈ s, f a = 1)
    {a₀ a₁ : α} (ha₀ : a₀ ∈ s) (ha₁ : a₁ ∈ s) (hval : f a₀ = 1) (hne : a₁ ≠ a₀) :
    f a₁ = 0 := by
  classical
  have hsub : ({a₀, a₁} : Finset α) ⊆ s :=
    Finset.insert_subset_iff.mpr ⟨ha₀, Finset.singleton_subset_iff.mpr ha₁⟩
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun a ha _ ↦ hf a ha
  rw [Finset.sum_pair hne.symm, hval] at hle
  have h0 : 0 ≤ f a₁ := hf a₁ ha₁
  linarith

private lemma eq_one_of_sum_eq_one_others_zero {α : Type*} {s : Finset α}
    {f : α → ℝ} (hsum : ∑ a ∈ s, f a = 1) {a₀ : α} (ha₀ : a₀ ∈ s)
    (hzeros : ∀ a ∈ s, a ≠ a₀ → f a = 0) : f a₀ = 1 := by
  classical
  rw [← hsum, Finset.sum_eq_single a₀]
  · intro a ha hne
    exact hzeros a ha hne
  · intro hm
    exact absurd ha₀ hm

lemma AssignmentLPFeasibleGen.eq_zero_of_ne_digit {n : ℕ} {Q : SudokuPuzzleGen n}
    {x : AssignmentVarGen n} (hx : AssignmentLPFeasibleGen n Q x) {u : CellGen n}
    {d d' : Fin (n ^ 2)} (hd : x u.1 u.2 d = 1) (hne : d' ≠ d) : x u.1 u.2 d' = 0 :=
  eq_zero_of_sum_eq_one (fun k _ ↦ (hx.1 u.1 u.2 k).1) (hx.2.1.2.2.2 u.1 u.2)
    (Finset.mem_univ d) (Finset.mem_univ d') hd hne

lemma AssignmentLPFeasibleGen.eq_zero_of_shareUnit {n : ℕ} {Q : SudokuPuzzleGen n}
    {x : AssignmentVarGen n} (hx : AssignmentLPFeasibleGen n Q x) {u v : CellGen n}
    {d : Fin (n ^ 2)} (hu : x u.1 u.2 d = 1) (hne : v ≠ u) (hunit : ShareUnitGen n u v) :
    x v.1 v.2 d = 0 := by
  rcases hunit with hr | hc | hb
  · have hsum : ∑ c ∈ rowCellsGen n u.1, x c.1 c.2 d = 1 := by
      rw [sum_rowCellsGen]
      exact hx.2.1.2.1 u.1 d
    exact eq_zero_of_sum_eq_one (fun c _ ↦ (hx.1 c.1 c.2 d).1) hsum
      (mem_rowCellsGen_iff.mpr rfl) (mem_rowCellsGen_iff.mpr hr.symm) hu hne
  · have hsum : ∑ c ∈ colCellsGen n u.2, x c.1 c.2 d = 1 := by
      rw [sum_colCellsGen]
      exact hx.2.1.1 u.2 d
    exact eq_zero_of_sum_eq_one (fun c _ ↦ (hx.1 c.1 c.2 d).1) hsum
      (mem_colCellsGen_iff.mpr rfl) (mem_colCellsGen_iff.mpr hc.symm) hu hne
  · let b := blockOfCellGen n u
    have hsum : ∑ c ∈ blockCellsGen n b.1 b.2, x c.1 c.2 d = 1 := by
      rw [sum_blockCellsGen]
      exact hx.2.1.2.2.1 b.1 b.2 d
    exact eq_zero_of_sum_eq_one (fun c _ ↦ (hx.1 c.1 c.2 d).1) hsum
      (mem_blockCellsGen_iff.mpr rfl) (mem_blockCellsGen_iff.mpr hb.symm) hu hne

/-! ### Naked singles, hidden singles, and stepwise trace -/

/-- Candidate digits for cell `c` in `Q`: digits not appearing in any peer sharing a unit. -/
def candidatesGen (n : ℕ) (Q : SudokuPuzzleGen n) (c : CellGen n) : Finset (Fin (n ^ 2)) :=
  Finset.univ.filter fun d : Fin (n ^ 2) ↦
    ∀ c' : CellGen n, c' ≠ c → ShareUnitGen n c c' → Q c'.1 c'.2 ≠ some d

lemma candidatesGen_def (n : ℕ) (Q : SudokuPuzzleGen n) (c : CellGen n) :
    candidatesGen n Q c = Finset.univ.filter fun d : Fin (n ^ 2) ↦
      ∀ c' : CellGen n, c' ≠ c → ShareUnitGen n c c' → Q c'.1 c'.2 ≠ some d := rfl

@[simp, grind =]
lemma mem_candidatesGen_iff {n : ℕ} {Q : SudokuPuzzleGen n} {c : CellGen n}
    {d : Fin (n ^ 2)} :
    d ∈ candidatesGen n Q c ↔
      ∀ c' : CellGen n, c' ≠ c → ShareUnitGen n c c' → Q c'.1 c'.2 ≠ some d := by
  simp [candidatesGen]

lemma IsCompletionGen.mem_candidatesGen {n : ℕ} {Q : SudokuPuzzleGen n} {z : SudokuGridGen n}
    (hz : IsCompletionGen n Q z) (c : CellGen n) : z c.1 c.2 ∈ candidatesGen n Q c := by
  rw [mem_candidatesGen_iff]
  intro c' hne hu hq
  have hneq := hz.1.ne_of_shareUnitGen hne.symm hu
  have hzc' := hz.2 c'.1 c'.2 (z c.1 c.2) hq
  exact hneq hzc'.symm

/-- `(c, d)` is a naked single in `Q`: `c` is empty and has `{d}` as its unique candidate. -/
def IsNakedSingle (n : ℕ) (Q : SudokuPuzzleGen n) (c : CellGen n) (d : Fin (n ^ 2)) : Prop :=
  Q c.1 c.2 = none ∧ candidatesGen n Q c = {d}

lemma isNakedSingle_def (n : ℕ) (Q : SudokuPuzzleGen n) (c : CellGen n) (d : Fin (n ^ 2)) :
    IsNakedSingle n Q c d = (Q c.1 c.2 = none ∧ candidatesGen n Q c = {d}) := rfl

@[simp, grind =]
lemma isNakedSingle_iff {n : ℕ} {Q : SudokuPuzzleGen n} {c : CellGen n} {d : Fin (n ^ 2)} :
    IsNakedSingle n Q c d ↔ Q c.1 c.2 = none ∧ candidatesGen n Q c = {d} := Iff.rfl

/-- Decidability of `IsNakedSingle`. -/
instance decidableIsNakedSingle (n : ℕ) (Q : SudokuPuzzleGen n) (c : CellGen n)
    (d : Fin (n ^ 2)) : Decidable (IsNakedSingle n Q c d) :=
  inferInstanceAs (Decidable (Q c.1 c.2 = none ∧ candidatesGen n Q c = {d}))

/-- `(c, d)` is a hidden single within unit `U` in `Q`. -/
def IsHiddenSingleInUnit (n : ℕ) (Q : SudokuPuzzleGen n) (U : Finset (CellGen n))
    (c : CellGen n) (d : Fin (n ^ 2)) : Prop :=
  c ∈ U ∧ Q c.1 c.2 = none ∧ d ∈ candidatesGen n Q c ∧
  (∀ c' ∈ U, Q c'.1 c'.2 ≠ some d) ∧
  (∀ c' ∈ U, c' ≠ c → Q c'.1 c'.2 = none → d ∉ candidatesGen n Q c')

lemma isHiddenSingleInUnit_def (n : ℕ) (Q : SudokuPuzzleGen n) (U : Finset (CellGen n))
    (c : CellGen n) (d : Fin (n ^ 2)) :
    IsHiddenSingleInUnit n Q U c d =
      (c ∈ U ∧ Q c.1 c.2 = none ∧ d ∈ candidatesGen n Q c ∧
       (∀ c' ∈ U, Q c'.1 c'.2 ≠ some d) ∧
       (∀ c' ∈ U, c' ≠ c → Q c'.1 c'.2 = none → d ∉ candidatesGen n Q c')) := rfl

@[simp, grind =]
lemma isHiddenSingleInUnit_iff {n : ℕ} {Q : SudokuPuzzleGen n} {U : Finset (CellGen n)}
    {c : CellGen n} {d : Fin (n ^ 2)} :
    IsHiddenSingleInUnit n Q U c d ↔
      c ∈ U ∧ Q c.1 c.2 = none ∧ d ∈ candidatesGen n Q c ∧
      (∀ c' ∈ U, Q c'.1 c'.2 ≠ some d) ∧
      (∀ c' ∈ U, c' ≠ c → Q c'.1 c'.2 = none → d ∉ candidatesGen n Q c') := Iff.rfl

/-- Decidability of `IsHiddenSingleInUnit`. -/
instance decidableIsHiddenSingleInUnit (n : ℕ) (Q : SudokuPuzzleGen n) (U : Finset (CellGen n))
    (c : CellGen n) (d : Fin (n ^ 2)) : Decidable (IsHiddenSingleInUnit n Q U c d) :=
  inferInstanceAs (Decidable (c ∈ U ∧ Q c.1 c.2 = none ∧ d ∈ candidatesGen n Q c ∧
    (∀ c' ∈ U, Q c'.1 c'.2 ≠ some d) ∧
    (∀ c' ∈ U, c' ≠ c → Q c'.1 c'.2 = none → d ∉ candidatesGen n Q c')))

/-- `(c, d)` is a hidden single in `Q` if it is a hidden single in its row, column, or block. -/
def IsHiddenSingle (n : ℕ) (Q : SudokuPuzzleGen n) (c : CellGen n) (d : Fin (n ^ 2)) : Prop :=
  IsHiddenSingleInUnit n Q (rowCellsGen n c.1) c d ∨
  IsHiddenSingleInUnit n Q (colCellsGen n c.2) c d ∨
  IsHiddenSingleInUnit n Q (blockCellsGen n (blockOfCellGen n c).1 (blockOfCellGen n c).2) c d

lemma isHiddenSingle_def (n : ℕ) (Q : SudokuPuzzleGen n) (c : CellGen n) (d : Fin (n ^ 2)) :
    IsHiddenSingle n Q c d =
      (IsHiddenSingleInUnit n Q (rowCellsGen n c.1) c d ∨
       IsHiddenSingleInUnit n Q (colCellsGen n c.2) c d ∨
       IsHiddenSingleInUnit n Q
         (blockCellsGen n (blockOfCellGen n c).1 (blockOfCellGen n c).2) c d) := rfl

@[simp, grind =]
lemma isHiddenSingle_iff {n : ℕ} {Q : SudokuPuzzleGen n} {c : CellGen n} {d : Fin (n ^ 2)} :
    IsHiddenSingle n Q c d ↔
      IsHiddenSingleInUnit n Q (rowCellsGen n c.1) c d ∨
      IsHiddenSingleInUnit n Q (colCellsGen n c.2) c d ∨
      IsHiddenSingleInUnit n Q
        (blockCellsGen n (blockOfCellGen n c).1 (blockOfCellGen n c).2) c d := Iff.rfl

/-- Decidability of `IsHiddenSingle`. -/
instance decidableIsHiddenSingle (n : ℕ) (Q : SudokuPuzzleGen n) (c : CellGen n)
    (d : Fin (n ^ 2)) : Decidable (IsHiddenSingle n Q c d) :=
  inferInstanceAs (Decidable (IsHiddenSingleInUnit n Q (rowCellsGen n c.1) c d ∨
    IsHiddenSingleInUnit n Q (colCellsGen n c.2) c d ∨
    IsHiddenSingleInUnit n Q
      (blockCellsGen n (blockOfCellGen n c).1 (blockOfCellGen n c).2) c d))

/-- Filling cell `c` with digit `d` in puzzle `Q`. -/
def applySingle {n : ℕ} (Q : SudokuPuzzleGen n) (c : CellGen n) (d : Fin (n ^ 2)) :
    SudokuPuzzleGen n :=
  Matrix.of fun i j ↦ if (i, j) = c then some d else Q i j

lemma applySingle_def {n : ℕ} (Q : SudokuPuzzleGen n) (c : CellGen n) (d : Fin (n ^ 2)) :
    applySingle Q c d = Matrix.of fun i j ↦ if (i, j) = c then some d else Q i j := rfl

@[simp, grind =]
lemma applySingle_apply {n : ℕ} (Q : SudokuPuzzleGen n) (c : CellGen n) (d : Fin (n ^ 2))
    (i j : Fin (n ^ 2)) :
    applySingle Q c d i j = if (i, j) = c then some d else Q i j := rfl

/-- One naked or hidden single propagation step from `Q` to `Q'`. -/
def SinglesStep (n : ℕ) (Q Q' : SudokuPuzzleGen n) : Prop :=
  ∃ c d, (IsNakedSingle n Q c d ∨ IsHiddenSingle n Q c d) ∧ Q' = applySingle Q c d

lemma singlesStep_def (n : ℕ) (Q Q' : SudokuPuzzleGen n) :
    SinglesStep n Q Q' =
      ∃ c d, (IsNakedSingle n Q c d ∨ IsHiddenSingle n Q c d) ∧ Q' = applySingle Q c d := rfl

@[simp, grind =]
lemma singlesStep_iff {n : ℕ} {Q Q' : SudokuPuzzleGen n} :
    SinglesStep n Q Q' ↔
      ∃ c d, (IsNakedSingle n Q c d ∨ IsHiddenSingle n Q c d) ∧ Q' = applySingle Q c d := Iff.rfl

/-- Exact-length chain of `k` singles propagation steps. -/
inductive SinglesSteps (n : ℕ) : ℕ → SudokuPuzzleGen n → SudokuPuzzleGen n → Prop
  | refl (Q : SudokuPuzzleGen n) : SinglesSteps n 0 Q Q
  | step {k : ℕ} {Q Q' Q'' : SudokuPuzzleGen n} :
      SinglesStep n Q Q' → SinglesSteps n k Q' Q'' → SinglesSteps n (k + 1) Q Q''

lemma AssignmentLPFeasibleGen.eq_zero_of_not_mem_candidates {n : ℕ} {Q : SudokuPuzzleGen n}
    {x : AssignmentVarGen n} (hx : AssignmentLPFeasibleGen n Q x) {c : CellGen n}
    {d : Fin (n ^ 2)} (hnot : d ∉ candidatesGen n Q c) : x c.1 c.2 d = 0 := by
  rw [mem_candidatesGen_iff] at hnot
  push Not at hnot
  obtain ⟨c', hne, hu, hsome⟩ := hnot
  exact hx.eq_zero_of_shareUnit (hx.2.2 c'.1 c'.2 d hsome) hne.symm hu.symm

private lemma AssignmentLPFeasibleGen.eq_one_of_hiddenSingleInUnit {n : ℕ}
    {Q : SudokuPuzzleGen n} {x : AssignmentVarGen n} (hx : AssignmentLPFeasibleGen n Q x)
    {U : Finset (CellGen n)} {c : CellGen n} {d : Fin (n ^ 2)}
    (hsum : ∑ w ∈ U, x w.1 w.2 d = 1) (hs : IsHiddenSingleInUnit n Q U c d) :
    x c.1 c.2 d = 1 := by
  refine eq_one_of_sum_eq_one_others_zero hsum hs.1 fun c' hc' hne ↦ ?_
  cases hq : Q c'.1 c'.2 with
  | none =>
    exact hx.eq_zero_of_not_mem_candidates (hs.2.2.2.2 c' hc' hne hq)
  | some d' =>
    have hdne : d ≠ d' := fun heq ↦ hs.2.2.2.1 c' hc' (heq ▸ hq)
    exact hx.eq_zero_of_ne_digit (hx.2.2 c'.1 c'.2 d' hq) hdne

/-- Every naked or hidden single forces `x c.1 c.2 d = 1` in any assignment LP solution. -/
theorem AssignmentLPFeasibleGen.eq_one_of_single {n : ℕ} {Q : SudokuPuzzleGen n}
    {x : AssignmentVarGen n} (hx : AssignmentLPFeasibleGen n Q x) {c : CellGen n}
    {d : Fin (n ^ 2)} (hs : IsNakedSingle n Q c d ∨ IsHiddenSingle n Q c d) :
    x c.1 c.2 d = 1 := by
  rcases hs with hnak | hhid
  · refine eq_one_of_sum_eq_one_others_zero (hx.2.1.2.2.2 c.1 c.2) (Finset.mem_univ d)
      fun d' _ hne ↦ ?_
    have hnot : d' ∉ candidatesGen n Q c := by
      rw [hnak.2, Finset.mem_singleton]
      exact hne
    exact hx.eq_zero_of_not_mem_candidates hnot
  · rcases hhid with hrow | hcol | hblk
    · exact hx.eq_one_of_hiddenSingleInUnit
        (by rw [sum_rowCellsGen]; exact hx.2.1.2.1 c.1 d) hrow
    · exact hx.eq_one_of_hiddenSingleInUnit
        (by rw [sum_colCellsGen]; exact hx.2.1.1 c.2 d) hcol
    · exact hx.eq_one_of_hiddenSingleInUnit
        (by rw [sum_blockCellsGen]
            exact hx.2.1.2.2.1 (blockOfCellGen n c).1 (blockOfCellGen n c).2 d) hblk

lemma AssignmentLPFeasibleGen.applySingle {n : ℕ} {Q : SudokuPuzzleGen n}
    {x : AssignmentVarGen n} (hx : AssignmentLPFeasibleGen n Q x) {c : CellGen n}
    {d : Fin (n ^ 2)} (hs : IsNakedSingle n Q c d ∨ IsHiddenSingle n Q c d) :
    AssignmentLPFeasibleGen n (applySingle Q c d) x := by
  refine ⟨hx.1, hx.2.1, fun i j d' h ↦ ?_⟩
  rw [applySingle_apply] at h
  split_ifs at h with hij
  · cases h
    have hcd : (i, j) = c := hij
    cases hcd
    exact hx.eq_one_of_single hs
  · exact hx.2.2 i j d' h

/-- Every naked or hidden single determines the value of any valid Sudoku completion. -/
theorem IsCompletionGen.eq_of_single {n : ℕ} {Q : SudokuPuzzleGen n} {z : SudokuGridGen n}
    (hz : IsCompletionGen n Q z) {c : CellGen n} {d : Fin (n ^ 2)}
    (hs : IsNakedSingle n Q c d ∨ IsHiddenSingle n Q c d) : z c.1 c.2 = d := by
  have hx := hz.assignmentLPFeasibleGen.eq_one_of_single hs
  exact (assignmentOfGridGen_eq_one_iff n z c.1 c.2 d).mp hx

lemma IsCompletionGen.applySingle {n : ℕ} {Q : SudokuPuzzleGen n} {z : SudokuGridGen n}
    (hz : IsCompletionGen n Q z) {c : CellGen n} {d : Fin (n ^ 2)}
    (hs : IsNakedSingle n Q c d ∨ IsHiddenSingle n Q c d) :
    IsCompletionGen n (applySingle Q c d) z := by
  refine ⟨hz.1, fun i j d' h ↦ ?_⟩
  rw [applySingle_apply] at h
  split_ifs at h with hij
  · cases h
    have hcd : (i, j) = c := hij
    cases hcd
    exact hz.eq_of_single hs
  · exact hz.2 i j d' h

/-! ### Provan's theorem (singles special case) and `n ^ 4` step bound -/

/-- Full-clue generalized puzzle extracted from a completed grid `z`. -/
def puzzleOfGridGen {n : ℕ} (z : SudokuGridGen n) : SudokuPuzzleGen n :=
  Matrix.of fun i j ↦ some (z i j)

lemma puzzleOfGridGen_def {n : ℕ} (z : SudokuGridGen n) :
    puzzleOfGridGen z = Matrix.of fun i j ↦ some (z i j) := rfl

@[simp, grind =]
lemma puzzleOfGridGen_apply {n : ℕ} (z : SudokuGridGen n) (i j : Fin (n ^ 2)) :
    puzzleOfGridGen z i j = some (z i j) := rfl

lemma IsCompletionGen.of_reflTransGen_singlesStep {n : ℕ} {P Q : SudokuPuzzleGen n}
    {z : SudokuGridGen n} (hsteps : Relation.ReflTransGen (SinglesStep n) P Q)
    (hz : IsCompletionGen n P z) : IsCompletionGen n Q z := by
  induction hsteps with
  | refl => exact hz
  | tail _ hstep ih =>
    rcases hstep with ⟨c, d, hs, rfl⟩
    exact ih.applySingle hs

lemma AssignmentLPFeasibleGen.of_reflTransGen_singlesStep {n : ℕ} {P Q : SudokuPuzzleGen n}
    {x : AssignmentVarGen n} (hsteps : Relation.ReflTransGen (SinglesStep n) P Q)
    (hx : AssignmentLPFeasibleGen n P x) : AssignmentLPFeasibleGen n Q x := by
  induction hsteps with
  | refl => exact hx
  | tail _ hstep ih =>
    rcases hstep with ⟨c, d, hs, rfl⟩
    exact ih.applySingle hs

/-- Generalized `n^2 × n^2` Provan theorem (singles special case): if naked and hidden singles
complete a solvable puzzle `P` to `zbar`, then `zbar` is the unique completion, the assignment LP
relaxation is the singleton `{assignmentOfGridGen n zbar}`, and adding the reference exclusion
makes the assignment LP relaxation infeasible. -/
theorem prop_singles_gen (n : ℕ) (P : SudokuPuzzleGen n) (zbar : SudokuGridGen n)
    (hsolv : ∃ z : SudokuGridGen n, IsCompletionGen n P z)
    (hsteps : Relation.ReflTransGen (SinglesStep n) P (puzzleOfGridGen zbar)) :
    HasUniqueCompletionGen n P zbar ∧
    (∀ x : AssignmentVarGen n, AssignmentLPFeasibleGen n P x ↔ x = assignmentOfGridGen n zbar) ∧
    (¬ ∃ x : AssignmentVarGen n, AssignmentLPFeasibleGen n P x ∧
      ∑ c : CellGen n, x c.1 c.2 (zbar c.1 c.2) ≤ (n ^ 4 : ℝ) - 1) := by
  have huniq : HasUniqueCompletionGen n P zbar := by
    have hall : ∀ z : SudokuGridGen n, IsCompletionGen n P z → z = zbar := by
      intro z hz
      have hfin := hz.of_reflTransGen_singlesStep hsteps
      ext i j
      exact congrArg Fin.val (hfin.2 i j (zbar i j) (puzzleOfGridGen_apply zbar i j))
    obtain ⟨z0, hz0⟩ := hsolv
    have hz0eq : z0 = zbar := hall z0 hz0
    exact ⟨hz0eq ▸ hz0, hall⟩
  have hsing : ∀ x : AssignmentVarGen n,
      AssignmentLPFeasibleGen n P x ↔ x = assignmentOfGridGen n zbar := by
    intro x
    constructor
    · intro hx
      have hfin := hx.of_reflTransGen_singlesStep hsteps
      funext i j k
      rw [assignmentOfGridGen_apply]
      have h1 : x i j (zbar i j) = 1 := hfin.2.2 i j (zbar i j) (puzzleOfGridGen_apply zbar i j)
      split_ifs with hk
      · exact hk ▸ h1
      · exact hfin.eq_zero_of_ne_digit (u := (i, j)) h1 (Ne.symm hk)
    · rintro rfl
      exact huniq.1.assignmentLPFeasibleGen
  refine ⟨huniq, hsing, ?_⟩
  rintro ⟨x, hx, hexcl⟩
  rw [hsing x] at hx
  subst hx
  have hsum : ∑ c : CellGen n, assignmentOfGridGen n zbar c.1 c.2 (zbar c.1 c.2) =
      (n ^ 4 : ℝ) := by
    have h1 : ∀ c : CellGen n, assignmentOfGridGen n zbar c.1 c.2 (zbar c.1 c.2) = 1 := fun c ↦ by
      simp [assignmentOfGridGen_apply]
    simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_mul]
    norm_cast
    ring
  linarith

/-- `9 × 9` Provan singles special case on the canonical `SudokuPuzzle`, `SudokuGrid`, and
`AssignmentLPFeasible` definitions. -/
theorem lem_singles (P : SudokuPuzzle) (zbar : SudokuGrid)
    (hsolv : ∃ z : SudokuGrid, IsCompletion P z)
    (hsteps : Relation.ReflTransGen (SinglesStep 3) P (puzzleOfGridGen zbar)) :
    HasUniqueCompletion P zbar ∧
    (∀ x : AssignmentVar, AssignmentLPFeasible P x ↔ x = assignmentOfGrid zbar) ∧
    (¬ ∃ x : AssignmentVar, AssignmentLPFeasible P x ∧ assignmentAgreeSum zbar x ≤ 80) := by
  have hgen := prop_singles_gen 3 P zbar hsolv hsteps
  refine ⟨hgen.1, hgen.2.1, ?_⟩
  rintro ⟨x, hx, hexcl⟩
  apply hgen.2.2
  refine ⟨x, hx, ?_⟩
  rw [assignmentAgreeSum_def] at hexcl
  norm_num
  exact hexcl

lemma card_emptyCellsGen_applySingle {n : ℕ} {Q : SudokuPuzzleGen n} {c : CellGen n}
    {d : Fin (n ^ 2)} (hempty : Q c.1 c.2 = none) :
    (emptyCellsGen n (applySingle Q c d)).card + 1 = (emptyCellsGen n Q).card := by
  have herase : emptyCellsGen n (applySingle Q c d) = (emptyCellsGen n Q).erase c := by
    ext u
    simp only [mem_emptyCellsGen_iff, Finset.mem_erase, ne_eq, applySingle_apply]
    constructor
    · intro h
      split_ifs at h with hu
      exact ⟨fun heq ↦ hu (Prod.ext (congrArg Prod.fst heq) (congrArg Prod.snd heq)), h⟩
    · rintro ⟨hne, hq⟩
      have hne' : (u.1, u.2) ≠ c := fun heq ↦ hne (Prod.ext (congrArg Prod.fst heq)
        (congrArg Prod.snd heq))
      simp [hne', hq]
  rw [herase, Finset.card_erase_add_one (mem_emptyCellsGen_iff.mpr hempty)]

lemma SinglesStep.card_emptyCellsGen_add_one {n : ℕ} {Q Q' : SudokuPuzzleGen n}
    (hstep : SinglesStep n Q Q') :
    (emptyCellsGen n Q').card + 1 = (emptyCellsGen n Q).card := by
  rcases hstep with ⟨c, d, hs, rfl⟩
  have hempty : Q c.1 c.2 = none := by
    rcases hs with hnak | hrow | hcol | hblk
    · exact hnak.1
    · exact hrow.2.1
    · exact hcol.2.1
    · exact hblk.2.1
  exact card_emptyCellsGen_applySingle hempty

lemma SinglesSteps.card_emptyCellsGen_add {n k : ℕ} {P Q : SudokuPuzzleGen n}
    (hsteps : SinglesSteps n k P Q) :
    (emptyCellsGen n Q).card + k = (emptyCellsGen n P).card := by
  induction hsteps with
  | refl => simp
  | step h1 _ ih =>
    have hcard := h1.card_emptyCellsGen_add_one
    omega

/-- Any chain of `k` singles steps from `P` has length at most `(emptyCellsGen n P).card`. -/
theorem SinglesSteps.le_card_emptyCellsGen {n k : ℕ} {P Q : SudokuPuzzleGen n}
    (hsteps : SinglesSteps n k P Q) : k ≤ (emptyCellsGen n P).card := by
  have h := hsteps.card_emptyCellsGen_add
  omega

/-- Any chain of `k` singles steps from `P` has length at most `n ^ 4`. -/
theorem SinglesSteps.le_pow_four {n k : ℕ} {P Q : SudokuPuzzleGen n}
    (hsteps : SinglesSteps n k P Q) : k ≤ n ^ 4 :=
  hsteps.le_card_emptyCellsGen.trans (card_emptyCellsGen_le n P)

lemma reflTransGen_singlesStep_iff_exists_singlesSteps {n : ℕ} {P Q : SudokuPuzzleGen n} :
    Relation.ReflTransGen (SinglesStep n) P Q ↔ ∃ k : ℕ, SinglesSteps n k P Q := by
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨0, SinglesSteps.refl Q⟩
    | head h1 _ ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, SinglesSteps.step h1 hk⟩
  · rintro ⟨k, hk⟩
    induction hk with
    | refl => exact Relation.ReflTransGen.refl
    | step h1 _ ih => exact Relation.ReflTransGen.head h1 ih

/-! ### Deterministic synchronous singles closure and `9 × 9` features -/

/-- All digits proposed at cell `c` by naked or hidden singles in `Q`. -/
def cellSingleDigitsGen (n : ℕ) (Q : SudokuPuzzleGen n) (c : CellGen n) :
    Finset (Fin (n ^ 2)) :=
  Finset.univ.filter fun d : Fin (n ^ 2) ↦ IsNakedSingle n Q c d ∨ IsHiddenSingle n Q c d

lemma cellSingleDigitsGen_def (n : ℕ) (Q : SudokuPuzzleGen n) (c : CellGen n) :
    cellSingleDigitsGen n Q c = Finset.univ.filter fun d : Fin (n ^ 2) ↦
      IsNakedSingle n Q c d ∨ IsHiddenSingle n Q c d := rfl

@[simp, grind =]
lemma mem_cellSingleDigitsGen_iff {n : ℕ} {Q : SudokuPuzzleGen n} {c : CellGen n}
    {d : Fin (n ^ 2)} :
    d ∈ cellSingleDigitsGen n Q c ↔ IsNakedSingle n Q c d ∨ IsHiddenSingle n Q c d := by
  simp [cellSingleDigitsGen]

/-- Unique proposed digit at cell `c` in `Q` (picking the minimum candidate when nonempty). -/
def proposedDigitAtGen (n : ℕ) (Q : SudokuPuzzleGen n) (c : CellGen n) :
    Option (Fin (n ^ 2)) :=
  if h : (cellSingleDigitsGen n Q c).Nonempty then
    some ((cellSingleDigitsGen n Q c).min' h)
  else
    none

lemma proposedDigitAtGen_eq_none_iff {n : ℕ} {Q : SudokuPuzzleGen n} {c : CellGen n} :
    proposedDigitAtGen n Q c = none ↔ cellSingleDigitsGen n Q c = ∅ := by
  rw [proposedDigitAtGen]
  split_ifs with h
  · simp [Finset.nonempty_iff_ne_empty.mp h]
  · simp [Finset.not_nonempty_iff_eq_empty.mp h]

lemma proposedDigitAtGen_eq_some_of_singleton {n : ℕ} {Q : SudokuPuzzleGen n} {c : CellGen n}
    {d : Fin (n ^ 2)} (hcard : (cellSingleDigitsGen n Q c).card ≤ 1)
    (hmem : d ∈ cellSingleDigitsGen n Q c) :
    proposedDigitAtGen n Q c = some d := by
  have hne : (cellSingleDigitsGen n Q c).Nonempty := ⟨d, hmem⟩
  rw [proposedDigitAtGen, dite_eq_left hne]
  have hmin := (cellSingleDigitsGen n Q c).min'_mem hne
  have heq : (cellSingleDigitsGen n Q c).min' hne = d := by
    by_contra hneq
    have h2 : 1 < (cellSingleDigitsGen n Q c).card := by
      rw [Finset.one_lt_card]
      exact ⟨_, hmin, d, hmem, hneq⟩
    omega
  rw [heq]

/-- One deterministic synchronous singles round: checks that all proposals agree at every cell and
at least one proposal exists, returning `some Q'` with all proposals applied or `none` to stop. -/
def singlesRoundStep (n : ℕ) (Q : SudokuPuzzleGen n) : Option (SudokuPuzzleGen n) :=
  if (∀ c : CellGen n, (cellSingleDigitsGen n Q c).card ≤ 1) ∧
      (∃ c : CellGen n, (cellSingleDigitsGen n Q c).Nonempty) then
    some (Matrix.of fun i j ↦
      match proposedDigitAtGen n Q (i, j) with
      | some d => some d
      | none => Q i j)
  else
    none

/-- Bounded iteration of synchronous singles rounds for up to `k` rounds, returning `(Q_final,
rounds_applied)`. Stopping when `singlesRoundStep` returns `none` does not increment rounds. -/
def singlesRunGen (n : ℕ) : ℕ → SudokuPuzzleGen n → SudokuPuzzleGen n × ℕ
  | 0, Q => (Q, 0)
  | k + 1, Q =>
    match singlesRoundStep n Q with
    | none => (Q, 0)
    | some Q' =>
      let res := singlesRunGen n k Q'
      (res.1, res.2 + 1)

/-- Deterministic synchronous singles closure of `P` in generalized `n^2 × n^2` Sudoku. -/
def singlesClosureGen (n : ℕ) (P : SudokuPuzzleGen n) : SudokuPuzzleGen n :=
  (singlesRunGen n (n ^ 4) P).1

/-- Number of successful synchronous singles rounds executed on `P`. -/
def singlesRoundsGen (n : ℕ) (P : SudokuPuzzleGen n) : ℕ :=
  (singlesRunGen n (n ^ 4) P).2

lemma singlesClosureGen_def (n : ℕ) (P : SudokuPuzzleGen n) :
    singlesClosureGen n P = (singlesRunGen n (n ^ 4) P).1 := rfl

lemma singlesRoundsGen_def (n : ℕ) (P : SudokuPuzzleGen n) :
    singlesRoundsGen n P = (singlesRunGen n (n ^ 4) P).2 := rfl

private lemma singlesRoundStep_emptyCells_lt {n : ℕ} {Q Q' : SudokuPuzzleGen n}
    (hstep : singlesRoundStep n Q = some Q') :
    (emptyCellsGen n Q').card < (emptyCellsGen n Q).card := by
  rw [singlesRoundStep] at hstep
  split_ifs at hstep with hcond
  cases hstep
  obtain ⟨c0, ⟨d0, hd0⟩⟩ := hcond.2
  have hc0_empty : Q c0.1 c0.2 = none := by
    rw [mem_cellSingleDigitsGen_iff] at hd0
    rcases hd0 with hnak | hrow | hcol | hblk
    · exact hnak.1
    · exact hrow.2.1
    · exact hcol.2.1
    · exact hblk.2.1
  have hsub : emptyCellsGen n (Matrix.of fun i j ↦
      match proposedDigitAtGen n Q (i, j) with | some d => some d | none => Q i j) ⊂
      emptyCellsGen n Q := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨c0, mem_emptyCellsGen_iff.mpr hc0_empty, ?_⟩
      rw [mem_emptyCellsGen_iff, Matrix.of_apply]
      have hsome := proposedDigitAtGen_eq_some_of_singleton (hcond.1 c0) hd0
      simp [hsome]
    · intro c hc
      rw [mem_emptyCellsGen_iff, Matrix.of_apply] at hc
      rw [mem_emptyCellsGen_iff]
      cases hprop : proposedDigitAtGen n Q c with
      | none => simpa [hprop] using hc
      | some d =>
        rw [hprop] at hc
        exact absurd hc (by simp)
  exact Finset.card_lt_card hsub

private lemma candidatesGen_mono_of_clues {n : ℕ} {Q₁ Q₂ : SudokuPuzzleGen n}
    (hclue : ∀ i j d, Q₁ i j = some d → Q₂ i j = some d) (c : CellGen n) :
    candidatesGen n Q₂ c ⊆ candidatesGen n Q₁ c := by
  intro d hd
  rw [mem_candidatesGen_iff] at hd ⊢
  intro c' hne hu h1
  exact hd c' hne hu (hclue c'.1 c'.2 d h1)

private lemma isSingle_preserved_of_completion {n : ℕ} {Q₁ Q₂ : SudokuPuzzleGen n}
    {z : SudokuGridGen n} (hz₂ : IsCompletionGen n Q₂ z)
    (hclue : ∀ i j d, Q₁ i j = some d → Q₂ i j = some d) {c : CellGen n}
    (hempty₂ : Q₂ c.1 c.2 = none)
    (hs₁ : IsNakedSingle n Q₁ c (z c.1 c.2) ∨ IsHiddenSingle n Q₁ c (z c.1 c.2)) :
    IsNakedSingle n Q₂ c (z c.1 c.2) ∨ IsHiddenSingle n Q₂ c (z c.1 c.2) := by
  have hmem₂ : z c.1 c.2 ∈ candidatesGen n Q₂ c := hz₂.mem_candidatesGen c
  rcases hs₁ with hnak | hhid
  · left
    refine ⟨hempty₂, ?_⟩
    ext d
    simp only [Finset.mem_singleton]
    constructor
    · intro hd
      have hd₁ := candidatesGen_mono_of_clues hclue c hd
      rw [hnak.2, Finset.mem_singleton] at hd₁
      exact hd₁
    · rintro rfl
      exact hmem₂
  · right
    have lift_unit : ∀ U : Finset (CellGen n), (∀ c' ∈ U, ShareUnitGen n c c') →
        IsHiddenSingleInUnit n Q₁ U c (z c.1 c.2) →
        IsHiddenSingleInUnit n Q₂ U c (z c.1 c.2) := by
      intro U hshare hu
      refine ⟨hu.1, hempty₂, hmem₂, fun c' hc' hsome ↦ ?_, fun c' hc' hne hempty' hd' ↦ ?_⟩
      · by_cases hcc' : c' = c
        · subst hcc'
          rw [hempty₂] at hsome
          exact absurd hsome (by simp)
        · have hzc' : z c'.1 c'.2 = z c.1 c.2 := hz₂.2 c'.1 c'.2 _ hsome
          exact hz₂.1.ne_of_shareUnitGen (Ne.symm hcc') (hshare c' hc') hzc'.symm
      · have hq1 : Q₁ c'.1 c'.2 = none := by
          cases h1 : Q₁ c'.1 c'.2 with
          | none => rfl
          | some d1 =>
            have h2 := hclue c'.1 c'.2 d1 h1
            rw [hempty'] at h2
            exact absurd h2 (by simp)
        exact hu.2.2.2.2 c' hc' hne hq1 (candidatesGen_mono_of_clues hclue c' hd')
    rcases hhid with hrow | hcol | hblk
    · exact Or.inl (lift_unit (rowCellsGen n c.1)
        (fun c' hc' ↦ Or.inl (mem_rowCellsGen_iff.mp hc').symm) hrow)
    · exact Or.inr (Or.inl (lift_unit (colCellsGen n c.2)
        (fun c' hc' ↦ Or.inr (Or.inl (mem_colCellsGen_iff.mp hc').symm)) hcol))
    · exact Or.inr (Or.inr (lift_unit _
        (fun c' hc' ↦ Or.inr (Or.inr (mem_blockCellsGen_iff.mp hc').symm)) hblk))

private def applySetGen {n : ℕ} (Q : SudokuPuzzleGen n) (T : Finset (CellGen n))
    (z : SudokuGridGen n) : SudokuPuzzleGen n :=
  Matrix.of fun i j ↦ if (i, j) ∈ T then some (z i j) else Q i j

private lemma IsCompletionGen.cellSingleDigitsGen_subset {n : ℕ} {Q : SudokuPuzzleGen n}
    {z : SudokuGridGen n} (hz : IsCompletionGen n Q z) (c : CellGen n) :
    ∀ d ∈ cellSingleDigitsGen n Q c, d = z c.1 c.2 := by
  intro d hd
  rw [mem_cellSingleDigitsGen_iff] at hd
  exact (hz.eq_of_single hd).symm

private lemma IsCompletionGen.proposals_consistent {n : ℕ} {Q : SudokuPuzzleGen n}
    {z : SudokuGridGen n} (hz : IsCompletionGen n Q z) (c : CellGen n) :
    (cellSingleDigitsGen n Q c).card ≤ 1 := by
  by_contra hlt
  have h2 : 1 < (cellSingleDigitsGen n Q c).card := by omega
  rw [Finset.one_lt_card] at h2
  obtain ⟨d₁, hd₁, d₂, hd₂, hne⟩ := h2
  exact hne ((hz.cellSingleDigitsGen_subset c d₁ hd₁).trans
    (hz.cellSingleDigitsGen_subset c d₂ hd₂).symm)

private lemma IsCompletionGen.singlesRoundStep_some_spec {n : ℕ} {Q Q' : SudokuPuzzleGen n}
    {z : SudokuGridGen n} (hz : IsCompletionGen n Q z)
    (hstep : singlesRoundStep n Q = some Q') :
    IsCompletionGen n Q' z ∧ Relation.ReflTransGen (SinglesStep n) Q Q' ∧
      ∀ i j d, Q i j = some d → Q' i j = some d := by
  rw [singlesRoundStep] at hstep
  split_ifs at hstep with hcond
  cases hstep
  let S : Finset (CellGen n) :=
    Finset.univ.filter fun c : CellGen n ↦ (cellSingleDigitsGen n Q c).Nonempty
  have hS_single : ∀ c ∈ S,
      (IsNakedSingle n Q c (z c.1 c.2) ∨ IsHiddenSingle n Q c (z c.1 c.2)) ∧
      Q c.1 c.2 = none := by
    intro c hc
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hc
    obtain ⟨d, hd⟩ := hc
    have hdz := hz.cellSingleDigitsGen_subset c d hd
    subst hdz
    rw [mem_cellSingleDigitsGen_iff] at hd
    refine ⟨hd, ?_⟩
    rcases hd with hnak | hrow | hcol | hblk
    · exact hnak.1
    · exact hrow.2.1
    · exact hcol.2.1
    · exact hblk.2.1
  have hQ'_eq : (Matrix.of fun i j ↦ match proposedDigitAtGen n Q (i, j) with
      | some d => some d | none => Q i j) = applySetGen Q S z := by
    ext i j
    rw [Matrix.of_apply, applySetGen, Matrix.of_apply]
    by_cases hmem : (i, j) ∈ S
    · have hc : (cellSingleDigitsGen n Q (i, j)).Nonempty :=
        (Finset.mem_filter.mp hmem).2
      obtain ⟨d, hd⟩ := hc
      have hdz := hz.cellSingleDigitsGen_subset (i, j) d hd
      subst hdz
      have hsome := proposedDigitAtGen_eq_some_of_singleton (hcond.1 (i, j)) hd
      simp [hmem, hsome]
    · have hemp : cellSingleDigitsGen n Q (i, j) = ∅ := by
        rw [← Finset.not_nonempty_iff_eq_empty]
        intro hne
        exact hmem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      have hnone := proposedDigitAtGen_eq_none_iff.mpr hemp
      simp [hmem, hnone]
  have hind : ∀ T : Finset (CellGen n), T ⊆ S →
      IsCompletionGen n (applySetGen Q T z) z ∧
      Relation.ReflTransGen (SinglesStep n) Q (applySetGen Q T z) := by
    intro T
    induction T using Finset.induction with
    | empty =>
      intro _
      have h0 : applySetGen Q ∅ z = Q := by
        ext i j
        simp [applySetGen]
      rw [h0]
      exact ⟨hz, Relation.ReflTransGen.refl⟩
    | @insert c T hcT ih =>
      intro hsub
      have hTsub : T ⊆ S := Finset.Subset.trans (Finset.subset_insert c T) hsub
      obtain ⟨hzT, hstepsT⟩ := ih hTsub
      have hcS : c ∈ S := hsub (Finset.mem_insert_self c T)
      obtain ⟨hc_single, hc_empty⟩ := hS_single c hcS
      have hclueT : ∀ i j d, Q i j = some d → applySetGen Q T z i j = some d := by
        intro i j d hq
        rw [applySetGen, Matrix.of_apply]
        split_ifs with hij
        · have hq0 := (hS_single (i, j) (hTsub hij)).2
          rw [hq] at hq0
          exact absurd hq0 (by simp)
        · exact hq
      have hc_emptyT : applySetGen Q T z c.1 c.2 = none := by
        rw [applySetGen, Matrix.of_apply]
        simp [hcT, hc_empty]
      have hc_singleT := isSingle_preserved_of_completion hzT hclueT hc_emptyT hc_single
      have happly : applySetGen Q (insert c T) z =
          Papers.arxiv_2610_37411.applySingle (applySetGen Q T z) c (z c.1 c.2) := by
        ext i j
        rw [applySetGen, Matrix.of_apply, applySingle_apply, applySetGen, Matrix.of_apply]
        simp only [Finset.mem_insert]
        by_cases hij : (i, j) = c
        · subst hij
          simp
        · simp [hij]
      rw [happly]
      exact ⟨hzT.applySingle hc_singleT,
        Relation.ReflTransGen.tail hstepsT ⟨c, z c.1 c.2, hc_singleT, rfl⟩⟩
  obtain ⟨hzS, hstepsS⟩ := hind S Finset.Subset.rfl
  rw [hQ'_eq]
  refine ⟨hzS, hstepsS, fun i j d hq ↦ ?_⟩
  rw [applySetGen, Matrix.of_apply]
  split_ifs with hmem
  · have hq0 := (hS_single (i, j) hmem).2
    rw [hq] at hq0
    exact absurd hq0 (by simp)
  · exact hq

private lemma singlesRunGen_spec {n : ℕ} :
    ∀ (k : ℕ) (Q : SudokuPuzzleGen n), (emptyCellsGen n Q).card ≤ k →
      singlesRoundStep n (singlesRunGen n k Q).1 = none ∧
      (singlesRunGen n k Q).2 ≤ (emptyCellsGen n Q).card ∧
      (∀ i j d, Q i j = some d → (singlesRunGen n k Q).1 i j = some d) ∧
      (∀ z : SudokuGridGen n, IsCompletionGen n Q z →
        IsCompletionGen n (singlesRunGen n k Q).1 z ∧
        Relation.ReflTransGen (SinglesStep n) Q (singlesRunGen n k Q).1)
  | 0, Q, hle => by
    have hemp : emptyCellsGen n Q = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hle)
    have hnone_cell : ∀ c : CellGen n, Q c.1 c.2 ≠ none := fun c h ↦ by
      have hm : c ∈ emptyCellsGen n Q := mem_emptyCellsGen_iff.mpr h
      rw [hemp] at hm
      exact Finset.notMem_empty c hm
    have hstep_none : singlesRoundStep n Q = none := by
      rw [singlesRoundStep, ite_eq_right]
      rintro ⟨_, c, d, hd⟩
      rw [mem_cellSingleDigitsGen_iff] at hd
      have hq : Q c.1 c.2 = none := by
        rcases hd with hnak | hrow | hcol | hblk
        · exact hnak.1
        · exact hrow.2.1
        · exact hcol.2.1
        · exact hblk.2.1
      exact hnone_cell c hq
    refine ⟨hstep_none, Nat.zero_le _, fun _ _ _ h ↦ h,
      fun z hz ↦ ⟨hz, Relation.ReflTransGen.refl⟩⟩
  | k + 1, Q, hle => by
    simp only [singlesRunGen]
    cases hstep : singlesRoundStep n Q with
    | none =>
      exact ⟨hstep, Nat.zero_le _, fun _ _ _ h ↦ h,
        fun z hz ↦ ⟨hz, Relation.ReflTransGen.refl⟩⟩
    | some Q' =>
      have hlt := singlesRoundStep_emptyCells_lt hstep
      have hle' : (emptyCellsGen n Q').card ≤ k := by omega
      obtain ⟨hfix, hrounds, hclues, hcomp⟩ := singlesRunGen_spec k Q' hle'
      refine ⟨hfix, by dsimp only; omega, fun i j d hq ↦ ?_, fun z hz ↦ ?_⟩
      · rw [singlesRoundStep] at hstep
        split_ifs at hstep with hcond
        cases hstep
        apply hclues
        rw [Matrix.of_apply]
        cases hprop : proposedDigitAtGen n Q (i, j) with
        | none => exact hq
        | some d' =>
          have hne : (cellSingleDigitsGen n Q (i, j)).Nonempty := by
            by_contra hemp
            rw [Finset.not_nonempty_iff_eq_empty] at hemp
            rw [proposedDigitAtGen_eq_none_iff.mpr hemp] at hprop
            exact absurd hprop (by simp)
          obtain ⟨d0, hd0⟩ := hne
          rw [mem_cellSingleDigitsGen_iff] at hd0
          have hq0 : Q i j = none := by
            rcases hd0 with hnak | hrow | hcol | hblk
            · exact hnak.1
            · exact hrow.2.1
            · exact hcol.2.1
            · exact hblk.2.1
          rw [hq] at hq0
          exact absurd hq0 (by simp)
      · obtain ⟨hz', hrt', _⟩ := hz.singlesRoundStep_some_spec hstep
        obtain ⟨hzf, hrtf⟩ := hcomp z hz'
        exact ⟨hzf, Relation.ReflTransGen.trans hrt' hrtf⟩

/-- Number of successful synchronous singles rounds is at most the initial blank count. -/
theorem singlesRoundsGen_le_emptyCells (n : ℕ) (P : SudokuPuzzleGen n) :
    singlesRoundsGen n P ≤ (emptyCellsGen n P).card :=
  (singlesRunGen_spec (n ^ 4) P (card_emptyCellsGen_le n P)).2.1

/-- Number of successful synchronous singles rounds is at most `n ^ 4`. -/
theorem singlesRoundsGen_le_pow_four (n : ℕ) (P : SudokuPuzzleGen n) :
    singlesRoundsGen n P ≤ n ^ 4 :=
  (singlesRoundsGen_le_emptyCells n P).trans (card_emptyCellsGen_le n P)

/-- Synchronous singles closure preserves any valid completion `z`. -/
theorem IsCompletionGen.singlesClosureGen {n : ℕ} {P : SudokuPuzzleGen n} {z : SudokuGridGen n}
    (hz : IsCompletionGen n P z) : IsCompletionGen n (singlesClosureGen n P) z :=
  ((singlesRunGen_spec (n ^ 4) P (card_emptyCellsGen_le n P)).2.2.2 z hz).1

/-- For any solvable puzzle `P`, `singlesClosureGen n P` is a fixed point with no remaining
naked or hidden singles. -/
theorem singlesClosureGen_fixed {n : ℕ} {P : SudokuPuzzleGen n} {z : SudokuGridGen n}
    (hz : IsCompletionGen n P z) (c : CellGen n) (d : Fin (n ^ 2)) :
    ¬ IsNakedSingle n (singlesClosureGen n P) c d ∧
    ¬ IsHiddenSingle n (singlesClosureGen n P) c d := by
  have hspec := singlesRunGen_spec (n ^ 4) P (card_emptyCellsGen_le n P)
  have hnone : singlesRoundStep n (singlesClosureGen n P) = none := hspec.1
  have hz_cl : IsCompletionGen n (singlesClosureGen n P) z := (hspec.2.2.2 z hz).1
  rw [singlesRoundStep] at hnone
  split_ifs at hnone with hcond
  exact not_or.mp fun hs ↦
    hcond ⟨hz_cl.proposals_consistent, c, d, mem_cellSingleDigitsGen_iff.mpr hs⟩

/-- For any solvable puzzle, synchronous singles closure is reachable by sequential steps. -/
theorem singlesClosureGen_sound_singlesStep {n : ℕ} {P : SudokuPuzzleGen n}
    (hsolv : ∃ z : SudokuGridGen n, IsCompletionGen n P z) :
    Relation.ReflTransGen (SinglesStep n) P (singlesClosureGen n P) := by
  obtain ⟨z, hz⟩ := hsolv
  exact ((singlesRunGen_spec (n ^ 4) P (card_emptyCellsGen_le n P)).2.2.2 z hz).2

/-- If synchronous singles closure completes a solvable puzzle `P` to `zbar`, then `zbar` is the
unique completion and the assignment LP relaxation is the singleton
`{assignmentOfGridGen n zbar}`. -/
theorem prop_singles_of_singlesClosureGen (n : ℕ) (P : SudokuPuzzleGen n) (zbar : SudokuGridGen n)
    (hsolv : ∃ z : SudokuGridGen n, IsCompletionGen n P z)
    (hclose : singlesClosureGen n P = puzzleOfGridGen zbar) :
    HasUniqueCompletionGen n P zbar ∧
    (∀ x : AssignmentVarGen n, AssignmentLPFeasibleGen n P x ↔ x = assignmentOfGridGen n zbar) ∧
    (¬ ∃ x : AssignmentVarGen n, AssignmentLPFeasibleGen n P x ∧
      ∑ c : CellGen n, x c.1 c.2 (zbar c.1 c.2) ≤ (n ^ 4 : ℝ) - 1) :=
  prop_singles_gen n P zbar hsolv (hclose ▸ singlesClosureGen_sound_singlesStep hsolv)

/-! ### `9 × 9` specialization, residual features, and non-vacuity -/

/-- `9 × 9` deterministic synchronous singles closure. -/
def singlesClosure (P : SudokuPuzzle) : SudokuPuzzle :=
  singlesClosureGen 3 P

lemma singlesClosure_def (P : SudokuPuzzle) :
    singlesClosure P = singlesClosureGen 3 P := rfl

/-- Number of successful synchronous singles rounds on a `9 × 9` puzzle. -/
def singlesRounds (P : SudokuPuzzle) : ℕ :=
  singlesRoundsGen 3 P

lemma singlesRounds_def (P : SudokuPuzzle) :
    singlesRounds P = singlesRoundsGen 3 P := rfl

/-- Cells remaining empty after synchronous singles closure on a `9 × 9` puzzle. -/
def unresolvedCells (P : SudokuPuzzle) : Finset Cell :=
  emptyCellsGen 3 (singlesClosure P)

lemma unresolvedCells_def (P : SudokuPuzzle) :
    unresolvedCells P = emptyCellsGen 3 (singlesClosure P) := rfl

@[simp, grind =]
lemma mem_unresolvedCells_iff {P : SudokuPuzzle} {c : Cell} :
    c ∈ unresolvedCells P ↔ singlesClosure P c.1 c.2 = none :=
  mem_emptyCellsGen_iff

/-- Number `U` of cells left unresolved after synchronous singles closure. -/
def unresolvedCount (P : SudokuPuzzle) : ℕ :=
  (unresolvedCells P).card

lemma unresolvedCount_def (P : SudokuPuzzle) :
    unresolvedCount P = (unresolvedCells P).card := rfl

/-- Number of newly solved cells (excluding original clues) filled by synchronous singles. -/
def newlyFilledCount (P : SudokuPuzzle) : ℕ :=
  (cluePositions (singlesClosure P) \ cluePositions P).card

lemma newlyFilledCount_def (P : SudokuPuzzle) :
    newlyFilledCount P = (cluePositions (singlesClosure P) \ cluePositions P).card := rfl

/-- Remaining candidate mass across all cells unresolved after synchronous singles closure. -/
def remainingCandidateMass (P : SudokuPuzzle) : ℕ :=
  ∑ c ∈ unresolvedCells P, (candidatesGen 3 (singlesClosure P) c).card

lemma remainingCandidateMass_def (P : SudokuPuzzle) :
    remainingCandidateMass P =
      ∑ c ∈ unresolvedCells P, (candidatesGen 3 (singlesClosure P) c).card := rfl

lemma singlesClosure_preserves_clues (P : SudokuPuzzle) (i j d : Fin 9)
    (hp : P i j = some d) : singlesClosure P i j = some d :=
  (singlesRunGen_spec (3 ^ 4) P (card_emptyCellsGen_le 3 P)).2.2.1 i j d hp

lemma cluePositions_subset_singlesClosure (P : SudokuPuzzle) :
    cluePositions P ⊆ cluePositions (singlesClosure P) := by
  intro c hc
  rw [mem_cluePositions_iff_exists] at hc ⊢
  obtain ⟨d, hd⟩ := hc
  exact ⟨d, singlesClosure_preserves_clues P c.1 c.2 d hd⟩

lemma newlyFilledCount_eq_sub (P : SudokuPuzzle) :
    newlyFilledCount P = clueCount (singlesClosure P) - clueCount P := by
  rw [newlyFilledCount_def, clueCount_def, clueCount_def,
    Finset.card_sdiff_of_subset (cluePositions_subset_singlesClosure P)]

/-- Newly filled cells plus unresolved cells equals the original blank count `81 - C`. -/
theorem newlyFilledCount_add_unresolvedCount (P : SudokuPuzzle) :
    newlyFilledCount P + unresolvedCount P = 81 - clueCount P := by
  have huniv : cluePositions (singlesClosure P) ∪ unresolvedCells P = Finset.univ := by
    ext c
    simp only [Finset.mem_union, mem_cluePositions_iff, mem_unresolvedCells_iff,
      Finset.mem_univ, iff_true]
    cases h : singlesClosure P c.1 c.2 <;> simp
  have hdisj : Disjoint (cluePositions (singlesClosure P)) (unresolvedCells P) := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    rw [mem_cluePositions_iff] at hc1
    rw [mem_unresolvedCells_iff] at hc2
    simp [hc2] at hc1
  have hcard_univ : Fintype.card Cell = 81 := by decide
  have hsum : clueCount (singlesClosure P) + unresolvedCount P = 81 := by
    rw [clueCount_def, unresolvedCount_def, ← Finset.card_union_of_disjoint hdisj, huniv,
      Finset.card_univ, hcard_univ]
  have hle : clueCount P ≤ clueCount (singlesClosure P) :=
    Finset.card_le_card (cluePositions_subset_singlesClosure P)
  rw [newlyFilledCount_eq_sub]
  omega

/-- `9 × 9` Provan singles special case triggered by synchronous singles closure. -/
theorem lem_singles_of_singlesClosure (P : SudokuPuzzle) (zbar : SudokuGrid)
    (hsolv : ∃ z : SudokuGrid, IsCompletion P z)
    (hclose : singlesClosure P = puzzleOfGridGen zbar) :
    HasUniqueCompletion P zbar ∧
    (∀ x : AssignmentVar, AssignmentLPFeasible P x ↔ x = assignmentOfGrid zbar) ∧
    (¬ ∃ x : AssignmentVar, AssignmentLPFeasible P x ∧ assignmentAgreeSum zbar x ≤ 80) :=
  lem_singles P zbar hsolv (hclose ▸ singlesClosureGen_sound_singlesStep hsolv)

/-- When no naked or hidden single holds initially, synchronous closure leaves `P` unchanged,
takes `0` rounds, fills `0` cells, and leaves `U = 81 - C` unresolved cells. -/
theorem singlesClosure_eq_self_of_no_initial_single (P : SudokuPuzzle)
    (hno : ∀ c : Cell, ∀ d : Digit, ¬ IsNakedSingle 3 P c d ∧ ¬ IsHiddenSingle 3 P c d) :
    singlesClosure P = P ∧ singlesRounds P = 0 ∧
      unresolvedCount P = 81 - clueCount P ∧ newlyFilledCount P = 0 := by
  have hnone : singlesRoundStep 3 P = none := by
    rw [singlesRoundStep, ite_eq_right]
    rintro ⟨_, c, d, hd⟩
    rw [mem_cellSingleDigitsGen_iff] at hd
    rcases hd with hnak | hhid
    · exact (hno c d).1 hnak
    · exact (hno c d).2 hhid
  have hrun : singlesRunGen 3 (3 ^ 4) P = (P, 0) := by
    have hpow : 3 ^ 4 = 80 + 1 := by norm_num
    rw [hpow, singlesRunGen, hnone]
  have hcl : singlesClosure P = P := by
    rw [singlesClosure_def, singlesClosureGen_def, hrun]
  have hrd : singlesRounds P = 0 := by
    rw [singlesRounds_def, singlesRoundsGen_def, hrun]
  have hnew : newlyFilledCount P = 0 := by
    rw [newlyFilledCount_eq_sub, hcl, Nat.sub_self]
  have hunres : unresolvedCount P = 81 - clueCount P := by
    have hsum := newlyFilledCount_add_unresolvedCount P
    omega
  exact ⟨hcl, hrd, hunres, hnew⟩

/-- Non-vacuity witness on `canonicalGrid`: removing one cell `(0, 0)` yields a solvable puzzle
with `< 81` clues completed in a single naked-single step and a single synchronous round. -/
theorem exists_nontrivial_singles_complete_puzzle :
    ∃ (P : SudokuPuzzle) (zbar : SudokuGrid),
      clueCount P = 80 ∧
      IsCompletion P zbar ∧
      singlesClosure P = puzzleOfGridGen zbar ∧
      singlesRounds P = 1 ∧
      HasUniqueCompletion P zbar := by
  let P : SudokuPuzzle :=
    Matrix.of fun i j ↦ if (i, j) = (0, 0) then none else some (canonicalGrid i j)
  have hcomp : IsCompletion P canonicalGrid := by
    refine ⟨isCompletedGrid_canonicalGrid, fun i j d h ↦ ?_⟩
    simp only [P, Matrix.of_apply] at h
    split_ifs at h
    cases h
    rfl
  have hcand0 : candidatesGen 3 P (0, 0) = {canonicalGrid 0 0} := by
    ext d
    simp only [mem_candidatesGen_iff, Finset.mem_singleton]
    constructor
    · intro hd
      by_contra hne
      obtain ⟨j, hj⟩ := (isCompletedGrid_canonicalGrid.row_bijective 0).2 d
      have hj0 : j ≠ 0 := fun h0 ↦ hne (by rw [← hj, h0])
      have hc' : ((0 : Fin (3 ^ 2)), j) ≠ (0, 0) := fun h ↦ hj0 (congrArg Prod.snd h)
      have hq : P 0 j = some d := by
        simp [P, hj0, hj]
      exact hd (0, j) hc' (Or.inl rfl) hq
    · rintro rfl
      exact mem_candidatesGen_iff.mp
        (((isCompletionGen_three_iff P canonicalGrid).mpr hcomp).mem_candidatesGen (0, 0))
  have hnak0 : IsNakedSingle 3 P (0, 0) (canonicalGrid 0 0) :=
    ⟨by simp [P], hcand0⟩
  have hstep1 : SinglesStep 3 P (puzzleOfGridGen canonicalGrid) := by
    refine ⟨(0, 0), canonicalGrid 0 0, Or.inl hnak0, ?_⟩
    refine Matrix.ext fun i j ↦ ?_
    simp only [puzzleOfGridGen_apply, applySingle_apply, P, Matrix.of_apply]
    split_ifs with hij
    · rcases Prod.mk.inj hij with ⟨rfl, rfl⟩
      rfl
    · rfl
  have huniq := (prop_singles_gen 3 P canonicalGrid ⟨canonicalGrid, hcomp⟩
    (Relation.ReflTransGen.single hstep1)).1
  have hsing_only : ∀ c : Cell, c ≠ (0, 0) → cellSingleDigitsGen 3 P c = ∅ := by
    intro c hc
    ext d
    simp only [mem_cellSingleDigitsGen_iff, Finset.notMem_empty, iff_false]
    intro hs
    have hp : P c.1 c.2 = none := by
      rcases hs with hnak | hrow | hcol | hblk
      · exact hnak.1
      · exact hrow.2.1
      · exact hcol.2.1
      · exact hblk.2.1
    simp only [P, Matrix.of_apply] at hp
    split_ifs at hp with h0
    exact hc h0
  have hround1 : singlesRoundStep 3 P = some (puzzleOfGridGen canonicalGrid) := by
    rw [singlesRoundStep, ite_eq_left ⟨((isCompletionGen_three_iff P canonicalGrid).mpr
        hcomp).proposals_consistent, ⟨(0, 0), canonicalGrid 0 0,
        mem_cellSingleDigitsGen_iff.mpr (Or.inl hnak0)⟩⟩]
    congr 1
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.of_apply, puzzleOfGridGen_apply]
    by_cases hij : (i, j) = (0, 0)
    · have hsome : proposedDigitAtGen 3 P (0, 0) = some (canonicalGrid 0 0) :=
        proposedDigitAtGen_eq_some_of_singleton
          (((isCompletionGen_three_iff P canonicalGrid).mpr hcomp).proposals_consistent (0, 0))
          (mem_cellSingleDigitsGen_iff.mpr (Or.inl hnak0))
      rw [hij, hsome]
      rcases Prod.mk.inj hij with ⟨rfl, rfl⟩
      rfl
    · have hnone : proposedDigitAtGen 3 P (i, j) = none :=
        proposedDigitAtGen_eq_none_iff.mpr (hsing_only (i, j) hij)
      rw [hnone]
      dsimp only [P]
      rw [Matrix.of_apply, ite_eq_right hij]
  have hround2 : singlesRoundStep 3 (puzzleOfGridGen canonicalGrid) = none := by
    rw [singlesRoundStep, ite_eq_right]
    rintro ⟨_, c, d, hd⟩
    rw [mem_cellSingleDigitsGen_iff] at hd
    have hq : puzzleOfGridGen canonicalGrid c.1 c.2 = none := by
      rcases hd with hnak | hrow | hcol | hblk
      · exact hnak.1
      · exact hrow.2.1
      · exact hcol.2.1
      · exact hblk.2.1
    simp [puzzleOfGridGen_apply] at hq
  have hrun : singlesRunGen 3 (3 ^ 4) P = (puzzleOfGridGen canonicalGrid, 1) := by
    have hpow : 3 ^ 4 = 79 + 1 + 1 := by norm_num
    rw [hpow, singlesRunGen.eq_def]; dsimp only; rw [hround1]; dsimp only
    rw [singlesRunGen.eq_def]; dsimp only; rw [hround2]
  have hclue80 : clueCount P = 80 := by
    have hcp : cluePositions P = Finset.univ.erase (0, 0) := by
      ext c
      simp only [mem_cluePositions_iff, Finset.mem_erase, Finset.mem_univ, and_true, P,
        Matrix.of_apply]
      by_cases hc : c = (0, 0) <;> simp [hc]
    rw [clueCount_def, hcp, Finset.card_erase_of_mem (Finset.mem_univ _)]
    have hcard : Fintype.card Cell = 81 := by decide
    simp [Finset.card_univ, hcard]
  refine ⟨P, canonicalGrid, hclue80, hcomp, ?_, ?_, huniq⟩
  · rw [singlesClosure_def, singlesClosureGen_def, hrun]
  · rw [singlesRounds_def, singlesRoundsGen_def, hrun]

end Papers.arxiv_2610_37411
