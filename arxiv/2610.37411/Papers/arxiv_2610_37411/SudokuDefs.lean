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

public import PaperLib.Combinatorics.StructuralDecomposition.SudokuEnumeration
public import PaperLib.Combinatorics.StructuralDecomposition.SudokuPermMatrix
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic

/-!
# Sudoku Grids, Puzzles, Units, Peer Pairs, and Symmetries

Foundational definitions and structural lemmas for the `9 × 9` Sudoku completion and uniqueness
certification formulations in Williams (`arXiv:2610.37411`), built on the canonical
`Matrix.IsSudokuMatrixFinSq`, `Matrix.sudokuBlockEquiv`, `Matrix.sudokuIndicatorFinSq`, and
`Matrix.sudokuSymbolRelabel` carriers.

## Main declarations

- `SudokuGrid`, `SudokuPuzzle`, `IsCompletedGrid`, `IsCompletion`, `HasUniqueCompletion`.
- `cluePositions`, `clueCount`, `addClue`, `deleteClues`, `cellDiffSet`.
- `blockOfCell`, `ShareUnit`, `cellOrderLt`, `peerPairs`, `rowPairs`,
  `card_peerPairs`, `card_rowPairs`.
- `SudokuSymmetry`, `SudokuSymmetry.cellPerm`, `SudokuSymmetry.actGrid`,
  `SudokuSymmetry.actPuzzle`.
- `canonicalGrid`, `isCompletedGrid_canonicalGrid`, `exists_ne_completedGrid`.

## Source correspondence

- Section 4 (`sec:models`) and Section 4.7 (`sec:margin`) of
  `paper.tex` (`arXiv:2610.37411`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_37411

/-- A cell index `(i, j)` in a `9 × 9` Sudoku grid. -/
abbrev Cell : Type := Fin 9 × Fin 9

/-- A digit index in `{0, ..., 8}` representing `{1, ..., 9}` in a `9 × 9` Sudoku grid. -/
abbrev Digit : Type := Fin 9

/-- A completed or candidate `9 × 9` grid over `Fin 9`. -/
abbrev SudokuGrid : Type := Matrix (Fin (3 ^ 2)) (Fin (3 ^ 2)) (Fin (3 ^ 2))

/-- A partial `9 × 9` Sudoku puzzle assigning `some d` to clue cells and `none` to blanks. -/
abbrev SudokuPuzzle : Type := Matrix (Fin (3 ^ 2)) (Fin (3 ^ 2)) (Option (Fin (3 ^ 2)))

/-! ### Completed grids, clues, and uniqueness -/

/-- A `9 × 9` grid belongs to `𝒵` iff it satisfies `Matrix.IsSudokuMatrixFinSq`. -/
def IsCompletedGrid (z : SudokuGrid) : Prop :=
  z.IsSudokuMatrixFinSq

lemma isCompletedGrid_def (z : SudokuGrid) :
    IsCompletedGrid z = z.IsSudokuMatrixFinSq := rfl

@[simp, grind =]
lemma isCompletedGrid_iff (z : SudokuGrid) :
    IsCompletedGrid z ↔ z.IsSudokuMatrixFinSq := Iff.rfl

/-- Decidability of `IsCompletedGrid`. -/
instance decidableIsCompletedGrid (z : SudokuGrid) : Decidable (IsCompletedGrid z) :=
  inferInstanceAs (Decidable z.IsSudokuMatrixFinSq)

/-- Every row of a completed Sudoku grid is bijective. -/
lemma IsCompletedGrid.row_bijective {z : SudokuGrid} (hz : IsCompletedGrid z) (i : Fin 9) :
    Function.Bijective (z i) :=
  Finite.injective_iff_bijective.mp (hz.row_injective i)

/-- Every column of a completed Sudoku grid is bijective. -/
lemma IsCompletedGrid.col_bijective {z : SudokuGrid} (hz : IsCompletedGrid z) (j : Fin 9) :
    Function.Bijective (fun i ↦ z i j) :=
  Finite.injective_iff_bijective.mp (hz.col_injective j)

/-- Block coordinates `(a, b) : Fin 3 × Fin 3` of a `9 × 9` cell `(i, j)`. -/
def blockOfCell (c : Cell) : Fin 3 × Fin 3 :=
  (((Matrix.sudokuBlockEquiv 3).symm c.1).1, ((Matrix.sudokuBlockEquiv 3).symm c.2).1)

lemma blockOfCell_def (c : Cell) :
    blockOfCell c =
      (((Matrix.sudokuBlockEquiv 3).symm c.1).1, ((Matrix.sudokuBlockEquiv 3).symm c.2).1) := rfl

@[simp, grind =]
lemma blockOfCell_sudokuBlockEquiv (k i l j : Fin 3) :
    blockOfCell (Matrix.sudokuBlockEquiv 3 (k, i), Matrix.sudokuBlockEquiv 3 (l, j)) = (k, l) := by
  simp only [blockOfCell, Equiv.symm_apply_apply]

/-- Every `3 × 3` sub-block of a completed Sudoku grid is bijective. -/
lemma IsCompletedGrid.block_bijective {z : SudokuGrid} (hz : IsCompletedGrid z)
    (k l : Fin 3) :
    Function.Bijective fun p : Fin 3 × Fin 3 ↦
      z (Matrix.sudokuBlockEquiv 3 (k, p.1)) (Matrix.sudokuBlockEquiv 3 (l, p.2)) :=
  (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨Matrix.IsSudokuMatrixFinSq.subblock_injective (M := z) hz k l, by decide⟩

/-- Every completed Sudoku grid contains every digit in every row, column, and block. -/
lemma IsCompletedGrid.exists_cell_eq {z : SudokuGrid} (hz : IsCompletedGrid z) (d : Digit) :
    ∃ c : Cell, z c.1 c.2 = d := by
  obtain ⟨j, hj⟩ := (hz.row_bijective 0).2 d
  exact ⟨(0, j), hj⟩

/-- The finite set of clue positions `𝒞(P)` of a puzzle `P`. -/
def cluePositions (P : SudokuPuzzle) : Finset Cell :=
  Finset.univ.filter fun c : Cell ↦ (P c.1 c.2).isSome

lemma cluePositions_def (P : SudokuPuzzle) :
    cluePositions P = Finset.univ.filter fun c : Cell ↦ (P c.1 c.2).isSome := rfl

@[simp, grind =]
lemma mem_cluePositions_iff {P : SudokuPuzzle} {c : Cell} :
    c ∈ cluePositions P ↔ (P c.1 c.2).isSome := by
  simp [cluePositions]

lemma mem_cluePositions_iff_exists {P : SudokuPuzzle} {c : Cell} :
    c ∈ cluePositions P ↔ ∃ d : Digit, P c.1 c.2 = some d := by
  simp [cluePositions, Option.isSome_iff_exists]

/-- Number of clues `C = |𝒞(P)|`. -/
def clueCount (P : SudokuPuzzle) : ℕ :=
  (cluePositions P).card

lemma clueCount_def (P : SudokuPuzzle) :
    clueCount P = (cluePositions P).card := rfl

lemma clueCount_le_81 (P : SudokuPuzzle) : clueCount P ≤ 81 := by
  simpa [clueCount] using Finset.card_le_univ (cluePositions P)

/-- A completed grid `z` is a valid completion of `P` if it satisfies the Sudoku rules and agrees
with every given clue of `P`. -/
def IsCompletion (P : SudokuPuzzle) (z : SudokuGrid) : Prop :=
  IsCompletedGrid z ∧ ∀ i j d, P i j = some d → z i j = d

lemma isCompletion_def (P : SudokuPuzzle) (z : SudokuGrid) :
    IsCompletion P z = (IsCompletedGrid z ∧ ∀ i j d, P i j = some d → z i j = d) := rfl

@[simp, grind =]
lemma isCompletion_iff (P : SudokuPuzzle) (z : SudokuGrid) :
    IsCompletion P z ↔ IsCompletedGrid z ∧ ∀ i j d, P i j = some d → z i j = d := Iff.rfl

/-- `zbar` is the unique completion of puzzle `P`. -/
def HasUniqueCompletion (P : SudokuPuzzle) (zbar : SudokuGrid) : Prop :=
  IsCompletion P zbar ∧ ∀ z : SudokuGrid, IsCompletion P z → z = zbar

lemma hasUniqueCompletion_def (P : SudokuPuzzle) (zbar : SudokuGrid) :
    HasUniqueCompletion P zbar =
      (IsCompletion P zbar ∧ ∀ z : SudokuGrid, IsCompletion P z → z = zbar) := rfl

@[simp, grind =]
lemma hasUniqueCompletion_iff (P : SudokuPuzzle) (zbar : SudokuGrid) :
    HasUniqueCompletion P zbar ↔
      IsCompletion P zbar ∧ ∀ z : SudokuGrid, IsCompletion P z → z = zbar := Iff.rfl

/-- Adding a single clue `(v, d)` to puzzle `P`. -/
def addClue (P : SudokuPuzzle) (v : Cell) (d : Digit) : SudokuPuzzle :=
  Matrix.of fun i j ↦ if (i, j) = v then some d else P i j

lemma addClue_def (P : SudokuPuzzle) (v : Cell) (d : Digit) :
    addClue P v d = Matrix.of fun i j ↦ if (i, j) = v then some d else P i j := rfl

@[simp, grind =]
lemma addClue_apply (P : SudokuPuzzle) (v : Cell) (d : Digit) (i j : Fin 9) :
    addClue P v d i j = if (i, j) = v then some d else P i j := rfl

/-- Deleting a set `R` of clue positions from puzzle `P`. -/
def deleteClues (P : SudokuPuzzle) (R : Finset Cell) : SudokuPuzzle :=
  Matrix.of fun i j ↦ if (i, j) ∈ R then none else P i j

lemma deleteClues_def (P : SudokuPuzzle) (R : Finset Cell) :
    deleteClues P R = Matrix.of fun i j ↦ if (i, j) ∈ R then none else P i j := rfl

@[simp, grind =]
lemma deleteClues_apply (P : SudokuPuzzle) (R : Finset Cell) (i j : Fin 9) :
    deleteClues P R i j = if (i, j) ∈ R then none else P i j := rfl

/-- The set of cells where two grids `z₁` and `z₂` differ. -/
def cellDiffSet (z₁ z₂ : SudokuGrid) : Finset Cell :=
  Finset.univ.filter fun c : Cell ↦ z₁ c.1 c.2 ≠ z₂ c.1 c.2

lemma cellDiffSet_def (z₁ z₂ : SudokuGrid) :
    cellDiffSet z₁ z₂ = Finset.univ.filter fun c : Cell ↦ z₁ c.1 c.2 ≠ z₂ c.1 c.2 := rfl

@[simp, grind =]
lemma mem_cellDiffSet_iff {z₁ z₂ : SudokuGrid} {c : Cell} :
    c ∈ cellDiffSet z₁ z₂ ↔ z₁ c.1 c.2 ≠ z₂ c.1 c.2 := by
  simp [cellDiffSet]

lemma cellDiffSet_eq_empty_iff {z₁ z₂ : SudokuGrid} :
    cellDiffSet z₁ z₂ = ∅ ↔ z₁ = z₂ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  simp only [mem_cellDiffSet_iff, ne_eq, not_not, Prod.forall]
  exact ⟨fun h ↦ Matrix.ext h, fun h i j ↦ congrArg (fun M : SudokuGrid ↦ M i j) h⟩

/-! ### Units, peer pairs, and row pairs -/

/-- Two cells share a Sudoku unit (same row, same column, or same `3 × 3` block). -/
def ShareUnit (u v : Cell) : Prop :=
  u.1 = v.1 ∨ u.2 = v.2 ∨ blockOfCell u = blockOfCell v

lemma shareUnit_def (u v : Cell) :
    ShareUnit u v = (u.1 = v.1 ∨ u.2 = v.2 ∨ blockOfCell u = blockOfCell v) := rfl

/-- Decidability of `ShareUnit`. -/
instance decidableShareUnit (u v : Cell) : Decidable (ShareUnit u v) :=
  inferInstanceAs (Decidable (u.1 = v.1 ∨ u.2 = v.2 ∨ blockOfCell u = blockOfCell v))

lemma ShareUnit.symm {u v : Cell} (h : ShareUnit u v) : ShareUnit v u := by
  rcases h with h | h | h
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl h.symm)
  · exact Or.inr (Or.inr h.symm)

lemma IsCompletedGrid.ne_of_shareUnit {z : SudokuGrid} (hz : IsCompletedGrid z)
    {u v : Cell} (hne : u ≠ v) (hunit : ShareUnit u v) : z u.1 u.2 ≠ z v.1 v.2 := by
  rcases hunit with hr | hc | hb
  · intro heq
    apply hne
    exact Prod.ext hr (hz.row_injective u.1 (heq.trans (by rw [hr])))
  · intro heq
    apply hne
    exact Prod.ext (hz.col_injective u.2 (heq.trans (by rw [hc]))) hc
  · intro heq
    apply hne
    obtain ⟨⟨ku, iu⟩, hku⟩ := (Matrix.sudokuBlockEquiv 3).surjective u.1
    obtain ⟨⟨lu, ju⟩, hlu⟩ := (Matrix.sudokuBlockEquiv 3).surjective u.2
    obtain ⟨⟨kv, iv⟩, hkv⟩ := (Matrix.sudokuBlockEquiv 3).surjective v.1
    obtain ⟨⟨lv, jv⟩, hlv⟩ := (Matrix.sudokuBlockEquiv 3).surjective v.2
    have hbu : blockOfCell u = (ku, lu) := by
      have hu : u = (Matrix.sudokuBlockEquiv 3 (ku, iu), Matrix.sudokuBlockEquiv 3 (lu, ju)) :=
        Prod.ext hku.symm hlu.symm
      rw [hu, blockOfCell_sudokuBlockEquiv]
    have hbv : blockOfCell v = (kv, lv) := by
      have hv : v = (Matrix.sudokuBlockEquiv 3 (kv, iv), Matrix.sudokuBlockEquiv 3 (lv, jv)) :=
        Prod.ext hkv.symm hlv.symm
      rw [hv, blockOfCell_sudokuBlockEquiv]
    rw [hbu, hbv] at hb
    rcases Prod.mk.inj hb with ⟨hk, hl⟩
    subst hk hl
    have heq' : z (Matrix.sudokuBlockEquiv 3 (ku, iu)) (Matrix.sudokuBlockEquiv 3 (lu, ju)) =
        z (Matrix.sudokuBlockEquiv 3 (ku, iv)) (Matrix.sudokuBlockEquiv 3 (lu, jv)) := by
      simpa [hku, hlu, hkv, hlv] using heq
    have hp := Matrix.IsSudokuMatrixFinSq.subblock_injective hz ku lu
      (a₁ := (iu, ju)) (a₂ := (iv, jv)) heq'
    rcases Prod.mk.inj hp with ⟨hi, hj⟩
    subst hi hj
    exact Prod.ext (hku.symm.trans hkv) (hlu.symm.trans hlv)

/-- Row-major strict order `u < v` on `Cell = Fin 9 × Fin 9`. -/
def cellOrderLt (u v : Cell) : Prop :=
  u.1.val * 9 + u.2.val < v.1.val * 9 + v.2.val

lemma cellOrderLt_def (u v : Cell) :
    cellOrderLt u v = (u.1.val * 9 + u.2.val < v.1.val * 9 + v.2.val) := rfl

/-- Decidability of `cellOrderLt`. -/
instance decidableCellOrderLt (u v : Cell) : Decidable (cellOrderLt u v) :=
  inferInstanceAs (Decidable (u.1.val * 9 + u.2.val < v.1.val * 9 + v.2.val))

lemma cellOrderLt_ne {u v : Cell} (h : cellOrderLt u v) : u ≠ v := by
  intro heq
  subst heq
  exact Nat.lt_irrefl _ h

lemma cellOrderLt_trichotomy (u v : Cell) :
    cellOrderLt u v ∨ u = v ∨ cellOrderLt v u := by
  have h1 : u.1.val * 9 + u.2.val < v.1.val * 9 + v.2.val ∨
      u.1.val * 9 + u.2.val = v.1.val * 9 + v.2.val ∨
      v.1.val * 9 + v.2.val < u.1.val * 9 + u.2.val :=
    lt_trichotomy _ _
  rcases h1 with h | h | h
  · exact Or.inl h
  · right; left
    have h1u := u.1.isLt; have h2u := u.2.isLt
    have h1v := v.1.isLt; have h2v := v.2.isLt
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  · exact Or.inr (Or.inr h)

/-- The set `E` of ordered distinct peer pairs `(u, v)` with `u < v` sharing a row, column, or
block. -/
@[irreducible]
def peerPairs : Finset (Cell × Cell) :=
  Finset.univ.filter fun e : Cell × Cell ↦ cellOrderLt e.1 e.2 ∧ ShareUnit e.1 e.2

lemma peerPairs_def :
    peerPairs = Finset.univ.filter fun e : Cell × Cell ↦
      cellOrderLt e.1 e.2 ∧ ShareUnit e.1 e.2 := by
  unfold peerPairs; rfl

@[simp, grind =]
lemma mem_peerPairs_iff {e : Cell × Cell} :
    e ∈ peerPairs ↔ cellOrderLt e.1 e.2 ∧ ShareUnit e.1 e.2 := by
  rw [peerPairs_def]; simp

/-- The set `E_R ⊂ E` of ordered pairs sharing a row. -/
@[irreducible]
def rowPairs : Finset (Cell × Cell) :=
  peerPairs.filter fun e : Cell × Cell ↦ e.1.1 = e.2.1

lemma rowPairs_def :
    rowPairs = peerPairs.filter fun e : Cell × Cell ↦ e.1.1 = e.2.1 := by
  unfold rowPairs; rfl

@[simp, grind =]
lemma mem_rowPairs_iff {e : Cell × Cell} :
    e ∈ rowPairs ↔ cellOrderLt e.1 e.2 ∧ e.1.1 = e.2.1 := by
  rw [rowPairs_def]
  simp only [Finset.mem_filter, mem_peerPairs_iff]
  exact ⟨fun ⟨⟨hlt, _⟩, hr⟩ ↦ ⟨hlt, hr⟩, fun ⟨hlt, hr⟩ ↦ ⟨⟨hlt, Or.inl hr⟩, hr⟩⟩

lemma rowPairs_subset_peerPairs : rowPairs ⊆ peerPairs := by
  rw [rowPairs_def]
  exact Finset.filter_subset _ _

private def fin9LtPairs : Finset (Fin 9 × Fin 9) :=
  Finset.univ.filter fun p : Fin 9 × Fin 9 ↦ p.1.val < p.2.val

private lemma card_fin9LtPairs : fin9LtPairs.card = 36 := by
  decide

/-- There are `324` distinct row pairs in `E_R`. -/
theorem card_rowPairs : rowPairs.card = 324 := by
  let f : (Fin 9 × fin9LtPairs) → Cell × Cell := fun x ↦ ((x.1, x.2.1.1), (x.1, x.2.1.2))
  have hinj : Function.Injective f := by
    rintro ⟨i₁, ⟨⟨j₁, j₂⟩, h1⟩⟩ ⟨i₂, ⟨⟨k₁, k₂⟩, h2⟩⟩ h
    dsimp only [f] at h
    have hi : i₁ = i₂ := congrArg (fun p : Cell × Cell ↦ p.1.1) h
    have hj1 : j₁ = k₁ := congrArg (fun p : Cell × Cell ↦ p.1.2) h
    have hj2 : j₂ = k₂ := congrArg (fun p : Cell × Cell ↦ p.2.2) h
    subst hi hj1 hj2
    rfl
  have himg : Finset.univ.image f = rowPairs := by
    ext ⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩⟩
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_rowPairs_iff,
      cellOrderLt_def]
    constructor
    · rintro ⟨⟨i, ⟨⟨j, k⟩, hjk⟩⟩, h⟩
      dsimp only [f] at h
      have hi1 : i = i₁ := congrArg (fun p : Cell × Cell ↦ p.1.1) h
      have hj1 : j = j₁ := congrArg (fun p : Cell × Cell ↦ p.1.2) h
      have hi2 : i = i₂ := congrArg (fun p : Cell × Cell ↦ p.2.1) h
      have hk1 : k = j₂ := congrArg (fun p : Cell × Cell ↦ p.2.2) h
      subst hi1 hj1 hk1
      simp only [fin9LtPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hjk
      exact ⟨by omega, hi2⟩
    · rintro ⟨hlt, rfl⟩
      have hj1 := j₁.isLt; have hj2 := j₂.isLt
      have hlt' : j₁.val < j₂.val := by omega
      exact ⟨⟨i₁, ⟨(j₁, j₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩⟩⟩, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_coe, card_fin9LtPairs]

private def colPairs : Finset (Cell × Cell) :=
  peerPairs.filter fun e : Cell × Cell ↦ e.1.2 = e.2.2

private def blkOnlyPairs : Finset (Cell × Cell) :=
  peerPairs.filter fun e : Cell × Cell ↦
    e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2 ∧ blockOfCell e.1 = blockOfCell e.2

private lemma card_colPairs : colPairs.card = 324 := by
  let f : (Fin 9 × fin9LtPairs) → Cell × Cell := fun x ↦ ((x.2.1.1, x.1), (x.2.1.2, x.1))
  have hinj : Function.Injective f := by
    rintro ⟨j₁, ⟨⟨i₁, i₂⟩, h1⟩⟩ ⟨j₂, ⟨⟨k₁, k₂⟩, h2⟩⟩ h
    dsimp only [f] at h
    have hj : j₁ = j₂ := congrArg (fun p : Cell × Cell ↦ p.1.2) h
    have hi1 : i₁ = k₁ := congrArg (fun p : Cell × Cell ↦ p.1.1) h
    have hi2 : i₂ = k₂ := congrArg (fun p : Cell × Cell ↦ p.2.1) h
    subst hj hi1 hi2; rfl
  have himg : Finset.univ.image f = colPairs := by
    ext ⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩⟩
    simp only [colPairs, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
      mem_peerPairs_iff, cellOrderLt_def]
    constructor
    · rintro ⟨⟨j, ⟨⟨i, k⟩, hik⟩⟩, h⟩
      dsimp only [f] at h
      have hi1 : i = i₁ := congrArg (fun p : Cell × Cell ↦ p.1.1) h
      have hj1 : j = j₁ := congrArg (fun p : Cell × Cell ↦ p.1.2) h
      have hk1 : k = i₂ := congrArg (fun p : Cell × Cell ↦ p.2.1) h
      have hj2 : j = j₂ := congrArg (fun p : Cell × Cell ↦ p.2.2) h
      subst hi1 hj1 hk1
      simp only [fin9LtPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hik
      exact ⟨⟨by omega, Or.inr (Or.inl hj2)⟩, hj2⟩
    · rintro ⟨⟨hlt, _⟩, rfl⟩
      have hi1 := i₁.isLt; have hi2 := i₂.isLt
      have hlt' : i₁.val < i₂.val := by omega
      exact ⟨⟨j₁, ⟨(i₁, i₂), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩⟩⟩, rfl⟩
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_coe, card_fin9LtPairs]

private def fin3OffdiagLtPairs : Finset ((Fin 3 × Fin 3) × (Fin 3 × Fin 3)) :=
  Finset.univ.filter fun q : (Fin 3 × Fin 3) × (Fin 3 × Fin 3) ↦
    (q.1.1.val * 3 + q.1.2.val < q.2.1.val * 3 + q.2.2.val) ∧
      q.1.1 ≠ q.2.1 ∧ q.1.2 ≠ q.2.2

private lemma card_fin3OffdiagLtPairs : fin3OffdiagLtPairs.card = 18 := by
  decide

private lemma card_blkOnlyPairs : blkOnlyPairs.card = 162 := by
  let f : ((Fin 3 × Fin 3) × fin3OffdiagLtPairs) → Cell × Cell := fun x ↦
    ((Matrix.sudokuBlockEquiv 3 (x.1.1, x.2.1.1.1),
      Matrix.sudokuBlockEquiv 3 (x.1.2, x.2.1.1.2)),
     (Matrix.sudokuBlockEquiv 3 (x.1.1, x.2.1.2.1),
      Matrix.sudokuBlockEquiv 3 (x.1.2, x.2.1.2.2)))
  have hinj : Function.Injective f := by
    rintro ⟨⟨k₁, l₁⟩, ⟨⟨p₁, p₂⟩, hp⟩⟩ ⟨⟨k₂, l₂⟩, ⟨⟨q₁, q₂⟩, hq⟩⟩ h
    dsimp only [f] at h
    have h11 := (Matrix.sudokuBlockEquiv 3).injective (congrArg (fun x : Cell × Cell ↦ x.1.1) h)
    have h12 := (Matrix.sudokuBlockEquiv 3).injective (congrArg (fun x : Cell × Cell ↦ x.1.2) h)
    have h21 := (Matrix.sudokuBlockEquiv 3).injective (congrArg (fun x : Cell × Cell ↦ x.2.1) h)
    have h22 := (Matrix.sudokuBlockEquiv 3).injective (congrArg (fun x : Cell × Cell ↦ x.2.2) h)
    rcases Prod.mk.inj h11 with ⟨hk, hi1⟩
    rcases Prod.mk.inj h12 with ⟨hl, hj1⟩
    rcases Prod.mk.inj h21 with ⟨_, hi2⟩
    rcases Prod.mk.inj h22 with ⟨_, hj2⟩
    subst hk hl
    have hp1 : p₁ = q₁ := Prod.ext hi1 hj1
    have hp2 : p₂ = q₂ := Prod.ext hi2 hj2
    subst hp1 hp2
    rfl
  have himg : Finset.univ.image f = blkOnlyPairs := by
    ext ⟨⟨i₁, j₁⟩, ⟨i₂, j₂⟩⟩
    simp only [blkOnlyPairs, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_filter,
      mem_peerPairs_iff]
    constructor
    · rintro ⟨⟨⟨k, l⟩, ⟨⟨p₁, p₂⟩, hp⟩⟩, h⟩
      dsimp only [f] at h
      simp only [fin3OffdiagLtPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      have he11 : Matrix.sudokuBlockEquiv 3 (k, p₁.1) = i₁ :=
        congrArg (fun x : Cell × Cell ↦ x.1.1) h
      have he12 : Matrix.sudokuBlockEquiv 3 (l, p₁.2) = j₁ :=
        congrArg (fun x : Cell × Cell ↦ x.1.2) h
      have he21 : Matrix.sudokuBlockEquiv 3 (k, p₂.1) = i₂ :=
        congrArg (fun x : Cell × Cell ↦ x.2.1) h
      have he22 : Matrix.sudokuBlockEquiv 3 (l, p₂.2) = j₂ :=
        congrArg (fun x : Cell × Cell ↦ x.2.2) h
      subst he11 he12 he21 he22
      have hlt_blk : p₁.1.val * 3 + p₁.2.val < p₂.1.val * 3 + p₂.2.val := hp.1
      have hne1 : p₁.1 ≠ p₂.1 := hp.2.1
      have hne2 : p₁.2 ≠ p₂.2 := hp.2.2
      have hne1v : p₁.1.val ≠ p₂.1.val := fun hv ↦ hne1 (Fin.ext hv)
      have hp11 := p₁.1.isLt; have hp21 := p₂.1.isLt
      have hp12 := p₁.2.isLt; have hp22 := p₂.2.isLt
      refine ⟨⟨?_, Or.inr (Or.inr ?_)⟩, ?_, ?_, ?_⟩
      · simp only [cellOrderLt_def, Matrix.sudokuBlockEquiv_apply_val]
        omega
      · rw [blockOfCell_sudokuBlockEquiv, blockOfCell_sudokuBlockEquiv]
      · intro heq
        exact hne1 (Prod.mk.inj ((Matrix.sudokuBlockEquiv 3).injective heq)).2
      · intro heq
        exact hne2 (Prod.mk.inj ((Matrix.sudokuBlockEquiv 3).injective heq)).2
      · rw [blockOfCell_sudokuBlockEquiv, blockOfCell_sudokuBlockEquiv]
    · rintro ⟨⟨hlt, _⟩, hr, hc, hb⟩
      obtain ⟨⟨k₁, i₁'⟩, hi₁⟩ := (Matrix.sudokuBlockEquiv 3).surjective i₁
      obtain ⟨⟨l₁, j₁'⟩, hj₁⟩ := (Matrix.sudokuBlockEquiv 3).surjective j₁
      obtain ⟨⟨k₂, i₂'⟩, hi₂⟩ := (Matrix.sudokuBlockEquiv 3).surjective i₂
      obtain ⟨⟨l₂, j₂'⟩, hj₂⟩ := (Matrix.sudokuBlockEquiv 3).surjective j₂
      have hb1 : blockOfCell (i₁, j₁) = (k₁, l₁) := by
        have hu : (i₁, j₁) =
            (Matrix.sudokuBlockEquiv 3 (k₁, i₁'), Matrix.sudokuBlockEquiv 3 (l₁, j₁')) :=
          Prod.ext hi₁.symm hj₁.symm
        rw [hu, blockOfCell_sudokuBlockEquiv]
      have hb2 : blockOfCell (i₂, j₂) = (k₂, l₂) := by
        have hv : (i₂, j₂) =
            (Matrix.sudokuBlockEquiv 3 (k₂, i₂'), Matrix.sudokuBlockEquiv 3 (l₂, j₂')) :=
          Prod.ext hi₂.symm hj₂.symm
        rw [hv, blockOfCell_sudokuBlockEquiv]
      rw [hb1, hb2] at hb
      rcases Prod.mk.inj hb with ⟨rfl, rfl⟩
      have hne1 : i₁' ≠ i₂' := fun h ↦ hr (by rw [← hi₁, ← hi₂, h])
      have hne2 : j₁' ≠ j₂' := fun h ↦ hc (by rw [← hj₁, ← hj₂, h])
      have hlt' : i₁'.val * 3 + j₁'.val < i₂'.val * 3 + j₂'.val := by
        rw [cellOrderLt_def, ← hi₁, ← hi₂, ← hj₁, ← hj₂] at hlt
        simp only [Matrix.sudokuBlockEquiv_apply_val] at hlt
        have hi1v := i₁'.isLt; have hi2v := i₂'.isLt
        have hj1v := j₁'.isLt; have hj2v := j₂'.isLt
        have hne1v : i₁'.val ≠ i₂'.val := fun hv ↦ hne1 (Fin.ext hv)
        omega
      have hp : ((i₁', j₁'), (i₂', j₂')) ∈ fin3OffdiagLtPairs := by
        simp only [fin3OffdiagLtPairs, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨hlt', hne1, hne2⟩
      refine ⟨⟨(k₁, l₁), ⟨((i₁', j₁'), (i₂', j₂')), hp⟩⟩, ?_⟩
      exact Prod.ext (Prod.ext hi₁ hj₁) (Prod.ext hi₂ hj₂)
  rw [← himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_coe, card_fin3OffdiagLtPairs]

private lemma mem_colPairs_iff {e : Cell × Cell} :
    e ∈ colPairs ↔ cellOrderLt e.1 e.2 ∧ e.1.2 = e.2.2 := by
  simp only [colPairs, Finset.mem_filter, mem_peerPairs_iff]
  exact ⟨fun ⟨⟨hlt, _⟩, hc⟩ ↦ ⟨hlt, hc⟩, fun ⟨hlt, hc⟩ ↦ ⟨⟨hlt, Or.inr (Or.inl hc)⟩, hc⟩⟩

private lemma mem_blkOnlyPairs_iff {e : Cell × Cell} :
    e ∈ blkOnlyPairs ↔
      cellOrderLt e.1 e.2 ∧ e.1.1 ≠ e.2.1 ∧ e.1.2 ≠ e.2.2 ∧
        blockOfCell e.1 = blockOfCell e.2 := by
  simp only [blkOnlyPairs, Finset.mem_filter, mem_peerPairs_iff]
  exact ⟨fun ⟨⟨hlt, _⟩, hr, hc, hb⟩ ↦ ⟨hlt, hr, hc, hb⟩,
    fun ⟨hlt, hr, hc, hb⟩ ↦ ⟨⟨hlt, Or.inr (Or.inr hb)⟩, hr, hc, hb⟩⟩

private lemma peerPairs_eq_union : peerPairs = rowPairs ∪ colPairs ∪ blkOnlyPairs := by
  ext e
  simp only [Finset.mem_union, mem_rowPairs_iff, mem_colPairs_iff, mem_blkOnlyPairs_iff,
    mem_peerPairs_iff]
  constructor
  · rintro ⟨hlt, hunit⟩
    rcases hunit with hr | hc | hb
    · exact Or.inl (Or.inl ⟨hlt, hr⟩)
    · exact Or.inl (Or.inr ⟨hlt, hc⟩)
    · by_cases hr : e.1.1 = e.2.1
      · exact Or.inl (Or.inl ⟨hlt, hr⟩)
      · by_cases hc : e.1.2 = e.2.2
        · exact Or.inl (Or.inr ⟨hlt, hc⟩)
        · exact Or.inr ⟨hlt, hr, hc, hb⟩
  · rintro ((⟨hlt, hr⟩ | ⟨hlt, hc⟩) | ⟨hlt, _, _, hb⟩)
    · exact ⟨hlt, Or.inl hr⟩
    · exact ⟨hlt, Or.inr (Or.inl hc)⟩
    · exact ⟨hlt, Or.inr (Or.inr hb)⟩

private lemma disjoint_rowPairs_colPairs : Disjoint rowPairs colPairs :=
  Finset.disjoint_coe.mp (Set.disjoint_left.mpr fun e he1 he2 ↦ by
    rw [Finset.mem_coe, mem_rowPairs_iff] at he1
    rw [Finset.mem_coe, mem_colPairs_iff] at he2
    exact cellOrderLt_ne he1.1 (Prod.ext he1.2 he2.2))

private lemma disjoint_rowPairs_blkOnlyPairs : Disjoint rowPairs blkOnlyPairs :=
  Finset.disjoint_coe.mp (Set.disjoint_left.mpr fun e he1 he2 ↦ by
    rw [Finset.mem_coe, mem_rowPairs_iff] at he1
    rw [Finset.mem_coe, mem_blkOnlyPairs_iff] at he2
    exact he2.2.1 he1.2)

private lemma disjoint_colPairs_blkOnlyPairs : Disjoint colPairs blkOnlyPairs :=
  Finset.disjoint_coe.mp (Set.disjoint_left.mpr fun e he1 he2 ↦ by
    rw [Finset.mem_coe, mem_colPairs_iff] at he1
    rw [Finset.mem_coe, mem_blkOnlyPairs_iff] at he2
    exact he2.2.2.1 he1.2)

/-- There are `810` distinct peer pairs in `E` (`27 * C(9, 2) - 81 - 81`). -/
theorem card_peerPairs : peerPairs.card = 810 := by
  have h12 : Disjoint (rowPairs ∪ colPairs) blkOnlyPairs :=
    Finset.disjoint_union_left.mpr ⟨disjoint_rowPairs_blkOnlyPairs, disjoint_colPairs_blkOnlyPairs⟩
  rw [peerPairs_eq_union, Finset.card_union_of_disjoint h12,
    Finset.card_union_of_disjoint disjoint_rowPairs_colPairs,
    card_rowPairs, card_colPairs, card_blkOnlyPairs]

/-! ### Sudoku-preserving symmetries -/

/-- A Sudoku-preserving symmetry: optional grid transpose, band permutation, within-band row
permutations, stack permutation, within-stack column permutations, and digit relabeling. -/
@[ext]
structure SudokuSymmetry where
  /-- Whether rows and columns are globally transposed. -/
  transpose : Bool
  /-- Permutation of the three horizontal bands. -/
  bandPerm : Equiv.Perm (Fin 3)
  /-- Within-band permutations of the three rows in each target band. -/
  rowInBandPerm : Fin 3 → Equiv.Perm (Fin 3)
  /-- Permutation of the three vertical stacks. -/
  stackPerm : Equiv.Perm (Fin 3)
  /-- Within-stack permutations of the three columns in each target stack. -/
  colInStackPerm : Fin 3 → Equiv.Perm (Fin 3)
  /-- Global bijection on the nine digits. -/
  digitPerm : Equiv.Perm (Fin 9)

/-- Helper permutation on `Fin 9` induced by a band/stack permutation and within-band/stack
permutations. -/
def bandRowEquiv (bp : Equiv.Perm (Fin 3)) (rp : Fin 3 → Equiv.Perm (Fin 3)) :
    Equiv.Perm (Fin 9) :=
  let blockPerm : Equiv.Perm (Fin 3 × Fin 3) :=
    { toFun := fun p ↦ (bp p.1, rp p.1 p.2)
      invFun := fun q ↦ (bp.symm q.1, (rp (bp.symm q.1)).symm q.2)
      left_inv := fun ⟨k, i⟩ ↦ by simp
      right_inv := fun ⟨k, i⟩ ↦ by simp }
  (Matrix.sudokuBlockEquiv 3).symm.trans (blockPerm.trans (Matrix.sudokuBlockEquiv 3))

@[simp]
lemma bandRowEquiv_apply (bp : Equiv.Perm (Fin 3)) (rp : Fin 3 → Equiv.Perm (Fin 3))
    (k i : Fin 3) :
    bandRowEquiv bp rp (Matrix.sudokuBlockEquiv 3 (k, i)) =
      Matrix.sudokuBlockEquiv 3 (bp k, rp k i) := by
  simp [bandRowEquiv]

/-- Cell permutation induced by a `SudokuSymmetry`. -/
def SudokuSymmetry.cellPerm (g : SudokuSymmetry) : Equiv.Perm Cell :=
  let rPerm := bandRowEquiv g.bandPerm g.rowInBandPerm
  let cPerm := bandRowEquiv g.stackPerm g.colInStackPerm
  let base : Equiv.Perm Cell := Equiv.prodCongr rPerm cPerm
  if g.transpose then base.trans (Equiv.prodComm (Fin 9) (Fin 9)) else base

/-- Action of a `SudokuSymmetry` on a completed or candidate grid. -/
def SudokuSymmetry.actGrid (g : SudokuSymmetry) (z : SudokuGrid) : SudokuGrid :=
  Matrix.of fun i j ↦
    let rc := g.cellPerm.symm (i, j)
    g.digitPerm (z rc.1 rc.2)

@[simp, grind =]
lemma SudokuSymmetry.actGrid_apply (g : SudokuSymmetry) (z : SudokuGrid) (i j : Fin 9) :
    g.actGrid z i j = g.digitPerm (z (g.cellPerm.symm (i, j)).1 (g.cellPerm.symm (i, j)).2) :=
  rfl

/-- Action of a `SudokuSymmetry` on a partial puzzle. -/
def SudokuSymmetry.actPuzzle (g : SudokuSymmetry) (P : SudokuPuzzle) : SudokuPuzzle :=
  Matrix.of fun i j ↦
    let rc := g.cellPerm.symm (i, j)
    (P rc.1 rc.2).map g.digitPerm

@[simp, grind =]
lemma SudokuSymmetry.actPuzzle_apply (g : SudokuSymmetry) (P : SudokuPuzzle) (i j : Fin 9) :
    g.actPuzzle P i j =
      (P (g.cellPerm.symm (i, j)).1 (g.cellPerm.symm (i, j)).2).map g.digitPerm :=
  rfl

lemma SudokuSymmetry.shareUnit_cellPerm_iff (g : SudokuSymmetry) (u v : Cell) :
    ShareUnit (g.cellPerm u) (g.cellPerm v) ↔ ShareUnit u v := by
  have hr_inj : ∀ a b : Fin 9,
      bandRowEquiv g.bandPerm g.rowInBandPerm a =
        bandRowEquiv g.bandPerm g.rowInBandPerm b ↔ a = b :=
    fun a b ↦ (bandRowEquiv g.bandPerm g.rowInBandPerm).injective.eq_iff
  have hc_inj : ∀ a b : Fin 9,
      bandRowEquiv g.stackPerm g.colInStackPerm a =
        bandRowEquiv g.stackPerm g.colInStackPerm b ↔ a = b :=
    fun a b ↦ (bandRowEquiv g.stackPerm g.colInStackPerm).injective.eq_iff
  have hr_blk : ∀ a b : Fin 9,
      ((Matrix.sudokuBlockEquiv 3).symm (bandRowEquiv g.bandPerm g.rowInBandPerm a)).1 =
        ((Matrix.sudokuBlockEquiv 3).symm (bandRowEquiv g.bandPerm g.rowInBandPerm b)).1 ↔
      ((Matrix.sudokuBlockEquiv 3).symm a).1 =
        ((Matrix.sudokuBlockEquiv 3).symm b).1 := by
    intro a b
    obtain ⟨⟨ka, ia⟩, rfl⟩ := (Matrix.sudokuBlockEquiv 3).surjective a
    obtain ⟨⟨kb, ib⟩, rfl⟩ := (Matrix.sudokuBlockEquiv 3).surjective b
    simp only [bandRowEquiv_apply, Equiv.symm_apply_apply]
    exact g.bandPerm.injective.eq_iff
  have hc_blk : ∀ a b : Fin 9,
      ((Matrix.sudokuBlockEquiv 3).symm (bandRowEquiv g.stackPerm g.colInStackPerm a)).1 =
        ((Matrix.sudokuBlockEquiv 3).symm (bandRowEquiv g.stackPerm g.colInStackPerm b)).1 ↔
      ((Matrix.sudokuBlockEquiv 3).symm a).1 =
        ((Matrix.sudokuBlockEquiv 3).symm b).1 := by
    intro a b
    obtain ⟨⟨ka, ia⟩, rfl⟩ := (Matrix.sudokuBlockEquiv 3).surjective a
    obtain ⟨⟨kb, ib⟩, rfl⟩ := (Matrix.sudokuBlockEquiv 3).surjective b
    simp only [bandRowEquiv_apply, Equiv.symm_apply_apply]
    exact g.stackPerm.injective.eq_iff
  cases ht : g.transpose <;>
    simp only [SudokuSymmetry.cellPerm, ht, Bool.false_eq_true, ↓reduceIte, Equiv.trans_apply,
      Equiv.prodCongr_apply, Equiv.prodComm_apply, Prod.map_fst, Prod.map_snd, Prod.fst_swap,
      Prod.snd_swap, shareUnit_def, blockOfCell_def, Prod.mk.injEq, hr_inj, hc_inj, hr_blk, hc_blk]
  tauto

lemma SudokuSymmetry.isCompletedGrid_actGrid_iff (g : SudokuSymmetry) (z : SudokuGrid) :
    IsCompletedGrid (g.actGrid z) ↔ IsCompletedGrid z := by
  have hinj_of_symm : ∀ (g' : SudokuSymmetry) (w : SudokuGrid),
      IsCompletedGrid w → IsCompletedGrid (g'.actGrid w) := by
    intro g' w hw
    rw [isCompletedGrid_iff, Matrix.isSudokuMatrixFinSq_iff]
    refine ⟨fun i j₁ j₂ h ↦ ?_, fun j i₁ i₂ h ↦ ?_, fun k l p₁ p₂ h ↦ ?_⟩
    · by_contra hne
      have hne_cell : (i, j₁) ≠ (i, j₂) := fun h' ↦ hne (congrArg Prod.snd h')
      have hu : ShareUnit (i, j₁) (i, j₂) := Or.inl rfl
      have hu' : ShareUnit (g'.cellPerm.symm (i, j₁)) (g'.cellPerm.symm (i, j₂)) := by
        rw [← g'.shareUnit_cellPerm_iff]
        simpa using hu
      have hne' : g'.cellPerm.symm (i, j₁) ≠ g'.cellPerm.symm (i, j₂) :=
        g'.cellPerm.symm.injective.ne hne_cell
      simp only [SudokuSymmetry.actGrid_apply] at h
      exact hw.ne_of_shareUnit hne' hu' (g'.digitPerm.injective h)
    · by_contra hne
      have hne_cell : (i₁, j) ≠ (i₂, j) := fun h' ↦ hne (congrArg Prod.fst h')
      have hu : ShareUnit (i₁, j) (i₂, j) := Or.inr (Or.inl rfl)
      have hu' : ShareUnit (g'.cellPerm.symm (i₁, j)) (g'.cellPerm.symm (i₂, j)) := by
        rw [← g'.shareUnit_cellPerm_iff]
        simpa using hu
      have hne' : g'.cellPerm.symm (i₁, j) ≠ g'.cellPerm.symm (i₂, j) :=
        g'.cellPerm.symm.injective.ne hne_cell
      simp only [SudokuSymmetry.actGrid_apply] at h
      exact hw.ne_of_shareUnit hne' hu' (g'.digitPerm.injective h)
    · by_contra hne
      let u : Cell := (Matrix.sudokuBlockEquiv 3 (k, p₁.1), Matrix.sudokuBlockEquiv 3 (l, p₁.2))
      let v : Cell := (Matrix.sudokuBlockEquiv 3 (k, p₂.1), Matrix.sudokuBlockEquiv 3 (l, p₂.2))
      have hne_cell : u ≠ v := by
        intro heq
        apply hne
        have h1 := (Matrix.sudokuBlockEquiv 3).injective (congrArg Prod.fst heq)
        have h2 := (Matrix.sudokuBlockEquiv 3).injective (congrArg Prod.snd heq)
        exact Prod.ext (Prod.mk.inj h1).2 (Prod.mk.inj h2).2
      have hu : ShareUnit u v := Or.inr (Or.inr (by
        simp only [u, v, blockOfCell_sudokuBlockEquiv]))
      have hu' : ShareUnit (g'.cellPerm.symm u) (g'.cellPerm.symm v) := by
        rw [← g'.shareUnit_cellPerm_iff]
        simpa using hu
      have hne' : g'.cellPerm.symm u ≠ g'.cellPerm.symm v :=
        g'.cellPerm.symm.injective.ne hne_cell
      simp only [SudokuSymmetry.actGrid_apply] at h
      exact hw.ne_of_shareUnit hne' hu' (g'.digitPerm.injective h)
  refine ⟨fun hact ↦ ?_, hinj_of_symm g z⟩
  rw [isCompletedGrid_iff] at hact
  rw [isCompletedGrid_iff, Matrix.isSudokuMatrixFinSq_iff]
  refine ⟨fun i j₁ j₂ h ↦ ?_, fun j i₁ i₂ h ↦ ?_, fun k l p₁ p₂ h ↦ ?_⟩
  · by_contra hne
    have hne_cell : (i, j₁) ≠ (i, j₂) := fun h' ↦ hne (congrArg Prod.snd h')
    have hu : ShareUnit (g.cellPerm (i, j₁)) (g.cellPerm (i, j₂)) :=
      (g.shareUnit_cellPerm_iff _ _).mpr (Or.inl rfl)
    have hne' : g.cellPerm (i, j₁) ≠ g.cellPerm (i, j₂) := g.cellPerm.injective.ne hne_cell
    have heq : g.actGrid z (g.cellPerm (i, j₁)).1 (g.cellPerm (i, j₁)).2 =
        g.actGrid z (g.cellPerm (i, j₂)).1 (g.cellPerm (i, j₂)).2 := by
      simp [SudokuSymmetry.actGrid_apply, h]
    exact IsCompletedGrid.ne_of_shareUnit hact hne' hu heq
  · by_contra hne
    have hne_cell : (i₁, j) ≠ (i₂, j) := fun h' ↦ hne (congrArg Prod.fst h')
    have hu : ShareUnit (g.cellPerm (i₁, j)) (g.cellPerm (i₂, j)) :=
      (g.shareUnit_cellPerm_iff _ _).mpr (Or.inr (Or.inl rfl))
    have hne' : g.cellPerm (i₁, j) ≠ g.cellPerm (i₂, j) := g.cellPerm.injective.ne hne_cell
    have heq : g.actGrid z (g.cellPerm (i₁, j)).1 (g.cellPerm (i₁, j)).2 =
        g.actGrid z (g.cellPerm (i₂, j)).1 (g.cellPerm (i₂, j)).2 := by
      simp [SudokuSymmetry.actGrid_apply, h]
    exact IsCompletedGrid.ne_of_shareUnit hact hne' hu heq
  · by_contra hne
    let u : Cell := (Matrix.sudokuBlockEquiv 3 (k, p₁.1), Matrix.sudokuBlockEquiv 3 (l, p₁.2))
    let v : Cell := (Matrix.sudokuBlockEquiv 3 (k, p₂.1), Matrix.sudokuBlockEquiv 3 (l, p₂.2))
    have hne_cell : u ≠ v := by
      intro heq
      apply hne
      have h1 := (Matrix.sudokuBlockEquiv 3).injective (congrArg Prod.fst heq)
      have h2 := (Matrix.sudokuBlockEquiv 3).injective (congrArg Prod.snd heq)
      exact Prod.ext (Prod.mk.inj h1).2 (Prod.mk.inj h2).2
    have hu : ShareUnit (g.cellPerm u) (g.cellPerm v) :=
      (g.shareUnit_cellPerm_iff _ _).mpr (Or.inr (Or.inr (by
        simp only [u, v, blockOfCell_sudokuBlockEquiv])))
    have hne' : g.cellPerm u ≠ g.cellPerm v := g.cellPerm.injective.ne hne_cell
    have heq : g.actGrid z (g.cellPerm u).1 (g.cellPerm u).2 =
        g.actGrid z (g.cellPerm v).1 (g.cellPerm v).2 := by
      simp [SudokuSymmetry.actGrid_apply, u, v, h]
    exact IsCompletedGrid.ne_of_shareUnit hact hne' hu heq

lemma SudokuSymmetry.isCompletion_actPuzzle_actGrid_iff (g : SudokuSymmetry)
    (P : SudokuPuzzle) (z : SudokuGrid) :
    IsCompletion (g.actPuzzle P) (g.actGrid z) ↔ IsCompletion P z := by
  simp only [isCompletion_iff, g.isCompletedGrid_actGrid_iff]
  refine and_congr Iff.rfl ⟨fun h i j d hp ↦ ?_, fun h i j d hp ↦ ?_⟩
  · have h' := h (g.cellPerm (i, j)).1 (g.cellPerm (i, j)).2 (g.digitPerm d) (by simp [hp])
    simp only [SudokuSymmetry.actGrid_apply] at h'
    rw [Equiv.symm_apply_apply] at h'
    exact g.digitPerm.injective h'
  · simp only [SudokuSymmetry.actPuzzle_apply, Option.map_eq_some_iff] at hp
    rcases hp with ⟨d', hd', rfl⟩
    simp only [SudokuSymmetry.actGrid_apply]
    exact congrArg g.digitPerm (h _ _ d' hd')

/-- Inverse-equipped bijection `SudokuGrid ≃ SudokuGrid` induced by a `SudokuSymmetry`. -/
def SudokuSymmetry.actGridEquiv (g : SudokuSymmetry) : SudokuGrid ≃ SudokuGrid where
  toFun := g.actGrid
  invFun z := Matrix.of fun i j ↦
    let rc := g.cellPerm (i, j)
    g.digitPerm.symm (z rc.1 rc.2)
  left_inv z := by ext i j; simp [SudokuSymmetry.actGrid_apply]
  right_inv z := by ext i j; simp [SudokuSymmetry.actGrid_apply]

lemma SudokuSymmetry.actGrid_injective (g : SudokuSymmetry) :
    Function.Injective g.actGrid :=
  g.actGridEquiv.injective

/-! ### Canonical concrete completed grid and non-vacuity -/

/-- Canonical `9 × 9` completed Sudoku grid obtained by reindexing `Matrix.cyclicSudokuMatrix 3`. -/
def canonicalGrid : SudokuGrid :=
  Matrix.reindex (Matrix.sudokuBlockEquiv 3) (Matrix.sudokuBlockEquiv 3)
    (Matrix.cyclicSudokuMatrix 3)

lemma canonicalGrid_def :
    canonicalGrid =
      Matrix.reindex (Matrix.sudokuBlockEquiv 3) (Matrix.sudokuBlockEquiv 3)
        (Matrix.cyclicSudokuMatrix 3) := rfl

@[simp, grind =]
lemma canonicalGrid_apply (k i l j : Fin 3) :
    canonicalGrid (Matrix.sudokuBlockEquiv 3 (k, i)) (Matrix.sudokuBlockEquiv 3 (l, j)) =
      Matrix.cyclicSudokuMatrix 3 (k, i) (l, j) := by
  simp [canonicalGrid]

/-- `canonicalGrid` is a valid completed `9 × 9` Sudoku grid. -/
theorem isCompletedGrid_canonicalGrid : IsCompletedGrid canonicalGrid :=
  (Matrix.isTopLeftNormalizedSudokuFinSq_reindex_cyclicSudokuMatrix 3).isSudokuMatrixFinSq

/-- Every completed Sudoku grid admits a distinct completed Sudoku grid. -/
theorem exists_ne_completedGrid (zbar : SudokuGrid) :
    ∃ z : SudokuGrid, IsCompletedGrid z ∧ z ≠ zbar := by
  let z0 := canonicalGrid
  by_cases h : z0 = zbar
  · refine ⟨Matrix.sudokuSymbolRelabel (Equiv.swap 0 1) z0, ?_, ?_⟩
    · exact (Matrix.isSudokuMatrixFinSq_sudokuSymbolRelabel_iff _).mpr
        isCompletedGrid_canonicalGrid
    · intro heq
      have h00 := congrArg (fun M : SudokuGrid ↦ M 0 0) heq
      have h00_left : Matrix.sudokuSymbolRelabel (Equiv.swap (0 : Fin 9) 1) z0 0 0 =
          Equiv.swap (0 : Fin 9) 1 (z0 0 0) := rfl
      have h00_right : zbar 0 0 = z0 0 0 := h ▸ rfl
      have hz0 : z0 0 0 = 0 := by
        have hzero : (0 : Fin (3 ^ 2)) = Matrix.sudokuBlockEquiv 3 (0, 0) := by
          ext; rfl
        rw [hzero]
        simp [z0, canonicalGrid]
      rw [h00_left, h00_right, hz0] at h00
      simp at h00
  · exact ⟨z0, isCompletedGrid_canonicalGrid, h⟩

end Papers.arxiv_2610_37411
