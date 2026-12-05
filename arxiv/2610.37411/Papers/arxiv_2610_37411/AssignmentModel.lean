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
public import Mathlib.Combinatorics.SimpleGraph.Bipartite

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Binary Assignment Formulation and Four-Cell Disagreement Lower Bound

Formalization of Section 4.1 (`prop:exclude` and the `-81 + 2m` objective equivalence) and
Section 4.4 Proposition 5 (`prop:four`: distinct completed Sudoku grids differ in at least four
cells, allowing `80` to be strengthened to `77` in the reference-exclusion inequality).

## Main declarations

- `AssignmentVar`, `IsBinaryVar`, `AssignmentSatisfiesSudoku`, `AssignmentSatisfiesClues`,
  `AssignmentFeasible`, `AssignmentLPFeasible`, `assignmentOfGrid`, `gridOfAssignment`.
- `assignmentModel_dim_vars`, `assignmentModel_dim_sudoku_eqs`,
  `assignmentFeasible_equiv_isCompletion`, `assignmentAgreeSum`, `assignmentAgreeSum_ofGrid`,
  `assignment_exclusion_iff`, `prop_exclude`, `assignmentAltObjective`,
  `assignmentAltObjective_ofGrid`.
- `ChangedVertex`, `changedCellGraph`, `isBipartite_changedCellGraph`,
  `card_cellDiffSet_ge_four`, `prop_four`, `prop_exclude_strengthened_77`.

## Source correspondence

- Section 4.1 (`prop:exclude`, `eq:columns`--`eq:nogood`) and Section 4.4 (`prop:four`) of
  `paper.tex` (`arXiv:2610.37411`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_37411

/-! ### Section 4.1: Binary assignment formulation and Proposition 1 (`prop:exclude`) -/

/-- A binary assignment tensor `x_{ijk} ∈ {0, 1}` over `Fin 9 × Fin 9 × Fin 9 → ℝ`. -/
def AssignmentVar : Type := Fin 9 → Fin 9 → Fin 9 → ℝ

/-- Indicator predicate `x_{ijk} ∈ {0, 1}` for all `i, j, k ∈ Fin 9`. -/
def IsBinaryVar (x : AssignmentVar) : Prop :=
  ∀ i j k : Fin 9, x i j k = 0 ∨ x i j k = 1

lemma isBinaryVar_def (x : AssignmentVar) :
    IsBinaryVar x = ∀ i j k : Fin 9, x i j k = 0 ∨ x i j k = 1 := rfl

@[simp, grind =]
lemma isBinaryVar_iff {x : AssignmentVar} :
    IsBinaryVar x ↔ ∀ i j k : Fin 9, x i j k = 0 ∨ x i j k = 1 := Iff.rfl

/-- Sudoku linear equalities (columns, rows, `3 × 3` blocks, and single-digit cells) over `ℝ`. -/
def AssignmentSatisfiesSudoku (x : AssignmentVar) : Prop :=
  (∀ j k : Fin 9, ∑ i : Fin 9, x i j k = 1) ∧
  (∀ i k : Fin 9, ∑ j : Fin 9, x i j k = 1) ∧
  (∀ a b : Fin 3, ∀ k : Fin 9,
    ∑ p : Fin 3 × Fin 3,
      x (Matrix.sudokuBlockEquiv 3 (a, p.1)) (Matrix.sudokuBlockEquiv 3 (b, p.2)) k = 1) ∧
  (∀ i j : Fin 9, ∑ k : Fin 9, x i j k = 1)

lemma assignmentSatisfiesSudoku_def (x : AssignmentVar) :
    AssignmentSatisfiesSudoku x =
      ((∀ j k : Fin 9, ∑ i : Fin 9, x i j k = 1) ∧
       (∀ i k : Fin 9, ∑ j : Fin 9, x i j k = 1) ∧
       (∀ a b : Fin 3, ∀ k : Fin 9,
         ∑ p : Fin 3 × Fin 3,
           x (Matrix.sudokuBlockEquiv 3 (a, p.1)) (Matrix.sudokuBlockEquiv 3 (b, p.2)) k = 1) ∧
       (∀ i j : Fin 9, ∑ k : Fin 9, x i j k = 1)) := rfl

@[simp, grind =]
lemma assignmentSatisfiesSudoku_iff {x : AssignmentVar} :
    AssignmentSatisfiesSudoku x ↔
      (∀ j k : Fin 9, ∑ i : Fin 9, x i j k = 1) ∧
      (∀ i k : Fin 9, ∑ j : Fin 9, x i j k = 1) ∧
      (∀ a b : Fin 3, ∀ k : Fin 9,
        ∑ p : Fin 3 × Fin 3,
          x (Matrix.sudokuBlockEquiv 3 (a, p.1)) (Matrix.sudokuBlockEquiv 3 (b, p.2)) k = 1) ∧
      (∀ i j : Fin 9, ∑ k : Fin 9, x i j k = 1) := Iff.rfl

/-- Clue equalities `x_{ij, d} = 1` for every given clue `P i j = some d`. -/
def AssignmentSatisfiesClues (P : SudokuPuzzle) (x : AssignmentVar) : Prop :=
  ∀ i j : Fin 9, ∀ d : Digit, P i j = some d → x i j d = 1

lemma assignmentSatisfiesClues_def (P : SudokuPuzzle) (x : AssignmentVar) :
    AssignmentSatisfiesClues P x =
      ∀ i j : Fin 9, ∀ d : Digit, P i j = some d → x i j d = 1 := rfl

@[simp, grind =]
lemma assignmentSatisfiesClues_iff {P : SudokuPuzzle} {x : AssignmentVar} :
    AssignmentSatisfiesClues P x ↔
      ∀ i j : Fin 9, ∀ d : Digit, P i j = some d → x i j d = 1 := Iff.rfl

/-- Integer feasibility of the binary assignment completion MILP. -/
def AssignmentFeasible (P : SudokuPuzzle) (x : AssignmentVar) : Prop :=
  IsBinaryVar x ∧ AssignmentSatisfiesSudoku x ∧ AssignmentSatisfiesClues P x

lemma assignmentFeasible_def (P : SudokuPuzzle) (x : AssignmentVar) :
    AssignmentFeasible P x =
      (IsBinaryVar x ∧ AssignmentSatisfiesSudoku x ∧ AssignmentSatisfiesClues P x) := rfl

@[simp, grind =]
lemma assignmentFeasible_iff {P : SudokuPuzzle} {x : AssignmentVar} :
    AssignmentFeasible P x ↔
      IsBinaryVar x ∧ AssignmentSatisfiesSudoku x ∧ AssignmentSatisfiesClues P x := Iff.rfl

/-- Continuous LP relaxation feasibility (`0 ≤ x_{ijk} ≤ 1`) of the assignment model. -/
def AssignmentLPFeasible (P : SudokuPuzzle) (x : AssignmentVar) : Prop :=
  (∀ i j k : Fin 9, 0 ≤ x i j k ∧ x i j k ≤ 1) ∧
  AssignmentSatisfiesSudoku x ∧ AssignmentSatisfiesClues P x

lemma assignmentLPFeasible_def (P : SudokuPuzzle) (x : AssignmentVar) :
    AssignmentLPFeasible P x =
      ((∀ i j k : Fin 9, 0 ≤ x i j k ∧ x i j k ≤ 1) ∧
       AssignmentSatisfiesSudoku x ∧ AssignmentSatisfiesClues P x) := rfl

@[simp, grind =]
lemma assignmentLPFeasible_iff {P : SudokuPuzzle} {x : AssignmentVar} :
    AssignmentLPFeasible P x ↔
      (∀ i j k : Fin 9, 0 ≤ x i j k ∧ x i j k ≤ 1) ∧
      AssignmentSatisfiesSudoku x ∧ AssignmentSatisfiesClues P x := Iff.rfl

/-- Nonnegativity `0 ≤ x_{ijk}` together with the cell-sum equalities `∑_k x_{ijk} = 1`
automatically enforces `x_{ijk} ≤ 1`, so `AssignmentLPFeasible` coincides with the nonnegative
assignment linear system. -/
theorem assignmentLPFeasible_iff_nonneg (P : SudokuPuzzle) (x : AssignmentVar) :
    AssignmentLPFeasible P x ↔
      (∀ i j k : Fin 9, 0 ≤ x i j k) ∧
        AssignmentSatisfiesSudoku x ∧ AssignmentSatisfiesClues P x := by
  rw [assignmentLPFeasible_iff]
  refine ⟨fun ⟨hb, hs, hc⟩ ↦ ⟨fun i j k ↦ (hb i j k).1, hs, hc⟩,
    fun ⟨h0, hs, hc⟩ ↦ ⟨fun i j k ↦ ⟨h0 i j k, ?_⟩, hs, hc⟩⟩
  have hle := Finset.single_le_sum (fun k' _ ↦ h0 i j k') (Finset.mem_univ k)
  linarith [hs.2.2.2 i j]

lemma AssignmentFeasible.lpFeasible {P : SudokuPuzzle} {x : AssignmentVar}
    (hx : AssignmentFeasible P x) : AssignmentLPFeasible P x := by
  refine ⟨fun i j k ↦ ?_, hx.2.1, hx.2.2⟩
  rcases hx.1 i j k with h0 | h1
  · simp [h0]
  · simp [h1]

/-- The binary assignment model uses `729` variables. -/
theorem assignmentModel_dim_vars : Fintype.card (Fin 9 × Fin 9 × Fin 9) = 729 := by
  norm_num

/-- The binary assignment model has `324` Sudoku equalities before clue fixing. -/
theorem assignmentModel_dim_sudoku_eqs :
    Fintype.card (Fin 9 × Fin 9) + Fintype.card (Fin 9 × Fin 9) +
      Fintype.card ((Fin 3 × Fin 3) × Fin 9) + Fintype.card (Fin 9 × Fin 9) = 324 := by
  norm_num

/-- Canonical binary assignment vector of a `SudokuGrid`, built from `Matrix.sudokuIndicatorFinSq`.
-/
def assignmentOfGrid (z : SudokuGrid) : AssignmentVar :=
  fun i j k ↦ z.sudokuIndicatorFinSq (R := ℝ) k i j

lemma assignmentOfGrid_def (z : SudokuGrid) :
    assignmentOfGrid z = fun i j k ↦ z.sudokuIndicatorFinSq (R := ℝ) k i j := rfl

@[simp, grind =]
lemma assignmentOfGrid_apply (z : SudokuGrid) (i j k : Fin 9) :
    assignmentOfGrid z i j k = if z i j = k then 1 else 0 := rfl

lemma assignmentOfGrid_eq_one_iff (z : SudokuGrid) (i j k : Fin 9) :
    assignmentOfGrid z i j k = 1 ↔ z i j = k := by
  rw [assignmentOfGrid_apply]
  split_ifs with h <;> simp [h]

/-- Natural cell values recovered via `z_{ij} = ∑_{k ∈ N} k x_{ijk}` (in `1`-based digits
`1..9`). -/
def assignmentCellValue (x : AssignmentVar) (i j : Fin 9) : ℝ :=
  ∑ k : Fin 9, ((k.val : ℝ) + 1) * x i j k

lemma assignmentCellValue_ofGrid (z : SudokuGrid) (i j : Fin 9) :
    assignmentCellValue (assignmentOfGrid z) i j = (z i j).val + 1 := by
  simp [assignmentCellValue, assignmentOfGrid_apply]

/-- Recover a `SudokuGrid` from an assignment vector satisfying cell-uniqueness. -/
noncomputable def gridOfAssignment (x : AssignmentVar) : SudokuGrid :=
  Matrix.of fun i j ↦
    if h : ∃ k : Fin 9, x i j k = 1 then h.choose else 0

lemma isBinaryVar_assignmentOfGrid (z : SudokuGrid) : IsBinaryVar (assignmentOfGrid z) := by
  intro i j k
  rw [assignmentOfGrid_apply]
  split_ifs <;> simp

private lemma sum_eq_one_of_bijective {α β : Type*} [Fintype α] [DecidableEq β]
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

lemma IsCompletedGrid.assignmentSatisfiesSudoku {z : SudokuGrid} (hz : IsCompletedGrid z) :
    AssignmentSatisfiesSudoku (assignmentOfGrid z) := by
  refine ⟨fun j k ↦ ?_, fun i k ↦ ?_, fun a b k ↦ ?_, fun i j ↦ ?_⟩
  · simpa [assignmentOfGrid_apply] using sum_eq_one_of_bijective (hz.col_bijective j) k
  · simpa [assignmentOfGrid_apply] using sum_eq_one_of_bijective (hz.row_bijective i) k
  · simpa [assignmentOfGrid_apply] using sum_eq_one_of_bijective (hz.block_bijective a b) k
  · simp only [assignmentOfGrid_apply, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]

lemma IsCompletion.assignmentFeasible {P : SudokuPuzzle} {z : SudokuGrid} (hz : IsCompletion P z) :
    AssignmentFeasible P (assignmentOfGrid z) := by
  refine ⟨isBinaryVar_assignmentOfGrid z, hz.1.assignmentSatisfiesSudoku, ?_⟩
  intro i j d hp
  exact (assignmentOfGrid_eq_one_iff z i j d).mpr (hz.2 i j d hp)

private lemma existsUnique_of_sum_binary {ι : Type*} [Fintype ι] (f : ι → ℝ)
    (hbin : ∀ i, f i = 0 ∨ f i = 1) (hsum : ∑ i, f i = 1) :
    ∃! i, f i = 1 := by
  classical
  by_contra hnone
  have h1 : ∃ i, f i = 1 := by
    by_contra hno
    push Not at hno
    have hzero : ∀ i, f i = 0 := fun i ↦ (hbin i).resolve_right (hno i)
    simp [hzero] at hsum
  obtain ⟨i0, hi0⟩ := h1
  have hnot : ¬ ∀ i, f i = 1 → i = i0 := fun hall ↦ hnone ⟨i0, hi0, hall⟩
  push Not at hnot
  obtain ⟨i1, hi1, hne⟩ := hnot
  have hge : (2 : ℝ) ≤ ∑ i, f i := by
    have hnonneg : ∀ i, 0 ≤ f i := fun i ↦ by rcases hbin i with h | h <;> simp [h]
    have hsub : ({i0, i1} : Finset ι) ⊆ Finset.univ := Finset.subset_univ _
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ ↦ hnonneg i
    rw [Finset.sum_pair hne.symm, hi0, hi1] at hle
    linarith
  linarith

lemma assignment_row_characterization {x : AssignmentVar}
    (hbin : IsBinaryVar x) (hs : AssignmentSatisfiesSudoku x) :
    IsCompletedGrid (gridOfAssignment x) ∧ x = assignmentOfGrid (gridOfAssignment x) := by
  have hcell_uniq : ∀ i j : Fin 9, ∃! k : Fin 9, x i j k = 1 := fun i j ↦
    existsUnique_of_sum_binary (fun k ↦ x i j k) (hbin i j) (hs.2.2.2 i j)
  have hgrid : ∀ i j k : Fin 9, gridOfAssignment x i j = k ↔ x i j k = 1 := by
    intro i j k
    obtain ⟨k0, hk0, hk0u⟩ := hcell_uniq i j
    have hex : ∃ k', x i j k' = 1 := ⟨k0, hk0⟩
    have hch : gridOfAssignment x i j = hex.choose := by simp [gridOfAssignment, hex]
    have hchoose_eq : hex.choose = k0 := hk0u _ hex.choose_spec
    rw [hch, hchoose_eq]
    exact ⟨fun h ↦ h ▸ hk0, fun h ↦ (hk0u k h).symm⟩
  have hxeq : x = assignmentOfGrid (gridOfAssignment x) := by
    funext i j k
    rw [assignmentOfGrid_apply]
    split_ifs with h
    · exact (hgrid i j k).mp h
    · exact (hbin i j k).resolve_right fun hk ↦ h ((hgrid i j k).mpr hk)
  refine ⟨?_, hxeq⟩
  rw [isCompletedGrid_iff, Matrix.isSudokuMatrixFinSq_iff]
  refine ⟨fun i j₁ j₂ heq ↦ ?_, fun j i₁ i₂ heq ↦ ?_, fun a b p₁ p₂ heq ↦ ?_⟩
  · set k := gridOfAssignment x i j₁
    have hk1 : x i j₁ k = 1 := (hgrid i j₁ k).mp rfl
    have hk2 : x i j₂ k = 1 := (hgrid i j₂ k).mp heq.symm
    exact ((existsUnique_of_sum_binary (fun j ↦ x i j k) (fun j ↦ hbin i j k)
      (hs.2.1 i k)).unique hk1 hk2)
  · set k := gridOfAssignment x i₁ j
    have hk1 : x i₁ j k = 1 := (hgrid i₁ j k).mp rfl
    have hk2 : x i₂ j k = 1 := (hgrid i₂ j k).mp heq.symm
    exact ((existsUnique_of_sum_binary (fun i ↦ x i j k) (fun i ↦ hbin i j k)
      (hs.1 j k)).unique hk1 hk2)
  · set k := gridOfAssignment x (Matrix.sudokuBlockEquiv 3 (a, p₁.1))
      (Matrix.sudokuBlockEquiv 3 (b, p₁.2))
    have hk1 : x (Matrix.sudokuBlockEquiv 3 (a, p₁.1))
        (Matrix.sudokuBlockEquiv 3 (b, p₁.2)) k = 1 := (hgrid _ _ k).mp rfl
    have hk2 : x (Matrix.sudokuBlockEquiv 3 (a, p₂.1))
        (Matrix.sudokuBlockEquiv 3 (b, p₂.2)) k = 1 := (hgrid _ _ k).mp heq.symm
    exact ((existsUnique_of_sum_binary
      (fun p : Fin 3 × Fin 3 ↦
        x (Matrix.sudokuBlockEquiv 3 (a, p.1)) (Matrix.sudokuBlockEquiv 3 (b, p.2)) k)
      (fun p ↦ hbin _ _ k) (hs.2.2.1 a b k)).unique hk1 hk2)

lemma assignmentOfGrid_injective : Function.Injective assignmentOfGrid := by
  intro z₁ z₂ h
  ext i j
  have hij := congrFun (congrFun (congrFun h i) j) (z₁ i j)
  simp only [assignmentOfGrid_apply, ↓reduceIte] at hij
  have heq := ((assignmentOfGrid_eq_one_iff z₂ i j (z₁ i j)).mp hij.symm).symm
  exact congrArg Fin.val heq

lemma gridOfAssignment_assignmentOfGrid (z : SudokuGrid) :
    gridOfAssignment (assignmentOfGrid z) = z := by
  ext i j
  have hex : ∃ k : Fin 9, assignmentOfGrid z i j k = 1 :=
    ⟨z i j, (assignmentOfGrid_eq_one_iff z i j (z i j)).mpr rfl⟩
  have hch : gridOfAssignment (assignmentOfGrid z) i j = hex.choose := by
    simp [gridOfAssignment]
  rw [hch]
  have heq := ((assignmentOfGrid_eq_one_iff z i j hex.choose).mp hex.choose_spec).symm
  exact congrArg Fin.val heq

/-- Bijection between valid Sudoku grids satisfying `AssignmentFeasible` and `IsCompletion`. -/
noncomputable def assignmentFeasible_equiv_isCompletion (P : SudokuPuzzle) :
    {x : AssignmentVar // AssignmentFeasible P x} ≃ {z : SudokuGrid // IsCompletion P z} where
  toFun x := ⟨gridOfAssignment x.1, by
    have ⟨hz, hxeq⟩ := assignment_row_characterization x.2.1 x.2.2.1
    refine ⟨hz, fun i j d hp ↦ ?_⟩
    have hc : x.1 i j d = 1 := x.2.2.2 i j d hp
    rw [hxeq, assignmentOfGrid_eq_one_iff] at hc
    exact hc⟩
  invFun z := ⟨assignmentOfGrid z.1, z.2.assignmentFeasible⟩
  left_inv x := Subtype.ext (assignment_row_characterization x.2.1 x.2.2.1).2.symm
  right_inv z := Subtype.ext (gridOfAssignment_assignmentOfGrid z.1)

/-- Number of cells where `x` agrees with reference completion `zbar`:
`∑_{i, j ∈ N} x_{ij, \bar z_{ij}}`. -/
def assignmentAgreeSum (zbar : SudokuGrid) (x : AssignmentVar) : ℝ :=
  ∑ c : Cell, x c.1 c.2 (zbar c.1 c.2)

lemma assignmentAgreeSum_def (zbar : SudokuGrid) (x : AssignmentVar) :
    assignmentAgreeSum zbar x = ∑ c : Cell, x c.1 c.2 (zbar c.1 c.2) := rfl

lemma assignmentAgreeSum_ofGrid (zbar z : SudokuGrid) :
    assignmentAgreeSum zbar (assignmentOfGrid z) =
      81 - ((cellDiffSet z zbar).card : ℝ) := by
  classical
  have hsum : ∑ c : Cell, assignmentOfGrid z c.1 c.2 (zbar c.1 c.2) =
      ∑ c : Cell, if z c.1 c.2 = zbar c.1 c.2 then (1 : ℝ) else 0 := by
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    simp [assignmentOfGrid_apply]
  rw [assignmentAgreeSum_def, hsum, Finset.sum_boole]
  have hcomp : (Finset.univ.filter fun c : Cell ↦ z c.1 c.2 = zbar c.1 c.2).card +
      (cellDiffSet z zbar).card = 81 := by
    have hunion : (Finset.univ.filter fun c : Cell ↦ z c.1 c.2 = zbar c.1 c.2) ∪
        cellDiffSet z zbar = Finset.univ := by
      ext c
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_cellDiffSet_iff]
      tauto
    have hdisj : Disjoint (Finset.univ.filter fun c : Cell ↦ z c.1 c.2 = zbar c.1 c.2)
        (cellDiffSet z zbar) := by
      rw [Finset.disjoint_left]
      intro c h1 h2
      simp only [Finset.mem_filter, mem_cellDiffSet_iff] at h1 h2
      exact h2 h1.2
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
    decide
  have hle81 : (cellDiffSet z zbar).card ≤ 81 := by omega
  have hnat : (Finset.univ.filter fun c : Cell ↦ z c.1 c.2 = zbar c.1 c.2).card =
      81 - (cellDiffSet z zbar).card := by omega
  rw [hnat, Nat.cast_sub hle81]
  norm_num

/-- For any grid `z`, `∑ x_{ij, zbar_{ij}} ≤ 80` holds iff `z ≠ zbar`. -/
lemma assignment_exclusion_iff (zbar z : SudokuGrid) :
    assignmentAgreeSum zbar (assignmentOfGrid z) ≤ 80 ↔ z ≠ zbar := by
  rw [assignmentAgreeSum_ofGrid]
  have hpos : 1 ≤ (cellDiffSet z zbar).card ↔ z ≠ zbar := by
    have hiff : (cellDiffSet z zbar).Nonempty ↔ z ≠ zbar := by
      rw [Finset.nonempty_iff_ne_empty, ne_eq, cellDiffSet_eq_empty_iff]
    exact Finset.card_pos.trans hiff
  constructor
  · intro h
    apply hpos.mp
    have hle : (1 : ℝ) ≤ (cellDiffSet z zbar).card := by linarith
    exact_mod_cast hle
  · intro h
    have h1 : (1 : ℝ) ≤ (cellDiffSet z zbar).card := by exact_mod_cast hpos.mpr h
    linarith

/-- Feasibility problem with the assignment reference-exclusion constraint `≤ 80`. -/
def AssignmentExclusionFeasible (P : SudokuPuzzle) (zbar : SudokuGrid)
    (x : AssignmentVar) : Prop :=
  AssignmentFeasible P x ∧ assignmentAgreeSum zbar x ≤ 80

lemma assignmentExclusionFeasible_def (P : SudokuPuzzle) (zbar : SudokuGrid)
    (x : AssignmentVar) :
    AssignmentExclusionFeasible P zbar x =
      (AssignmentFeasible P x ∧ assignmentAgreeSum zbar x ≤ 80) := rfl

@[simp, grind =]
lemma assignmentExclusionFeasible_iff {P : SudokuPuzzle} {zbar : SudokuGrid}
    {x : AssignmentVar} :
    AssignmentExclusionFeasible P zbar x ↔
      AssignmentFeasible P x ∧ assignmentAgreeSum zbar x ≤ 80 := Iff.rfl

/-- The no-good inequality `∑ x_{ij, \bar z_{ij}} ≤ 80` excludes exactly `\bar z` from the
assignment model, and when clues of `P` are imposed (given `\bar z` completes `P`), the
exclusion feasibility problem is infeasible iff `\bar z` is the unique completion of `P`. -/
theorem prop_exclude (P : SudokuPuzzle) (zbar : SudokuGrid) (hzbar : IsCompletion P zbar) :
    (∀ x : AssignmentVar, IsBinaryVar x → AssignmentSatisfiesSudoku x →
      (assignmentAgreeSum zbar x ≤ 80 ↔ x ≠ assignmentOfGrid zbar)) ∧
    ((¬ ∃ x : AssignmentVar, AssignmentExclusionFeasible P zbar x) ↔
      HasUniqueCompletion P zbar) := by
  refine ⟨fun x hbin hs ↦ ?_, ?_⟩
  · obtain ⟨_, hxeq⟩ := assignment_row_characterization hbin hs
    have h1 : x = assignmentOfGrid (gridOfAssignment x) := hxeq
    conv_lhs => rw [h1]
    rw [assignment_exclusion_iff]
    exact ⟨fun hne h ↦ hne (by
        have hz := congrArg gridOfAssignment h
        rw [gridOfAssignment_assignmentOfGrid] at hz
        exact hz),
      fun hne h ↦ hne (h1.trans (congrArg assignmentOfGrid h))⟩
  · constructor
    · intro hinfeas
      refine ⟨hzbar, fun z hz ↦ ?_⟩
      by_contra hne
      apply hinfeas
      refine ⟨assignmentOfGrid z, hz.assignmentFeasible, ?_⟩
      exact (assignment_exclusion_iff zbar z).mpr hne
    · rintro ⟨_, huniq⟩ ⟨x, hfeas, hexcl⟩
      let e := assignmentFeasible_equiv_isCompletion P
      let z := (e ⟨x, hfeas⟩).1
      have hz_eq : z = zbar := huniq z (e ⟨x, hfeas⟩).2
      have hxeq : x = assignmentOfGrid zbar := by
        have hx1 : e.symm (e ⟨x, hfeas⟩) = ⟨x, hfeas⟩ := e.left_inv ⟨x, hfeas⟩
        have hx2 : x = (e.symm ⟨z, (e ⟨x, hfeas⟩).2⟩).1 :=
          congrArg Subtype.val hx1.symm
        rw [hx2]
        simp only [e, assignmentFeasible_equiv_isCompletion, Equiv.coe_fn_symm_mk]
        exact congrArg assignmentOfGrid hz_eq
      rw [hxeq, assignment_exclusion_iff] at hexcl
      exact hexcl rfl

/-- Alternative maximization objective assigning `-1` to reference assignments and `+1`
to all other assignments (`-81 + 2m`). -/
def assignmentAltObjective (zbar : SudokuGrid) (x : AssignmentVar) : ℝ :=
  ∑ c : Cell, ∑ k : Fin 9, (if k = zbar c.1 c.2 then (-1 : ℝ) else 1) * x c.1 c.2 k

lemma assignmentAltObjective_ofGrid (zbar z : SudokuGrid) :
    assignmentAltObjective zbar (assignmentOfGrid z) =
      -81 + 2 * ((cellDiffSet z zbar).card : ℝ) := by
  have hcell : ∀ c : Cell,
      (∑ k : Fin 9, (if k = zbar c.1 c.2 then (-1 : ℝ) else 1) *
        assignmentOfGrid z c.1 c.2 k) =
        1 - 2 * assignmentOfGrid z c.1 c.2 (zbar c.1 c.2) := by
    intro c
    have hsum : (∑ k : Fin 9, (if k = zbar c.1 c.2 then (-1 : ℝ) else 1) *
        assignmentOfGrid z c.1 c.2 k) =
        ∑ k : Fin 9, (if k = z c.1 c.2 then
          (if k = zbar c.1 c.2 then (-1 : ℝ) else 1) else 0) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [assignmentOfGrid_apply]
      by_cases h : z c.1 c.2 = k <;> simp [h, Ne.symm]
    rw [hsum, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte, assignmentOfGrid_apply]
    by_cases h : z c.1 c.2 = zbar c.1 c.2
    · simp [h]; ring
    · simp [h]
  rw [assignmentAltObjective, Finset.sum_congr rfl fun c _ ↦ hcell c, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, ← Finset.mul_sum]
  have hcard : Fintype.card Cell = 81 := by decide
  have hagr := assignmentAgreeSum_ofGrid zbar z
  rw [assignmentAgreeSum_def] at hagr
  rw [hcard, nsmul_eq_mul, mul_one, hagr]
  ring

/-- Optimal objective `-81` proves uniqueness in the `-1/+1` formulation. -/
theorem assignmentAltObjective_uniqueness (P : SudokuPuzzle) (zbar : SudokuGrid)
    (hzbar : IsCompletion P zbar) :
    (∀ z : SudokuGrid, IsCompletion P z →
      assignmentAltObjective zbar (assignmentOfGrid z) ≤ -81) ↔
      HasUniqueCompletion P zbar := by
  refine ⟨fun hle ↦ ⟨hzbar, fun z hz ↦ ?_⟩, fun ⟨_, huniq⟩ z hz ↦ ?_⟩
  · have h := hle z hz
    rw [assignmentAltObjective_ofGrid] at h
    have hcard : (cellDiffSet z zbar).card = 0 := by
      have : ((cellDiffSet z zbar).card : ℝ) ≤ 0 := by linarith
      exact Nat.le_zero.mp (by exact_mod_cast this)
    exact cellDiffSet_eq_empty_iff.mp (Finset.card_eq_zero.mp hcard)
  · rw [huniq z hz, assignmentAltObjective_ofGrid]
    have hempty : cellDiffSet zbar zbar = ∅ := cellDiffSet_eq_empty_iff.mpr rfl
    simp [hempty]

/-! ### Section 4.4: Proposition 5 (`prop:four`) — at least four changed cells -/

/-- Vertices of the bipartite changed-cell graph: row vertices `Fin 9` and column vertices
`Fin 9`. -/
abbrev ChangedVertex : Type := Fin 9 ⊕ Fin 9

/-- Adjacency predicate for `changedCellGraph`. -/
def changedCellAdj (z₁ z₂ : SudokuGrid) (u v : ChangedVertex) : Prop :=
  match u, v with
  | .inl i, .inr j => z₁ i j ≠ z₂ i j
  | .inr j, .inl i => z₁ i j ≠ z₂ i j
  | _, _ => False

lemma changedCellAdj_symm (z₁ z₂ : SudokuGrid) : Std.Symm (changedCellAdj z₁ z₂) where
  symm u v h := by
    cases u <;> cases v <;> exact h

lemma changedCellAdj_loopless (z₁ z₂ : SudokuGrid) : Std.Irrefl (changedCellAdj z₁ z₂) where
  irrefl u h := by
    cases u <;> exact h

/-- The bipartite simple graph whose edges are changed cells `(i, j) ∈ cellDiffSet z₁ z₂` joining
row `Sum.inl i` and column `Sum.inr j`. -/
def changedCellGraph (z₁ z₂ : SudokuGrid) : SimpleGraph ChangedVertex where
  Adj := changedCellAdj z₁ z₂
  symm := changedCellAdj_symm z₁ z₂
  loopless := changedCellAdj_loopless z₁ z₂

@[simp]
lemma changedCellGraph_adj_inl_inr (z₁ z₂ : SudokuGrid) (i j : Fin 9) :
    (changedCellGraph z₁ z₂).Adj (Sum.inl i) (Sum.inr j) ↔ z₁ i j ≠ z₂ i j := by
  simp [changedCellGraph, changedCellAdj]

@[simp]
lemma changedCellGraph_adj_inr_inl (z₁ z₂ : SudokuGrid) (i j : Fin 9) :
    (changedCellGraph z₁ z₂).Adj (Sum.inr j) (Sum.inl i) ↔ z₁ i j ≠ z₂ i j := by
  simp [changedCellGraph, changedCellAdj]

lemma changedCellGraph_not_adj_inl (z₁ z₂ : SudokuGrid) (i₁ i₂ : Fin 9) :
    ¬ (changedCellGraph z₁ z₂).Adj (Sum.inl i₁) (Sum.inl i₂) := by
  simp [changedCellGraph, changedCellAdj]

lemma changedCellGraph_not_adj_inr (z₁ z₂ : SudokuGrid) (j₁ j₂ : Fin 9) :
    ¬ (changedCellGraph z₁ z₂).Adj (Sum.inr j₁) (Sum.inr j₂) := by
  simp [changedCellGraph, changedCellAdj]

/-- Explicit `2`-coloring showing `changedCellGraph z₁ z₂` is bipartite. -/
theorem isBipartite_changedCellGraph (z₁ z₂ : SudokuGrid) :
    (changedCellGraph z₁ z₂).IsBipartite := by
  refine ⟨SimpleGraph.Coloring.mk (fun v ↦ match v with | .inl _ => 0 | .inr _ => 1) ?_⟩
  intro u v huv
  cases u with
  | inl i =>
    cases v with
    | inl i' => exact absurd huv (changedCellGraph_not_adj_inl z₁ z₂ i i')
    | inr _ => exact Fin.zero_ne_one
  | inr j =>
    cases v with
    | inl _ => exact Fin.zero_ne_one.symm
    | inr j' => exact absurd huv (changedCellGraph_not_adj_inr z₁ z₂ j j')

private lemma card_filter_row_ne_one {z₁ z₂ : SudokuGrid}
    (hz₁ : IsCompletedGrid z₁) (hz₂ : IsCompletedGrid z₂) (i : Fin 9) :
    (Finset.univ.filter fun j : Fin 9 ↦ z₁ i j ≠ z₂ i j).card ≠ 1 := by
  intro hcard
  obtain ⟨j0, hj0⟩ := Finset.card_eq_one.mp hcard
  have hj0_mem : j0 ∈ Finset.univ.filter fun j : Fin 9 ↦ z₁ i j ≠ z₂ i j := by
    rw [hj0]; exact Finset.mem_singleton_self j0
  have hj0_ne : z₁ i j0 ≠ z₂ i j0 := (Finset.mem_filter.mp hj0_mem).2
  have hother : ∀ j : Fin 9, j ≠ j0 → z₁ i j = z₂ i j := by
    intro j hj
    by_contra hne
    have hm : j ∈ Finset.univ.filter fun j' : Fin 9 ↦ z₁ i j' ≠ z₂ i j' :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    rw [hj0, Finset.mem_singleton] at hm
    exact hj hm
  obtain ⟨j1, hj1⟩ := (hz₁.row_bijective i).2 (z₂ i j0)
  have hj1_ne : j1 ≠ j0 := fun heq ↦ hj0_ne (by rw [← hj1, heq])
  have heq_other : z₁ i j1 = z₂ i j1 := hother j1 hj1_ne
  exact hj1_ne (hz₂.row_injective i (hj1.symm.trans heq_other).symm)

private lemma card_filter_col_ne_one {z₁ z₂ : SudokuGrid}
    (hz₁ : IsCompletedGrid z₁) (hz₂ : IsCompletedGrid z₂) (j : Fin 9) :
    (Finset.univ.filter fun i : Fin 9 ↦ z₁ i j ≠ z₂ i j).card ≠ 1 := by
  intro hcard
  obtain ⟨i0, hi0⟩ := Finset.card_eq_one.mp hcard
  have hi0_mem : i0 ∈ Finset.univ.filter fun i : Fin 9 ↦ z₁ i j ≠ z₂ i j := by
    rw [hi0]; exact Finset.mem_singleton_self i0
  have hi0_ne : z₁ i0 j ≠ z₂ i0 j := (Finset.mem_filter.mp hi0_mem).2
  have hother : ∀ i : Fin 9, i ≠ i0 → z₁ i j = z₂ i j := by
    intro i hi
    by_contra hne
    have hm : i ∈ Finset.univ.filter fun i' : Fin 9 ↦ z₁ i' j ≠ z₂ i' j :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
    rw [hi0, Finset.mem_singleton] at hm
    exact hi hm
  obtain ⟨i1, hi1⟩ := (hz₁.col_bijective j).2 (z₂ i0 j)
  have hi1_ne : i1 ≠ i0 := fun heq ↦ hi0_ne (by rw [← hi1, heq])
  have heq_other : z₁ i1 j = z₂ i1 j := hother i1 hi1_ne
  exact hi1_ne (hz₂.col_injective j (hi1.symm.trans heq_other).symm)

private lemma changedCellGraph_degree_ne_one {z₁ z₂ : SudokuGrid}
    (hz₁ : IsCompletedGrid z₁) (hz₂ : IsCompletedGrid z₂) (v : ChangedVertex)
    [DecidableRel (changedCellGraph z₁ z₂).Adj] :
    (changedCellGraph z₁ z₂).degree v ≠ 1 := by
  cases v with
  | inl i =>
    have hcard : (changedCellGraph z₁ z₂).degree (Sum.inl i) =
        (Finset.univ.filter fun j : Fin 9 ↦ z₁ i j ≠ z₂ i j).card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w _ ↦ match w with | .inr j => j | .inl _ => 0)
        (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_) (fun j hj ↦ ?_)
      · rw [SimpleGraph.mem_neighborFinset] at hw
        cases w with
        | inl i' => exact absurd hw (changedCellGraph_not_adj_inl z₁ z₂ i i')
        | inr j =>
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (changedCellGraph_adj_inl_inr z₁ z₂ i j).mp hw⟩
      · rw [SimpleGraph.mem_neighborFinset] at hw₁ hw₂
        cases w₁ with
        | inl i₁ => exact absurd hw₁ (changedCellGraph_not_adj_inl z₁ z₂ i i₁)
        | inr j₁ =>
          cases w₂ with
          | inl i₂ => exact absurd hw₂ (changedCellGraph_not_adj_inl z₁ z₂ i i₂)
          | inr j₂ => exact congrArg Sum.inr heq
      · exact ⟨Sum.inr j, (SimpleGraph.mem_neighborFinset _ _ _).mpr
          ((changedCellGraph_adj_inl_inr z₁ z₂ i j).mpr (Finset.mem_filter.mp hj).2), rfl⟩
    rw [hcard]
    exact card_filter_row_ne_one hz₁ hz₂ i
  | inr j =>
    have hcard : (changedCellGraph z₁ z₂).degree (Sum.inr j) =
        (Finset.univ.filter fun i : Fin 9 ↦ z₁ i j ≠ z₂ i j).card := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun w _ ↦ match w with | .inl i => i | .inr _ => 0)
        (fun w hw ↦ ?_) (fun w₁ hw₁ w₂ hw₂ heq ↦ ?_) (fun i hi ↦ ?_)
      · rw [SimpleGraph.mem_neighborFinset] at hw
        cases w with
        | inl i =>
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (changedCellGraph_adj_inr_inl z₁ z₂ i j).mp hw⟩
        | inr j' => exact absurd hw (changedCellGraph_not_adj_inr z₁ z₂ j j')
      · rw [SimpleGraph.mem_neighborFinset] at hw₁ hw₂
        cases w₁ with
        | inl i₁ =>
          cases w₂ with
          | inl i₂ => exact congrArg Sum.inl heq
          | inr j₂ => exact absurd hw₂ (changedCellGraph_not_adj_inr z₁ z₂ j j₂)
        | inr j₁ => exact absurd hw₁ (changedCellGraph_not_adj_inr z₁ z₂ j j₁)
      · exact ⟨Sum.inl i, (SimpleGraph.mem_neighborFinset _ _ _).mpr
          ((changedCellGraph_adj_inr_inl z₁ z₂ i j).mpr (Finset.mem_filter.mp hi).2), rfl⟩
    rw [hcard]
    exact card_filter_col_ne_one hz₁ hz₂ j

private lemma changedCellGraph_card_edgeFinset {z₁ z₂ : SudokuGrid}
    [Fintype (changedCellGraph z₁ z₂).edgeSet] :
    (changedCellGraph z₁ z₂).edgeFinset.card = (cellDiffSet z₁ z₂).card := by
  refine Eq.symm (Finset.card_bij (fun (c : Cell) _ ↦ s(Sum.inl c.1, Sum.inr c.2))
    (fun c hc ↦ ?_) (fun c₁ _ c₂ _ h ↦ ?_) (fun e he ↦ ?_))
  · rw [SimpleGraph.mem_edgeFinset]
    exact (changedCellGraph_adj_inl_inr z₁ z₂ c.1 c.2).mpr (mem_cellDiffSet_iff.mp hc)
  · rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, _⟩
    · exact Prod.ext (Sum.inl.inj h1) (Sum.inr.inj h2)
    · exact absurd h1 Sum.inl_ne_inr
  · revert he
    refine Sym2.ind (fun u v he ↦ ?_) e
    rw [SimpleGraph.mem_edgeFinset] at he
    cases u with
    | inl i =>
      cases v with
      | inl i' => exact absurd he (changedCellGraph_not_adj_inl z₁ z₂ i i')
      | inr j => exact ⟨(i, j), mem_cellDiffSet_iff.mpr
          ((changedCellGraph_adj_inl_inr z₁ z₂ i j).mp he), rfl⟩
    | inr j =>
      cases v with
      | inl i => exact ⟨(i, j), mem_cellDiffSet_iff.mpr
          ((changedCellGraph_adj_inr_inl z₁ z₂ i j).mp he), Sym2.eq_swap⟩
      | inr j' => exact absurd he (changedCellGraph_not_adj_inr z₁ z₂ j j')

/-- Distinct completed Sudoku grids differ in at least four cells, proved via the bipartite
changed-cell graph where nonisolated vertices have degree at least two, yielding an even simple
cycle of length at least four. -/
theorem card_cellDiffSet_ge_four {z₁ z₂ : SudokuGrid}
    (hz₁ : IsCompletedGrid z₁) (hz₂ : IsCompletedGrid z₂) (hne : z₁ ≠ z₂) :
    4 ≤ (cellDiffSet z₁ z₂).card := by
  classical
  let G := changedCellGraph z₁ z₂
  have hne_set : (cellDiffSet z₁ z₂).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    exact hne (cellDiffSet_eq_empty_iff.mp hemp)
  let W : Type := {v : ChangedVertex // 0 < G.degree v}
  let H : SimpleGraph W := G.induce {v : ChangedVertex | 0 < G.degree v}
  have hW_ne : Nonempty W := by
    obtain ⟨c, hc⟩ := hne_set
    have hadj : G.Adj (Sum.inl c.1) (Sum.inr c.2) :=
      (changedCellGraph_adj_inl_inr z₁ z₂ c.1 c.2).mpr (mem_cellDiffSet_iff.mp hc)
    have hpos : 0 < G.degree (Sum.inl c.1) := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos]
      exact ⟨Sum.inr c.2, (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj⟩
    exact ⟨⟨Sum.inl c.1, hpos⟩⟩
  have hH_deg : ∀ w : W, 2 ≤ H.degree w := by
    intro ⟨v, hv⟩
    have hne1 : G.degree v ≠ 1 := changedCellGraph_degree_ne_one hz₁ hz₂ v
    have hge2 : 2 ≤ G.degree v := by omega
    have hdeg_eq : H.degree ⟨v, hv⟩ = G.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree,
        ← SimpleGraph.card_neighborFinset_eq_degree]
      refine Finset.card_bij (fun u _ ↦ u.1) (fun u hu ↦ ?_)
        (fun u₁ _ u₂ _ h ↦ Subtype.ext h) (fun u hu ↦ ?_)
      · rw [SimpleGraph.mem_neighborFinset] at hu ⊢
        exact hu
      · rw [SimpleGraph.mem_neighborFinset] at hu
        have hu_deg : 0 < G.degree u := by
          rw [← SimpleGraph.card_neighborFinset_eq_degree, Finset.card_pos]
          exact ⟨v, (SimpleGraph.mem_neighborFinset _ _ _).mpr hu.symm⟩
        exact ⟨⟨u, hu_deg⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hu, rfl⟩
    omega
  have hnot_acyc : ¬ H.IsAcyclic := by
    intro hacyc
    obtain ⟨w, hw⟩ := hacyc.exists_degree_le_one
    have := hH_deg w
    omega
  rw [SimpleGraph.not_isAcyclic_iff_exists_isCycle] at hnot_acyc
  obtain ⟨u, c, hc⟩ := hnot_acyc
  let f : H →g G := SimpleGraph.Hom.comap Subtype.val G
  let cG : G.Walk (f u) (f u) := c.map f
  have hcG_cyc : cG.IsCycle := hc.map Subtype.val_injective
  have hthree : 3 ≤ cG.length := hcG_cyc.three_le_length
  have heven : Even cG.length := by
    obtain ⟨col⟩ := isBipartite_changedCellGraph z₁ z₂
    exact SimpleGraph.isBipartite_iff_forall_walk_even_length.mp ⟨col⟩ (f u) cG
  have hfour_len : 4 ≤ cG.length := by
    rcases heven with ⟨k, hk⟩
    omega
  have hsub : cG.edges.toFinset ⊆ G.edgeFinset := by
    intro e he
    rw [List.mem_toFinset] at he
    rw [SimpleGraph.mem_edgeFinset]
    exact cG.edges_subset_edgeSet he
  have hcard_edges : cG.edges.length ≤ G.edgeFinset.card := by
    rw [← List.toFinset_card_of_nodup hcG_cyc.edges_nodup]
    exact Finset.card_le_card hsub
  rw [cG.length_edges] at hcard_edges
  have hedge : G.edgeFinset.card = (cellDiffSet z₁ z₂).card := changedCellGraph_card_edgeFinset
  omega

/-- Replacing `80` by `77` in the reference-exclusion inequality preserves the integer feasible
set. -/
theorem prop_exclude_strengthened_77 (P : SudokuPuzzle) (zbar : SudokuGrid)
    (hzbar : IsCompletedGrid zbar) (x : AssignmentVar)
    (hfeas : AssignmentFeasible P x) :
    assignmentAgreeSum zbar x ≤ 77 ↔ assignmentAgreeSum zbar x ≤ 80 := by
  have hbi := assignment_row_characterization hfeas.1 hfeas.2.1
  let z := gridOfAssignment x
  have hxeq : x = assignmentOfGrid z := hbi.2
  rw [hxeq, assignmentAgreeSum_ofGrid]
  constructor
  · intro h; linarith
  · intro h
    have hne : z ≠ zbar := by
      intro heq
      have h0 : cellDiffSet z zbar = ∅ := cellDiffSet_eq_empty_iff.mpr heq
      rw [h0] at h
      simp at h
      linarith
    have hge4 : (4 : ℝ) ≤ (cellDiffSet z zbar).card := by
      exact_mod_cast card_cellDiffSet_ge_four hbi.1 hzbar hne
    linarith

/-- Distinct completed Sudoku grids differ in at least four cells, so replacing `80` by `77` in
the reference-exclusion inequality preserves the integer feasible set for every puzzle `P`. -/
theorem prop_four :
    (∀ z₁ z₂ : SudokuGrid, IsCompletedGrid z₁ → IsCompletedGrid z₂ → z₁ ≠ z₂ →
      4 ≤ (cellDiffSet z₁ z₂).card) ∧
    (∀ (P : SudokuPuzzle) (zbar : SudokuGrid) (x : AssignmentVar), IsCompletedGrid zbar →
      ((AssignmentFeasible P x ∧ assignmentAgreeSum zbar x ≤ 77) ↔
        AssignmentExclusionFeasible P zbar x)) :=
  ⟨fun _ _ hz₁ hz₂ hne ↦ card_cellDiffSet_ge_four hz₁ hz₂ hne,
   fun P zbar x hzbar ↦ by
     rw [assignmentExclusionFeasible_iff]
     exact and_congr_right fun hfeas ↦ prop_exclude_strengthened_77 P zbar hzbar x hfeas⟩

end Papers.arxiv_2610_37411
