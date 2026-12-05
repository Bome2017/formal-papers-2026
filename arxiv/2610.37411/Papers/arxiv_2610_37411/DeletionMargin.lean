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

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Minimum Clue-Deletion Margin, Unavoidable Sets, and Robustness

Formalization of Section 4.7 (`sec:margin`), the monotonicity remark on clue addition (line 816),
and Appendix A.3 (`app:math-margin`) of Williams (`arXiv:2610.37411`):

- Minimum clue-deletion margin `deletionMargin` (`eq:rho`), indicator-sum and assignment MILP
  equivalences, and clue-deletion characterization (`prop:deletion-margin`).
- Unavoidable sets, minimal unavoidable sets, and the unavoidable-set characterization of the
  margin (`prop:margin`).
- Positivity `1 ≤ deletionMargin P zbar` for unique puzzles, minimal puzzles (`IsMinimalPuzzle`),
  proof that minimal puzzles have margin `1`, and an explicit concrete counterexample on
  `canonicalGrid` showing that margin `1` does not imply minimality.
- Preservation of uniqueness under clue addition (`HasUniqueCompletion.addClue`), clue-addition
  bounds and simultaneous `SudokuSymmetry` invariance (`cor:rho`).
- Appendix A.3 threshold equivalences (`r ≤ deletionMargin P zbar`), strict-increase criterion
  for adding a clue at a blank cell, and non-relabel-invariance of the `L₁` digit distance.

## Main declarations

- `completedGridsNe`, `deletionMargin`, `deletionMargin_eq_min_indicatorSum`,
  `assignmentDeletionObj`, `AssignmentDeletionFeasible`, `deletionMargin_assignment_milp`.
- `prop_deletion_margin`.
- `puzzleOfGrid`, `IsUnavoidableSet`, `IsMinimalUnavoidableSet`, `prop_margin`.
- `one_le_deletionMargin`, `IsMinimalPuzzle`, `IsMinimalPuzzle.deletionMargin_eq_one`,
  `exists_unique_deletionMargin_one_not_minimal`.
- `HasUniqueCompletion.addClue`, `cor_rho`.
- `deletionMargin_ge_iff_minimalUnavoidable`, `deletionMargin_ge_iff_deleteClues_unique`,
  `deletionMargin_addClue_eq_add_one_iff`, `l1DigitDistance`,
  `l1DigitDistance_not_relabel_invariant`.

## Source correspondence

- Section 4.7 (`sec:margin`, `eq:rho`, `prop:deletion-margin`, `prop:margin`, `cor:rho`) and
  Appendix A.3 (`app:math-margin`) of `paper.tex`
  (`arXiv:2610.37411`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_37411

/-! ### Minimum clue-deletion margin (`eq:rho`) and assignment MILP equivalence -/

/-- All completed Sudoku grids distinct from the reference grid `zbar`. -/
def completedGridsNe (zbar : SudokuGrid) : Set SudokuGrid :=
  {z : SudokuGrid | IsCompletedGrid z ∧ z ≠ zbar}

lemma completedGridsNe_def (zbar : SudokuGrid) :
    completedGridsNe zbar = {z : SudokuGrid | IsCompletedGrid z ∧ z ≠ zbar} := rfl

@[simp, grind =]
lemma mem_completedGridsNe_iff {zbar z : SudokuGrid} :
    z ∈ completedGridsNe zbar ↔ IsCompletedGrid z ∧ z ≠ zbar := Iff.rfl

lemma completedGridsNe_nonempty (zbar : SudokuGrid) : (completedGridsNe zbar).Nonempty := by
  obtain ⟨z, hz, hne⟩ := exists_ne_completedGrid zbar
  exact ⟨z, hz, hne⟩

/-- Minimum clue-deletion margin `ρ(P)` relative to reference grid `zbar`. -/
noncomputable def deletionMargin (P : SudokuPuzzle) (zbar : SudokuGrid) : ℕ :=
  sInf ((fun z ↦ (cluePositions P ∩ cellDiffSet z zbar).card) '' completedGridsNe zbar)

lemma deletionMargin_def (P : SudokuPuzzle) (zbar : SudokuGrid) :
    deletionMargin P zbar =
      sInf ((fun z ↦ (cluePositions P ∩ cellDiffSet z zbar).card) ''
        completedGridsNe zbar) := rfl

lemma deletionMargin_le {P : SudokuPuzzle} {zbar z : SudokuGrid}
    (hz : IsCompletedGrid z) (hne : z ≠ zbar) :
    deletionMargin P zbar ≤ (cluePositions P ∩ cellDiffSet z zbar).card :=
  Nat.sInf_le ⟨z, ⟨hz, hne⟩, rfl⟩

lemma exists_attaining_deletionMargin (P : SudokuPuzzle) (zbar : SudokuGrid) :
    ∃ z : SudokuGrid, IsCompletedGrid z ∧ z ≠ zbar ∧
      (cluePositions P ∩ cellDiffSet z zbar).card = deletionMargin P zbar := by
  have hne : ((fun z ↦ (cluePositions P ∩ cellDiffSet z zbar).card) ''
      completedGridsNe zbar).Nonempty :=
    (completedGridsNe_nonempty zbar).image _
  obtain ⟨z, ⟨hz, hne_z⟩, hcard⟩ := Nat.sInf_mem hne
  exact ⟨z, hz, hne_z, hcard⟩

lemma le_deletionMargin_iff {P : SudokuPuzzle} {zbar : SudokuGrid} {m : ℕ} :
    m ≤ deletionMargin P zbar ↔
      ∀ z : SudokuGrid, IsCompletedGrid z → z ≠ zbar →
        m ≤ (cluePositions P ∩ cellDiffSet z zbar).card := by
  constructor
  · intro hm z hz hne
    exact hm.trans (deletionMargin_le hz hne)
  · intro hall
    obtain ⟨z, hz, hne, hcard⟩ := exists_attaining_deletionMargin P zbar
    rw [← hcard]
    exact hall z hz hne

/-- Indicator-sum expression for `|𝒞(P) ∩ cellDiffSet z zbar|`. -/
lemma card_cluePositions_inter_cellDiffSet_eq_sum (P : SudokuPuzzle) (z zbar : SudokuGrid) :
    (cluePositions P ∩ cellDiffSet z zbar).card =
      ∑ c ∈ cluePositions P, if z c.1 c.2 ≠ zbar c.1 c.2 then 1 else 0 := by
  rw [Finset.sum_boole]
  simp only [Nat.cast_id]
  congr 1
  ext c
  simp only [Finset.mem_inter, mem_cellDiffSet_iff, Finset.mem_filter]

/-- Equivalence between `deletionMargin` and the indicator-sum minimum formulation. -/
theorem deletionMargin_eq_min_indicatorSum (P : SudokuPuzzle) (zbar : SudokuGrid) :
    deletionMargin P zbar =
      sInf ((fun z ↦ ∑ c ∈ cluePositions P, if z c.1 c.2 ≠ zbar c.1 c.2 then 1 else 0) ''
        completedGridsNe zbar) := by
  have himg :
      ((fun z ↦ (cluePositions P ∩ cellDiffSet z zbar).card) '' completedGridsNe zbar) =
        ((fun z ↦ ∑ c ∈ cluePositions P, if z c.1 c.2 ≠ zbar c.1 c.2 then 1 else 0) ''
          completedGridsNe zbar) := by
    ext m
    simp only [Set.mem_image]
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, (card_cluePositions_inter_cellDiffSet_eq_sum P z zbar).symm⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, card_cluePositions_inter_cellDiffSet_eq_sum P z zbar⟩
  rw [deletionMargin_def, himg]

/-- Assignment-model objective `∑_{(i, j) ∈ 𝒞(P)} (1 - x_{ij, \bar z_{ij}})` for the
minimum clue-deletion margin. -/
def assignmentDeletionObj (P : SudokuPuzzle) (zbar : SudokuGrid) (x : AssignmentVar) : ℝ :=
  ∑ c ∈ cluePositions P, (1 - x c.1 c.2 (zbar c.1 c.2))

lemma assignmentDeletionObj_def (P : SudokuPuzzle) (zbar : SudokuGrid) (x : AssignmentVar) :
    assignmentDeletionObj P zbar x =
      ∑ c ∈ cluePositions P, (1 - x c.1 c.2 (zbar c.1 c.2)) := rfl

/-- Feasibility region for the clue-deletion assignment MILP: binary Sudoku rules plus
reference exclusion, without imposing the puzzle clues. -/
def AssignmentDeletionFeasible (zbar : SudokuGrid) (x : AssignmentVar) : Prop :=
  IsBinaryVar x ∧ AssignmentSatisfiesSudoku x ∧ assignmentAgreeSum zbar x ≤ 80

lemma assignmentDeletionFeasible_def (zbar : SudokuGrid) (x : AssignmentVar) :
    AssignmentDeletionFeasible zbar x =
      (IsBinaryVar x ∧ AssignmentSatisfiesSudoku x ∧ assignmentAgreeSum zbar x ≤ 80) := rfl

@[simp, grind =]
lemma assignmentDeletionFeasible_iff {zbar : SudokuGrid} {x : AssignmentVar} :
    AssignmentDeletionFeasible zbar x ↔
      IsBinaryVar x ∧ AssignmentSatisfiesSudoku x ∧ assignmentAgreeSum zbar x ≤ 80 := Iff.rfl

lemma assignmentDeletionObj_ofGrid (P : SudokuPuzzle) (zbar z : SudokuGrid) :
    assignmentDeletionObj P zbar (assignmentOfGrid z) =
      ((cluePositions P ∩ cellDiffSet z zbar).card : ℝ) := by
  rw [assignmentDeletionObj_def, card_cluePositions_inter_cellDiffSet_eq_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [assignmentOfGrid_apply]
  by_cases h : z c.1 c.2 = zbar c.1 c.2 <;> simp [h]

lemma assignmentDeletionFeasible_iff_exists_grid {zbar : SudokuGrid} {x : AssignmentVar} :
    AssignmentDeletionFeasible zbar x ↔
      ∃ z : SudokuGrid, IsCompletedGrid z ∧ z ≠ zbar ∧ x = assignmentOfGrid z := by
  constructor
  · rintro ⟨hbin, hsud, hexcl⟩
    obtain ⟨hz, hxeq⟩ := assignment_row_characterization hbin hsud
    rw [hxeq] at hexcl
    have hne := (assignment_exclusion_iff zbar (gridOfAssignment x)).mp hexcl
    exact ⟨gridOfAssignment x, hz, hne, hxeq⟩
  · rintro ⟨z, hz, hne, rfl⟩
    exact ⟨isBinaryVar_assignmentOfGrid z, hz.assignmentSatisfiesSudoku,
      (assignment_exclusion_iff zbar z).mpr hne⟩

/-- The minimum clue-deletion margin equals the optimal objective of the clue-free binary
assignment model subject to Sudoku rules and reference exclusion. -/
theorem deletionMargin_assignment_milp (P : SudokuPuzzle) (zbar : SudokuGrid) :
    (∀ x : AssignmentVar, AssignmentDeletionFeasible zbar x →
      (deletionMargin P zbar : ℝ) ≤ assignmentDeletionObj P zbar x) ∧
    (∃ x : AssignmentVar, AssignmentDeletionFeasible zbar x ∧
      assignmentDeletionObj P zbar x = (deletionMargin P zbar : ℝ)) := by
  constructor
  · intro x hx
    obtain ⟨z, hz, hne, rfl⟩ := assignmentDeletionFeasible_iff_exists_grid.mp hx
    rw [assignmentDeletionObj_ofGrid]
    exact_mod_cast deletionMargin_le hz hne
  · obtain ⟨z, hz, hne, hcard⟩ := exists_attaining_deletionMargin P zbar
    refine ⟨assignmentOfGrid z, ?_, ?_⟩
    · exact assignmentDeletionFeasible_iff_exists_grid.mpr ⟨z, hz, hne, rfl⟩
    · rw [assignmentDeletionObj_ofGrid, hcard]

/-! ### Clue-deletion characterization (`prop:deletion-margin`) -/

lemma IsCompletion.clue_eq {P : SudokuPuzzle} {z : SudokuGrid} (hz : IsCompletion P z)
    {c : Cell} (hc : c ∈ cluePositions P) : P c.1 c.2 = some (z c.1 c.2) := by
  obtain ⟨d, hd⟩ := mem_cluePositions_iff_exists.mp hc
  rw [hd, hz.2 c.1 c.2 d hd]

lemma isCompletion_deleteClues_iff {P : SudokuPuzzle} {zbar z : SudokuGrid}
    (hzbar : IsCompletion P zbar) (R : Finset Cell) :
    IsCompletion (deleteClues P R) z ↔
      IsCompletedGrid z ∧ cluePositions P ∩ cellDiffSet z zbar ⊆ R := by
  constructor
  · intro hz
    refine ⟨hz.1, fun c hc ↦ ?_⟩
    obtain ⟨hcP, hdiff⟩ := Finset.mem_inter.mp hc
    rw [mem_cellDiffSet_iff] at hdiff
    by_contra hcR
    have hclue : deleteClues P R c.1 c.2 = some (zbar c.1 c.2) := by
      simp only [deleteClues_apply, hcR, ↓reduceIte]
      exact hzbar.clue_eq hcP
    exact hdiff (hz.2 c.1 c.2 (zbar c.1 c.2) hclue)
  · rintro ⟨hz, hsub⟩
    refine ⟨hz, fun i j d hdel ↦ ?_⟩
    rw [deleteClues_apply] at hdel
    by_cases hij : (i, j) ∈ R
    · simp [hij] at hdel
    · simp only [hij, ↓reduceIte] at hdel
      have hcP : (i, j) ∈ cluePositions P :=
        mem_cluePositions_iff_exists.mpr ⟨d, hdel⟩
      have hzd : zbar i j = d := hzbar.2 i j d hdel
      by_contra hne
      have hdiff : (i, j) ∈ cluePositions P ∩ cellDiffSet z zbar := by
        refine Finset.mem_inter.mpr ⟨hcP, mem_cellDiffSet_iff.mpr ?_⟩
        rwa [hzd]
      exact hij (hsub hdiff)

/-- Clue-deletion characterization of `deletionMargin`: for a uniquely completable puzzle `P`,
`deletionMargin P zbar` is the minimum number of original clues whose deletion permits an
alternative completion. -/
theorem prop_deletion_margin (P : SudokuPuzzle) (zbar : SudokuGrid)
    (huniq : HasUniqueCompletion P zbar) :
    (∃ R ⊆ cluePositions P, R.card = deletionMargin P zbar ∧
      ∃ z : SudokuGrid, IsCompletion (deleteClues P R) z ∧ z ≠ zbar) ∧
    (∀ R ⊆ cluePositions P,
      (∃ z : SudokuGrid, IsCompletion (deleteClues P R) z ∧ z ≠ zbar) →
        deletionMargin P zbar ≤ R.card) := by
  constructor
  · obtain ⟨z, hz, hne, hcard⟩ := exists_attaining_deletionMargin P zbar
    refine ⟨cluePositions P ∩ cellDiffSet z zbar, Finset.inter_subset_left, hcard, z, ?_, hne⟩
    exact (isCompletion_deleteClues_iff huniq.1 _).mpr ⟨hz, Finset.Subset.rfl⟩
  · rintro R _ ⟨z, hz, hne⟩
    obtain ⟨hzgrid, hsub⟩ := (isCompletion_deleteClues_iff huniq.1 R).mp hz
    exact (deletionMargin_le hzgrid hne).trans (Finset.card_le_card hsub)

/-! ### Unavoidable sets and minimal unavoidable-set characterization (`prop:margin`) -/

/-- Full-clue puzzle extracted from a completed grid `z`. -/
def puzzleOfGrid (z : SudokuGrid) : SudokuPuzzle :=
  Matrix.of fun i j ↦ some (z i j)

lemma puzzleOfGrid_def (z : SudokuGrid) :
    puzzleOfGrid z = Matrix.of fun i j ↦ some (z i j) := rfl

@[simp, grind =]
lemma puzzleOfGrid_apply (z : SudokuGrid) (i j : Fin 9) :
    puzzleOfGrid z i j = some (z i j) := rfl

lemma cluePositions_puzzleOfGrid (z : SudokuGrid) :
    cluePositions (puzzleOfGrid z) = Finset.univ := by
  ext c
  simp only [mem_cluePositions_iff, puzzleOfGrid_apply, Option.isSome_some, Finset.mem_univ]

lemma isCompletion_puzzleOfGrid_self {z : SudokuGrid} (hz : IsCompletedGrid z) :
    IsCompletion (puzzleOfGrid z) z := by
  refine ⟨hz, fun i j d h ↦ ?_⟩
  simp only [puzzleOfGrid_apply, Option.some.injEq] at h
  exact h

lemma hasUniqueCompletion_puzzleOfGrid {z : SudokuGrid} (hz : IsCompletedGrid z) :
    HasUniqueCompletion (puzzleOfGrid z) z := by
  refine ⟨isCompletion_puzzleOfGrid_self hz, fun w hw ↦ ?_⟩
  ext i j
  exact congrArg Fin.val (hw.2 i j (z i j) (puzzleOfGrid_apply z i j))

/-- A set of cells `U` is unavoidable for `zbar` if fixing every cell outside `U` to `zbar`
still permits a distinct completed grid `z ≠ zbar`. -/
def IsUnavoidableSet (zbar : SudokuGrid) (U : Finset Cell) : Prop :=
  ∃ z : SudokuGrid, IsCompletedGrid z ∧ z ≠ zbar ∧ ∀ c : Cell, c ∉ U → z c.1 c.2 = zbar c.1 c.2

lemma isUnavoidableSet_def (zbar : SudokuGrid) (U : Finset Cell) :
    IsUnavoidableSet zbar U =
      ∃ z : SudokuGrid, IsCompletedGrid z ∧ z ≠ zbar ∧
        ∀ c : Cell, c ∉ U → z c.1 c.2 = zbar c.1 c.2 := rfl

@[simp, grind =]
lemma isUnavoidableSet_iff {zbar : SudokuGrid} {U : Finset Cell} :
    IsUnavoidableSet zbar U ↔
      ∃ z : SudokuGrid, IsCompletedGrid z ∧ z ≠ zbar ∧
        ∀ c : Cell, c ∉ U → z c.1 c.2 = zbar c.1 c.2 := Iff.rfl

lemma isUnavoidableSet_iff_cellDiffSet (zbar : SudokuGrid) (U : Finset Cell) :
    IsUnavoidableSet zbar U ↔
      ∃ z : SudokuGrid, IsCompletedGrid z ∧ z ≠ zbar ∧ cellDiffSet z zbar ⊆ U := by
  constructor
  · rintro ⟨z, hz, hne, hagree⟩
    refine ⟨z, hz, hne, fun c hc ↦ ?_⟩
    by_contra hnot
    exact (mem_cellDiffSet_iff.mp hc) (hagree c hnot)
  · rintro ⟨z, hz, hne, hsub⟩
    refine ⟨z, hz, hne, fun c hc ↦ ?_⟩
    by_contra hdiff
    exact hc (hsub (mem_cellDiffSet_iff.mpr hdiff))

lemma isUnavoidableSet_cellDiffSet {zbar z : SudokuGrid}
    (hz : IsCompletedGrid z) (hne : z ≠ zbar) :
    IsUnavoidableSet zbar (cellDiffSet z zbar) :=
  (isUnavoidableSet_iff_cellDiffSet zbar (cellDiffSet z zbar)).mpr ⟨z, hz, hne, Finset.Subset.rfl⟩

lemma isUnavoidableSet_iff_exists_ne_completion_deleteClues {zbar : SudokuGrid}
    (hzbar : IsCompletedGrid zbar) (U : Finset Cell) :
    IsUnavoidableSet zbar U ↔
      ∃ z : SudokuGrid, IsCompletion (deleteClues (puzzleOfGrid zbar) U) z ∧ z ≠ zbar := by
  rw [isUnavoidableSet_iff_cellDiffSet]
  constructor
  · rintro ⟨z, hz, hne, hsub⟩
    refine ⟨z, ?_, hne⟩
    refine (isCompletion_deleteClues_iff (isCompletion_puzzleOfGrid_self hzbar) U).mpr ⟨hz, ?_⟩
    rw [cluePositions_puzzleOfGrid, Finset.univ_inter]
    exact hsub
  · rintro ⟨z, hz, hne⟩
    obtain ⟨hzgrid, hsub⟩ :=
      (isCompletion_deleteClues_iff (isCompletion_puzzleOfGrid_self hzbar) U).mp hz
    rw [cluePositions_puzzleOfGrid, Finset.univ_inter] at hsub
    exact ⟨z, hzgrid, hne, hsub⟩

/-- A minimal unavoidable set of `zbar` is an unavoidable set containing no proper unavoidable
subset. -/
def IsMinimalUnavoidableSet (zbar : SudokuGrid) (U : Finset Cell) : Prop :=
  IsUnavoidableSet zbar U ∧ ∀ V : Finset Cell, V ⊂ U → ¬ IsUnavoidableSet zbar V

lemma isMinimalUnavoidableSet_def (zbar : SudokuGrid) (U : Finset Cell) :
    IsMinimalUnavoidableSet zbar U =
      (IsUnavoidableSet zbar U ∧ ∀ V : Finset Cell, V ⊂ U → ¬ IsUnavoidableSet zbar V) := rfl

@[simp, grind =]
lemma isMinimalUnavoidableSet_iff {zbar : SudokuGrid} {U : Finset Cell} :
    IsMinimalUnavoidableSet zbar U ↔
      IsUnavoidableSet zbar U ∧ ∀ V : Finset Cell, V ⊂ U → ¬ IsUnavoidableSet zbar V := Iff.rfl

lemma exists_minimalUnavoidableSet_subset {zbar : SudokuGrid} {U : Finset Cell}
    (hU : IsUnavoidableSet zbar U) :
    ∃ V ⊆ U, IsMinimalUnavoidableSet zbar V := by
  classical
  let S : Finset (Finset Cell) := U.powerset.filter (IsUnavoidableSet zbar)
  have hUmem : U ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr Finset.Subset.rfl, hU⟩
  obtain ⟨V, hVmem, hVmin⟩ := S.exists_min_image Finset.card ⟨U, hUmem⟩
  obtain ⟨hVU, hVunav⟩ := Finset.mem_filter.mp hVmem
  refine ⟨V, Finset.mem_powerset.mp hVU, hVunav, fun W hWV hWunav ↦ ?_⟩
  have hWmem : W ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hWV.subset.trans (Finset.mem_powerset.mp hVU)),
      hWunav⟩
  have hcard_le := hVmin W hWmem
  have hcard_lt := Finset.card_lt_card hWV
  omega

lemma IsMinimalUnavoidableSet.eq_cellDiffSet {zbar : SudokuGrid} {U : Finset Cell}
    (hmin : IsMinimalUnavoidableSet zbar U) :
    ∃ z : SudokuGrid, IsCompletedGrid z ∧ z ≠ zbar ∧ U = cellDiffSet z zbar := by
  obtain ⟨z, hz, hne, hsub⟩ := (isUnavoidableSet_iff_cellDiffSet zbar U).mp hmin.1
  refine ⟨z, hz, hne, ?_⟩
  by_contra hne_set
  have hssub : cellDiffSet z zbar ⊂ U := ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ hne_set h.symm⟩
  exact hmin.2 (cellDiffSet z zbar) hssub (isUnavoidableSet_cellDiffSet hz hne)

/-- Unavoidable-set characterization of `deletionMargin`: the margin equals the minimum
cardinality of `𝒞(P) ∩ U` over all minimal unavoidable sets `U` of `zbar`. -/
theorem prop_margin (P : SudokuPuzzle) (zbar : SudokuGrid) :
    (∀ U : Finset Cell, IsMinimalUnavoidableSet zbar U →
      deletionMargin P zbar ≤ (cluePositions P ∩ U).card) ∧
    (∃ U : Finset Cell, IsMinimalUnavoidableSet zbar U ∧
      (cluePositions P ∩ U).card = deletionMargin P zbar) := by
  constructor
  · intro U hmin
    obtain ⟨z, hz, hne, rfl⟩ := hmin.eq_cellDiffSet
    exact deletionMargin_le hz hne
  · obtain ⟨z, hz, hne, hcard⟩ := exists_attaining_deletionMargin P zbar
    obtain ⟨U, hUsub, hUmin⟩ :=
      exists_minimalUnavoidableSet_subset (isUnavoidableSet_cellDiffSet hz hne)
    refine ⟨U, hUmin, le_antisymm ?_ ?_⟩
    · rw [← hcard]
      exact Finset.card_le_card (Finset.inter_subset_inter_left hUsub)
    · obtain ⟨w, hw, hwne, rfl⟩ := hUmin.eq_cellDiffSet
      exact deletionMargin_le hw hwne

/-! ### Positivity, minimality, concrete counterexample, clue addition, and symmetries -/

/-- A puzzle with a unique completion has deletion margin at least `1`. -/
theorem one_le_deletionMargin {P : SudokuPuzzle} {zbar : SudokuGrid}
    (huniq : HasUniqueCompletion P zbar) : 1 ≤ deletionMargin P zbar := by
  rw [le_deletionMargin_iff]
  intro z hz hne
  rw [Finset.one_le_card]
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  have hsub : cluePositions P ∩ cellDiffSet z zbar ⊆ ∅ := hemp.subset
  have hcomp : IsCompletion P z := by
    have hdel := (isCompletion_deleteClues_iff huniq.1 ∅).mpr ⟨hz, hsub⟩
    have hpeq : deleteClues P ∅ = P := by
      ext i j
      simp [deleteClues_apply]
    rwa [hpeq] at hdel
  exact hne (huniq.2 z hcomp)

lemma cluePositions_nonempty_of_hasUniqueCompletion {P : SudokuPuzzle} {zbar : SudokuGrid}
    (huniq : HasUniqueCompletion P zbar) : (cluePositions P).Nonempty := by
  by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp
  obtain ⟨z, hz, hne⟩ := exists_ne_completedGrid zbar
  have hcomp : IsCompletion P z := by
    refine ⟨hz, fun i j d hp ↦ ?_⟩
    have hmem : (i, j) ∈ cluePositions P := mem_cluePositions_iff_exists.mpr ⟨d, hp⟩
    rw [hemp] at hmem
    simp at hmem
  exact hne (huniq.2 z hcomp)

/-- A puzzle `P` with unique completion `zbar` is minimal if deleting any single clue destroys
uniqueness. -/
def IsMinimalPuzzle (P : SudokuPuzzle) (zbar : SudokuGrid) : Prop :=
  HasUniqueCompletion P zbar ∧
    ∀ c ∈ cluePositions P, ¬ HasUniqueCompletion (deleteClues P {c}) zbar

lemma isMinimalPuzzle_def (P : SudokuPuzzle) (zbar : SudokuGrid) :
    IsMinimalPuzzle P zbar =
      (HasUniqueCompletion P zbar ∧
        ∀ c ∈ cluePositions P, ¬ HasUniqueCompletion (deleteClues P {c}) zbar) := rfl

@[simp, grind =]
lemma isMinimalPuzzle_iff {P : SudokuPuzzle} {zbar : SudokuGrid} :
    IsMinimalPuzzle P zbar ↔
      HasUniqueCompletion P zbar ∧
        ∀ c ∈ cluePositions P, ¬ HasUniqueCompletion (deleteClues P {c}) zbar := Iff.rfl

/-- Every minimal puzzle has deletion margin equal to `1`. -/
theorem IsMinimalPuzzle.deletionMargin_eq_one {P : SudokuPuzzle} {zbar : SudokuGrid}
    (hmin : IsMinimalPuzzle P zbar) : deletionMargin P zbar = 1 := by
  refine le_antisymm ?_ (one_le_deletionMargin hmin.1)
  obtain ⟨c, hc⟩ := cluePositions_nonempty_of_hasUniqueCompletion hmin.1
  have hnot := hmin.2 c hc
  have hcomp_zbar : IsCompletion (deleteClues P {c}) zbar :=
    (isCompletion_deleteClues_iff hmin.1.1 {c}).mpr
      ⟨hmin.1.1.1, by intro x hx; simp [cellDiffSet_eq_empty_iff.mpr rfl] at hx⟩
  have hex : ∃ z : SudokuGrid, IsCompletion (deleteClues P {c}) z ∧ z ≠ zbar := by
    by_contra hno
    push Not at hno
    exact hnot ⟨hcomp_zbar, hno⟩
  have hsub : {c} ⊆ cluePositions P := Finset.singleton_subset_iff.mpr hc
  have hle := (prop_deletion_margin P zbar hmin.1).2 {c} hsub hex
  simpa using hle

/-- A uniquely completable puzzle has deletion margin `1` iff there exists at least one clue whose
removal destroys uniqueness. -/
theorem deletionMargin_eq_one_iff_exists_clue_not_unique {P : SudokuPuzzle} {zbar : SudokuGrid}
    (huniq : HasUniqueCompletion P zbar) :
    deletionMargin P zbar = 1 ↔
      ∃ c ∈ cluePositions P, ¬ HasUniqueCompletion (deleteClues P {c}) zbar := by
  have h1 := one_le_deletionMargin huniq
  constructor
  · intro hm
    obtain ⟨R, hRsub, hRcard, z, hzcomp, hzne⟩ := (prop_deletion_margin P zbar huniq).1
    rw [hm] at hRcard
    obtain ⟨c, hcR⟩ := Finset.card_eq_one.mp hRcard
    refine ⟨c, hRsub (hcR ▸ Finset.mem_singleton_self c), fun huc ↦ hzne ?_⟩
    rw [hcR] at hzcomp
    exact huc.2 z hzcomp
  · rintro ⟨c, hcP, hnot⟩
    have hcomp_zbar : IsCompletion (deleteClues P {c}) zbar :=
      (isCompletion_deleteClues_iff huniq.1 {c}).mpr
        ⟨huniq.1.1, by intro x hx; simp [cellDiffSet_eq_empty_iff.mpr rfl] at hx⟩
    have hex : ∃ z : SudokuGrid, IsCompletion (deleteClues P {c}) z ∧ z ≠ zbar := by
      by_contra hno
      push Not at hno
      exact hnot ⟨hcomp_zbar, hno⟩
    have hle := (prop_deletion_margin P zbar huniq).2 {c} (Finset.singleton_subset_iff.mpr hcP) hex
    have hle1 : deletionMargin P zbar ≤ 1 := by simpa using hle
    omega

/-! #### Concrete witness for `deletionMargin = 1` without minimality -/

private def nonMinimalBlankSet : Finset Cell :=
  {(0, 3), (0, 6), (1, 0), (1, 3), (1, 6)}

private def nonMinimalPuzzle : SudokuPuzzle :=
  deleteClues (puzzleOfGrid canonicalGrid) nonMinimalBlankSet

private def nonMinimalAltGrid : SudokuGrid :=
  Matrix.of fun i j ↦
    if j.val % 3 = 0 then canonicalGrid (Equiv.swap (0 : Fin 9) 1 i) j
    else canonicalGrid i j

private lemma canonicalGrid_apply_block (k i l j : Fin 3) :
    canonicalGrid (Matrix.sudokuBlockEquiv 3 (k, i)) (Matrix.sudokuBlockEquiv 3 (l, j)) =
      Matrix.sudokuBlockEquiv 3
        (⟨(i.val + l.val) % 3, Nat.mod_lt _ (by omega)⟩,
         ⟨(k.val + j.val) % 3, Nat.mod_lt _ (by omega)⟩) := by
  rw [canonicalGrid_apply, Matrix.cyclicSudokuMatrix_apply]

private lemma canonicalGrid_0_0 : canonicalGrid 0 0 = 0 := by
  have h0 : (0 : Fin 9) = Matrix.sudokuBlockEquiv 3 (0, 0) := by ext; rfl
  rw [h0, canonicalGrid_apply_block]
  ext
  simp

private lemma canonicalGrid_1_0 : canonicalGrid 1 0 = 3 := by
  have h0 : (0 : Fin 9) = Matrix.sudokuBlockEquiv 3 (0, 0) := by ext; rfl
  have h1 : (1 : Fin 9) = Matrix.sudokuBlockEquiv 3 (0, 1) := by ext; rfl
  rw [h1, h0, canonicalGrid_apply_block]
  ext
  rw [Matrix.sudokuBlockEquiv_apply_val]
  decide

private lemma canonicalGrid_0_3 : canonicalGrid 0 3 = 3 := by
  have h0 : (0 : Fin 9) = Matrix.sudokuBlockEquiv 3 (0, 0) := by ext; rfl
  have h3 : (3 : Fin 9) = Matrix.sudokuBlockEquiv 3 (1, 0) := by
    ext; rw [Matrix.sudokuBlockEquiv_apply_val]; decide
  rw [h0, h3, canonicalGrid_apply_block]
  ext
  rw [Matrix.sudokuBlockEquiv_apply_val]
  decide

private lemma canonicalGrid_0_6 : canonicalGrid 0 6 = 6 := by
  have h0 : (0 : Fin 9) = Matrix.sudokuBlockEquiv 3 (0, 0) := by ext; rfl
  have h6 : (6 : Fin 9) = Matrix.sudokuBlockEquiv 3 (2, 0) := by
    ext; rw [Matrix.sudokuBlockEquiv_apply_val]; decide
  rw [h0, h6, canonicalGrid_apply_block]
  ext
  rw [Matrix.sudokuBlockEquiv_apply_val]
  decide

private lemma canonicalGrid_1_6 : canonicalGrid 1 6 = 0 := by
  have h1 : (1 : Fin 9) = Matrix.sudokuBlockEquiv 3 (0, 1) := by ext; rfl
  have h6 : (6 : Fin 9) = Matrix.sudokuBlockEquiv 3 (2, 0) := by
    ext; rw [Matrix.sudokuBlockEquiv_apply_val]; decide
  rw [h1, h6, canonicalGrid_apply_block]
  ext
  rw [Matrix.sudokuBlockEquiv_apply_val]
  decide

private def row0ShiftPerm (j : Fin 9) : Fin 9 :=
  if j.val % 3 = 0 then ⟨(j.val + 3) % 9, Nat.mod_lt _ (by omega)⟩ else j

private def row1ShiftPerm (j : Fin 9) : Fin 9 :=
  if j.val % 3 = 0 then ⟨(j.val + 6) % 9, Nat.mod_lt _ (by omega)⟩ else j

private lemma row0ShiftPerm_inj : Function.Injective row0ShiftPerm := by
  decide

private lemma row1ShiftPerm_inj : Function.Injective row1ShiftPerm := by
  decide

private lemma canonicalGrid_one_eq_zero_shift (j : Fin 9) (hj : j.val % 3 = 0) :
    canonicalGrid 1 j = canonicalGrid 0 (row0ShiftPerm j) := by
  obtain ⟨⟨l, m⟩, rfl⟩ := (Matrix.sudokuBlockEquiv 3).surjective j
  have hm0 : m = 0 := by
    simp only [Matrix.sudokuBlockEquiv_apply_val] at hj
    have hm := m.isLt
    ext
    omega
  subst hm0
  have h0 : (0 : Fin 9) = Matrix.sudokuBlockEquiv 3 (0, 0) := by ext; rfl
  have h1 : (1 : Fin 9) = Matrix.sudokuBlockEquiv 3 (0, 1) := by ext; rfl
  have hshift :
      row0ShiftPerm (Matrix.sudokuBlockEquiv 3 (l, 0)) =
        Matrix.sudokuBlockEquiv 3 (⟨(l.val + 1) % 3, Nat.mod_lt _ (by omega)⟩, 0) := by
    ext
    simp only [row0ShiftPerm, Matrix.sudokuBlockEquiv_apply_val, Fin.val_zero, zero_add]
    have hl := l.isLt
    have hmod : (3 * l.val) % 3 = 0 := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hmod h]
    dsimp only
    omega
  rw [hshift, h1, h0, canonicalGrid_apply_block, canonicalGrid_apply_block]
  congr 2
  ext
  simp only [Fin.val_zero, zero_add]
  omega

private lemma canonicalGrid_zero_eq_one_shift (j : Fin 9) (hj : j.val % 3 = 0) :
    canonicalGrid 0 j = canonicalGrid 1 (row1ShiftPerm j) := by
  obtain ⟨⟨l, m⟩, rfl⟩ := (Matrix.sudokuBlockEquiv 3).surjective j
  have hm0 : m = 0 := by
    simp only [Matrix.sudokuBlockEquiv_apply_val] at hj
    have hm := m.isLt
    ext
    omega
  subst hm0
  have h0 : (0 : Fin 9) = Matrix.sudokuBlockEquiv 3 (0, 0) := by ext; rfl
  have h1 : (1 : Fin 9) = Matrix.sudokuBlockEquiv 3 (0, 1) := by ext; rfl
  have hshift :
      row1ShiftPerm (Matrix.sudokuBlockEquiv 3 (l, 0)) =
        Matrix.sudokuBlockEquiv 3 (⟨(l.val + 2) % 3, Nat.mod_lt _ (by omega)⟩, 0) := by
    ext
    simp only [row1ShiftPerm, Matrix.sudokuBlockEquiv_apply_val, Fin.val_zero, zero_add]
    have hl := l.isLt
    have hmod : (3 * l.val) % 3 = 0 := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hmod h]
    dsimp only
    omega
  rw [hshift, h0, h1, canonicalGrid_apply_block, canonicalGrid_apply_block]
  congr 2
  ext
  simp only [Fin.val_zero, zero_add]
  omega

private lemma isCompletedGrid_nonMinimalAltGrid : IsCompletedGrid nonMinimalAltGrid := by
  rw [isCompletedGrid_iff, Matrix.isSudokuMatrixFinSq_iff]
  refine ⟨fun i j₁ j₂ h ↦ ?_, fun j i₁ i₂ h ↦ ?_, fun k l p₁ p₂ h ↦ ?_⟩
  · have hrow : ∀ j : Fin 9,
        (i = 0 → nonMinimalAltGrid 0 j = canonicalGrid 0 (row0ShiftPerm j)) ∧
        (i = 1 → nonMinimalAltGrid 1 j = canonicalGrid 1 (row1ShiftPerm j)) := by
      intro j
      refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
      · subst hi
        simp only [nonMinimalAltGrid, Matrix.of_apply]
        by_cases hj : j.val % 3 = 0
        · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hj hc, Equiv.swap_apply_left]
          exact (canonicalGrid_one_eq_zero_shift j hj).trans (by
            have hsw : row0ShiftPerm j = ⟨(j.val + 3) % 9, Nat.mod_lt _ (by omega)⟩ := by
              simp [row0ShiftPerm, hj]
            rw [hsw])
        · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hj]
          simp [row0ShiftPerm, hj]
      · subst hi
        simp only [nonMinimalAltGrid, Matrix.of_apply]
        by_cases hj : j.val % 3 = 0
        · rw [ite_eq_left_iff.mpr fun hc ↦ absurd hj hc, Equiv.swap_apply_right]
          exact (canonicalGrid_zero_eq_one_shift j hj).trans (by
            have hsw : row1ShiftPerm j = ⟨(j.val + 6) % 9, Nat.mod_lt _ (by omega)⟩ := by
              simp [row1ShiftPerm, hj]
            rw [hsw])
        · rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hj]
          simp [row1ShiftPerm, hj]
    by_cases hi0 : i = 0
    · subst hi0
      rw [(hrow j₁).1 rfl, (hrow j₂).1 rfl] at h
      exact row0ShiftPerm_inj (isCompletedGrid_canonicalGrid.row_injective 0 h)
    · by_cases hi1 : i = 1
      · subst hi1
        rw [(hrow j₁).2 rfl, (hrow j₂).2 rfl] at h
        exact row1ShiftPerm_inj (isCompletedGrid_canonicalGrid.row_injective 1 h)
      · have hsw : Equiv.swap (0 : Fin 9) 1 i = i := Equiv.swap_apply_of_ne_of_ne hi0 hi1
        simp only [nonMinimalAltGrid, Matrix.of_apply, hsw, ite_self] at h
        exact isCompletedGrid_canonicalGrid.row_injective i h
  · simp only [nonMinimalAltGrid, Matrix.of_apply] at h
    split_ifs at h with hj
    · exact (Equiv.swap (0 : Fin 9) 1).injective
        (isCompletedGrid_canonicalGrid.col_injective j h)
    · exact isCompletedGrid_canonicalGrid.col_injective j h
  · by_cases hk0 : k = 0
    · subst hk0
      let φ : Fin 3 × Fin 3 → Fin 3 × Fin 3 := fun p ↦
        (if p.2 = 0 then Equiv.swap (0 : Fin 3) 1 p.1 else p.1, p.2)
      have hφ_inj : Function.Injective φ := by
        intro q₁ q₂ hq
        rcases Prod.mk.inj hq with ⟨h1, h2⟩
        rw [h2] at h1
        split_ifs at h1
        · exact Prod.ext ((Equiv.swap (0 : Fin 3) 1).injective h1) h2
        · exact Prod.ext h1 h2
      have heval : ∀ p : Fin 3 × Fin 3,
          nonMinimalAltGrid (Matrix.sudokuBlockEquiv 3 (0, p.1))
            (Matrix.sudokuBlockEquiv 3 (l, p.2)) =
          canonicalGrid (Matrix.sudokuBlockEquiv 3 (0, (φ p).1))
            (Matrix.sudokuBlockEquiv 3 (l, (φ p).2)) := by
        intro ⟨a, b⟩
        simp only [nonMinimalAltGrid, Matrix.of_apply, Matrix.sudokuBlockEquiv_apply_val, φ]
        by_cases hb : b = 0
        · subst hb
          have hmod : (0 + 3 * l.val) % 3 = 0 := by omega
          rw [ite_eq_left_iff.mpr fun h ↦ absurd hmod (by simp at h)]
          have hswap : Equiv.swap (0 : Fin 9) 1 (Matrix.sudokuBlockEquiv 3 (0, a)) =
              Matrix.sudokuBlockEquiv 3 (0, Equiv.swap (0 : Fin 3) 1 a) := by
            fin_cases a <;> decide
          simp [hswap]
        · have hb' : b.val ≠ 0 := fun hv ↦ hb (Fin.ext hv)
          have hbv := b.isLt
          have hmod : (b.val + 3 * l.val) % 3 ≠ 0 := by omega
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmod]
          simp [hb]
      dsimp only at h
      rw [heval p₁, heval p₂] at h
      exact hφ_inj (isCompletedGrid_canonicalGrid.subblock_injective 0 l h)
    · have hsw : ∀ a : Fin 3,
          Equiv.swap (0 : Fin 9) 1 (Matrix.sudokuBlockEquiv 3 (k, a)) =
            Matrix.sudokuBlockEquiv 3 (k, a) := by
        intro a
        apply Equiv.swap_apply_of_ne_of_ne <;>
        · intro heq
          have hkval := congrArg Fin.val heq
          simp only [Matrix.sudokuBlockEquiv_apply_val, Fin.val_zero, Fin.val_one] at hkval
          have hk0' : k.val ≠ 0 := fun hv ↦ hk0 (Fin.ext hv)
          have hkv := k.isLt
          have hav := a.isLt
          omega
      dsimp only at h
      simp only [nonMinimalAltGrid, Matrix.of_apply, hsw, ite_self] at h
      exact isCompletedGrid_canonicalGrid.subblock_injective k l h

private lemma eq_of_agree_except_one_row {z₁ z₂ : SudokuGrid}
    (hz₁ : IsCompletedGrid z₁) (hz₂ : IsCompletedGrid z₂) (i j₀ : Fin 9)
    (hother : ∀ j : Fin 9, j ≠ j₀ → z₁ i j = z₂ i j) : z₁ i j₀ = z₂ i j₀ := by
  obtain ⟨j₁, hj₁⟩ := (hz₁.row_bijective i).2 (z₂ i j₀)
  have hj_eq : j₁ = j₀ := by
    by_contra hne
    exact hne (hz₂.row_injective i ((hother j₁ hne).symm.trans hj₁))
  exact hj_eq ▸ hj₁

private lemma eq_of_agree_except_one_col {z₁ z₂ : SudokuGrid}
    (hz₁ : IsCompletedGrid z₁) (hz₂ : IsCompletedGrid z₂) (i₀ j : Fin 9)
    (hother : ∀ i : Fin 9, i ≠ i₀ → z₁ i j = z₂ i j) : z₁ i₀ j = z₂ i₀ j := by
  obtain ⟨i₁, hi₁⟩ := (hz₁.col_bijective j).2 (z₂ i₀ j)
  have hi_eq : i₁ = i₀ := by
    by_contra hne
    exact hne (hz₂.col_injective j ((hother i₁ hne).symm.trans hi₁))
  dsimp only at hi₁
  exact hi_eq ▸ hi₁

private lemma mem_pair_of_agree_except_two_row {z₁ z₂ : SudokuGrid}
    (hz₁ : IsCompletedGrid z₁) (hz₂ : IsCompletedGrid z₂) (i j₁ j₂ : Fin 9)
    (hother : ∀ j : Fin 9, j ≠ j₁ → j ≠ j₂ → z₁ i j = z₂ i j) :
    z₁ i j₁ = z₂ i j₁ ∨ z₁ i j₁ = z₂ i j₂ := by
  obtain ⟨j', hj'⟩ := (hz₂.row_bijective i).2 (z₁ i j₁)
  by_cases h1 : j' = j₁
  · exact Or.inl (h1 ▸ hj'.symm)
  · by_cases h2 : j' = j₂
    · exact Or.inr (h2 ▸ hj'.symm)
    · exact absurd (hz₁.row_injective i (hj'.symm.trans (hother j' h1 h2).symm)) (Ne.symm h1)

private lemma mem_pair_of_agree_except_two_col {z₁ z₂ : SudokuGrid}
    (hz₁ : IsCompletedGrid z₁) (hz₂ : IsCompletedGrid z₂) (i₁ i₂ j : Fin 9)
    (hother : ∀ i : Fin 9, i ≠ i₁ → i ≠ i₂ → z₁ i j = z₂ i j) :
    z₁ i₁ j = z₂ i₁ j ∨ z₁ i₁ j = z₂ i₂ j := by
  obtain ⟨i', hi'⟩ := (hz₂.col_bijective j).2 (z₁ i₁ j)
  by_cases h1 : i' = i₁
  · exact Or.inl (h1 ▸ hi'.symm)
  · by_cases h2 : i' = i₂
    · exact Or.inr (h2 ▸ hi'.symm)
    · exact absurd (hz₁.col_injective j (hi'.symm.trans (hother i' h1 h2).symm)) (Ne.symm h1)

private lemma hasUniqueCompletion_nonMinimalPuzzle :
    HasUniqueCompletion nonMinimalPuzzle canonicalGrid := by
  have hcomp_can : IsCompletion nonMinimalPuzzle canonicalGrid :=
    (isCompletion_deleteClues_iff (isCompletion_puzzleOfGrid_self isCompletedGrid_canonicalGrid)
      nonMinimalBlankSet).mpr
      ⟨isCompletedGrid_canonicalGrid, by intro x hx; simp [cellDiffSet_eq_empty_iff.mpr rfl] at hx⟩
  refine ⟨hcomp_can, fun z hz ↦ ?_⟩
  have hdiff : ∀ i j : Fin 9, (i, j) ∉ nonMinimalBlankSet → z i j = canonicalGrid i j := by
    intro i j hij
    exact hz.2 i j (canonicalGrid i j) (by simp [nonMinimalPuzzle, deleteClues_apply, hij])
  have h10 : z 1 0 = canonicalGrid 1 0 := by
    refine eq_of_agree_except_one_col hz.1 isCompletedGrid_canonicalGrid 1 0 fun i hi ↦ ?_
    apply hdiff i 0
    simp only [nonMinimalBlankSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  have h06_row : z 0 6 = canonicalGrid 0 6 ∨ z 0 6 = canonicalGrid 0 3 := by
    refine mem_pair_of_agree_except_two_row hz.1 isCompletedGrid_canonicalGrid 0 6 3
      fun j hj6 hj3 ↦ ?_
    apply hdiff 0 j
    simp only [nonMinimalBlankSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  have h06_col : z 0 6 = canonicalGrid 0 6 ∨ z 0 6 = canonicalGrid 1 6 := by
    refine mem_pair_of_agree_except_two_col hz.1 isCompletedGrid_canonicalGrid 0 1 6
      fun i hi0 hi1 ↦ ?_
    apply hdiff i 6
    simp only [nonMinimalBlankSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  have h06 : z 0 6 = canonicalGrid 0 6 := by
    rw [canonicalGrid_0_6, canonicalGrid_0_3] at h06_row
    rw [canonicalGrid_0_6, canonicalGrid_1_6] at h06_col
    rcases h06_row with h1 | h1 <;> rcases h06_col with h2 | h2
    · exact h1.trans canonicalGrid_0_6.symm
    · exact h1.trans canonicalGrid_0_6.symm
    · exact h2.trans canonicalGrid_0_6.symm
    · rw [h1] at h2; cases h2
  have h03 : z 0 3 = canonicalGrid 0 3 := by
    refine eq_of_agree_except_one_row hz.1 isCompletedGrid_canonicalGrid 0 3 fun j hj ↦ ?_
    by_cases hj6 : j = 6
    · exact hj6 ▸ h06
    · apply hdiff 0 j
      simp only [nonMinimalBlankSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      omega
  have h13 : z 1 3 = canonicalGrid 1 3 := by
    refine eq_of_agree_except_one_col hz.1 isCompletedGrid_canonicalGrid 1 3 fun i hi ↦ ?_
    by_cases hi0 : i = 0
    · exact hi0 ▸ h03
    · apply hdiff i 3
      simp only [nonMinimalBlankSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      omega
  have h16 : z 1 6 = canonicalGrid 1 6 := by
    refine eq_of_agree_except_one_col hz.1 isCompletedGrid_canonicalGrid 1 6 fun i hi ↦ ?_
    by_cases hi0 : i = 0
    · exact hi0 ▸ h06
    · apply hdiff i 6
      simp only [nonMinimalBlankSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
      omega
  ext i j
  by_cases hij : (i, j) ∈ nonMinimalBlankSet
  · simp only [nonMinimalBlankSet, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hij
    rcases hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact congrArg Fin.val h03
    · exact congrArg Fin.val h06
    · exact congrArg Fin.val h10
    · exact congrArg Fin.val h13
    · exact congrArg Fin.val h16
  · exact congrArg Fin.val (hdiff i j hij)

/-- Concrete counterexample showing that deletion margin `1` does not imply minimality:
a uniquely completable puzzle obtained by deleting five cells of a six-cell unavoidable set
from `canonicalGrid` has `deletionMargin = 1`, yet deleting `(8, 8)` still leaves a unique
completion. -/
theorem exists_unique_deletionMargin_one_not_minimal :
    ∃ P : SudokuPuzzle,
      HasUniqueCompletion P canonicalGrid ∧
      deletionMargin P canonicalGrid = 1 ∧
      ¬ IsMinimalPuzzle P canonicalGrid := by
  refine ⟨nonMinimalPuzzle, hasUniqueCompletion_nonMinimalPuzzle, ?_, ?_⟩
  · refine le_antisymm ?_ (one_le_deletionMargin hasUniqueCompletion_nonMinimalPuzzle)
    have hc_mem : (0, 0) ∈ cluePositions nonMinimalPuzzle := by
      simp [nonMinimalPuzzle, nonMinimalBlankSet, mem_cluePositions_iff, deleteClues_apply]
    have hcomp_alt : IsCompletion (deleteClues nonMinimalPuzzle {(0, 0)}) nonMinimalAltGrid := by
      refine ⟨isCompletedGrid_nonMinimalAltGrid, fun i j d hdel ↦ ?_⟩
      simp only [deleteClues_apply, nonMinimalPuzzle, puzzleOfGrid_apply] at hdel
      by_cases h00 : (i, j) ∈ ({(0, 0)} : Finset Cell)
      · simp [h00] at hdel
      · simp only [h00, ↓reduceIte] at hdel
        by_cases hblank : (i, j) ∈ nonMinimalBlankSet
        · simp [hblank] at hdel
        · simp only [hblank, ↓reduceIte, Option.some.injEq] at hdel
          have hnot : (i, j) ≠ (0, 0) ∧ (i, j) ∉ nonMinimalBlankSet :=
            ⟨by simpa using h00, hblank⟩
          have hagree : nonMinimalAltGrid i j = canonicalGrid i j := by
            simp only [nonMinimalAltGrid, Matrix.of_apply]
            split_ifs with hj
            · have hi0 : i ≠ 0 := by
                intro hi0'
                subst hi0'
                simp only [nonMinimalBlankSet, Finset.mem_insert, Finset.mem_singleton,
                  Prod.mk.injEq, true_and, Fin.ext_iff] at hnot
                fin_cases j <;> simp_all
              have hi1 : i ≠ 1 := by
                intro hi1'
                subst hi1'
                simp only [nonMinimalBlankSet, Finset.mem_insert, Finset.mem_singleton,
                  Prod.mk.injEq, Fin.ext_iff] at hnot
                fin_cases j <;> simp_all
              rw [Equiv.swap_apply_of_ne_of_ne hi0 hi1]
            · rfl
          exact hagree.trans hdel
    have hne : nonMinimalAltGrid ≠ canonicalGrid := by
      intro heq
      have h00 := congrArg (fun M : SudokuGrid ↦ M 0 0) heq
      have halt : nonMinimalAltGrid 0 0 = canonicalGrid 1 0 := by
        simp [nonMinimalAltGrid, Equiv.swap_apply_left]
      rw [halt, canonicalGrid_1_0, canonicalGrid_0_0] at h00
      cases h00
    exact (prop_deletion_margin nonMinimalPuzzle canonicalGrid
      hasUniqueCompletion_nonMinimalPuzzle).2 {(0, 0)}
      (Finset.singleton_subset_iff.mpr hc_mem) ⟨nonMinimalAltGrid, hcomp_alt, hne⟩
  · intro hmin
    have h88_mem : (8, 8) ∈ cluePositions nonMinimalPuzzle := by
      simp [nonMinimalPuzzle, nonMinimalBlankSet, mem_cluePositions_iff, deleteClues_apply]
    apply hmin.2 (8, 8) h88_mem
    have hcomp_can : IsCompletion (deleteClues nonMinimalPuzzle {(8, 8)}) canonicalGrid :=
      (isCompletion_deleteClues_iff hasUniqueCompletion_nonMinimalPuzzle.1 {(8, 8)}).mpr
        ⟨isCompletedGrid_canonicalGrid, by
          intro x hx; simp [cellDiffSet_eq_empty_iff.mpr rfl] at hx⟩
    refine ⟨hcomp_can, fun z hz ↦ ?_⟩
    have h88_eq : z 8 8 = canonicalGrid 8 8 := by
      refine eq_of_agree_except_one_row hz.1 isCompletedGrid_canonicalGrid 8 8 fun j hj ↦ ?_
      have hnot_blank : (8, j) ∉ nonMinimalBlankSet := by
        simp [nonMinimalBlankSet]
      exact hz.2 8 j (canonicalGrid 8 j)
        (by simp [nonMinimalPuzzle, deleteClues_apply, hj, hnot_blank])
    have hz_P : IsCompletion nonMinimalPuzzle z := by
      refine ⟨hz.1, fun i j d hp ↦ ?_⟩
      by_cases h88 : (i, j) = (8, 8)
      · rcases Prod.mk.inj h88 with ⟨rfl, rfl⟩
        have hcan : canonicalGrid 8 8 = d := hasUniqueCompletion_nonMinimalPuzzle.1.2 8 8 d hp
        exact h88_eq.trans hcan
      · exact hz.2 i j d (by simp [deleteClues_apply, h88, hp])
    exact hasUniqueCompletion_nonMinimalPuzzle.2 z hz_P

/-! #### Clue addition and Sudoku symmetry invariance (`cor:rho` and line 816) -/

/-- Adding a correct clue preserves unique completion. -/
theorem HasUniqueCompletion.addClue {P : SudokuPuzzle} {zbar : SudokuGrid}
    (huniq : HasUniqueCompletion P zbar) (v : Cell) :
    HasUniqueCompletion (addClue P v (zbar v.1 v.2)) zbar := by
  refine ⟨⟨huniq.1.1, fun i j d hadd ↦ ?_⟩, fun z hz ↦ huniq.2 z ⟨hz.1, fun i j d hp ↦ ?_⟩⟩
  · rw [addClue_apply] at hadd
    split_ifs at hadd with hij
    · cases hij
      simp only [Option.some.injEq] at hadd
      exact hadd
    · exact huniq.1.2 i j d hadd
  · by_cases hij : (i, j) = v
    · have hi : i = v.1 := (Prod.mk.inj hij).1
      have hj : j = v.2 := (Prod.mk.inj hij).2
      subst hi hj
      have hzbar_eq : zbar v.1 v.2 = d := huniq.1.2 v.1 v.2 d hp
      have hz_eq := hz.2 v.1 v.2 (zbar v.1 v.2) (by simp [addClue_apply])
      exact hz_eq.trans hzbar_eq
    · exact hz.2 i j d (by simp [addClue_apply, hij, hp])

lemma cluePositions_addClue (P : SudokuPuzzle) (v : Cell) (d : Digit) :
    cluePositions (addClue P v d) = insert v (cluePositions P) := by
  ext c
  simp only [mem_cluePositions_iff, addClue_apply, Finset.mem_insert]
  by_cases h : c = v
  · subst h
    simp
  · simp [h]

lemma deletionMargin_addClue_bounds (P : SudokuPuzzle) (zbar : SudokuGrid)
    (v : Cell) (d : Digit) :
    deletionMargin P zbar ≤ deletionMargin (addClue P v d) zbar ∧
    deletionMargin (addClue P v d) zbar ≤ deletionMargin P zbar + 1 := by
  constructor
  · obtain ⟨z, hz, hne, hcard⟩ := exists_attaining_deletionMargin (addClue P v d) zbar
    rw [← hcard]
    refine (deletionMargin_le hz hne).trans (Finset.card_le_card ?_)
    rw [cluePositions_addClue]
    exact Finset.inter_subset_inter_right (Finset.subset_insert v (cluePositions P))
  · obtain ⟨z, hz, hne, hcard⟩ := exists_attaining_deletionMargin P zbar
    have hle := deletionMargin_le (P := addClue P v d) hz hne
    have hsub : cluePositions (addClue P v d) ∩ cellDiffSet z zbar ⊆
        insert v (cluePositions P ∩ cellDiffSet z zbar) := by
      rw [cluePositions_addClue]
      intro c hc
      simp only [Finset.mem_inter, Finset.mem_insert] at hc ⊢
      rcases hc with ⟨rfl | hcP, hcdiff⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨hcP, hcdiff⟩
    have hcard_le : (cluePositions (addClue P v d) ∩ cellDiffSet z zbar).card ≤
        (cluePositions P ∩ cellDiffSet z zbar).card + 1 :=
      (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    omega

lemma SudokuSymmetry.cluePositions_actPuzzle (g : SudokuSymmetry) (P : SudokuPuzzle) :
    cluePositions (g.actPuzzle P) = (cluePositions P).image g.cellPerm := by
  ext c
  simp only [mem_cluePositions_iff, SudokuSymmetry.actPuzzle_apply, Option.isSome_map,
    Finset.mem_image]
  constructor
  · intro h
    exact ⟨g.cellPerm.symm c, h, Equiv.apply_symm_apply _ _⟩
  · rintro ⟨c', hc', rfl⟩
    simp only [Prod.mk.eta, Equiv.symm_apply_apply]
    exact hc'

lemma SudokuSymmetry.cellDiffSet_actGrid (g : SudokuSymmetry) (z zbar : SudokuGrid) :
    cellDiffSet (g.actGrid z) (g.actGrid zbar) = (cellDiffSet z zbar).image g.cellPerm := by
  ext c
  simp only [mem_cellDiffSet_iff, SudokuSymmetry.actGrid_apply, Finset.mem_image]
  constructor
  · intro h
    refine ⟨g.cellPerm.symm c, fun heq ↦ h (congrArg g.digitPerm heq), ?_⟩
    exact Equiv.apply_symm_apply _ _
  · rintro ⟨c', hc', rfl⟩ heq
    simp only [Prod.mk.eta, Equiv.symm_apply_apply] at heq
    exact hc' (g.digitPerm.injective heq)

lemma SudokuSymmetry.deletionMargin_actPuzzle_actGrid (g : SudokuSymmetry)
    (P : SudokuPuzzle) (zbar : SudokuGrid) :
    deletionMargin (g.actPuzzle P) (g.actGrid zbar) = deletionMargin P zbar := by
  have hcard_eq : ∀ z : SudokuGrid,
      (cluePositions (g.actPuzzle P) ∩ cellDiffSet (g.actGrid z) (g.actGrid zbar)).card =
        (cluePositions P ∩ cellDiffSet z zbar).card := by
    intro z
    rw [g.cluePositions_actPuzzle, g.cellDiffSet_actGrid,
      ← Finset.image_inter _ _ g.cellPerm.injective,
      Finset.card_image_of_injective _ g.cellPerm.injective]
  refine le_antisymm ?_ ?_
  · obtain ⟨z, hz, hne, hcard⟩ := exists_attaining_deletionMargin P zbar
    have hz' : IsCompletedGrid (g.actGrid z) := (g.isCompletedGrid_actGrid_iff z).mpr hz
    have hne' : g.actGrid z ≠ g.actGrid zbar := g.actGrid_injective.ne hne
    have hle := deletionMargin_le (P := g.actPuzzle P) hz' hne'
    rwa [hcard_eq, hcard] at hle
  · obtain ⟨z', hz', hne', hcard⟩ :=
      exists_attaining_deletionMargin (g.actPuzzle P) (g.actGrid zbar)
    let z : SudokuGrid := g.actGridEquiv.symm z'
    have hzact : g.actGrid z = z' := g.actGridEquiv.apply_symm_apply z'
    have hz : IsCompletedGrid z := by
      rw [← g.isCompletedGrid_actGrid_iff, hzact]
      exact hz'
    have hne : z ≠ zbar := by
      intro heq
      apply hne'
      rw [← hzact, heq]
    have hle := deletionMargin_le (P := P) hz hne
    rwa [← hcard_eq z, hzact, hcard] at hle

lemma SudokuSymmetry.hasUniqueCompletion_actPuzzle_actGrid_iff (g : SudokuSymmetry)
    (P : SudokuPuzzle) (zbar : SudokuGrid) :
    HasUniqueCompletion (g.actPuzzle P) (g.actGrid zbar) ↔ HasUniqueCompletion P zbar := by
  simp only [hasUniqueCompletion_iff, g.isCompletion_actPuzzle_actGrid_iff]
  refine and_congr Iff.rfl ⟨fun h z hz ↦ ?_, fun h z' hz' ↦ ?_⟩
  · exact g.actGrid_injective (h (g.actGrid z) ((g.isCompletion_actPuzzle_actGrid_iff P z).mpr hz))
  · let z := g.actGridEquiv.symm z'
    have hzact : g.actGrid z = z' := g.actGridEquiv.apply_symm_apply z'
    rw [← hzact] at hz' ⊢
    exact congrArg g.actGrid (h z ((g.isCompletion_actPuzzle_actGrid_iff P z).mp hz'))

/-- Clue-addition bounds and Sudoku-symmetry invariance for the minimum clue-deletion margin. -/
theorem cor_rho (P : SudokuPuzzle) (zbar : SudokuGrid) (v : Cell) :
    (deletionMargin P zbar ≤ deletionMargin (addClue P v (zbar v.1 v.2)) zbar ∧
      deletionMargin (addClue P v (zbar v.1 v.2)) zbar ≤ deletionMargin P zbar + 1) ∧
    (∀ g : SudokuSymmetry,
      deletionMargin (g.actPuzzle P) (g.actGrid zbar) = deletionMargin P zbar ∧
      (HasUniqueCompletion (g.actPuzzle P) (g.actGrid zbar) ↔ HasUniqueCompletion P zbar)) :=
  ⟨deletionMargin_addClue_bounds P zbar v (zbar v.1 v.2),
   fun g ↦ ⟨g.deletionMargin_actPuzzle_actGrid P zbar,
     g.hasUniqueCompletion_actPuzzle_actGrid_iff P zbar⟩⟩

/-! ### Appendix A.3: Threshold equivalences, strict-increase criterion, and L1 distance -/

/-- A puzzle has deletion margin at least `r` iff every minimal unavoidable set of `zbar` meets
`𝒞(P)` in at least `r` cells. -/
theorem deletionMargin_ge_iff_minimalUnavoidable (P : SudokuPuzzle) (zbar : SudokuGrid)
    (r : ℕ) :
    r ≤ deletionMargin P zbar ↔
      ∀ U : Finset Cell, IsMinimalUnavoidableSet zbar U →
        r ≤ (cluePositions P ∩ U).card := by
  obtain ⟨hmin_le, U0, hU0min, hU0eq⟩ := prop_margin P zbar
  refine ⟨fun hr U hU ↦ hr.trans (hmin_le U hU), fun hall ↦ ?_⟩
  rw [← hU0eq]
  exact hall U0 hU0min

/-- For `1 ≤ r` and a uniquely completable puzzle `P`, `r ≤ deletionMargin P zbar` iff deleting
any subset of at most `r - 1` clues preserves unique completion. -/
theorem deletionMargin_ge_iff_deleteClues_unique (P : SudokuPuzzle) (zbar : SudokuGrid)
    (huniq : HasUniqueCompletion P zbar) {r : ℕ} (hr : 1 ≤ r) :
    r ≤ deletionMargin P zbar ↔
      ∀ R ⊆ cluePositions P, R.card ≤ r - 1 → HasUniqueCompletion (deleteClues P R) zbar := by
  constructor
  · intro hle R _ hR
    refine ⟨(isCompletion_deleteClues_iff huniq.1 R).mpr ⟨huniq.1.1, by
        intro x hx; simp [cellDiffSet_eq_empty_iff.mpr rfl] at hx⟩, fun z hz ↦ ?_⟩
    by_contra hne
    obtain ⟨hzgrid, hsub⟩ := (isCompletion_deleteClues_iff huniq.1 R).mp hz
    have hmargin_le := (deletionMargin_le hzgrid hne).trans (Finset.card_le_card hsub)
    have hRlt : R.card < r := Nat.lt_of_le_pred hr hR
    omega
  · intro hall
    rw [le_deletionMargin_iff]
    intro z hz hne
    by_contra hlt
    push Not at hlt
    have hle_pred : (cluePositions P ∩ cellDiffSet z zbar).card ≤ r - 1 :=
      Nat.le_pred_of_lt hlt
    have huniq_del :=
      hall (cluePositions P ∩ cellDiffSet z zbar) Finset.inter_subset_left hle_pred
    have hz_comp :=
      (isCompletion_deleteClues_iff huniq.1 (cluePositions P ∩ cellDiffSet z zbar)).mpr
        ⟨hz, Finset.Subset.rfl⟩
    exact hne (huniq_del.2 z hz_comp)

/-- Adding a correct clue at a previously blank cell `v` increases `deletionMargin` by `1` iff
`v` belongs to `cellDiffSet z zbar` for every optimal competing grid `z`. -/
theorem deletionMargin_addClue_eq_add_one_iff (P : SudokuPuzzle) (zbar : SudokuGrid)
    {v : Cell} (hv : v ∉ cluePositions P) :
    deletionMargin (addClue P v (zbar v.1 v.2)) zbar = deletionMargin P zbar + 1 ↔
      ∀ z : SudokuGrid, IsCompletedGrid z → z ≠ zbar →
        (cluePositions P ∩ cellDiffSet z zbar).card = deletionMargin P zbar →
        v ∈ cellDiffSet z zbar := by
  let P' := addClue P v (zbar v.1 v.2)
  have hcard_in : ∀ z : SudokuGrid, v ∈ cellDiffSet z zbar →
      (cluePositions P' ∩ cellDiffSet z zbar).card =
        (cluePositions P ∩ cellDiffSet z zbar).card + 1 := by
    intro z hvdiff
    have hinter : cluePositions P' ∩ cellDiffSet z zbar =
        insert v (cluePositions P ∩ cellDiffSet z zbar) := by
      simp only [P', cluePositions_addClue]
      ext c
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hcP, hcdiff⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨hcP, hcdiff⟩
      · rintro (rfl | ⟨hcP, hcdiff⟩)
        · exact ⟨Or.inl rfl, hvdiff⟩
        · exact ⟨Or.inr hcP, hcdiff⟩
    have hvnot : v ∉ cluePositions P ∩ cellDiffSet z zbar := fun h ↦ hv (Finset.mem_inter.mp h).1
    rw [hinter, Finset.card_insert_of_notMem hvnot]
  have hcard_out : ∀ z : SudokuGrid, v ∉ cellDiffSet z zbar →
      (cluePositions P' ∩ cellDiffSet z zbar).card =
        (cluePositions P ∩ cellDiffSet z zbar).card := by
    intro z hvnot
    have hinter : cluePositions P' ∩ cellDiffSet z zbar =
        cluePositions P ∩ cellDiffSet z zbar := by
      simp only [P', cluePositions_addClue]
      ext c
      simp only [Finset.mem_inter, Finset.mem_insert]
      constructor
      · rintro ⟨rfl | hcP, hcdiff⟩
        · exact absurd hcdiff hvnot
        · exact ⟨hcP, hcdiff⟩
      · rintro ⟨hcP, hcdiff⟩
        exact ⟨Or.inr hcP, hcdiff⟩
    rw [hinter]
  constructor
  · intro heq z hz hne hopt
    by_contra hvnot
    have hle := deletionMargin_le (P := P') hz hne
    rw [hcard_out z hvnot, hopt, heq] at hle
    omega
  · intro hall
    have hbounds := deletionMargin_addClue_bounds P zbar v (zbar v.1 v.2)
    refine le_antisymm hbounds.2 ?_
    obtain ⟨z, hz, hne, hcard⟩ := exists_attaining_deletionMargin P' zbar
    rw [← hcard]
    have hle := deletionMargin_le (P := P) hz hne
    rcases Nat.lt_or_eq_of_le hle with hlt | heq
    · have hsub : cluePositions P ∩ cellDiffSet z zbar ⊆ cluePositions P' ∩ cellDiffSet z zbar :=
        Finset.inter_subset_inter_right (by
          rw [show cluePositions P' = insert v (cluePositions P) from cluePositions_addClue _ _ _]
          exact Finset.subset_insert v (cluePositions P))
      have hcard_le := Finset.card_le_card hsub
      omega
    · have hvmem := hall z hz hne heq.symm
      rw [hcard_in z hvmem, ← heq]

/-- `L₁` distance `∑_{i, j} |z₁_{ij} - z₂_{ij}|` between digit labels of two Sudoku grids. -/
def l1DigitDistance (z₁ z₂ : SudokuGrid) : ℕ :=
  ∑ c : Cell, Int.natAbs (((z₁ c.1 c.2).val : ℤ) - ((z₂ c.1 c.2).val : ℤ))

lemma l1DigitDistance_def (z₁ z₂ : SudokuGrid) :
    l1DigitDistance z₁ z₂ =
      ∑ c : Cell, Int.natAbs (((z₁ c.1 c.2).val : ℤ) - ((z₂ c.1 c.2).val : ℤ)) := rfl

/-- Grid Hamming distance `H(z₁, z₂) = |{(i, j) : z₁_{ij} ≠ z₂_{ij}}|` (cell disagreements). -/
def hammingGridDistance (z₁ z₂ : SudokuGrid) : ℕ :=
  (cellDiffSet z₁ z₂).card

lemma hammingGridDistance_def (z₁ z₂ : SudokuGrid) :
    hammingGridDistance z₁ z₂ = (cellDiffSet z₁ z₂).card := rfl

lemma hammingGridDistance_relabel_invariant (σ : Equiv.Perm Digit) (z₁ z₂ : SudokuGrid) :
    hammingGridDistance (Matrix.sudokuSymbolRelabel σ z₁) (Matrix.sudokuSymbolRelabel σ z₂) =
      hammingGridDistance z₁ z₂ := by
  simp only [hammingGridDistance_def]
  congr 1
  ext c
  simp only [mem_cellDiffSet_iff, Matrix.sudokuSymbolRelabel_apply]
  exact σ.injective.ne_iff

/-- Explicit witness showing that `l1DigitDistance` is not invariant under symbol relabeling:
swapping digits `0` and `1` produces distance `1` per differing cell, whereas relabeling `1`
to `8` produces distance `8` per differing cell. -/
theorem l1DigitDistance_not_relabel_invariant :
    ∃ z₁ z₂ : SudokuGrid, ∃ σ : Equiv.Perm Digit,
      IsCompletedGrid z₁ ∧ IsCompletedGrid z₂ ∧
      l1DigitDistance (Matrix.sudokuSymbolRelabel σ z₁) (Matrix.sudokuSymbolRelabel σ z₂) ≠
        l1DigitDistance z₁ z₂ := by
  let z₁ := canonicalGrid
  let z₂ := Matrix.sudokuSymbolRelabel (Equiv.swap (0 : Digit) 1) canonicalGrid
  let σ : Equiv.Perm Digit := Equiv.swap (1 : Digit) 8
  refine ⟨z₁, z₂, σ, isCompletedGrid_canonicalGrid, ?_, ?_⟩
  · exact (Matrix.isSudokuMatrixFinSq_sudokuSymbolRelabel_iff _).mpr isCompletedGrid_canonicalGrid
  · refine ne_of_gt ?_
    simp only [l1DigitDistance_def]
    refine Finset.sum_lt_sum (fun c _ ↦ ?_) ⟨(0, 0), Finset.mem_univ _, ?_⟩
    · simp only [z₂, Matrix.sudokuSymbolRelabel_apply]
      have hs0 : σ 0 = 0 := by decide
      have hs1 : σ 1 = 8 := by decide
      by_cases h0 : z₁ c.1 c.2 = 0
      · have hsw : Equiv.swap (0 : Digit) 1 (z₁ c.1 c.2) = 1 := by rw [h0, Equiv.swap_apply_left]
        rw [h0, hsw, hs0, hs1]
        decide
      · by_cases h1 : z₁ c.1 c.2 = 1
        · have hsw : Equiv.swap (0 : Digit) 1 (z₁ c.1 c.2) = 0 := by
            rw [h1, Equiv.swap_apply_right]
          rw [h1, hsw, hs0, hs1]
          decide
        · have hsw : Equiv.swap (0 : Digit) 1 (z₁ c.1 c.2) = z₁ c.1 c.2 :=
            Equiv.swap_apply_of_ne_of_ne h0 h1
          rw [hsw]
          simp
    · have h0 : z₁ 0 0 = 0 := canonicalGrid_0_0
      have hsw : Equiv.swap (0 : Digit) 1 (z₁ 0 0) = 1 := by rw [h0, Equiv.swap_apply_left]
      have hs0 : σ 0 = 0 := by decide
      have hs1 : σ 1 = 8 := by decide
      simp only [z₂, Matrix.sudokuSymbolRelabel_apply]
      rw [h0, hsw, hs0, hs1]
      decide

end Papers.arxiv_2610_37411
