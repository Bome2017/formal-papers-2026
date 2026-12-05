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
public import Papers.arxiv_2610_37411.ClueFeatures
public import Papers.arxiv_2610_37411.SinglesPropagation
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Candidate and Singles Summaries and the Residual Peer Graph

Formalization of the candidate-set summary features, initial forced-cell count, solved blank
proportion under deterministic singles propagation, the residual peer graph on cells remaining
unresolved after synchronous singles closure, its six graph summary statistics, and concrete
non-vacuity witnesses separating hidden from naked singles and inhabiting a nonempty residual
graph.

## Main declarations

- Candidate and singles summaries: `directCandidateMean`, `directCandidateMean_nonneg`,
  `directCandidateMean_le_nine`, `directCandidateMax`, `directCandidateMax_le_nine`,
  `directCandidateSizeCounts`, `sum_directCandidateSizeCounts`, `normalizedLogAmbiguity`,
  `normalizedLogAmbiguity_nonneg_of_isCompletion`, `normalizedLogAmbiguity_le_log_nine`,
  `initialForcedCount`, `initialForcedCount_eq_zero_of_no_initial_single`,
  `initialForcedCount_le_blank_count`, `initialForcedCount_le_newlyFilledCount_of_solvable`,
  `solvedProportion`, `solvedProportion_mem_Icc`,
  `solvedProportion_eq_zero_of_no_initial_single`.
- Residual graph and six graph summaries: `residualGraph`, `residualVertexCount`,
  `residualVertexCount_eq_unresolvedCount`, `residualEdgeCount`, `residualMeanDegree`,
  `residualMaxDegree`, `residualComponentCount`, `residualLargestComponent`,
  `residualMeanDegree_eq_two_mul_edges_div`, `residualComponentCount_le_vertexCount`,
  `residualLargestComponent_le_vertexCount`, `residualGraph_summaries_zero_of_empty`.
- Non-vacuity witnesses: `exists_hiddenSingle_not_nakedSingle`, `exists_nonempty_residualGraph`.

## Source correspondence

- Section 5 (`sec:features`), Section 7.7 (`U = 81 - C`), and Appendix B.4 (`app:features`) of
  `paper.tex` (`arXiv:2610.37411`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_37411

/-! ### 1. Candidate and singles summary features -/

/-- Mean direct-elimination candidate count over initially empty cells (`0` if full). -/
noncomputable def directCandidateMean (P : SudokuPuzzle) : ℝ :=
  if (emptyCells P).card = 0 then 0 else (candidateMass P : ℝ) / ((emptyCells P).card : ℝ)

lemma directCandidateMean_def (P : SudokuPuzzle) :
    directCandidateMean P = if (emptyCells P).card = 0 then 0
      else (candidateMass P : ℝ) / ((emptyCells P).card : ℝ) := rfl

/-- `directCandidateMean P` is always nonnegative. -/
theorem directCandidateMean_nonneg (P : SudokuPuzzle) : 0 ≤ directCandidateMean P := by
  rw [directCandidateMean_def]
  split_ifs
  · exact le_rfl
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- `directCandidateMean P` is at most `9`. -/
theorem directCandidateMean_le_nine (P : SudokuPuzzle) : directCandidateMean P ≤ 9 := by
  rw [directCandidateMean_def]
  split_ifs with h0
  · norm_num
  · have hpos : (0 : ℝ) < ((emptyCells P).card : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
    have hmass : candidateMass P ≤ 9 * (emptyCells P).card := by
      rw [card_emptyCells_eq]
      exact candidateMass_le P
    rw [div_le_iff₀ hpos]
    exact_mod_cast hmass

/-- Maximum direct-elimination candidate count over initially empty cells (`0` if empty). -/
def directCandidateMax (P : SudokuPuzzle) : ℕ :=
  (emptyCells P).sup fun c ↦ (directCandidates P c).card

lemma directCandidateMax_def (P : SudokuPuzzle) :
    directCandidateMax P = (emptyCells P).sup fun c ↦ (directCandidates P c).card := rfl

lemma directCandidateMax_eq_sup' (P : SudokuPuzzle) (h : (emptyCells P).Nonempty) :
    directCandidateMax P = (emptyCells P).sup' h (fun c ↦ (directCandidates P c).card) :=
  (Finset.sup'_eq_sup h _).symm

/-- `directCandidateMax P` is at most `9`. -/
theorem directCandidateMax_le_nine (P : SudokuPuzzle) : directCandidateMax P ≤ 9 :=
  Finset.sup_le fun c _ ↦ card_directCandidates_le_nine P c

lemma le_directCandidateMax_of_mem {P : SudokuPuzzle} {c : Cell} (hc : c ∈ emptyCells P) :
    (directCandidates P c).card ≤ directCandidateMax P :=
  Finset.le_sup (f := fun u ↦ (directCandidates P u).card) hc

lemma directCandidateMax_eq_zero_of_empty {P : SudokuPuzzle} (hemp : emptyCells P = ∅) :
    directCandidateMax P = 0 := by
  rw [directCandidateMax_def, hemp, Finset.sup_empty]
  rfl

/-- Number of initially empty cells with exactly `k` direct-elimination candidates. -/
def directCandidateSizeCounts (P : SudokuPuzzle) (k : ℕ) : ℕ :=
  ((emptyCells P).filter fun c : Cell ↦ (directCandidates P c).card = k).card

lemma directCandidateSizeCounts_def (P : SudokuPuzzle) (k : ℕ) :
    directCandidateSizeCounts P k =
      ((emptyCells P).filter fun c : Cell ↦ (directCandidates P c).card = k).card := rfl

/-- Summing `directCandidateSizeCounts P k` over `0 ≤ k ≤ 9` recovers `(emptyCells P).card`. -/
theorem sum_directCandidateSizeCounts (P : SudokuPuzzle) :
    ∑ k : Fin 10, directCandidateSizeCounts P k.val = (emptyCells P).card := by
  have hdisj : (↑(Finset.univ : Finset (Fin 10)) : Set (Fin 10)).PairwiseDisjoint
      fun k ↦ (emptyCells P).filter fun c : Cell ↦ (directCandidates P c).card = k.val := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro c hc₁ hc₂
    simp only [Finset.mem_filter] at hc₁ hc₂
    exact hne (Fin.ext (hc₁.2.symm.trans hc₂.2))
  have hunion : (Finset.univ : Finset (Fin 10)).biUnion
      (fun k ↦ (emptyCells P).filter fun c : Cell ↦ (directCandidates P c).card = k.val) =
      emptyCells P := by
    ext c
    simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
    exact ⟨fun ⟨_, hc, _⟩ ↦ hc, fun hc ↦
      ⟨⟨(directCandidates P c).card, Nat.lt_succ_of_le (card_directCandidates_le_nine P c)⟩,
        hc, rfl⟩⟩
  simp only [directCandidateSizeCounts_def]
  rw [← Finset.card_biUnion hdisj, hunion]

/-- Normalized direct-elimination log-ambiguity `H_0 / (81 - C)`, guarded `0` when `C = 81`. -/
noncomputable def normalizedLogAmbiguity (P : SudokuPuzzle) : ℝ :=
  if clueCount P = 81 then 0 else logAmbiguity P / ((81 - clueCount P : ℕ) : ℝ)

lemma normalizedLogAmbiguity_def (P : SudokuPuzzle) :
    normalizedLogAmbiguity P = if clueCount P = 81 then 0
      else logAmbiguity P / ((81 - clueCount P : ℕ) : ℝ) := rfl

/-- On any solvable puzzle, `normalizedLogAmbiguity P` is nonnegative. -/
theorem normalizedLogAmbiguity_nonneg_of_isCompletion {P : SudokuPuzzle}
    (h : ∃ z, IsCompletion P z) : 0 ≤ normalizedLogAmbiguity P := by
  rw [normalizedLogAmbiguity_def]
  split_ifs
  · exact le_rfl
  · exact div_nonneg (logAmbiguity_nonneg_of_isCompletion h) (Nat.cast_nonneg _)

/-- `normalizedLogAmbiguity P` is bounded above by `Real.log 9`. -/
theorem normalizedLogAmbiguity_le_log_nine (P : SudokuPuzzle) :
    normalizedLogAmbiguity P ≤ Real.log 9 := by
  rw [normalizedLogAmbiguity_def]
  split_ifs with h81
  · exact Real.log_nonneg (by norm_num)
  · have hle := clueCount_le_81 P
    have hpos : (0 : ℝ) < ((81 - clueCount P : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < 81 - clueCount P)
    rw [div_le_iff₀ hpos, mul_comm]
    exact logAmbiguity_le P

/-- Number of distinct cells forced by at least one initial naked or hidden single. -/
def initialForcedCount (P : SudokuPuzzle) : ℕ :=
  (Finset.univ.filter fun c : Cell ↦ (cellSingleDigitsGen 3 P c).Nonempty).card

lemma initialForcedCount_def (P : SudokuPuzzle) :
    initialForcedCount P =
      (Finset.univ.filter fun c : Cell ↦ (cellSingleDigitsGen 3 P c).Nonempty).card := rfl

/-- When no initial naked or hidden single holds, `initialForcedCount P = 0`. -/
theorem initialForcedCount_eq_zero_of_no_initial_single (P : SudokuPuzzle)
    (hno : ∀ c : Cell, ∀ d : Digit, ¬ IsNakedSingle 3 P c d ∧ ¬ IsHiddenSingle 3 P c d) :
    initialForcedCount P = 0 := by
  rw [initialForcedCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro c _ ⟨d, hd⟩
  rw [mem_cellSingleDigitsGen_iff] at hd
  rcases hd with h | h
  · exact (hno c d).1 h
  · exact (hno c d).2 h

private lemma empty_of_mem_cellSingleDigitsGen {n : ℕ} {Q : SudokuPuzzleGen n} {c : CellGen n}
    {d : Fin (n ^ 2)} (hd : d ∈ cellSingleDigitsGen n Q c) : Q c.1 c.2 = none := by
  rw [mem_cellSingleDigitsGen_iff] at hd
  rcases hd with h | h | h | h
  · exact h.1
  · exact h.2.1
  · exact h.2.1
  · exact h.2.1

/-- Every initially forced cell is initially empty, so `initialForcedCount P ≤ 81 - clueCount P`. -/
theorem initialForcedCount_le_blank_count (P : SudokuPuzzle) :
    initialForcedCount P ≤ 81 - clueCount P := by
  rw [initialForcedCount_def, ← card_emptyCells_eq]
  refine Finset.card_le_card fun c hc ↦ ?_
  rw [Finset.mem_filter] at hc
  obtain ⟨_, hd⟩ := hc.2
  exact mem_emptyCells_iff.mpr (empty_of_mem_cellSingleDigitsGen hd)

private lemma candidatesGen_mono_of_clues_local {n : ℕ} {Q₁ Q₂ : SudokuPuzzleGen n}
    (hclue : ∀ i j d, Q₁ i j = some d → Q₂ i j = some d) (c : CellGen n) :
    candidatesGen n Q₂ c ⊆ candidatesGen n Q₁ c := fun _ hd ↦ by
  rw [mem_candidatesGen_iff] at hd ⊢
  exact fun c' hne hu h1 ↦ hd c' hne hu (hclue c'.1 c'.2 _ h1)

private lemma isSingle_preserved_of_completion_local {n : ℕ} {Q₁ Q₂ : SudokuPuzzleGen n}
    {z : SudokuGridGen n} (hz₂ : IsCompletionGen n Q₂ z)
    (hclue : ∀ i j d, Q₁ i j = some d → Q₂ i j = some d) {c : CellGen n}
    (hempty₂ : Q₂ c.1 c.2 = none)
    (hs₁ : IsNakedSingle n Q₁ c (z c.1 c.2) ∨ IsHiddenSingle n Q₁ c (z c.1 c.2)) :
    IsNakedSingle n Q₂ c (z c.1 c.2) ∨ IsHiddenSingle n Q₂ c (z c.1 c.2) := by
  have hmem₂ : z c.1 c.2 ∈ candidatesGen n Q₂ c := hz₂.mem_candidatesGen c
  rcases hs₁ with hnak | hhid
  · refine Or.inl ⟨hempty₂, ?_⟩
    ext d
    simp only [Finset.mem_singleton]
    refine ⟨fun hd ↦ ?_, fun hd ↦ hd ▸ hmem₂⟩
    have hd₁ := candidatesGen_mono_of_clues_local hclue c hd
    rwa [hnak.2, Finset.mem_singleton] at hd₁
  · have lift_unit : ∀ U : Finset (CellGen n), (∀ c' ∈ U, ShareUnitGen n c c') →
        IsHiddenSingleInUnit n Q₁ U c (z c.1 c.2) →
        IsHiddenSingleInUnit n Q₂ U c (z c.1 c.2) := fun U hshare hu ↦ by
      refine ⟨hu.1, hempty₂, hmem₂, fun c' hc' hsome ↦ ?_, fun c' hc' hne hempty' hd' ↦ ?_⟩
      · by_cases hcc' : c' = c
        · subst hcc'
          simp [hempty₂] at hsome
        · exact hz₂.1.ne_of_shareUnitGen (Ne.symm hcc') (hshare c' hc')
            (hz₂.2 c'.1 c'.2 _ hsome).symm
      · have hq1 : Q₁ c'.1 c'.2 = none := by
          cases h1 : Q₁ c'.1 c'.2 with
          | none => rfl
          | some d1 => exact absurd (hempty' ▸ hclue c'.1 c'.2 d1 h1) (by simp)
        exact hu.2.2.2.2 c' hc' hne hq1 (candidatesGen_mono_of_clues_local hclue c' hd')
    rcases hhid with hrow | hcol | hblk
    · exact Or.inr (Or.inl (lift_unit _
        (fun c' hc' ↦ Or.inl (mem_rowCellsGen_iff.mp hc').symm) hrow))
    · exact Or.inr (Or.inr (Or.inl (lift_unit _
        (fun c' hc' ↦ Or.inr (Or.inl (mem_colCellsGen_iff.mp hc').symm)) hcol)))
    · exact Or.inr (Or.inr (Or.inr (lift_unit _
        (fun c' hc' ↦ Or.inr (Or.inr (mem_blockCellsGen_iff.mp hc').symm)) hblk)))

/-- On any solvable puzzle, every initially forced cell is filled by synchronous singles closure,
so `initialForcedCount P ≤ newlyFilledCount P`. -/
theorem initialForcedCount_le_newlyFilledCount_of_solvable {P : SudokuPuzzle}
    (hsolv : ∃ z : SudokuGrid, IsCompletion P z) :
    initialForcedCount P ≤ newlyFilledCount P := by
  obtain ⟨z, hz⟩ := hsolv
  have hz3 : IsCompletionGen 3 P z := (isCompletionGen_three_iff P z).mpr hz
  rw [initialForcedCount_def, newlyFilledCount_def]
  refine Finset.card_le_card fun c hc ↦ ?_
  rw [Finset.mem_filter] at hc
  obtain ⟨_, hd⟩ := hc.2
  have hnot_clue : c ∉ cluePositions P := by
    rw [mem_cluePositions_iff, empty_of_mem_cellSingleDigitsGen hd]
    simp
  have hsingle : IsNakedSingle 3 P c (z c.1 c.2) ∨ IsHiddenSingle 3 P c (z c.1 c.2) := by
    rw [mem_cellSingleDigitsGen_iff] at hd
    rw [hz3.eq_of_single hd]
    exact hd
  have hsome : (singlesClosure P c.1 c.2).isSome := by
    by_contra hnot
    have hnone : singlesClosure P c.1 c.2 = none := by
      cases hcl : singlesClosure P c.1 c.2 with
      | none => rfl
      | some _ => simp [hcl] at hnot
    have hzcl : IsCompletionGen 3 (singlesClosure P) z := by
      rw [singlesClosure_def]
      exact hz3.singlesClosureGen
    have hpres := isSingle_preserved_of_completion_local hzcl
      (singlesClosure_preserves_clues P) hnone hsingle
    have hfix := singlesClosureGen_fixed hz3 c (z c.1 c.2)
    rw [← singlesClosure_def] at hfix
    rcases hpres with hnak | hhid
    · exact hfix.1 hnak
    · exact hfix.2 hhid
  exact Finset.mem_sdiff.mpr ⟨mem_cluePositions_iff.mpr hsome, hnot_clue⟩

/-- Proportion of original blank cells filled by synchronous singles closure (`0` if full). -/
noncomputable def solvedProportion (P : SudokuPuzzle) : ℝ :=
  if clueCount P = 81 then 0 else (newlyFilledCount P : ℝ) / ((81 - clueCount P : ℕ) : ℝ)

lemma solvedProportion_def (P : SudokuPuzzle) :
    solvedProportion P = if clueCount P = 81 then 0
      else (newlyFilledCount P : ℝ) / ((81 - clueCount P : ℕ) : ℝ) := rfl

/-- `solvedProportion P` always lies in `[0, 1]`. -/
theorem solvedProportion_mem_Icc (P : SudokuPuzzle) :
    0 ≤ solvedProportion P ∧ solvedProportion P ≤ 1 := by
  rw [solvedProportion_def]
  split_ifs with h81
  · exact ⟨le_rfl, zero_le_one⟩
  · have hle_cl := clueCount_le_81 P
    have hpos : (0 : ℝ) < ((81 - clueCount P : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 0 < 81 - clueCount P)
    have hsum := newlyFilledCount_add_unresolvedCount P
    have hle_new : (newlyFilledCount P : ℝ) ≤ ((81 - clueCount P : ℕ) : ℝ) := by
      exact_mod_cast (by omega : newlyFilledCount P ≤ 81 - clueCount P)
    exact ⟨div_nonneg (Nat.cast_nonneg _) hpos.le, (div_le_one hpos).mpr hle_new⟩

/-- When no initial single holds, `solvedProportion P = 0`. -/
theorem solvedProportion_eq_zero_of_no_initial_single (P : SudokuPuzzle)
    (hno : ∀ c : Cell, ∀ d : Digit, ¬ IsNakedSingle 3 P c d ∧ ¬ IsHiddenSingle 3 P c d) :
    solvedProportion P = 0 := by
  have hnew := (singlesClosure_eq_self_of_no_initial_single P hno).2.2.2
  rw [solvedProportion_def, hnew]
  split_ifs <;> simp

/-! ### 2. Residual graph and six graph summaries -/

/-- The residual graph on cells remaining unresolved after singles closure, joining distinct
unresolved cells sharing a row, column, or block. -/
def residualGraph (P : SudokuPuzzle) : SimpleGraph {c : Cell // c ∈ unresolvedCells P} where
  Adj u v := u ≠ v ∧ ShareUnit u.1 v.1
  symm := ⟨fun _ _ ⟨hne, hu⟩ ↦ ⟨hne.symm, hu.symm⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

lemma residualGraph_def (P : SudokuPuzzle) :
    residualGraph P = {
      Adj := fun u v ↦ u ≠ v ∧ ShareUnit u.1 v.1
      symm := ⟨fun _ _ ⟨hne, hu⟩ ↦ ⟨hne.symm, hu.symm⟩⟩
      loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩ } := rfl

@[simp, grind =]
lemma residualGraph_adj (P : SudokuPuzzle) (u v : {c : Cell // c ∈ unresolvedCells P}) :
    (residualGraph P).Adj u v ↔ u ≠ v ∧ ShareUnit u.1 v.1 := Iff.rfl

/-- Decidability of adjacency in `residualGraph P`. -/
instance decidableResidualGraphAdj (P : SudokuPuzzle) : DecidableRel (residualGraph P).Adj :=
  fun u v ↦ inferInstanceAs (Decidable (u ≠ v ∧ ShareUnit u.1 v.1))

/-- Number of vertices in the residual graph. -/
def residualVertexCount (P : SudokuPuzzle) : ℕ :=
  Fintype.card {c : Cell // c ∈ unresolvedCells P}

lemma residualVertexCount_def (P : SudokuPuzzle) :
    residualVertexCount P = Fintype.card {c : Cell // c ∈ unresolvedCells P} := rfl

/-- The residual vertex count equals `unresolvedCount P`. -/
theorem residualVertexCount_eq_unresolvedCount (P : SudokuPuzzle) :
    residualVertexCount P = unresolvedCount P := by
  rw [residualVertexCount_def, unresolvedCount_def, Fintype.card_coe]

/-- Number of edges in the residual graph. -/
def residualEdgeCount (P : SudokuPuzzle) : ℕ := (residualGraph P).edgeFinset.card

lemma residualEdgeCount_def (P : SudokuPuzzle) :
    residualEdgeCount P = (residualGraph P).edgeFinset.card := rfl

/-- Mean vertex degree of the residual graph (`0` when no unresolved cell remains). -/
noncomputable def residualMeanDegree (P : SudokuPuzzle) : ℝ :=
  if unresolvedCount P = 0 then 0
  else (∑ v : {c : Cell // c ∈ unresolvedCells P}, ((residualGraph P).degree v : ℝ)) /
    (unresolvedCount P : ℝ)

lemma residualMeanDegree_def (P : SudokuPuzzle) :
    residualMeanDegree P = if unresolvedCount P = 0 then 0
      else (∑ v : {c : Cell // c ∈ unresolvedCells P}, ((residualGraph P).degree v : ℝ)) /
        (unresolvedCount P : ℝ) := rfl

/-- Maximum vertex degree of the residual graph (`0` when no unresolved cell remains). -/
def residualMaxDegree (P : SudokuPuzzle) : ℕ :=
  Finset.univ.sup fun v : {c : Cell // c ∈ unresolvedCells P} ↦ (residualGraph P).degree v

lemma residualMaxDegree_def (P : SudokuPuzzle) :
    residualMaxDegree P = Finset.univ.sup
      fun v : {c : Cell // c ∈ unresolvedCells P} ↦ (residualGraph P).degree v := rfl

lemma residualMaxDegree_eq_sup' (P : SudokuPuzzle)
    (h : Nonempty {c : Cell // c ∈ unresolvedCells P}) :
    residualMaxDegree P =
      Finset.univ.sup' (@Finset.univ_nonempty _ _ h) fun v ↦ (residualGraph P).degree v :=
  (Finset.sup'_eq_sup _ _).symm

/-- Number of connected components of the residual graph. -/
noncomputable def residualComponentCount (P : SudokuPuzzle) : ℕ :=
  Nat.card (residualGraph P).ConnectedComponent

lemma residualComponentCount_def (P : SudokuPuzzle) :
    residualComponentCount P = Nat.card (residualGraph P).ConnectedComponent := rfl

lemma residualComponentCount_eq_fintype_card (P : SudokuPuzzle)
    [Fintype (residualGraph P).ConnectedComponent] :
    residualComponentCount P = Fintype.card (residualGraph P).ConnectedComponent :=
  Nat.card_eq_fintype_card

/-- Vertex count of the largest connected component of the residual graph (`0` if empty). -/
noncomputable def residualLargestComponent (P : SudokuPuzzle) : ℕ :=
  Finset.univ.sup fun v : {c : Cell // c ∈ unresolvedCells P} ↦
    Nat.card ((residualGraph P).connectedComponentMk v).supp

lemma residualLargestComponent_def (P : SudokuPuzzle) :
    residualLargestComponent P = Finset.univ.sup fun v : {c : Cell // c ∈ unresolvedCells P} ↦
      Nat.card ((residualGraph P).connectedComponentMk v).supp := rfl

lemma residualLargestComponent_eq_sup' (P : SudokuPuzzle)
    [Fintype (residualGraph P).ConnectedComponent]
    (h : Nonempty (residualGraph P).ConnectedComponent) :
    residualLargestComponent P = Finset.univ.sup' (@Finset.univ_nonempty _ _ h)
      (fun C : (residualGraph P).ConnectedComponent ↦ Nat.card C.supp) := by
  rw [residualLargestComponent_def, Finset.sup'_eq_sup]
  refine le_antisymm
    (Finset.sup_le fun v _ ↦ Finset.le_sup
      (f := fun C : (residualGraph P).ConnectedComponent ↦ Nat.card C.supp)
      (Finset.mem_univ ((residualGraph P).connectedComponentMk v)))
    (Finset.sup_le fun C _ ↦ ?_)
  obtain ⟨v, hv⟩ := Quot.exists_rep C
  rw [← hv]
  exact Finset.le_sup (f := fun u : {c : Cell // c ∈ unresolvedCells P} ↦
    Nat.card ((residualGraph P).connectedComponentMk u).supp) (Finset.mem_univ v)

/-- Handshake formula expressing `residualMeanDegree` as `2 * |E_res| / U`. -/
theorem residualMeanDegree_eq_two_mul_edges_div (P : SudokuPuzzle) :
    residualMeanDegree P = if unresolvedCount P = 0 then 0
      else (2 * (residualEdgeCount P : ℝ)) / (unresolvedCount P : ℝ) := by
  rw [residualMeanDegree_def, residualEdgeCount_def]
  split_ifs
  · rfl
  · have hsum : (∑ v : {c : Cell // c ∈ unresolvedCells P},
        ((residualGraph P).degree v : ℝ)) = 2 * ((residualGraph P).edgeFinset.card : ℝ) := by
      exact_mod_cast (residualGraph P).sum_degrees_eq_twice_card_edges
    rw [hsum]

/-- The number of connected components never exceeds the residual vertex count. -/
theorem residualComponentCount_le_vertexCount (P : SudokuPuzzle) :
    residualComponentCount P ≤ residualVertexCount P := by
  rw [residualComponentCount_def, residualVertexCount_def, ← Nat.card_eq_fintype_card]
  exact Nat.card_le_card_of_surjective (residualGraph P).connectedComponentMk Quot.mk_surjective

/-- The largest component size never exceeds the residual vertex count. -/
theorem residualLargestComponent_le_vertexCount (P : SudokuPuzzle) :
    residualLargestComponent P ≤ residualVertexCount P := by
  rw [residualLargestComponent_def, residualVertexCount_def, ← Nat.card_eq_fintype_card]
  exact Finset.sup_le fun v _ ↦
    Nat.card_le_card_of_injective (Subtype.val : _ → _) Subtype.val_injective

/-- When no cells remain unresolved after singles closure, all six residual graph summaries
equal `0`. -/
theorem residualGraph_summaries_zero_of_empty (P : SudokuPuzzle)
    (hemp : unresolvedCells P = ∅) :
    residualVertexCount P = 0 ∧ residualEdgeCount P = 0 ∧ residualMeanDegree P = 0 ∧
    residualMaxDegree P = 0 ∧ residualComponentCount P = 0 ∧ residualLargestComponent P = 0 := by
  have hempty_v : IsEmpty {c : Cell // c ∈ unresolvedCells P} := ⟨fun ⟨c, hc⟩ ↦ by
    rw [hemp] at hc
    exact Finset.notMem_empty c hc⟩
  have hempty_c : IsEmpty (residualGraph P).ConnectedComponent :=
    SimpleGraph.isEmpty_connectedComponent_iff.mpr hempty_v
  have hunres : unresolvedCount P = 0 := by rw [unresolvedCount_def, hemp, Finset.card_empty]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [residualVertexCount_eq_unresolvedCount, hunres]
  · rw [residualEdgeCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro e
    induction e using Sym2.ind with | _ u _ => exact (hempty_v.false u).elim
  · rw [residualMeanDegree_def, ite_eq_left_iff.mpr fun h ↦ (h hunres).elim]
  · rw [residualMaxDegree_def, Finset.univ_eq_empty, Finset.sup_empty]
    rfl
  · rw [residualComponentCount_def, Nat.card_of_isEmpty]
  · rw [residualLargestComponent_def, Finset.univ_eq_empty, Finset.sup_empty]
    rfl

/-! ### 3. Non-vacuity witnesses for hidden singles and the residual graph -/

private lemma canonicalGrid_0_0 : canonicalGrid 0 0 = 0 := by
  have h0 : (0 : Fin 9) = Matrix.sudokuBlockEquiv 3 (0, 0) := by ext; rfl
  rw [h0, canonicalGrid_apply, Matrix.cyclicSudokuMatrix_apply]
  ext
  simp

private lemma canonicalGrid_0_1 : canonicalGrid 0 1 = 1 := by
  have h0 : (0 : Fin 9) = Matrix.sudokuBlockEquiv 3 (0, 0) := by ext; rfl
  have h1 : (1 : Fin 9) = Matrix.sudokuBlockEquiv 3 (0, 1) := by ext; rfl
  rw [h0, h1, canonicalGrid_apply, Matrix.cyclicSudokuMatrix_apply]
  ext
  rw [Matrix.sudokuBlockEquiv_apply_val]
  decide

private lemma canonicalGrid_3_0 : canonicalGrid 3 0 = 1 := by
  have h3 : (3 : Fin 9) = Matrix.sudokuBlockEquiv 3 (1, 0) := by ext; rfl
  have h0 : (0 : Fin 9) = Matrix.sudokuBlockEquiv 3 (0, 0) := by ext; rfl
  rw [h3, h0, canonicalGrid_apply, Matrix.cyclicSudokuMatrix_apply]
  ext
  rw [Matrix.sudokuBlockEquiv_apply_val]
  decide

/-- Concrete solvable `9 × 9` puzzle witness admitting a hidden single at `(0, 0)` that is not a
naked single for any digit. -/
theorem exists_hiddenSingle_not_nakedSingle :
    ∃ (P : SudokuPuzzle) (c : Cell) (d : Digit),
      (∃ z : SudokuGrid, IsCompletion P z) ∧
      IsHiddenSingle 3 P c d ∧
      ∀ d' : Digit, ¬ IsNakedSingle 3 P c d' := by
  let B : Finset Cell := {(0, 0), (0, 1), (3, 0)}
  let P : SudokuPuzzle :=
    Matrix.of fun i j ↦ if (i, j) ∈ B then none else some (canonicalGrid i j)
  have hcomp : IsCompletion P canonicalGrid := by
    refine ⟨isCompletedGrid_canonicalGrid, fun i j d h ↦ ?_⟩
    simp only [P, Matrix.of_apply] at h
    split_ifs at h
    cases h
    rfl
  have hz3 : IsCompletionGen 3 P canonicalGrid :=
    (isCompletionGen_three_iff P canonicalGrid).mpr hcomp
  have h0_mem : (0 : Digit) ∈ candidatesGen 3 P (0, 0) := by
    simpa [canonicalGrid_0_0] using hz3.mem_candidatesGen (0, 0)
  have h1_mem : (1 : Digit) ∈ candidatesGen 3 P (0, 0) := by
    rw [mem_candidatesGen_iff]
    rintro ⟨ui, uj⟩ hne hu hpu
    simp only [P, Matrix.of_apply] at hpu
    split_ifs at hpu with huB
    have hzu : canonicalGrid ui uj = 1 := Option.some.inj hpu
    rcases hu with hrow | hcol | hblk
    · have hui : ui = 0 := hrow.symm
      subst hui
      have huj : uj = 1 :=
        isCompletedGrid_canonicalGrid.row_injective 0 (hzu.trans canonicalGrid_0_1.symm)
      subst huj
      exact huB (by simp [B])
    · have huj : uj = 0 := hcol.symm
      subst huj
      have hui : ui = 3 :=
        isCompletedGrid_canonicalGrid.col_injective 0 (hzu.trans canonicalGrid_3_0.symm)
      subst hui
      exact huB (by simp [B])
    · have hb01 : blockOfCellGen 3 (0, 1) = blockOfCellGen 3 (0, 0) := by decide
      have hshare01 : ShareUnitGen 3 (0, 1) (ui, uj) := Or.inr (Or.inr (hb01.trans hblk))
      have hne01 : ((0 : Fin 9), (1 : Fin 9)) ≠ (ui, uj) :=
        fun heq ↦ huB (heq ▸ by simp [B])
      exact hz3.1.ne_of_shareUnitGen hne01 hshare01 (canonicalGrid_0_1.trans hzu.symm)
  have hnot_nak : ∀ d' : Digit, ¬ IsNakedSingle 3 P (0, 0) d' := by
    intro d' hnak
    have h0' : (0 : Digit) = d' := by
      have hm := h0_mem
      rwa [hnak.2, Finset.mem_singleton] at hm
    have h1' : (1 : Digit) = d' := by
      have hm := h1_mem
      rwa [hnak.2, Finset.mem_singleton] at hm
    have h01 : (0 : Digit) = 1 := h0'.trans h1'.symm
    exact absurd h01 (by decide)
  have hhid : IsHiddenSingle 3 P (0, 0) 0 := by
    refine Or.inl ⟨mem_rowCellsGen_iff.mpr rfl, by simp [P, B], h0_mem, ?_, ?_⟩
    · rintro ⟨ci, cj⟩ hc' hsome
      have hci : ci = 0 := mem_rowCellsGen_iff.mp hc'
      subst hci
      simp only [P, Matrix.of_apply] at hsome
      split_ifs at hsome with hcB
      have hzc : canonicalGrid 0 cj = 0 := Option.some.inj hsome
      have hcj : cj = 0 :=
        isCompletedGrid_canonicalGrid.row_injective 0 (hzc.trans canonicalGrid_0_0.symm)
      subst hcj
      exact hcB (by simp [B])
    · rintro ⟨ci, cj⟩ hc' hne hempty hd0
      have hci : ci = 0 := mem_rowCellsGen_iff.mp hc'
      subst hci
      simp only [P, Matrix.of_apply] at hempty
      split_ifs at hempty with hcB
      simp only [B, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hcB
      rcases hcB with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨h3, _⟩
      · exact (hne rfl).elim
      · obtain ⟨i₁, hi₁⟩ := (isCompletedGrid_canonicalGrid.col_bijective 1).2 0
        dsimp only at hi₁
        have hi₁_ne0 : i₁ ≠ 0 := fun h0 ↦ by
          rw [h0, canonicalGrid_0_1] at hi₁
          exact absurd hi₁ (by decide)
        have hi₁_notB : (i₁, (1 : Fin 9)) ∉ B := by
          simp [B, hi₁_ne0]
        have hpi₁ : P i₁ 1 = some 0 := by
          simp [P, hi₁_notB, hi₁]
        exact (mem_candidatesGen_iff.mp hd0) (i₁, 1)
          (fun heq ↦ hi₁_ne0 (congrArg Prod.fst heq)) (Or.inr (Or.inl rfl)) hpi₁
      · exact absurd h3 (by decide)
  exact ⟨P, (0, 0), 0, ⟨canonicalGrid, hcomp⟩, hhid, hnot_nak⟩

/-- Concrete solvable `9 × 9` puzzle witness whose residual peer graph after synchronous singles
closure is nonempty (`residualVertexCount P = 81` and `0 < residualEdgeCount P`). -/
theorem exists_nonempty_residualGraph :
    ∃ P : SudokuPuzzle,
      (∃ z : SudokuGrid, IsCompletion P z) ∧
      residualVertexCount P = 81 ∧
      0 < residualEdgeCount P := by
  let P : SudokuPuzzle := Matrix.of fun _ _ ↦ none
  have hcomp : IsCompletion P canonicalGrid :=
    ⟨isCompletedGrid_canonicalGrid, fun _ _ _ h ↦ by simp [P] at h⟩
  have hcand_univ : ∀ c : Cell, candidatesGen 3 P c = Finset.univ := by
    intro c
    ext d
    simp only [Finset.mem_univ, iff_true]
    rw [mem_candidatesGen_iff]
    simp [P]
  have hno : ∀ c : Cell, ∀ d : Digit, ¬ IsNakedSingle 3 P c d ∧ ¬ IsHiddenSingle 3 P c d := by
    intro c d
    refine ⟨fun hnak ↦ ?_, fun hhid ↦ ?_⟩
    · have hcard : (candidatesGen 3 P c).card = 1 := by rw [hnak.2, Finset.card_singleton]
      rw [hcand_univ c] at hcard
      simp at hcard
    · rcases hhid with hrow | hcol | hblk
      · let j' : Fin 9 := if c.2 = 0 then 1 else 0
        have hj' : j' ≠ c.2 := by
          dsimp only [j']
          split_ifs with h
          · rw [h]
            decide
          · exact Ne.symm h
        have hne : ((c.1, j') : Cell) ≠ c := fun heq ↦ hj' (congrArg Prod.snd heq)
        exact hrow.2.2.2.2 (c.1, j') (mem_rowCellsGen_iff.mpr rfl) hne (by simp [P])
          (by rw [hcand_univ]; exact Finset.mem_univ d)
      · let i' : Fin 9 := if c.1 = 0 then 1 else 0
        have hi' : i' ≠ c.1 := by
          dsimp only [i']
          split_ifs with h
          · rw [h]
            decide
          · exact Ne.symm h
        have hne : ((i', c.2) : Cell) ≠ c := fun heq ↦ hi' (congrArg Prod.fst heq)
        exact hcol.2.2.2.2 (i', c.2) (mem_colCellsGen_iff.mpr rfl) hne (by simp [P])
          (by rw [hcand_univ]; exact Finset.mem_univ d)
      · obtain ⟨⟨k, i⟩, hk⟩ := (Matrix.sudokuBlockEquiv 3).surjective c.1
        obtain ⟨⟨l, j⟩, hl⟩ := (Matrix.sudokuBlockEquiv 3).surjective c.2
        let i' : Fin 3 := if i = 0 then 1 else 0
        have hi' : i' ≠ i := by
          dsimp only [i']
          split_ifs with h
          · rw [h]
            decide
          · exact Ne.symm h
        let c' : Cell := (Matrix.sudokuBlockEquiv 3 (k, i'), Matrix.sudokuBlockEquiv 3 (l, j))
        have hblk_c : blockOfCellGen 3 c = (k, l) := by
          have hc_eq : c = (Matrix.sudokuBlockEquiv 3 (k, i), Matrix.sudokuBlockEquiv 3 (l, j)) :=
            Prod.ext hk.symm hl.symm
          rw [hc_eq, blockOfCellGen_sudokuBlockEquiv]
        have hc'_mem : c' ∈ blockCellsGen 3 (blockOfCellGen 3 c).1 (blockOfCellGen 3 c).2 := by
          rw [mem_blockCellsGen_iff, hblk_c]
          exact blockOfCellGen_sudokuBlockEquiv 3 k i' l j
        have hne : c' ≠ c := fun heq ↦ by
          have h1 : Matrix.sudokuBlockEquiv 3 (k, i') = Matrix.sudokuBlockEquiv 3 (k, i) :=
            (congrArg Prod.fst heq).trans hk.symm
          exact hi' (congrArg Prod.snd ((Matrix.sudokuBlockEquiv 3).injective h1))
        exact hblk.2.2.2.2 c' hc'_mem hne (by simp [P])
          (by rw [hcand_univ]; exact Finset.mem_univ d)
  have hcl := singlesClosure_eq_self_of_no_initial_single P hno
  have hclue0 : clueCount P = 0 := by
    rw [clueCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro c
    simp [mem_cluePositions_iff, P]
  have hv81 : residualVertexCount P = 81 := by
    rw [residualVertexCount_eq_unresolvedCount, hcl.2.2.1, hclue0]
  have hu0 : ((0 : Fin 9), (0 : Fin 9)) ∈ unresolvedCells P := by
    rw [mem_unresolvedCells_iff, hcl.1]
    simp [P]
  have hu1 : ((0 : Fin 9), (1 : Fin 9)) ∈ unresolvedCells P := by
    rw [mem_unresolvedCells_iff, hcl.1]
    simp [P]
  let v₀ : {c : Cell // c ∈ unresolvedCells P} := ⟨(0, 0), hu0⟩
  let v₁ : {c : Cell // c ∈ unresolvedCells P} := ⟨(0, 1), hu1⟩
  have hadj : (residualGraph P).Adj v₀ v₁ :=
    ⟨fun h ↦ absurd (congrArg (fun u ↦ u.1.2) h : (0 : Fin 9) = 1) (by decide), Or.inl rfl⟩
  have hedge : s(v₀, v₁) ∈ (residualGraph P).edgeFinset :=
    (residualGraph P).mem_edgeFinset.mpr hadj
  exact ⟨P, ⟨canonicalGrid, hcomp⟩, hv81, Finset.card_pos.mpr ⟨s(v₀, v₁), hedge⟩⟩

end Papers.arxiv_2610_37411
