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
public import Papers.arxiv_2610_37411.NaturalFormulation
public import Papers.arxiv_2610_37411.ClueFeatures
public import Papers.arxiv_2610_37411.SinglesPropagation
public import Papers.arxiv_2610_37411.IncidenceSymmetry
public import Papers.arxiv_2610_37411.ResidualGraph

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Symmetry Invariance, Assignment Equivariance, and Raw Natural Non-Invariance

Formalization of full `SudokuSymmetry` invariance and equivariance across structural clue-count
summaries, direct-elimination candidate sets, synchronous singles propagation, the residual peer
graph and its six summary statistics, and the assignment MILP/LP formulation, together with
concrete witnesses demonstrating raw natural formulation non-invariance under consistent digit
relabeling while preserving integer completion and uniqueness-exclusion solution sets.

## Main declarations

- Count-vector and imbalance invariance: `countVecMin_comp`, `countVecMax_comp`,
  `countVecRange_comp`, `countVecVariance_comp`, `countVecEntropy_comp`, `imbalance_comp`,
  `normalizedImbalance_comp`, `digitClueCounts_actPuzzle`, `digitImbalanceIdx_actPuzzle`,
  `digitClueCounts_stats_actPuzzle`, `blockClueCounts_actPuzzle`, `blockImbalanceIdx_actPuzzle`,
  `gridImbalanceIdx_actPuzzle`.
- Direct-candidate, singles, and residual-graph equivariance/invariance:
  `directCandidates_actPuzzle`, `candidateMass_actPuzzle`, `logAmbiguity_actPuzzle`,
  `normalizedLogAmbiguity_actPuzzle`, `directCandidateMean_actPuzzle`,
  `directCandidateMax_actPuzzle`, `directCandidateSizeCounts_actPuzzle`,
  `isNakedSingle_actPuzzle_iff`, `isHiddenSingle_actPuzzle_iff`, `singlesRoundStep_actPuzzle`,
  `singlesClosure_actPuzzle`, `singlesRounds_actPuzzle`, `initialForcedCount_actPuzzle`,
  `newlyFilledCount_actPuzzle`, `unresolvedCount_actPuzzle`, `solvedProportion_actPuzzle`,
  `remainingCandidateMass_actPuzzle`, `SudokuSymmetry.residualIso`,
  `residualVertexCount_actPuzzle`, `residualEdgeCount_actPuzzle`,
  `residualMeanDegree_actPuzzle`, `residualMaxDegree_actPuzzle`,
  `residualComponentCount_actPuzzle`, `residualLargestComponent_actPuzzle`.
- Assignment model equivariance: `SudokuSymmetry.actAssignment`,
  `SudokuSymmetry.actAssignment_ofGrid`, `SudokuSymmetry.assignmentFeasible_actPuzzle_iff`,
  `SudokuSymmetry.assignmentLPFeasible_actPuzzle_iff`,
  `SudokuSymmetry.assignmentExclusionFeasible_actPuzzle_iff`.
- Pure digit relabeling and raw natural non-invariance: `digitRelabelSymm`,
  `sudokuPuzzleRelabel`, `naturalOrderOfGrid_not_relabel_invariant`,
  `naturalPairDiff_not_relabel_invariant`,
  `naturalFormulation_lpCoefficients_not_relabel_invariant`,
  `naturalFormulation_preserves_solutions_under_relabel`,
  `naturalCompletionFeasible_equiv_actPuzzle`, `naturalExclusion_preserves_solutions_under_symm`.

## Source correspondence

- Section 5 (`sec:features`), Section 7.5 (`sec:results`), Appendix B.4 (`app:features`), and
  Appendix B.5 (`app:prediction`) of `paper.tex`
  (`arXiv:2610.37411`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_37411

/-! ### Internal API adapters for imported definitions -/

private lemma cellPerm_eq (g : SudokuSymmetry) :
    g.cellPerm =
      let rPerm := bandRowEquiv g.bandPerm g.rowInBandPerm
      let cPerm := bandRowEquiv g.stackPerm g.colInStackPerm
      let base : Equiv.Perm Cell := Equiv.prodCongr rPerm cPerm
      if g.transpose then base.trans (Equiv.prodComm (Fin 9) (Fin 9)) else base := rfl

private lemma singlesRoundStep_eq (n : ℕ) (Q : SudokuPuzzleGen n) :
    singlesRoundStep n Q =
      if (∀ c : CellGen n, (cellSingleDigitsGen n Q c).card ≤ 1) ∧
          (∃ c : CellGen n, (cellSingleDigitsGen n Q c).Nonempty) then
        some (Matrix.of fun i j ↦
          match proposedDigitAtGen n Q (i, j) with | some d => some d | none => Q i j)
      else none := rfl

private lemma singlesRunGen_zero_eq (n : ℕ) (Q : SudokuPuzzleGen n) :
    singlesRunGen n 0 Q = (Q, 0) := rfl

private lemma singlesRunGen_succ_eq (n k : ℕ) (Q : SudokuPuzzleGen n) :
    singlesRunGen n (k + 1) Q =
      match singlesRoundStep n Q with
      | none => (Q, 0) | some Q' => let res := singlesRunGen n k Q'; (res.1, res.2 + 1) := rfl

private lemma card_filter_equiv {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (p : α → Prop) (q : β → Prop) [DecidablePred p] [DecidablePred q]
    (hpq : ∀ a, p a ↔ q (e a)) :
    (Finset.univ.filter p).card = (Finset.univ.filter q).card := by
  refine Finset.card_bij (fun a _ ↦ e a) (fun a ha ↦ ?_) (fun _ _ _ _ h ↦ e.injective h)
    (fun b hb ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact (hpq a).mp ha
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    exact ⟨e.symm b, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hpq _).mpr (by simpa using hb)⟩, e.apply_symm_apply b⟩

/-! ### 1. Full `SudokuSymmetry` invariance and equivariance -/

/-! #### 1a. Permutation invariance of count-vector summaries and imbalance -/

/-- Permuting coordinates preserves `countVecMin`. -/
theorem countVecMin_comp (v : Fin 9 → ℕ) (σ : Equiv.Perm (Fin 9)) :
    countVecMin (v ∘ σ) = countVecMin v := by
  refine le_antisymm ?_ (le_countVecMin_iff.mpr fun a ↦ countVecMin_le v (σ a))
  obtain ⟨a, ha⟩ := exists_eq_countVecMin v
  simpa [ha] using countVecMin_le (v ∘ σ) (σ.symm a)

/-- Permuting coordinates preserves `countVecMax`. -/
theorem countVecMax_comp (v : Fin 9 → ℕ) (σ : Equiv.Perm (Fin 9)) :
    countVecMax (v ∘ σ) = countVecMax v := by
  refine le_antisymm (countVecMax_le_iff.mpr fun a ↦ le_countVecMax v (σ a)) ?_
  obtain ⟨a, ha⟩ := exists_eq_countVecMax v
  simpa [ha] using le_countVecMax (v ∘ σ) (σ.symm a)

/-- Permuting coordinates preserves `countVecRange`. -/
theorem countVecRange_comp (v : Fin 9 → ℕ) (σ : Equiv.Perm (Fin 9)) :
    countVecRange (v ∘ σ) = countVecRange v := by
  rw [countVecRange_apply, countVecRange_apply, countVecMin_comp, countVecMax_comp]

/-- Permuting coordinates preserves `countVecVariance`. -/
theorem countVecVariance_comp (v : Fin 9 → ℕ) (σ : Equiv.Perm (Fin 9)) :
    countVecVariance (v ∘ σ) = countVecVariance v := by
  have hsum : ∑ b : Fin 9, ((v ∘ σ) b : ℝ) = ∑ b : Fin 9, (v b : ℝ) :=
    Equiv.sum_comp σ (fun b ↦ (v b : ℝ))
  rw [countVecVariance_apply, countVecVariance_apply, hsum]
  congr 1
  exact Equiv.sum_comp σ (fun a ↦ ((v a : ℝ) - (∑ b : Fin 9, (v b : ℝ)) / 9) ^ 2)

/-- Permuting coordinates preserves `countVecEntropy`. -/
theorem countVecEntropy_comp (v : Fin 9 → ℕ) (σ : Equiv.Perm (Fin 9)) :
    countVecEntropy (v ∘ σ) = countVecEntropy v := by
  have hsum : ∑ b : Fin 9, ((v ∘ σ) b : ℝ) = ∑ b : Fin 9, (v b : ℝ) :=
    Equiv.sum_comp σ (fun b ↦ (v b : ℝ))
  rw [countVecEntropy_apply, countVecEntropy_apply, hsum]
  exact Equiv.sum_comp σ (fun a ↦ Real.negMulLog ((v a : ℝ) / ∑ b : Fin 9, (v b : ℝ)))

/-- Permuting coordinates preserves `imbalance`. -/
theorem imbalance_comp (v : Fin 9 → ℕ) (σ : Equiv.Perm (Fin 9)) :
    imbalance (v ∘ σ) = imbalance v := by
  have hsum : ∑ b : Fin 9, ((v ∘ σ) b : ℝ) = ∑ b : Fin 9, (v b : ℝ) :=
    Equiv.sum_comp σ (fun b ↦ (v b : ℝ))
  rw [imbalance_apply, imbalance_apply, hsum]
  exact Equiv.sum_comp σ (fun a ↦ ((v a : ℝ) - (∑ b : Fin 9, (v b : ℝ)) / 9) ^ 2)

/-- Permuting coordinates preserves `normalizedImbalance`. -/
theorem normalizedImbalance_comp (v : Fin 9 → ℕ) (σ : Equiv.Perm (Fin 9)) :
    normalizedImbalance (v ∘ σ) = normalizedImbalance v := by
  have hsum : ∑ a : Fin 9, (v ∘ σ) a = ∑ a : Fin 9, v a := Equiv.sum_comp σ v
  rw [normalizedImbalance_apply, normalizedImbalance_apply]
  dsimp only
  rw [hsum, imbalance_comp]

/-! #### 1b. Action on cells, clue-count vectors, and imbalance indices -/

lemma SudokuSymmetry.cellPerm_false (g : SudokuSymmetry) (ht : g.transpose = false) (i j : Fin 9) :
    g.cellPerm (i, j) =
      (bandRowEquiv g.bandPerm g.rowInBandPerm i, bandRowEquiv g.stackPerm g.colInStackPerm j) :=
  by simp [cellPerm_eq, ht]

lemma SudokuSymmetry.cellPerm_true (g : SudokuSymmetry) (ht : g.transpose = true) (i j : Fin 9) :
    g.cellPerm (i, j) =
      (bandRowEquiv g.stackPerm g.colInStackPerm j, bandRowEquiv g.bandPerm g.rowInBandPerm i) :=
  by simp [cellPerm_eq, ht]

lemma SudokuSymmetry.cellPerm_symm_false (g : SudokuSymmetry) (ht : g.transpose = false)
    (i j : Fin 9) :
    g.cellPerm.symm (i, j) = ((bandRowEquiv g.bandPerm g.rowInBandPerm).symm i,
      (bandRowEquiv g.stackPerm g.colInStackPerm).symm j) := by
  apply g.cellPerm.injective
  rw [Equiv.apply_symm_apply, g.cellPerm_false ht]
  simp

lemma SudokuSymmetry.cellPerm_symm_true (g : SudokuSymmetry) (ht : g.transpose = true)
    (i j : Fin 9) :
    g.cellPerm.symm (i, j) = ((bandRowEquiv g.bandPerm g.rowInBandPerm).symm j,
      (bandRowEquiv g.stackPerm g.colInStackPerm).symm i) := by
  apply g.cellPerm.injective
  rw [Equiv.apply_symm_apply, g.cellPerm_true ht]
  simp

/-- Any `SudokuSymmetry` permutes the digit clue-count vector via `g.digitPerm.symm`. -/
theorem digitClueCounts_actPuzzle (g : SudokuSymmetry) (P : SudokuPuzzle) :
    digitClueCounts (g.actPuzzle P) = digitClueCounts P ∘ g.digitPerm.symm := by
  funext k
  rw [Function.comp_apply, digitClueCounts_apply, digitClueCounts_apply]
  refine card_filter_equiv g.cellPerm.symm _ _ fun c ↦ ?_
  simp only [SudokuSymmetry.actPuzzle_apply, Option.map_eq_some_iff]
  exact ⟨fun ⟨d, hd, hdeq⟩ ↦
      (g.digitPerm.injective (hdeq.trans (g.digitPerm.apply_symm_apply k).symm)) ▸ hd,
    fun h ↦ ⟨g.digitPerm.symm k, h, g.digitPerm.apply_symm_apply k⟩⟩

/-- The digit imbalance index `J_D` is invariant under every `SudokuSymmetry`. -/
theorem digitImbalanceIdx_actPuzzle (g : SudokuSymmetry) (P : SudokuPuzzle) :
    digitImbalanceIdx (g.actPuzzle P) = digitImbalanceIdx P := by
  rw [digitImbalanceIdx_def, digitImbalanceIdx_def, digitClueCounts_actPuzzle]
  exact normalizedImbalance_comp _ _

/-- All five summary statistics (min, max, range, variance, entropy) of `digitClueCounts` are
invariant under every `SudokuSymmetry`. -/
theorem digitClueCounts_stats_actPuzzle (g : SudokuSymmetry) (P : SudokuPuzzle) :
    countVecMin (digitClueCounts (g.actPuzzle P)) = countVecMin (digitClueCounts P) ∧
    countVecMax (digitClueCounts (g.actPuzzle P)) = countVecMax (digitClueCounts P) ∧
    countVecRange (digitClueCounts (g.actPuzzle P)) = countVecRange (digitClueCounts P) ∧
    countVecVariance (digitClueCounts (g.actPuzzle P)) = countVecVariance (digitClueCounts P) ∧
    countVecEntropy (digitClueCounts (g.actPuzzle P)) = countVecEntropy (digitClueCounts P) := by
  rw [digitClueCounts_actPuzzle]
  exact ⟨countVecMin_comp _ _, countVecMax_comp _ _, countVecRange_comp _ _,
    countVecVariance_comp _ _, countVecEntropy_comp _ _⟩

/-- Without transpose, `rowClueCounts` permutes via the row permutation of `g`. -/
theorem rowClueCounts_actPuzzle_false (g : SudokuSymmetry) (P : SudokuPuzzle)
    (ht : g.transpose = false) :
    rowClueCounts (g.actPuzzle P) =
      rowClueCounts P ∘ (bandRowEquiv g.bandPerm g.rowInBandPerm).symm := by
  funext i
  rw [Function.comp_apply, rowClueCounts_apply, rowClueCounts_apply]
  refine card_filter_equiv (bandRowEquiv g.stackPerm g.colInStackPerm).symm _ _ fun j ↦ ?_
  rw [SudokuSymmetry.actPuzzle_apply, g.cellPerm_symm_false ht]
  simp

/-- With transpose, `rowClueCounts` becomes a permutation of `colClueCounts P`. -/
theorem rowClueCounts_actPuzzle_true (g : SudokuSymmetry) (P : SudokuPuzzle)
    (ht : g.transpose = true) :
    rowClueCounts (g.actPuzzle P) =
      colClueCounts P ∘ (bandRowEquiv g.stackPerm g.colInStackPerm).symm := by
  funext i
  rw [Function.comp_apply, rowClueCounts_apply, colClueCounts_apply]
  refine card_filter_equiv (bandRowEquiv g.bandPerm g.rowInBandPerm).symm _ _ fun j ↦ ?_
  rw [SudokuSymmetry.actPuzzle_apply, g.cellPerm_symm_true ht]
  simp

/-- Without transpose, `colClueCounts` permutes via the column permutation of `g`. -/
theorem colClueCounts_actPuzzle_false (g : SudokuSymmetry) (P : SudokuPuzzle)
    (ht : g.transpose = false) :
    colClueCounts (g.actPuzzle P) =
      colClueCounts P ∘ (bandRowEquiv g.stackPerm g.colInStackPerm).symm := by
  funext j
  rw [Function.comp_apply, colClueCounts_apply, colClueCounts_apply]
  refine card_filter_equiv (bandRowEquiv g.bandPerm g.rowInBandPerm).symm _ _ fun i ↦ ?_
  rw [SudokuSymmetry.actPuzzle_apply, g.cellPerm_symm_false ht]
  simp

/-- With transpose, `colClueCounts` becomes a permutation of `rowClueCounts P`. -/
theorem colClueCounts_actPuzzle_true (g : SudokuSymmetry) (P : SudokuPuzzle)
    (ht : g.transpose = true) :
    colClueCounts (g.actPuzzle P) =
      rowClueCounts P ∘ (bandRowEquiv g.bandPerm g.rowInBandPerm).symm := by
  funext j
  rw [Function.comp_apply, colClueCounts_apply, rowClueCounts_apply]
  refine card_filter_equiv (bandRowEquiv g.stackPerm g.colInStackPerm).symm _ _ fun i ↦ ?_
  rw [SudokuSymmetry.actPuzzle_apply, g.cellPerm_symm_true ht]
  simp

/-- Block-index permutation `Fin 9 ≃ Fin 9` induced by `SudokuSymmetry.blockEquiv`. -/
def SudokuSymmetry.blockIndexEquiv (g : SudokuSymmetry) : Equiv.Perm (Fin 9) :=
  (Matrix.sudokuBlockEquiv 3).symm.trans (g.blockEquiv.trans (Matrix.sudokuBlockEquiv 3))

lemma SudokuSymmetry.blockIndexEquiv_def (g : SudokuSymmetry) : g.blockIndexEquiv =
    (Matrix.sudokuBlockEquiv 3).symm.trans (g.blockEquiv.trans (Matrix.sudokuBlockEquiv 3)) := rfl

private lemma blockClueCounts_eq_card_filter (P : SudokuPuzzle) (t : Fin 9) :
    blockClueCounts P t = (Finset.univ.filter fun c : Cell ↦
      blockOfCell c = (Matrix.sudokuBlockEquiv 3).symm t ∧ (P c.1 c.2).isSome).card := by
  rw [blockClueCounts_apply]
  let kl := (Matrix.sudokuBlockEquiv 3).symm t
  refine Finset.card_bij
    (fun p _ ↦ (Matrix.sudokuBlockEquiv 3 (kl.1, p.1), Matrix.sudokuBlockEquiv 3 (kl.2, p.2)))
    (fun p hp ↦ ?_) (fun p₁ _ p₂ _ heq ↦ ?_) (fun c hc ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨blockOfCell_sudokuBlockEquiv kl.1 p.1 kl.2 p.2, hp⟩
  · have h1 := (Matrix.sudokuBlockEquiv 3).injective (congrArg Prod.fst heq)
    have h2 := (Matrix.sudokuBlockEquiv 3).injective (congrArg Prod.snd heq)
    exact Prod.ext (Prod.mk.inj h1).2 (Prod.mk.inj h2).2
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc
    obtain ⟨⟨k, i⟩, hk⟩ := (Matrix.sudokuBlockEquiv 3).surjective c.1
    obtain ⟨⟨l, j⟩, hl⟩ := (Matrix.sudokuBlockEquiv 3).surjective c.2
    have hce : c = (Matrix.sudokuBlockEquiv 3 (k, i), Matrix.sudokuBlockEquiv 3 (l, j)) :=
      Prod.ext hk.symm hl.symm
    have hblk : blockOfCell c = (k, l) := hce ▸ blockOfCell_sudokuBlockEquiv k i l j
    rw [hblk] at hc
    rcases Prod.mk.inj hc.1 with ⟨rfl, rfl⟩
    refine ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Prod.ext hk hl⟩
    have h1 : Matrix.sudokuBlockEquiv 3 (kl.1, i) = c.1 := hk
    have h2 : Matrix.sudokuBlockEquiv 3 (kl.2, j) = c.2 := hl
    rw [h1, h2]
    exact hc.2

/-- Any `SudokuSymmetry` permutes `blockClueCounts` via `g.blockIndexEquiv.symm`. -/
theorem blockClueCounts_actPuzzle (g : SudokuSymmetry) (P : SudokuPuzzle) :
    blockClueCounts (g.actPuzzle P) = blockClueCounts P ∘ g.blockIndexEquiv.symm := by
  funext t
  rw [Function.comp_apply, blockClueCounts_eq_card_filter, blockClueCounts_eq_card_filter]
  refine card_filter_equiv g.cellPerm.symm _ _ fun c ↦ ?_
  have hblk : blockOfCell c = (Matrix.sudokuBlockEquiv 3).symm t ↔
      blockOfCell (g.cellPerm.symm c) =
        (Matrix.sudokuBlockEquiv 3).symm (g.blockIndexEquiv.symm t) := by
    have hcell : blockOfCell c = g.blockEquiv (blockOfCell (g.cellPerm.symm c)) := by
      simpa using g.blockOfCell_cellPerm (g.cellPerm.symm c)
    have hidx : (Matrix.sudokuBlockEquiv 3).symm (g.blockIndexEquiv.symm t) =
        g.blockEquiv.symm ((Matrix.sudokuBlockEquiv 3).symm t) := by
      rw [SudokuSymmetry.blockIndexEquiv_def]
      simp
    rw [hcell, hidx]
    exact g.blockEquiv.eq_symm_apply.symm
  simp only [SudokuSymmetry.actPuzzle_apply, Option.isSome_map, hblk]

/-- The block imbalance index `J_B` is invariant under every `SudokuSymmetry`. -/
theorem blockImbalanceIdx_actPuzzle (g : SudokuSymmetry) (P : SudokuPuzzle) :
    blockImbalanceIdx (g.actPuzzle P) = blockImbalanceIdx P := by
  rw [blockImbalanceIdx_def, blockImbalanceIdx_def, blockClueCounts_actPuzzle]
  exact normalizedImbalance_comp _ _

/-- The average grid imbalance index `J_grid` is unconditionally invariant under every
`SudokuSymmetry` (even with transposition). -/
theorem gridImbalanceIdx_actPuzzle (g : SudokuSymmetry) (P : SudokuPuzzle) :
    gridImbalanceIdx (g.actPuzzle P) = gridImbalanceIdx P := by
  rw [gridImbalanceIdx_def, gridImbalanceIdx_def, blockImbalanceIdx_actPuzzle,
    rowImbalanceIdx_def, colImbalanceIdx_def, rowImbalanceIdx_def, colImbalanceIdx_def]
  cases ht : g.transpose
  · rw [rowClueCounts_actPuzzle_false g P ht, colClueCounts_actPuzzle_false g P ht,
      normalizedImbalance_comp, normalizedImbalance_comp]
  · rw [rowClueCounts_actPuzzle_true g P ht, colClueCounts_actPuzzle_true g P ht,
      normalizedImbalance_comp, normalizedImbalance_comp]
    ring

/-! #### 1c. Direct candidates and ambiguity invariance -/

/-- Direct-elimination candidate sets transform equivariantly under `SudokuSymmetry`. -/
theorem directCandidates_actPuzzle (g : SudokuSymmetry) (P : SudokuPuzzle) (c : Cell) :
    directCandidates (g.actPuzzle P) (g.cellPerm c) = (directCandidates P c).image g.digitPerm := by
  ext d'
  simp only [mem_directCandidates_iff, Finset.mem_image]
  constructor
  · intro h
    refine ⟨g.digitPerm.symm d', fun u hne hu hpu ↦ ?_, g.digitPerm.apply_symm_apply d'⟩
    have h' := h (g.cellPerm u) (g.cellPerm.injective.ne hne)
      ((g.shareUnit_cellPerm_iff u c).mpr hu)
    simp only [SudokuSymmetry.actPuzzle_apply] at h'
    exact h' (by simp [hpu])
  · rintro ⟨d, hd, rfl⟩ u' hne' hu' hpu'
    let u := g.cellPerm.symm u'
    have hne : u ≠ c := fun h ↦ hne' (by rw [← h, Equiv.apply_symm_apply])
    have hu : ShareUnit u c :=
      (g.shareUnit_cellPerm_iff u c).mp (by rw [Equiv.apply_symm_apply]; exact hu')
    simp only [SudokuSymmetry.actPuzzle_apply, Option.map_eq_some_iff] at hpu'
    rcases hpu' with ⟨d0, hd0, hdeq⟩
    exact hd u hne hu ((g.digitPerm.injective hdeq) ▸ hd0)

/-- Initially empty cells transform equivariantly under `SudokuSymmetry`. -/
theorem emptyCells_actPuzzle (g : SudokuSymmetry) (P : SudokuPuzzle) :
    emptyCells (g.actPuzzle P) = (emptyCells P).image g.cellPerm := by
  ext c'
  simp only [mem_emptyCells_iff, SudokuSymmetry.actPuzzle_apply, Option.map_eq_none_iff,
    Finset.mem_image]
  exact ⟨fun h ↦ ⟨g.cellPerm.symm c', h, Equiv.apply_symm_apply _ _⟩,
    fun ⟨c, hc, hceq⟩ ↦ by simpa [← hceq] using hc⟩

/-- Candidate mass `M` is invariant under every `SudokuSymmetry`. -/
theorem candidateMass_actPuzzle (g : SudokuSymmetry) (P : SudokuPuzzle) :
    candidateMass (g.actPuzzle P) = candidateMass P := by
  rw [candidateMass_def, candidateMass_def, emptyCells_actPuzzle,
    Finset.sum_image (fun a _ b _ h ↦ g.cellPerm.injective h)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [directCandidates_actPuzzle, Finset.card_image_of_injective _ g.digitPerm.injective]

/-- Direct-elimination log-ambiguity `H_0` is invariant under every `SudokuSymmetry`. -/
theorem logAmbiguity_actPuzzle (g : SudokuSymmetry) (P : SudokuPuzzle) :
    logAmbiguity (g.actPuzzle P) = logAmbiguity P := by
  rw [logAmbiguity_def, logAmbiguity_def, emptyCells_actPuzzle,
    Finset.sum_image (fun a _ b _ h ↦ g.cellPerm.injective h)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [directCandidates_actPuzzle, Finset.card_image_of_injective _ g.digitPerm.injective]

/-- `normalizedLogAmbiguity` is invariant under every `SudokuSymmetry`. -/
theorem normalizedLogAmbiguity_actPuzzle (g : SudokuSymmetry) (P : SudokuPuzzle) :
    normalizedLogAmbiguity (g.actPuzzle P) = normalizedLogAmbiguity P := by
  rw [normalizedLogAmbiguity_def, normalizedLogAmbiguity_def, g.clueCount_actPuzzle,
    logAmbiguity_actPuzzle]

/-- `directCandidateMean` is invariant under every `SudokuSymmetry`. -/
theorem directCandidateMean_actPuzzle (g : SudokuSymmetry) (P : SudokuPuzzle) :
    directCandidateMean (g.actPuzzle P) = directCandidateMean P := by
  have hcard : (emptyCells (g.actPuzzle P)).card = (emptyCells P).card := by
    rw [emptyCells_actPuzzle, Finset.card_image_of_injective _ g.cellPerm.injective]
  rw [directCandidateMean_def, directCandidateMean_def, hcard, candidateMass_actPuzzle]

/-- `directCandidateMax` is invariant under every `SudokuSymmetry`. -/
theorem directCandidateMax_actPuzzle (g : SudokuSymmetry) (P : SudokuPuzzle) :
    directCandidateMax (g.actPuzzle P) = directCandidateMax P := by
  rw [directCandidateMax_def, directCandidateMax_def, emptyCells_actPuzzle, Finset.sup_image]
  refine Finset.sup_congr rfl fun c _ ↦ ?_
  rw [Function.comp_apply, directCandidates_actPuzzle,
    Finset.card_image_of_injective _ g.digitPerm.injective]

/-- `directCandidateSizeCounts` is invariant under every `SudokuSymmetry`. -/
theorem directCandidateSizeCounts_actPuzzle (g : SudokuSymmetry) (P : SudokuPuzzle) (k : ℕ) :
    directCandidateSizeCounts (g.actPuzzle P) k = directCandidateSizeCounts P k := by
  rw [directCandidateSizeCounts_def, directCandidateSizeCounts_def]
  refine Finset.card_bij (fun c' _ ↦ g.cellPerm.symm c') (fun c' hc' ↦ ?_)
    (fun _ _ _ _ h ↦ g.cellPerm.symm.injective h) (fun c hc ↦ ?_)
  · simp only [Finset.mem_filter, mem_emptyCells_iff, SudokuSymmetry.actPuzzle_apply,
      Option.map_eq_none_iff] at hc' ⊢
    have hc_eq := directCandidates_actPuzzle g P (g.cellPerm.symm c')
    rw [Equiv.apply_symm_apply] at hc_eq
    rw [hc_eq, Finset.card_image_of_injective _ g.digitPerm.injective] at hc'
    exact hc'
  · simp only [Finset.mem_filter, mem_emptyCells_iff] at hc
    refine ⟨g.cellPerm c, Finset.mem_filter.mpr ⟨mem_emptyCells_iff.mpr ?_, ?_⟩,
      g.cellPerm.symm_apply_apply c⟩
    · simp [SudokuSymmetry.actPuzzle_apply, hc.1]
    · rw [directCandidates_actPuzzle, Finset.card_image_of_injective _ g.digitPerm.injective, hc.2]

/-! #### 1d. Singles propagation equivariance -/

private lemma blockOfCellGen_three_eq (x : Cell) : blockOfCellGen 3 x = blockOfCell x := by
  rw [blockOfCellGen_def, blockOfCell_def]

private lemma shareUnitGen_three_iff (u v : Cell) : ShareUnitGen 3 u v ↔ ShareUnit u v := by
  rw [shareUnitGen_def, shareUnit_def, blockOfCellGen_three_eq, blockOfCellGen_three_eq]

/-- Generalized `3`-block candidate sets transform equivariantly under `SudokuSymmetry`. -/
theorem candidatesGen_actPuzzle (g : SudokuSymmetry) (P : SudokuPuzzle) (c : Cell) :
    candidatesGen 3 (g.actPuzzle P) (g.cellPerm c) = (candidatesGen 3 P c).image g.digitPerm := by
  ext d'
  rw [mem_candidatesGen_iff (n := 3), Finset.mem_image]
  constructor
  · intro h
    refine ⟨g.digitPerm.symm d', (mem_candidatesGen_iff (n := 3)).mpr fun u hne hu hpu ↦ ?_,
      g.digitPerm.apply_symm_apply d'⟩
    have hu' : ShareUnitGen 3 (g.cellPerm c) (g.cellPerm u) :=
      (shareUnitGen_three_iff _ _).mpr
        ((g.shareUnit_cellPerm_iff c u).mpr ((shareUnitGen_three_iff c u).mp hu))
    have h' := h (g.cellPerm u) (g.cellPerm.injective.ne hne) hu'
    simp only [SudokuSymmetry.actPuzzle_apply] at h'
    exact h' (by simp [hpu])
  · rintro ⟨d, hd, rfl⟩ u' hne' hu' hpu'
    let u := g.cellPerm.symm u'
    have hne : u ≠ c := fun h ↦ hne' (by rw [← h, Equiv.apply_symm_apply])
    have hu : ShareUnitGen 3 c u := (shareUnitGen_three_iff _ _).mpr
      ((g.shareUnit_cellPerm_iff c u).mp ((shareUnitGen_three_iff _ _).mp
        (by rw [Equiv.apply_symm_apply]; exact hu')))
    simp only [SudokuSymmetry.actPuzzle_apply, Option.map_eq_some_iff] at hpu'
    rcases hpu' with ⟨d0, hd0, hdeq⟩
    exact (mem_candidatesGen_iff (n := 3)).mp hd u hne hu ((g.digitPerm.injective hdeq) ▸ hd0)

/-- Naked singles are equivariant under every `SudokuSymmetry`. -/
theorem isNakedSingle_actPuzzle_iff (g : SudokuSymmetry) (P : SudokuPuzzle) (c : Cell)
    (d : Digit) :
    IsNakedSingle 3 (g.actPuzzle P) (g.cellPerm c) (g.digitPerm d) ↔ IsNakedSingle 3 P c d := by
  simp only [isNakedSingle_iff, SudokuSymmetry.actPuzzle_apply, Prod.mk.eta, Equiv.symm_apply_apply,
    Option.map_eq_none_iff, candidatesGen_actPuzzle]
  refine and_congr Iff.rfl ⟨fun himg ↦ ?_, fun hsing ↦ by rw [hsing, Finset.image_singleton]⟩
  ext x
  have hx : g.digitPerm x ∈ (candidatesGen 3 P c).image g.digitPerm ↔
      g.digitPerm x ∈ ({g.digitPerm d} : Finset Digit) := by rw [himg]
  simpa [g.digitPerm.injective.eq_iff] using hx

private lemma isHiddenSingleInUnit_actPuzzle_image (g : SudokuSymmetry) (P : SudokuPuzzle)
    (U : Finset Cell) (c : Cell) (d : Digit) :
    IsHiddenSingleInUnit 3 (g.actPuzzle P) (U.image g.cellPerm)
        (g.cellPerm c) (g.digitPerm d) ↔ IsHiddenSingleInUnit 3 P U c d := by
  rw [isHiddenSingleInUnit_iff, isHiddenSingleInUnit_iff]
  simp only [Finset.mem_image, g.cellPerm.injective.eq_iff, exists_eq_right,
    SudokuSymmetry.actPuzzle_apply, Prod.mk.eta, Equiv.symm_apply_apply,
    Option.map_eq_none_iff, candidatesGen_actPuzzle]
  refine and_congr Iff.rfl (and_congr Iff.rfl (and_congr ?_ (and_congr ?_ ?_)))
  · exact ⟨fun ⟨x, hx, heq⟩ ↦ (g.digitPerm.injective heq) ▸ hx, fun h ↦ ⟨d, h, rfl⟩⟩
  · constructor
    · intro h c' hc' hsome
      have h' := h (g.cellPerm c') ⟨c', hc', rfl⟩
      simp only [Equiv.symm_apply_apply] at h'
      exact h' (by simp [hsome])
    · rintro h _ ⟨c', hc', rfl⟩ hsome
      simp only [Equiv.symm_apply_apply, Option.map_eq_some_iff] at hsome
      rcases hsome with ⟨d0, hd0, hdeq⟩
      exact h c' hc' ((g.digitPerm.injective hdeq) ▸ hd0)
  · constructor
    · intro h c' hc' hne hempty hd'
      refine h (g.cellPerm c') ⟨c', hc', rfl⟩ (g.cellPerm.injective.ne hne) (by simp [hempty]) ?_
      rw [candidatesGen_actPuzzle]
      exact Finset.mem_image_of_mem _ hd'
    · rintro h _ ⟨c', hc', rfl⟩ hne hempty hd'
      simp only [Equiv.symm_apply_apply] at hempty
      rw [candidatesGen_actPuzzle, Finset.mem_image] at hd'
      rcases hd' with ⟨d0, hd0, hdeq⟩
      exact h c' hc' (fun heq ↦ hne (congrArg g.cellPerm heq)) hempty
        ((g.digitPerm.injective hdeq) ▸ hd0)

private lemma rowCellsGen_eq_filter (k : Fin 9) :
    rowCellsGen 3 k = Finset.univ.filter fun u : Cell ↦ u.1 = k := by
  ext u
  simp [mem_rowCellsGen_iff]

private lemma colCellsGen_eq_filter (k : Fin 9) :
    colCellsGen 3 k = Finset.univ.filter fun u : Cell ↦ u.2 = k := by
  ext u
  simp [mem_colCellsGen_iff]

private lemma blockCellsGen_eq_filter (c : Cell) :
    blockCellsGen 3 (blockOfCellGen 3 c).1 (blockOfCellGen 3 c).2 =
      Finset.univ.filter fun u : Cell ↦ blockOfCell u = blockOfCell c := by
  ext u
  rw [Finset.mem_filter, mem_blockCellsGen_iff, blockOfCellGen_three_eq,
    blockOfCellGen_three_eq]
  simp [Finset.mem_univ, Prod.mk.eta]

private lemma image_filter_cellPerm {β : Type*} [DecidableEq β] (g : SudokuSymmetry)
    (p q : Cell → β) (r : β → β) (hpq : ∀ c : Cell, p (g.cellPerm c) = r (q c))
    (hr : Function.Injective r) (c : Cell) :
    (Finset.univ.filter fun u : Cell ↦ p u = p (g.cellPerm c)) =
      (Finset.univ.filter fun u : Cell ↦ q u = q c).image g.cellPerm := by
  ext u'
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  refine ⟨fun hu ↦ ⟨g.cellPerm.symm u', hr ?_, g.cellPerm.apply_symm_apply u'⟩,
    fun ⟨u, hu, heq⟩ ↦ by rw [← heq, hpq, hu, hpq]⟩
  rw [← hpq, Equiv.apply_symm_apply, hu, hpq]

/-- Hidden singles are equivariant under every `SudokuSymmetry` (with row/column hidden
singles swapping when `g.transpose = true`). -/
theorem isHiddenSingle_actPuzzle_iff (g : SudokuSymmetry) (P : SudokuPuzzle) (c : Cell)
    (d : Digit) :
    IsHiddenSingle 3 (g.actPuzzle P) (g.cellPerm c) (g.digitPerm d) ↔ IsHiddenSingle 3 P c d := by
  have hblk : blockCellsGen 3 (blockOfCellGen 3 (g.cellPerm c)).1
        (blockOfCellGen 3 (g.cellPerm c)).2 =
      (blockCellsGen 3 (blockOfCellGen 3 c).1 (blockOfCellGen 3 c).2).image g.cellPerm := by
    simp only [blockCellsGen_eq_filter]
    exact image_filter_cellPerm g blockOfCell blockOfCell g.blockEquiv
      g.blockOfCell_cellPerm g.blockEquiv.injective c
  rw [isHiddenSingle_iff, isHiddenSingle_iff, hblk, isHiddenSingleInUnit_actPuzzle_image]
  cases ht : g.transpose
  · have hr : rowCellsGen 3 (g.cellPerm c).1 = (rowCellsGen 3 c.1).image g.cellPerm := by
      simp only [rowCellsGen_eq_filter]
      exact image_filter_cellPerm g Prod.fst Prod.fst (bandRowEquiv g.bandPerm g.rowInBandPerm)
        (fun x ↦ by simp [g.cellPerm_false ht x.1 x.2])
        (bandRowEquiv g.bandPerm g.rowInBandPerm).injective c
    have hc : colCellsGen 3 (g.cellPerm c).2 = (colCellsGen 3 c.2).image g.cellPerm := by
      simp only [colCellsGen_eq_filter]
      exact image_filter_cellPerm g Prod.snd Prod.snd (bandRowEquiv g.stackPerm g.colInStackPerm)
        (fun x ↦ by simp [g.cellPerm_false ht x.1 x.2])
        (bandRowEquiv g.stackPerm g.colInStackPerm).injective c
    rw [hr, hc, isHiddenSingleInUnit_actPuzzle_image, isHiddenSingleInUnit_actPuzzle_image]
  · have hr : rowCellsGen 3 (g.cellPerm c).1 = (colCellsGen 3 c.2).image g.cellPerm := by
      simp only [rowCellsGen_eq_filter, colCellsGen_eq_filter]
      exact image_filter_cellPerm g Prod.fst Prod.snd (bandRowEquiv g.stackPerm g.colInStackPerm)
        (fun x ↦ by simp [g.cellPerm_true ht x.1 x.2])
        (bandRowEquiv g.stackPerm g.colInStackPerm).injective c
    have hc : colCellsGen 3 (g.cellPerm c).2 = (rowCellsGen 3 c.1).image g.cellPerm := by
      simp only [colCellsGen_eq_filter, rowCellsGen_eq_filter]
      exact image_filter_cellPerm g Prod.snd Prod.fst (bandRowEquiv g.bandPerm g.rowInBandPerm)
        (fun x ↦ by simp [g.cellPerm_true ht x.1 x.2])
        (bandRowEquiv g.bandPerm g.rowInBandPerm).injective c
    rw [hr, hc, isHiddenSingleInUnit_actPuzzle_image, isHiddenSingleInUnit_actPuzzle_image]
    tauto

/-- Single-proposed digits per cell transform equivariantly under `SudokuSymmetry`. -/
theorem cellSingleDigitsGen_actPuzzle (g : SudokuSymmetry) (P : SudokuPuzzle) (c : Cell) :
    cellSingleDigitsGen 3 (g.actPuzzle P) (g.cellPerm c) =
      (cellSingleDigitsGen 3 P c).image g.digitPerm := by
  ext d'
  rw [mem_cellSingleDigitsGen_iff (n := 3), Finset.mem_image]
  constructor
  · intro h
    refine ⟨g.digitPerm.symm d', (mem_cellSingleDigitsGen_iff (n := 3)).mpr ?_,
      g.digitPerm.apply_symm_apply d'⟩
    have h' : IsNakedSingle 3 (g.actPuzzle P) (g.cellPerm c) (g.digitPerm (g.digitPerm.symm d')) ∨
        IsHiddenSingle 3 (g.actPuzzle P) (g.cellPerm c) (g.digitPerm (g.digitPerm.symm d')) := by
      simpa using h
    rwa [isNakedSingle_actPuzzle_iff, isHiddenSingle_actPuzzle_iff] at h'
  · rintro ⟨d, hd, rfl⟩
    rw [isNakedSingle_actPuzzle_iff, isHiddenSingle_actPuzzle_iff]
    exact (mem_cellSingleDigitsGen_iff (n := 3)).mp hd

/-- One synchronous singles round commutes with `SudokuSymmetry.actPuzzle`. -/
theorem singlesRoundStep_actPuzzle (g : SudokuSymmetry) (P : SudokuPuzzle) :
    singlesRoundStep 3 (g.actPuzzle P) = (singlesRoundStep 3 P).map g.actPuzzle := by
  have hcell_card : ∀ c : Cell, (cellSingleDigitsGen 3 (g.actPuzzle P) (g.cellPerm c)).card =
      (cellSingleDigitsGen 3 P c).card := fun c ↦ by
    rw [cellSingleDigitsGen_actPuzzle, Finset.card_image_of_injective _ g.digitPerm.injective]
  have hcell_ne : ∀ c : Cell, (cellSingleDigitsGen 3 (g.actPuzzle P) (g.cellPerm c)).Nonempty ↔
      (cellSingleDigitsGen 3 P c).Nonempty := fun c ↦ by
    rw [cellSingleDigitsGen_actPuzzle, Finset.image_nonempty]
  have hcond_iff :
      ((∀ c : CellGen 3, (cellSingleDigitsGen 3 (g.actPuzzle P) c).card ≤ 1) ∧
       (∃ c : CellGen 3, (cellSingleDigitsGen 3 (g.actPuzzle P) c).Nonempty)) ↔
      ((∀ c : CellGen 3, (cellSingleDigitsGen 3 P c).card ≤ 1) ∧
       (∃ c : CellGen 3, (cellSingleDigitsGen 3 P c).Nonempty)) :=
    (and_congr (g.cellPerm.forall_congr fun c ↦ by rw [hcell_card c])
      (g.cellPerm.exists_congr fun c ↦ (hcell_ne c).symm)).symm
  rw [singlesRoundStep_eq, singlesRoundStep_eq]
  by_cases h : (∀ c : CellGen 3, (cellSingleDigitsGen 3 P c).card ≤ 1) ∧
      (∃ c : CellGen 3, (cellSingleDigitsGen 3 P c).Nonempty)
  · have h' := hcond_iff.mpr h
    rw [ite_eq_left_iff.mpr (fun hn ↦ (hn h').elim), ite_eq_left_iff.mpr (fun hn ↦ (hn h).elim),
      Option.map_some]
    congr 1
    refine Matrix.ext fun i j ↦ ?_
    rw [SudokuSymmetry.actPuzzle_apply]
    dsimp only [Matrix.of_apply]
    set c : Cell := g.cellPerm.symm (i, j)
    have hc_eq : g.cellPerm c = (i, j) := g.cellPerm.apply_symm_apply (i, j)
    have hc_eta : (c.1, c.2) = c := Prod.mk.eta
    by_cases hne : (cellSingleDigitsGen 3 P c).Nonempty
    · obtain ⟨d, hd⟩ := hne
      have hd' : g.digitPerm d ∈ cellSingleDigitsGen 3 (g.actPuzzle P) (i, j) := by
        rw [← hc_eq, cellSingleDigitsGen_actPuzzle]
        exact Finset.mem_image_of_mem _ hd
      rw [hc_eta, proposedDigitAtGen_eq_some_of_singleton (h.1 c) hd,
        proposedDigitAtGen_eq_some_of_singleton (h'.1 (i, j)) hd']
      rfl
    · have hemp : cellSingleDigitsGen 3 P c = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
      have hemp' : cellSingleDigitsGen 3 (g.actPuzzle P) (i, j) = ∅ := by
        rw [← hc_eq, cellSingleDigitsGen_actPuzzle, hemp, Finset.image_empty]
      rw [hc_eta, proposedDigitAtGen_eq_none_iff.mpr hemp,
        proposedDigitAtGen_eq_none_iff.mpr hemp']
      simp [SudokuSymmetry.actPuzzle_apply, c]
  · have h' : ¬ ((∀ c : CellGen 3, (cellSingleDigitsGen 3 (g.actPuzzle P) c).card ≤ 1) ∧
        (∃ c : CellGen 3, (cellSingleDigitsGen 3 (g.actPuzzle P) c).Nonempty)) :=
      fun hp ↦ h (hcond_iff.mp hp)
    rw [ite_eq_right_iff.mpr (fun hp ↦ (h' hp).elim),
      ite_eq_right_iff.mpr (fun hp ↦ (h hp).elim)]
    rfl

/-- Bounded synchronous singles iteration commutes with `SudokuSymmetry.actPuzzle`. -/
theorem singlesRunGen_actPuzzle (g : SudokuSymmetry) :
    ∀ (k : ℕ) (P : SudokuPuzzle), singlesRunGen 3 k (g.actPuzzle P) =
        (g.actPuzzle (singlesRunGen 3 k P).1, (singlesRunGen 3 k P).2)
  | 0, _ => by rw [singlesRunGen_zero_eq, singlesRunGen_zero_eq]
  | k + 1, P => by
    rw [singlesRunGen_succ_eq, singlesRunGen_succ_eq, singlesRoundStep_actPuzzle]
    cases singlesRoundStep 3 P with
    | none => rfl
    | some Q' =>
      simp only [Option.map_some]
      rw [singlesRunGen_actPuzzle g k Q']

/-- Deterministic singles closure commutes with `SudokuSymmetry.actPuzzle`. -/
theorem singlesClosure_actPuzzle (g : SudokuSymmetry) (P : SudokuPuzzle) :
    singlesClosure (g.actPuzzle P) = g.actPuzzle (singlesClosure P) := by
  rw [singlesClosure_def, singlesClosure_def, singlesClosureGen_def, singlesClosureGen_def,
    singlesRunGen_actPuzzle]

/-- Synchronous singles round count is invariant under every `SudokuSymmetry`. -/
theorem singlesRounds_actPuzzle (g : SudokuSymmetry) (P : SudokuPuzzle) :
    singlesRounds (g.actPuzzle P) = singlesRounds P := by
  rw [singlesRounds_def, singlesRounds_def, singlesRoundsGen_def, singlesRoundsGen_def,
    singlesRunGen_actPuzzle]

/-- Unresolved cells transform equivariantly under `SudokuSymmetry`. -/
theorem unresolvedCells_actPuzzle (g : SudokuSymmetry) (P : SudokuPuzzle) :
    unresolvedCells (g.actPuzzle P) = (unresolvedCells P).image g.cellPerm := by
  ext c'
  simp only [mem_unresolvedCells_iff, singlesClosure_actPuzzle,
    SudokuSymmetry.actPuzzle_apply, Option.map_eq_none_iff, Finset.mem_image]
  exact ⟨fun h ↦ ⟨g.cellPerm.symm c', h, Equiv.apply_symm_apply _ _⟩,
    fun ⟨c, hc, hceq⟩ ↦ by simpa [← hceq] using hc⟩

/-- `initialForcedCount` is invariant under every `SudokuSymmetry`. -/
theorem initialForcedCount_actPuzzle (g : SudokuSymmetry) (P : SudokuPuzzle) :
    initialForcedCount (g.actPuzzle P) = initialForcedCount P := by
  rw [initialForcedCount_def, initialForcedCount_def]
  refine card_filter_equiv g.cellPerm.symm
    (fun c' : Cell ↦ (cellSingleDigitsGen 3 (g.actPuzzle P) c').Nonempty)
    (fun c : Cell ↦ (cellSingleDigitsGen 3 P c).Nonempty) fun c' ↦ ?_
  have hc := cellSingleDigitsGen_actPuzzle g P (g.cellPerm.symm c')
  rw [Equiv.apply_symm_apply] at hc
  rw [hc, Finset.image_nonempty]

/-- `newlyFilledCount` is invariant under every `SudokuSymmetry`. -/
theorem newlyFilledCount_actPuzzle (g : SudokuSymmetry) (P : SudokuPuzzle) :
    newlyFilledCount (g.actPuzzle P) = newlyFilledCount P := by
  rw [newlyFilledCount_eq_sub, newlyFilledCount_eq_sub, singlesClosure_actPuzzle,
    g.clueCount_actPuzzle, g.clueCount_actPuzzle]

/-- `unresolvedCount` is invariant under every `SudokuSymmetry`. -/
theorem unresolvedCount_actPuzzle (g : SudokuSymmetry) (P : SudokuPuzzle) :
    unresolvedCount (g.actPuzzle P) = unresolvedCount P := by
  rw [unresolvedCount_def, unresolvedCount_def, unresolvedCells_actPuzzle,
    Finset.card_image_of_injective _ g.cellPerm.injective]

/-- `solvedProportion` is invariant under every `SudokuSymmetry`. -/
theorem solvedProportion_actPuzzle (g : SudokuSymmetry) (P : SudokuPuzzle) :
    solvedProportion (g.actPuzzle P) = solvedProportion P := by
  rw [solvedProportion_def, solvedProportion_def, g.clueCount_actPuzzle,
    newlyFilledCount_actPuzzle]

/-- `remainingCandidateMass` is invariant under every `SudokuSymmetry`. -/
theorem remainingCandidateMass_actPuzzle (g : SudokuSymmetry) (P : SudokuPuzzle) :
    remainingCandidateMass (g.actPuzzle P) = remainingCandidateMass P := by
  rw [remainingCandidateMass_def, remainingCandidateMass_def, unresolvedCells_actPuzzle,
    singlesClosure_actPuzzle, Finset.sum_image (fun a _ b _ h ↦ g.cellPerm.injective h)]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [candidatesGen_actPuzzle, Finset.card_image_of_injective _ g.digitPerm.injective]

/-! #### 1e. Residual graph isomorphism and invariance of the six summaries -/

/-- Vertex bijection between unresolved cells of `P` and `g.actPuzzle P`. -/
def SudokuSymmetry.residualEquiv (g : SudokuSymmetry) (P : SudokuPuzzle) :
    {c : Cell // c ∈ unresolvedCells P} ≃ {c : Cell // c ∈ unresolvedCells (g.actPuzzle P)} where
  toFun u :=
    ⟨g.cellPerm u.1, by rw [unresolvedCells_actPuzzle]; exact Finset.mem_image_of_mem _ u.2⟩
  invFun v := ⟨g.cellPerm.symm v.1, by
    let x := v.1
    have hv : x ∈ unresolvedCells (g.actPuzzle P) := v.2
    rw [unresolvedCells_actPuzzle, Finset.mem_image] at hv
    rcases hv with ⟨c, hc, hceq⟩
    simpa [x, ← hceq] using hc⟩
  left_inv u := Subtype.ext (g.cellPerm.symm_apply_apply u.1)
  right_inv v := Subtype.ext (g.cellPerm.apply_symm_apply v.1)

@[simp, grind =]
lemma SudokuSymmetry.residualEquiv_apply_coe (g : SudokuSymmetry) (P : SudokuPuzzle)
    (u : {c : Cell // c ∈ unresolvedCells P}) : (g.residualEquiv P u).1 = g.cellPerm u.1 := rfl

@[simp, grind =]
lemma SudokuSymmetry.residualEquiv_symm_apply_coe (g : SudokuSymmetry) (P : SudokuPuzzle)
    (v : {c : Cell // c ∈ unresolvedCells (g.actPuzzle P)}) :
    ((g.residualEquiv P).symm v).1 = g.cellPerm.symm v.1 := rfl

/-- Graph isomorphism between `residualGraph P` and `residualGraph (g.actPuzzle P)` induced by
any `SudokuSymmetry`. -/
def SudokuSymmetry.residualIso (g : SudokuSymmetry) (P : SudokuPuzzle) :
    residualGraph P ≃g residualGraph (g.actPuzzle P) where
  toEquiv := g.residualEquiv P
  map_rel_iff' := by
    intro u v
    simp only [residualGraph_adj, ne_eq, Subtype.ext_iff,
      SudokuSymmetry.residualEquiv_apply_coe, g.cellPerm.injective.ne_iff,
      g.shareUnit_cellPerm_iff]

@[simp, grind =]
lemma SudokuSymmetry.residualIso_apply (g : SudokuSymmetry) (P : SudokuPuzzle)
    (u : {c : Cell // c ∈ unresolvedCells P}) : g.residualIso P u = g.residualEquiv P u := rfl

/-- `residualVertexCount` is invariant under every `SudokuSymmetry`. -/
theorem residualVertexCount_actPuzzle (g : SudokuSymmetry) (P : SudokuPuzzle) :
    residualVertexCount (g.actPuzzle P) = residualVertexCount P := by
  rw [residualVertexCount_eq_unresolvedCount, residualVertexCount_eq_unresolvedCount,
    unresolvedCount_actPuzzle]

/-- `residualEdgeCount` is invariant under every `SudokuSymmetry`. -/
theorem residualEdgeCount_actPuzzle (g : SudokuSymmetry) (P : SudokuPuzzle) :
    residualEdgeCount (g.actPuzzle P) = residualEdgeCount P := by
  rw [residualEdgeCount_def, residualEdgeCount_def]
  exact (g.residualIso P).card_edgeFinset_eq.symm

/-- `residualMeanDegree` is invariant under every `SudokuSymmetry`. -/
theorem residualMeanDegree_actPuzzle (g : SudokuSymmetry) (P : SudokuPuzzle) :
    residualMeanDegree (g.actPuzzle P) = residualMeanDegree P := by
  rw [residualMeanDegree_eq_two_mul_edges_div, residualMeanDegree_eq_two_mul_edges_div,
    unresolvedCount_actPuzzle, residualEdgeCount_actPuzzle]

/-- `residualMaxDegree` is invariant under every `SudokuSymmetry`. -/
theorem residualMaxDegree_actPuzzle (g : SudokuSymmetry) (P : SudokuPuzzle) :
    residualMaxDegree (g.actPuzzle P) = residualMaxDegree P := by
  have hdeg : ∀ u : {c : Cell // c ∈ unresolvedCells P},
      (residualGraph (g.actPuzzle P)).degree (g.residualEquiv P u) =
        (residualGraph P).degree u := fun u ↦ by
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
    exact (Fintype.card_congr ((g.residualIso P).mapNeighborSet u)).symm
  rw [residualMaxDegree_def, residualMaxDegree_def]
  refine le_antisymm
    (Finset.sup_le fun v _ ↦ by
      rw [← (g.residualEquiv P).apply_symm_apply v, hdeg]
      exact Finset.le_sup (f := fun w : {c : Cell // c ∈ unresolvedCells P} ↦
        (residualGraph P).degree w) (Finset.mem_univ _))
    (Finset.sup_le fun u _ ↦ by
      rw [← hdeg u]
      exact Finset.le_sup (f := fun w : {c : Cell // c ∈ unresolvedCells (g.actPuzzle P)} ↦
        (residualGraph (g.actPuzzle P)).degree w) (Finset.mem_univ _))

/-- `residualComponentCount` is invariant under every `SudokuSymmetry`. -/
theorem residualComponentCount_actPuzzle (g : SudokuSymmetry) (P : SudokuPuzzle) :
    residualComponentCount (g.actPuzzle P) = residualComponentCount P := by
  rw [residualComponentCount_def, residualComponentCount_def]
  exact (Nat.card_congr (g.residualIso P).connectedComponentEquiv).symm

/-- `residualLargestComponent` is invariant under every `SudokuSymmetry`. -/
theorem residualLargestComponent_actPuzzle (g : SudokuSymmetry) (P : SudokuPuzzle) :
    residualLargestComponent (g.actPuzzle P) = residualLargestComponent P := by
  have hsupp : ∀ u : {c : Cell // c ∈ unresolvedCells P},
      Nat.card ((residualGraph (g.actPuzzle P)).connectedComponentMk
        (g.residualEquiv P u)).supp =
      Nat.card ((residualGraph P).connectedComponentMk u).supp := by
    intro u
    let C := (residualGraph P).connectedComponentMk u
    have hmap : (g.residualIso P).connectedComponentEquiv C =
        (residualGraph (g.actPuzzle P)).connectedComponentMk (g.residualEquiv P u) := by
      rw [SimpleGraph.Iso.connectedComponentEquiv_apply]
      rfl
    rw [← hmap]
    exact (Nat.card_congr (SimpleGraph.ConnectedComponent.isoEquivSupp (g.residualIso P) C)).symm
  rw [residualLargestComponent_def, residualLargestComponent_def]
  refine le_antisymm
    (Finset.sup_le fun v _ ↦ by
      rw [← (g.residualEquiv P).apply_symm_apply v, hsupp]
      exact Finset.le_sup (f := fun w : {c : Cell // c ∈ unresolvedCells P} ↦
        Nat.card ((residualGraph P).connectedComponentMk w).supp) (Finset.mem_univ _))
    (Finset.sup_le fun u _ ↦ by
      rw [← hsupp u]
      exact Finset.le_sup (f := fun w : {c : Cell // c ∈ unresolvedCells (g.actPuzzle P)} ↦
        Nat.card ((residualGraph (g.actPuzzle P)).connectedComponentMk w).supp)
        (Finset.mem_univ _))

/-! #### 1f. Assignment model equivariance -/

/-- Action of a `SudokuSymmetry` on an assignment tensor `x : AssignmentVar`. -/
def SudokuSymmetry.actAssignment (g : SudokuSymmetry) (x : AssignmentVar) : AssignmentVar :=
  fun i j k ↦ let rc := g.cellPerm.symm (i, j); x rc.1 rc.2 (g.digitPerm.symm k)

lemma SudokuSymmetry.actAssignment_def (g : SudokuSymmetry) (x : AssignmentVar) :
    g.actAssignment x = fun i j k ↦
      let rc := g.cellPerm.symm (i, j); x rc.1 rc.2 (g.digitPerm.symm k) := rfl

@[simp, grind =]
lemma SudokuSymmetry.actAssignment_apply (g : SudokuSymmetry) (x : AssignmentVar)
    (i j k : Fin 9) :
    g.actAssignment x i j k =
      x (g.cellPerm.symm (i, j)).1 (g.cellPerm.symm (i, j)).2 (g.digitPerm.symm k) := rfl

/-- `SudokuSymmetry.actAssignment` agrees with `SudokuSymmetry.actGrid` via `assignmentOfGrid`. -/
theorem SudokuSymmetry.actAssignment_ofGrid (g : SudokuSymmetry) (z : SudokuGrid) :
    g.actAssignment (assignmentOfGrid z) = assignmentOfGrid (g.actGrid z) := by
  funext i j k
  rw [SudokuSymmetry.actAssignment_apply, assignmentOfGrid_apply,
    assignmentOfGrid_apply, SudokuSymmetry.actGrid_apply]
  by_cases h : z (g.cellPerm.symm (i, j)).1 (g.cellPerm.symm (i, j)).2 = g.digitPerm.symm k
  · simp [h]
  · have h' : g.digitPerm (z (g.cellPerm.symm (i, j)).1 (g.cellPerm.symm (i, j)).2) ≠ k :=
      fun hp ↦ h (g.digitPerm.eq_symm_apply.mpr hp)
    simp [h, h']

/-- `IsBinaryVar` is invariant under `SudokuSymmetry.actAssignment`. -/
theorem SudokuSymmetry.isBinaryVar_actAssignment_iff (g : SudokuSymmetry) (x : AssignmentVar) :
    IsBinaryVar (g.actAssignment x) ↔ IsBinaryVar x := by
  simp only [isBinaryVar_iff, SudokuSymmetry.actAssignment_apply]
  refine ⟨fun h i j k ↦ ?_, fun h i j k ↦ h _ _ _⟩
  simpa using h (g.cellPerm (i, j)).1 (g.cellPerm (i, j)).2 (g.digitPerm k)

private lemma sum_subblock_eq_filter_block (x : AssignmentVar) (a b : Fin 3) (k : Fin 9) :
    (∑ p : Fin 3 × Fin 3,
      x (Matrix.sudokuBlockEquiv 3 (a, p.1)) (Matrix.sudokuBlockEquiv 3 (b, p.2)) k) =
    ∑ c ∈ Finset.univ.filter (fun c : Cell ↦ blockOfCell c = (a, b)), x c.1 c.2 k := by
  refine Eq.symm (Finset.sum_bij (fun c _ ↦ (((Matrix.sudokuBlockEquiv 3).symm c.1).2,
      ((Matrix.sudokuBlockEquiv 3).symm c.2).2)) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_)
  · intro c₁ hc₁ c₂ hc₂ heq
    rw [Finset.mem_filter, blockOfCell_def] at hc₁ hc₂
    have h1 := Prod.ext ((Prod.mk.inj hc₁.2).1.trans (Prod.mk.inj hc₂.2).1.symm)
      (Prod.mk.inj heq).1
    have h2 := Prod.ext ((Prod.mk.inj hc₁.2).2.trans (Prod.mk.inj hc₂.2).2.symm)
      (Prod.mk.inj heq).2
    exact Prod.ext ((Matrix.sudokuBlockEquiv 3).symm.injective h1)
      ((Matrix.sudokuBlockEquiv 3).symm.injective h2)
  · intro p _
    exact ⟨(Matrix.sudokuBlockEquiv 3 (a, p.1), Matrix.sudokuBlockEquiv 3 (b, p.2)),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, blockOfCell_sudokuBlockEquiv a p.1 b p.2⟩,
      by simp⟩
  · intro c hc
    rw [Finset.mem_filter, blockOfCell_def] at hc
    rcases Prod.mk.inj hc.2 with ⟨ha, hb⟩
    have h1 : Matrix.sudokuBlockEquiv 3 (a, ((Matrix.sudokuBlockEquiv 3).symm c.1).2) = c.1 := by
      rw [← ha]
      exact (Matrix.sudokuBlockEquiv 3).apply_symm_apply c.1
    have h2 : Matrix.sudokuBlockEquiv 3 (b, ((Matrix.sudokuBlockEquiv 3).symm c.2).2) = c.2 := by
      rw [← hb]
      exact (Matrix.sudokuBlockEquiv 3).apply_symm_apply c.2
    rw [h1, h2]

private lemma sum_block_actAssignment (g : SudokuSymmetry) (x : AssignmentVar)
    (a b : Fin 3) (k : Fin 9) :
    (∑ p : Fin 3 × Fin 3,
      g.actAssignment x (Matrix.sudokuBlockEquiv 3 (a, p.1))
        (Matrix.sudokuBlockEquiv 3 (b, p.2)) k) =
    ∑ p : Fin 3 × Fin 3,
      x (Matrix.sudokuBlockEquiv 3 ((g.blockEquiv.symm (a, b)).1, p.1))
        (Matrix.sudokuBlockEquiv 3 ((g.blockEquiv.symm (a, b)).2, p.2)) (g.digitPerm.symm k) := by
  rw [sum_subblock_eq_filter_block, sum_subblock_eq_filter_block]
  refine Finset.sum_bij (fun c _ ↦ g.cellPerm.symm c) (fun c hc ↦ ?_)
    (fun _ _ _ _ h ↦ g.cellPerm.symm.injective h) (fun c' hc' ↦ ?_) (fun c _ ↦ rfl)
  · rw [Finset.mem_filter] at hc ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have hblk := g.blockOfCell_cellPerm (g.cellPerm.symm c)
    rw [Equiv.apply_symm_apply, hc.2] at hblk
    exact (g.blockEquiv.eq_symm_apply.mpr hblk.symm).trans Prod.mk.eta.symm
  · rw [Finset.mem_filter] at hc'
    refine ⟨g.cellPerm c', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩,
      g.cellPerm.symm_apply_apply c'⟩
    have heta : ((g.blockEquiv.symm (a, b)).1, (g.blockEquiv.symm (a, b)).2) =
        g.blockEquiv.symm (a, b) := Prod.mk.eta
    rw [g.blockOfCell_cellPerm, hc'.2, heta, Equiv.apply_symm_apply]

private lemma forall_sum_eq_one_iff {α β : Type*} [Fintype β] (eα : Equiv.Perm α)
    (eβ : Equiv.Perm β) (f g : α → β → ℝ)
    (hfg : ∀ a b, f a b = g (eα.symm a) (eβ.symm b)) :
    (∀ a, ∑ b : β, f a b = 1) ↔ (∀ a, ∑ b : β, g a b = 1) := by
  have hsum : ∀ a, ∑ b : β, f a b = ∑ b : β, g (eα.symm a) b := fun a ↦ by
    simp_rw [hfg a]
    exact Equiv.sum_comp eβ.symm (g (eα.symm a))
  simp_rw [hsum]
  exact ⟨fun h a ↦ by simpa using h (eα a), fun h a ↦ h (eα.symm a)⟩

/-- `AssignmentSatisfiesSudoku` is invariant under `SudokuSymmetry.actAssignment`. -/
theorem SudokuSymmetry.assignmentSatisfiesSudoku_actAssignment_iff (g : SudokuSymmetry)
    (x : AssignmentVar) :
    AssignmentSatisfiesSudoku (g.actAssignment x) ↔ AssignmentSatisfiesSudoku x := by
  rw [assignmentSatisfiesSudoku_iff, assignmentSatisfiesSudoku_iff]
  let rPerm := bandRowEquiv g.bandPerm g.rowInBandPerm
  let cPerm := bandRowEquiv g.stackPerm g.colInStackPerm
  have hcell_iff : (∀ i j : Fin 9, ∑ k : Fin 9, g.actAssignment x i j k = 1) ↔
      (∀ i j : Fin 9, ∑ k : Fin 9, x i j k = 1) := by
    simpa [Prod.forall] using forall_sum_eq_one_iff g.cellPerm g.digitPerm
      (fun (c : Cell) k ↦ g.actAssignment x c.1 c.2 k) (fun (c : Cell) k ↦ x c.1 c.2 k)
      (fun _ _ ↦ rfl)
  have hblk_iff :
      (∀ a b : Fin 3, ∀ k : Fin 9, ∑ p : Fin 3 × Fin 3,
        g.actAssignment x (Matrix.sudokuBlockEquiv 3 (a, p.1))
          (Matrix.sudokuBlockEquiv 3 (b, p.2)) k = 1) ↔
      (∀ a b : Fin 3, ∀ k : Fin 9, ∑ p : Fin 3 × Fin 3,
        x (Matrix.sudokuBlockEquiv 3 (a, p.1)) (Matrix.sudokuBlockEquiv 3 (b, p.2)) k = 1) := by
    simp_rw [sum_block_actAssignment g x]
    refine ⟨fun h a b k ↦ ?_, fun h a b k ↦ h _ _ _⟩
    simpa using h (g.blockEquiv (a, b)).1 (g.blockEquiv (a, b)).2 (g.digitPerm k)
  cases ht : g.transpose
  · have hcol_iff : (∀ j k : Fin 9, ∑ i : Fin 9, g.actAssignment x i j k = 1) ↔
        (∀ j k : Fin 9, ∑ i : Fin 9, x i j k = 1) := by
      simpa [Prod.forall] using forall_sum_eq_one_iff (cPerm.prodCongr g.digitPerm) rPerm
        (fun (jk : Fin 9 × Fin 9) i ↦ g.actAssignment x i jk.1 jk.2)
        (fun (jk : Fin 9 × Fin 9) i ↦ x i jk.1 jk.2) (fun ⟨j, k⟩ i ↦ by
          simp [SudokuSymmetry.actAssignment_apply, g.cellPerm_symm_false ht, rPerm, cPerm])
    have hrow_iff : (∀ i k : Fin 9, ∑ j : Fin 9, g.actAssignment x i j k = 1) ↔
        (∀ i k : Fin 9, ∑ j : Fin 9, x i j k = 1) := by
      simpa [Prod.forall] using forall_sum_eq_one_iff (rPerm.prodCongr g.digitPerm) cPerm
        (fun (ik : Fin 9 × Fin 9) j ↦ g.actAssignment x ik.1 j ik.2)
        (fun (ik : Fin 9 × Fin 9) j ↦ x ik.1 j ik.2) (fun ⟨i, k⟩ j ↦ by
          simp [SudokuSymmetry.actAssignment_apply, g.cellPerm_symm_false ht, rPerm, cPerm])
    exact and_congr hcol_iff (and_congr hrow_iff (and_congr hblk_iff hcell_iff))
  · have hcol_iff : (∀ j k : Fin 9, ∑ i : Fin 9, g.actAssignment x i j k = 1) ↔
        (∀ i k : Fin 9, ∑ j : Fin 9, x i j k = 1) := by
      simpa [Prod.forall] using forall_sum_eq_one_iff (rPerm.prodCongr g.digitPerm) cPerm
        (fun (jk : Fin 9 × Fin 9) i ↦ g.actAssignment x i jk.1 jk.2)
        (fun (ik : Fin 9 × Fin 9) j ↦ x ik.1 j ik.2) (fun ⟨j, k⟩ i ↦ by
          simp [SudokuSymmetry.actAssignment_apply, g.cellPerm_symm_true ht, rPerm, cPerm])
    have hrow_iff : (∀ i k : Fin 9, ∑ j : Fin 9, g.actAssignment x i j k = 1) ↔
        (∀ j k : Fin 9, ∑ i : Fin 9, x i j k = 1) := by
      simpa [Prod.forall] using forall_sum_eq_one_iff (cPerm.prodCongr g.digitPerm) rPerm
        (fun (ik : Fin 9 × Fin 9) j ↦ g.actAssignment x ik.1 j ik.2)
        (fun (jk : Fin 9 × Fin 9) i ↦ x i jk.1 jk.2) (fun ⟨i, k⟩ j ↦ by
          simp [SudokuSymmetry.actAssignment_apply, g.cellPerm_symm_true ht, rPerm, cPerm])
    exact ⟨fun ⟨hc, hr, hb, hcell⟩ ↦
        ⟨hrow_iff.mp hr, hcol_iff.mp hc, hblk_iff.mp hb, hcell_iff.mp hcell⟩,
      fun ⟨hc, hr, hb, hcell⟩ ↦
        ⟨hcol_iff.mpr hr, hrow_iff.mpr hc, hblk_iff.mpr hb, hcell_iff.mpr hcell⟩⟩

/-- `AssignmentSatisfiesClues` is equivariant under `SudokuSymmetry`. -/
theorem SudokuSymmetry.assignmentSatisfiesClues_actAssignment_iff (g : SudokuSymmetry)
    (P : SudokuPuzzle) (x : AssignmentVar) :
    AssignmentSatisfiesClues (g.actPuzzle P) (g.actAssignment x) ↔
      AssignmentSatisfiesClues P x := by
  simp only [assignmentSatisfiesClues_iff, SudokuSymmetry.actPuzzle_apply,
    SudokuSymmetry.actAssignment_apply, Option.map_eq_some_iff]
  constructor
  · intro h i j d hp
    simpa using h (g.cellPerm (i, j)).1 (g.cellPerm (i, j)).2 (g.digitPerm d)
      ⟨d, by simpa using hp, rfl⟩
  · rintro h i j d ⟨d', hd', rfl⟩
    simpa using h _ _ d' hd'

/-- `AssignmentFeasible` is equivariant under `SudokuSymmetry`. -/
theorem SudokuSymmetry.assignmentFeasible_actPuzzle_iff (g : SudokuSymmetry)
    (P : SudokuPuzzle) (x : AssignmentVar) :
    AssignmentFeasible (g.actPuzzle P) (g.actAssignment x) ↔ AssignmentFeasible P x := by
  simp only [assignmentFeasible_iff, g.isBinaryVar_actAssignment_iff,
    g.assignmentSatisfiesSudoku_actAssignment_iff,
    g.assignmentSatisfiesClues_actAssignment_iff]

/-- `AssignmentLPFeasible` is equivariant under `SudokuSymmetry`. -/
theorem SudokuSymmetry.assignmentLPFeasible_actPuzzle_iff (g : SudokuSymmetry)
    (P : SudokuPuzzle) (x : AssignmentVar) :
    AssignmentLPFeasible (g.actPuzzle P) (g.actAssignment x) ↔ AssignmentLPFeasible P x := by
  rw [assignmentLPFeasible_iff, assignmentLPFeasible_iff,
    g.assignmentSatisfiesSudoku_actAssignment_iff,
    g.assignmentSatisfiesClues_actAssignment_iff]
  refine and_congr ⟨fun h i j k ↦ ?_, fun h i j k ↦ h _ _ _⟩ Iff.rfl
  simpa [SudokuSymmetry.actAssignment_apply] using
    h (g.cellPerm (i, j)).1 (g.cellPerm (i, j)).2 (g.digitPerm k)

/-- `assignmentAgreeSum` is invariant under simultaneous `SudokuSymmetry` action on `zbar` and
`x`. -/
theorem SudokuSymmetry.assignmentAgreeSum_actGrid_actAssignment (g : SudokuSymmetry)
    (zbar : SudokuGrid) (x : AssignmentVar) :
    assignmentAgreeSum (g.actGrid zbar) (g.actAssignment x) = assignmentAgreeSum zbar x := by
  rw [assignmentAgreeSum_def, assignmentAgreeSum_def,
    ← Equiv.sum_comp g.cellPerm.symm (fun c ↦ x c.1 c.2 (zbar c.1 c.2))]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  simp only [SudokuSymmetry.actAssignment_apply, SudokuSymmetry.actGrid_apply,
    Equiv.symm_apply_apply]

/-- `AssignmentExclusionFeasible` is equivariant under `SudokuSymmetry`. -/
theorem SudokuSymmetry.assignmentExclusionFeasible_actPuzzle_iff (g : SudokuSymmetry)
    (P : SudokuPuzzle) (zbar : SudokuGrid) (x : AssignmentVar) :
    AssignmentExclusionFeasible (g.actPuzzle P) (g.actGrid zbar) (g.actAssignment x) ↔
      AssignmentExclusionFeasible P zbar x := by
  rw [assignmentExclusionFeasible_iff, assignmentExclusionFeasible_iff,
    g.assignmentFeasible_actPuzzle_iff, g.assignmentAgreeSum_actGrid_actAssignment]

/-! ### 2. Pure digit relabeling and raw natural non-invariance -/

/-- Pure digit-relabeling symmetry fixing all rows, columns, and blocks. -/
def digitRelabelSymm (σ : Equiv.Perm Digit) : SudokuSymmetry where
  transpose := false
  bandPerm := Equiv.refl _
  rowInBandPerm := fun _ ↦ Equiv.refl _
  stackPerm := Equiv.refl _
  colInStackPerm := fun _ ↦ Equiv.refl _
  digitPerm := σ

lemma digitRelabelSymm_def (σ : Equiv.Perm Digit) : digitRelabelSymm σ =
    ⟨false, Equiv.refl _, fun _ ↦ Equiv.refl _, Equiv.refl _, fun _ ↦ Equiv.refl _, σ⟩ := rfl

@[simp, grind =]
lemma digitRelabelSymm_transpose (σ : Equiv.Perm Digit) :
    (digitRelabelSymm σ).transpose = false := rfl

@[simp, grind =]
lemma digitRelabelSymm_digitPerm (σ : Equiv.Perm Digit) :
    (digitRelabelSymm σ).digitPerm = σ := rfl

private lemma bandRowEquiv_refl :
    bandRowEquiv (Equiv.refl (Fin 3)) (fun _ ↦ Equiv.refl (Fin 3)) = Equiv.refl (Fin 9) := by
  ext i
  obtain ⟨⟨k, i'⟩, rfl⟩ := (Matrix.sudokuBlockEquiv 3).surjective i
  rw [bandRowEquiv_apply]
  rfl

@[simp, grind =]
lemma digitRelabelSymm_cellPerm (σ : Equiv.Perm Digit) :
    (digitRelabelSymm σ).cellPerm = Equiv.refl Cell := by
  refine Equiv.ext fun ⟨i, j⟩ ↦ ?_
  rw [(digitRelabelSymm σ).cellPerm_false (digitRelabelSymm_transpose σ)]
  simp only [digitRelabelSymm_def, bandRowEquiv_refl, Equiv.refl_apply]

@[simp, grind =]
lemma digitRelabelSymm_blockEquiv (σ : Equiv.Perm Digit) :
    (digitRelabelSymm σ).blockEquiv = Equiv.refl (Fin 3 × Fin 3) := by
  refine Equiv.ext fun ⟨k, l⟩ ↦ ?_
  rw [SudokuSymmetry.blockEquiv_def]
  simp [digitRelabelSymm_def]

/-- Consistent digit relabeling of a partial puzzle `P` by `σ : Equiv.Perm Digit`. -/
def sudokuPuzzleRelabel (σ : Equiv.Perm Digit) (P : SudokuPuzzle) : SudokuPuzzle :=
  Matrix.of fun i j ↦ (P i j).map σ

lemma sudokuPuzzleRelabel_def (σ : Equiv.Perm Digit) (P : SudokuPuzzle) :
    sudokuPuzzleRelabel σ P = Matrix.of fun i j ↦ (P i j).map σ := rfl

@[simp, grind =]
lemma sudokuPuzzleRelabel_apply (σ : Equiv.Perm Digit) (P : SudokuPuzzle) (i j : Fin 9) :
    sudokuPuzzleRelabel σ P i j = (P i j).map σ := rfl

/-- On completed grids, `digitRelabelSymm σ` agrees with `Matrix.sudokuSymbolRelabel σ`. -/
theorem digitRelabelSymm_actGrid (σ : Equiv.Perm Digit) (z : SudokuGrid) :
    (digitRelabelSymm σ).actGrid z = Matrix.sudokuSymbolRelabel σ z := by
  ext i j
  simp [SudokuSymmetry.actGrid_apply]

/-- On puzzles, `digitRelabelSymm σ` agrees with `sudokuPuzzleRelabel σ`. -/
theorem digitRelabelSymm_actPuzzle (σ : Equiv.Perm Digit) (P : SudokuPuzzle) :
    (digitRelabelSymm σ).actPuzzle P = sudokuPuzzleRelabel σ P := by
  ext i j
  simp [SudokuSymmetry.actPuzzle_apply]

/-- Pure digit relabeling preserves `rowClueCounts` pointwise. -/
theorem rowClueCounts_sudokuPuzzleRelabel (σ : Equiv.Perm Digit) (P : SudokuPuzzle) :
    rowClueCounts (sudokuPuzzleRelabel σ P) = rowClueCounts P := by
  rw [← digitRelabelSymm_actPuzzle,
    rowClueCounts_actPuzzle_false (digitRelabelSymm σ) P (digitRelabelSymm_transpose σ)]
  funext i
  simp [digitRelabelSymm_def, bandRowEquiv_refl]

/-- Pure digit relabeling preserves `colClueCounts` pointwise. -/
theorem colClueCounts_sudokuPuzzleRelabel (σ : Equiv.Perm Digit) (P : SudokuPuzzle) :
    colClueCounts (sudokuPuzzleRelabel σ P) = colClueCounts P := by
  rw [← digitRelabelSymm_actPuzzle,
    colClueCounts_actPuzzle_false (digitRelabelSymm σ) P (digitRelabelSymm_transpose σ)]
  funext j
  simp [digitRelabelSymm_def, bandRowEquiv_refl]

/-- Pure digit relabeling preserves `blockClueCounts` pointwise. -/
theorem blockClueCounts_sudokuPuzzleRelabel (σ : Equiv.Perm Digit) (P : SudokuPuzzle) :
    blockClueCounts (sudokuPuzzleRelabel σ P) = blockClueCounts P := by
  rw [← digitRelabelSymm_actPuzzle, blockClueCounts_actPuzzle (digitRelabelSymm σ) P]
  funext t
  simp [SudokuSymmetry.blockIndexEquiv_def]

/-- Pure digit relabeling permutes `digitClueCounts` via `σ.symm`. -/
theorem digitClueCounts_sudokuPuzzleRelabel (σ : Equiv.Perm Digit) (P : SudokuPuzzle) :
    digitClueCounts (sudokuPuzzleRelabel σ P) = digitClueCounts P ∘ σ.symm := by
  rw [← digitRelabelSymm_actPuzzle, digitClueCounts_actPuzzle (digitRelabelSymm σ) P]
  rfl

private lemma canonicalGrid_0_0_eq : canonicalGrid 0 0 = 0 := by
  have h0 : (0 : Fin 9) = Matrix.sudokuBlockEquiv 3 (0, 0) := by ext; rfl
  rw [h0, canonicalGrid_apply, Matrix.cyclicSudokuMatrix_apply]
  ext
  simp

private lemma canonicalGrid_0_1_eq : canonicalGrid 0 1 = 1 := by
  have h0 : (0 : Fin 9) = Matrix.sudokuBlockEquiv 3 (0, 0) := by ext; rfl
  have h1 : (1 : Fin 9) = Matrix.sudokuBlockEquiv 3 (0, 1) := by ext; rfl
  rw [h0, h1, canonicalGrid_apply, Matrix.cyclicSudokuMatrix_apply]
  ext
  rw [Matrix.sudokuBlockEquiv_apply_val]
  decide

/-- Consistent digit relabeling does not preserve `naturalOrderOfGrid` on `rowPairs`. -/
theorem naturalOrderOfGrid_not_relabel_invariant :
    ∃ (z : SudokuGrid) (σ : Equiv.Perm Digit) (e : Cell × Cell),
      e ∈ rowPairs ∧
      naturalOrderOfGrid (Matrix.sudokuSymbolRelabel σ z) e ≠ naturalOrderOfGrid z e := by
  refine ⟨canonicalGrid, Equiv.swap (0 : Digit) 1, ((0, 0), (0, 1)), ?_, ?_⟩
  · rw [mem_rowPairs_iff, cellOrderLt_def]
    exact ⟨by decide, rfl⟩
  · simp only [naturalOrderOfGrid_apply, Matrix.sudokuSymbolRelabel_apply,
      canonicalGrid_0_0_eq, canonicalGrid_0_1_eq, Equiv.swap_apply_left, Equiv.swap_apply_right]
    norm_num

/-- Consistent digit relabeling changes absolute pairwise cell differences `|z_u - z_v|` in the
raw natural formulation even on completed Sudoku grids. -/
theorem naturalPairDiff_not_relabel_invariant :
    ∃ (z : SudokuGrid) (σ : Equiv.Perm Digit),
      IsCompletedGrid z ∧
      |naturalCellValOfGrid (Matrix.sudokuSymbolRelabel σ z) 0 0 -
          naturalCellValOfGrid (Matrix.sudokuSymbolRelabel σ z) 0 1| ≠
        |naturalCellValOfGrid z 0 0 - naturalCellValOfGrid z 0 1| := by
  refine ⟨canonicalGrid, Equiv.swap (1 : Digit) 8, isCompletedGrid_canonicalGrid, ?_⟩
  have hs0 : Equiv.swap (1 : Digit) 8 0 = 0 := by decide
  have hs1 : Equiv.swap (1 : Digit) 8 1 = 8 := by decide
  simp only [naturalCellValOfGrid_apply, Matrix.sudokuSymbolRelabel_apply,
    canonicalGrid_0_0_eq, canonicalGrid_0_1_eq, hs0, hs1]
  norm_num

/-- Concrete witness showing that consistent digit relabeling (`Equiv.swap 1 8` on
`canonicalGrid`) simultaneously alters the big-`M = 9` slacks in `NaturalPairConstraints`, the
continuous LP relaxation ordering `y = (8 - Δ) / 16`, the `NaturalCellWitnessConstraints`
big-`M` coefficients `(10 - zbar)`, and the `RowRankConstraints` values. -/
theorem naturalFormulation_lpCoefficients_not_relabel_invariant :
    ∃ (z : SudokuGrid) (σ : Equiv.Perm Digit) (e : Cell × Cell),
      IsCompletedGrid z ∧ e ∈ rowPairs ∧
      let z' := Matrix.sudokuSymbolRelabel σ z
      let vz := naturalCellValOfGrid z; let vz' := naturalCellValOfGrid z'
      let yz := naturalOrderOfGrid z; let yz' := naturalOrderOfGrid z'
      ((vz' e.2.1 e.2.2 - vz' e.1.1 e.1.2 - (1 - 9 * (1 - yz' e))) ≠
        (vz e.2.1 e.2.2 - vz e.1.1 e.1.2 - (1 - 9 * (1 - yz e)))) ∧
      ((8 - (vz' e.1.1 e.1.2 - vz' e.2.1 e.2.2)) / 16 ≠
        (8 - (vz e.1.1 e.1.2 - vz e.2.1 e.2.2)) / 16) ∧
      ((10 - vz' 0 1) ≠ (10 - vz 0 1)) ∧
      ((1 + (∑ t ∈ Finset.univ.filter (· < (1 : Fin 9)), yz' ((0, t), (0, 1))) +
          (∑ t ∈ Finset.univ.filter ((1 : Fin 9) < ·), (1 - yz' ((0, 1), (0, t))))) ≠
        (1 + (∑ t ∈ Finset.univ.filter (· < (1 : Fin 9)), yz ((0, t), (0, 1))) +
          (∑ t ∈ Finset.univ.filter ((1 : Fin 9) < ·), (1 - yz ((0, 1), (0, t)))))) := by
  let z := canonicalGrid
  let σ : Equiv.Perm Digit := Equiv.swap (1 : Digit) 8
  let z' := Matrix.sudokuSymbolRelabel σ z
  have hz' : IsCompletedGrid z' :=
    (isCompletedGrid_iff _).mpr
      ((Matrix.isSudokuMatrixFinSq_sudokuSymbolRelabel_iff (n := 3) σ).mpr
        isCompletedGrid_canonicalGrid)
  have hs0 : σ 0 = 0 := by decide
  have hs1 : σ 1 = 8 := by decide
  have hrank := isCompletedGrid_canonicalGrid.rowRankConstraints 0 1
  have hrank' := hz'.rowRankConstraints 0 1
  refine ⟨z, σ, ((0, 0), (0, 1)), isCompletedGrid_canonicalGrid, ?_, ?_⟩
  · rw [mem_rowPairs_iff, cellOrderLt_def]
    exact ⟨by decide, rfl⟩
  · dsimp only
    rw [← hrank, ← hrank']
    simp only [z', z, naturalCellValOfGrid_apply, naturalOrderOfGrid_apply,
      Matrix.sudokuSymbolRelabel_apply, canonicalGrid_0_0_eq, canonicalGrid_0_1_eq, hs0, hs1]
    norm_num

/-- Despite changing raw LP coefficients and ordering variables, any `SudokuSymmetry` (and in
particular any digit relabeling) preserves the integer solution set of the natural completion
formulation equivariantly. -/
theorem naturalFormulation_preserves_solutions_under_relabel (g : SudokuSymmetry)
    (P : SudokuPuzzle) (z : SudokuGrid) :
    (∃ y : PairOrderVar,
      NaturalCompletionFeasible (g.actPuzzle P) (naturalCellValOfGrid (g.actGrid z)) y) ↔
    (∃ y : PairOrderVar,
      NaturalCompletionFeasible P (naturalCellValOfGrid z) y) := by
  rw [exists_naturalOrder_naturalCompletionFeasible,
    exists_naturalOrder_naturalCompletionFeasible]
  constructor
  · rintro ⟨w, hw, heq⟩
    have hweq : w = g.actGrid z := naturalCellValOfGrid_injective heq.symm
    rw [hweq] at hw
    exact ⟨z, (g.isCompletion_actPuzzle_actGrid_iff P z).mp hw, rfl⟩
  · rintro ⟨w, hw, heq⟩
    have hweq : w = z := naturalCellValOfGrid_injective heq.symm
    rw [hweq] at hw
    exact ⟨g.actGrid z, (g.isCompletion_actPuzzle_actGrid_iff P z).mpr hw, rfl⟩

/-- Explicit bijection between natural completion integer solutions of `P` and `g.actPuzzle P`.
-/
noncomputable def naturalCompletionFeasible_equiv_actPuzzle (g : SudokuSymmetry)
    (P : SudokuPuzzle) :
    {z : NaturalCellVar // ∃ y : PairOrderVar, NaturalCompletionFeasible P z y} ≃
      {z : NaturalCellVar //
        ∃ y : PairOrderVar, NaturalCompletionFeasible (g.actPuzzle P) z y} :=
  let completionEquiv :
      {z : SudokuGrid // IsCompletion P z} ≃
        {z' : SudokuGrid // IsCompletion (g.actPuzzle P) z'} :=
    { toFun := fun ⟨z, hz⟩ ↦ ⟨g.actGrid z, (g.isCompletion_actPuzzle_actGrid_iff P z).mpr hz⟩
      invFun := fun ⟨z', hz'⟩ ↦
        ⟨g.actGridEquiv.symm z',
          (g.isCompletion_actPuzzle_actGrid_iff P _).mp
            (by change IsCompletion (g.actPuzzle P) (g.actGridEquiv (g.actGridEquiv.symm z'))
                rw [g.actGridEquiv.apply_symm_apply z']
                exact hz')⟩
      left_inv := fun ⟨z, _⟩ ↦ Subtype.ext (g.actGridEquiv.left_inv z)
      right_inv := fun ⟨z', _⟩ ↦ Subtype.ext (g.actGridEquiv.right_inv z') }
  (naturalCompletionFeasible_equiv_isCompletion P).trans
    (completionEquiv.trans (naturalCompletionFeasible_equiv_isCompletion (g.actPuzzle P)).symm)

private lemma naturalExclusion_iff_completion_ne (P : SudokuPuzzle) (zbar z : SudokuGrid)
    (Q : SudokuGrid → PairOrderVar → Prop)
    (hQ : ∀ y : PairOrderVar,
      NaturalCompletionFeasible P (naturalCellValOfGrid z) y → (Q zbar y ↔ z ≠ zbar)) :
    (∃ y : PairOrderVar,
      NaturalCompletionFeasible P (naturalCellValOfGrid z) y ∧ Q zbar y) ↔
    (IsCompletion P z ∧ z ≠ zbar) := by
  constructor
  · rintro ⟨y, hfeas, hq⟩
    exact ⟨((naturalCompletionFeasible_iff_isCompletion P z y).mp hfeas).1, (hQ y hfeas).mp hq⟩
  · rintro ⟨hc, hne⟩
    have hfeas : NaturalCompletionFeasible P (naturalCellValOfGrid z) (naturalOrderOfGrid z) :=
      (naturalCompletionFeasible_iff_isCompletion P z _).mpr ⟨hc, fun _ _ ↦ rfl⟩
    exact ⟨naturalOrderOfGrid z, hfeas, (hQ (naturalOrderOfGrid z) hfeas).mpr hne⟩

/-- Integer solution sets of all three natural uniqueness-exclusion formulations (cell-witness,
row-order, and full-order) are equivariant under every `SudokuSymmetry`. -/
theorem naturalExclusion_preserves_solutions_under_symm (g : SudokuSymmetry)
    (P : SudokuPuzzle) {zbar : SudokuGrid} (hzbar : IsCompletedGrid zbar) (z : SudokuGrid) :
    ((∃ y d, NaturalCellWitnessFeasible (g.actPuzzle P) (g.actGrid zbar)
        (naturalCellValOfGrid (g.actGrid z)) y d) ↔
      (∃ y d, NaturalCellWitnessFeasible P zbar (naturalCellValOfGrid z) y d)) ∧
    ((∃ y, NaturalCompletionFeasible (g.actPuzzle P) (naturalCellValOfGrid (g.actGrid z)) y ∧
        RowOrderExclusion (g.actGrid zbar) y) ↔
      (∃ y, NaturalCompletionFeasible P (naturalCellValOfGrid z) y ∧
        RowOrderExclusion zbar y)) ∧
    ((∃ y, NaturalCompletionFeasible (g.actPuzzle P) (naturalCellValOfGrid (g.actGrid z)) y ∧
        AllOrderExclusion (g.actGrid zbar) y) ↔
      (∃ y, NaturalCompletionFeasible P (naturalCellValOfGrid z) y ∧
        AllOrderExclusion zbar y)) := by
  have hact_zbar : IsCompletedGrid (g.actGrid zbar) :=
    (g.isCompletedGrid_actGrid_iff zbar).mpr hzbar
  have hcomp_iff : IsCompletion (g.actPuzzle P) (g.actGrid z) ↔ IsCompletion P z :=
    g.isCompletion_actPuzzle_actGrid_iff P z
  have hne_iff : g.actGrid z ≠ g.actGrid zbar ↔ z ≠ zbar := g.actGrid_injective.ne_iff
  have hcw : ∀ (P0 : SudokuPuzzle) (zb z0 : SudokuGrid),
      (∃ y d, NaturalCellWitnessFeasible P0 zb (naturalCellValOfGrid z0) y d) ↔
        (IsCompletion P0 z0 ∧ z0 ≠ zb) := by
    intro P0 zb z0
    simp only [naturalCellWitnessFeasible_iff]
    constructor
    · rintro ⟨y, d, hfeas, hbin, hcon⟩
      exact ⟨((naturalCompletionFeasible_iff_isCompletion P0 z0 y).mp hfeas).1,
        (prop_cellWitness_exclude zb z0).mp ⟨d, hbin, hcon⟩⟩
    · rintro ⟨hc, hne⟩
      obtain ⟨d, hbin, hcon⟩ := (prop_cellWitness_exclude zb z0).mpr hne
      exact ⟨naturalOrderOfGrid z0, d,
        (naturalCompletionFeasible_iff_isCompletion P0 z0 _).mpr ⟨hc, fun _ _ ↦ rfl⟩,
        hbin, hcon⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hcw, hcw, hcomp_iff, hne_iff]
  · rw [naturalExclusion_iff_completion_ne _ _ _ _ (fun y hf ↦
        (orderExclusion_iff_ne _ _ _ y hact_zbar hf).1),
      naturalExclusion_iff_completion_ne _ _ _ _ (fun y hf ↦
        (orderExclusion_iff_ne _ _ _ y hzbar hf).1), hcomp_iff, hne_iff]
  · rw [naturalExclusion_iff_completion_ne _ _ _ _ (fun y hf ↦
        (orderExclusion_iff_ne _ _ _ y hact_zbar hf).2),
      naturalExclusion_iff_completion_ne _ _ _ _ (fun y hf ↦
        (orderExclusion_iff_ne _ _ _ y hzbar hf).2), hcomp_iff, hne_iff]

end Papers.arxiv_2610_37411
