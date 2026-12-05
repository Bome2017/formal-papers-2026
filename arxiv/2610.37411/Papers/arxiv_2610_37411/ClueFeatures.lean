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
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Structural Clue Features, Imbalance Extrema, Direct Candidates, and Zero-Clipping

Formalization of the clue-distribution statistics, normalized imbalance indices,
direct-elimination candidate features, and nonnegative prediction clipping bounds in Williams
(`arXiv:2610.37411`):

- Clue count vectors (`rowClueCounts`, `colClueCounts`, `blockClueCounts`, `digitClueCounts`),
  totals equal to `clueCount P`, and upper bounds `≤ 9` (for digits, under puzzle completability).
- Summary statistics (`countVecMin`, `countVecMax`, `countVecRange`, `countVecVariance`,
  `countVecEntropy`) with nonnegativity of population variance and Shannon-type entropy.
- Clue imbalance `imbalance`, exact extrema `imbalanceMax` and `imbalanceMin`, exchange lemmas,
  attainment by `greedyCountVec` and `balancedCountVec`, normalized imbalance indices
  (`normalizedImbalance`, `rowImbalanceIdx`, `colImbalanceIdx`, `blockImbalanceIdx`,
  `digitImbalanceIdx`, `gridImbalanceIdx`) in `[0, 1]`, and characterization of the degenerate
  cases (`isDegenerateImbalance`, occurring at `80` clues within `17 ≤ C ≤ 80`).
- Direct-elimination candidate sets `directCandidates`, `emptyCells`, `candidateMass`, and
  `logAmbiguity`, with nonnegativity and upper bounds on completable puzzles.
- Pointwise and finite-sample absolute and squared error monotonicity under `max 0` clipping for
  nonnegative outcomes.

## Main declarations

- `rowClueCounts`, `colClueCounts`, `blockClueCounts`, `digitClueCounts`,
  `sum_rowClueCounts`, `sum_colClueCounts`, `sum_blockClueCounts`, `sum_digitClueCounts`,
  `digitClueCounts_le_nine`.
- `countVecMin`, `countVecMax`, `countVecRange`, `countVecVariance`, `countVecEntropy`,
  `countVecVariance_nonneg`, `countVecEntropy_nonneg`.
- `imbalance`, `imbalanceMax`, `imbalanceMin`, `balancedCountVec`, `greedyCountVec`,
  `imbalance_exchange_max_lt`, `imbalance_exchange_min_lt`, `imbalanceMin_le_imbalance`,
  `imbalance_le_imbalanceMax`, `imbalanceMin_le_imbalanceMax`.
- `isDegenerateImbalance`, `isDegenerateImbalance_iff`, `isDegenerateImbalance_iff_eq_80`,
  `normalizedImbalance`, `normalizedImbalance_mem_Icc`, `rowImbalanceIdx`, `colImbalanceIdx`,
  `blockImbalanceIdx`, `digitImbalanceIdx`, `gridImbalanceIdx`, `gridImbalanceIdx_mem_Icc`,
  `digitImbalanceIdx_mem_Icc`.
- `directCandidates`, `emptyCells`, `candidateMass`, `logAmbiguity`,
  `card_emptyCells_eq`, `one_le_card_directCandidates_of_isCompletion`,
  `logAmbiguity_nonneg_of_isCompletion`.
- `abs_sub_max_zero_le`, `sq_sub_max_zero_le`, `sum_abs_sub_max_zero_le`,
  `sum_sq_sub_max_zero_le`, `sampleMAE`, `sampleMSE`, `sampleMAE_clip_zero_le`,
  `sampleMSE_clip_zero_le`.

## Source correspondence

- Section 5 (`sec:features`), Section 6.2, Appendix A.2 (`app:math-imbalance`), Appendix B.4
  (`app:features`), and Appendix B.5 (`app:prediction`) of
  `paper.tex` (`arXiv:2610.37411`).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_37411

/-! ### Section 5: Clue count vectors and summary statistics -/

/-- Number of given clues in row `i` of puzzle `P`. -/
def rowClueCounts (P : SudokuPuzzle) : Fin 9 → ℕ :=
  fun i ↦ (Finset.univ.filter fun j : Fin 9 ↦ (P i j).isSome).card

lemma rowClueCounts_def (P : SudokuPuzzle) :
    rowClueCounts P = fun i ↦ (Finset.univ.filter fun j : Fin 9 ↦ (P i j).isSome).card := rfl

@[simp, grind =]
lemma rowClueCounts_apply (P : SudokuPuzzle) (i : Fin 9) :
    rowClueCounts P i = (Finset.univ.filter fun j : Fin 9 ↦ (P i j).isSome).card := rfl

lemma rowClueCounts_le_nine (P : SudokuPuzzle) (i : Fin 9) : rowClueCounts P i ≤ 9 := by
  simpa [rowClueCounts_apply] using
    Finset.card_le_univ (Finset.univ.filter fun j : Fin 9 ↦ (P i j).isSome)

/-- Summing row clue counts over all `9` rows yields the total clue count `clueCount P`. -/
theorem sum_rowClueCounts (P : SudokuPuzzle) :
    ∑ i : Fin 9, rowClueCounts P i = clueCount P := by
  simp only [rowClueCounts_apply, Finset.card_filter, clueCount_def, cluePositions_def]
  rw [← Fintype.sum_prod_type']

/-- Number of given clues in column `j` of puzzle `P`. -/
def colClueCounts (P : SudokuPuzzle) : Fin 9 → ℕ :=
  fun j ↦ (Finset.univ.filter fun i : Fin 9 ↦ (P i j).isSome).card

lemma colClueCounts_def (P : SudokuPuzzle) :
    colClueCounts P = fun j ↦ (Finset.univ.filter fun i : Fin 9 ↦ (P i j).isSome).card := rfl

@[simp, grind =]
lemma colClueCounts_apply (P : SudokuPuzzle) (j : Fin 9) :
    colClueCounts P j = (Finset.univ.filter fun i : Fin 9 ↦ (P i j).isSome).card := rfl

lemma colClueCounts_le_nine (P : SudokuPuzzle) (j : Fin 9) : colClueCounts P j ≤ 9 := by
  simpa [colClueCounts_apply] using
    Finset.card_le_univ (Finset.univ.filter fun i : Fin 9 ↦ (P i j).isSome)

/-- Summing column clue counts over all `9` columns yields the total clue count `clueCount P`. -/
theorem sum_colClueCounts (P : SudokuPuzzle) :
    ∑ j : Fin 9, colClueCounts P j = clueCount P := by
  simp only [colClueCounts_apply, Finset.card_filter, clueCount_def, cluePositions_def]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type']

/-- Number of given clues in `3 × 3` block `t` of puzzle `P`. -/
def blockClueCounts (P : SudokuPuzzle) : Fin 9 → ℕ :=
  fun t ↦
    let kl := (Matrix.sudokuBlockEquiv 3).symm t
    (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦
      (P (Matrix.sudokuBlockEquiv 3 (kl.1, p.1))
         (Matrix.sudokuBlockEquiv 3 (kl.2, p.2))).isSome).card

lemma blockClueCounts_def (P : SudokuPuzzle) :
    blockClueCounts P = fun t ↦
      let kl := (Matrix.sudokuBlockEquiv 3).symm t
      (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦
        (P (Matrix.sudokuBlockEquiv 3 (kl.1, p.1))
           (Matrix.sudokuBlockEquiv 3 (kl.2, p.2))).isSome).card := rfl

@[simp, grind =]
lemma blockClueCounts_apply (P : SudokuPuzzle) (t : Fin 9) :
    blockClueCounts P t =
      let kl := (Matrix.sudokuBlockEquiv 3).symm t
      (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦
        (P (Matrix.sudokuBlockEquiv 3 (kl.1, p.1))
           (Matrix.sudokuBlockEquiv 3 (kl.2, p.2))).isSome).card := rfl

lemma blockClueCounts_le_nine (P : SudokuPuzzle) (t : Fin 9) : blockClueCounts P t ≤ 9 := by
  simpa [blockClueCounts_apply] using
    Finset.card_le_univ (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦
      let kl := (Matrix.sudokuBlockEquiv 3).symm t
      (P (Matrix.sudokuBlockEquiv 3 (kl.1, p.1))
         (Matrix.sudokuBlockEquiv 3 (kl.2, p.2))).isSome)

private def blockCellEquiv : Fin 9 × (Fin 3 × Fin 3) ≃ Cell where
  toFun x :=
    let kl := (Matrix.sudokuBlockEquiv 3).symm x.1
    (Matrix.sudokuBlockEquiv 3 (kl.1, x.2.1), Matrix.sudokuBlockEquiv 3 (kl.2, x.2.2))
  invFun c :=
    (Matrix.sudokuBlockEquiv 3 (blockOfCell c),
      (((Matrix.sudokuBlockEquiv 3).symm c.1).2, ((Matrix.sudokuBlockEquiv 3).symm c.2).2))
  left_inv x := by
    rcases x with ⟨t, p⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [blockOfCell_def, Prod.mk.eta]
    · simp
    · simp
  right_inv c := by
    rcases c with ⟨i, j⟩
    simp [blockOfCell_def]

/-- Summing block clue counts over all `9` blocks yields the total clue count `clueCount P`. -/
theorem sum_blockClueCounts (P : SudokuPuzzle) :
    ∑ t : Fin 9, blockClueCounts P t = clueCount P := by
  simp only [blockClueCounts_apply, Finset.card_filter, clueCount_def, cluePositions_def]
  rw [← Fintype.sum_prod_type']
  exact Equiv.sum_comp blockCellEquiv fun c : Cell ↦ if (P c.1 c.2).isSome then 1 else 0

/-- Number of times digit `k` appears among the given clues of puzzle `P`. -/
def digitClueCounts (P : SudokuPuzzle) : Fin 9 → ℕ :=
  fun k ↦ (Finset.univ.filter fun c : Cell ↦ P c.1 c.2 = some k).card

lemma digitClueCounts_def (P : SudokuPuzzle) :
    digitClueCounts P = fun k ↦ (Finset.univ.filter fun c : Cell ↦ P c.1 c.2 = some k).card := rfl

@[simp, grind =]
lemma digitClueCounts_apply (P : SudokuPuzzle) (k : Fin 9) :
    digitClueCounts P k = (Finset.univ.filter fun c : Cell ↦ P c.1 c.2 = some k).card := rfl

/-- Summing digit clue counts over all `9` digits yields the total clue count `clueCount P`. -/
theorem sum_digitClueCounts (P : SudokuPuzzle) :
    ∑ k : Fin 9, digitClueCounts P k = clueCount P := by
  simp only [digitClueCounts_apply, Finset.card_filter, clueCount_def, cluePositions_def]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  cases hc : P c.1 c.2 with
  | none => simp
  | some d =>
      simp only [Option.isSome_some, ↓reduceIte, Option.some.injEq]
      simp only [eq_comm (a := d), Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

/-- In any puzzle admitting completion `z`, each digit `k` appears at most `9` times among the
clues. -/
theorem digitClueCounts_le_nine_of_isCompletion {P : SudokuPuzzle} {z : SudokuGrid}
    (hz : IsCompletion P z) (k : Fin 9) : digitClueCounts P k ≤ 9 := by
  rw [digitClueCounts_apply]
  have hinj :
      Set.InjOn (Prod.fst : Cell → Fin 9)
        (↑(Finset.univ.filter fun c : Cell ↦ P c.1 c.2 = some k) : Set Cell) := by
    intro c₁ hc₁ c₂ hc₂ heq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hc₁ hc₂
    have hz1 : z c₁.1 c₁.2 = k := hz.2 c₁.1 c₁.2 k hc₁
    have hz2 : z c₁.1 c₂.2 = k := by rw [heq]; exact hz.2 c₂.1 c₂.2 k hc₂
    exact Prod.ext heq (hz.1.row_injective c₁.1 (hz1.trans hz2.symm))
  simpa using Finset.card_le_card_of_injOn Prod.fst (fun c _ ↦ Finset.mem_univ c.1) hinj

/-- On any solvable puzzle `P`, each digit `k` appears at most `9` times among the clues. -/
theorem digitClueCounts_le_nine (P : SudokuPuzzle) (h : ∃ z, IsCompletion P z) (k : Fin 9) :
    digitClueCounts P k ≤ 9 :=
  let ⟨_, hz⟩ := h
  digitClueCounts_le_nine_of_isCompletion hz k

/-- Minimum entry of a `9`-component count vector. -/
def countVecMin (v : Fin 9 → ℕ) : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty v

lemma countVecMin_def :
    countVecMin = fun v : Fin 9 → ℕ ↦ Finset.univ.inf' Finset.univ_nonempty v := rfl

lemma countVecMin_apply (v : Fin 9 → ℕ) :
    countVecMin v = Finset.univ.inf' Finset.univ_nonempty v := rfl

lemma countVecMin_le (v : Fin 9 → ℕ) (a : Fin 9) : countVecMin v ≤ v a :=
  Finset.inf'_le v (Finset.mem_univ a)

@[simp, grind =]
lemma le_countVecMin_iff {v : Fin 9 → ℕ} {m : ℕ} :
    m ≤ countVecMin v ↔ ∀ a : Fin 9, m ≤ v a := by
  simp [countVecMin_apply, Finset.le_inf'_iff]

lemma exists_eq_countVecMin (v : Fin 9 → ℕ) : ∃ a : Fin 9, v a = countVecMin v := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty v
  exact ⟨a, ha.symm⟩

/-- Maximum entry of a `9`-component count vector. -/
def countVecMax (v : Fin 9 → ℕ) : ℕ :=
  Finset.univ.sup' Finset.univ_nonempty v

lemma countVecMax_def :
    countVecMax = fun v : Fin 9 → ℕ ↦ Finset.univ.sup' Finset.univ_nonempty v := rfl

lemma countVecMax_apply (v : Fin 9 → ℕ) :
    countVecMax v = Finset.univ.sup' Finset.univ_nonempty v := rfl

lemma le_countVecMax (v : Fin 9 → ℕ) (a : Fin 9) : v a ≤ countVecMax v :=
  Finset.le_sup' v (Finset.mem_univ a)

@[simp, grind =]
lemma countVecMax_le_iff {v : Fin 9 → ℕ} {m : ℕ} :
    countVecMax v ≤ m ↔ ∀ a : Fin 9, v a ≤ m := by
  simp [countVecMax_apply, Finset.sup'_le_iff]

lemma exists_eq_countVecMax (v : Fin 9 → ℕ) : ∃ a : Fin 9, v a = countVecMax v := by
  obtain ⟨a, _, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty v
  exact ⟨a, ha.symm⟩

lemma countVecMin_le_countVecMax (v : Fin 9 → ℕ) : countVecMin v ≤ countVecMax v :=
  (countVecMin_le v 0).trans (le_countVecMax v 0)

/-- Range `max - min` of a `9`-component count vector. -/
def countVecRange (v : Fin 9 → ℕ) : ℕ :=
  countVecMax v - countVecMin v

lemma countVecRange_def : countVecRange = fun v : Fin 9 → ℕ ↦ countVecMax v - countVecMin v := rfl

lemma countVecRange_apply (v : Fin 9 → ℕ) :
    countVecRange v = countVecMax v - countVecMin v := rfl

lemma countVecRange_add_min (v : Fin 9 → ℕ) :
    countVecRange v + countVecMin v = countVecMax v :=
  Nat.sub_add_cancel (countVecMin_le_countVecMax v)

/-- Population variance of a `9`-component count vector, dividing by `9`. -/
noncomputable def countVecVariance (v : Fin 9 → ℕ) : ℝ :=
  (1 / 9 : ℝ) * ∑ a : Fin 9, ((v a : ℝ) - (∑ b : Fin 9, (v b : ℝ)) / 9) ^ 2

lemma countVecVariance_def :
    countVecVariance = fun v : Fin 9 → ℕ ↦
      (1 / 9 : ℝ) * ∑ a : Fin 9, ((v a : ℝ) - (∑ b : Fin 9, (v b : ℝ)) / 9) ^ 2 := rfl

lemma countVecVariance_apply (v : Fin 9 → ℕ) :
    countVecVariance v =
      (1 / 9 : ℝ) * ∑ a : Fin 9, ((v a : ℝ) - (∑ b : Fin 9, (v b : ℝ)) / 9) ^ 2 := rfl

lemma countVecVariance_eq_of_sum_eq {v : Fin 9 → ℕ} {C : ℕ} (hC : ∑ b : Fin 9, v b = C) :
    countVecVariance v = (1 / 9 : ℝ) * ∑ a : Fin 9, ((v a : ℝ) - (C : ℝ) / 9) ^ 2 := by
  have hcast : ∑ b : Fin 9, (v b : ℝ) = (C : ℝ) := by
    rw [← Nat.cast_sum, hC]
  simp only [countVecVariance_apply, hcast]

/-- Population variance of any count vector is nonnegative. -/
theorem countVecVariance_nonneg (v : Fin 9 → ℕ) : 0 ≤ countVecVariance v :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Shannon entropy (natural logarithm) of a `9`-component count vector. -/
noncomputable def countVecEntropy (v : Fin 9 → ℕ) : ℝ :=
  ∑ a : Fin 9, Real.negMulLog ((v a : ℝ) / ∑ b : Fin 9, (v b : ℝ))

lemma countVecEntropy_def :
    countVecEntropy = fun v : Fin 9 → ℕ ↦
      ∑ a : Fin 9, Real.negMulLog ((v a : ℝ) / ∑ b : Fin 9, (v b : ℝ)) := rfl

lemma countVecEntropy_apply (v : Fin 9 → ℕ) :
    countVecEntropy v =
      ∑ a : Fin 9, Real.negMulLog ((v a : ℝ) / ∑ b : Fin 9, (v b : ℝ)) := rfl

lemma countVecEntropy_eq_sum_ite (v : Fin 9 → ℕ) {C : ℕ} (hC : ∑ b : Fin 9, v b = C) :
    countVecEntropy v =
      ∑ a : Fin 9, if v a = 0 then 0 else -((v a : ℝ) / C) * Real.log ((v a : ℝ) / C) := by
  have hcast : ∑ b : Fin 9, (v b : ℝ) = (C : ℝ) := by
    rw [← Nat.cast_sum, hC]
  rw [countVecEntropy_apply, hcast]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : v a = 0
  · simp [ha]
  · simp [ha, Real.negMulLog]

lemma countVecEntropy_eq_sum_filter_pos (v : Fin 9 → ℕ) {C : ℕ} (hC : ∑ b : Fin 9, v b = C) :
    countVecEntropy v =
      ∑ a ∈ Finset.univ.filter fun a : Fin 9 ↦ 0 < v a,
        -((v a : ℝ) / C) * Real.log ((v a : ℝ) / C) := by
  rw [countVecEntropy_eq_sum_ite v hC, Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  by_cases ha : v a = 0
  · simp [ha]
  · have hpos : 0 < v a := Nat.pos_of_ne_zero ha
    simp [ha, hpos]

/-- Shannon entropy of any count vector is nonnegative. -/
theorem countVecEntropy_nonneg (v : Fin 9 → ℕ) : 0 ≤ countVecEntropy v := by
  rw [countVecEntropy_apply]
  refine Finset.sum_nonneg fun a _ ↦ ?_
  set S : ℝ := ∑ b : Fin 9, (v b : ℝ)
  have hle : (v a : ℝ) ≤ S :=
    Finset.single_le_sum (fun b _ ↦ Nat.cast_nonneg (v b)) (Finset.mem_univ a)
  have hS : 0 ≤ S := Finset.sum_nonneg fun b _ ↦ Nat.cast_nonneg (v b)
  rcases eq_or_lt_of_le hS with h0 | hpos
  · simp [← h0]
  · exact Real.negMulLog_nonneg (div_nonneg (Nat.cast_nonneg _) hpos.le)
      (div_le_one_of_le₀ hle hpos.le)

/-- Explicit sum-over-nonzero-entries Shannon entropy formula is nonnegative whenever `∑ v_b = C`.
-/
theorem countVecEntropy_nonneg_of_sum_eq {v : Fin 9 → ℕ} {C : ℕ}
    (hC : ∑ b : Fin 9, v b = C) :
    0 ≤ ∑ a : Fin 9, if v a = 0 then 0 else -((v a : ℝ) / C) * Real.log ((v a : ℝ) / C) := by
  rw [← countVecEntropy_eq_sum_ite v hC]
  exact countVecEntropy_nonneg v

/-! ### Section 5 & Appendix A.2: Clue imbalance and exact extrema -/

/-- Sum-of-squared-deviations imbalance `∑ (v_a - C / 9)^2` of a `9`-component count vector. -/
noncomputable def imbalance (v : Fin 9 → ℕ) : ℝ :=
  ∑ a : Fin 9, ((v a : ℝ) - (∑ b : Fin 9, (v b : ℝ)) / 9) ^ 2

lemma imbalance_def :
    imbalance = fun v : Fin 9 → ℕ ↦
      ∑ a : Fin 9, ((v a : ℝ) - (∑ b : Fin 9, (v b : ℝ)) / 9) ^ 2 := rfl

lemma imbalance_apply (v : Fin 9 → ℕ) :
    imbalance v = ∑ a : Fin 9, ((v a : ℝ) - (∑ b : Fin 9, (v b : ℝ)) / 9) ^ 2 := rfl

lemma imbalance_eq_of_sum_eq {v : Fin 9 → ℕ} {C : ℕ} (hC : ∑ b : Fin 9, v b = C) :
    imbalance v = ∑ a : Fin 9, ((v a : ℝ) - (C : ℝ) / 9) ^ 2 := by
  have hcast : ∑ b : Fin 9, (v b : ℝ) = (C : ℝ) := by
    rw [← Nat.cast_sum, hC]
  simp only [imbalance_apply, hcast]

lemma imbalance_nonneg (v : Fin 9 → ℕ) : 0 ≤ imbalance v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma countVecVariance_eq_imbalance_div_nine (v : Fin 9 → ℕ) :
    countVecVariance v = imbalance v / 9 := by
  rw [countVecVariance_apply, imbalance_apply, one_div, inv_mul_eq_div]

lemma imbalance_eq_sum_sq_sub (v : Fin 9 → ℕ) :
    imbalance v = (∑ a : Fin 9, (v a : ℝ) ^ 2) - (∑ b : Fin 9, (v b : ℝ)) ^ 2 / 9 := by
  set S : ℝ := ∑ b : Fin 9, (v b : ℝ)
  have hexp :
      ∑ a : Fin 9, ((v a : ℝ) - S / 9) ^ 2 =
        ∑ a : Fin 9, ((v a : ℝ) ^ 2 - (2 * S / 9) * (v a : ℝ) + (S / 9) ^ 2) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  rw [imbalance_apply, hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  change (∑ a : Fin 9, (v a : ℝ) ^ 2) - 2 * S / 9 * S + 9 * (S / 9) ^ 2 =
    (∑ a : Fin 9, (v a : ℝ) ^ 2) - S ^ 2 / 9
  ring

/-- Maximum imbalance `I_max(C)` over bounded integer count vectors summing to `C`. -/
noncomputable def imbalanceMax (C : ℕ) : ℝ :=
  81 * ((C / 9 : ℕ) : ℝ) + ((C % 9 : ℕ) : ℝ) ^ 2 - (C : ℝ) ^ 2 / 9

lemma imbalanceMax_def :
    imbalanceMax = fun C : ℕ ↦
      81 * ((C / 9 : ℕ) : ℝ) + ((C % 9 : ℕ) : ℝ) ^ 2 - (C : ℝ) ^ 2 / 9 := rfl

lemma imbalanceMax_apply (C : ℕ) :
    imbalanceMax C = 81 * ((C / 9 : ℕ) : ℝ) + ((C % 9 : ℕ) : ℝ) ^ 2 - (C : ℝ) ^ 2 / 9 := rfl

/-- Minimum imbalance `I_min(C)` over bounded integer count vectors summing to `C`. -/
noncomputable def imbalanceMin (C : ℕ) : ℝ :=
  ((C % 9 : ℕ) : ℝ) * (9 - ((C % 9 : ℕ) : ℝ)) / 9

lemma imbalanceMin_def :
    imbalanceMin = fun C : ℕ ↦ ((C % 9 : ℕ) : ℝ) * (9 - ((C % 9 : ℕ) : ℝ)) / 9 := rfl

lemma imbalanceMin_apply (C : ℕ) :
    imbalanceMin C = ((C % 9 : ℕ) : ℝ) * (9 - ((C % 9 : ℕ) : ℝ)) / 9 := rfl

lemma imbalanceMin_eq_natSub (C : ℕ) :
    imbalanceMin C = (((C % 9 : ℕ) * (9 - C % 9) : ℕ) : ℝ) / 9 := by
  have hlt : C % 9 ≤ 9 := (Nat.mod_lt C (by norm_num)).le
  rw [imbalanceMin_apply, Nat.cast_mul, Nat.cast_sub hlt]
  norm_num

lemma imbalanceMin_nonneg (C : ℕ) : 0 ≤ imbalanceMin C := by
  have hlt : C % 9 < 9 := Nat.mod_lt C (by norm_num)
  have hs : ((C % 9 : ℕ) : ℝ) ≤ 9 := by exact_mod_cast hlt.le
  rw [imbalanceMin_apply]
  exact div_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hs)) (by norm_num)

/-- Single-unit transfer from coordinate `a` to coordinate `b` in a `9`-component vector. -/
def transferUnit (v : Fin 9 → ℕ) (a b : Fin 9) : Fin 9 → ℕ :=
  fun x ↦ if x = a then v a - 1 else if x = b then v b + 1 else v x

lemma transferUnit_def (v : Fin 9 → ℕ) (a b : Fin 9) :
    transferUnit v a b = fun x ↦ if x = a then v a - 1 else if x = b then v b + 1 else v x := rfl

@[simp, grind =]
lemma transferUnit_apply (v : Fin 9 → ℕ) (a b x : Fin 9) :
    transferUnit v a b x = if x = a then v a - 1 else if x = b then v b + 1 else v x := rfl

lemma sum_transferUnit {v : Fin 9 → ℕ} {a b : Fin 9} (hab : a ≠ b) (ha : 0 < v a) :
    ∑ x : Fin 9, transferUnit v a b x = ∑ x : Fin 9, v x := by
  have hsum_eq :
      ∑ x : Fin 9, transferUnit v a b x =
        (v a - 1) + (v b + 1) + ∑ x ∈ (Finset.univ.erase a).erase b, v x := by
    rw [← Finset.add_sum_erase Finset.univ (transferUnit v a b) (Finset.mem_univ a)]
    have hbmem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase a) (transferUnit v a b) hbmem]
    have hrest :
        ∑ x ∈ (Finset.univ.erase a).erase b, transferUnit v a b x =
          ∑ x ∈ (Finset.univ.erase a).erase b, v x := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hx
      simp [transferUnit_apply, hx.1, hx.2.1]
    rw [hrest, transferUnit_apply, transferUnit_apply]
    simp only [↓reduceIte, hab.symm]
    omega
  have hsum_orig :
      ∑ x : Fin 9, v x = v a + v b + ∑ x ∈ (Finset.univ.erase a).erase b, v x := by
    rw [← Finset.add_sum_erase Finset.univ v (Finset.mem_univ a)]
    have hbmem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase a) v hbmem]
    omega
  rw [hsum_eq, hsum_orig]
  omega

lemma transferUnit_le_nine {v : Fin 9 → ℕ} (hv : ∀ x, v x ≤ 9) {a b : Fin 9}
    (hb : v b < 9) (x : Fin 9) : transferUnit v a b x ≤ 9 := by
  rw [transferUnit_apply]
  split_ifs
  · exact (Nat.sub_le (v a) 1).trans (hv a)
  · exact hb
  · exact hv x

private lemma sum_sq_transferUnit_diff {v : Fin 9 → ℕ} {a b : Fin 9} (hab : a ≠ b)
    (ha : 0 < v a) :
    (∑ x : Fin 9, (transferUnit v a b x : ℝ) ^ 2) - (∑ x : Fin 9, (v x : ℝ) ^ 2) =
      2 * ((v b : ℝ) - (v a : ℝ)) + 2 := by
  have h1 :
      ∑ x : Fin 9, (transferUnit v a b x : ℝ) ^ 2 =
        ((v a - 1 : ℕ) : ℝ) ^ 2 + ((v b + 1 : ℕ) : ℝ) ^ 2 +
          ∑ x ∈ (Finset.univ.erase a).erase b, (v x : ℝ) ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ (fun x ↦ (transferUnit v a b x : ℝ) ^ 2)
      (Finset.mem_univ a)]
    have hbmem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase a) (fun x ↦ (transferUnit v a b x : ℝ) ^ 2)
      hbmem]
    have hrest :
        ∑ x ∈ (Finset.univ.erase a).erase b, (transferUnit v a b x : ℝ) ^ 2 =
          ∑ x ∈ (Finset.univ.erase a).erase b, (v x : ℝ) ^ 2 := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [Finset.mem_erase, Finset.mem_erase] at hx
      simp [transferUnit_apply, hx.1, hx.2.1]
    rw [hrest, transferUnit_apply, transferUnit_apply]
    simp only [↓reduceIte, hab.symm]
    ring
  have h2 :
      ∑ x : Fin 9, (v x : ℝ) ^ 2 =
        (v a : ℝ) ^ 2 + (v b : ℝ) ^ 2 + ∑ x ∈ (Finset.univ.erase a).erase b, (v x : ℝ) ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ (fun x ↦ (v x : ℝ) ^ 2) (Finset.mem_univ a)]
    have hbmem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    rw [← Finset.add_sum_erase (Finset.univ.erase a) (fun x ↦ (v x : ℝ) ^ 2) hbmem]
    ring
  have hsub : ((v a - 1 : ℕ) : ℝ) = (v a : ℝ) - 1 := by
    rw [Nat.cast_sub ha, Nat.cast_one]
  have hadd : ((v b + 1 : ℕ) : ℝ) = (v b : ℝ) + 1 := Nat.cast_succ (v b)
  rw [h1, h2, hsub, hadd]
  ring

private lemma sum_sq_transferUnit_nat_lt {v : Fin 9 → ℕ} {a b : Fin 9}
    (hab : a ≠ b) (ha : 0 < v a) (hle : v a ≤ v b) :
    ∑ x : Fin 9, v x ^ 2 < ∑ x : Fin 9, transferUnit v a b x ^ 2 := by
  have hdiff := sum_sq_transferUnit_diff hab ha
  have hle' : (v a : ℝ) ≤ (v b : ℝ) := Nat.cast_le.mpr hle
  have hreal : ∑ x : Fin 9, (v x : ℝ) ^ 2 < ∑ x : Fin 9, (transferUnit v a b x : ℝ) ^ 2 := by
    linarith
  exact_mod_cast hreal

/-- Transferring one unit from a smaller nonzero entry `a` to a larger entry `b` strictly
increases `imbalance`. -/
theorem imbalance_exchange_max_lt {v : Fin 9 → ℕ} {a b : Fin 9}
    (hab : a ≠ b) (ha : 0 < v a) (hle : v a ≤ v b) :
    imbalance v < imbalance (transferUnit v a b) := by
  have hsum : ∑ x : Fin 9, (transferUnit v a b x : ℝ) = ∑ x : Fin 9, (v x : ℝ) := by
    rw [← Nat.cast_sum, ← Nat.cast_sum, sum_transferUnit hab ha]
  rw [imbalance_eq_sum_sq_sub, imbalance_eq_sum_sq_sub, hsum]
  have hdiff := sum_sq_transferUnit_diff hab ha
  have hle' : (v a : ℝ) ≤ (v b : ℝ) := Nat.cast_le.mpr hle
  linarith

/-- Transferring one unit from `b` to `a` when `v a + 2 ≤ v b` strictly decreases `imbalance`. -/
theorem imbalance_exchange_min_lt {v : Fin 9 → ℕ} {a b : Fin 9} (hgap : v a + 2 ≤ v b) :
    imbalance (transferUnit v b a) < imbalance v := by
  have hab : b ≠ a := by
    intro heq
    rw [heq] at hgap
    omega
  have hb : 0 < v b := by omega
  have hsum : ∑ x : Fin 9, (transferUnit v b a x : ℝ) = ∑ x : Fin 9, (v x : ℝ) := by
    rw [← Nat.cast_sum, ← Nat.cast_sum, sum_transferUnit hab hb]
  rw [imbalance_eq_sum_sq_sub, imbalance_eq_sum_sq_sub, hsum]
  have hdiff := sum_sq_transferUnit_diff hab hb
  have hgap' : (v a : ℝ) + 2 ≤ (v b : ℝ) := by exact_mod_cast hgap
  linarith

/-- Balanced count vector attaining `imbalanceMin C`: `C % 9` entries equal `C / 9 + 1` and
`9 - C % 9` entries equal `C / 9`. -/
def balancedCountVec (C : ℕ) : Fin 9 → ℕ :=
  fun a ↦ if a.val < C % 9 then C / 9 + 1 else C / 9

lemma balancedCountVec_def (C : ℕ) :
    balancedCountVec C = fun a : Fin 9 ↦ if a.val < C % 9 then C / 9 + 1 else C / 9 := rfl

@[simp, grind =]
lemma balancedCountVec_apply (C : ℕ) (a : Fin 9) :
    balancedCountVec C a = if a.val < C % 9 then C / 9 + 1 else C / 9 := rfl

lemma balancedCountVec_le_nine {C : ℕ} (hC : C ≤ 81) (a : Fin 9) : balancedCountVec C a ≤ 9 := by
  rw [balancedCountVec_apply]
  split_ifs with h <;> omega

private lemma card_fin9_lt (s : ℕ) (hs : s ≤ 9) :
    (Finset.univ.filter fun a : Fin 9 ↦ a.val < s).card = s := by
  have hbij :
      (Finset.univ.filter fun a : Fin 9 ↦ a.val < s) =
        (Finset.range s).attach.image fun i ↦
          ⟨i.1, lt_of_lt_of_le (Finset.mem_range.mp i.2) hs⟩ := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Subtype.exists, Finset.mem_range]
    constructor
    · intro ha
      exact ⟨a.val, ha, Fin.ext rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact hi
  rw [hbij, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    exact Subtype.ext (congrArg Fin.val hij)

lemma sum_balancedCountVec (C : ℕ) : ∑ a : Fin 9, balancedCountVec C a = C := by
  have hsplit :
      ∑ a : Fin 9, balancedCountVec C a =
        ∑ a : Fin 9, (C / 9 + if a.val < C % 9 then 1 else 0) := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [balancedCountVec_apply]
    split_ifs <;> omega
  rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, ← Finset.card_filter, card_fin9_lt (C % 9) (Nat.mod_lt C (by norm_num)).le]
  exact Nat.div_add_mod C 9

/-- The balanced count vector `balancedCountVec C` attains the minimum imbalance `imbalanceMin C`.
-/
theorem imbalance_balancedCountVec (C : ℕ) :
    imbalance (balancedCountVec C) = imbalanceMin C := by
  rw [imbalance_eq_sum_sq_sub]
  have hsum : ∑ b : Fin 9, (balancedCountVec C b : ℝ) = (C : ℝ) := by
    rw [← Nat.cast_sum, sum_balancedCountVec]
  have hsq :
      ∑ a : Fin 9, (balancedCountVec C a : ℝ) ^ 2 =
        9 * ((C / 9 : ℕ) : ℝ) ^ 2 + ((C % 9 : ℕ) : ℝ) * (2 * ((C / 9 : ℕ) : ℝ) + 1) := by
    have hterm :
        ∑ a : Fin 9, (balancedCountVec C a : ℝ) ^ 2 =
          ∑ a : Fin 9, (((C / 9 : ℕ) : ℝ) ^ 2 +
            if a.val < C % 9 then 2 * ((C / 9 : ℕ) : ℝ) + 1 else 0) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [balancedCountVec_apply]
      split_ifs with h
      · rw [Nat.cast_succ]
        ring
      · ring
    rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      card_fin9_lt (C % 9) (Nat.mod_lt C (by norm_num)).le]
    norm_num
  have hdiv : (C : ℝ) = 9 * ((C / 9 : ℕ) : ℝ) + ((C % 9 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod C 9).symm
  rw [hsum, hsq, hdiv, imbalanceMin_apply]
  ring

/-- Greedy count vector attaining `imbalanceMax C`: `C / 9` entries equal `9`, at most one
remainder entry equals `C % 9`, and the rest are `0`. -/
def greedyCountVec (C : ℕ) : Fin 9 → ℕ :=
  fun a ↦ if a.val < C / 9 then 9 else if a.val = C / 9 then C % 9 else 0

lemma greedyCountVec_def (C : ℕ) :
    greedyCountVec C =
      fun a : Fin 9 ↦ if a.val < C / 9 then 9 else if a.val = C / 9 then C % 9 else 0 := rfl

@[simp, grind =]
lemma greedyCountVec_apply (C : ℕ) (a : Fin 9) :
    greedyCountVec C a = if a.val < C / 9 then 9 else if a.val = C / 9 then C % 9 else 0 := rfl

lemma greedyCountVec_le_nine (C : ℕ) (a : Fin 9) : greedyCountVec C a ≤ 9 := by
  rw [greedyCountVec_apply]
  have hlt : C % 9 < 9 := Nat.mod_lt C (by norm_num)
  split_ifs <;> omega

lemma sum_greedyCountVec {C : ℕ} (hC : C ≤ 81) : ∑ a : Fin 9, greedyCountVec C a = C := by
  by_cases h81 : C = 81
  · subst h81
    simp
  · have hq : C / 9 < 9 := by omega
    have hsplit :
        ∑ a : Fin 9, greedyCountVec C a =
          ∑ a : Fin 9,
            ((if a.val < C / 9 then 9 else 0) + (if a = ⟨C / 9, hq⟩ then C % 9 else 0)) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [greedyCountVec_apply]
      by_cases hlt : a.val < C / 9
      · have hne : a ≠ ⟨C / 9, hq⟩ := fun h ↦ by simp [h] at hlt
        simp [hlt, hne]
      · by_cases heq : a.val = C / 9
        · have ha : a = ⟨C / 9, hq⟩ := Fin.ext heq
          simp [ha]
        · have hne : a ≠ ⟨C / 9, hq⟩ := fun h ↦ heq (congrArg Fin.val h)
          simp [hlt, heq, hne]
    rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
      card_fin9_lt (C / 9) hq.le, smul_eq_mul, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    have hdiv := Nat.div_add_mod C 9
    omega

/-- For `C ≤ 81`, the greedy count vector `greedyCountVec C` attains the maximum imbalance
`imbalanceMax C`. -/
theorem imbalance_greedyCountVec {C : ℕ} (hC : C ≤ 81) :
    imbalance (greedyCountVec C) = imbalanceMax C := by
  rw [imbalance_eq_sum_sq_sub]
  have hsum : ∑ b : Fin 9, (greedyCountVec C b : ℝ) = (C : ℝ) := by
    rw [← Nat.cast_sum, sum_greedyCountVec hC]
  have hsq :
      ∑ a : Fin 9, (greedyCountVec C a : ℝ) ^ 2 =
        81 * ((C / 9 : ℕ) : ℝ) + ((C % 9 : ℕ) : ℝ) ^ 2 := by
    by_cases h81 : C = 81
    · subst h81
      simp
      norm_num
    · have hq : C / 9 < 9 := by omega
      have hterm :
          ∑ a : Fin 9, (greedyCountVec C a : ℝ) ^ 2 =
            ∑ a : Fin 9,
              ((if a.val < C / 9 then (81 : ℝ) else 0) +
                (if a = ⟨C / 9, hq⟩ then ((C % 9 : ℕ) : ℝ) ^ 2 else 0)) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [greedyCountVec_apply]
        by_cases hlt : a.val < C / 9
        · have hne : a ≠ ⟨C / 9, hq⟩ := fun h ↦ by simp [h] at hlt
          simp [hlt, hne]
          norm_num
        · by_cases heq : a.val = C / 9
          · have ha : a = ⟨C / 9, hq⟩ := Fin.ext heq
            simp [ha]
          · have hne : a ≠ ⟨C / 9, hq⟩ := fun h ↦ heq (congrArg Fin.val h)
            simp [hlt, heq, hne]
      rw [hterm, Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const,
        card_fin9_lt (C / 9) hq.le, nsmul_eq_mul, Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ↓reduceIte]
      ring
  rw [hsum, hsq, imbalanceMax_apply]

private lemma sum_le_81_of_le_nine {v : Fin 9 → ℕ} (hv : ∀ a : Fin 9, v a ≤ 9) :
    ∑ a : Fin 9, v a ≤ 81 := by
  calc
    ∑ a : Fin 9, v a ≤ ∑ _a : Fin 9, 9 := Finset.sum_le_sum fun a _ ↦ hv a
    _ = 81 := by simp

private def boundedCountVecs (C : ℕ) : Finset (Fin 9 → Fin 10) :=
  Finset.univ.filter fun u ↦ ∑ a : Fin 9, (u a).val = C

private lemma mem_boundedCountVecs_of_le_nine {v : Fin 9 → ℕ} {C : ℕ}
    (hv : ∀ a, v a ≤ 9) (hsum : ∑ a, v a = C) :
    (fun a ↦ (⟨v a, by have := hv a; omega⟩ : Fin 10)) ∈ boundedCountVecs C := by
  simpa [boundedCountVecs] using hsum

/-- Every `9`-component count vector `v` with entries at most `9` and sum `C` has imbalance at
least `imbalanceMin C`. -/
theorem imbalanceMin_le_imbalance {v : Fin 9 → ℕ} {C : ℕ}
    (hv : ∀ a, v a ≤ 9) (hsum : ∑ a, v a = C) :
    imbalanceMin C ≤ imbalance v := by
  have hne : (boundedCountVecs C).Nonempty :=
    ⟨fun a ↦ ⟨v a, by have := hv a; omega⟩, mem_boundedCountVecs_of_le_nine hv hsum⟩
  obtain ⟨umin, humin_mem, humin_le⟩ :=
    Finset.exists_min_image (boundedCountVecs C) (fun u ↦ ∑ a : Fin 9, (u a).val ^ 2) hne
  let w : Fin 9 → ℕ := fun a ↦ (umin a).val
  have hw_le9 : ∀ a, w a ≤ 9 := fun a ↦ Nat.le_of_lt_succ (umin a).isLt
  have hw_sum : ∑ a, w a = C := by simpa [boundedCountVecs, w] using humin_mem
  have hno_gap : ∀ a b : Fin 9, w b ≤ w a + 1 := by
    intro a b
    by_contra hlt
    have hgap : w a + 2 ≤ w b := by omega
    have hba : b ≠ a := fun h ↦ by rw [h] at hgap; omega
    have hb_pos : 0 < w b := by omega
    have ha_lt9 : w a < 9 := by have := hw_le9 b; omega
    let w' := transferUnit w b a
    have hw'_le9 : ∀ x, w' x ≤ 9 := transferUnit_le_nine hw_le9 ha_lt9
    have hw'_sum : ∑ x, w' x = C := (sum_transferUnit hba hb_pos).trans hw_sum
    have hu'_mem := mem_boundedCountVecs_of_le_nine hw'_le9 hw'_sum
    have hsq_le : ∑ x : Fin 9, w x ^ 2 ≤ ∑ x : Fin 9, w' x ^ 2 := humin_le _ hu'_mem
    have hdiff := sum_sq_transferUnit_diff hba hb_pos
    have hgap' : (w a : ℝ) + 2 ≤ (w b : ℝ) := by exact_mod_cast hgap
    have hsq_lt : ∑ x : Fin 9, (w' x : ℝ) ^ 2 < ∑ x : Fin 9, (w x : ℝ) ^ 2 := by
      simpa [w'] using show ∑ x : Fin 9, (transferUnit w b a x : ℝ) ^ 2 <
        ∑ x : Fin 9, (w x : ℝ) ^ 2 by linarith
    have hsq_lt_nat : ∑ x : Fin 9, w' x ^ 2 < ∑ x : Fin 9, w x ^ 2 := by exact_mod_cast hsq_lt
    omega
  obtain ⟨a₀, ha₀⟩ := exists_eq_countVecMin w
  let m := countVecMin w
  let T : Finset (Fin 9) := Finset.univ.filter fun b ↦ w b = m + 1
  have ha₀_not : a₀ ∉ T := by
    simp [T, m, ha₀]
  have hT_lt : T.card < 9 := by
    have hss : T ⊂ Finset.univ := Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ T, fun h ↦ ha₀_not (h ▸ Finset.mem_univ a₀)⟩
    simpa using Finset.card_lt_card hss
  have hw_cases : ∀ b : Fin 9, w b = m + if b ∈ T then 1 else 0 := by
    intro b
    have hm1 : m ≤ w b := countVecMin_le w b
    have hm2 : w b ≤ m + 1 := by
      dsimp only [m]
      rw [← ha₀]
      exact hno_gap a₀ b
    by_cases hb : b ∈ T
    · have hb' : w b = m + 1 := by
        simpa only [T, Finset.mem_filter, Finset.mem_univ, true_and] using hb
      simp only [hb, ↓reduceIte]
      omega
    · have hb' : w b ≠ m + 1 := by
        simpa only [T, Finset.mem_filter, Finset.mem_univ, true_and] using hb
      simp only [hb, ↓reduceIte]
      omega
  have hC_eq : C = 9 * m + T.card := by
    calc
      C = ∑ b : Fin 9, w b := hw_sum.symm
      _ = ∑ b : Fin 9, (m + if b ∈ T then 1 else 0) :=
          Finset.sum_congr rfl fun b _ ↦ hw_cases b
      _ = 9 * m + T.card := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul,
            mul_one]
  have hm_eq : m = C / 9 := by omega
  have hT_eq : T.card = C % 9 := by omega
  have hw_sq :
      ∑ b : Fin 9, (w b : ℝ) ^ 2 =
        9 * ((C / 9 : ℕ) : ℝ) ^ 2 + ((C % 9 : ℕ) : ℝ) * (2 * ((C / 9 : ℕ) : ℝ) + 1) := by
    have hterm :
        ∑ b : Fin 9, (w b : ℝ) ^ 2 =
          ∑ b : Fin 9, (((C / 9 : ℕ) : ℝ) ^ 2 +
            if b ∈ T then 2 * ((C / 9 : ℕ) : ℝ) + 1 else 0) := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      rw [hw_cases b, hm_eq]
      split_ifs
      · rw [Nat.cast_add, Nat.cast_one]
        ring
      · rw [Nat.cast_add, Nat.cast_zero]
        ring
    rw [hterm, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hT_eq]
    ring
  have hw_imb : imbalance w = imbalanceMin C := by
    have hdiv : (C : ℝ) = 9 * ((C / 9 : ℕ) : ℝ) + ((C % 9 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod C 9).symm
    have hws : ∑ b : Fin 9, (w b : ℝ) = (C : ℝ) := by rw [← Nat.cast_sum, hw_sum]
    rw [imbalance_eq_sum_sq_sub, hws, hw_sq, hdiv, imbalanceMin_apply]
    ring
  have hle_sq : ∑ a : Fin 9, (w a : ℝ) ^ 2 ≤ ∑ a : Fin 9, (v a : ℝ) ^ 2 := by
    have hnat : ∑ a : Fin 9, w a ^ 2 ≤ ∑ a : Fin 9, v a ^ 2 :=
      humin_le _ (mem_boundedCountVecs_of_le_nine hv hsum)
    exact_mod_cast hnat
  have hvs : ∑ b : Fin 9, (v b : ℝ) = (C : ℝ) := by rw [← Nat.cast_sum, hsum]
  have hws : ∑ b : Fin 9, (w b : ℝ) = (C : ℝ) := by rw [← Nat.cast_sum, hw_sum]
  rw [← hw_imb, imbalance_eq_sum_sq_sub, imbalance_eq_sum_sq_sub, hws, hvs]
  linarith

/-- Every `9`-component count vector `v` with entries at most `9` and sum `C` has imbalance at
most `imbalanceMax C`. -/
theorem imbalance_le_imbalanceMax {v : Fin 9 → ℕ} {C : ℕ}
    (hv : ∀ a, v a ≤ 9) (hsum : ∑ a, v a = C) :
    imbalance v ≤ imbalanceMax C := by
  have hne : (boundedCountVecs C).Nonempty :=
    ⟨fun a ↦ ⟨v a, by have := hv a; omega⟩, mem_boundedCountVecs_of_le_nine hv hsum⟩
  obtain ⟨umax, humax_mem, humax_ge⟩ :=
    Finset.exists_max_image (boundedCountVecs C) (fun u ↦ ∑ a : Fin 9, (u a).val ^ 2) hne
  let w : Fin 9 → ℕ := fun a ↦ (umax a).val
  have hw_le9 : ∀ a, w a ≤ 9 := fun a ↦ Nat.le_of_lt_succ (umax a).isLt
  have hw_sum : ∑ a, w a = C := by simpa [boundedCountVecs, w] using humax_mem
  let mid : Finset (Fin 9) := Finset.univ.filter fun a ↦ 0 < w a ∧ w a < 9
  have hmid_le : mid.card ≤ 1 := by
    rw [Finset.card_le_one]
    intro a ha b hb
    by_contra hab
    simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
    rcases le_total (w a) (w b) with hle | hle
    · let w' := transferUnit w a b
      have hw'_le9 : ∀ x, w' x ≤ 9 := transferUnit_le_nine hw_le9 hb.2
      have hw'_sum : ∑ x, w' x = C := (sum_transferUnit hab ha.1).trans hw_sum
      have hlt := sum_sq_transferUnit_nat_lt hab ha.1 hle
      have hge := humax_ge _ (mem_boundedCountVecs_of_le_nine hw'_le9 hw'_sum)
      dsimp [w', w] at hlt hge
      omega
    · let w' := transferUnit w b a
      have hw'_le9 : ∀ x, w' x ≤ 9 := transferUnit_le_nine hw_le9 ha.2
      have hw'_sum : ∑ x, w' x = C := (sum_transferUnit (Ne.symm hab) hb.1).trans hw_sum
      have hlt := sum_sq_transferUnit_nat_lt (Ne.symm hab) hb.1 hle
      have hge := humax_ge _ (mem_boundedCountVecs_of_le_nine hw'_le9 hw'_sum)
      dsimp [w', w] at hlt hge
      omega
  let full : Finset (Fin 9) := Finset.univ.filter fun a ↦ w a = 9
  have hw_imb : imbalance w = imbalanceMax C := by
    have hws : ∑ b : Fin 9, (w b : ℝ) = (C : ℝ) := by rw [← Nat.cast_sum, hw_sum]
    rw [imbalance_eq_sum_sq_sub, hws, imbalanceMax_apply]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hmid_le with h0 | h1
    · rw [Finset.card_eq_zero] at h0
      have h90 : ∀ a : Fin 9, w a = 9 ∨ w a = 0 := by
        intro a
        have ha_not : a ∉ mid := by rw [h0]; simp
        simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and] at ha_not
        have := hw_le9 a
        omega
      have hC_eq : C = 9 * full.card := by
        calc
          C = ∑ a : Fin 9, w a := hw_sum.symm
          _ = ∑ a : Fin 9, if a ∈ full then 9 else 0 := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              rcases h90 a with ha | ha
              · simp [full, ha]
              · simp [full, ha]
          _ = 9 * full.card := by
              rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_comm]
      have hq : full.card = C / 9 := by omega
      have hs : C % 9 = 0 := by omega
      have hsq : ∑ a : Fin 9, (w a : ℝ) ^ 2 = 81 * ((C / 9 : ℕ) : ℝ) + ((C % 9 : ℕ) : ℝ) ^ 2 := by
        have hterm :
            ∑ a : Fin 9, (w a : ℝ) ^ 2 = ∑ a : Fin 9, if a ∈ full then (81 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rcases h90 a with ha | ha
          · simp [full, ha]; norm_num
          · simp [full, ha]
        rw [hterm, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, hq, hs]
        ring
      rw [hsq]
    · obtain ⟨m, hm⟩ := Finset.card_eq_one.mp h1
      have hm_mem : m ∈ mid := by rw [hm]; simp
      simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and] at hm_mem
      have hm_not : m ∉ full := by simp [full]; omega
      have hother : ∀ a : Fin 9, a ≠ m → w a = 9 ∨ w a = 0 := by
        intro a hne
        have ha_not : a ∉ mid := by rw [hm]; simp [hne]
        simp only [mid, Finset.mem_filter, Finset.mem_univ, true_and] at ha_not
        have := hw_le9 a
        omega
      have hC_eq : C = 9 * full.card + w m := by
        calc
          C = ∑ a : Fin 9, w a := hw_sum.symm
          _ = ∑ a : Fin 9, ((if a ∈ full then 9 else 0) + if a = m then w m else 0) := by
              refine Finset.sum_congr rfl fun a _ ↦ ?_
              by_cases ha : a = m
              · subst ha; simp [hm_not]
              · rcases hother a ha with h | h <;> simp [full, ha, h]
          _ = 9 * full.card + w m := by
              rw [Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const,
                smul_eq_mul, mul_comm, Finset.sum_ite_eq']
              simp
      have hq : full.card = C / 9 := by omega
      have hs : w m = C % 9 := by omega
      have hsq : ∑ a : Fin 9, (w a : ℝ) ^ 2 = 81 * ((C / 9 : ℕ) : ℝ) + ((C % 9 : ℕ) : ℝ) ^ 2 := by
        have hterm :
            ∑ a : Fin 9, (w a : ℝ) ^ 2 =
              ∑ a : Fin 9, ((if a ∈ full then (81 : ℝ) else 0) +
                if a = m then (w m : ℝ) ^ 2 else 0) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          by_cases ha : a = m
          · subst ha; simp [hm_not]
          · rcases hother a ha with h9 | h0
            · simp [full, ha, h9]; norm_num
            · simp [full, ha, h0]
        rw [hterm, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
          Finset.sum_const, nsmul_eq_mul, Finset.sum_ite_eq']
        simp only [Finset.mem_univ, ↓reduceIte, hq, hs]
        ring
      rw [hsq]
  have hle_sq : ∑ a : Fin 9, (v a : ℝ) ^ 2 ≤ ∑ a : Fin 9, (w a : ℝ) ^ 2 := by
    have hnat : ∑ a : Fin 9, v a ^ 2 ≤ ∑ a : Fin 9, w a ^ 2 :=
      humax_ge _ (mem_boundedCountVecs_of_le_nine hv hsum)
    exact_mod_cast hnat
  have hvs : ∑ b : Fin 9, (v b : ℝ) = (C : ℝ) := by rw [← Nat.cast_sum, hsum]
  have hws : ∑ b : Fin 9, (w b : ℝ) = (C : ℝ) := by rw [← Nat.cast_sum, hw_sum]
  rw [← hw_imb, imbalance_eq_sum_sq_sub, imbalance_eq_sum_sq_sub, hws, hvs]
  linarith

/-! ### Degenerate clue counts and normalized imbalance indices -/

/-- Degenerate clue count where `I_max(C) = I_min(C)`. -/
def isDegenerateImbalance (C : ℕ) : Prop :=
  imbalanceMax C = imbalanceMin C

lemma isDegenerateImbalance_def :
    isDegenerateImbalance = fun C : ℕ ↦ imbalanceMax C = imbalanceMin C := rfl

@[simp, grind =]
lemma isDegenerateImbalance_iff (C : ℕ) :
    isDegenerateImbalance C ↔ imbalanceMax C = imbalanceMin C := Iff.rfl

private lemma imbalanceMax_sub_imbalanceMin_eq (C : ℕ) :
    imbalanceMax C - imbalanceMin C =
      (((10 * ((C / 9 : ℕ) : ℤ) * (8 - ((C / 9 : ℕ) : ℤ)) +
        (((C % 9 : ℕ) : ℤ) - ((C / 9 : ℕ) : ℤ)) *
          (((C % 9 : ℕ) : ℤ) - ((C / 9 : ℕ) : ℤ) - 1)) : ℤ) : ℝ) := by
  have hdiv : (C : ℝ) = 9 * ((C / 9 : ℕ) : ℝ) + ((C % 9 : ℕ) : ℝ) := by
    exact_mod_cast (Nat.div_add_mod C 9).symm
  rw [imbalanceMax_apply, imbalanceMin_apply, hdiv]
  simp only [Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_one, Int.cast_ofNat,
    Int.cast_natCast]
  ring

/-- For `C ≤ 81`, the minimum imbalance `imbalanceMin C` does not exceed `imbalanceMax C`. -/
theorem imbalanceMin_le_imbalanceMax {C : ℕ} (hC : C ≤ 81) :
    imbalanceMin C ≤ imbalanceMax C := by
  rw [← sub_nonneg, imbalanceMax_sub_imbalanceMin_eq, ← Int.cast_zero, Int.cast_le]
  set q : ℤ := ((C / 9 : ℕ) : ℤ)
  set s : ℤ := ((C % 9 : ℕ) : ℤ)
  have hq0 : 0 ≤ q := Int.natCast_nonneg _
  have hs0 : 0 ≤ s := Int.natCast_nonneg _
  have hs9 : s < 9 := by
    have hlt : C % 9 < 9 := Nat.mod_lt C (by norm_num)
    dsimp only [s]
    exact_mod_cast hlt
  have hCeq : (C : ℤ) = 9 * q + s := by
    dsimp only [q, s]
    exact_mod_cast (Nat.div_add_mod C 9).symm
  have hq9 : q ≤ 9 := by omega
  have hpair : 0 ≤ (s - q) * (s - q - 1) := by
    by_cases hk : s - q ≤ 0 <;> nlinarith
  by_cases h81 : C = 81
  · have hq' : q = 9 := by omega
    have hs' : s = 0 := by omega
    rw [hq', hs']
    norm_num
  · have hq8 : q ≤ 8 := by omega
    have h1 : 0 ≤ 10 * q * (8 - q) := by nlinarith
    linarith

/-- Among clue counts `C ≤ 81`, `imbalanceMax C = imbalanceMin C` holds if and only if
`C ∈ {0, 1, 80, 81}`. -/
theorem isDegenerateImbalance_iff_cases {C : ℕ} (hC : C ≤ 81) :
    isDegenerateImbalance C ↔ C = 0 ∨ C = 1 ∨ C = 80 ∨ C = 81 := by
  rw [isDegenerateImbalance_iff, ← sub_eq_zero, imbalanceMax_sub_imbalanceMin_eq,
    Int.cast_eq_zero]
  set q : ℤ := ((C / 9 : ℕ) : ℤ)
  set s : ℤ := ((C % 9 : ℕ) : ℤ)
  have hq0 : 0 ≤ q := Int.natCast_nonneg _
  have hs0 : 0 ≤ s := Int.natCast_nonneg _
  have hs9 : s < 9 := by
    have hlt : C % 9 < 9 := Nat.mod_lt C (by norm_num)
    dsimp only [s]
    exact_mod_cast hlt
  have hCeq : (C : ℤ) = 9 * q + s := by
    dsimp only [q, s]
    exact_mod_cast (Nat.div_add_mod C 9).symm
  constructor
  · intro hD
    by_cases h81 : C = 81
    · exact Or.inr (Or.inr (Or.inr h81))
    · have hq8 : q ≤ 8 := by omega
      have hpair : 0 ≤ (s - q) * (s - q - 1) := by
        by_cases hk : s - q ≤ 0 <;> nlinarith
      have h1 : 0 ≤ 10 * q * (8 - q) := by nlinarith
      have h1z : 10 * q * (8 - q) = 0 := by linarith
      have h2z : (s - q) * (s - q - 1) = 0 := by linarith
      rcases mul_eq_zero.mp h1z with h10 | h8
      · have hqzero : q = 0 := by omega
        rcases mul_eq_zero.mp h2z with hs0' | hs1'
        · left; omega
        · right; left; omega
      · have hq8' : q = 8 := by omega
        rcases mul_eq_zero.mp h2z with hs8 | hs9'
        · right; right; left; omega
        · exfalso; omega
  · rintro (rfl | rfl | rfl | rfl) <;> norm_num [q, s]

/-- Within the uniquely solvable incomplete clue range `17 ≤ C ≤ 80`, imbalance extrema coincide
if and only if `C = 80`. -/
theorem isDegenerateImbalance_iff_eq_80 {C : ℕ} (h17 : 17 ≤ C) (h80 : C ≤ 80) :
    isDegenerateImbalance C ↔ C = 80 := by
  rw [isDegenerateImbalance_iff_cases (h80.trans (by norm_num))]
  omega

/-- Normalized imbalance index `J` mapped to `0` at degenerate clue counts. -/
noncomputable def normalizedImbalance (v : Fin 9 → ℕ) : ℝ :=
  let C := ∑ a : Fin 9, v a
  if imbalanceMax C = imbalanceMin C then 0
  else (imbalance v - imbalanceMin C) / (imbalanceMax C - imbalanceMin C)

lemma normalizedImbalance_def :
    normalizedImbalance = fun v : Fin 9 → ℕ ↦
      let C := ∑ a : Fin 9, v a
      if imbalanceMax C = imbalanceMin C then 0
      else (imbalance v - imbalanceMin C) / (imbalanceMax C - imbalanceMin C) := rfl

lemma normalizedImbalance_apply (v : Fin 9 → ℕ) :
    normalizedImbalance v =
      let C := ∑ a : Fin 9, v a
      if imbalanceMax C = imbalanceMin C then 0
      else (imbalance v - imbalanceMin C) / (imbalanceMax C - imbalanceMin C) := rfl

/-- For any count vector `v` with entries at most `9`, `normalizedImbalance v` lies in `[0, 1]`. -/
theorem normalizedImbalance_mem_Icc {v : Fin 9 → ℕ} (hv : ∀ a, v a ≤ 9) :
    0 ≤ normalizedImbalance v ∧ normalizedImbalance v ≤ 1 := by
  set C := ∑ a : Fin 9, v a
  have hC : C ≤ 81 := sum_le_81_of_le_nine hv
  rw [normalizedImbalance_apply]
  dsimp only
  split_ifs with hdeg
  · exact ⟨le_rfl, zero_le_one⟩
  · have hmin : imbalanceMin C ≤ imbalance v := imbalanceMin_le_imbalance hv rfl
    have hmax : imbalance v ≤ imbalanceMax C := imbalance_le_imbalanceMax hv rfl
    have hlt : imbalanceMin C < imbalanceMax C :=
      lt_of_le_of_ne (imbalanceMin_le_imbalanceMax hC) (Ne.symm hdeg)
    have hden : 0 < imbalanceMax C - imbalanceMin C := sub_pos.mpr hlt
    exact ⟨div_nonneg (sub_nonneg.mpr hmin) hden.le,
      (div_le_one hden).mpr (sub_le_sub_right hmax _)⟩

/-- Row imbalance index `J_R` of puzzle `P`. -/
noncomputable def rowImbalanceIdx (P : SudokuPuzzle) : ℝ :=
  normalizedImbalance (rowClueCounts P)

lemma rowImbalanceIdx_def (P : SudokuPuzzle) :
    rowImbalanceIdx P = normalizedImbalance (rowClueCounts P) := rfl

/-- Column imbalance index `J_C` of puzzle `P`. -/
noncomputable def colImbalanceIdx (P : SudokuPuzzle) : ℝ :=
  normalizedImbalance (colClueCounts P)

lemma colImbalanceIdx_def (P : SudokuPuzzle) :
    colImbalanceIdx P = normalizedImbalance (colClueCounts P) := rfl

/-- Block imbalance index `J_B` of puzzle `P`. -/
noncomputable def blockImbalanceIdx (P : SudokuPuzzle) : ℝ :=
  normalizedImbalance (blockClueCounts P)

lemma blockImbalanceIdx_def (P : SudokuPuzzle) :
    blockImbalanceIdx P = normalizedImbalance (blockClueCounts P) := rfl

/-- Digit imbalance index `J_D` of puzzle `P`. -/
noncomputable def digitImbalanceIdx (P : SudokuPuzzle) : ℝ :=
  normalizedImbalance (digitClueCounts P)

lemma digitImbalanceIdx_def (P : SudokuPuzzle) :
    digitImbalanceIdx P = normalizedImbalance (digitClueCounts P) := rfl

/-- Average grid imbalance index `J_grid = (J_R + J_C + J_B) / 3` of puzzle `P`. -/
noncomputable def gridImbalanceIdx (P : SudokuPuzzle) : ℝ :=
  (rowImbalanceIdx P + colImbalanceIdx P + blockImbalanceIdx P) / 3

lemma gridImbalanceIdx_def (P : SudokuPuzzle) :
    gridImbalanceIdx P = (rowImbalanceIdx P + colImbalanceIdx P + blockImbalanceIdx P) / 3 := rfl

/-- The row imbalance index `rowImbalanceIdx P` always lies in `[0, 1]`. -/
theorem rowImbalanceIdx_mem_Icc (P : SudokuPuzzle) :
    0 ≤ rowImbalanceIdx P ∧ rowImbalanceIdx P ≤ 1 :=
  normalizedImbalance_mem_Icc (rowClueCounts_le_nine P)

/-- The column imbalance index `colImbalanceIdx P` always lies in `[0, 1]`. -/
theorem colImbalanceIdx_mem_Icc (P : SudokuPuzzle) :
    0 ≤ colImbalanceIdx P ∧ colImbalanceIdx P ≤ 1 :=
  normalizedImbalance_mem_Icc (colClueCounts_le_nine P)

/-- The block imbalance index `blockImbalanceIdx P` always lies in `[0, 1]`. -/
theorem blockImbalanceIdx_mem_Icc (P : SudokuPuzzle) :
    0 ≤ blockImbalanceIdx P ∧ blockImbalanceIdx P ≤ 1 :=
  normalizedImbalance_mem_Icc (blockClueCounts_le_nine P)

/-- The average grid imbalance index `gridImbalanceIdx P` always lies in `[0, 1]`. -/
theorem gridImbalanceIdx_mem_Icc (P : SudokuPuzzle) :
    0 ≤ gridImbalanceIdx P ∧ gridImbalanceIdx P ≤ 1 := by
  obtain ⟨hr0, hr1⟩ := rowImbalanceIdx_mem_Icc P
  obtain ⟨hc0, hc1⟩ := colImbalanceIdx_mem_Icc P
  obtain ⟨hb0, hb1⟩ := blockImbalanceIdx_mem_Icc P
  rw [gridImbalanceIdx_def]
  constructor <;> linarith

/-- On any solvable puzzle `P`, the digit imbalance index `digitImbalanceIdx P` lies in `[0, 1]`.
-/
theorem digitImbalanceIdx_mem_Icc (P : SudokuPuzzle) (h : ∃ z, IsCompletion P z) :
    0 ≤ digitImbalanceIdx P ∧ digitImbalanceIdx P ≤ 1 :=
  normalizedImbalance_mem_Icc (digitClueCounts_le_nine P h)

/-! ### Section 5: Direct-elimination candidates, total mass, and log-ambiguity -/

/-- Direct-elimination candidate digits for cell `c`, excluding digits present in given peers. -/
def directCandidates (P : SudokuPuzzle) (c : Cell) : Finset Digit :=
  Finset.univ.filter fun d : Digit ↦ ∀ u : Cell, u ≠ c → ShareUnit u c → P u.1 u.2 ≠ some d

lemma directCandidates_def (P : SudokuPuzzle) (c : Cell) :
    directCandidates P c =
      Finset.univ.filter fun d : Digit ↦ ∀ u : Cell, u ≠ c → ShareUnit u c → P u.1 u.2 ≠ some d :=
  rfl

@[simp, grind =]
lemma mem_directCandidates_iff {P : SudokuPuzzle} {c : Cell} {d : Digit} :
    d ∈ directCandidates P c ↔ ∀ u : Cell, u ≠ c → ShareUnit u c → P u.1 u.2 ≠ some d := by
  simp [directCandidates]

lemma card_directCandidates_le_nine (P : SudokuPuzzle) (c : Cell) :
    (directCandidates P c).card ≤ 9 := by
  simpa [directCandidates_def] using Finset.card_le_univ (directCandidates P c)

/-- Initially empty cells of puzzle `P`. -/
def emptyCells (P : SudokuPuzzle) : Finset Cell :=
  Finset.univ.filter fun c : Cell ↦ P c.1 c.2 = none

lemma emptyCells_def (P : SudokuPuzzle) :
    emptyCells P = Finset.univ.filter fun c : Cell ↦ P c.1 c.2 = none := rfl

@[simp, grind =]
lemma mem_emptyCells_iff {P : SudokuPuzzle} {c : Cell} :
    c ∈ emptyCells P ↔ P c.1 c.2 = none := by
  simp [emptyCells]

/-- The number of initially empty cells in `P` equals `81 - clueCount P`. -/
lemma card_emptyCells_eq (P : SudokuPuzzle) : (emptyCells P).card = 81 - clueCount P := by
  have hdisj : Disjoint (emptyCells P) (cluePositions P) := by
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    simp only [mem_emptyCells_iff, mem_cluePositions_iff] at hc1 hc2
    simp [hc1] at hc2
  have hunion : emptyCells P ∪ cluePositions P = Finset.univ := by
    ext c
    simp only [Finset.mem_union, mem_emptyCells_iff, mem_cluePositions_iff, Finset.mem_univ,
      iff_true]
    cases P c.1 c.2 <;> simp
  have hsum : (emptyCells P).card + clueCount P = 81 := by
    rw [clueCount_def, ← Finset.card_union_of_disjoint hdisj, hunion]
    simp
  omega

/-- Total direct-elimination candidate mass `M = ∑ |S_{ij}|` over initially empty cells. -/
def candidateMass (P : SudokuPuzzle) : ℕ :=
  ∑ c ∈ emptyCells P, (directCandidates P c).card

lemma candidateMass_def (P : SudokuPuzzle) :
    candidateMass P = ∑ c ∈ emptyCells P, (directCandidates P c).card := rfl

lemma candidateMass_le (P : SudokuPuzzle) : candidateMass P ≤ 9 * (81 - clueCount P) := by
  calc
    candidateMass P ≤ ∑ _c ∈ emptyCells P, 9 :=
      Finset.sum_le_sum fun c _ ↦ card_directCandidates_le_nine P c
    _ = 9 * (81 - clueCount P) := by
      rw [Finset.sum_const, smul_eq_mul, card_emptyCells_eq, mul_comm]

/-- Direct-elimination log-ambiguity `H_0 = ∑ log |S_{ij}|` over initially empty cells. -/
noncomputable def logAmbiguity (P : SudokuPuzzle) : ℝ :=
  ∑ c ∈ emptyCells P, Real.log ((directCandidates P c).card : ℝ)

lemma logAmbiguity_def (P : SudokuPuzzle) :
    logAmbiguity P = ∑ c ∈ emptyCells P, Real.log ((directCandidates P c).card : ℝ) := rfl

/-- In any puzzle `P` admitting completion `z`, the completed digit `z c.1 c.2` belongs to
`directCandidates P c`. -/
theorem mem_directCandidates_of_isCompletion {P : SudokuPuzzle} {z : SudokuGrid}
    (hz : IsCompletion P z) (c : Cell) : z c.1 c.2 ∈ directCandidates P c := by
  rw [mem_directCandidates_iff]
  intro u hne hunit hpu
  have hzu : z u.1 u.2 = z c.1 c.2 := hz.2 u.1 u.2 (z c.1 c.2) hpu
  exact hz.1.ne_of_shareUnit hne hunit hzu

/-- In any solvable puzzle `P` with completion `z`, every cell has at least one direct-elimination
candidate. -/
theorem one_le_card_directCandidates_of_isCompletion {P : SudokuPuzzle} {z : SudokuGrid}
    (hz : IsCompletion P z) (c : Cell) : 1 ≤ (directCandidates P c).card :=
  Finset.card_pos.mpr ⟨z c.1 c.2, mem_directCandidates_of_isCompletion hz c⟩

/-- On any solvable puzzle `P`, the direct-elimination log-ambiguity `logAmbiguity P` is
nonnegative. -/
theorem logAmbiguity_nonneg_of_isCompletion {P : SudokuPuzzle} (h : ∃ z, IsCompletion P z) :
    0 ≤ logAmbiguity P := by
  obtain ⟨z, hz⟩ := h
  rw [logAmbiguity_def]
  refine Finset.sum_nonneg fun c _ ↦ Real.log_nonneg ?_
  exact_mod_cast one_le_card_directCandidates_of_isCompletion hz c

/-- Direct-elimination log-ambiguity is bounded above by `(81 - clueCount P) * Real.log 9`. -/
theorem logAmbiguity_le (P : SudokuPuzzle) :
    logAmbiguity P ≤ ((81 - clueCount P : ℕ) : ℝ) * Real.log 9 := by
  rw [logAmbiguity_def]
  have hterm : ∀ c ∈ emptyCells P, Real.log ((directCandidates P c).card : ℝ) ≤ Real.log 9 := by
    intro c _
    by_cases h0 : (directCandidates P c).card = 0
    · simp only [h0, Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (by norm_num)
    · have hpos : (0 : ℝ) < (directCandidates P c).card :=
        Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
      have hle : ((directCandidates P c).card : ℝ) ≤ 9 :=
        Nat.cast_le.mpr (card_directCandidates_le_nine P c)
      exact Real.log_le_log hpos hle
  calc
    ∑ c ∈ emptyCells P, Real.log ((directCandidates P c).card : ℝ) ≤
        ∑ _c ∈ emptyCells P, Real.log 9 := Finset.sum_le_sum hterm
    _ = ((81 - clueCount P : ℕ) : ℝ) * Real.log 9 := by
      rw [Finset.sum_const, nsmul_eq_mul, card_emptyCells_eq]

/-! ### Section 6.2 & Appendix B.5: Nonnegative prediction clipping bounds -/

/-- Projection onto `[0, ∞)` cannot increase pointwise absolute error for nonnegative targets. -/
theorem abs_sub_max_zero_le {y yhat : ℝ} (hy : 0 ≤ y) :
    |y - max 0 yhat| ≤ |y - yhat| := by
  by_cases h : 0 ≤ yhat
  · rw [max_eq_right h]
  · have hlt : yhat < 0 := lt_of_not_ge h
    rw [max_eq_left hlt.le, sub_zero, abs_of_nonneg hy, abs_of_nonneg (by linarith)]
    linarith

/-- Projection onto `[0, ∞)` cannot increase pointwise squared error for nonnegative targets. -/
theorem sq_sub_max_zero_le {y yhat : ℝ} (hy : 0 ≤ y) :
    (y - max 0 yhat) ^ 2 ≤ (y - yhat) ^ 2 := by
  by_cases h : 0 ≤ yhat
  · rw [max_eq_right h]
  · have hlt : yhat < 0 := lt_of_not_ge h
    rw [max_eq_left hlt.le, sub_zero]
    nlinarith

/-- Finite-sample sum of absolute errors does not increase under `max 0` prediction clipping. -/
theorem sum_abs_sub_max_zero_le {α : Type*} (s : Finset α) {y yhat : α → ℝ}
    (hy : ∀ i ∈ s, 0 ≤ y i) :
    ∑ i ∈ s, |y i - max 0 (yhat i)| ≤ ∑ i ∈ s, |y i - yhat i| :=
  Finset.sum_le_sum fun i hi ↦ abs_sub_max_zero_le (hy i hi)

/-- Finite-sample sum of squared errors does not increase under `max 0` prediction clipping. -/
theorem sum_sq_sub_max_zero_le {α : Type*} (s : Finset α) {y yhat : α → ℝ}
    (hy : ∀ i ∈ s, 0 ≤ y i) :
    ∑ i ∈ s, (y i - max 0 (yhat i)) ^ 2 ≤ ∑ i ∈ s, (y i - yhat i) ^ 2 :=
  Finset.sum_le_sum fun i hi ↦ sq_sub_max_zero_le (hy i hi)

/-- Mean absolute error over a finite evaluation sample `s`. -/
noncomputable def sampleMAE {α : Type*} (s : Finset α) (y yhat : α → ℝ) : ℝ :=
  (∑ i ∈ s, |y i - yhat i|) / (s.card : ℝ)

lemma sampleMAE_def {α : Type*} (s : Finset α) (y yhat : α → ℝ) :
    sampleMAE s y yhat = (∑ i ∈ s, |y i - yhat i|) / (s.card : ℝ) := rfl

/-- Mean squared error over a finite evaluation sample `s`. -/
noncomputable def sampleMSE {α : Type*} (s : Finset α) (y yhat : α → ℝ) : ℝ :=
  (∑ i ∈ s, (y i - yhat i) ^ 2) / (s.card : ℝ)

lemma sampleMSE_def {α : Type*} (s : Finset α) (y yhat : α → ℝ) :
    sampleMSE s y yhat = (∑ i ∈ s, (y i - yhat i) ^ 2) / (s.card : ℝ) := rfl

/-- Nonnegative clipping does not increase finite-sample MAE for nonnegative outcomes. -/
theorem sampleMAE_clip_zero_le {α : Type*} (s : Finset α) {y yhat : α → ℝ}
    (hy : ∀ i ∈ s, 0 ≤ y i) :
    sampleMAE s y (fun i ↦ max 0 (yhat i)) ≤ sampleMAE s y yhat :=
  div_le_div_of_nonneg_right (sum_abs_sub_max_zero_le s hy) (Nat.cast_nonneg _)

/-- Nonnegative clipping does not increase finite-sample MSE for nonnegative outcomes. -/
theorem sampleMSE_clip_zero_le {α : Type*} (s : Finset α) {y yhat : α → ℝ}
    (hy : ∀ i ∈ s, 0 ≤ y i) :
    sampleMSE s y (fun i ↦ max 0 (yhat i)) ≤ sampleMSE s y yhat :=
  div_le_div_of_nonneg_right (sum_sq_sub_max_zero_le s hy) (Nat.cast_nonneg _)

end Papers.arxiv_2610_37411
