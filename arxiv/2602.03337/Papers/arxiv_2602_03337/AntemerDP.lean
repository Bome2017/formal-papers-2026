module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Florian Ingels, Antoine Limasset, Camille
   Marchet, Mikaël Salson, "Vigemers: on the number of $k$-mers sharing the same XOR-based
   minimizer", arXiv:2602.03337 (v1), https://arxiv.org/abs/2602.03337. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_03337.Preprocessing

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card

/-!
# Bottom-Up Antemer Dynamic Programming (Appendix A.2, Lemma 10)

This module formalizes the iterative row-range and transition accumulation primitives together with
the genuine bottom-up antemer dynamic programming algorithm and exact cost instrumentation from
Appendix A.2 (`\label{lemma:antemers_computation}`) of Florian Ingels, Antoine Limasset, Camille
Marchet, and Mikaël Salson, *Vigemers: on the number of $k$-mers sharing the same XOR-based
minimizer* (`arXiv:2602.03337v1`):

1. **Iterative DP row primitives**: `sumRowRange`, `sumTransitions`, and `buildRowWithSteps`
   accumulate range sums, transition sums, and DP rows while tracking elementary operation counts.
2. **Bottom-up antemer dynamic programming (`\label{lemma:antemers_computation}`)**:
   `buildAntemerTableWithCost` (`buildAntemerTable`, `antemerDPSteps`, `antemerDPCells`) fills rows
   `0 .. αmax` iteratively from `prep : PreprocessTables α m` and previously computed rows
   `0 .. α' - 1`, evaluating diagonal entries $A_i(i)$ in $O(i)$ steps via `evalSelfAntemer`, and
   proves `buildAntemerTable_correct`, `buildAntemerTable_totals_eq`, and `antemerDPSteps_le_succ`.

## Main declarations

- `Papers.arxiv_2602_03337.sumRowRange`, `Papers.arxiv_2602_03337.sumTransitions`,
  `Papers.arxiv_2602_03337.buildRowWithSteps`: iterative row-range and transition primitives.
- `Papers.arxiv_2602_03337.evalSelfAntemer`, `Papers.arxiv_2602_03337.AntemerDPTable`,
  `Papers.arxiv_2602_03337.buildAntemerTableWithCost`,
  `Papers.arxiv_2602_03337.buildAntemerTable`,
  `Papers.arxiv_2602_03337.antemerDPSteps`,
  `Papers.arxiv_2602_03337.antemerDPCells`,
  `Papers.arxiv_2602_03337.buildAntemerTable_correct`,
  `Papers.arxiv_2602_03337.buildAntemerTable_totals_eq`,
  `Papers.arxiv_2602_03337.antemerDPSteps_le_succ`: bottom-up antemer DP, correctness, and
  elementary step bound.

## Source correspondence

- `appendix.tex` (Appendix A.2, lines 12–17 and 32–34,
  `\label{lemma:antemers_computation}`): `AntemerDPTable`, `buildAntemerTableWithCost`,
  `buildAntemerTable`, `antemerDPSteps`, `antemerDPCells`, `buildAntemerTable_correct`,
  `antemerDPSteps_le_succ`.
-/

public section

namespace Papers.arxiv_2602_03337

open scoped BigOperators

section AntemerDP

variable {α : Type*} {m : ℕ}

private theorem array_getD_eq_getElem {β : Type*} (arr : Array β) (i : ℕ) (d : β)
    (hi : i < arr.size) : arr.getD i d = arr[i]'hi := by
  simp [Array.getD, hi]

/-! ### 1. Iterative Row-Range and Transition Accumulation Primitives -/

/-- Iteratively sum `row[i']` for `lo ≤ i' ≤ hi`, returning `(sum, steps)`. -/
def sumRowRange (row : Array ℕ) (lo hi : ℕ) : ℕ × ℕ :=
  if hi < lo then (0, 1)
  else
    let len := hi + 1 - lo
    (sumArrayMap (Array.range len) (fun d ↦ row.getD (lo + d) 0), len)

/-- The first component of `sumRowRange row lo hi` equals
`∑ i' ∈ Finset.Icc lo hi, row.getD i' 0`. -/
theorem sumRowRange_fst (row : Array ℕ) (lo hi : ℕ) :
    (sumRowRange row lo hi).1 = ∑ i' ∈ Finset.Icc lo hi, row.getD i' 0 := by
  rw [sumRowRange]
  by_cases hlt : hi < lo
  · simp [hlt]
  · simp only [hlt, ↓reduceIte]
    have hmap : Array.range (hi + 1 - lo) = (Array.range (hi + 1 - lo)).map id := by simp
    rw [hmap, sumArrayMap_range_map]
    refine Finset.sum_bij (fun d _ ↦ lo + d) (fun d hd ↦ ?_) (fun d₁ _ d₂ _ h ↦ by omega)
      (fun i' hi' ↦ ?_) (fun _ _ ↦ rfl)
    · rw [Finset.mem_range] at hd
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · rw [Finset.mem_Icc] at hi'
      exact ⟨i' - lo, Finset.mem_range.mpr (by omega), by omega⟩

/-- The step count of `sumRowRange row lo hi` is at most `(hi + 1 - lo) + 1`. -/
theorem sumRowRange_snd_le (row : Array ℕ) (lo hi : ℕ) :
    (sumRowRange row lo hi).2 ≤ (hi + 1 - lo) + 1 := by
  rw [sumRowRange]
  split_ifs <;> dsimp only <;> omega

private def sumTransitionsAux (nz : Array ℕ) (f : ℕ → ℕ × ℕ) : ℕ → ℕ × ℕ
  | 0 => (0, 0)
  | k + 1 =>
    let prev := sumTransitionsAux nz f k
    let cur := f (nz.getD k 0)
    (prev.1 + cur.1, prev.2 + cur.2)

/-- Iteratively accumulate `(value, steps)` pairs `f t` across all transition offsets `t ∈ nz`. -/
def sumTransitions (nz : Array ℕ) (f : ℕ → ℕ × ℕ) : ℕ × ℕ :=
  sumTransitionsAux nz f nz.size

/-- Both components of `sumTransitions nz f` agree with `sumArrayMap` over `nz`. -/
theorem sumTransitions_eq (nz : Array ℕ) (f : ℕ → ℕ × ℕ) :
    (sumTransitions nz f).1 = sumArrayMap nz (fun t ↦ (f t).1) ∧
    (sumTransitions nz f).2 = sumArrayMap nz (fun t ↦ (f t).2) := by
  suffices ∀ k ≤ nz.size,
      (sumTransitionsAux nz f k).1 = ∑ idx ∈ Finset.range k, (f (nz.getD idx 0)).1 ∧
      (sumTransitionsAux nz f k).2 = ∑ idx ∈ Finset.range k, (f (nz.getD idx 0)).2 by
    obtain ⟨h1, h2⟩ := this nz.size le_rfl
    have hmap : nz = (Array.range nz.size).map (fun idx ↦ nz.getD idx 0) := by
      ext idx h1' h2'
      · simp
      · simp only [Array.getElem_map, Array.getElem_range]
        exact (array_getD_eq_getElem nz idx 0 h1').symm
    refine ⟨?_, ?_⟩
    · rw [sumTransitions, h1, ← sumArrayMap_range_map nz.size (fun idx ↦ nz.getD idx 0)
        (fun t ↦ (f t).1), ← hmap]
    · rw [sumTransitions, h2, ← sumArrayMap_range_map nz.size (fun idx ↦ nz.getD idx 0)
        (fun t ↦ (f t).2), ← hmap]
  intro k _
  induction k with
  | zero => simp [sumTransitionsAux]
  | succ k ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    simp [sumTransitionsAux, ih1, ih2, Finset.sum_range_succ]

private def buildRowWithStepsAux (f : ℕ → ℕ × ℕ) : ℕ → Array ℕ × ℕ
  | 0 => (#[], 0)
  | k + 1 =>
    let prev := buildRowWithStepsAux f k
    let cur := f k
    (prev.1.push cur.1, prev.2 + cur.2)

/-- Iteratively construct a DP row of length `len` while summing cell step counts `(f i).2`. -/
def buildRowWithSteps (len : ℕ) (f : ℕ → ℕ × ℕ) : Array ℕ × ℕ :=
  buildRowWithStepsAux f len

/-- Size of the row produced by `buildRowWithSteps len f`. -/
@[simp]
theorem buildRowWithSteps_size (len : ℕ) (f : ℕ → ℕ × ℕ) :
    (buildRowWithSteps len f).1.size = len := by
  rw [buildRowWithSteps]
  induction len with
  | zero => rfl
  | succ k ih => simp [buildRowWithStepsAux, ih]

/-- Entry `i` of `buildRowWithSteps len f` equals `(f i).1`. -/
theorem buildRowWithSteps_getElem (len : ℕ) (f : ℕ → ℕ × ℕ) :
    ∀ i (hi : i < len),
      (buildRowWithSteps len f).1[i]'(by rw [buildRowWithSteps_size]; exact hi) = (f i).1 := by
  induction len with
  | zero => intro _ hi; exact False.elim (by omega)
  | succ k ih =>
    intro i hi
    by_cases hlt : i < k
    · simp only [buildRowWithSteps, buildRowWithStepsAux]
      rw [Array.getElem_push_lt (by rw [← buildRowWithSteps, buildRowWithSteps_size]; exact hlt)]
      exact ih i hlt
    · have heq : i = k := by omega
      subst heq
      have hsz : (buildRowWithStepsAux f i).1.size = i := buildRowWithSteps_size i f
      have hget : ((buildRowWithStepsAux f i).1.push (f i).1)[i]'(by simp [hsz]) =
          ((buildRowWithStepsAux f i).1.push (f i).1)[(buildRowWithStepsAux f i).1.size]'(by
            simp) := by congr 1; exact hsz.symm
      simpa [buildRowWithSteps, buildRowWithStepsAux] using hget.trans Array.getElem_push_eq

/-- Uniform upper bound on the step count of `buildRowWithSteps len f`. -/
theorem buildRowWithSteps_steps_le (len B : ℕ) (f : ℕ → ℕ × ℕ)
    (hB : ∀ i < len, (f i).2 ≤ B) :
    (buildRowWithSteps len f).2 ≤ len * B := by
  rw [buildRowWithSteps]
  induction len with
  | zero => simp [buildRowWithStepsAux]
  | succ k ih =>
    simp only [buildRowWithStepsAux, Nat.succ_mul]
    exact Nat.add_le_add (ih fun i hi ↦ hB i (by omega)) (hB k (by omega))

/-! ### 2. Bottom-Up Antemer Dynamic Programming (`\label{lemma:antemers_computation}`) -/

private def evalSelfAntemerAux (rRow : Array Ordering) (sInds : Array ℕ) (i : ℕ) : ℕ → ℕ
  | 0 => 1
  | t + 1 =>
    let prev := evalSelfAntemerAux rRow sInds i t
    let j := t + 1
    let r := rRow.getD j Ordering.lt
    let gtBit := if r == Ordering.gt then 1 else 0
    let eqBit := if r == Ordering.eq then 1 else 0
    prev * (gtBit + eqBit * sInds.getD (i - j) 0)

/-- Evaluate the diagonal antemer product
$A_i(i) = \prod_{j=1}^i (\mathbf{R}_{i,j}^> + \mathbf{R}_{i,j}^= \cdot \mathbf{S}_{i-j})$
iteratively from `prep.autocorrMat` and `prep.suffixInds` in `i + 1` steps. -/
def evalSelfAntemer (prep : PreprocessTables α m) (i : ℕ) : ℕ × ℕ :=
  (evalSelfAntemerAux (prep.autocorrMat.getD i #[]) prep.suffixInds i i, i + 1)

private theorem evalSelfAntemer_eq [AddCommGroup α] [LinearOrder α] [Fintype α]
    (w γ : List.Vector α m) (k : ℕ) {i : ℕ} (him : i ≤ m) :
    (evalSelfAntemer (computePreprocessTables w γ k) i).1 = antemerCountPrefix w γ i i := by
  set prep := computePreprocessTables w γ k
  have hrRow : prep.autocorrMat.getD i #[] = prep.autocorrMat[i]'(by simp [prep]; omega) :=
    array_getD_eq_getElem _ _ _ (by simp [prep]; omega)
  have hprod : ∀ t ≤ i,
      evalSelfAntemerAux (prep.autocorrMat[i]'(by simp [prep]; omega)) prep.suffixInds i t =
        ∏ j ∈ Finset.Icc 1 t,
          (autocorrGt w γ i j + autocorrEq w γ i j * antemerSuffixInd w γ (i - j)) := by
    intro t ht
    induction t with
    | zero => simp [evalSelfAntemerAux]
    | succ t ih =>
      have hIcc : Finset.Icc 1 (t + 1) = insert (t + 1) (Finset.Icc 1 t) := by
        ext x; simp [Finset.mem_Icc]; omega
      have hnotmem : t + 1 ∉ Finset.Icc 1 t := by simp [Finset.mem_Icc]
      rw [evalSelfAntemerAux, ih (by omega), hIcc, Finset.prod_insert hnotmem, mul_comm]
      congr 1
      have hr_sz : (prep.autocorrMat[i]'(by simp [prep]; omega)).size = m + 1 :=
        computePreprocessTables_autocorrMat_row_size w γ k (by omega)
      have hr_get : (prep.autocorrMat[i]'(by simp [prep]; omega)).getD (t + 1) Ordering.lt =
          autocorr w γ i (t + 1) := by
        rw [array_getD_eq_getElem _ _ _ (by omega)]
        exact computePreprocessTables_autocorrMat_get w γ k (by omega) (by omega) him
      have hs_get : prep.suffixInds.getD (i - (t + 1)) 0 = antemerSuffixInd w γ (i - (t + 1)) := by
        rw [array_getD_eq_getElem _ _ _ (by simp [prep]; omega)]
        exact computePreprocessTables_suffixInds_get w γ k (by omega)
      rw [hr_get, hs_get, autocorrGt_def, autocorrEq_def]
      cases autocorr w γ i (t + 1) <;> rfl
  rw [evalSelfAntemer, hrRow, hprod i le_rfl]
  exact (antemerCountPrefix_self w γ him).symm

/-- Explicit bottom-up dynamic programming table of dimensions `(αmax + 1) × (iMax w γ + 1)`
storing `A_i(α')` and `A(α')` for all `0 ≤ α' ≤ αmax`. -/
@[ext]
structure AntemerDPTable (α : Type*) (m : ℕ) where
  /-- Table rows `prefixRows[α'][i] = A_i(α')` for `0 ≤ α' ≤ αmax` and `0 ≤ i ≤ iMax w γ`. -/
  prefixRows : Array (Array ℕ)
  /-- Row totals `totals[α'] = A(α')` for `0 ≤ α' ≤ αmax`. -/
  totals : Array ℕ

private def stepAntemerCell (prep : PreprocessTables α m)
    (prevRows : Array (Array ℕ)) (prevTotals : Array ℕ) (α' i : ℕ) : ℕ × ℕ :=
  if prep.wIdx.size = 0 then (0, 1)
  else if α' < i then (0, 1)
  else if i = 0 then
    (prep.specCards.getD 1 0 * prevTotals.getD (α' - 1) 0, 2)
  else if i = α' then
    evalSelfAntemer prep i
  else
    let zPart := prep.antZeroCards.getD i 0 * prevTotals.getD (α' - (i + 1)) 0
    let tr := sumTransitions (prep.antNonzeroVecs.getD i #[]) fun t ↦
      sumRowRange (prevRows.getD (α' + 1 - t) #[]) (i + 2 - t) prep.imax
    (zPart + tr.1, 2 + tr.2)

private def buildAntemerRowsAux (prep : PreprocessTables α m) :
    ℕ → Array (Array ℕ) × Array ℕ × ℕ
  | 0 =>
    let row₀ := (Array.range (prep.imax + 1)).map fun i ↦ if i = 0 then 1 else 0
    (#[row₀], #[1], prep.imax + 2)
  | α' + 1 =>
    let prev := buildAntemerRowsAux prep α'
    let rowPair := buildRowWithSteps (prep.imax + 1)
      (stepAntemerCell prep prev.1 prev.2.1 (α' + 1))
    let totPair := if prep.wIdx.size = 0 then (0, 1)
      else sumRowRange rowPair.1 0 prep.imax
    (prev.1.push rowPair.1, prev.2.1.push totPair.1,
     prev.2.2 + rowPair.2 + totPair.2)

/-- Genuine bottom-up iterative builder for `AntemerDPTable` up to length `αmax`, returning
`(table, steps, cells)`. -/
def buildAntemerTableWithCost (prep : PreprocessTables α m) (αmax : ℕ) :
    AntemerDPTable α m × ℕ × ℕ :=
  let res := buildAntemerRowsAux prep αmax
  ({ prefixRows := res.1, totals := res.2.1 }, res.2.2, (prep.imax + 2) * (αmax + 1))

/-- Bottom-up `AntemerDPTable` up to `αmax` computed from `prep : PreprocessTables α m`. -/
@[expose] def buildAntemerTable (prep : PreprocessTables α m) (αmax : ℕ) : AntemerDPTable α m :=
  (buildAntemerTableWithCost prep αmax).1

/-- Elementary step count executed by `buildAntemerTableWithCost prep αmax`. -/
@[expose] def antemerDPSteps (prep : PreprocessTables α m) (αmax : ℕ) : ℕ :=
  (buildAntemerTableWithCost prep αmax).2.1

/-- Allocated cell count `(prep.imax + 2) * (αmax + 1)` of `buildAntemerTableWithCost prep αmax`. -/
@[expose] def antemerDPCells (prep : PreprocessTables α m) (αmax : ℕ) : ℕ :=
  (buildAntemerTableWithCost prep αmax).2.2

@[simp]
theorem antemerDPCells_eq (prep : PreprocessTables α m) (αmax : ℕ) :
    antemerDPCells prep αmax = (prep.imax + 2) * (αmax + 1) := by
  rfl

private theorem buildAntemerRowsAux_fst_size (prep : PreprocessTables α m) :
    ∀ αmax : ℕ, (buildAntemerRowsAux prep αmax).1.size = αmax + 1
  | 0 => rfl
  | n + 1 => by simp [buildAntemerRowsAux, buildAntemerRowsAux_fst_size prep n]

private theorem buildAntemerRowsAux_snd_size (prep : PreprocessTables α m) :
    ∀ αmax : ℕ, (buildAntemerRowsAux prep αmax).2.1.size = αmax + 1
  | 0 => rfl
  | n + 1 => by simp [buildAntemerRowsAux, buildAntemerRowsAux_snd_size prep n]

private theorem buildAntemerRowsAux_row_size (prep : PreprocessTables α m) :
    ∀ αmax α' (hα : α' < (buildAntemerRowsAux prep αmax).1.size),
      ((buildAntemerRowsAux prep αmax).1[α']'hα).size = prep.imax + 1
  | 0, α', hα => by
    have : α' = 0 := by simp [buildAntemerRowsAux] at hα; omega
    subst this; simp [buildAntemerRowsAux]
  | n + 1, α', hα => by
    have hs1 := buildAntemerRowsAux_fst_size prep n
    simp only [buildAntemerRowsAux] at hα ⊢
    by_cases hlt : α' < n + 1
    · rw [Array.getElem_push_lt (by rw [hs1]; exact hlt)]
      exact buildAntemerRowsAux_row_size prep n α' (by rw [hs1]; exact hlt)
    · have heq : α' = (buildAntemerRowsAux prep n).1.size := by simp [hs1] at hα; omega
      subst heq
      rw [Array.getElem_push_eq, buildRowWithSteps_size]

@[simp]
theorem buildAntemerTable_prefixRows_size (prep : PreprocessTables α m) (αmax : ℕ) :
    (buildAntemerTable prep αmax).prefixRows.size = αmax + 1 :=
  buildAntemerRowsAux_fst_size prep αmax

@[simp]
theorem buildAntemerTable_totals_size (prep : PreprocessTables α m) (αmax : ℕ) :
    (buildAntemerTable prep αmax).totals.size = αmax + 1 :=
  buildAntemerRowsAux_snd_size prep αmax

@[simp]
theorem buildAntemerTable_row_size (prep : PreprocessTables α m) (αmax α' : ℕ)
    (hα : α' < (buildAntemerTable prep αmax).prefixRows.size) :
    ((buildAntemerTable prep αmax).prefixRows[α']'hα).size = prep.imax + 1 :=
  buildAntemerRowsAux_row_size prep αmax α' hα

/-- Every entry of `buildAntemerTable (computePreprocessTables w γ k) αmax` equals the combinatorial
counts `A_i(α')` and `A(α')` when `1 ≤ m`. -/
theorem buildAntemerTable_correct [AddCommGroup α] [Module (ZMod 2) α] [LinearOrder α]
    [Fintype α] (w γ : List.Vector α m) (k : ℕ) (hm : 1 ≤ m) (αmax : ℕ) :
    let prep := computePreprocessTables w γ k
    let tbl := buildAntemerTable prep αmax
    tbl.prefixRows.size = αmax + 1 ∧
    tbl.totals.size = αmax + 1 ∧
    (∀ α' (hα : α' ≤ αmax),
      (tbl.prefixRows[α']'(by simp [tbl]; omega)).size = iMax w γ + 1 ∧
      tbl.totals[α']'(by simp [tbl]; omega) = antemerCount w γ α' ∧
      ∀ i (hi : i ≤ iMax w γ),
        (tbl.prefixRows[α']'(by simp [tbl]; omega))[i]'(by
          simp [tbl, prep]; omega) = antemerCountPrefix w γ i α') := by
  set prep := computePreprocessTables w γ k
  have himax_eq : prep.imax = iMax w γ := computePreprocessTables_imax w γ k
  have hw_sz : prep.wIdx.size = m := computePreprocessTables_wIdx_size w γ k
  have hw_ne : prep.wIdx.size ≠ 0 := by omega
  suffices hmain : ∀ n : ℕ, ∀ α' (hα : α' ≤ n),
      (buildAntemerTable prep n).totals[α']'(by simp; omega) = antemerCount w γ α' ∧
      ∀ i (hi : i ≤ iMax w γ),
        ((buildAntemerTable prep n).prefixRows[α']'(by simp; omega))[i]'(by
          simp [himax_eq]; omega) = antemerCountPrefix w γ i α' by
    refine ⟨by simp, by simp, fun α' hα ↦ ⟨by simp, (hmain αmax α' hα).1,
      (hmain αmax α' hα).2⟩⟩
  intro n
  induction n with
  | zero =>
    intro α' hα
    have hα0 : α' = 0 := by omega
    subst hα0
    refine ⟨by simp [buildAntemerTable, buildAntemerTableWithCost, buildAntemerRowsAux],
      fun i _ ↦ ?_⟩
    simp only [buildAntemerTable, buildAntemerTableWithCost, buildAntemerRowsAux,
      Array.getElem_singleton, Array.getElem_map, Array.getElem_range]
    cases i with
    | zero => simp [antemerCountPrefix_zero_zero]
    | succ i' =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
      exact (antemerCountPrefix_eq_zero_of_lt w γ (Nat.succ_pos i')).symm
  | succ n ih =>
    intro α' hα
    have hs1 := buildAntemerRowsAux_fst_size prep n
    have hs2 := buildAntemerRowsAux_snd_size prep n
    by_cases hlt : α' ≤ n
    · have hpush_tot : (buildAntemerTable prep (n + 1)).totals[α']'(by simp; omega) =
          (buildAntemerTable prep n).totals[α']'(by simp; omega) := by
        simp only [buildAntemerTable, buildAntemerTableWithCost, buildAntemerRowsAux]
        exact Array.getElem_push_lt (by rw [hs2]; omega)
      have hpush_row : (buildAntemerTable prep (n + 1)).prefixRows[α']'(by simp; omega) =
          (buildAntemerTable prep n).prefixRows[α']'(by simp; omega) := by
        simp only [buildAntemerTable, buildAntemerTableWithCost, buildAntemerRowsAux]
        exact Array.getElem_push_lt (by rw [hs1]; omega)
      refine ⟨hpush_tot.trans (ih α' hlt).1, fun i hi ↦ ?_⟩
      have hcell : ((buildAntemerTable prep (n + 1)).prefixRows[α']'(by simp; omega))[i]'(by
            simp [himax_eq]; omega) =
          ((buildAntemerTable prep n).prefixRows[α']'(by simp; omega))[i]'(by
            simp [himax_eq]; omega) := by congr 1
      exact hcell.trans ((ih α' hlt).2 i hi)
    · have heq : α' = n + 1 := by omega
      subst heq
      set prev := buildAntemerRowsAux prep n
      set rowPair :=
        buildRowWithSteps (prep.imax + 1) (stepAntemerCell prep prev.1 prev.2.1 (n + 1))
      have hrow_eq : (buildAntemerTable prep (n + 1)).prefixRows[n + 1]'(by simp) = rowPair.1 := by
        have hidx : (prev.1.push rowPair.1)[n + 1]'(by simp [prev, hs1]) =
            (prev.1.push rowPair.1)[prev.1.size]'(by simp) := by congr 1; exact hs1.symm
        simpa [buildAntemerTable, buildAntemerTableWithCost, buildAntemerRowsAux, prev, rowPair]
          using hidx.trans Array.getElem_push_eq
      have hcells : ∀ i (hi : i ≤ iMax w γ),
          rowPair.1[i]'(by rw [buildRowWithSteps_size, himax_eq]; omega) =
            antemerCountPrefix w γ i (n + 1) := by
        intro i hi
        rw [buildRowWithSteps_getElem _ _ i (by rw [himax_eq]; omega)]
        simp only [stepAntemerCell, hw_ne, ↓reduceIte]
        split_ifs with hlt_i hi0 hdiag
        · exact (antemerCountPrefix_eq_zero_of_lt w γ hlt_i).symm
        · subst hi0
          have hsc : prep.specCards.getD 1 0 = (specAlphabet w γ 1).card := by
            rw [array_getD_eq_getElem _ _ _ (by simp [prep])]
            exact computePreprocessTables_specCards_get w γ k (by omega)
          have htot : prev.2.1.getD n 0 = antemerCount w γ n := by
            rw [array_getD_eq_getElem _ _ _ (by dsimp only [prev]; rw [hs2]; omega)]
            exact (ih n le_rfl).1
          simp only [Nat.add_sub_cancel]
          rw [hsc, htot]
          exact (antemerCountPrefix_zero_succ w γ hm n).symm
        · have him_le : i ≤ m := le_of_lt (lt_of_le_of_lt hi (iMax_lt_of_pos w γ hm))
          subst hdiag
          exact evalSelfAntemer_eq w γ k him_le
        · have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
          have him_lt : i < m := lt_of_le_of_lt hi (iMax_lt_of_pos w γ hm)
          have hi_min : i < min (n + 1) (iMax w γ + 1) := by omega
          obtain ⟨hz_eq, _, hnz_sum, _⟩ := computePreprocessTables_antemer_spec w γ k hi1 him_lt
          have hzc : prep.antZeroCards.getD i 0 = (antemerAlphabetZero w γ i).card := by
            rw [array_getD_eq_getElem _ _ _ (by simp [prep, him_lt])]
            exact hz_eq
          have hztot : prev.2.1.getD (n + 1 - (i + 1)) 0 = antemerCount w γ (n + 1 - (i + 1)) := by
            rw [array_getD_eq_getElem _ _ _ (by dsimp only [prev]; rw [hs2]; omega)]
            exact (ih (n + 1 - (i + 1)) (by omega)).1
          have hnz_get : prep.antNonzeroVecs.getD i #[] =
              prep.antNonzeroVecs[i]'(by simp [prep, him_lt]) :=
            array_getD_eq_getElem _ _ _ (by simp [prep, him_lt])
          dsimp only
          rw [hzc, hztot, (sumTransitions_eq _ _).1, hnz_get, hnz_sum,
            antemerCountPrefix_general w γ hm hi1 hi_min]
          congr 1
          refine Finset.sum_congr rfl fun a ha ↦ ?_
          have hTne : prefixLetterVec w γ i a ≠ 0 := (Finset.mem_filter.mp ha).2
          have h2 : 2 ≤ prefixLetterVec w γ i a :=
            two_le_prefixLetterVec_of_ne_zero w γ hi1 (le_of_lt him_lt) a hTne
          have hle_T : prefixLetterVec w γ i a ≤ i + 1 :=
            prefixLetterVec_le w γ hi1 (le_of_lt him_lt) a
          have hrIdx_le : n + 1 + 1 - prefixLetterVec w γ i a ≤ n := by omega
          have hrIdx_eq : n + 1 + 1 - prefixLetterVec w γ i a =
              n + 1 - prefixLetterVec w γ i a + 1 := by omega
          set rIdx := n + 1 + 1 - prefixLetterVec w γ i a
          have hrow_prev : prev.1.getD rIdx #[] =
              prev.1[rIdx]'(by dsimp only [prev]; rw [hs1]; omega) :=
            array_getD_eq_getElem _ _ _ (by dsimp only [prev]; rw [hs1]; omega)
          rw [hrow_prev, sumRowRange_fst, himax_eq]
          refine Finset.sum_congr rfl fun i' hi' ↦ ?_
          rw [Finset.mem_Icc] at hi'
          have hprev_r_sz : (prev.1[rIdx]'(by dsimp only [prev]; rw [hs1]; omega)).size =
              iMax w γ + 1 := by
            rw [buildAntemerRowsAux_row_size prep n rIdx _, himax_eq]
          rw [array_getD_eq_getElem _ _ _ (by omega), ← hrIdx_eq]
          exact (ih rIdx hrIdx_le).2 i' hi'.2
      have htot_eq : (buildAntemerTable prep (n + 1)).totals[n + 1]'(by simp) =
          antemerCount w γ (n + 1) := by
        have hidx : (prev.2.1.push (if prep.wIdx.size = 0 then (0, 1)
            else sumRowRange rowPair.1 0 prep.imax).1)[n + 1]'(by simp [prev, hs2]) =
            (prev.2.1.push (if prep.wIdx.size = 0 then (0, 1)
              else sumRowRange rowPair.1 0 prep.imax).1)[prev.2.1.size]'(by simp) := by
          congr 1; exact hs2.symm
        have hpush : (buildAntemerTable prep (n + 1)).totals[n + 1]'(by simp) =
            (sumRowRange rowPair.1 0 prep.imax).1 := by
          simpa [buildAntemerTable, buildAntemerTableWithCost, buildAntemerRowsAux, prev, rowPair,
            hw_ne] using hidx.trans Array.getElem_push_eq
        rw [hpush, sumRowRange_fst, himax_eq, antemerCount_eq_sum_iMax w γ hm (n + 1)]
        have hIcc_range : Finset.Icc 0 (iMax w γ) = Finset.range (iMax w γ + 1) := by
          ext x; simp [Finset.mem_Icc, Finset.mem_range]
        rw [hIcc_range]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_range] at hi
        rw [array_getD_eq_getElem _ _ _ (by rw [buildRowWithSteps_size, himax_eq]; exact hi)]
        exact hcells i (by omega)
      refine ⟨htot_eq, fun i hi ↦ ?_⟩
      have hcell : ((buildAntemerTable prep (n + 1)).prefixRows[n + 1]'(by simp))[i]'(by
            simp [himax_eq]; omega) =
          rowPair.1[i]'(by rw [buildRowWithSteps_size, himax_eq]; omega) := by
        congr 1
      exact hcell.trans (hcells i hi)

/-- Unconditional row-total agreement `totals[α'] = antemerCount w γ α'` for all `m : ℕ` (including
`m = 0`). -/
theorem buildAntemerTable_totals_eq [AddCommGroup α] [Module (ZMod 2) α] [LinearOrder α]
    [Fintype α] (w γ : List.Vector α m) (k αmax α' : ℕ) (hα : α' ≤ αmax) :
    (buildAntemerTable (computePreprocessTables w γ k) αmax).totals[α']'(by simp; omega) =
      antemerCount w γ α' := by
  by_cases hm : 1 ≤ m
  · exact ((buildAntemerTable_correct w γ k hm αmax).2.2 α' hα).2.1
  · have hm0 : m = 0 := by omega
    subst hm0
    set prep := computePreprocessTables w γ k
    have hw0 : prep.wIdx.size = 0 := computePreprocessTables_wIdx_size w γ k
    induction αmax with
    | zero =>
      have : α' = 0 := by omega
      subst this
      simp [buildAntemerTable, buildAntemerTableWithCost, buildAntemerRowsAux]
    | succ n ih =>
      have hs2 := buildAntemerRowsAux_snd_size prep n
      by_cases hlt : α' ≤ n
      · have hpush : (buildAntemerTable prep (n + 1)).totals[α']'(by simp; omega) =
            (buildAntemerTable prep n).totals[α']'(by simp; omega) := by
          simp only [buildAntemerTable, buildAntemerTableWithCost, buildAntemerRowsAux]
          exact Array.getElem_push_lt (by rw [hs2]; omega)
        exact hpush.trans (ih hlt)
      · have heq : α' = n + 1 := by omega
        subst heq
        have hidx : ((buildAntemerRowsAux prep n).2.1.push
            (if prep.wIdx.size = 0 then (0, 1)
             else sumRowRange
               (buildRowWithSteps (prep.imax + 1)
                 (stepAntemerCell prep (buildAntemerRowsAux prep n).1
                   (buildAntemerRowsAux prep n).2.1 (n + 1))).1 0 prep.imax).1)[n + 1]'(by
              simp [hs2]) =
            ((buildAntemerRowsAux prep n).2.1.push
              (if prep.wIdx.size = 0 then (0, 1)
               else sumRowRange
                 (buildRowWithSteps (prep.imax + 1)
                   (stepAntemerCell prep (buildAntemerRowsAux prep n).1
                     (buildAntemerRowsAux prep n).2.1 (n + 1))).1 0 prep.imax).1)[
              (buildAntemerRowsAux prep n).2.1.size]'(by simp) := by congr 1; exact hs2.symm
        have hpush : (buildAntemerTable prep (n + 1)).totals[n + 1]'(by simp) = 0 := by
          simpa [buildAntemerTable, buildAntemerTableWithCost, buildAntemerRowsAux, hw0]
            using hidx.trans Array.getElem_push_eq
        exact hpush.trans (antemerCount_eq_zero_of_m_zero w γ (Nat.succ_pos n)).symm

private theorem antemer_row_arith {sigma imax : ℕ} (hs : 1 ≤ sigma) :
    (imax + 1) * (4 * (sigma * (imax + 1))) + ((imax + 1) + 1) ≤
      6 * (sigma * (imax + 1) ^ 2) := by
  have hsq : 1 ≤ (imax + 1) ^ 2 := Nat.one_le_pow 2 (imax + 1) (by omega)
  have h1 : 1 ≤ sigma * (imax + 1) ^ 2 := Nat.mul_pos hs hsq
  have h2 : imax + 1 ≤ sigma * (imax + 1) ^ 2 :=
    le_trans (Nat.le_self_pow (by omega) (imax + 1)) (Nat.le_mul_of_pos_left _ hs)
  have hexp : (imax + 1) * (4 * (sigma * (imax + 1))) = 4 * (sigma * (imax + 1) ^ 2) := by ring
  omega

/-- Universal step bound on `antemerDPSteps` for all `1 ≤ m` and all `αmax : ℕ`. -/
theorem antemerDPSteps_le_succ [AddCommGroup α] [LinearOrder α] [Fintype α]
    (w γ : List.Vector α m) (k : ℕ) (hm : 1 ≤ m) (αmax : ℕ) :
    antemerDPSteps (computePreprocessTables w γ k) αmax ≤
      6 * (Fintype.card α * (iMax w γ + 1) ^ 2 * (αmax + 1)) := by
  set prep := computePreprocessTables w γ k
  have hs : 1 ≤ Fintype.card α := Fintype.card_pos_iff.mpr ⟨0⟩
  have himax_eq : prep.imax = iMax w γ := computePreprocessTables_imax w γ k
  have hw_sz : prep.wIdx.size = m := computePreprocessTables_wIdx_size w γ k
  have hw_ne : prep.wIdx.size ≠ 0 := by omega
  rw [antemerDPSteps, buildAntemerTableWithCost]
  dsimp only
  induction αmax with
  | zero =>
    simp only [buildAntemerRowsAux, himax_eq, zero_add, mul_one]
    have hsq : 1 ≤ (iMax w γ + 1) ^ 2 := Nat.one_le_pow 2 (iMax w γ + 1) (by omega)
    have h1 : 1 ≤ Fintype.card α * (iMax w γ + 1) ^ 2 := Nat.mul_pos hs hsq
    have h2 : iMax w γ + 1 ≤ Fintype.card α * (iMax w γ + 1) ^ 2 :=
      le_trans (Nat.le_self_pow (by omega) (iMax w γ + 1)) (Nat.le_mul_of_pos_left _ hs)
    omega
  | succ n ih =>
    simp only [buildAntemerRowsAux]
    have hcell_le : ∀ i < prep.imax + 1,
        (stepAntemerCell prep (buildAntemerRowsAux prep n).1
          (buildAntemerRowsAux prep n).2.1 (n + 1) i).2 ≤
          4 * (Fintype.card α * (iMax w γ + 1)) := by
      intro i hi
      rw [himax_eq] at hi
      have hbase : 1 ≤ Fintype.card α * (iMax w γ + 1) := Nat.mul_pos hs (by omega)
      have himax_le_mul : iMax w γ + 1 ≤ Fintype.card α * (iMax w γ + 1) :=
        Nat.le_mul_of_pos_left _ hs
      simp only [stepAntemerCell, hw_ne, ↓reduceIte]
      split_ifs with hlt hi0 hdiag
      · dsimp only; omega
      · dsimp only; omega
      · simp only [evalSelfAntemer]; omega
      · dsimp only
        have hi1 : 1 ≤ i := Nat.pos_of_ne_zero hi0
        have him_lt : i < m := lt_of_lt_of_le hi (iMax_lt_of_pos w γ hm)
        have hnz_get : prep.antNonzeroVecs.getD i #[] =
            prep.antNonzeroVecs[i]'(by simp [prep, him_lt]) :=
          array_getD_eq_getElem _ _ _ (by simp [prep, him_lt])
        obtain ⟨_, hnz_sz, _, _⟩ := computePreprocessTables_antemer_spec w γ k hi1 him_lt
        rw [(sumTransitions_eq _ _).2, hnz_get, himax_eq]
        have htr : sumArrayMap (prep.antNonzeroVecs[i]'(by simp [prep, him_lt]))
            (fun t ↦ (sumRowRange
              ((buildAntemerRowsAux prep n).1.getD (n + 1 + 1 - t) #[])
              (i + 2 - t) (iMax w γ)).2) ≤
            2 * (Fintype.card α * (iMax w γ + 1)) := by
          have htr0 : sumArrayMap (prep.antNonzeroVecs[i]'(by simp [prep, him_lt]))
              (fun t ↦ (sumRowRange
                ((buildAntemerRowsAux prep n).1.getD (n + 1 + 1 - t) #[])
                (i + 2 - t) (iMax w γ)).2) ≤
              Fintype.card α * (2 * (iMax w γ + 1)) := by
            refine le_trans (sumArrayMap_le_mul _ _ (2 * (iMax w γ + 1)) fun pos _ ↦ ?_) ?_
            · have hsnd := sumRowRange_snd_le
                ((buildAntemerRowsAux prep n).1.getD (n + 1 + 1 -
                  (prep.antNonzeroVecs[i]'(by simp [prep, him_lt]))[pos]) #[])
                (i + 2 - (prep.antNonzeroVecs[i]'(by simp [prep, him_lt]))[pos]) (iMax w γ)
              omega
            · rw [hnz_sz]
              exact Nat.mul_le_mul_right _ (Finset.card_le_univ _)
          have hmul_eq : Fintype.card α * (2 * (iMax w γ + 1)) =
              2 * (Fintype.card α * (iMax w γ + 1)) := by ring
          omega
        omega
    have hrow_st := buildRowWithSteps_steps_le (prep.imax + 1)
      (4 * (Fintype.card α * (iMax w γ + 1)))
      (stepAntemerCell prep (buildAntemerRowsAux prep n).1
        (buildAntemerRowsAux prep n).2.1 (n + 1)) hcell_le
    have hrow_st' : (buildRowWithSteps (prep.imax + 1)
        (stepAntemerCell prep (buildAntemerRowsAux prep n).1
          (buildAntemerRowsAux prep n).2.1 (n + 1))).2 ≤
        (iMax w γ + 1) * (4 * (Fintype.card α * (iMax w γ + 1))) := by
      simpa [himax_eq] using hrow_st
    have htot_st : (if prep.wIdx.size = 0 then (0, 1)
        else sumRowRange
          (buildRowWithSteps (prep.imax + 1)
            (stepAntemerCell prep (buildAntemerRowsAux prep n).1
              (buildAntemerRowsAux prep n).2.1 (n + 1))).1 0 prep.imax).2 ≤
        (iMax w γ + 1) + 1 := by
      simp only [hw_ne, ↓reduceIte]
      have hsnd := sumRowRange_snd_le
        (buildRowWithSteps (prep.imax + 1)
          (stepAntemerCell prep (buildAntemerRowsAux prep n).1
            (buildAntemerRowsAux prep n).2.1 (n + 1))).1 0 prep.imax
      omega
    have harith := antemer_row_arith (imax := iMax w γ) hs
    have hmul : 6 * (Fintype.card α * (iMax w γ + 1) ^ 2 * (n + 1 + 1)) =
        6 * (Fintype.card α * (iMax w γ + 1) ^ 2 * (n + 1)) +
          6 * (Fintype.card α * (iMax w γ + 1) ^ 2) := by ring
    rw [hmul]
    omega

end AntemerDP

end Papers.arxiv_2602_03337
