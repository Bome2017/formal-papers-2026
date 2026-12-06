module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Nickel, Justo Puerto, Simon Ramoser,
   Alberto Torrejon, "Revisiting transportation problems under Monge costs with applications to
   the Discrete Ordered Median Problem", arXiv:2602.15151 (v3), https://arxiv.org/abs/2602.15151.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_15151.DompDefs

import Mathlib.Tactic.FinCases

/-!
# Model-Independent Initialization Bound and Benchmark Weight Vectors

This module formalizes the model-independent initialization lower bound for the Discrete Ordered
Median Problem (DOMP) and the ten families of non-increasing objective weight vectors `λ_1`–`λ_10`
from Section 3.2 and Section 4.1 of Stefan Nickel, Justo Puerto, Simon Ramoser, and Alberto
Torrejon, *Revisiting transportation problems under Monge costs with applications to the Discrete
Ordered Median Problem* (`arXiv:2602.15151` (`v3`)).

## Main declarations

- `Papers.arxiv_2602_15151.rowMinCost`, `Papers.arxiv_2602_15151.rowMaxCost`,
  `Papers.arxiv_2602_15151.initLowerBound`: row-wise extreme allocation costs `c_i^{min}` and
  `c_i^{max}` and the valid initialization bound separating positive and negative weights.
- `Papers.arxiv_2602_15151.initLowerBound_le_dompCombObj`,
  `Papers.arxiv_2602_15151.initLowerBound_le_dompOptVal`,
  `Papers.arxiv_2602_15151.initLowerBound_le_dompSObj`: validity of `initLowerBound` for the
  combinatorial DOMP objective, optimal value (`1 ≤ p ≤ n`), and `(DOMP_s)` objective.
- `Papers.arxiv_2602_15151.lamObnoxPMedian`, `Papers.arxiv_2602_15151.lamObnoxPCenter`,
  `Papers.arxiv_2602_15151.lamObnoxKCentrum`, `Papers.arxiv_2602_15151.lamKMin`,
  `Papers.arxiv_2602_15151.lamObnoxKRange`, `Papers.arxiv_2602_15151.lamObnoxRange`,
  `Papers.arxiv_2602_15151.lamReverse`, `Papers.arxiv_2602_15151.lamNegReverse`,
  `Papers.arxiv_2602_15151.lamSortedRandom`, `Papers.arxiv_2602_15151.lamPMedian`: the ten
  non-increasing benchmark weight vectors, their `Antitone` proofs, cardinality counts, and
  ordered-median characterizations.
- `Papers.arxiv_2602_15151.benchmarkWeights5_witness`,
  `Papers.arxiv_2602_15151.initLowerBound_strict_gap_witness`: concrete `n = 5` (`p = 2`)
  verification of all ten weight families and strict initialization-gap witnesses.

## Source correspondence

Corresponds to `main.tex`:
- Section 3.2 (`lines 621–625`): row extrema `c_i^{\min}`, `c_i^{\max}`, and the
  model-independent lower bound `initLowerBound`.
- Section 4.1, Table 1 (`tab:lambdas`, `lines 638–658`): the ten non-increasing test
  objective weight vectors `λ_1`–`λ_10`.
All proofs rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2602_15151

open scoped Finset

/-! ### 1. Row extrema and model-independent initialization lower bound -/

/-- Minimum possible allocation cost `min_j c_{ij}` for client `i`. -/
def rowMinCost {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  Finset.univ.inf' ⟨i, Finset.mem_univ i⟩ (fun j ↦ c i j)

/-- Unapplied definitional equation for `rowMinCost`. -/
lemma rowMinCost_def {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) :
    rowMinCost c = fun i ↦ Finset.univ.inf' ⟨i, Finset.mem_univ i⟩ (fun j ↦ c i j) := by rfl

/-- Pointwise evaluation of `rowMinCost`. -/
@[simp, grind =]
lemma rowMinCost_apply {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    rowMinCost c i = Finset.univ.inf' ⟨i, Finset.mem_univ i⟩ (fun j ↦ c i j) := by rfl

/-- Maximum possible allocation cost `max_j c_{ij}` for client `i`. -/
def rowMaxCost {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) : ℝ :=
  Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ (fun j ↦ c i j)

/-- Unapplied definitional equation for `rowMaxCost`. -/
lemma rowMaxCost_def {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) :
    rowMaxCost c = fun i ↦ Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ (fun j ↦ c i j) := by rfl

/-- Pointwise evaluation of `rowMaxCost`. -/
@[simp, grind =]
lemma rowMaxCost_apply {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    rowMaxCost c i = Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ (fun j ↦ c i j) := by rfl

/-- `rowMinCost c i` is at most every matrix entry `c i j` in row `i`. -/
theorem rowMinCost_le {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    rowMinCost c i ≤ c i j := by
  rw [rowMinCost_apply]; exact Finset.inf'_le (fun k ↦ c i k) (Finset.mem_univ j)

/-- A scalar `b` bounds `rowMinCost c i` below iff `b ≤ c i j` for all `j`. -/
theorem le_rowMinCost_iff {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (b : ℝ) :
    b ≤ rowMinCost c i ↔ ∀ j : Fin n, b ≤ c i j := by
  rw [rowMinCost_apply]; exact (Finset.le_inf'_iff _ _).trans (by simp)

/-- Some facility `j` attains `rowMinCost c i` for client `i`. -/
theorem exists_rowMinCost_eq {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    ∃ j : Fin n, c i j = rowMinCost c i := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' ⟨i, Finset.mem_univ i⟩ (fun k ↦ c i k)
  exact ⟨j, hj.symm⟩

/-- Every matrix entry `c i j` in row `i` is at most `rowMaxCost c i`. -/
theorem le_rowMaxCost {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (i j : Fin n) :
    c i j ≤ rowMaxCost c i := by
  rw [rowMaxCost_apply]; exact Finset.le_sup' (fun k ↦ c i k) (Finset.mem_univ j)

/-- A scalar `b` bounds `rowMaxCost c i` above iff `c i j ≤ b` for all `j`. -/
theorem rowMaxCost_le_iff {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) (b : ℝ) :
    rowMaxCost c i ≤ b ↔ ∀ j : Fin n, c i j ≤ b := by
  rw [rowMaxCost_apply]; exact (Finset.sup'_le_iff _ _).trans (by simp)

/-- Some facility `j` attains `rowMaxCost c i` for client `i`. -/
theorem exists_rowMaxCost_eq {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    ∃ j : Fin n, c i j = rowMaxCost c i := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' ⟨i, Finset.mem_univ i⟩ (fun k ↦ c i k)
  exact ⟨j, hj.symm⟩

/-- For any nonempty facility subset `Y`, `rowMinCost c i ≤ allocCost c Y hY i`. -/
theorem rowMinCost_le_allocCost {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) {Y : Finset (Fin n)}
    (hY : Y.Nonempty) (i : Fin n) : rowMinCost c i ≤ allocCost c Y hY i := by
  rw [le_allocCost_iff]; intro j _; exact rowMinCost_le c i j

/-- For any nonempty facility subset `Y`, `allocCost c Y hY i ≤ rowMaxCost c i`. -/
theorem allocCost_le_rowMaxCost {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) {Y : Finset (Fin n)}
    (hY : Y.Nonempty) (i : Fin n) : allocCost c Y hY i ≤ rowMaxCost c i := by
  have ⟨j, hj⟩ := hY
  exact (allocCost_le c hY i hj).trans (le_rowMaxCost c i j)

/-- Sorted `rowMinCost` bounds sorted `allocCost` below at every rank `k`. -/
theorem orderStatistic_rowMinCost_le_allocCost {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ)
    {Y : Finset (Fin n)} (hY : Y.Nonempty) (k : Fin n) :
    TauCeti.orderStatistic k (rowMinCost c) ≤ TauCeti.orderStatistic k (allocCost c Y hY) :=
  orderStatistic_mono (rowMinCost_le_allocCost c hY) k

/-- Sorted `allocCost` is bounded above by sorted `rowMaxCost` at every rank `k`. -/
theorem orderStatistic_allocCost_le_rowMaxCost {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ)
    {Y : Finset (Fin n)} (hY : Y.Nonempty) (k : Fin n) :
    TauCeti.orderStatistic k (allocCost c Y hY) ≤ TauCeti.orderStatistic k (rowMaxCost c) :=
  orderStatistic_mono (allocCost_le_rowMaxCost c hY) k

/-- Valid model-independent initialization lower bound for DOMP with arbitrary weights `lam`. -/
noncomputable def initLowerBound {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ)
    (lam : Fin n → ℝ) : ℝ :=
  (∑ i : Fin n with 0 ≤ lam i, lam i * TauCeti.orderStatistic i (rowMinCost c)) +
    (∑ i : Fin n with lam i < 0, lam i * TauCeti.orderStatistic i (rowMaxCost c))

/-- Unapplied definitional equation for `initLowerBound`. -/
lemma initLowerBound_def {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) :
    initLowerBound c = fun lam ↦
      (∑ i : Fin n with 0 ≤ lam i, lam i * TauCeti.orderStatistic i (rowMinCost c)) +
        (∑ i : Fin n with lam i < 0, lam i * TauCeti.orderStatistic i (rowMaxCost c)) := by
  rfl

/-- Pointwise evaluation of `initLowerBound`. -/
@[simp, grind =]
lemma initLowerBound_apply {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ) :
    initLowerBound c lam =
      (∑ i : Fin n with 0 ≤ lam i, lam i * TauCeti.orderStatistic i (rowMinCost c)) +
        (∑ i : Fin n with lam i < 0, lam i * TauCeti.orderStatistic i (rowMaxCost c)) := by
  rfl

/-- `initLowerBound c lam` is a valid lower bound on `dompCombObj c lam Y hY` for every
nonempty facility subset `Y`. -/
theorem initLowerBound_le_dompCombObj {n : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    {Y : Finset (Fin n)} (hY : Y.Nonempty) :
    initLowerBound c lam ≤ dompCombObj c lam Y hY := by
  rw [initLowerBound_apply, dompCombObj_apply, orderedMedianFun_apply]
  have hsplit : ∑ i : Fin n, lam i * TauCeti.orderStatistic i (allocCost c Y hY) =
      (∑ i : Fin n with 0 ≤ lam i, lam i * TauCeti.orderStatistic i (allocCost c Y hY)) +
        ∑ i : Fin n with lam i < 0, lam i * TauCeti.orderStatistic i (allocCost c Y hY) := by
    have hnot : {i : Fin n | ¬ (0 ≤ lam i)} = {i : Fin n | lam i < 0} := by
      ext i; simp [not_le]
    simpa [hnot] using (Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin n))
      (fun i ↦ 0 ≤ lam i)
      (fun i ↦ lam i * TauCeti.orderStatistic i (allocCost c Y hY))).symm
  rw [hsplit]
  refine add_le_add (Finset.sum_le_sum fun i hi ↦ ?_) (Finset.sum_le_sum fun i hi ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact mul_le_mul_of_nonneg_left (orderStatistic_rowMinCost_le_allocCost c hY i) hi
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    exact mul_le_mul_of_nonpos_left (orderStatistic_allocCost_le_rowMaxCost c hY i) hi.le

/-- When `1 ≤ p ≤ n`, `initLowerBound c lam` bounds the optimal DOMP value `dompOptVal c lam p`
from below. -/
theorem initLowerBound_le_dompOptVal {n p : ℕ} (c : Matrix (Fin n) (Fin n) ℝ) (lam : Fin n → ℝ)
    (hp1 : 1 ≤ p) (hpn : p ≤ n) : initLowerBound c lam ≤ dompOptVal c lam p :=
  le_dompOptVal c lam hp1 hpn fun _ hY _ ↦ initLowerBound_le_dompCombObj c lam hY

/-- When `1 ≤ p` and `c ≥ 0`, `initLowerBound c lam` bounds every feasible `(DOMP_s)` objective
value `dompSObj c lam w` from below. -/
theorem initLowerBound_le_dompSObj {n p : ℕ} {c : Matrix (Fin n) (Fin n) ℝ} (lam : Fin n → ℝ)
    {w : Matrix (Fin n) (Fin (numPosCosts c + 1)) ℝ} {x : Matrix (Fin n) (Fin n) ℝ}
    {y : Fin n → ℝ} (hfeas : DompSFeasible p c w x y) (hp : 1 ≤ p) (hc : ∀ i j, 0 ≤ c i j) :
    initLowerBound c lam ≤ dompSObj c lam w := by
  rw [dompSObj_eq_dompCombObj lam hfeas hp hc]
  exact initLowerBound_le_dompCombObj c lam (openedFacilities_nonempty hfeas.mem_pMedianIntSet hp)

/-! ### 2. Non-increasing benchmark objective weight vectors -/

/-- The obnoxious `p`-median weight vector `(-1, …, -1)`. -/
def lamObnoxPMedian (n : ℕ) : Fin n → ℝ := fun _ ↦ -1

/-- Unapplied definitional equation for `lamObnoxPMedian`. -/
lemma lamObnoxPMedian_def (n : ℕ) : lamObnoxPMedian n = fun _ ↦ -1 := by rfl

/-- Pointwise evaluation of `lamObnoxPMedian`. -/
@[simp, grind =]
lemma lamObnoxPMedian_apply (n : ℕ) (i : Fin n) : lamObnoxPMedian n i = -1 := by rfl

/-- `lamObnoxPMedian n` is non-increasing. -/
theorem antitone_lamObnoxPMedian (n : ℕ) : Antitone (lamObnoxPMedian n) :=
  fun _ _ _ ↦ le_rfl

/-- `orderedMedianFun (lamObnoxPMedian n) x` equals `- ∑ i, x i`. -/
theorem orderedMedianFun_lamObnoxPMedian {n : ℕ} (x : Fin n → ℝ) :
    orderedMedianFun (lamObnoxPMedian n) x = - ∑ i : Fin n, x i := by
  rw [orderedMedianFun_apply]
  simp only [lamObnoxPMedian_apply, neg_one_mul, Finset.sum_neg_distrib,
    TauCeti.orderStatistic_def]
  rw [Equiv.sum_comp (Tuple.sort x) x]

/-- The obnoxious `p`-center weight vector `(0, …, 0, -1)`. -/
def lamObnoxPCenter (n : ℕ) : Fin n → ℝ :=
  fun i ↦ if i.val + 1 = n then -1 else 0

/-- Unapplied definitional equation for `lamObnoxPCenter`. -/
lemma lamObnoxPCenter_def (n : ℕ) :
    lamObnoxPCenter n = fun i ↦ if i.val + 1 = n then -1 else 0 := by rfl

/-- Pointwise evaluation of `lamObnoxPCenter`. -/
@[simp, grind =]
lemma lamObnoxPCenter_apply (n : ℕ) (i : Fin n) :
    lamObnoxPCenter n i = if i.val + 1 = n then -1 else 0 := by rfl

/-- `lamObnoxPCenter n` is non-increasing. -/
theorem antitone_lamObnoxPCenter (n : ℕ) : Antitone (lamObnoxPCenter n) := by
  intro i j hij
  have hi := i.isLt
  have hj := j.isLt
  have hle : i.val ≤ j.val := Fin.le_def.mp hij
  simp only [lamObnoxPCenter_apply]
  split_ifs
  · exact le_rfl
  · norm_num
  · exfalso; omega
  · exact le_rfl

/-- For `0 < n`, `orderedMedianFun (lamObnoxPCenter n) x` negates the largest entry
`TauCeti.orderStatistic ⟨n - 1, _⟩ x`. -/
theorem orderedMedianFun_lamObnoxPCenter {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    orderedMedianFun (lamObnoxPCenter n) x = - TauCeti.orderStatistic ⟨n - 1, by omega⟩ x := by
  rw [orderedMedianFun_apply]
  have hcongr : ∀ i : Fin n, lamObnoxPCenter n i * TauCeti.orderStatistic i x =
      if i = ⟨n - 1, by omega⟩ then - TauCeti.orderStatistic i x else 0 := fun i ↦ by
    rw [lamObnoxPCenter_apply]
    by_cases hi : i = ⟨n - 1, by omega⟩
    · subst hi; simp [show n - 1 + 1 = n by omega]
    · have hne : i.val + 1 ≠ n := fun h ↦ hi (Fin.ext (show i.val = n - 1 by omega))
      simp [hi, hne]
  rw [Finset.sum_congr rfl fun i _ ↦ hcongr i]; simp

/-- For `0 < n`, `orderedMedianFun (lamObnoxPCenter n) x` equals `- max_i x_i`. -/
theorem orderedMedianFun_lamObnoxPCenter_eq_neg_sup' {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ) :
    orderedMedianFun (lamObnoxPCenter n) x =
      - Finset.univ.sup' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ x := by
  rw [orderedMedianFun_lamObnoxPCenter hn x]
  rcases Nat.exists_eq_succ_of_ne_zero hn.ne' with ⟨m, rfl⟩
  change - TauCeti.orderStatistic (Fin.last m) x = _
  rw [TauCeti.orderStatistic_last]

/-- The obnoxious `k`-centrum weight vector `(0, …, 0, -1, …, -1)` placing `-1` on the last `k`
positions (`n ≤ i + k`). -/
def lamObnoxKCentrum (n k : ℕ) : Fin n → ℝ :=
  fun i ↦ if n ≤ i.val + k then -1 else 0

/-- Unapplied definitional equation for `lamObnoxKCentrum`. -/
lemma lamObnoxKCentrum_def (n k : ℕ) :
    lamObnoxKCentrum n k = fun i ↦ if n ≤ i.val + k then -1 else 0 := by rfl

/-- Pointwise evaluation of `lamObnoxKCentrum`. -/
@[simp, grind =]
lemma lamObnoxKCentrum_apply (n k : ℕ) (i : Fin n) :
    lamObnoxKCentrum n k i = if n ≤ i.val + k then -1 else 0 := by rfl

/-- `lamObnoxKCentrum n k` is non-increasing. -/
theorem antitone_lamObnoxKCentrum (n k : ℕ) : Antitone (lamObnoxKCentrum n k) := by
  intro i j hij
  have hle : i.val ≤ j.val := Fin.le_def.mp hij
  simp only [lamObnoxKCentrum_apply]
  split_ifs
  · exact le_rfl
  · norm_num
  · exfalso; omega
  · exact le_rfl

/-- When `k ≤ n`, `lamObnoxKCentrum n k` has exactly `k` entries equal to `-1`. -/
theorem card_filter_lamObnoxKCentrum {n k : ℕ} (hk : k ≤ n) :
    #{i : Fin n | lamObnoxKCentrum n k i = -1} = k := by
  have hmem : ∀ {i : Fin n}, i ∈ ({i : Fin n | lamObnoxKCentrum n k i = -1} : Finset (Fin n)) →
      n ≤ i.val + k := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lamObnoxKCentrum_apply] at hi
    split_ifs at hi with h
    · exact h
    · norm_num at hi
  have hbij : #{i : Fin n | lamObnoxKCentrum n k i = -1} =
      (Finset.univ : Finset (Fin k)).card := by
    refine Finset.card_bij
      (fun i hi ↦ ⟨i.val - (n - k), by have := hmem hi; have := i.isLt; omega⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro i₁ hi₁ i₂ hi₂ heq
      have h1 := hmem hi₁
      have h2 := hmem hi₂
      have hv : i₁.val - (n - k) = i₂.val - (n - k) := Fin.mk.inj heq
      exact Fin.ext (by omega)
    · intro t _
      refine ⟨⟨n - k + t.val, by omega⟩, ?_, Fin.ext (by dsimp; omega)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, lamObnoxKCentrum_apply]
      split_ifs with h
      · rfl
      · exfalso; omega
  simpa using hbij

/-- For `k = n / 2`, `lamObnoxKCentrum n (n / 2)` has `n / 2` entries equal to `-1`. -/
theorem card_filter_lamObnoxKCentrum_half (n : ℕ) :
    #{i : Fin n | lamObnoxKCentrum n (n / 2) i = -1} = n / 2 :=
  card_filter_lamObnoxKCentrum (Nat.div_le_self n 2)

/-- `orderedMedianFun (lamObnoxKCentrum n k) x` negates the sum of the `k` largest order
statistics (`n ≤ i + k`). -/
theorem orderedMedianFun_lamObnoxKCentrum (n k : ℕ) (x : Fin n → ℝ) :
    orderedMedianFun (lamObnoxKCentrum n k) x =
      - ∑ i : Fin n with n ≤ i.val + k, TauCeti.orderStatistic i x := by
  rw [orderedMedianFun_apply, Finset.sum_filter, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lamObnoxKCentrum_apply]; split_ifs <;> simp

/-- The `k`-min weight vector `(1, …, 1, 0, …, 0)` placing `1` on the first `k` positions. -/
def lamKMin (n k : ℕ) : Fin n → ℝ :=
  fun i ↦ if i.val < k then 1 else 0

/-- Unapplied definitional equation for `lamKMin`. -/
lemma lamKMin_def (n k : ℕ) :
    lamKMin n k = fun i ↦ if i.val < k then 1 else 0 := by rfl

/-- Pointwise evaluation of `lamKMin`. -/
@[simp, grind =]
lemma lamKMin_apply (n k : ℕ) (i : Fin n) :
    lamKMin n k i = if i.val < k then 1 else 0 := by rfl

/-- `lamKMin n k` is non-increasing. -/
theorem antitone_lamKMin (n k : ℕ) : Antitone (lamKMin n k) := by
  intro i j hij
  have hle : i.val ≤ j.val := Fin.le_def.mp hij
  simp only [lamKMin_apply]
  split_ifs
  · exact le_rfl
  · exfalso; omega
  · norm_num
  · exact le_rfl

/-- `lamKMin n k` has exactly `min k n` entries equal to `1`. -/
theorem card_filter_lamKMin (n k : ℕ) :
    #{i : Fin n | lamKMin n k i = 1} = min k n := by
  have hbij : #{i : Fin n | lamKMin n k i = 1} = (Finset.univ : Finset (Fin (min k n))).card := by
    refine Finset.card_bij (fun i hi ↦ ⟨i.val, ?_⟩) (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, lamKMin_apply] at hi
      split_ifs at hi with h
      · exact lt_min h i.isLt
      · norm_num at hi
    · intro i₁ _ i₂ _ heq; exact Fin.ext (Fin.mk.inj heq)
    · intro t _
      refine ⟨⟨t.val, lt_of_lt_of_le t.isLt (min_le_right k n)⟩, ?_, Fin.ext rfl⟩
      simp [lt_of_lt_of_le t.isLt (min_le_left k n)]
  simpa using hbij

/-- For `k = n / 2`, `lamKMin n (n / 2)` has `n / 2` entries equal to `1`. -/
theorem card_filter_lamKMin_half (n : ℕ) :
    #{i : Fin n | lamKMin n (n / 2) i = 1} = n / 2 := by
  rw [card_filter_lamKMin, min_eq_left (Nat.div_le_self n 2)]

/-- `orderedMedianFun (lamKMin n k) x` sums the `k` smallest order statistics (`i < k`). -/
theorem orderedMedianFun_lamKMin (n k : ℕ) (x : Fin n → ℝ) :
    orderedMedianFun (lamKMin n k) x =
      ∑ i : Fin n with i.val < k, TauCeti.orderStatistic i x := by
  rw [orderedMedianFun_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lamKMin_apply]; split_ifs <;> simp

/-- The obnoxious `k`-range weight vector `(1, …, 1, -1, …, -1)` placing `1` on the first `k`
coordinates and `-1` on the remaining coordinates. -/
def lamObnoxKRange (n k : ℕ) : Fin n → ℝ :=
  fun i ↦ if i.val < k then 1 else -1

/-- Unapplied definitional equation for `lamObnoxKRange`. -/
lemma lamObnoxKRange_def (n k : ℕ) :
    lamObnoxKRange n k = fun i ↦ if i.val < k then 1 else -1 := by
  rfl

/-- Pointwise evaluation of `lamObnoxKRange`. -/
@[simp, grind =]
lemma lamObnoxKRange_apply (n k : ℕ) (i : Fin n) :
    lamObnoxKRange n k i = if i.val < k then 1 else -1 := by rfl

/-- `lamObnoxKRange n k` is non-increasing for all `n` and `k`. -/
theorem antitone_lamObnoxKRange (n k : ℕ) : Antitone (lamObnoxKRange n k) := by
  intro i j hij
  have hle : i.val ≤ j.val := Fin.le_def.mp hij
  simp only [lamObnoxKRange_apply]
  split_ifs <;> first | exact le_rfl | (norm_num; done) | (exfalso; omega)

/-- When `k ≤ n`, `lamObnoxKRange n k` decomposes as `lamKMin n k + lamObnoxKCentrum n (n - k)`. -/
theorem lamObnoxKRange_eq_add {n k : ℕ} (hk : k ≤ n) (i : Fin n) :
    lamObnoxKRange n k i = lamKMin n k i + lamObnoxKCentrum n (n - k) i := by
  simp only [lamObnoxKRange_apply, lamKMin_apply, lamObnoxKCentrum_apply]
  split_ifs <;> first | (norm_num; done) | (exfalso; omega)

/-- For even dimension `2 * k`, `lamObnoxKRange (2 * k) k` takes values `1` on the first `k`
coordinates and `-1` on the remaining `k` coordinates. -/
theorem lamObnoxKRange_even (k : ℕ) (i : Fin (2 * k)) :
    lamObnoxKRange (2 * k) k i = if i.val < k then 1 else -1 := by
  simp [lamObnoxKRange_apply]

/-- For `k ≤ n`, `lamObnoxKRange n k` has `k` entries equal to `1` and `n - k` entries equal
to `-1`. -/
theorem card_filter_lamObnoxKRange {n k : ℕ} (hk : k ≤ n) :
    #{i : Fin n | lamObnoxKRange n k i = 1} = k ∧
      #{i : Fin n | lamObnoxKRange n k i = -1} = n - k := by
  constructor
  · have heq : #{i : Fin n | lamObnoxKRange n k i = 1} = #{i : Fin n | lamKMin n k i = 1} := by
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, lamObnoxKRange_apply,
        lamKMin_apply]
      split_ifs <;> norm_num
    rw [heq, card_filter_lamKMin, min_eq_left hk]
  · have heq : #{i : Fin n | lamObnoxKRange n k i = -1} =
        #{i : Fin n | lamObnoxKCentrum n (n - k) i = -1} := by
      congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, lamObnoxKRange_apply,
        lamObnoxKCentrum_apply]
      split_ifs <;> first | (norm_num; done) | (exfalso; omega)
    rw [heq, card_filter_lamObnoxKCentrum (Nat.sub_le n k)]

/-- For `k = n / 2`, `lamObnoxKRange n (n / 2)` has `n / 2` entries equal to `1` and
`n - n / 2` entries equal to `-1`. -/
theorem card_filter_lamObnoxKRange_half (n : ℕ) :
    #{i : Fin n | lamObnoxKRange n (n / 2) i = 1} = n / 2 ∧
      #{i : Fin n | lamObnoxKRange n (n / 2) i = -1} = n - n / 2 :=
  card_filter_lamObnoxKRange (Nat.div_le_self n 2)

/-- `orderedMedianFun (lamObnoxKRange n k) x` equals the sum of the first `k` order statistics
minus the sum of the remaining order statistics. -/
theorem orderedMedianFun_lamObnoxKRange (n k : ℕ) (x : Fin n → ℝ) :
    orderedMedianFun (lamObnoxKRange n k) x =
      (∑ i : Fin n with i.val < k, TauCeti.orderStatistic i x) -
        ∑ i : Fin n with k ≤ i.val, TauCeti.orderStatistic i x := by
  rw [orderedMedianFun_apply, sub_eq_add_neg, Finset.sum_filter, Finset.sum_filter,
    ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [lamObnoxKRange_apply]
  by_cases h : i.val < k
  · simp [h, not_le.mpr h]
  · simp [h, not_lt.mp h]

/-- The obnoxious range weight vector `(1, 0, …, 0, -1)`. -/
def lamObnoxRange (n : ℕ) : Fin n → ℝ :=
  fun i ↦ if i.val = 0 then 1 else if i.val + 1 = n then -1 else 0

/-- Unapplied definitional equation for `lamObnoxRange`. -/
lemma lamObnoxRange_def (n : ℕ) :
    lamObnoxRange n = fun i ↦ if i.val = 0 then 1 else if i.val + 1 = n then -1 else 0 := by rfl

/-- Pointwise evaluation of `lamObnoxRange`. -/
@[simp, grind =]
lemma lamObnoxRange_apply (n : ℕ) (i : Fin n) :
    lamObnoxRange n i = if i.val = 0 then 1 else if i.val + 1 = n then -1 else 0 := by rfl

/-- For `2 ≤ n`, `lamObnoxRange n` decomposes as `lamKMin n 1 + lamObnoxKCentrum n 1`. -/
theorem lamObnoxRange_eq_add {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    lamObnoxRange n i = lamKMin n 1 i + lamObnoxKCentrum n 1 i := by
  simp only [lamObnoxRange_apply, lamKMin_apply, lamObnoxKCentrum_apply]
  have hi := i.isLt
  split_ifs <;> first | (norm_num; done) | (exfalso; omega)

/-- `lamObnoxRange n` agrees with `lamObnoxKRange n 1` when `n ≤ 2` (for `n ≥ 3`,
`lamObnoxRange n` has middle `0` entries whereas `lamObnoxKRange n 1` has `-1`). -/
theorem lamObnoxRange_eq_lamObnoxKRange_one {n : ℕ} (hn : n ≤ 2) :
    lamObnoxRange n = lamObnoxKRange n 1 := by
  ext i
  simp only [lamObnoxRange_apply, lamObnoxKRange_apply]
  have hi := i.isLt
  split_ifs <;> first | rfl | (exfalso; omega)

/-- `lamObnoxRange n` agrees with `lamObnoxKRange n 1` if and only if `n ≤ 2`. -/
theorem lamObnoxRange_eq_lamObnoxKRange_one_iff (n : ℕ) :
    lamObnoxRange n = lamObnoxKRange n 1 ↔ n ≤ 2 := by
  refine ⟨fun h ↦ ?_, lamObnoxRange_eq_lamObnoxKRange_one⟩
  by_contra hn
  have h1 := congr_fun h ⟨1, by omega⟩
  simp only [lamObnoxRange_apply, lamObnoxKRange_apply] at h1
  have hne : (1 : ℕ) + 1 ≠ n := by omega
  simp [hne] at h1

/-- `lamObnoxRange n` is non-increasing for every `n`. -/
theorem antitone_lamObnoxRange (n : ℕ) : Antitone (lamObnoxRange n) := by
  intro i j hij
  have hle : i.val ≤ j.val := Fin.le_def.mp hij
  simp only [lamObnoxRange_apply]
  split_ifs <;> first | exact le_rfl | (norm_num; done) | (exfalso; omega)

/-- For `2 ≤ n`, `orderedMedianFun (lamObnoxRange n) x` equals `x_{(0)} - x_{(n - 1)}`. -/
theorem orderedMedianFun_lamObnoxRange {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) :
    orderedMedianFun (lamObnoxRange n) x =
      TauCeti.orderStatistic ⟨0, by omega⟩ x - TauCeti.orderStatistic ⟨n - 1, by omega⟩ x := by
  rw [orderedMedianFun_apply]
  have hsum : ∑ i : Fin n, lamObnoxRange n i * TauCeti.orderStatistic i x =
      ∑ i : Fin n, (lamKMin n 1 i * TauCeti.orderStatistic i x +
        lamObnoxKCentrum n 1 i * TauCeti.orderStatistic i x) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [lamObnoxRange_eq_add hn i, add_mul]
  rw [hsum, Finset.sum_add_distrib, ← orderedMedianFun_apply, ← orderedMedianFun_apply,
    orderedMedianFun_lamKMin, orderedMedianFun_lamObnoxKCentrum]
  have h0 : ({i : Fin n | i.val < 1} : Finset (Fin n)) = {⟨0, by omega⟩} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff]; omega
  have hn1 : ({i : Fin n | n ≤ i.val + 1} : Finset (Fin n)) = {⟨n - 1, by omega⟩} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      Fin.ext_iff]; omega
  rw [h0, hn1, Finset.sum_singleton, Finset.sum_singleton, sub_eq_add_neg]

/-- For `2 ≤ n`, `orderedMedianFun (lamObnoxRange n) x` equals `min_i x_i - max_i x_i`. -/
theorem orderedMedianFun_lamObnoxRange_eq_inf'_sub_sup' {n : ℕ} (hn : 2 ≤ n) (x : Fin n → ℝ) :
    orderedMedianFun (lamObnoxRange n) x =
      Finset.univ.inf' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ x -
        Finset.univ.sup' ⟨⟨0, by omega⟩, Finset.mem_univ _⟩ x := by
  rw [orderedMedianFun_lamObnoxRange hn x]
  rcases Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0) with ⟨m, rfl⟩
  have hzero : TauCeti.orderStatistic (⟨0, by omega⟩ : Fin (m + 1)) x =
      Finset.univ.inf' Finset.univ_nonempty x := by
    change TauCeti.orderStatistic 0 x = _
    exact TauCeti.orderStatistic_zero x
  have hlast : TauCeti.orderStatistic (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) x =
      Finset.univ.sup' Finset.univ_nonempty x := by
    change TauCeti.orderStatistic (Fin.last m) x = _
    exact TauCeti.orderStatistic_last x
  rw [hzero, hlast]

/-- The reverse weight vector `(n, n - 1, …, 1)`. -/
def lamReverse (n : ℕ) : Fin n → ℝ := fun i ↦ (n : ℝ) - (i.val : ℝ)

/-- Unapplied definitional equation for `lamReverse`. -/
lemma lamReverse_def (n : ℕ) : lamReverse n = fun i ↦ (n : ℝ) - (i.val : ℝ) := by rfl

/-- Pointwise evaluation of `lamReverse`. -/
@[simp, grind =]
lemma lamReverse_apply (n : ℕ) (i : Fin n) : lamReverse n i = (n : ℝ) - (i.val : ℝ) := by rfl

/-- `lamReverse n` is non-increasing. -/
theorem antitone_lamReverse (n : ℕ) : Antitone (lamReverse n) := by
  intro i j hij
  simp only [lamReverse_apply]
  have hle : (i.val : ℝ) ≤ (j.val : ℝ) := Nat.cast_le.mpr (Fin.le_def.mp hij)
  linarith

/-- Every entry of `lamReverse n` lies in `[1, n]`. -/
theorem lamReverse_bounds {n : ℕ} (i : Fin n) :
    1 ≤ lamReverse n i ∧ lamReverse n i ≤ (n : ℝ) := by
  rw [lamReverse_apply]
  have hi : (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.isLt
  have hi0 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
  constructor <;> linarith

/-- The negative reverse weight vector `(-1, -2, …, -n)`. -/
def lamNegReverse (n : ℕ) : Fin n → ℝ := fun i ↦ -((i.val : ℝ) + 1)

/-- Unapplied definitional equation for `lamNegReverse`. -/
lemma lamNegReverse_def (n : ℕ) :
    lamNegReverse n = fun i ↦ -((i.val : ℝ) + 1) := by rfl

/-- Pointwise evaluation of `lamNegReverse`. -/
@[simp, grind =]
lemma lamNegReverse_apply (n : ℕ) (i : Fin n) :
    lamNegReverse n i = -((i.val : ℝ) + 1) := by rfl

/-- `lamNegReverse n` is non-increasing. -/
theorem antitone_lamNegReverse (n : ℕ) : Antitone (lamNegReverse n) := by
  intro i j hij
  simp only [lamNegReverse_apply]
  have hle : (i.val : ℝ) ≤ (j.val : ℝ) := Nat.cast_le.mpr (Fin.le_def.mp hij)
  linarith

/-- Every entry of `lamNegReverse n` lies in `[-n, -1]`. -/
theorem lamNegReverse_bounds {n : ℕ} (i : Fin n) :
    -(n : ℝ) ≤ lamNegReverse n i ∧ lamNegReverse n i ≤ -1 := by
  rw [lamNegReverse_apply]
  have hi : (i.val : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast i.isLt
  have hi0 : (0 : ℝ) ≤ (i.val : ℝ) := Nat.cast_nonneg _
  constructor <;> linarith

/-- Reversing coordinates negates `lamReverse` into `lamNegReverse`. -/
theorem lamNegReverse_rev {n : ℕ} (i : Fin n) :
    lamNegReverse n (Fin.rev i) = - lamReverse n i := by
  rw [lamNegReverse_apply, lamReverse_apply, Fin.val_rev]
  have hi : i.val + 1 ≤ n := i.isLt
  have hcast : ((n - (i.val + 1) : ℕ) : ℝ) = (n : ℝ) - ((i.val : ℝ) + 1) := by
    rw [Nat.cast_sub hi, Nat.cast_add, Nat.cast_one]
  rw [hcast]; ring

/-- Non-increasing integer weight vector obtained by sorting a bounded vector `r : Fin n → ℤ`
with entries in `[-n, n]` in descending order. -/
noncomputable def lamSortedRandom (n : ℕ) (r : Fin n → ℤ)
    (_hr : ∀ i, -(n : ℤ) ≤ r i ∧ r i ≤ n) : Fin n → ℝ :=
  fun i ↦ (r (Tuple.sort r (Fin.rev i)) : ℝ)

/-- Unapplied definitional equation for `lamSortedRandom`. -/
lemma lamSortedRandom_def (n : ℕ) (r : Fin n → ℤ) (hr : ∀ i, -(n : ℤ) ≤ r i ∧ r i ≤ n) :
    lamSortedRandom n r hr = fun i ↦ (r (Tuple.sort r (Fin.rev i)) : ℝ) := by rfl

/-- Pointwise evaluation of `lamSortedRandom`. -/
@[simp, grind =]
lemma lamSortedRandom_apply (n : ℕ) (r : Fin n → ℤ) (hr : ∀ i, -(n : ℤ) ≤ r i ∧ r i ≤ n)
    (i : Fin n) : lamSortedRandom n r hr i = (r (Tuple.sort r (Fin.rev i)) : ℝ) := by rfl

/-- `lamSortedRandom n r hr` is non-increasing. -/
theorem antitone_lamSortedRandom (n : ℕ) (r : Fin n → ℤ)
    (hr : ∀ i, -(n : ℤ) ≤ r i ∧ r i ≤ n) : Antitone (lamSortedRandom n r hr) := by
  intro i j hij
  simp only [lamSortedRandom_apply]
  exact Int.cast_le.mpr (Tuple.monotone_sort r (Fin.rev_le_rev.mpr hij))

/-- Every entry of `lamSortedRandom n r hr` is an integer in `[-n, n]`. -/
theorem lamSortedRandom_bounds_and_int {n : ℕ} (r : Fin n → ℤ)
    (hr : ∀ i, -(n : ℤ) ≤ r i ∧ r i ≤ n) (i : Fin n) :
    -(n : ℝ) ≤ lamSortedRandom n r hr i ∧ lamSortedRandom n r hr i ≤ (n : ℝ) ∧
      ∃ z : ℤ, (z : ℝ) = lamSortedRandom n r hr i := by
  rw [lamSortedRandom_apply]
  obtain ⟨hlo, hhi⟩ := hr (Tuple.sort r (Fin.rev i))
  exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi, r (Tuple.sort r (Fin.rev i)), rfl⟩

/-- The sum of `lamSortedRandom n r hr` equals the sum of the original integer vector `r`. -/
theorem sum_lamSortedRandom {n : ℕ} (r : Fin n → ℤ)
    (hr : ∀ i, -(n : ℤ) ≤ r i ∧ r i ≤ n) :
    ∑ i : Fin n, lamSortedRandom n r hr i = ∑ i : Fin n, (r i : ℝ) := by
  simp only [lamSortedRandom_apply]
  have hrev := Equiv.sum_comp Fin.revPerm (fun k ↦ (r (Tuple.sort r k) : ℝ))
  have hrev' : ∑ x : Fin n, (r (Tuple.sort r x.rev) : ℝ) =
      ∑ k : Fin n, (r (Tuple.sort r k) : ℝ) := by
    simpa [Fin.revPerm] using hrev
  rw [hrev']
  exact Equiv.sum_comp (Tuple.sort r) (fun j ↦ (r j : ℝ))

/-- The standard `p`-median weight vector `(1, …, 1)` (`λ_{10}` in Table 1). -/
def lamPMedian (n : ℕ) : Fin n → ℝ := fun _ ↦ 1

/-- Unapplied definitional equation for `lamPMedian`. -/
lemma lamPMedian_def (n : ℕ) : lamPMedian n = fun _ ↦ 1 := by rfl

/-- Pointwise evaluation of `lamPMedian`. -/
@[simp, grind =]
lemma lamPMedian_apply (n : ℕ) (i : Fin n) : lamPMedian n i = 1 := by rfl

/-- `lamPMedian n` is non-increasing. -/
theorem antitone_lamPMedian (n : ℕ) : Antitone (lamPMedian n) :=
  fun _ _ _ ↦ le_rfl

/-- `orderedMedianFun (lamPMedian n) x` equals `∑ i, x i`. -/
theorem orderedMedianFun_lamPMedian {n : ℕ} (x : Fin n → ℝ) :
    orderedMedianFun (lamPMedian n) x = ∑ i : Fin n, x i := by
  rw [orderedMedianFun_apply]
  simp only [lamPMedian_apply, one_mul, TauCeti.orderStatistic_def]
  exact Equiv.sum_comp (Tuple.sort x) x

/-! ### 3. Concrete `n = 5` sanity witness and strict lower-bound gap -/

private lemma tuple_sort_fin5_sample :
    let r : Fin 5 → ℤ := ![-3, 5, 0, -3, 2]
    ∀ k : Fin 5, r (Tuple.sort r k) = (![-3, -3, 0, 2, 5] : Fin 5 → ℤ) k := by
  intro r k
  have hdef : r (Tuple.sort r k) = TauCeti.orderStatistic k r :=
    (TauCeti.orderStatistic_def k r).symm
  rw [hdef]
  refine le_antisymm ?_ ?_
  · rw [TauCeti.orderStatistic_le_iff]; fin_cases k <;> decide
  · by_contra hlt
    have hle : TauCeti.orderStatistic k r ≤ (![-3, -3, 0, 2, 5] : Fin 5 → ℤ) k - 1 := by
      omega
    rw [TauCeti.orderStatistic_le_iff] at hle
    fin_cases k <;> revert hle <;> decide

/-- Concrete `n = 5`, `k = 2` sanity check verifying all ten benchmark weight vectors,
including a non-monotone bounded integer vector sorted into `![5, 2, 0, -3, -3]`, and their
non-increasing monotonicity. -/
theorem benchmarkWeights5_witness :
    let r : Fin 5 → ℤ := ![-3, 5, 0, -3, 2]
    have hr : ∀ i, -((5 : ℕ) : ℤ) ≤ r i ∧ r i ≤ (5 : ℕ) := by decide
    (lamObnoxPMedian 5 = ![-1, -1, -1, -1, -1] ∧ Antitone (lamObnoxPMedian 5)) ∧
    (lamObnoxPCenter 5 = ![0, 0, 0, 0, -1] ∧ Antitone (lamObnoxPCenter 5)) ∧
    (lamObnoxKCentrum 5 2 = ![0, 0, 0, -1, -1] ∧ Antitone (lamObnoxKCentrum 5 2)) ∧
    (lamKMin 5 2 = ![1, 1, 0, 0, 0] ∧ Antitone (lamKMin 5 2)) ∧
    (lamObnoxKRange 5 2 = ![1, 1, -1, -1, -1] ∧ Antitone (lamObnoxKRange 5 2)) ∧
    (lamObnoxRange 5 = ![1, 0, 0, 0, -1] ∧ Antitone (lamObnoxRange 5)) ∧
    (lamReverse 5 = ![5, 4, 3, 2, 1] ∧ Antitone (lamReverse 5)) ∧
    (lamNegReverse 5 = ![-1, -2, -3, -4, -5] ∧ Antitone (lamNegReverse 5)) ∧
    (lamSortedRandom 5 r hr = ![5, 2, 0, -3, -3] ∧ Antitone (lamSortedRandom 5 r hr)) ∧
    (lamPMedian 5 = ![1, 1, 1, 1, 1] ∧ Antitone (lamPMedian 5)) := by
  intro r hr
  refine ⟨⟨?_, antitone_lamObnoxPMedian 5⟩, ⟨?_, antitone_lamObnoxPCenter 5⟩,
    ⟨?_, antitone_lamObnoxKCentrum 5 2⟩, ⟨?_, antitone_lamKMin 5 2⟩,
    ⟨?_, antitone_lamObnoxKRange 5 2⟩, ⟨?_, antitone_lamObnoxRange 5⟩,
    ⟨?_, antitone_lamReverse 5⟩, ⟨?_, antitone_lamNegReverse 5⟩,
    ⟨?_, antitone_lamSortedRandom 5 r hr⟩, ⟨?_, antitone_lamPMedian 5⟩⟩
  · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp
  · ext i; fin_cases i <;> simp <;> norm_num
  · ext i; fin_cases i <;> simp <;> norm_num
  · ext i; dsimp only [r]; rw [lamSortedRandom_apply, tuple_sort_fin5_sample]
    fin_cases i <;> simp
  · ext i; fin_cases i <;> simp

private lemma lineDist5_rowMax (i : Fin 5) :
    let c : Matrix (Fin 5) (Fin 5) ℝ :=
      fun a b ↦ ((Int.natAbs ((a.val : ℤ) - b.val) : ℕ) : ℝ)
    rowMaxCost c i = (![4, 3, 2, 3, 4] : Fin 5 → ℝ) i := by
  intro c
  refine le_antisymm ?_ ?_
  · rw [rowMaxCost_le_iff]; intro j
    fin_cases i <;> fin_cases j <;> simp [c] <;> norm_num
  · fin_cases i
    · have h : c 0 4 = 4 := by simp [c]
      exact h ▸ le_rowMaxCost c 0 4
    · have h : c 1 4 = 3 := by simp [c]; norm_num
      exact h ▸ le_rowMaxCost c 1 4
    · have h : c 2 0 = 2 := by simp [c]
      exact h ▸ le_rowMaxCost c 2 0
    · have h : c 3 0 = 3 := by simp [c]
      exact h ▸ le_rowMaxCost c 3 0
    · have h : c 4 0 = 4 := by simp [c]
      exact h ▸ le_rowMaxCost c 4 0

private lemma orderStatistic_lineDist5_rowMax (k : Fin 5) :
    let c : Matrix (Fin 5) (Fin 5) ℝ :=
      fun a b ↦ ((Int.natAbs ((a.val : ℤ) - b.val) : ℕ) : ℝ)
    TauCeti.orderStatistic k (rowMaxCost c) = (![2, 3, 3, 4, 4] : Fin 5 → ℝ) k := by
  intro c
  let r : Fin 5 → ℤ := ![4, 3, 2, 3, 4]
  have hrow : rowMaxCost c = fun i ↦ (r i : ℝ) := by
    ext i; rw [lineDist5_rowMax i]; fin_cases i <;> simp [r]
  rw [hrow, show (fun i ↦ (r i : ℝ)) = (Int.cast : ℤ → ℝ) ∘ r from rfl,
    TauCeti.orderStatistic_comp_of_monotone Int.cast Int.cast_mono k r]
  have hsort : TauCeti.orderStatistic k r = (![2, 3, 3, 4, 4] : Fin 5 → ℤ) k := by
    refine le_antisymm ?_ ?_
    · rw [TauCeti.orderStatistic_le_iff]; fin_cases k <;> decide
    · by_contra hlt
      have hle : TauCeti.orderStatistic k r ≤ (![2, 3, 3, 4, 4] : Fin 5 → ℤ) k - 1 := by
        omega
      rw [TauCeti.orderStatistic_le_iff] at hle
      fin_cases k <;> revert hle <;> decide
  rw [hsort]; fin_cases k <;> simp

/-- Non-degenerate `n = 5, p = 2` witness on the 1D line-distance cost matrix showing a strict
gap `initLowerBound < dompOptVal` for both mixed-sign (`lamObnoxKRange 5 2`) and positive
(`lamReverse 5`) benchmark weight vectors. -/
theorem initLowerBound_strict_gap_witness :
    let c : Matrix (Fin 5) (Fin 5) ℝ :=
      fun a b ↦ ((Int.natAbs ((a.val : ℤ) - b.val) : ℕ) : ℝ)
    (∀ i j, 0 ≤ c i j) ∧
    (initLowerBound c (lamObnoxKRange 5 2) = -11 ∧
      initLowerBound c (lamObnoxKRange 5 2) < dompOptVal c (lamObnoxKRange 5 2) 2 ∧
      dompOptVal c (lamObnoxKRange 5 2) 2 ≤ -6) ∧
    (initLowerBound c (lamReverse 5) = 0 ∧
      initLowerBound c (lamReverse 5) < dompOptVal c (lamReverse 5) 2) := by
  intro c
  have hc_nonneg : ∀ i j, 0 ≤ c i j := fun i j ↦ Nat.cast_nonneg _
  have hmin0 : rowMinCost c = fun _ ↦ 0 := by
    ext i
    refine le_antisymm ?_ ?_
    · simpa [c] using rowMinCost_le c i i
    · rw [le_rowMinCost_iff]; intro j; exact hc_nonneg i j
  have hos_min : ∀ k : Fin 5, TauCeti.orderStatistic k (rowMinCost c) = 0 := fun k ↦ by
    rw [hmin0, orderStatistic_of_monotone (fun _ _ _ ↦ le_rfl)]
  have hinit1 : initLowerBound c (lamObnoxKRange 5 2) = -11 := by
    rw [initLowerBound_apply, Finset.sum_filter, Finset.sum_filter,
      Fin.sum_univ_five, Fin.sum_univ_five]
    simp only [hos_min, mul_zero, ite_self, zero_add]
    have h0 : lamObnoxKRange 5 2 0 = 1 := by simp
    have h1 : lamObnoxKRange 5 2 1 = 1 := by simp
    have h2 : lamObnoxKRange 5 2 2 = -1 := by simp
    have h3 : lamObnoxKRange 5 2 3 = -1 := by simp
    have h4 : lamObnoxKRange 5 2 4 = -1 := by simp
    rw [h0, h1, h2, h3, h4, orderStatistic_lineDist5_rowMax 2,
      orderStatistic_lineDist5_rowMax 3, orderStatistic_lineDist5_rowMax 4]
    norm_num
  have hopt1_ge : -9 ≤ dompOptVal c (lamObnoxKRange 5 2) 2 := by
    refine le_dompOptVal c (lamObnoxKRange 5 2) (by omega) (by omega) fun Y hY hcard ↦ ?_
    have hle3 : ∀ i : Fin 5, allocCost c Y hY i ≤ 3 := fun i ↦ by
      have hcard_far : #{j : Fin 5 | 4 ≤ Int.natAbs ((i.val : ℤ) - j.val)} ≤ 1 := by
        fin_cases i <;> decide
      have hnotSub : ¬ Y ⊆ ({j : Fin 5 | 4 ≤ Int.natAbs ((i.val : ℤ) - j.val)} : Finset _) := by
        intro hsub
        have := (Finset.card_le_card hsub).trans hcard_far
        omega
      obtain ⟨j, hjY, hjnot⟩ := Finset.not_subset.mp hnotSub
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le] at hjnot
      have hcij : c i j ≤ 3 := by dsimp [c]; exact_mod_cast Nat.le_of_lt_succ hjnot
      exact (allocCost_le c hY i hjY).trans hcij
    have hos_ge0 : ∀ k : Fin 5, 0 ≤ TauCeti.orderStatistic k (allocCost c Y hY) := fun k ↦ by
      rw [← hos_min k]; exact orderStatistic_rowMinCost_le_allocCost c hY k
    have hos_le3 : ∀ k : Fin 5, TauCeti.orderStatistic k (allocCost c Y hY) ≤ 3 := fun k ↦
      (orderStatistic_mono hle3 k).trans_eq (orderStatistic_of_monotone (fun _ _ _ ↦ le_rfl) k)
    rw [dompCombObj_apply, orderedMedianFun_apply, Fin.sum_univ_five]
    have hl0 : lamObnoxKRange 5 2 0 = 1 := by simp
    have hl1 : lamObnoxKRange 5 2 1 = 1 := by simp
    have hl2 : lamObnoxKRange 5 2 2 = -1 := by simp
    have hl3 : lamObnoxKRange 5 2 3 = -1 := by simp
    have hl4 : lamObnoxKRange 5 2 4 = -1 := by simp
    rw [hl0, hl1, hl2, hl3, hl4]
    linarith [hos_ge0 0, hos_ge0 1, hos_le3 2, hos_le3 3, hos_le3 4]
  have hopt1_le : dompOptVal c (lamObnoxKRange 5 2) 2 ≤ -6 := by
    let Y₀ : Finset (Fin 5) := {0, 1}
    have hY₀ : Y₀.Nonempty := ⟨0, by simp [Y₀]⟩
    have hcard₀ : Y₀.card = 2 := by decide
    refine (dompOptVal_le c (lamObnoxKRange 5 2) Y₀ hY₀ hcard₀).trans_eq ?_
    have ha : allocCost c Y₀ hY₀ = ![0, 0, 1, 2, 3] := by
      ext i
      refine le_antisymm ?_ ?_
      · fin_cases i
        · exact (allocCost_le c hY₀ 0 (j := 0) (by simp [Y₀])).trans_eq (by simp [c])
        · exact (allocCost_le c hY₀ 1 (j := 1) (by simp [Y₀])).trans_eq (by simp [c])
        · exact (allocCost_le c hY₀ 2 (j := 1) (by simp [Y₀])).trans_eq
            (by simp [c]; norm_num)
        · exact (allocCost_le c hY₀ 3 (j := 1) (by simp [Y₀])).trans_eq
            (by simp [c]; norm_num)
        · exact (allocCost_le c hY₀ 4 (j := 1) (by simp [Y₀])).trans_eq
            (by simp [c]; norm_num)
      · rw [le_allocCost_iff]; intro j hj
        have hj' : j = 0 ∨ j = 1 := by simpa [Y₀] using hj
        fin_cases i <;> rcases hj' with rfl | rfl <;> simp [c] <;> norm_num
    have ha_mono : Monotone (allocCost c Y₀ hY₀) := by
      rw [ha]; intro a b hab; fin_cases a <;> fin_cases b <;> simp at hab ⊢; norm_num
    rw [dompCombObj_apply, orderedMedianFun_of_monotone _ ha_mono, ha, Fin.sum_univ_five]
    simp [lamObnoxKRange_apply]; norm_num
  have hinit2 : initLowerBound c (lamReverse 5) = 0 := by
    rw [initLowerBound_apply, Finset.sum_filter, Finset.sum_filter]
    have hpos : ∀ i : Fin 5, ¬ lamReverse 5 i < 0 := fun i ↦
      not_lt.mpr (by linarith [(lamReverse_bounds i).1])
    simp only [hos_min, mul_zero, ite_self, Finset.sum_const_zero, hpos, ite_false, zero_add]
  have hopt2_ge : 6 ≤ dompOptVal c (lamReverse 5) 2 := by
    refine le_dompOptVal c (lamReverse 5) (by omega) (by omega) fun Y hY hcard ↦ ?_
    have hos_ge0 : ∀ k : Fin 5, 0 ≤ TauCeti.orderStatistic k (allocCost c Y hY) := fun k ↦ by
      rw [← hos_min k]; exact orderStatistic_rowMinCost_le_allocCost c hY k
    have hos2_ge1 : 1 ≤ TauCeti.orderStatistic 2 (allocCost c Y hY) := by
      by_contra hlt; push Not at hlt
      have hcard_lt : #{i : Fin 5 | allocCost c Y hY i < 1} ≤ Y.card := by
        refine Finset.card_le_card fun i hi ↦ ?_
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
        obtain ⟨j, hjY, hjeq⟩ := exists_mem_allocCost_eq c hY i
        by_contra hiY
        have hne : j ≠ i := fun h ↦ hiY (h ▸ hjY)
        have hge1 : 1 ≤ c i j := by
          have hpos : 0 < Int.natAbs ((i.val : ℤ) - j.val) := by
            rw [Int.natAbs_pos]; intro hsub; exact hne (Fin.ext (by omega))
          dsimp [c]; exact_mod_cast hpos
        linarith
      rw [TauCeti.orderStatistic_lt_iff] at hlt
      change 2 < #{i : Fin 5 | allocCost c Y hY i < 1} at hlt
      omega
    have hos3_ge1 : 1 ≤ TauCeti.orderStatistic 3 (allocCost c Y hY) :=
      hos2_ge1.trans (orderStatistic_monotone (allocCost c Y hY) (by decide : (2 : Fin 5) ≤ 3))
    have hos4_ge1 : 1 ≤ TauCeti.orderStatistic 4 (allocCost c Y hY) :=
      hos2_ge1.trans (orderStatistic_monotone (allocCost c Y hY) (by decide : (2 : Fin 5) ≤ 4))
    rw [dompCombObj_apply, orderedMedianFun_apply, Fin.sum_univ_five]
    have hr0 : lamReverse 5 0 = 5 := by simp [lamReverse_apply]
    have hr1 : lamReverse 5 1 = 4 := by simp [lamReverse_apply]; norm_num
    have hr2 : lamReverse 5 2 = 3 := by simp [lamReverse_apply]; norm_num
    have hr3 : lamReverse 5 3 = 2 := by simp [lamReverse_apply]; norm_num
    have hr4 : lamReverse 5 4 = 1 := by simp [lamReverse_apply]; norm_num
    rw [hr0, hr1, hr2, hr3, hr4]
    linarith [hos_ge0 0, hos_ge0 1]
  refine ⟨hc_nonneg, ⟨hinit1, by linarith, hopt1_le⟩, ⟨hinit2, by linarith⟩⟩

end Papers.arxiv_2602_15151
