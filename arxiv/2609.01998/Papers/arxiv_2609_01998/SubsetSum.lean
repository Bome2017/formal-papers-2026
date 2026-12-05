module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Garrison, Chris Seiler, Aliaksei
   Semchankau, "New Upper bounds on the Mondrian Art Problem", arXiv:2609.01998,
   https://arxiv.org/abs/2609.01998. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.Additive.SubsetSum
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Subset-Sum Lemmas and Centered-Interval Algorithms

This module formalizes the subset-sum lemmas and constructive algorithms used in
`arXiv:2609.01998` to choose distinct strip widths and rectangle heights summing to a prescribed
side length `N` within a centered integer interval `[m - L, m + L]`.

First, we formalize the descending greedy subset-sum procedure `basicSubsetSum` on `{1, ..., L}`
and prove that every natural number `r ≤ s * (s + 1) / 2` is the sum of a subset of `{0, ..., s}`.
Second, we define `minTriangleBound r` as the least positive integer `s` with
`r ≤ s * (s + 1) / 2`, establish its sharp square-root upper bound `(s : ℝ) - 1 < √(2 * m)` for
`r < m`, and prove existence of subset-sum representations of `m * k + r` and of general targets `N`
inside `[m - ℓ, m + ℓ]`. Third, we formalize the constructive procedure `rangeSubsetSum`, which
combines shifted greedy residues `m + x` with symmetric pairs `{m - w, m + w}` (and `m` when parity
requires), proving interval containment, element positivity, exact cardinality `N / m`, and exact
sum `N`.

## Main declarations

* `Papers.arxiv_2609_01998.basicSubsetSumAux`: descending greedy subset-sum loop on `{1, ..., i}`.
* `Papers.arxiv_2609_01998.basicSubsetSum`: greedy subset-sum selector on `{1, ..., L}`.
* `Papers.arxiv_2609_01998.sum_basicSubsetSum`: `basicSubsetSum L N` sums to `N` whenever
  `N ≤ L * (L + 1) / 2`.
* `Papers.arxiv_2609_01998.exists_subset_Icc_sum_eq` and
  `Papers.arxiv_2609_01998.mem_subsetSum_Icc_of_le_triangle`: subset-sum representation of any
  `r ≤ s * (s + 1) / 2` inside `Finset.Icc 0 s`.
* `Papers.arxiv_2609_01998.minTriangleBound`: smallest positive integer `s` satisfying
  `r ≤ s * (s + 1) / 2`.
* `Papers.arxiv_2609_01998.sub_one_lt_sqrt_two_mul_of_lt`: bound
  `(minTriangleBound r : ℝ) - 1 < √(2 * m)` for `r < m`.
* `Papers.arxiv_2609_01998.exists_subset_Icc_sum_eq_mul_add` and
  `Papers.arxiv_2609_01998.exists_subset_Icc_sum_eq_mul_add_card`: subset-sum representation of
  `m * k + r` inside `Finset.Icc (m - ℓ) (m + ℓ)`.
* `Papers.arxiv_2609_01998.exists_subset_Icc_sum_eq_of_mem_range` and
  `Papers.arxiv_2609_01998.mem_subsetSum_Icc_of_mem_range`: subset-sum representation of any
  target `N` in `[m * (√(2 * m) + 1), 2 * m * ℓ - m * (√(2 * m) + 1)]` inside
  `Finset.Icc (m - ℓ) (m + ℓ)`.
* `Papers.arxiv_2609_01998.rangeSubsetSumWhile` and
  `Papers.arxiv_2609_01998.rangeSubsetSum`: constructive centered-interval subset-sum algorithm
  and its correctness theorems `rangeSubsetSum_subset_Icc`, `pos_of_mem_rangeSubsetSum`,
  `sum_rangeSubsetSum`, and `card_rangeSubsetSum`.

## Source correspondence

* `main.tex`, :
  `exists_subset_Icc_sum_eq`, `mem_subsetSum_Icc_of_le_triangle`.
* `main.tex`, :
  `minTriangleBound`, `sub_one_lt_sqrt_two_mul_of_lt`, `exists_subset_Icc_sum_eq_mul_add_card`,
  `exists_subset_Icc_sum_eq_mul_add`.
* `main.tex`, :
  `exists_subset_Icc_sum_eq_of_mem_range`, `mem_subsetSum_Icc_of_mem_range`.
* `main.tex`, Algorithm `BasicSubsetSum`:
  `basicSubsetSumAux`, `basicSubsetSum`, `basicSubsetSum_subset_Icc_one`, `sum_basicSubsetSum`.
* `main.tex`, Section `sec:impl` and Algorithm `RangeSubsetSum`:
  `rangeSubsetSumWhile`, `rangeSubsetSum`, `rangeSubsetSum_subset_Icc`,
  `pos_of_mem_rangeSubsetSum`, `sum_rangeSubsetSum`, `card_rangeSubsetSum`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_01998

open scoped Finset

/-! ### Greedy subset-sum on `{1, ..., L}` -/

/-- Tail-recursive descending loop of the greedy subset-sum algorithm: scanning from `i` down to
`1`, each candidate is adjoined to the accumulator `S` whenever doing so keeps the sum at most
`N`. -/
def basicSubsetSumAux : ℕ → Finset ℕ → ℕ → Finset ℕ
  | 0, S, _ => S
  | i + 1, S, N =>
    if (i + 1) + ∑ x ∈ S, x ≤ N then
      basicSubsetSumAux i (insert (i + 1) S) N
    else
      basicSubsetSumAux i S N

@[simp]
theorem basicSubsetSumAux_zero (S : Finset ℕ) (N : ℕ) :
    basicSubsetSumAux 0 S N = S :=
  rfl

theorem basicSubsetSumAux_succ (i : ℕ) (S : Finset ℕ) (N : ℕ) :
    basicSubsetSumAux (i + 1) S N =
      if (i + 1) + ∑ x ∈ S, x ≤ N then
        basicSubsetSumAux i (insert (i + 1) S) N
      else
        basicSubsetSumAux i S N :=
  rfl

/-- Greedy subset-sum algorithm scanning `L` down to `1` and selecting elements whose running sum
does not exceed `N`. -/
def basicSubsetSum (L N : ℕ) : Finset ℕ :=
  basicSubsetSumAux L ∅ N

theorem basicSubsetSum_def (L N : ℕ) :
    basicSubsetSum L N = basicSubsetSumAux L ∅ N :=
  rfl

@[simp]
theorem basicSubsetSum_zero (N : ℕ) :
    basicSubsetSum 0 N = ∅ :=
  rfl

private lemma basicSubsetSumAux_eq_union (k : ℕ) (S : Finset ℕ) (N : ℕ)
    (hS : ∀ x ∈ S, k < x) (hsum : ∑ x ∈ S, x ≤ N) :
    basicSubsetSumAux k S N = S ∪ basicSubsetSumAux k ∅ (N - ∑ x ∈ S, x) := by
  induction k generalizing S N with
  | zero =>
    simp
  | succ k ih =>
    have hk_not_mem : k + 1 ∉ S := fun hk => Nat.lt_irrefl (k + 1) (hS (k + 1) hk)
    have hcond :
        ((k + 1) + ∑ x ∈ S, x ≤ N) ↔
          (k + 1) + ∑ x ∈ (∅ : Finset ℕ), x ≤ N - ∑ x ∈ S, x := by
      simp only [Finset.sum_empty, add_zero]
      omega
    rw [basicSubsetSumAux_succ, basicSubsetSumAux_succ]
    by_cases h : (k + 1) + ∑ x ∈ S, x ≤ N
    · have h' : (k + 1) + ∑ x ∈ (∅ : Finset ℕ), x ≤ N - ∑ x ∈ S, x := hcond.mp h
      rw [ite_eq_left_iff.mpr (fun hn => (hn h).elim),
        ite_eq_left_iff.mpr (fun hn => (hn h').elim)]
      have hS_ins : ∀ x ∈ insert (k + 1) S, k < x := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hxS
        · exact Nat.lt_succ_self k
        · exact Nat.lt_of_succ_lt (hS x hxS)
      have hsum_ins : ∑ x ∈ insert (k + 1) S, x ≤ N := by
        rwa [Finset.sum_insert hk_not_mem]
      have hS_sing : ∀ x ∈ ({k + 1} : Finset ℕ), k < x := by
        intro x hx
        rw [Finset.mem_singleton.mp hx]
        exact Nat.lt_succ_self k
      have hsum_sing : ∑ x ∈ ({k + 1} : Finset ℕ), x ≤ N - ∑ x ∈ S, x := by
        simp only [Finset.sum_singleton]
        omega
      have hins_empty : insert (k + 1) (∅ : Finset ℕ) = {k + 1} := by simp
      rw [ih (insert (k + 1) S) N hS_ins hsum_ins, hins_empty,
        ih {k + 1} (N - ∑ x ∈ S, x) hS_sing hsum_sing, Finset.sum_insert hk_not_mem,
        Finset.sum_singleton]
      have hsub : N - (k + 1 + ∑ x ∈ S, x) = N - ∑ x ∈ S, x - (k + 1) := by omega
      rw [hsub]
      ext x
      simp [or_left_comm]
    · have h' : ¬ ((k + 1) + ∑ x ∈ (∅ : Finset ℕ), x ≤ N - ∑ x ∈ S, x) :=
        fun hc => h (hcond.mpr hc)
      rw [ite_eq_right_iff.mpr (fun hp => (h hp).elim),
        ite_eq_right_iff.mpr (fun hp => (h' hp).elim)]
      exact ih S N (fun x hx => Nat.lt_of_succ_lt (hS x hx)) hsum

/-- Top-down recurrence satisfied by `basicSubsetSum`: at step `L + 1`, the element `L + 1` is
selected if and only if `L + 1 ≤ N`, reducing the remaining target to `N - (L + 1)`. -/
theorem basicSubsetSum_succ (L N : ℕ) :
    basicSubsetSum (L + 1) N =
      if L + 1 ≤ N then insert (L + 1) (basicSubsetSum L (N - (L + 1)))
      else basicSubsetSum L N := by
  rw [basicSubsetSum_def, basicSubsetSumAux_succ, Finset.sum_empty, add_zero]
  split_ifs with h
  · have hins_empty : insert (L + 1) (∅ : Finset ℕ) = {L + 1} := by simp
    rw [hins_empty,
      basicSubsetSumAux_eq_union L {L + 1} N
        (fun x hx => by rw [Finset.mem_singleton.mp hx]; exact Nat.lt_succ_self L)
        (by simpa using h)]
    simp [basicSubsetSum_def, Finset.singleton_union]
  · rfl

@[simp]
theorem basicSubsetSum_zero_right (L : ℕ) :
    basicSubsetSum L 0 = ∅ := by
  induction L with
  | zero => rfl
  | succ L ih =>
    rw [basicSubsetSum_succ]
    simp [ih]

/-- Every element chosen by `basicSubsetSum L N` lies in `Finset.Icc 1 L`. -/
theorem basicSubsetSum_subset_Icc_one (L N : ℕ) :
    basicSubsetSum L N ⊆ Finset.Icc 1 L := by
  induction L generalizing N with
  | zero => simp
  | succ L ih =>
    rw [basicSubsetSum_succ]
    split_ifs with h
    · refine Finset.insert_subset ?_ ((ih (N - (L + 1))).trans
        (Finset.Icc_subset_Icc_right (Nat.le_succ L)))
      rw [Finset.mem_Icc]
      omega
    · exact (ih N).trans (Finset.Icc_subset_Icc_right (Nat.le_succ L))

/-- Every element chosen by `basicSubsetSum L N` lies in `Finset.Icc 0 L`. -/
theorem basicSubsetSum_subset_Icc_zero (L N : ℕ) :
    basicSubsetSum L N ⊆ Finset.Icc 0 L :=
  (basicSubsetSum_subset_Icc_one L N).trans (Finset.Icc_subset_Icc_left (Nat.zero_le 1))

/-- Every element chosen by `basicSubsetSum L N` is strictly positive. -/
theorem pos_of_mem_basicSubsetSum {L N x : ℕ} (hx : x ∈ basicSubsetSum L N) :
    0 < x := by
  have hx' := basicSubsetSum_subset_Icc_one L N hx
  rw [Finset.mem_Icc] at hx'
  omega

/-- Every element chosen by `basicSubsetSum L N` is at most `L`. -/
theorem le_of_mem_basicSubsetSum {L N x : ℕ} (hx : x ∈ basicSubsetSum L N) :
    x ≤ L :=
  (Finset.mem_Icc.mp (basicSubsetSum_subset_Icc_one L N hx)).2

/-- `basicSubsetSum L N` contains at most `L` elements. -/
theorem card_basicSubsetSum_le (L N : ℕ) :
    #(basicSubsetSum L N) ≤ L := by
  calc
    #(basicSubsetSum L N) ≤ #(Finset.Icc 1 L) :=
      Finset.card_le_card (basicSubsetSum_subset_Icc_one L N)
    _ = L := by simp

/-- The sum of `basicSubsetSum L N` never exceeds the target `N`. -/
theorem sum_basicSubsetSum_le (L N : ℕ) :
    ∑ x ∈ basicSubsetSum L N, x ≤ N := by
  induction L generalizing N with
  | zero => simp
  | succ L ih =>
    rw [basicSubsetSum_succ]
    split_ifs with h
    · have hnot : L + 1 ∉ basicSubsetSum L (N - (L + 1)) := fun hmem =>
        Nat.not_lt.mpr (le_of_mem_basicSubsetSum hmem) (Nat.lt_succ_self L)
      rw [Finset.sum_insert hnot]
      have hih := ih (N - (L + 1))
      omega
    · exact ih N

private lemma triangle_succ (L : ℕ) :
    (L + 1) * (L + 2) / 2 = L * (L + 1) / 2 + (L + 1) := by
  have hmul : (L + 1) * (L + 2) = L * (L + 1) + (L + 1) * 2 := by ring
  rw [hmul, Nat.add_mul_div_right _ _ (by positivity)]

private lemma self_le_triangle (L : ℕ) :
    L ≤ L * (L + 1) / 2 := by
  induction L with
  | zero => simp
  | succ L ih =>
    rw [triangle_succ]
    omega

/-- Whenever `N` is at most the triangular number `L * (L + 1) / 2`, the greedy selection
`basicSubsetSum L N` sums to `N`. -/
theorem sum_basicSubsetSum {L N : ℕ} (hN : N ≤ L * (L + 1) / 2) :
    ∑ x ∈ basicSubsetSum L N, x = N := by
  induction L generalizing N with
  | zero =>
    have hN0 : N = 0 := by omega
    simp [hN0]
  | succ L ih =>
    rw [triangle_succ] at hN
    rw [basicSubsetSum_succ]
    split_ifs with h
    · have hnot : L + 1 ∉ basicSubsetSum L (N - (L + 1)) := fun hmem =>
        Nat.not_lt.mpr (le_of_mem_basicSubsetSum hmem) (Nat.lt_succ_self L)
      rw [Finset.sum_insert hnot, ih (by omega)]
      omega
    · have hL_tri := self_le_triangle L
      exact ih (by omega)

/-! ### Triangular subset-sum lemma -/

/-- Every integer `r ≤ s * (s + 1) / 2` is the sum of a subset of `Finset.Icc 0 s`. -/
theorem exists_subset_Icc_sum_eq {s r : ℕ} (hr : r ≤ s * (s + 1) / 2) :
    ∃ B ⊆ Finset.Icc 0 s, ∑ x ∈ B, x = r :=
  ⟨basicSubsetSum s r, basicSubsetSum_subset_Icc_zero s r, sum_basicSubsetSum hr⟩

/-- Membership form of `exists_subset_Icc_sum_eq` in terms of `Finset.subsetSum`. -/
theorem mem_subsetSum_Icc_of_le_triangle {s r : ℕ} (hr : r ≤ s * (s + 1) / 2) :
    r ∈ (Finset.Icc 0 s).subsetSum :=
  Finset.mem_subsetSum_iff.mpr (exists_subset_Icc_sum_eq hr)

/-! ### Minimal triangular bound and centered subset-sum representations -/

/-- The smallest positive integer `s` such that `r ≤ s * (s + 1) / 2`. -/
def minTriangleBound (r : ℕ) : ℕ :=
  Nat.find (p := fun s ↦ 0 < s ∧ r ≤ s * (s + 1) / 2)
    (by exact ⟨r + 1, Nat.succ_pos r, (Nat.le_succ r).trans (self_le_triangle (r + 1))⟩)

/-- `minTriangleBound r` is always strictly positive. -/
theorem minTriangleBound_pos (r : ℕ) :
    0 < minTriangleBound r := by
  rw [minTriangleBound]
  exact (Nat.find_spec (p := fun s ↦ 0 < s ∧ r ≤ s * (s + 1) / 2) _).1

/-- `r` is bounded above by the `minTriangleBound r`-th triangular number. -/
theorem le_triangle_minTriangleBound (r : ℕ) :
    r ≤ minTriangleBound r * (minTriangleBound r + 1) / 2 := by
  rw [minTriangleBound]
  exact (Nat.find_spec (p := fun s ↦ 0 < s ∧ r ≤ s * (s + 1) / 2) _).2

/-- Minimality of `minTriangleBound r` among positive integers `s` satisfying
`r ≤ s * (s + 1) / 2`. -/
theorem minTriangleBound_le {r s : ℕ} (hs : 0 < s) (h : r ≤ s * (s + 1) / 2) :
    minTriangleBound r ≤ s := by
  rw [minTriangleBound]
  exact Nat.find_min' _ ⟨hs, h⟩

/-- Characterization of `minTriangleBound r = s` as the least positive integer whose triangular
number is at least `r`. -/
theorem minTriangleBound_eq_iff {r s : ℕ} :
    minTriangleBound r = s ↔
      0 < s ∧ r ≤ s * (s + 1) / 2 ∧ ∀ t : ℕ, 0 < t → r ≤ t * (t + 1) / 2 → s ≤ t := by
  constructor
  · rintro rfl
    exact ⟨minTriangleBound_pos r, le_triangle_minTriangleBound r,
      fun _ ht hr => minTriangleBound_le ht hr⟩
  · rintro ⟨hs, hr, hmin⟩
    exact le_antisymm (minTriangleBound_le hs hr)
      (hmin (minTriangleBound r) (minTriangleBound_pos r) (le_triangle_minTriangleBound r))

/-- `minTriangleBound` is monotone with respect to `r`. -/
theorem minTriangleBound_mono : Monotone minTriangleBound := fun _ _ h =>
  minTriangleBound_le (minTriangleBound_pos _) (h.trans (le_triangle_minTriangleBound _))

@[simp]
theorem minTriangleBound_zero :
    minTriangleBound 0 = 1 :=
  minTriangleBound_eq_iff.mpr ⟨Nat.one_pos, by simp, fun _ ht _ => ht⟩

@[simp]
theorem minTriangleBound_one :
    minTriangleBound 1 = 1 :=
  minTriangleBound_eq_iff.mpr ⟨Nat.one_pos, by decide, fun _ ht _ => ht⟩

/-- Whenever `1 < minTriangleBound r`, the preceding triangular number is strictly less than
`r`. -/
theorem triangle_pred_lt_of_one_lt_minTriangleBound {r : ℕ} (h : 1 < minTriangleBound r) :
    (minTriangleBound r - 1) * minTriangleBound r / 2 < r := by
  by_contra hle
  push Not at hle
  have hsub_pos : 0 < minTriangleBound r - 1 := by omega
  have hsucc : minTriangleBound r - 1 + 1 = minTriangleBound r := by omega
  rw [← hsucc] at hle
  have hmin := minTriangleBound_le hsub_pos hle
  omega

/-- For any `r < m` with `0 < m`, `minTriangleBound r - 1` is strictly bounded above by
`√(2 * m)`. -/
theorem sub_one_lt_sqrt_two_mul_of_lt {r m : ℕ} (hm : 0 < m) (hr : r < m) :
    ((minTriangleBound r : ℝ) - 1) < Real.sqrt (2 * (m : ℝ)) := by
  set s := minTriangleBound r
  have hs_pos : 1 ≤ s := minTriangleBound_pos r
  have hsq_nat : (s - 1) ^ 2 < 2 * m := by
    rcases eq_or_lt_of_le hs_pos with h1 | hgt
    · rw [← h1]
      omega
    · have htri : (s - 1) * s / 2 < r := triangle_pred_lt_of_one_lt_minTriangleBound hgt
      have hmul_lt : (s - 1) * s < 2 * r := by omega
      have hsq_le : (s - 1) ^ 2 ≤ (s - 1) * s := by
        rw [sq]
        exact Nat.mul_le_mul_left (s - 1) (Nat.sub_le s 1)
      omega
  have hsq_real : ((s : ℝ) - 1) ^ 2 < 2 * (m : ℝ) := by
    have hcast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
      rw [Nat.cast_sub hs_pos, Nat.cast_one]
    rw [← hcast]
    exact_mod_cast hsq_nat
  have hnonneg : 0 ≤ (s : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_pos
    linarith
  rw [← Real.sqrt_sq hnonneg]
  exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_real

/-- For any `r < m` with `0 < m`, `minTriangleBound r` is strictly less than `√(2 * m) + 1`. -/
theorem minTriangleBound_lt_sqrt_two_mul_add_one {r m : ℕ} (hm : 0 < m) (hr : r < m) :
    (minTriangleBound r : ℝ) < Real.sqrt (2 * (m : ℝ)) + 1 := by
  linarith [sub_one_lt_sqrt_two_mul_of_lt hm hr]

/-! ### Symmetric pair sets `{m - b, m + b}` -/

private lemma pairwiseDisjoint_symmPair {m : ℕ} {C : Finset ℕ}
    (hC : ∀ b ∈ C, 0 < b ∧ b ≤ m) :
    (C : Set ℕ).PairwiseDisjoint (fun b ↦ ({m - b, m + b} : Finset ℕ)) := by
  intro b₁ hb₁ b₂ hb₂ hne
  obtain ⟨hb₁_pos, hb₁_le⟩ := hC b₁ hb₁
  obtain ⟨hb₂_pos, hb₂_le⟩ := hC b₂ hb₂
  rw [Function.onFun, Finset.disjoint_left]
  intro x hx₁ hx₂
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx₁ hx₂
  omega

private lemma card_biUnion_symmPair {m : ℕ} {C : Finset ℕ}
    (hC : ∀ b ∈ C, 0 < b ∧ b ≤ m) :
    #(C.biUnion (fun b ↦ ({m - b, m + b} : Finset ℕ))) = 2 * #C := by
  rw [Finset.card_biUnion (pairwiseDisjoint_symmPair hC)]
  have hcard : ∀ b ∈ C, #({m - b, m + b} : Finset ℕ) = 2 := by
    intro b hb
    obtain ⟨hb_pos, hb_le⟩ := hC b hb
    exact Finset.card_pair (by omega)
  rw [Finset.sum_congr rfl hcard, Finset.sum_const, smul_eq_mul, mul_comm]

private lemma sum_biUnion_symmPair {m : ℕ} {C : Finset ℕ}
    (hC : ∀ b ∈ C, 0 < b ∧ b ≤ m) :
    ∑ x ∈ C.biUnion (fun b ↦ ({m - b, m + b} : Finset ℕ)), x = m * (2 * #C) := by
  rw [Finset.sum_biUnion (pairwiseDisjoint_symmPair hC)]
  have hsum : ∀ b ∈ C, (∑ x ∈ ({m - b, m + b} : Finset ℕ), x) = 2 * m := by
    intro b hb
    obtain ⟨hb_pos, hb_le⟩ := hC b hb
    rw [Finset.sum_pair (by omega)]
    omega
  rw [Finset.sum_congr rfl hsum, Finset.sum_const, smul_eq_mul]
  ring

private lemma notMem_biUnion_symmPair_self {m : ℕ} {C : Finset ℕ}
    (hC : ∀ b ∈ C, 0 < b ∧ b ≤ m) :
    m ∉ C.biUnion (fun b ↦ ({m - b, m + b} : Finset ℕ)) := by
  simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, not_exists, not_and]
  intro b hb hEq
  obtain ⟨hb_pos, hb_le⟩ := hC b hb
  omega

private lemma biUnion_symmPair_subset_Icc {m L : ℕ} {C : Finset ℕ}
    (hLm : L < m) (hC : ∀ b ∈ C, 0 < b ∧ b ≤ L) :
    C.biUnion (fun b ↦ ({m - b, m + b} : Finset ℕ)) ⊆ Finset.Icc (m - L) (m + L) := by
  intro x hx
  simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with ⟨b, hb, rfl | rfl⟩
  · obtain ⟨_, hbL⟩ := hC b hb
    rw [Finset.mem_Icc]
    omega
  · obtain ⟨_, hbL⟩ := hC b hb
    rw [Finset.mem_Icc]
    omega

/-! ### Centered subset-sum theorem and range corollary -/

/-- Strengthened cardinality-tracking form of `exists_subset_Icc_sum_eq_mul_add`: for positive
integers `m > ℓ ≥ √(2 * m) + 1`, residue `r < m`, and multiplier `k` with
`minTriangleBound r ≤ k ≤ 2 * ℓ - minTriangleBound r`, there exists a `k`-element subset of
`Finset.Icc (m - ℓ) (m + ℓ)` summing to `m * k + r`. -/
theorem exists_subset_Icc_sum_eq_mul_add_card {m ℓ r k : ℕ} (hm : 0 < m) (hℓ : 0 < ℓ)
    (hℓm : ℓ < m) (hℓ_lb : Real.sqrt (2 * (m : ℝ)) + 1 ≤ (ℓ : ℝ)) (hr : r < m)
    (hk_lb : minTriangleBound r ≤ k) (hk_ub : k ≤ 2 * ℓ - minTriangleBound r) :
    ∃ R ⊆ Finset.Icc (m - ℓ) (m + ℓ), #R = k ∧ ∑ x ∈ R, x = m * k + r := by
  set s := minTriangleBound r
  have hs_lt_ℓ : s < ℓ := by
    have hlt_real : (s : ℝ) < (ℓ : ℝ) :=
      (minTriangleBound_lt_sqrt_two_mul_add_one hm hr).trans_le hℓ_lb
    exact_mod_cast hlt_real
  have hs2ℓ : s ≤ 2 * ℓ := by
    rw [two_mul]
    exact (hs_lt_ℓ.trans (Nat.lt_add_of_pos_left hℓ)).le
  have hk_add : k + s ≤ 2 * ℓ := (Nat.le_sub_iff_add_le hs2ℓ).mp hk_ub
  set A := basicSubsetSum s r
  have hA_sub_s : A ⊆ Finset.Icc 1 s := basicSubsetSum_subset_Icc_one s r
  have hA_sub_ℓ : A ⊆ Finset.Icc 1 ℓ :=
    hA_sub_s.trans (Finset.Icc_subset_Icc_right hs_lt_ℓ.le)
  have hA_sum : ∑ a ∈ A, a = r := sum_basicSubsetSum (le_triangle_minTriangleBound r)
  have hA_card : #A ≤ s := card_basicSubsetSum_le s r
  set Sr := A.image (fun a ↦ m + a)
  have hinj : Function.Injective (fun a : ℕ ↦ m + a) := add_right_injective m
  have hSr_card : #Sr = #A := Finset.card_image_of_injective A hinj
  have hSr_sum : ∑ x ∈ Sr, x = m * #A + r := by
    rw [Finset.sum_image (fun _ _ _ _ h => hinj h), Finset.sum_add_distrib, Finset.sum_const,
      smul_eq_mul, hA_sum, mul_comm]
  have hSr_sub : Sr ⊆ Finset.Icc (m - ℓ) (m + ℓ) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨a, haA, rfl⟩
    have haℓ := Finset.mem_Icc.mp (hA_sub_ℓ haA)
    rw [Finset.mem_Icc]
    omega
  set B := Finset.Icc 1 ℓ \ A
  have hB_card : #B = ℓ - #A := by
    rw [Finset.card_sdiff_of_subset hA_sub_ℓ, Nat.card_Icc]
    omega
  set d := k - #A
  have hd_add : #A + d = k := by omega
  have hd_le_two_B : d ≤ 2 * #B := by omega
  have ht_le_B : d / 2 ≤ #B := by omega
  obtain ⟨C, hCB, hC_card⟩ := Finset.exists_subset_card_eq ht_le_B
  have hC_boundsL : ∀ b ∈ C, 0 < b ∧ b ≤ ℓ := by
    intro b hb
    have hbIcc := Finset.mem_Icc.mp (Finset.sdiff_subset (hCB hb))
    omega
  have hC_boundsM : ∀ b ∈ C, 0 < b ∧ b ≤ m := fun b hb =>
    ⟨(hC_boundsL b hb).1, (hC_boundsL b hb).2.trans hℓm.le⟩
  set P := C.biUnion (fun b ↦ ({m - b, m + b} : Finset ℕ))
  set Sm : Finset ℕ := if Odd d then insert m P else P
  have hP_sub : P ⊆ Finset.Icc (m - ℓ) (m + ℓ) :=
    biUnion_symmPair_subset_Icc hℓm hC_boundsL
  have hm_mem : m ∈ Finset.Icc (m - ℓ) (m + ℓ) := by
    rw [Finset.mem_Icc]
    omega
  have hSm_sub : Sm ⊆ Finset.Icc (m - ℓ) (m + ℓ) := by
    dsimp only [Sm]
    split_ifs
    · exact Finset.insert_subset hm_mem hP_sub
    · exact hP_sub
  have hm_notMem_P : m ∉ P := notMem_biUnion_symmPair_self hC_boundsM
  have hP_card : #P = 2 * (d / 2) := by
    rw [card_biUnion_symmPair hC_boundsM, hC_card]
  have hP_sum : ∑ x ∈ P, x = m * (2 * (d / 2)) := by
    rw [sum_biUnion_symmPair hC_boundsM, hC_card]
  have hSm_card : #Sm = d := by
    dsimp only [Sm]
    split_ifs with hodd
    · have hmod : d % 2 = 1 := Nat.odd_iff.mp hodd
      rw [Finset.card_insert_of_notMem hm_notMem_P, hP_card]
      omega
    · have hmod : d % 2 = 0 := Nat.not_odd_iff.mp hodd
      rw [hP_card]
      omega
  have hSm_sum : ∑ x ∈ Sm, x = m * d := by
    dsimp only [Sm]
    split_ifs with hodd
    · have hmod : d % 2 = 1 := Nat.odd_iff.mp hodd
      have hd_eq : 1 + 2 * (d / 2) = d := by omega
      rw [Finset.sum_insert hm_notMem_P, hP_sum]
      calc
        m + m * (2 * (d / 2)) = m * (1 + 2 * (d / 2)) := by ring
        _ = m * d := by rw [hd_eq]
    · have hmod : d % 2 = 0 := Nat.not_odd_iff.mp hodd
      have hd_eq : 2 * (d / 2) = d := by omega
      rw [hP_sum, hd_eq]
  have hDisj : Disjoint Sr Sm := by
    rw [Finset.disjoint_left]
    intro x hxSr hxSm
    rcases Finset.mem_image.mp hxSr with ⟨a, haA, rfl⟩
    have ha_pos : 0 < a := pos_of_mem_basicSubsetSum haA
    have hx_not_P : m + a ∉ P := by
      simp only [P, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, not_exists,
        not_and]
      intro b hb hEq
      have hb_not_A : b ∉ A := (Finset.mem_sdiff.mp (hCB hb)).2
      obtain ⟨hb_pos, hb_le⟩ := hC_boundsM b hb
      rcases hEq with h1 | h2
      · omega
      · have hab : a = b := by omega
        exact hb_not_A (hab ▸ haA)
    dsimp only [Sm] at hxSm
    split_ifs at hxSm with hodd
    · rcases Finset.mem_insert.mp hxSm with hEq | hxP
      · omega
      · exact hx_not_P hxP
    · exact hx_not_P hxSm
  refine ⟨Sr ∪ Sm, Finset.union_subset hSr_sub hSm_sub, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hDisj, hSr_card, hSm_card, hd_add]
  · rw [Finset.sum_union hDisj, hSr_sum, hSm_sum]
    calc
      m * #A + r + m * d = m * (#A + d) + r := by ring
      _ = m * k + r := by rw [hd_add]

/-- For positive integers `m > ℓ ≥ √(2 * m) + 1`, any `r < m`, and any integer `k` with
`minTriangleBound r ≤ k ≤ 2 * ℓ - minTriangleBound r`, there exists a subset of
`Finset.Icc (m - ℓ) (m + ℓ)` whose elements sum to `m * k + r`. -/
theorem exists_subset_Icc_sum_eq_mul_add {m ℓ r k : ℕ} (hm : 0 < m) (hℓ : 0 < ℓ)
    (hℓm : ℓ < m) (hℓ_lb : Real.sqrt (2 * (m : ℝ)) + 1 ≤ (ℓ : ℝ)) (hr : r < m)
    (hk_lb : minTriangleBound r ≤ k) (hk_ub : k ≤ 2 * ℓ - minTriangleBound r) :
    ∃ R ⊆ Finset.Icc (m - ℓ) (m + ℓ), ∑ x ∈ R, x = m * k + r := by
  obtain ⟨R, hR_sub, _, hR_sum⟩ :=
    exists_subset_Icc_sum_eq_mul_add_card hm hℓ hℓm hℓ_lb hr hk_lb hk_ub
  exact ⟨R, hR_sub, hR_sum⟩

/-- Every integer `N` in the closed interval
`[m * (√(2 * m) + 1), 2 * m * ℓ - m * (√(2 * m) + 1)]` with `ℓ < m` is the sum of a subset of
`Finset.Icc (m - ℓ) (m + ℓ)`. -/
theorem exists_subset_Icc_sum_eq_of_mem_range {m ℓ N : ℕ} (hℓm : ℓ < m)
    (hN_lb : (m : ℝ) * (Real.sqrt (2 * (m : ℝ)) + 1) ≤ (N : ℝ))
    (hN_ub : (N : ℝ) ≤ 2 * (m : ℝ) * (ℓ : ℝ) - (m : ℝ) * (Real.sqrt (2 * (m : ℝ)) + 1)) :
    ∃ R ⊆ Finset.Icc (m - ℓ) (m + ℓ), ∑ x ∈ R, x = N := by
  have hm : 0 < m := (Nat.zero_le ℓ).trans_lt hℓm
  have hm_real : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  have hℓ_lb : Real.sqrt (2 * (m : ℝ)) + 1 ≤ (ℓ : ℝ) := by
    have hcomb := hN_lb.trans hN_ub
    nlinarith
  have hℓ : 0 < ℓ := by
    have hsqrt_nn : 0 ≤ Real.sqrt (2 * (m : ℝ)) := Real.sqrt_nonneg _
    have hℓ_pos_real : (0 : ℝ) < (ℓ : ℝ) := by linarith
    exact_mod_cast hℓ_pos_real
  set k := N / m
  set r := N % m
  have hdiv : m * k + r = N := Nat.div_add_mod N m
  have hr : r < m := Nat.mod_lt N hm
  have hdiv_real : (m : ℝ) * (k : ℝ) + (r : ℝ) = (N : ℝ) := by exact_mod_cast hdiv
  have hr_real : (r : ℝ) < (m : ℝ) := by exact_mod_cast hr
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  set s := minTriangleBound r
  have hs_sqrt : (s : ℝ) - 1 < Real.sqrt (2 * (m : ℝ)) := sub_one_lt_sqrt_two_mul_of_lt hm hr
  have hk_lb : s ≤ k := by
    have hsqrt_lt_k : Real.sqrt (2 * (m : ℝ)) < (k : ℝ) := by nlinarith
    have hs_lt_k1 : (s : ℝ) < (k : ℝ) + 1 := by linarith
    have hs_lt_nat : s < k + 1 := by exact_mod_cast hs_lt_k1
    omega
  have hk_ub : k ≤ 2 * ℓ - s := by
    have hk_le_real : (k : ℝ) ≤ 2 * (ℓ : ℝ) - (Real.sqrt (2 * (m : ℝ)) + 1) := by nlinarith
    have hks_lt : (k : ℝ) + (s : ℝ) < 2 * (ℓ : ℝ) := by linarith
    have hks_nat : k + s < 2 * ℓ := by exact_mod_cast hks_lt
    omega
  obtain ⟨R, hR_sub, hR_sum⟩ :=
    exists_subset_Icc_sum_eq_mul_add hm hℓ hℓm hℓ_lb hr hk_lb hk_ub
  exact ⟨R, hR_sub, hR_sum.trans hdiv⟩

/-- Membership form of `exists_subset_Icc_sum_eq_of_mem_range` in terms of `Finset.subsetSum`. -/
theorem mem_subsetSum_Icc_of_mem_range {m ℓ N : ℕ} (hℓm : ℓ < m)
    (hN_lb : (m : ℝ) * (Real.sqrt (2 * (m : ℝ)) + 1) ≤ (N : ℝ))
    (hN_ub : (N : ℝ) ≤ 2 * (m : ℝ) * (ℓ : ℝ) - (m : ℝ) * (Real.sqrt (2 * (m : ℝ)) + 1)) :
    N ∈ (Finset.Icc (m - ℓ) (m + ℓ)).subsetSum :=
  Finset.mem_subsetSum_iff.mpr (exists_subset_Icc_sum_eq_of_mem_range hℓm hN_lb hN_ub)

/-! ### Constructive `RangeSubsetSum` algorithm -/

/-- Tail-recursive `while`-loop helper of `rangeSubsetSum`, adjoining symmetric pairs
`{m - w, m + w}` for `fuel` consecutive offsets starting at `w`. -/
def rangeSubsetSumWhile : ℕ → ℕ → ℕ → Finset ℕ → Finset ℕ
  | _, 0, _, Sneg => Sneg
  | m, fuel + 1, w, Sneg =>
    rangeSubsetSumWhile m fuel (w + 1) (Sneg ∪ {m - w, m + w})

@[simp]
theorem rangeSubsetSumWhile_zero (m w : ℕ) (Sneg : Finset ℕ) :
    rangeSubsetSumWhile m 0 w Sneg = Sneg :=
  rfl

theorem rangeSubsetSumWhile_succ (m fuel w : ℕ) (Sneg : Finset ℕ) :
    rangeSubsetSumWhile m (fuel + 1) w Sneg =
      rangeSubsetSumWhile m fuel (w + 1) (Sneg ∪ {m - w, m + w}) :=
  rfl

/-- Closed-form description of `rangeSubsetSumWhile` as the union of the initial set `Sneg` with
the symmetric pairs `{m - w, m + w}` over `w ∈ Finset.Ico w₀ (w₀ + fuel)`. -/
theorem rangeSubsetSumWhile_eq_biUnion (m fuel w₀ : ℕ) (Sneg : Finset ℕ) :
    rangeSubsetSumWhile m fuel w₀ Sneg =
      Sneg ∪ (Finset.Ico w₀ (w₀ + fuel)).biUnion (fun w ↦ {m - w, m + w}) := by
  induction fuel generalizing w₀ Sneg with
  | zero =>
    simp
  | succ fuel ih =>
    rw [rangeSubsetSumWhile_succ, ih]
    ext x
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_Ico, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ((hx | rfl | rfl) | ⟨w, ⟨hw1, hw2⟩, hx⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨w₀, ⟨by omega, by omega⟩, Or.inl rfl⟩
      · exact Or.inr ⟨w₀, ⟨by omega, by omega⟩, Or.inr rfl⟩
      · exact Or.inr ⟨w, ⟨by omega, by omega⟩, hx⟩
    · rintro (hx | ⟨w, ⟨hw1, hw2⟩, hx⟩)
      · exact Or.inl (Or.inl hx)
      · by_cases hw0 : w = w₀
        · subst hw0
          exact Or.inl (Or.inr hx)
        · exact Or.inr ⟨w, ⟨by omega, by omega⟩, hx⟩

/-- Constructive centered-interval subset-sum algorithm: decomposes `N = m * k + r`, represents `r`
via `basicSubsetSum ⌈√(2 * m)⌉₊ r` shifted by `m`, and completes the remaining `k - #Spos`
multiples of `m` using `{m}` (when odd) together with symmetric pairs `{m - w, m + w}` starting at
`w = ⌈√(2 * m)⌉₊ + 1`. -/
noncomputable def rangeSubsetSum : ℕ → ℕ → ℕ → Finset ℕ
  | m, _, N =>
    let k := N / m
    let r := N % m
    let s₀ := Nat.ceil (Real.sqrt (2 * (m : ℝ)))
    let Spos := basicSubsetSum s₀ r
    let d := k - #Spos
    let SnegInit : Finset ℕ := if Odd d then {m} else ∅
    let Sneg := rangeSubsetSumWhile m (d / 2) (s₀ + 1) SnegInit
    Spos.image (fun x ↦ m + x) ∪ Sneg

/-- Explicit unfolding equation for `rangeSubsetSum m L N`. -/
theorem rangeSubsetSum_def (m L N : ℕ) :
    rangeSubsetSum m L N =
      let k := N / m
      let r := N % m
      let s₀ := Nat.ceil (Real.sqrt (2 * (m : ℝ)))
      let Spos := basicSubsetSum s₀ r
      let d := k - #Spos
      let SnegInit : Finset ℕ := if Odd d then {m} else ∅
      let Sneg := rangeSubsetSumWhile m (d / 2) (s₀ + 1) SnegInit
      Spos.image (fun x ↦ m + x) ∪ Sneg :=
  rfl

private lemma ceil_sqrt_two_mul_le_div {m N : ℕ} (hm2 : 2 ≤ m)
    (hN_lb : 2 * (m : ℝ) * Real.sqrt (m : ℝ) < (N : ℝ)) :
    Nat.ceil (Real.sqrt (2 * (m : ℝ))) ≤ N / m := by
  rcases eq_or_lt_of_le hm2 with rfl | hm3
  · have hsqrt4 : Real.sqrt (2 * ((2 : ℕ) : ℝ)) = 2 := by
      have h4 : (2 : ℝ) * ((2 : ℕ) : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      rw [h4, Real.sqrt_sq (by positivity)]
    rw [hsqrt4, Nat.ceil_ofNat]
    have hsq : (32 : ℝ) < (N : ℝ) ^ 2 := by
      have h2pos : 0 ≤ 2 * ((2 : ℕ) : ℝ) * Real.sqrt ((2 : ℕ) : ℝ) := by positivity
      have hpow : (2 * ((2 : ℕ) : ℝ) * Real.sqrt ((2 : ℕ) : ℝ)) ^ 2 < (N : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hN_lb h2pos two_ne_zero
      have h2 : ((2 : ℕ) : ℝ) = 2 := by norm_num
      rw [h2] at hpow
      have hsq_lhs : (2 * (2 : ℝ) * Real.sqrt 2) ^ 2 = 32 := by
        calc
          (2 * (2 : ℝ) * Real.sqrt 2) ^ 2 = 16 * (Real.sqrt 2) ^ 2 := by ring
          _ = 16 * 2 := by rw [Real.sq_sqrt (by positivity)]
          _ = 32 := by norm_num
      rwa [hsq_lhs] at hpow
    have hsq_nat : 32 < N ^ 2 := by exact_mod_cast hsq
    have hN6 : 6 ≤ N := by
      by_contra hlt
      have hle5 : N ≤ 5 := by omega
      have : N ^ 2 ≤ 25 := by nlinarith
      omega
    omega
  · rw [Nat.ceil_le]
    have hm : 0 < m := by omega
    have hm_real : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
    have hm3_real : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm3
    have h12sqrt2 : 12 * Real.sqrt 2 < 17 := by
      have hsq : (12 * Real.sqrt 2) ^ 2 < (17 : ℝ) ^ 2 := by
        calc
          (12 * Real.sqrt 2) ^ 2 = 144 * (Real.sqrt 2) ^ 2 := by ring
          _ = 144 * 2 := by rw [Real.sq_sqrt (by positivity)]
          _ < (17 : ℝ) ^ 2 := by norm_num
      have hnn : 0 ≤ 12 * Real.sqrt 2 := by positivity
      nlinarith
    have hsqrt2_lt2 : Real.sqrt 2 < 2 := by linarith
    have hgap_sq : 1 < ((2 - Real.sqrt 2) * Real.sqrt (m : ℝ)) ^ 2 := by
      have hsub_sq_pos : 0 < (2 - Real.sqrt 2) ^ 2 := sq_pos_of_pos (by linarith)
      have hprod_sq :
          ((2 - Real.sqrt 2) * Real.sqrt (m : ℝ)) ^ 2 = (2 - Real.sqrt 2) ^ 2 * (m : ℝ) := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
      have h3_sq : 1 < (2 - Real.sqrt 2) ^ 2 * 3 := by
        have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by positivity)
        nlinarith
      nlinarith
    have hgap_nn : 0 ≤ (2 - Real.sqrt 2) * Real.sqrt (m : ℝ) :=
      mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    have hgap : 1 < (2 - Real.sqrt 2) * Real.sqrt (m : ℝ) := by nlinarith
    have hsqrt_2m : Real.sqrt (2 * (m : ℝ)) = Real.sqrt 2 * Real.sqrt (m : ℝ) :=
      Real.sqrt_mul (by positivity) (m : ℝ)
    have hsqrt_ineq : Real.sqrt (2 * (m : ℝ)) + 1 < 2 * Real.sqrt (m : ℝ) := by
      rw [hsqrt_2m]
      linarith
    set k := N / m
    set r := N % m
    have hdiv : (m : ℝ) * (k : ℝ) + (r : ℝ) = (N : ℝ) := by
      exact_mod_cast Nat.div_add_mod N m
    have hr : (r : ℝ) < (m : ℝ) := by exact_mod_cast Nat.mod_lt N hm
    have hlt_k : Real.sqrt (2 * (m : ℝ)) < (k : ℝ) := by nlinarith
    exact hlt_k.le

private lemma rangeSubsetSum_spec_aux {m L N : ℕ} (hL : 0 < L) (hLm : L < m)
    (hN_lb : 2 * (m : ℝ) * Real.sqrt (m : ℝ) < (N : ℝ))
    (hN_ub : (N : ℝ) < 2 * (m : ℝ) * ((L : ℝ) - Real.sqrt (2 * (m : ℝ)))) :
    rangeSubsetSum m L N ⊆ Finset.Icc (m - L) (m + L) ∧
      #(rangeSubsetSum m L N) = N / m ∧
      ∑ x ∈ rangeSubsetSum m L N, x = N := by
  have hm2 : 2 ≤ m := by omega
  have hm : 0 < m := by omega
  have hm_real : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
  set k := N / m
  set r := N % m
  set s₀ := Nat.ceil (Real.sqrt (2 * (m : ℝ)))
  set Spos := basicSubsetSum s₀ r
  set d := k - #Spos
  set SnegInit : Finset ℕ := if Odd d then {m} else ∅
  set W := Finset.Ico (s₀ + 1) (s₀ + 1 + d / 2)
  set P := W.biUnion (fun w ↦ ({m - w, m + w} : Finset ℕ))
  set Sneg := rangeSubsetSumWhile m (d / 2) (s₀ + 1) SnegInit
  have hSneg_eq : Sneg = SnegInit ∪ P :=
    rangeSubsetSumWhile_eq_biUnion m (d / 2) (s₀ + 1) SnegInit
  have hr_lt_m : r < m := Nat.mod_lt N hm
  have hr_tri : r ≤ s₀ * (s₀ + 1) / 2 := by
    have hle_ceil : Real.sqrt (2 * (m : ℝ)) ≤ (s₀ : ℝ) := Nat.le_ceil _
    have h2m_real : 2 * (m : ℝ) ≤ ((s₀ * s₀ : ℕ) : ℝ) := by
      have hsq : (Real.sqrt (2 * (m : ℝ))) ^ 2 ≤ (s₀ : ℝ) ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hle_ceil 2
      rw [Real.sq_sqrt (by positivity)] at hsq
      rwa [Nat.cast_mul, ← sq]
    have h2m_nat : 2 * m ≤ s₀ * s₀ := by exact_mod_cast h2m_real
    have hs0_mul : s₀ * s₀ ≤ s₀ * (s₀ + 1) := Nat.mul_le_mul_left s₀ (Nat.le_succ s₀)
    have hm_tri : m ≤ s₀ * (s₀ + 1) / 2 := by omega
    exact hr_lt_m.le.trans hm_tri
  have hSpos_sub : Spos ⊆ Finset.Icc 1 s₀ := basicSubsetSum_subset_Icc_one s₀ r
  have hSpos_card : #Spos ≤ s₀ := card_basicSubsetSum_le s₀ r
  have hSpos_sum : ∑ x ∈ Spos, x = r := sum_basicSubsetSum hr_tri
  have hs0_le_k : s₀ ≤ k := ceil_sqrt_two_mul_le_div hm2 hN_lb
  have hd_add : #Spos + d = k := by omega
  have hs0_d_le_L : s₀ + d / 2 ≤ L := by
    have hs0_lt : (s₀ : ℝ) < Real.sqrt (2 * (m : ℝ)) + 1 :=
      Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
    have hdiv_real : (m : ℝ) * (k : ℝ) + (r : ℝ) = (N : ℝ) := by
      exact_mod_cast Nat.div_add_mod N m
    have hr_nn : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
    have hk_ub_real : (k : ℝ) + 2 * (s₀ : ℝ) < 2 * (L : ℝ) + 2 := by nlinarith
    have hk_ub_nat : k + 2 * s₀ < 2 * L + 2 := by exact_mod_cast hk_ub_real
    omega
  have hs0_le_L : s₀ ≤ L := by omega
  have hW_boundsL : ∀ w ∈ W, 0 < w ∧ w ≤ L := by
    intro w hw
    have hw' := Finset.mem_Ico.mp hw
    omega
  have hW_boundsM : ∀ w ∈ W, 0 < w ∧ w ≤ m := fun w hw =>
    ⟨(hW_boundsL w hw).1, (hW_boundsL w hw).2.trans hLm.le⟩
  have hW_card : #W = d / 2 := by
    simp [W]
  have hP_card : #P = 2 * (d / 2) := by
    rw [card_biUnion_symmPair hW_boundsM, hW_card]
  have hP_sum : ∑ x ∈ P, x = m * (2 * (d / 2)) := by
    rw [sum_biUnion_symmPair hW_boundsM, hW_card]
  have hm_notMem_P : m ∉ P := notMem_biUnion_symmPair_self hW_boundsM
  have hDisj_init_P : Disjoint SnegInit P := by
    dsimp only [SnegInit]
    split_ifs
    · exact Finset.disjoint_singleton_left.mpr hm_notMem_P
    · simp
  have hSneg_card : #Sneg = d := by
    rw [hSneg_eq, Finset.card_union_of_disjoint hDisj_init_P, hP_card]
    dsimp only [SnegInit]
    split_ifs with hodd
    · have hmod : d % 2 = 1 := Nat.odd_iff.mp hodd
      simp only [Finset.card_singleton]
      omega
    · have hmod : d % 2 = 0 := Nat.not_odd_iff.mp hodd
      simp only [Finset.card_empty]
      omega
  have hSneg_sum : ∑ x ∈ Sneg, x = m * d := by
    rw [hSneg_eq, Finset.sum_union hDisj_init_P, hP_sum]
    dsimp only [SnegInit]
    split_ifs with hodd
    · have hmod : d % 2 = 1 := Nat.odd_iff.mp hodd
      have hd_eq : 1 + 2 * (d / 2) = d := by omega
      simp only [Finset.sum_singleton]
      calc
        m + m * (2 * (d / 2)) = m * (1 + 2 * (d / 2)) := by ring
        _ = m * d := by rw [hd_eq]
    · have hmod : d % 2 = 0 := Nat.not_odd_iff.mp hodd
      have hd_eq : 2 * (d / 2) = d := by omega
      simp only [Finset.sum_empty, zero_add]
      rw [hd_eq]
  have hinj : Function.Injective (fun x : ℕ ↦ m + x) := add_right_injective m
  have hDisj_pos_neg : Disjoint (Spos.image (fun x ↦ m + x)) Sneg := by
    rw [hSneg_eq, Finset.disjoint_left]
    intro y hy_pos hy_neg
    rcases Finset.mem_image.mp hy_pos with ⟨x, hxSpos, rfl⟩
    have hx_bounds := Finset.mem_Icc.mp (hSpos_sub hxSpos)
    rcases Finset.mem_union.mp hy_neg with hy_init | hy_P
    · dsimp only [SnegInit] at hy_init
      split_ifs at hy_init
      · rw [Finset.mem_singleton] at hy_init
        omega
      · simp at hy_init
    · simp only [P, Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton] at hy_P
      rcases hy_P with ⟨w, hwW, hEq⟩
      have hw_bounds := Finset.mem_Ico.mp hwW
      obtain ⟨_, hw_le_m⟩ := hW_boundsM w hwW
      omega
  have hPos_sub : Spos.image (fun x ↦ m + x) ⊆ Finset.Icc (m - L) (m + L) := by
    intro y hy
    rcases Finset.mem_image.mp hy with ⟨x, hxSpos, rfl⟩
    have hx_bounds := Finset.mem_Icc.mp (hSpos_sub hxSpos)
    rw [Finset.mem_Icc]
    omega
  have hInit_sub : SnegInit ⊆ Finset.Icc (m - L) (m + L) := by
    dsimp only [SnegInit]
    split_ifs
    · rw [Finset.singleton_subset_iff, Finset.mem_Icc]
      omega
    · exact Finset.empty_subset _
  have hP_sub : P ⊆ Finset.Icc (m - L) (m + L) :=
    biUnion_symmPair_subset_Icc hLm hW_boundsL
  have hSub : rangeSubsetSum m L N ⊆ Finset.Icc (m - L) (m + L) := by
    change Spos.image (fun x ↦ m + x) ∪ Sneg ⊆ Finset.Icc (m - L) (m + L)
    rw [hSneg_eq]
    exact Finset.union_subset hPos_sub (Finset.union_subset hInit_sub hP_sub)
  have hCard : #(rangeSubsetSum m L N) = k := by
    rw [rangeSubsetSum_def, Finset.card_union_of_disjoint hDisj_pos_neg,
      Finset.card_image_of_injective Spos hinj, hSneg_card, hd_add]
  have hSum : ∑ x ∈ rangeSubsetSum m L N, x = N := by
    rw [rangeSubsetSum_def, Finset.sum_union hDisj_pos_neg,
      Finset.sum_image (fun _ _ _ _ h => hinj h), Finset.sum_add_distrib, Finset.sum_const,
      smul_eq_mul, hSpos_sum, hSneg_sum]
    calc
      #Spos * m + r + m * d = m * (#Spos + d) + r := by ring
      _ = m * k + r := by rw [hd_add]
      _ = N := Nat.div_add_mod N m
  exact ⟨hSub, hCard, hSum⟩

/-- Under the preconditions `0 < L < m` and `2 * m * √m < N < 2 * m * (L - √(2 * m))`, every
element returned by `rangeSubsetSum m L N` lies in `Finset.Icc (m - L) (m + L)`. -/
theorem rangeSubsetSum_subset_Icc {m L N : ℕ} (hL : 0 < L) (hLm : L < m)
    (hN_lb : 2 * (m : ℝ) * Real.sqrt (m : ℝ) < (N : ℝ))
    (hN_ub : (N : ℝ) < 2 * (m : ℝ) * ((L : ℝ) - Real.sqrt (2 * (m : ℝ)))) :
    rangeSubsetSum m L N ⊆ Finset.Icc (m - L) (m + L) :=
  (rangeSubsetSum_spec_aux hL hLm hN_lb hN_ub).1

/-- Under the preconditions `0 < L < m` and `2 * m * √m < N < 2 * m * (L - √(2 * m))`, every
element returned by `rangeSubsetSum m L N` is strictly positive. -/
theorem pos_of_mem_rangeSubsetSum {m L N x : ℕ} (hL : 0 < L) (hLm : L < m)
    (hN_lb : 2 * (m : ℝ) * Real.sqrt (m : ℝ) < (N : ℝ))
    (hN_ub : (N : ℝ) < 2 * (m : ℝ) * ((L : ℝ) - Real.sqrt (2 * (m : ℝ))))
    (hx : x ∈ rangeSubsetSum m L N) :
    0 < x := by
  have hx' := Finset.mem_Icc.mp (rangeSubsetSum_subset_Icc hL hLm hN_lb hN_ub hx)
  omega

/-- Under the preconditions `0 < L < m` and `2 * m * √m < N < 2 * m * (L - √(2 * m))`, the
elements returned by `rangeSubsetSum m L N` sum to `N`. -/
theorem sum_rangeSubsetSum {m L N : ℕ} (hL : 0 < L) (hLm : L < m)
    (hN_lb : 2 * (m : ℝ) * Real.sqrt (m : ℝ) < (N : ℝ))
    (hN_ub : (N : ℝ) < 2 * (m : ℝ) * ((L : ℝ) - Real.sqrt (2 * (m : ℝ)))) :
    ∑ x ∈ rangeSubsetSum m L N, x = N :=
  (rangeSubsetSum_spec_aux hL hLm hN_lb hN_ub).2.2

/-- Under the preconditions `0 < L < m` and `2 * m * √m < N < 2 * m * (L - √(2 * m))`,
`rangeSubsetSum m L N` has cardinality `N / m`. -/
theorem card_rangeSubsetSum {m L N : ℕ} (hL : 0 < L) (hLm : L < m)
    (hN_lb : 2 * (m : ℝ) * Real.sqrt (m : ℝ) < (N : ℝ))
    (hN_ub : (N : ℝ) < 2 * (m : ℝ) * ((L : ℝ) - Real.sqrt (2 * (m : ℝ)))) :
    #(rangeSubsetSum m L N) = N / m :=
  (rangeSubsetSum_spec_aux hL hLm hN_lb hN_ub).2.1

/-- Under the preconditions `0 < L < m` and `2 * m * √m < N < 2 * m * (L - √(2 * m))`,
`rangeSubsetSum m L N` is nonempty. -/
theorem rangeSubsetSum_nonempty {m L N : ℕ} (hL : 0 < L) (hLm : L < m)
    (hN_lb : 2 * (m : ℝ) * Real.sqrt (m : ℝ) < (N : ℝ))
    (hN_ub : (N : ℝ) < 2 * (m : ℝ) * ((L : ℝ) - Real.sqrt (2 * (m : ℝ)))) :
    (rangeSubsetSum m L N).Nonempty := by
  rw [Finset.nonempty_iff_ne_empty]
  intro hemp
  have hcard := card_rangeSubsetSum hL hLm hN_lb hN_ub
  rw [hemp, Finset.card_empty] at hcard
  have hm2 : 2 ≤ m := by omega
  have hceil := ceil_sqrt_two_mul_le_div hm2 hN_lb
  have hpos : 0 < Nat.ceil (Real.sqrt (2 * (m : ℝ))) :=
    Nat.ceil_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  omega

private lemma rangeSubsetSum_example_spec :
    rangeSubsetSum 10 9 65 ⊆ Finset.Icc 1 19 ∧
      #(rangeSubsetSum 10 9 65) = 6 ∧
      ∑ x ∈ rangeSubsetSum 10 9 65, x = 65 := by
  have h10 : ((10 : ℕ) : ℝ) = 10 := by norm_num
  have h9 : ((9 : ℕ) : ℝ) = 9 := by norm_num
  have h65 : ((65 : ℕ) : ℝ) = 65 := by norm_num
  have hlb : 2 * ((10 : ℕ) : ℝ) * Real.sqrt (10 : ℕ) < (65 : ℕ) := by
    rw [h10, h65]
    have hsq : (2 * (10 : ℝ) * Real.sqrt 10) ^ 2 < (65 : ℝ) ^ 2 := by
      calc
        (2 * (10 : ℝ) * Real.sqrt 10) ^ 2 = 400 * (Real.sqrt 10) ^ 2 := by ring
        _ = 400 * 10 := by rw [Real.sq_sqrt (by positivity)]
        _ < (65 : ℝ) ^ 2 := by norm_num
    nlinarith [Real.sqrt_nonneg (10 : ℝ)]
  have hub : ((65 : ℕ) : ℝ) < 2 * (10 : ℕ) * ((9 : ℕ) - Real.sqrt (2 * (10 : ℕ))) := by
    rw [h10, h9, h65]
    have h20_eq : (2 : ℝ) * 10 = 20 := by norm_num
    rw [h20_eq]
    have h20 : 20 * Real.sqrt 20 < 115 := by
      have hsq : (20 * Real.sqrt 20) ^ 2 < (115 : ℝ) ^ 2 := by
        calc
          (20 * Real.sqrt 20) ^ 2 = 400 * (Real.sqrt 20) ^ 2 := by ring
          _ = 400 * 20 := by rw [Real.sq_sqrt (by positivity)]
          _ < (115 : ℝ) ^ 2 := by norm_num
      nlinarith [Real.sqrt_nonneg (20 : ℝ)]
    linarith
  exact ⟨rangeSubsetSum_subset_Icc (by decide) (by decide) hlb hub,
    card_rangeSubsetSum (by decide) (by decide) hlb hub,
    sum_rangeSubsetSum (by decide) (by decide) hlb hub⟩

end Papers.arxiv_2609_01998
end
