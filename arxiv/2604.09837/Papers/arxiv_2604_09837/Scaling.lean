module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Itay Hen, "Planted-solution SAT and Ising
   benchmarks from integer factorization", arXiv:2604.09837, https://arxiv.org/abs/2604.09837.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Nat.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Instance-Size Scaling for Multiplication-Circuit Factorization Benchmarks

This module formalizes Section 3 (`sec:scaling`) and the pre-reduction scaling formulas of
Section 5.3 (`subsec:ising_scaling`) of Itay Hen, *"Planted-solution SAT and Ising benchmarks from
integer factorization"* (`arXiv:2604.09837`).

## Main definitions

- `Papers.arxiv_2604_09837.partialProductCount`: the partial-product count `pp_k` in column `k`
  for factors of bit-lengths `n_p` and `n_q` (Eq. (3), `eq:pp_k`).
- `Papers.arxiv_2604_09837.columnPop`: the column-entry recurrence `m_k` (Eq. (7),
  `eq:recurrence`).
- `Papers.arxiv_2604_09837.columnContractions`: the number of pairwise half-adder contractions
  `max(m_k - 1, 0)` performed in column `k`.
- `Papers.arxiv_2604_09837.totalContractions`: the total number of contractions `C(n_p, n_q)`
  across all active columns.
- Pre-reduction size functions matching Table I, Eq. (15), Eq. (25), and Eq. (26):
  `preRedBoolVars`, `preRedAndClauses`, `preRedXorClauses`, `preRedPinConstraints`,
  `preRedTotalConstraints`, `preRedRawCnfClauses`, `preRedIsingSpins`, `preRedRawIsingCouplings`.

## Main results

- `partialProductCount_eq_card`: `pp_k` equals the number of pairs `(i, j)` with `i + j = k`.
- `columnPop_asc`, `columnPop_desc`, `columnPop_peak`, `columnPop_le_peak`, `columnPop_tail`,
  `columnPop_pos_iff`: exact three-phase solution and peak/support formulas (Eqs. (8)–(11)).
- `contractions_phase1`, `contractions_phase2`, `contractions_phase3`, `totalContractions_symm`:
  phase contraction sums and `C(d) = d^2 (d - 1)^2 / 2` (Eqs. (12)–(14)).
- `columnPop_pos_iff_general` and `totalContractions_general`: general asymmetric formulas for
  arbitrary `n_p, n_q ≥ 1`, giving `n_p * n_q` active columns and
  `C(n_p, n_q) = n_p * n_q * (n_p - 1) * (n_q - 1) / 2`.
- Exact Table I identities and asymptotic leading-order equivalences (`~[Filter.atTop]`).
-/

public section

namespace Papers.arxiv_2604_09837

open Filter Asymptotics

/-! ### Partial-product counts per column (`eq:pp_k`) -/

/-- Number of partial products `a_{ij} = p_i ∧ q_j` placed in column `k = i + j` of the binary
multiplication table for factors of bit-lengths `n_p` and `n_q` (Eq. (3), `eq:pp_k`). -/
def partialProductCount (n_p n_q k : ℕ) : ℕ :=
  min (min (k + 1) n_p) (min n_q (n_p + n_q - 1 - k))

/-- `partialProductCount n_p n_q k` equals the cardinality of the antidiagonal
`{(i, j) : Fin n_p × Fin n_q | i + j = k}`. -/
theorem partialProductCount_eq_card (n_p n_q k : ℕ) :
    partialProductCount n_p n_q k =
      ((Finset.univ : Finset (Fin n_p × Fin n_q)).filter
        (fun ij ↦ ij.1.val + ij.2.val = k)).card := by
  have hbij :
      ((Finset.univ : Finset (Fin n_p × Fin n_q)).filter
          (fun ij ↦ ij.1.val + ij.2.val = k)).card =
        ((Finset.Ico (k + 1 - n_q) (min n_p (k + 1))).card) := by
    refine Finset.card_bij (fun ij _ ↦ ij.1.val) ?_ ?_ ?_
    · intro ij hij
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
      simp only [Finset.mem_Ico, lt_min_iff]
      have hi := ij.1.isLt
      have hj := ij.2.isLt
      omega
    · intro ij₁ hij₁ ij₂ hij₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij₁ hij₂
      ext
      · exact heq
      · omega
    · intro i hi
      simp only [Finset.mem_Ico, lt_min_iff] at hi
      refine ⟨(⟨i, hi.2.1⟩, ⟨k - i, by omega⟩), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  rw [hbij, Nat.card_Ico, partialProductCount]
  omega

/-- Beyond column `n_p + n_q - 2`, there are no partial products. -/
@[simp] theorem partialProductCount_eq_zero_of_ge {n_p n_q k : ℕ} (hk : n_p + n_q - 1 ≤ k) :
    partialProductCount n_p n_q k = 0 := by
  unfold partialProductCount
  omega

/-- Every column `k < n_p + n_q - 1` receives at least one partial product when `1 ≤ n_p, n_q`. -/
theorem partialProductCount_pos_iff {n_p n_q k : ℕ} (hp : 1 ≤ n_p) (hq : 1 ≤ n_q) :
    0 < partialProductCount n_p n_q k ↔ k < n_p + n_q - 1 := by
  unfold partialProductCount
  omega

/-- Ascending-phase partial-product count in the symmetric case: `pp_k = k + 1` for `k < d`. -/
theorem partialProductCount_symm_asc {d k : ℕ} (hk : k < d) :
    partialProductCount d d k = k + 1 := by
  unfold partialProductCount
  omega

/-- Descending-phase partial-product count in the symmetric case: `pp_k = 2d - 1 - k` for
`d ≤ k`. -/
theorem partialProductCount_symm_desc {d k : ℕ} (hd : d ≤ k) :
    partialProductCount d d k = 2 * d - 1 - k := by
  unfold partialProductCount
  omega

/-- The sum of partial-product counts over all columns is `n_p * n_q`. -/
theorem sum_partialProductCount (n_p n_q M : ℕ) (hM : n_p + n_q - 1 ≤ M) :
    ∑ k ∈ Finset.range M, partialProductCount n_p n_q k = n_p * n_q := by
  have hcard :
      ∑ k ∈ Finset.range M,
          ((Finset.univ : Finset (Fin n_p × Fin n_q)).filter
            (fun ij ↦ ij.1.val + ij.2.val = k)).card =
        (Finset.univ : Finset (Fin n_p × Fin n_q)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext ij
      simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨fun _ ↦ trivial, fun _ ↦ ⟨ij.1.val + ij.2.val, by omega, rfl⟩⟩
    · intro k₁ _ k₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro ij h₁ h₂
      simp only [Finset.mem_filter] at h₁ h₂
      exact hne (h₁.2.symm.trans h₂.2)
  simp_rw [partialProductCount_eq_card]
  rw [hcard, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

/-- Weighted sum of partial-product column indices:
`2 * ∑ k * pp_k = n_p * n_q * (n_p + n_q - 2)` for `1 ≤ n_p` and `1 ≤ n_q`. -/
theorem two_mul_sum_mul_partialProductCount {n_p n_q M : ℕ}
    (hp : 1 ≤ n_p) (hq : 1 ≤ n_q) (hM : n_p + n_q - 1 ≤ M) :
    2 * ∑ k ∈ Finset.range M, k * partialProductCount n_p n_q k =
      n_p * n_q * (n_p + n_q - 2) := by
  have hsum :
      ∑ k ∈ Finset.range M, k * partialProductCount n_p n_q k =
        ∑ ij : Fin n_p × Fin n_q, (ij.1.val + ij.2.val) := by
    have hpart :
        ∑ ij : Fin n_p × Fin n_q, (ij.1.val + ij.2.val) =
          ∑ k ∈ Finset.range M,
            ∑ ij ∈ (Finset.univ : Finset (Fin n_p × Fin n_q)).filter
              (fun ij ↦ ij.1.val + ij.2.val = k), (ij.1.val + ij.2.val) := by
      rw [← Finset.sum_biUnion]
      · congr 1
        ext ij
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ⟨fun _ ↦ ⟨ij.1.val + ij.2.val, by omega, rfl⟩, fun _ ↦ trivial⟩
      · intro k₁ _ k₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro ij h₁ h₂
        simp only [Finset.mem_filter] at h₁ h₂
        exact hne (h₁.2.symm.trans h₂.2)
    rw [hpart]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [partialProductCount_eq_card]
    have hconst :
        ∑ ij ∈ (Finset.univ : Finset (Fin n_p × Fin n_q)).filter
            (fun ij ↦ ij.1.val + ij.2.val = k), (ij.1.val + ij.2.val) =
          ∑ _ij ∈ (Finset.univ : Finset (Fin n_p × Fin n_q)).filter
            (fun ij ↦ ij.1.val + ij.2.val = k), k :=
      Finset.sum_congr rfl fun ij hij ↦ (Finset.mem_filter.mp hij).2
    rw [hconst, Finset.sum_const, smul_eq_mul, mul_comm]
  rw [hsum]
  have hsplit :
      ∑ ij : Fin n_p × Fin n_q, (ij.1.val + ij.2.val) =
        n_q * (∑ i ∈ Finset.range n_p, i) + n_p * (∑ j ∈ Finset.range n_q, j) := by
    rw [Fintype.sum_prod_type]
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      smul_eq_mul, Fin.sum_univ_eq_sum_range]
    rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ k) n_q, ← Finset.mul_sum]
  rw [hsplit]
  have htri₁ : 2 * ∑ i ∈ Finset.range n_p, i = n_p * (n_p - 1) := by
    rw [mul_comm, Finset.sum_range_id_mul_two]
  have htri₂ : 2 * ∑ j ∈ Finset.range n_q, j = n_q * (n_q - 1) := by
    rw [mul_comm, Finset.sum_range_id_mul_two]
  have hcalc :
      2 * (n_q * ∑ i ∈ Finset.range n_p, i + n_p * ∑ j ∈ Finset.range n_q, j) =
        n_q * (2 * ∑ i ∈ Finset.range n_p, i) + n_p * (2 * ∑ j ∈ Finset.range n_q, j) := by
    ring
  rw [hcalc, htri₁, htri₂]
  zify [hp, hq, show 2 ≤ n_p + n_q by omega]
  ring

/-! ### Column-entry recurrence and contraction counts (`eq:recurrence`) -/

/-- Total number of entries `m_k` (partial products plus incoming carries) in column `k` when it is
processed, obeying `m_0 = pp_0` and `m_{k+1} = pp_{k+1} + max(m_k - 1, 0)` (Eq. (7),
`eq:recurrence`). -/
def columnPop (n_p n_q : ℕ) : ℕ → ℕ
  | 0 => partialProductCount n_p n_q 0
  | k + 1 => partialProductCount n_p n_q (k + 1) + (columnPop n_p n_q k - 1)

/-- Number of pairwise half-adder contractions `max(m_k - 1, 0)` in column `k`. -/
def columnContractions (n_p n_q k : ℕ) : ℕ :=
  columnPop n_p n_q k - 1

/-- Total number of half-adder contractions across all `n_p * n_q` active columns. -/
def totalContractions (n_p n_q : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n_p * n_q), columnContractions n_p n_q k

/-- Base value of `columnPop` at column `0`. -/
theorem columnPop_zero_eq (n_p n_q : ℕ) :
    columnPop n_p n_q 0 = partialProductCount n_p n_q 0 := by
  unfold columnPop
  rfl

/-- Number of contractions in column `k` equals `m_k - 1` (truncated at `0`). -/
theorem columnContractions_eq_sub_one (n_p n_q k : ℕ) :
    columnContractions n_p n_q k = columnPop n_p n_q k - 1 := by
  unfold columnContractions
  rfl

/-- Total contractions equals the finite sum over all `n_p * n_q` active columns. -/
theorem totalContractions_eq_sum (n_p n_q : ℕ) :
    totalContractions n_p n_q = ∑ k ∈ Finset.range (n_p * n_q), columnContractions n_p n_q k := by
  unfold totalContractions
  rfl

/-- Base case of the recurrence: `m_0 = 1` whenever `1 ≤ n_p` and `1 ≤ n_q`. -/
theorem columnPop_zero {n_p n_q : ℕ} (hp : 1 ≤ n_p) (hq : 1 ≤ n_q) :
    columnPop n_p n_q 0 = 1 := by
  simp only [columnPop, partialProductCount]
  omega

/-- Recurrence equation `m_{k+1} = pp_{k+1} + columnContractions n_p n_q k`. -/
theorem columnPop_succ (n_p n_q k : ℕ) :
    columnPop n_p n_q (k + 1) =
      partialProductCount n_p n_q (k + 1) + columnContractions n_p n_q k := by
  unfold columnPop columnContractions
  rfl

/-! ### General asymmetric active-column support and total contractions -/

/-- Entry-conservation identity: for every `M`, the sum of active indicators `min(m_k, 1)` plus
the outgoing carries from column `M - 1` equals the total partial products in columns `0..M-1`. -/
theorem sum_min_one_columnPop_add_last (n_p n_q : ℕ) :
    ∀ M : ℕ,
      (∑ k ∈ Finset.range M, min (columnPop n_p n_q k) 1) +
        (if M = 0 then 0 else columnContractions n_p n_q (M - 1)) =
      ∑ k ∈ Finset.range M, partialProductCount n_p n_q k
  | 0 => by simp
  | M + 1 => by
    have ih := sum_min_one_columnPop_add_last n_p n_q M
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    cases M with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, one_ne_zero, ↓reduceIte,
        Nat.sub_self]
      have h0 : columnPop n_p n_q 0 = partialProductCount n_p n_q 0 := rfl
      have hc0 : columnContractions n_p n_q 0 = columnPop n_p n_q 0 - 1 := rfl
      omega
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
        Nat.add_sub_cancel] at ih ⊢
      have hstep :
          min (columnPop n_p n_q (m + 1)) 1 + columnContractions n_p n_q (m + 1) =
            columnPop n_p n_q (m + 1) := by
        unfold columnContractions
        omega
      have hrec := columnPop_succ n_p n_q m
      omega

/-- Once column `k ≥ n_p + n_q - 1` reaches `m_k = 0`, all higher columns also have `m_j = 0`. -/
theorem columnPop_eq_zero_of_zero_above {n_p n_q k : ℕ}
    (hk : n_p + n_q - 1 ≤ k) (hz : columnPop n_p n_q k = 0) :
    ∀ t : ℕ, columnPop n_p n_q (k + t) = 0
  | 0 => hz
  | t + 1 => by
    rw [← Nat.add_assoc, columnPop_succ, columnContractions,
      columnPop_eq_zero_of_zero_above hk hz t,
      partialProductCount_eq_zero_of_ge (by omega)]

/-- In the partial-product range `k < n_p + n_q - 1`, `columnPop n_p n_q k ≥ 1`. -/
theorem columnPop_pos_of_lt_sum {n_p n_q k : ℕ} (hp : 1 ≤ n_p) (hq : 1 ≤ n_q)
    (hk : k < n_p + n_q - 1) : 0 < columnPop n_p n_q k := by
  cases k with
  | zero =>
    rw [columnPop_zero hp hq]
    exact Nat.zero_lt_one
  | succ k' =>
    rw [columnPop_succ]
    have hpp : 0 < partialProductCount n_p n_q (k' + 1) :=
      (partialProductCount_pos_iff hp hq).mpr hk
    omega

/-- In the tail region `k + 1 ≥ n_p + n_q - 1`, the column population drops by `1` per column. -/
theorem columnPop_tail_step {n_p n_q k : ℕ} (hk : n_p + n_q - 1 ≤ k + 1) :
    columnPop n_p n_q (k + 1) = columnPop n_p n_q k - 1 := by
  rw [columnPop_succ, partialProductCount_eq_zero_of_ge hk, zero_add, columnContractions]

/-- Elementary bound: `n_p + n_q - 1 ≤ n_p * n_q` whenever `1 ≤ n_p` and `1 ≤ n_q`. -/
theorem sum_sub_one_le_mul {n_p n_q : ℕ} (hp : 1 ≤ n_p) (hq : 1 ≤ n_q) :
    n_p + n_q - 1 ≤ n_p * n_q := by
  have hmul : (0 : ℤ) ≤ ((n_p : ℤ) - 1) * ((n_q : ℤ) - 1) :=
    mul_nonneg (by omega) (by omega)
  zify [show 1 ≤ n_p + n_q by omega]
  nlinarith

/-- Exact active-column support for general bit-lengths `n_p, n_q ≥ 1`: column `k` has `m_k > 0`
if and only if `k < n_p * n_q`. Hence there are exactly `n_p * n_q` active columns and the last
active column is `k_max = n_p * n_q - 1`. -/
theorem columnPop_pos_iff_general {n_p n_q k : ℕ} (hp : 1 ≤ n_p) (hq : 1 ≤ n_q) :
    0 < columnPop n_p n_q k ↔ k < n_p * n_q := by
  have hle : n_p + n_q - 1 ≤ n_p * n_q := sum_sub_one_le_mul hp hq
  have htail : ∀ t : ℕ,
      columnPop n_p n_q (n_p + n_q - 2 + t) =
        columnPop n_p n_q (n_p + n_q - 2) - t := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      rw [← Nat.add_assoc, columnPop_tail_step (by omega), ih]
      omega
  have hcons := sum_min_one_columnPop_add_last n_p n_q (n_p + n_q - 1)
  have hMne : n_p + n_q - 1 ≠ 0 := by omega
  simp only [hMne, ↓reduceIte] at hcons
  rw [sum_partialProductCount n_p n_q (n_p + n_q - 1) le_rfl] at hcons
  have hmin :
      ∑ j ∈ Finset.range (n_p + n_q - 1), min (columnPop n_p n_q j) 1 = n_p + n_q - 1 := by
    have h1 :
        ∑ j ∈ Finset.range (n_p + n_q - 1), min (columnPop n_p n_q j) 1 =
          ∑ _j ∈ Finset.range (n_p + n_q - 1), 1 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjpos := columnPop_pos_of_lt_sum hp hq (Finset.mem_range.mp hj)
      omega
    rw [h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  rw [hmin] at hcons
  have hpeak_val : columnPop n_p n_q (n_p + n_q - 2) = n_p * n_q - (n_p + n_q - 2) := by
    have hpos_end := columnPop_pos_of_lt_sum hp hq (k := n_p + n_q - 2) (by omega)
    have hsub : n_p + n_q - 1 - 1 = n_p + n_q - 2 := by omega
    rw [hsub, columnContractions] at hcons
    omega
  constructor
  · intro hpos
    by_contra hge
    push Not at hge
    have hEq := htail (k - (n_p + n_q - 2))
    have hadd : n_p + n_q - 2 + (k - (n_p + n_q - 2)) = k := by omega
    rw [hadd, hpeak_val] at hEq
    omega
  · intro hk
    by_cases hlt : k < n_p + n_q - 1
    · exact columnPop_pos_of_lt_sum hp hq hlt
    · have hEq := htail (k - (n_p + n_q - 2))
      have hadd : n_p + n_q - 2 + (k - (n_p + n_q - 2)) = k := by omega
      rw [hadd, hpeak_val] at hEq
      omega

/-- Exact population at the end of the partial-product phase:
`m_{n_p + n_q - 2} = 1 + (n_p - 1)(n_q - 1)`. -/
theorem columnPop_end_pp {n_p n_q : ℕ} (hp : 1 ≤ n_p) (hq : 1 ≤ n_q) :
    columnPop n_p n_q (n_p + n_q - 2) = 1 + (n_p - 1) * (n_q - 1) := by
  have hcons := sum_min_one_columnPop_add_last n_p n_q (n_p + n_q - 1)
  have hMne : n_p + n_q - 1 ≠ 0 := by omega
  simp only [hMne, ↓reduceIte] at hcons
  rw [sum_partialProductCount n_p n_q (n_p + n_q - 1) le_rfl] at hcons
  have hmin :
      ∑ j ∈ Finset.range (n_p + n_q - 1), min (columnPop n_p n_q j) 1 = n_p + n_q - 1 := by
    have h1 :
        ∑ j ∈ Finset.range (n_p + n_q - 1), min (columnPop n_p n_q j) 1 =
          ∑ _j ∈ Finset.range (n_p + n_q - 1), 1 := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjpos := columnPop_pos_of_lt_sum hp hq (Finset.mem_range.mp hj)
      omega
    rw [h1, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  rw [hmin] at hcons
  have hpos_end := columnPop_pos_of_lt_sum hp hq (k := n_p + n_q - 2) (by omega)
  have hsub : n_p + n_q - 1 - 1 = n_p + n_q - 2 := by omega
  rw [hsub, columnContractions] at hcons
  zify [hp, hq, show 1 ≤ columnPop n_p n_q (n_p + n_q - 2) by omega,
    show 1 ≤ n_p + n_q by omega] at hcons ⊢
  nlinarith

/-- The last active column `k_max = n_p * n_q - 1` has population `1` (hence `0` contractions). -/
theorem columnPop_last_active {n_p n_q : ℕ} (hp : 1 ≤ n_p) (hq : 1 ≤ n_q) :
    columnPop n_p n_q (n_p * n_q - 1) = 1 := by
  have hprod : 1 ≤ n_p * n_q := Nat.mul_pos hp hq
  have hpos : 0 < columnPop n_p n_q (n_p * n_q - 1) :=
    (columnPop_pos_iff_general hp hq).mpr (by omega)
  have hnext : columnPop n_p n_q (n_p * n_q) = 0 := by
    by_contra hne
    exact absurd ((columnPop_pos_iff_general hp hq).mp (Nat.pos_of_ne_zero hne)) (lt_irrefl _)
  have hle : n_p + n_q - 1 ≤ n_p * n_q := sum_sub_one_le_mul hp hq
  have hstep : columnPop n_p n_q ((n_p * n_q - 1) + 1) =
      columnPop n_p n_q (n_p * n_q - 1) - 1 :=
    columnPop_tail_step (by omega)
  have hadd : n_p * n_q - 1 + 1 = n_p * n_q := by omega
  rw [hadd, hnext] at hstep
  omega

/-- No contractions occur in the last active column `k_max = n_p * n_q - 1`. -/
theorem columnContractions_last_active {n_p n_q : ℕ} (hp : 1 ≤ n_p) (hq : 1 ≤ n_q) :
    columnContractions n_p n_q (n_p * n_q - 1) = 0 := by
  rw [columnContractions, columnPop_last_active hp hq]

/-- General total-contraction formula for arbitrary bit-lengths `n_p, n_q ≥ 1` proved via the
column-index potential invariant:
`C(n_p, n_q) = n_p * n_q * (n_p - 1) * (n_q - 1) / 2`. -/
theorem totalContractions_general {n_p n_q : ℕ} (hp : 1 ≤ n_p) (hq : 1 ≤ n_q) :
    totalContractions n_p n_q = n_p * n_q * (n_p - 1) * (n_q - 1) / 2 := by
  have hMpos : 1 ≤ n_p * n_q := Nat.mul_pos hp hq
  have hMge : n_p + n_q - 1 ≤ n_p * n_q := sum_sub_one_le_mul hp hq
  set M := n_p * n_q with hMdef
  have hweighted :
      ∑ k ∈ Finset.range M, k * columnPop n_p n_q k =
        (∑ k ∈ Finset.range M, k * partialProductCount n_p n_q k) +
          ∑ j ∈ Finset.range (M - 1), (j + 1) * columnContractions n_p n_q j := by
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
    rw [hm, Nat.succ_sub_one, Finset.sum_range_succ', Finset.sum_range_succ']
    simp only [zero_mul, add_zero]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [columnPop_succ, mul_add]
  have hlhs :
      ∑ k ∈ Finset.range M, k * columnPop n_p n_q k =
        (∑ k ∈ Finset.range M, k) + ∑ k ∈ Finset.range M, k * columnContractions n_p n_q k := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hpos := (columnPop_pos_iff_general hp hq).mpr (Finset.mem_range.mp hk)
    unfold columnContractions
    have h1 : columnPop n_p n_q k = 1 + (columnPop n_p n_q k - 1) := by omega
    conv_lhs => rw [h1, mul_add, mul_one]
  have hshift :
      ∑ j ∈ Finset.range (M - 1), (j + 1) * columnContractions n_p n_q j =
        (∑ j ∈ Finset.range M, j * columnContractions n_p n_q j) +
          ∑ j ∈ Finset.range M, columnContractions n_p n_q j := by
    have hclast : columnContractions n_p n_q (M - 1) = 0 :=
      columnContractions_last_active hp hq
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : M ≠ 0)
    rw [hm, Nat.succ_sub_one] at hclast ⊢
    rw [Finset.sum_range_succ (f := fun j ↦ j * columnContractions n_p n_q j),
      Finset.sum_range_succ (f := fun j ↦ columnContractions n_p n_q j), hclast, mul_zero,
      add_zero, add_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hlhs, hshift] at hweighted
  have hC :
      ∑ k ∈ Finset.range M, columnContractions n_p n_q k +
        ∑ k ∈ Finset.range M, k * partialProductCount n_p n_q k =
      ∑ k ∈ Finset.range M, k := by
    omega
  have htwoC :
      2 * totalContractions n_p n_q = n_p * n_q * (n_p - 1) * (n_q - 1) := by
    unfold totalContractions
    have h2 :
        2 * (∑ k ∈ Finset.range M, columnContractions n_p n_q k) +
          2 * (∑ k ∈ Finset.range M, k * partialProductCount n_p n_q k) =
        2 * (∑ k ∈ Finset.range M, k) := by
      omega
    have htri : 2 * ∑ k ∈ Finset.range M, k = M * (M - 1) := by
      rw [mul_comm, Finset.sum_range_id_mul_two]
    rw [two_mul_sum_mul_partialProductCount hp hq hMge, htri] at h2
    zify [hp, hq, hMpos, show 2 ≤ n_p + n_q by omega] at h2 ⊢
    rw [hMdef] at h2
    push_cast at h2
    nlinarith
  rw [← htwoC, Nat.mul_div_right _ (by decide : 0 < 2)]

/-! ### Exact three-phase solution for the symmetric case (`n_p = n_q = d`) -/

/-- Phase (i) — Ascending phase (Eq. (8), `eq:mk_asc`):
for `k < d`, `m_k = 1 + k(k + 1) / 2`. -/
theorem columnPop_asc {d k : ℕ} (hk : k < d) :
    columnPop d d k = 1 + k * (k + 1) / 2 := by
  induction k with
  | zero =>
    exact columnPop_zero (by omega) (by omega)
  | succ k ih =>
    have hk' : k < d := by omega
    rw [columnPop_succ, partialProductCount_symm_asc hk, columnContractions, ih hk']
    have heven : 2 ∣ k * (k + 1) := (Nat.even_mul_succ_self k).two_dvd
    obtain ⟨a, ha⟩ := heven
    have hEq : (k + 1) * (k + 2) = 2 * (a + (k + 1)) := by
      have : k * (k + 1) = 2 * a := ha
      linarith
    have h1 : k * (k + 1) / 2 = a := by omega
    have h2 : (k + 1) * (k + 1 + 1) / 2 = a + (k + 1) := by
      have : (k + 1) * (k + 1 + 1) = 2 * (a + (k + 1)) := hEq
      omega
    rw [h1, h2]
    omega

/-- Auxiliary bound showing the descending-phase subtraction never truncates in `ℕ`. -/
private theorem desc_nonneg_aux {d j : ℕ} (hd : 2 ≤ d) (hj : j ≤ d - 2) :
    j * (j + 1) / 2 ≤ 1 + d * (d - 1) / 2 + (j + 1) * (d - 2) := by
  have h1 : j * (j + 1) ≤ (d - 2) * (d - 1) := Nat.mul_le_mul hj (by omega)
  have h2 : (d - 2) * (d - 1) ≤ d * (d - 1) := Nat.mul_le_mul_right _ (by omega)
  omega

/-- Phase (ii) — Descending phase (Eq. (9), `eq:mk_desc`):
for `2 ≤ d` and `j ≤ d - 2`,
`m_{d + j} = 1 + d(d - 1)/2 + (j + 1)(d - 2) - j(j + 1)/2`. -/
theorem columnPop_desc {d j : ℕ} (hd : 2 ≤ d) (hj : j ≤ d - 2) :
    columnPop d d (d + j) =
      1 + d * (d - 1) / 2 + (j + 1) * (d - 2) - j * (j + 1) / 2 := by
  induction j with
  | zero =>
    have hd1 : d = (d - 1) + 1 := by omega
    rw [add_zero]
    conv_lhs => rw [hd1]
    rw [columnPop_succ, ← hd1, partialProductCount_symm_desc le_rfl,
      columnContractions, columnPop_asc (by omega : d - 1 < d)]
    have hmul : d - 1 + 1 = d := by omega
    rw [hmul, mul_comm (d - 1) d]
    omega
  | succ j ih =>
    have hj' : j ≤ d - 2 := by omega
    rw [← Nat.add_assoc, columnPop_succ,
      partialProductCount_symm_desc (by omega), columnContractions, ih hj']
    have heven1 : 2 ∣ j * (j + 1) := (Nat.even_mul_succ_self j).two_dvd
    obtain ⟨a, ha⟩ := heven1
    have hEq : (j + 1) * (j + 1 + 1) = 2 * (a + (j + 1)) := by
      have : j * (j + 1) = 2 * a := ha
      linarith
    have ha1 : j * (j + 1) / 2 = a := by omega
    have ha2 : (j + 1) * (j + 1 + 1) / 2 = a + (j + 1) := by omega
    have hle1 : j * (j + 1) ≤ d * (d - 1) :=
      le_trans (Nat.mul_le_mul hj' (by omega)) (Nat.mul_le_mul_right _ (by omega))
    have hstep : (j + 1 + 1) * (d - 2) = (j + 1) * (d - 2) + (d - 2) := by ring
    rw [ha1, ha2, hstep]
    omega

/-- Peak column population (Eq. (10), `eq:peak`):
`m_{2d - 2} = 1 + (d - 1)^2` for all `1 ≤ d`. -/
theorem columnPop_peak {d : ℕ} (hd : 1 ≤ d) :
    columnPop d d (2 * d - 2) = 1 + (d - 1) ^ 2 := by
  have h := columnPop_end_pp hd hd
  have heq : d + d - 2 = 2 * d - 2 := by omega
  rw [heq, ← sq] at h
  exact h

/-- Expanded `ℕ` polynomial form of Eq. (10) (`eq:peak`):
`m_{2d - 2} = d^2 - 2d + 2` for `2 ≤ d` (avoiding `ℕ` subtraction underflow at `d = 1`). -/
theorem columnPop_peak_expanded {d : ℕ} (hd : 2 ≤ d) :
    columnPop d d (2 * d - 2) = d ^ 2 - 2 * d + 2 := by
  rw [columnPop_peak (by omega)]
  have hge : 2 * d ≤ d ^ 2 := by nlinarith
  zify [show 1 ≤ d by omega, hge]
  ring

/-- Expanded `ℤ` polynomial form of Eq. (10) (`eq:peak`) valid for all `1 ≤ d`. -/
theorem columnPop_peak_expanded_int {d : ℕ} (hd : 1 ≤ d) :
    (columnPop d d (2 * d - 2) : ℤ) = (d : ℤ) ^ 2 - 2 * d + 2 := by
  rw [columnPop_peak hd]
  zify [hd]
  ring

/-- Phase (iii) — Tail phase: for `1 ≤ d` and `t ≤ (d - 1)^2`,
`m_{2d - 2 + t} = 1 + (d - 1)^2 - t`. -/
theorem columnPop_tail {d t : ℕ} (hd : 1 ≤ d) (ht : t ≤ (d - 1) ^ 2) :
    columnPop d d (2 * d - 2 + t) = 1 + (d - 1) ^ 2 - t := by
  induction t with
  | zero =>
    simp [columnPop_peak hd]
  | succ t ih =>
    rw [← Nat.add_assoc, columnPop_tail_step (by omega), ih (by omega)]
    omega

/-- Every column `k ≥ d^2` is empty (`m_k = 0`) for `1 ≤ d`. -/
theorem columnPop_eq_zero_of_ge {d k : ℕ} (hd : 1 ≤ d) (hk : d ^ 2 ≤ k) :
    columnPop d d k = 0 := by
  by_contra hne
  have hlt := (columnPop_pos_iff_general hd hd).mp (Nat.pos_of_ne_zero hne)
  rw [← sq] at hlt
  omega

/-- Exact active-column support in the symmetric case (Eq. (11), `eq:kmax`):
`m_k > 0 ↔ k < d^2`, so the last active column is `k_max = d^2 - 1` and there are `d^2`
active columns. -/
theorem columnPop_pos_iff {d k : ℕ} (hd : 1 ≤ d) :
    0 < columnPop d d k ↔ k < d ^ 2 := by
  rw [columnPop_pos_iff_general hd hd, sq]

/-- The last active column in the symmetric case is `k_max = 2d - 2 + (d - 1)^2 = d^2 - 1`
(Eq. (11), `eq:kmax`). -/
theorem last_active_column_eq {d : ℕ} (hd : 1 ≤ d) :
    2 * d - 2 + (d - 1) ^ 2 = d ^ 2 - 1 := by
  zify [hd, show 2 ≤ 2 * d by omega, show 1 ≤ d ^ 2 by nlinarith]
  ring

/-- Global optimality of the peak: `m_k ≤ m_{2d - 2} = 1 + (d - 1)^2` for every column `k`. -/
theorem columnPop_le_peak {d : ℕ} (hd : 1 ≤ d) (k : ℕ) :
    columnPop d d k ≤ columnPop d d (2 * d - 2) := by
  rw [columnPop_peak hd]
  by_cases h1 : k < d
  · rw [columnPop_asc h1]
    have hle : k * (k + 1) ≤ (d - 1) * d := Nat.mul_le_mul (by omega) (by omega)
    have hle2 : (d - 1) * d ≤ 2 * (d - 1) ^ 2 := by
      cases d with
      | zero => omega
      | succ m =>
        cases m with
        | zero => simp
        | succ r =>
          have hsub : r + 1 + 1 - 1 = r + 1 := rfl
          rw [hsub]
          nlinarith
    omega
  · by_cases h2 : k ≤ 2 * d - 2
    · have hd2 : 2 ≤ d := by omega
      have hdesc := columnPop_desc hd2 (j := k - d) (by omega)
      rw [show d + (k - d) = k by omega] at hdesc
      rw [hdesc]
      set j := k - d
      have hj : j ≤ d - 2 := by omega
      have hev1 : 2 ∣ d * (d - 1) := by
        have h := (Nat.even_mul_succ_self (d - 1)).two_dvd
        rw [show d - 1 + 1 = d by omega, mul_comm] at h
        exact h
      have hev2 : 2 ∣ j * (j + 1) := (Nat.even_mul_succ_self j).two_dvd
      obtain ⟨a, ha⟩ := hev1
      obtain ⟨b, hb⟩ := hev2
      have hmain : 2 * (1 + a + (j + 1) * (d - 2) - b) ≤ 2 * (1 + (d - 1) ^ 2) := by
        have hsub : b ≤ 1 + a + (j + 1) * (d - 2) := by
          have := desc_nonneg_aux hd2 hj
          omega
        zify [hd2, hj, hsub, show 1 ≤ d by omega]
        have ha' : (2 : ℤ) * a = d * (d - 1) := by
          have : 2 * a = d * (d - 1) := ha.symm
          zify [show 1 ≤ d by omega] at this
          exact this
        have hb' : (2 : ℤ) * b = j * (j + 1) := by
          have : 2 * b = j * (j + 1) := hb.symm
          exact_mod_cast this
        nlinarith [sq_nonneg ((d : ℤ) - 2 - j)]
      omega
    · by_cases h3 : k < d ^ 2
      · have ht : k - (2 * d - 2) ≤ (d - 1) ^ 2 := by
          have hlast := last_active_column_eq hd
          omega
        have htail := columnPop_tail hd ht
        rw [show 2 * d - 2 + (k - (2 * d - 2)) = k by omega] at htail
        rw [htail]
        omega
      · rw [columnPop_eq_zero_of_ge hd (by omega)]
        exact Nat.zero_le _

/-! ### Phase contraction sums and total contractions (`eq:C1`, `eq:C3`, `eq:Cd`) -/

/-- Phase 1 (ascending) contraction sum (Eq. (12), `eq:C1`):
`C_1 = ∑_{k=0}^{d-1} k(k + 1)/2 = d(d - 1)(d + 1)/6`. -/
theorem contractions_phase1 (d : ℕ) :
    ∑ k ∈ Finset.range d, columnContractions d d k = d * (d - 1) * (d + 1) / 6 := by
  have hsum :
      ∑ k ∈ Finset.range d, columnContractions d d k =
        ∑ k ∈ Finset.range d, k * (k + 1) / 2 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [columnContractions, columnPop_asc (Finset.mem_range.mp hk)]
    omega
  rw [hsum]
  clear hsum
  have h6 : 6 * ∑ k ∈ Finset.range d, k * (k + 1) / 2 = d * (d - 1) * (d + 1) := by
    induction d with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have hev : 2 ∣ m * (m + 1) := (Nat.even_mul_succ_self m).two_dvd
      obtain ⟨a, ha⟩ := hev
      have h6a : 6 * (m * (m + 1) / 2) = 3 * (m * (m + 1)) := by omega
      rw [h6a]
      cases m with
      | zero => simp
      | succ r =>
        simp only [Nat.add_sub_cancel]
        ring
  omega

/-- Phase 3 (tail) contraction sum (Eq. (13), `eq:C3`):
`C_3 = ∑_{k = 2d - 1}^{d^2 - 1} (m_k - 1) = [(d - 1)^2 - 1](d - 1)^2 / 2`. -/
theorem contractions_phase3 {d : ℕ} (hd : 1 ≤ d) :
    ∑ k ∈ Finset.Ico (2 * d - 1) (d ^ 2), columnContractions d d k =
      ((d - 1) ^ 2 - 1) * (d - 1) ^ 2 / 2 := by
  set L := (d - 1) ^ 2
  have hbij :
      ∑ k ∈ Finset.Ico (2 * d - 1) (d ^ 2), columnContractions d d k =
        ∑ t ∈ Finset.range L, t := by
    refine Finset.sum_bij (fun k _ ↦ d ^ 2 - 1 - k) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      simp only [Finset.mem_range]
      have hlast := last_active_column_eq hd
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_Ico] at hk₁ hk₂
      omega
    · intro t ht
      simp only [Finset.mem_range] at ht
      have hlast := last_active_column_eq hd
      refine ⟨d ^ 2 - 1 - t, ?_, by omega⟩
      simp only [Finset.mem_Ico]
      omega
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      have hlast := last_active_column_eq hd
      have ht : k - (2 * d - 2) ≤ L := by omega
      have htail := columnPop_tail hd ht
      rw [show 2 * d - 2 + (k - (2 * d - 2)) = k by omega] at htail
      rw [columnContractions, htail]
      omega
  rw [hbij]
  have h2 : 2 * ∑ t ∈ Finset.range L, t = (L - 1) * L := by
    rw [mul_comm, Finset.sum_range_id_mul_two, mul_comm]
  omega

/-- Total contractions in the symmetric case (Eq. (14), `eq:Cd`):
`C(d) = d^2 (d - 1)^2 / 2`. -/
theorem totalContractions_symm (d : ℕ) :
    totalContractions d d = d ^ 2 * (d - 1) ^ 2 / 2 := by
  cases d with
  | zero => simp [totalContractions]
  | succ m =>
    have h := totalContractions_general (Nat.succ_pos m) (Nat.succ_pos m)
    rw [h]
    have hring : (m + 1) * (m + 1) * (m + 1 - 1) * (m + 1 - 1) = (m + 1) ^ 2 * m ^ 2 := by
      simp only [Nat.add_sub_cancel]
      ring
    simp only [Nat.add_sub_cancel]
    exact congrArg (· / 2) hring

/-- Phase 2 (descending) contraction sum for `2 ≤ d`:
`C_2 = ∑_{j=0}^{d-2} (m_{d+j} - 1) = d(d - 1)(5d - 7)/6`. -/
theorem contractions_phase2 {d : ℕ} (hd : 2 ≤ d) :
    ∑ j ∈ Finset.range (d - 1), columnContractions d d (d + j) =
      d * (d - 1) * (5 * d - 7) / 6 := by
  have hsplit :
      totalContractions d d =
        (∑ k ∈ Finset.range d, columnContractions d d k) +
          (∑ k ∈ Finset.Ico d (2 * d - 1), columnContractions d d k) +
          (∑ k ∈ Finset.Ico (2 * d - 1) (d ^ 2), columnContractions d d k) := by
    unfold totalContractions
    rw [← sq]
    have h1 : d ≤ 2 * d - 1 := by omega
    have h2 : 2 * d - 1 ≤ d ^ 2 := by
      have hsq : 2 * d ≤ d ^ 2 := by nlinarith
      omega
    have hrange1 : Finset.range (d ^ 2) = Finset.Ico 0 (d ^ 2) := (Nat.Ico_zero_eq_range _).symm
    have hrange2 : Finset.range d = Finset.Ico 0 d := (Nat.Ico_zero_eq_range _).symm
    rw [hrange1, hrange2, Finset.sum_Ico_consecutive _ (Nat.zero_le d) h1,
      Finset.sum_Ico_consecutive _ (Nat.zero_le (2 * d - 1)) h2]
  have hshift :
      ∑ k ∈ Finset.Ico d (2 * d - 1), columnContractions d d k =
        ∑ j ∈ Finset.range (d - 1), columnContractions d d (d + j) := by
    refine Finset.sum_bij (fun k _ ↦ k - d) ?_ ?_ ?_ ?_
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      simp only [Finset.mem_range]
      omega
    · intro k₁ hk₁ k₂ hk₂ heq
      simp only [Finset.mem_Ico] at hk₁ hk₂
      omega
    · intro j hj
      simp only [Finset.mem_range] at hj
      exact ⟨d + j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro k hk
      simp only [Finset.mem_Ico] at hk
      rw [show d + (k - d) = k by omega]
  rw [hshift, totalContractions_symm, contractions_phase1, contractions_phase3 (by omega)] at hsplit
  have hpos_sq : 1 ≤ (d - 1) ^ 2 := by
    have : 1 ≤ d - 1 := by omega
    nlinarith
  have hdvd2a : 2 ∣ d ^ 2 * (d - 1) ^ 2 := by
    have h : 2 ∣ d * (d - 1) := by
      have := (Nat.even_mul_succ_self (d - 1)).two_dvd
      rw [show d - 1 + 1 = d by omega, mul_comm] at this
      exact this
    rcases h with ⟨t, ht⟩
    exact ⟨t * (d * (d - 1)), by nlinarith⟩
  have hdvd6a : 6 ∣ d * (d - 1) * (d + 1) := by
    have h2 : 2 ∣ (d - 1) * d := by
      have := (Nat.even_mul_succ_self (d - 1)).two_dvd
      rwa [show d - 1 + 1 = d by omega] at this
    have h3 : 3 ∣ (d - 1) * d * (d + 1) := by
      have hmod : (d - 1) % 3 = 0 ∨ (d - 1) % 3 = 1 ∨ (d - 1) % 3 = 2 := by omega
      rcases hmod with h | h | h
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _) _
      · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _) _
    have hcomm : d * (d - 1) * (d + 1) = (d - 1) * d * (d + 1) := by ring
    rw [hcomm]
    have h2' : 2 ∣ (d - 1) * d * (d + 1) := dvd_mul_of_dvd_left h2 _
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) h2' h3
  have hdvd2b : 2 ∣ ((d - 1) ^ 2 - 1) * (d - 1) ^ 2 := by
    have h := (Nat.even_mul_succ_self ((d - 1) ^ 2 - 1)).two_dvd
    rwa [show (d - 1) ^ 2 - 1 + 1 = (d - 1) ^ 2 by omega] at h
  have hdvd6b : 6 ∣ d * (d - 1) * (5 * d - 7) := by
    have h2 : 2 ∣ d * (d - 1) := by
      have := (Nat.even_mul_succ_self (d - 1)).two_dvd
      rw [show d - 1 + 1 = d by omega, mul_comm] at this
      exact this
    have h3 : 3 ∣ d * (d - 1) * (5 * d - 7) := by
      have hmod : d % 3 = 0 ∨ d % 3 = 1 ∨ d % 3 = 2 := by omega
      rcases hmod with h | h | h
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _) _
      · exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero (by omega)) _
    exact Nat.Coprime.mul_dvd_of_dvd_of_dvd (by decide) (dvd_mul_of_dvd_left h2 _) h3
  rcases hdvd2a with ⟨a, ha⟩
  rcases hdvd6a with ⟨b, hb⟩
  rcases hdvd2b with ⟨c, hc⟩
  rcases hdvd6b with ⟨e, he⟩
  have h1 : d ^ 2 * (d - 1) ^ 2 / 2 = a := by omega
  have h2 : d * (d - 1) * (d + 1) / 6 = b := by omega
  have h3 : ((d - 1) ^ 2 - 1) * (d - 1) ^ 2 / 2 = c := by omega
  have h4 : d * (d - 1) * (5 * d - 7) / 6 = e := by omega
  rw [h1, h2, h3] at hsplit
  rw [h4]
  have hkey : (6 : ℤ) * a = 6 * b + 6 * e + 6 * c := by
    have ha' : (2 : ℤ) * a = (d : ℤ) ^ 2 * ((d : ℤ) - 1) ^ 2 := by
      have : 2 * a = d ^ 2 * (d - 1) ^ 2 := ha.symm
      zify [show 1 ≤ d by omega] at this
      exact this
    have hb' : (6 : ℤ) * b = (d : ℤ) * ((d : ℤ) - 1) * ((d : ℤ) + 1) := by
      have : 6 * b = d * (d - 1) * (d + 1) := hb.symm
      zify [show 1 ≤ d by omega] at this
      exact this
    have hc' : (2 : ℤ) * c = (((d : ℤ) - 1) ^ 2 - 1) * ((d : ℤ) - 1) ^ 2 := by
      have : 2 * c = ((d - 1) ^ 2 - 1) * (d - 1) ^ 2 := hc.symm
      zify [show 1 ≤ d by omega, hpos_sq] at this
      exact this
    have he' : (6 : ℤ) * e = (d : ℤ) * ((d : ℤ) - 1) * (5 * (d : ℤ) - 7) := by
      have : 6 * e = d * (d - 1) * (5 * d - 7) := he.symm
      zify [show 1 ≤ d by omega, show 7 ≤ 5 * d by omega] at this
      exact this
    linarith
  omega

/-! ### Pre-reduction instance-size formulas (Table I, Eq. (15), Eqs. (25)–(26)) -/

/-- Pre-reduction Boolean variable count for two `d`-bit factors (Table I, Row 3). -/
def preRedBoolVars (d : ℕ) : ℕ :=
  2 * d + d ^ 2 + 2 * totalContractions d d

/-- Pre-reduction AND clause count for two `d`-bit factors (Table I, Row 4). -/
def preRedAndClauses (d : ℕ) : ℕ :=
  d ^ 2 + totalContractions d d

/-- Pre-reduction XOR clause count for two `d`-bit factors (Table I, Row 5). -/
def preRedXorClauses (d : ℕ) : ℕ :=
  totalContractions d d

/-- Pre-reduction pinning constraint count for two `d`-bit factors (Table I, Row 6). -/
def preRedPinConstraints (d : ℕ) : ℕ :=
  d ^ 2

/-- Pre-reduction total constraint count (AND + XOR + pins; Table I, Row 7). -/
def preRedTotalConstraints (d : ℕ) : ℕ :=
  preRedAndClauses d + preRedXorClauses d + preRedPinConstraints d

/-- Pre-reduction raw CNF clause count from AND (3 each) and XOR (4 each) clauses (Eq. (15),
`eq:cnf_total`). -/
def preRedRawCnfClauses (d : ℕ) : ℕ :=
  3 * preRedAndClauses d + 4 * preRedXorClauses d

/-- Pre-reduction total Ising spin count `n_phys + n_⊕` (Eq. (26), `eq:spin_count`). -/
def preRedIsingSpins (d : ℕ) : ℕ :=
  preRedBoolVars d + preRedXorClauses d

/-- Pre-reduction raw Ising coupling upper bound `3 n_∧ + 6 n_⊕` (Eq. (25), `eq:coupling_count`). -/
def preRedRawIsingCouplings (d : ℕ) : ℕ :=
  3 * preRedAndClauses d + 6 * preRedXorClauses d

/-- Expansion of `preRedBoolVars` in terms of `totalContractions`. -/
theorem preRedBoolVars_eq_add_contractions (d : ℕ) :
    preRedBoolVars d = 2 * d + d ^ 2 + 2 * totalContractions d d := by
  unfold preRedBoolVars; rfl

/-- Expansion of `preRedAndClauses` in terms of `totalContractions`. -/
theorem preRedAndClauses_eq_add_contractions (d : ℕ) :
    preRedAndClauses d = d ^ 2 + totalContractions d d := by
  unfold preRedAndClauses; rfl

/-- `preRedXorClauses` equals `totalContractions d d`. -/
theorem preRedXorClauses_eq_totalContractions (d : ℕ) :
    preRedXorClauses d = totalContractions d d := by
  unfold preRedXorClauses; rfl

/-- `preRedPinConstraints` equals `d^2`. -/
theorem preRedPinConstraints_eq (d : ℕ) :
    preRedPinConstraints d = d ^ 2 := by
  unfold preRedPinConstraints; rfl

/-- `preRedTotalConstraints` equals the sum of AND, XOR, and pinning counts. -/
theorem preRedTotalConstraints_eq_sum (d : ℕ) :
    preRedTotalConstraints d =
      preRedAndClauses d + preRedXorClauses d + preRedPinConstraints d := by
  unfold preRedTotalConstraints; rfl

/-- `preRedRawCnfClauses` equals `3 * preRedAndClauses d + 4 * preRedXorClauses d`. -/
theorem preRedRawCnfClauses_eq_sum (d : ℕ) :
    preRedRawCnfClauses d = 3 * preRedAndClauses d + 4 * preRedXorClauses d := by
  unfold preRedRawCnfClauses; rfl

/-- `preRedIsingSpins` equals `preRedBoolVars d + preRedXorClauses d`. -/
theorem preRedIsingSpins_eq_sum (d : ℕ) :
    preRedIsingSpins d = preRedBoolVars d + preRedXorClauses d := by
  unfold preRedIsingSpins; rfl

/-- `preRedRawIsingCouplings` equals `3 * preRedAndClauses d + 6 * preRedXorClauses d`. -/
theorem preRedRawIsingCouplings_eq_sum (d : ℕ) :
    preRedRawIsingCouplings d = 3 * preRedAndClauses d + 6 * preRedXorClauses d := by
  unfold preRedRawIsingCouplings; rfl

/-- Exact Table I formula for pre-reduction Boolean variables: `2d + d^2 + d^2 (d - 1)^2`. -/
theorem preRedBoolVars_eq (d : ℕ) :
    preRedBoolVars d = 2 * d + d ^ 2 + d ^ 2 * (d - 1) ^ 2 := by
  unfold preRedBoolVars
  rw [totalContractions_symm]
  have hdvd : 2 ∣ d ^ 2 * (d - 1) ^ 2 := by
    cases d with
    | zero => simp
    | succ m =>
      have h := (Nat.even_mul_succ_self m).two_dvd
      rcases h with ⟨t, ht⟩
      refine ⟨t * (m * (m + 1)), ?_⟩
      simp only [Nat.add_sub_cancel]
      nlinarith
  omega

/-- Exact Table I formula for pre-reduction AND clauses: `d^2 + d^2 (d - 1)^2 / 2`. -/
theorem preRedAndClauses_eq (d : ℕ) :
    preRedAndClauses d = d ^ 2 + d ^ 2 * (d - 1) ^ 2 / 2 := by
  rw [preRedAndClauses, totalContractions_symm]

/-- Exact Table I formula for pre-reduction XOR clauses: `d^2 (d - 1)^2 / 2`. -/
theorem preRedXorClauses_eq (d : ℕ) :
    preRedXorClauses d = d ^ 2 * (d - 1) ^ 2 / 2 := by
  rw [preRedXorClauses, totalContractions_symm]

/-- Exact Table I formula for pre-reduction total constraints: `2d^2 + d^2 (d - 1)^2`. -/
theorem preRedTotalConstraints_eq (d : ℕ) :
    preRedTotalConstraints d = 2 * d ^ 2 + d ^ 2 * (d - 1) ^ 2 := by
  unfold preRedTotalConstraints preRedAndClauses preRedXorClauses preRedPinConstraints
  rw [totalContractions_symm]
  have hdvd : 2 ∣ d ^ 2 * (d - 1) ^ 2 := by
    cases d with
    | zero => simp
    | succ m =>
      have h := (Nat.even_mul_succ_self m).two_dvd
      rcases h with ⟨t, ht⟩
      refine ⟨t * (m * (m + 1)), ?_⟩
      simp only [Nat.add_sub_cancel]
      nlinarith
  omega

/-- Exact Eq. (15) (`eq:cnf_total`) formula for raw CNF clauses:
`3 * (d^2 + C(d)) + 4 * C(d) = 3d^2 + 7 * C(d)`. -/
theorem preRedRawCnfClauses_eq (d : ℕ) :
    preRedRawCnfClauses d = 3 * d ^ 2 + 7 * (d ^ 2 * (d - 1) ^ 2 / 2) := by
  unfold preRedRawCnfClauses preRedAndClauses preRedXorClauses
  rw [totalContractions_symm]
  ring

/-- Exact Eq. (26) (`eq:spin_count`) formula for total Ising spins:
`2d + d^2 + 3 * C(d)`. -/
theorem preRedIsingSpins_eq (d : ℕ) :
    preRedIsingSpins d = 2 * d + d ^ 2 + 3 * (d ^ 2 * (d - 1) ^ 2 / 2) := by
  unfold preRedIsingSpins preRedBoolVars preRedXorClauses
  rw [totalContractions_symm]
  ring

/-- Exact Eq. (25) (`eq:coupling_count`) formula for raw Ising couplings:
`3d^2 + 9 * C(d)`. -/
theorem preRedRawIsingCouplings_eq (d : ℕ) :
    preRedRawIsingCouplings d = 3 * d ^ 2 + 9 * (d ^ 2 * (d - 1) ^ 2 / 2) := by
  unfold preRedRawIsingCouplings preRedAndClauses preRedXorClauses
  rw [totalContractions_symm]
  ring

/-! ### Leading-order asymptotics (Table I, Eq. (15), Eqs. (25)–(26)) -/

/-- Helper: a quartic polynomial `c * d^4 + p₃ * d^3 + p₂ * d^2 + p₁ * d` with `c ≠ 0` is
asymptotically equivalent to `c * d^4` as `d → ∞`. -/
private theorem isEquivalent_quartic {c p₃ p₂ p₁ : ℝ} (hc : c ≠ 0) :
    (fun d : ℕ ↦ c * (d : ℝ) ^ 4 + p₃ * (d : ℝ) ^ 3 + p₂ * (d : ℝ) ^ 2 + p₁ * (d : ℝ)) ~[atTop]
      (fun d : ℕ ↦ c * (d : ℝ) ^ 4) := by
  rw [Asymptotics.isEquivalent_iff_tendsto_one]
  · have hdiv : ∀ᶠ d : ℕ in atTop,
        (c * (d : ℝ) ^ 4 + p₃ * (d : ℝ) ^ 3 + p₂ * (d : ℝ) ^ 2 + p₁ * (d : ℝ)) /
          (c * (d : ℝ) ^ 4) =
        1 + (p₃ / c) * ((d : ℝ)⁻¹) + (p₂ / c) * ((d : ℝ)⁻¹) ^ 2 +
          (p₁ / c) * ((d : ℝ)⁻¹) ^ 3 := by
      filter_upwards [Filter.eventually_ge_atTop 1] with d hd
      have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hc, hd0]
    refine Filter.Tendsto.congr' (EventuallyEq.symm hdiv) ?_
    have hinv : Tendsto (fun d : ℕ ↦ (d : ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hlim :
        Tendsto (fun d : ℕ ↦
          1 + (p₃ / c) * (d : ℝ)⁻¹ + (p₂ / c) * ((d : ℝ)⁻¹) ^ 2 + (p₁ / c) * ((d : ℝ)⁻¹) ^ 3)
          atTop (nhds (1 + (p₃ / c) * 0 + (p₂ / c) * 0 ^ 2 + (p₁ / c) * 0 ^ 3)) :=
      ((tendsto_const_nhds.add (tendsto_const_nhds.mul hinv)).add
        (tendsto_const_nhds.mul (hinv.pow 2))).add (tendsto_const_nhds.mul (hinv.pow 3))
    simpa using hlim
  · filter_upwards [Filter.eventually_ge_atTop 1] with d hd
    have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact mul_ne_zero hc (pow_ne_zero 4 hd0)

/-- Helper: real cast of `totalContractions d d` equals `d^2 (d - 1)^2 / 2` for `d ≥ 1`. -/
private theorem totalContractions_symm_cast_real {d : ℕ} (hd : 1 ≤ d) :
    (totalContractions d d : ℝ) = (d : ℝ) ^ 2 * ((d : ℝ) - 1) ^ 2 / 2 := by
  rw [totalContractions_symm]
  have hdvd : 2 ∣ d ^ 2 * (d - 1) ^ 2 := by
    have h := (Nat.even_mul_succ_self (d - 1)).two_dvd
    rw [show d - 1 + 1 = d by omega] at h
    rcases h with ⟨t, ht⟩
    exact ⟨t * ((d - 1) * d), by nlinarith⟩
  rw [Nat.cast_div hdvd (by norm_num)]
  push_cast [hd]
  ring

/-- Leading-order scaling of total contractions: `C(d) ~ d^4 / 2` (Table I, Row 2). -/
theorem totalContractions_symm_isEquivalent :
    (fun d : ℕ ↦ (totalContractions d d : ℝ)) ~[atTop] (fun d : ℕ ↦ (1 / 2 : ℝ) * (d : ℝ) ^ 4) := by
  have heq : (fun d : ℕ ↦ (totalContractions d d : ℝ)) =ᶠ[atTop]
      (fun d : ℕ ↦ (1 / 2 : ℝ) * (d : ℝ) ^ 4 + (-1 : ℝ) * (d : ℝ) ^ 3 +
        (1 / 2 : ℝ) * (d : ℝ) ^ 2 + 0 * (d : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with d hd
    rw [totalContractions_symm_cast_real hd]
    ring
  exact heq.isEquivalent.trans (isEquivalent_quartic (by norm_num))

/-- Leading-order scaling of pre-reduction Boolean variables: `~ d^4` (Table I, Row 3). -/
theorem preRedBoolVars_isEquivalent :
    (fun d : ℕ ↦ (preRedBoolVars d : ℝ)) ~[atTop] (fun d : ℕ ↦ (1 : ℝ) * (d : ℝ) ^ 4) := by
  have heq : (fun d : ℕ ↦ (preRedBoolVars d : ℝ)) =ᶠ[atTop]
      (fun d : ℕ ↦ (1 : ℝ) * (d : ℝ) ^ 4 + (-2 : ℝ) * (d : ℝ) ^ 3 +
        (2 : ℝ) * (d : ℝ) ^ 2 + (2 : ℝ) * (d : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with d hd
    rw [preRedBoolVars_eq]
    push_cast [hd]
    ring
  exact heq.isEquivalent.trans (isEquivalent_quartic (by norm_num))

/-- Leading-order scaling of pre-reduction AND clauses: `~ d^4 / 2` (Table I, Row 4). -/
theorem preRedAndClauses_isEquivalent :
    (fun d : ℕ ↦ (preRedAndClauses d : ℝ)) ~[atTop] (fun d : ℕ ↦ (1 / 2 : ℝ) * (d : ℝ) ^ 4) := by
  have heq : (fun d : ℕ ↦ (preRedAndClauses d : ℝ)) =ᶠ[atTop]
      (fun d : ℕ ↦ (1 / 2 : ℝ) * (d : ℝ) ^ 4 + (-1 : ℝ) * (d : ℝ) ^ 3 +
        (3 / 2 : ℝ) * (d : ℝ) ^ 2 + 0 * (d : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with d hd
    have h := totalContractions_symm_cast_real hd
    unfold preRedAndClauses
    push_cast
    rw [h]
    ring
  exact heq.isEquivalent.trans (isEquivalent_quartic (by norm_num))

/-- Leading-order scaling of pre-reduction total constraints: `~ d^4` (Table I, Row 7). -/
theorem preRedTotalConstraints_isEquivalent :
    (fun d : ℕ ↦ (preRedTotalConstraints d : ℝ)) ~[atTop] (fun d : ℕ ↦ (1 : ℝ) * (d : ℝ) ^ 4) := by
  have heq : (fun d : ℕ ↦ (preRedTotalConstraints d : ℝ)) =ᶠ[atTop]
      (fun d : ℕ ↦ (1 : ℝ) * (d : ℝ) ^ 4 + (-2 : ℝ) * (d : ℝ) ^ 3 +
        (3 : ℝ) * (d : ℝ) ^ 2 + 0 * (d : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with d hd
    rw [preRedTotalConstraints_eq]
    push_cast [hd]
    ring
  exact heq.isEquivalent.trans (isEquivalent_quartic (by norm_num))

/-- Leading-order scaling of pre-reduction raw CNF clauses: `~ (7 / 2) d^4` (Eq. (15)). -/
theorem preRedRawCnfClauses_isEquivalent :
    (fun d : ℕ ↦ (preRedRawCnfClauses d : ℝ)) ~[atTop] (fun d : ℕ ↦ (7 / 2 : ℝ) * (d : ℝ) ^ 4) := by
  have heq : (fun d : ℕ ↦ (preRedRawCnfClauses d : ℝ)) =ᶠ[atTop]
      (fun d : ℕ ↦ (7 / 2 : ℝ) * (d : ℝ) ^ 4 + (-7 : ℝ) * (d : ℝ) ^ 3 +
        (13 / 2 : ℝ) * (d : ℝ) ^ 2 + 0 * (d : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with d hd
    have h := totalContractions_symm_cast_real hd
    unfold preRedRawCnfClauses preRedAndClauses preRedXorClauses
    push_cast
    rw [h]
    ring
  exact heq.isEquivalent.trans (isEquivalent_quartic (by norm_num))

/-- Leading-order scaling of pre-reduction Ising spins: `~ (3 / 2) d^4` (Eq. (26)). -/
theorem preRedIsingSpins_isEquivalent :
    (fun d : ℕ ↦ (preRedIsingSpins d : ℝ)) ~[atTop] (fun d : ℕ ↦ (3 / 2 : ℝ) * (d : ℝ) ^ 4) := by
  have heq : (fun d : ℕ ↦ (preRedIsingSpins d : ℝ)) =ᶠ[atTop]
      (fun d : ℕ ↦ (3 / 2 : ℝ) * (d : ℝ) ^ 4 + (-3 : ℝ) * (d : ℝ) ^ 3 +
        (5 / 2 : ℝ) * (d : ℝ) ^ 2 + (2 : ℝ) * (d : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with d hd
    have h := totalContractions_symm_cast_real hd
    unfold preRedIsingSpins preRedBoolVars preRedXorClauses
    push_cast
    rw [h]
    ring
  exact heq.isEquivalent.trans (isEquivalent_quartic (by norm_num))

/-- Leading-order scaling of pre-reduction raw Ising couplings: `~ (9 / 2) d^4` (Eq. (25)). -/
theorem preRedRawIsingCouplings_isEquivalent :
    (fun d : ℕ ↦ (preRedRawIsingCouplings d : ℝ)) ~[atTop]
      (fun d : ℕ ↦ (9 / 2 : ℝ) * (d : ℝ) ^ 4) := by
  have heq : (fun d : ℕ ↦ (preRedRawIsingCouplings d : ℝ)) =ᶠ[atTop]
      (fun d : ℕ ↦ (9 / 2 : ℝ) * (d : ℝ) ^ 4 + (-9 : ℝ) * (d : ℝ) ^ 3 +
        (15 / 2 : ℝ) * (d : ℝ) ^ 2 + 0 * (d : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with d hd
    have h := totalContractions_symm_cast_real hd
    unfold preRedRawIsingCouplings preRedAndClauses preRedXorClauses
    push_cast
    rw [h]
    ring
  exact heq.isEquivalent.trans (isEquivalent_quartic (by norm_num))

end Papers.arxiv_2604_09837
