module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bikash Chakraborty, Kalyan Barman, Soumon
   Roy, Ritam Sinha, "An Integral Representation of the Generalized Fibonacci Numbers",
   arXiv:2609.25106, https://arxiv.org/abs/2609.25106, DOI:
   https://doi.org/10.1080/00150517.2025.2540644. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Fib.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse

/-!
# $k$-Generalized Fibonacci Numbers and Their Generating Function

This module defines the $k$-generalized Fibonacci sequence $F_n^{(k)}$ via its defining
order-$k$ recurrence for $k \ge 2$ (`generalizedFib`), verifies the initial values for
$2 \le k \le 6$ (Fibonacci, Tribonacci, Tetranacci, Pentanacci, and Hexanacci), establishes the
specialization $F_n^{(2)} = F_n$ to Mathlib's `Nat.fib`, and proves the formal power series
generating function identity in $\mathbb{Q}\llbracket X \rrbracket$:
$$\left(1 - \sum_{j=1}^k X^j\right) \sum_{n=0}^{\infty} F_n^{(k)} X^n = X^{k-1}.$$

## Main declarations

- `Papers.arxiv_2609_25106.generalizedFib`, `Papers.arxiv_2609_25106.generalizedFib_of_lt`,
  `Papers.arxiv_2609_25106.generalizedFib_pred`, `Papers.arxiv_2609_25106.generalizedFib_rec`:
  the $k$-generalized Fibonacci sequence and its defining cases.
- `Papers.arxiv_2609_25106.generalizedFib_two_term`: integer two-term recurrence
  $F_n^{(k)} = 2 F_{n-1}^{(k)} - F_{n-k-1}^{(k)}$ for $n \ge k + 1$.
- `Papers.arxiv_2609_25106.generalizedFib_two_eq_fib`: agreement of `generalizedFib 2` with
  `Nat.fib`.
- `Papers.arxiv_2609_25106.initialValues_fibonacci`,
  `Papers.arxiv_2609_25106.initialValues_tribonacci`,
  `Papers.arxiv_2609_25106.initialValues_tetranacci`,
  `Papers.arxiv_2609_25106.initialValues_pentanacci`,
  `Papers.arxiv_2609_25106.initialValues_hexanacci`: initial-value tables for $2 \le k \le 6$.
- `Papers.arxiv_2609_25106.denom_mul_powerSeries_generalizedFib`: formal power series generating
  function identity.

## Source correspondence

- `Chakraborty.tex` (`arXiv:2609.25106v1`), Section 2:
  - Recurrence definition of $F_n^{(k)}$ (lines 78–83): `Papers.arxiv_2609_25106.generalizedFib`,
    `Papers.arxiv_2609_25106.generalizedFib_of_lt`,
    `Papers.arxiv_2609_25106.generalizedFib_pred`,
    `Papers.arxiv_2609_25106.generalizedFib_rec`.
  - Table 1 (`2 ≤ k ≤ 6`, lines 84–106): `Papers.arxiv_2609_25106.initialValues_fibonacci`,
    `Papers.arxiv_2609_25106.initialValues_tribonacci`,
    `Papers.arxiv_2609_25106.initialValues_tetranacci`,
    `Papers.arxiv_2609_25106.initialValues_pentanacci`,
    `Papers.arxiv_2609_25106.initialValues_hexanacci`.
  - Formal power series generating function (lines 119–124):
    `Papers.arxiv_2609_25106.denom_mul_powerSeries_generalizedFib`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped BigOperators PowerSeries

namespace Papers.arxiv_2609_25106

/-- The $n$-th $k$-generalized Fibonacci number $F_n^{(k)}$ for $k \ge 2$:
$0$ for $0 \le n \le k - 2$, $1$ for $n = k - 1$, and $\sum_{j=1}^k F_{n-j}^{(k)}$ for $n \ge k$
(for $k < 2$ the definition returns `0` as a guard). -/
def generalizedFib (k : ℕ) : ℕ → ℕ
  | n =>
    if 2 ≤ k then
      if n < k - 1 then 0
      else if n = k - 1 then 1
      else (Finset.Icc 1 k).attach.sum fun j ↦ generalizedFib k (n - j.1)
    else 0
  termination_by n => n
  decreasing_by
    have hj1 : 1 ≤ j.1 := (Finset.mem_Icc.mp j.2).1
    omega

private lemma generalizedFib_eq_sum {k n : ℕ} (hk : 2 ≤ k) (h1 : ¬ n < k - 1)
    (h2 : n ≠ k - 1) :
    generalizedFib k n = ∑ j ∈ Finset.Icc 1 k, generalizedFib k (n - j) := by
  conv_lhs => rw [generalizedFib]
  simp only [hk, ↓reduceIte, h1, h2]
  exact Finset.sum_attach (Finset.Icc 1 k) (fun j ↦ generalizedFib k (n - j))

/-- Definitional unfolding of `generalizedFib` for `k ≥ 2` and `n < k - 1`. -/
theorem generalizedFib_of_lt {k n : ℕ} (hk : 2 ≤ k) (hn : n < k - 1) :
    generalizedFib k n = 0 := by
  rw [generalizedFib]
  simp [hk, hn]

/-- Definitional base case `generalizedFib k (k - 1) = 1` for `k ≥ 2`. -/
theorem generalizedFib_pred {k : ℕ} (hk : 2 ≤ k) :
    generalizedFib k (k - 1) = 1 := by
  rw [generalizedFib]
  simp [hk]

/-- Definitional recurrence `generalizedFib k n = ∑ j ∈ Finset.Icc 1 k, generalizedFib k (n - j)`
for `k ≥ 2` and `n ≥ k`. -/
theorem generalizedFib_rec {k n : ℕ} (hk : 2 ≤ k) (hn : k ≤ n) :
    generalizedFib k n = ∑ j ∈ Finset.Icc 1 k, generalizedFib k (n - j) :=
  generalizedFib_eq_sum hk (by omega) (by omega)

/-- Two-term recurrence
`(generalizedFib k n : ℤ) = 2 * (generalizedFib k (n - 1) : ℤ) - (generalizedFib k (n - k - 1) : ℤ)`
for `n ≥ k + 1` and `k ≥ 2`. -/
theorem generalizedFib_two_term {k n : ℕ} (hk : 2 ≤ k) (hn : k + 1 ≤ n) :
    (generalizedFib k n : ℤ) =
      2 * (generalizedFib k (n - 1) : ℤ) - (generalizedFib k (n - k - 1) : ℤ) := by
  have hn1 : k ≤ n - 1 := by omega
  have hn0 : k ≤ n := by omega
  rw [generalizedFib_rec hk hn0, generalizedFib_rec hk hn1]
  push_cast
  have hshift :
      ∑ j ∈ Finset.Icc 1 k, (generalizedFib k (n - 1 - j) : ℤ) =
        ∑ j ∈ Finset.Icc 2 (k + 1), (generalizedFib k (n - j) : ℤ) := by
    refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_Icc] at hj ⊢
      omega
    · intro a _ b _ hab
      omega
    · intro b hb
      simp only [Finset.mem_Icc] at hb
      exact ⟨b - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j _
      congr 2
      omega
  have hsum1 :
      ∑ j ∈ Finset.Icc 1 k, (generalizedFib k (n - j) : ℤ) =
        (generalizedFib k (n - 1) : ℤ) +
          ∑ j ∈ Finset.Icc 2 k, (generalizedFib k (n - j) : ℤ) := by
    have hsplit : Finset.Icc 1 k = insert 1 (Finset.Icc 2 k) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp)]
  have hsum2 :
      ∑ j ∈ Finset.Icc 2 (k + 1), (generalizedFib k (n - j) : ℤ) =
        (∑ j ∈ Finset.Icc 2 k, (generalizedFib k (n - j) : ℤ)) +
          (generalizedFib k (n - (k + 1)) : ℤ) := by
    have hsplit : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert (by simp), add_comm]
  have hsub : n - (k + 1) = n - k - 1 := by omega
  have hsplit_main :
      ∑ j ∈ Finset.Icc 1 k, (generalizedFib k (n - 1 - j) : ℤ) =
        (∑ j ∈ Finset.Icc 2 k, (generalizedFib k (n - j) : ℤ)) +
          (generalizedFib k (n - k - 1) : ℤ) := by
    rw [hshift, hsum2, hsub]
  rw [hsum1, hsplit_main]
  have hrec_prev :
      (generalizedFib k (n - 1) : ℤ) =
        (∑ j ∈ Finset.Icc 2 k, (generalizedFib k (n - j) : ℤ)) +
          (generalizedFib k (n - k - 1) : ℤ) := by
    rw [generalizedFib_rec hk hn1]
    push_cast
    exact hsplit_main
  linarith

/-- For `k = 2`, `generalizedFib 2` coincides with Mathlib's `Nat.fib`. -/
theorem generalizedFib_two_eq_fib (n : ℕ) : generalizedFib 2 n = Nat.fib n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | _ | n
    · simp [generalizedFib_of_lt (by omega : 2 ≤ 2) (by omega : 0 < 2 - 1)]
    · simpa using generalizedFib_pred (by omega : 2 ≤ 2)
    · rw [generalizedFib_rec (by omega) (by omega)]
      have hIcc : Finset.Icc 1 2 = {1, 2} := by decide
      rw [hIcc, Finset.sum_pair (by decide)]
      simp only [Nat.add_sub_cancel, show n + 2 - 2 = n by omega]
      rw [ih (n + 1) (by omega), ih n (by omega), Nat.fib_add_two, add_comm]

/-- First 19 values of `generalizedFib 2` (Fibonacci): `0, 1, 1, 2, ..., 2584`. -/
theorem initialValues_fibonacci :
    (List.range 19).map (generalizedFib 2) =
      [0, 1, 1, 2, 3, 5, 8, 13, 21, 34, 55, 89, 144, 233, 377, 610, 987, 1597, 2584] := by
  have h : (List.range 19).map (generalizedFib 2) = (List.range 19).map Nat.fib := by
    refine List.map_congr_left fun n _ ↦ generalizedFib_two_eq_fib n
  rw [h]
  decide

private lemma generalizedFib_three_rec (n : ℕ) :
    generalizedFib 3 (n + 3) =
      generalizedFib 3 (n + 2) + generalizedFib 3 (n + 1) + generalizedFib 3 n := by
  rw [generalizedFib_rec (by omega) (by omega)]
  have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp [show n + 3 - 2 = n + 1 by omega, show n + 3 - 3 = n by omega, add_assoc]

/-- First 18 values of `generalizedFib 3` (Tribonacci): `0, 0, 1, 1, 2, ..., 5768`. -/
theorem initialValues_tribonacci :
    (List.range 18).map (generalizedFib 3) =
      [0, 0, 1, 1, 2, 4, 7, 13, 24, 44, 81, 149, 274, 504, 927, 1705, 3136, 5768] := by
  have h0 : generalizedFib 3 0 = 0 := generalizedFib_of_lt (by omega) (by omega)
  have h1 : generalizedFib 3 1 = 0 := generalizedFib_of_lt (by omega) (by omega)
  have h2 : generalizedFib 3 2 = 1 := generalizedFib_pred (by omega)
  have h3 : generalizedFib 3 3 = 1 := by rw [generalizedFib_three_rec 0, h2, h1, h0]
  have h4 : generalizedFib 3 4 = 2 := by rw [generalizedFib_three_rec 1, h3, h2, h1]
  have h5 : generalizedFib 3 5 = 4 := by rw [generalizedFib_three_rec 2, h4, h3, h2]
  have h6 : generalizedFib 3 6 = 7 := by rw [generalizedFib_three_rec 3, h5, h4, h3]
  have h7 : generalizedFib 3 7 = 13 := by rw [generalizedFib_three_rec 4, h6, h5, h4]
  have h8 : generalizedFib 3 8 = 24 := by rw [generalizedFib_three_rec 5, h7, h6, h5]
  have h9 : generalizedFib 3 9 = 44 := by rw [generalizedFib_three_rec 6, h8, h7, h6]
  have h10 : generalizedFib 3 10 = 81 := by rw [generalizedFib_three_rec 7, h9, h8, h7]
  have h11 : generalizedFib 3 11 = 149 := by rw [generalizedFib_three_rec 8, h10, h9, h8]
  have h12 : generalizedFib 3 12 = 274 := by rw [generalizedFib_three_rec 9, h11, h10, h9]
  have h13 : generalizedFib 3 13 = 504 := by rw [generalizedFib_three_rec 10, h12, h11, h10]
  have h14 : generalizedFib 3 14 = 927 := by rw [generalizedFib_three_rec 11, h13, h12, h11]
  have h15 : generalizedFib 3 15 = 1705 := by rw [generalizedFib_three_rec 12, h14, h13, h12]
  have h16 : generalizedFib 3 16 = 3136 := by rw [generalizedFib_three_rec 13, h15, h14, h13]
  have h17 : generalizedFib 3 17 = 5768 := by rw [generalizedFib_three_rec 14, h16, h15, h14]
  simp [List.range_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17]

private lemma generalizedFib_four_rec (n : ℕ) :
    generalizedFib 4 (n + 4) =
      generalizedFib 4 (n + 3) + generalizedFib 4 (n + 2) +
        generalizedFib 4 (n + 1) + generalizedFib 4 n := by
  rw [generalizedFib_rec (by omega) (by omega)]
  have hIcc : Finset.Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  simp [show n + 4 - 2 = n + 2 by omega, show n + 4 - 3 = n + 1 by omega,
    show n + 4 - 4 = n by omega, add_assoc]

private lemma generalizedFib_five_rec (n : ℕ) :
    generalizedFib 5 (n + 5) =
      generalizedFib 5 (n + 4) + generalizedFib 5 (n + 3) +
        generalizedFib 5 (n + 2) + generalizedFib 5 (n + 1) + generalizedFib 5 n := by
  rw [generalizedFib_rec (by omega) (by omega)]
  have hIcc : Finset.Icc 1 5 = {1, 2, 3, 4, 5} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp [show n + 5 - 2 = n + 3 by omega, show n + 5 - 3 = n + 2 by omega,
    show n + 5 - 4 = n + 1 by omega, show n + 5 - 5 = n by omega, add_assoc]

private lemma generalizedFib_six_rec (n : ℕ) :
    generalizedFib 6 (n + 6) =
      generalizedFib 6 (n + 5) + generalizedFib 6 (n + 4) + generalizedFib 6 (n + 3) +
        generalizedFib 6 (n + 2) + generalizedFib 6 (n + 1) + generalizedFib 6 n := by
  rw [generalizedFib_rec (by omega) (by omega)]
  have hIcc : Finset.Icc 1 6 = {1, 2, 3, 4, 5, 6} := by decide
  rw [hIcc, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_pair (by decide)]
  simp [show n + 6 - 2 = n + 4 by omega, show n + 6 - 3 = n + 3 by omega,
    show n + 6 - 4 = n + 2 by omega, show n + 6 - 5 = n + 1 by omega,
    show n + 6 - 6 = n by omega, add_assoc]

/-- First 18 values of `generalizedFib 4` (Tetranacci): `0, 0, 0, 1, 1, 2, ..., 5536`. -/
theorem initialValues_tetranacci :
    (List.range 18).map (generalizedFib 4) =
      [0, 0, 0, 1, 1, 2, 4, 8, 15, 29, 56, 108, 208, 401, 773, 1490, 2872, 5536] := by
  have h0 : generalizedFib 4 0 = 0 := generalizedFib_of_lt (by omega) (by omega)
  have h1 : generalizedFib 4 1 = 0 := generalizedFib_of_lt (by omega) (by omega)
  have h2 : generalizedFib 4 2 = 0 := generalizedFib_of_lt (by omega) (by omega)
  have h3 : generalizedFib 4 3 = 1 := generalizedFib_pred (by omega)
  have h4 : generalizedFib 4 4 = 1 := by rw [generalizedFib_four_rec 0, h3, h2, h1, h0]
  have h5 : generalizedFib 4 5 = 2 := by rw [generalizedFib_four_rec 1, h4, h3, h2, h1]
  have h6 : generalizedFib 4 6 = 4 := by rw [generalizedFib_four_rec 2, h5, h4, h3, h2]
  have h7 : generalizedFib 4 7 = 8 := by rw [generalizedFib_four_rec 3, h6, h5, h4, h3]
  have h8 : generalizedFib 4 8 = 15 := by rw [generalizedFib_four_rec 4, h7, h6, h5, h4]
  have h9 : generalizedFib 4 9 = 29 := by rw [generalizedFib_four_rec 5, h8, h7, h6, h5]
  have h10 : generalizedFib 4 10 = 56 := by rw [generalizedFib_four_rec 6, h9, h8, h7, h6]
  have h11 : generalizedFib 4 11 = 108 := by rw [generalizedFib_four_rec 7, h10, h9, h8, h7]
  have h12 : generalizedFib 4 12 = 208 := by rw [generalizedFib_four_rec 8, h11, h10, h9, h8]
  have h13 : generalizedFib 4 13 = 401 := by rw [generalizedFib_four_rec 9, h12, h11, h10, h9]
  have h14 : generalizedFib 4 14 = 773 := by rw [generalizedFib_four_rec 10, h13, h12, h11, h10]
  have h15 : generalizedFib 4 15 = 1490 := by rw [generalizedFib_four_rec 11, h14, h13, h12, h11]
  have h16 : generalizedFib 4 16 = 2872 := by rw [generalizedFib_four_rec 12, h15, h14, h13, h12]
  have h17 : generalizedFib 4 17 = 5536 := by rw [generalizedFib_four_rec 13, h16, h15, h14, h13]
  simp [List.range_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17]

/-- First 18 values of `generalizedFib 5` (Pentanacci): `0, 0, 0, 0, 1, 1, 2, ..., 3525`. -/
theorem initialValues_pentanacci :
    (List.range 18).map (generalizedFib 5) =
      [0, 0, 0, 0, 1, 1, 2, 4, 8, 16, 31, 61, 120, 236, 464, 912, 1793, 3525] := by
  have h0 : generalizedFib 5 0 = 0 := generalizedFib_of_lt (by omega) (by omega)
  have h1 : generalizedFib 5 1 = 0 := generalizedFib_of_lt (by omega) (by omega)
  have h2 : generalizedFib 5 2 = 0 := generalizedFib_of_lt (by omega) (by omega)
  have h3 : generalizedFib 5 3 = 0 := generalizedFib_of_lt (by omega) (by omega)
  have h4 : generalizedFib 5 4 = 1 := generalizedFib_pred (by omega)
  have h5 : generalizedFib 5 5 = 1 := by rw [generalizedFib_five_rec 0, h4, h3, h2, h1, h0]
  have h6 : generalizedFib 5 6 = 2 := by rw [generalizedFib_five_rec 1, h5, h4, h3, h2, h1]
  have h7 : generalizedFib 5 7 = 4 := by rw [generalizedFib_five_rec 2, h6, h5, h4, h3, h2]
  have h8 : generalizedFib 5 8 = 8 := by rw [generalizedFib_five_rec 3, h7, h6, h5, h4, h3]
  have h9 : generalizedFib 5 9 = 16 := by rw [generalizedFib_five_rec 4, h8, h7, h6, h5, h4]
  have h10 : generalizedFib 5 10 = 31 := by rw [generalizedFib_five_rec 5, h9, h8, h7, h6, h5]
  have h11 : generalizedFib 5 11 = 61 := by rw [generalizedFib_five_rec 6, h10, h9, h8, h7, h6]
  have h12 : generalizedFib 5 12 = 120 := by rw [generalizedFib_five_rec 7, h11, h10, h9, h8, h7]
  have h13 : generalizedFib 5 13 = 236 := by rw [generalizedFib_five_rec 8, h12, h11, h10, h9, h8]
  have h14 : generalizedFib 5 14 = 464 := by rw [generalizedFib_five_rec 9, h13, h12, h11, h10, h9]
  have h15 : generalizedFib 5 15 = 912 := by
    rw [generalizedFib_five_rec 10, h14, h13, h12, h11, h10]
  have h16 : generalizedFib 5 16 = 1793 := by
    rw [generalizedFib_five_rec 11, h15, h14, h13, h12, h11]
  have h17 : generalizedFib 5 17 = 3525 := by
    rw [generalizedFib_five_rec 12, h16, h15, h14, h13, h12]
  simp [List.range_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17]

/-- First 18 values of `generalizedFib 6` (Hexanacci): `0, 0, 0, 0, 0, 1, 1, 2, ..., 1936`. -/
theorem initialValues_hexanacci :
    (List.range 18).map (generalizedFib 6) =
      [0, 0, 0, 0, 0, 1, 1, 2, 4, 8, 16, 32, 63, 125, 248, 492, 976, 1936] := by
  have h0 : generalizedFib 6 0 = 0 := generalizedFib_of_lt (by omega) (by omega)
  have h1 : generalizedFib 6 1 = 0 := generalizedFib_of_lt (by omega) (by omega)
  have h2 : generalizedFib 6 2 = 0 := generalizedFib_of_lt (by omega) (by omega)
  have h3 : generalizedFib 6 3 = 0 := generalizedFib_of_lt (by omega) (by omega)
  have h4 : generalizedFib 6 4 = 0 := generalizedFib_of_lt (by omega) (by omega)
  have h5 : generalizedFib 6 5 = 1 := generalizedFib_pred (by omega)
  have h6 : generalizedFib 6 6 = 1 := by rw [generalizedFib_six_rec 0, h5, h4, h3, h2, h1, h0]
  have h7 : generalizedFib 6 7 = 2 := by rw [generalizedFib_six_rec 1, h6, h5, h4, h3, h2, h1]
  have h8 : generalizedFib 6 8 = 4 := by rw [generalizedFib_six_rec 2, h7, h6, h5, h4, h3, h2]
  have h9 : generalizedFib 6 9 = 8 := by rw [generalizedFib_six_rec 3, h8, h7, h6, h5, h4, h3]
  have h10 : generalizedFib 6 10 = 16 := by rw [generalizedFib_six_rec 4, h9, h8, h7, h6, h5, h4]
  have h11 : generalizedFib 6 11 = 32 := by rw [generalizedFib_six_rec 5, h10, h9, h8, h7, h6, h5]
  have h12 : generalizedFib 6 12 = 63 := by rw [generalizedFib_six_rec 6, h11, h10, h9, h8, h7, h6]
  have h13 : generalizedFib 6 13 = 125 := by
    rw [generalizedFib_six_rec 7, h12, h11, h10, h9, h8, h7]
  have h14 : generalizedFib 6 14 = 248 := by
    rw [generalizedFib_six_rec 8, h13, h12, h11, h10, h9, h8]
  have h15 : generalizedFib 6 15 = 492 := by
    rw [generalizedFib_six_rec 9, h14, h13, h12, h11, h10, h9]
  have h16 : generalizedFib 6 16 = 976 := by
    rw [generalizedFib_six_rec 10, h15, h14, h13, h12, h11, h10]
  have h17 : generalizedFib 6 17 = 1936 := by
    rw [generalizedFib_six_rec 11, h16, h15, h14, h13, h12, h11]
  simp [List.range_succ, h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15,
    h16, h17]

/-- Formal power series generating function identity for `generalizedFib k`:
`(1 - ∑ j ∈ Finset.Icc 1 k, X ^ j) * PowerSeries.mk (fun n ↦ (generalizedFib k n : ℚ))`
equals `X ^ (k - 1)`. -/
theorem denom_mul_powerSeries_generalizedFib {k : ℕ} (hk : 2 ≤ k) :
    (1 - ∑ j ∈ Finset.Icc 1 k, (PowerSeries.X : ℚ⟦X⟧) ^ j) *
        PowerSeries.mk (fun n ↦ (generalizedFib k n : ℚ)) =
      (PowerSeries.X : ℚ⟦X⟧) ^ (k - 1) := by
  ext m
  rw [sub_mul, one_mul, Finset.sum_mul, map_sub, map_sum, PowerSeries.coeff_mk,
    PowerSeries.coeff_X_pow]
  have hterm : ∀ j ∈ Finset.Icc 1 k,
      PowerSeries.coeff m ((PowerSeries.X : ℚ⟦X⟧) ^ j *
        PowerSeries.mk (fun n ↦ (generalizedFib k n : ℚ))) =
        if j ≤ m then (generalizedFib k (m - j) : ℚ) else 0 := by
    intro j _
    rw [mul_comm, PowerSeries.coeff_mul_X_pow']
    split_ifs with hjm
    · rw [PowerSeries.coeff_mk]
    · rfl
  rw [Finset.sum_congr rfl hterm]
  by_cases hm_lt : m < k - 1
  · have hm_ne : m ≠ k - 1 := by omega
    rw [ite_eq_right hm_ne, generalizedFib_of_lt hk hm_lt, Nat.cast_zero, zero_sub, neg_eq_zero]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with hjm
    · rw [generalizedFib_of_lt hk (by omega), Nat.cast_zero]
    · rfl
  · by_cases hm_eq : m = k - 1
    · rw [ite_eq_left hm_eq, hm_eq, generalizedFib_pred hk, Nat.cast_one]
      have hzero :
          ∑ j ∈ Finset.Icc 1 k,
            (if j ≤ k - 1 then (generalizedFib k (k - 1 - j) : ℚ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun j hj ↦ ?_
        have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
        split_ifs with hjk
        · rw [generalizedFib_of_lt hk (by omega), Nat.cast_zero]
        · rfl
      rw [hzero, sub_zero]
    · have hm_ge : k ≤ m := by omega
      rw [ite_eq_right hm_eq, generalizedFib_rec hk hm_ge, Nat.cast_sum]
      have hsub :
          ∑ j ∈ Finset.Icc 1 k, (if j ≤ m then (generalizedFib k (m - j) : ℚ) else 0) =
            ∑ j ∈ Finset.Icc 1 k, (generalizedFib k (m - j) : ℚ) := by
        refine Finset.sum_congr rfl fun j hj ↦ ?_
        have hjk : j ≤ k := (Finset.mem_Icc.mp hj).2
        exact ite_eq_left (hjk.trans hm_ge)
      rw [hsub, sub_self]

end Papers.arxiv_2609_25106
