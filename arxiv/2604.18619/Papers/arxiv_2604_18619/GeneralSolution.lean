module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rethna Pulikkoonattu, "The Apple Pear
   Basket Problem: A Combinatorial Exploration", arXiv:2604.18619 (v1),
   https://arxiv.org/abs/2604.18619v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_18619.Basic
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Order.Bounds.Defs
public import Mathlib.Order.ConditionallyCompleteLattice.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# General Solution, Perfect Values, and the Prime Barrier

This module formalizes Sections 3 and 4 of *The Apple–Pear Basket Problem: A Combinatorial
Exploration* (`arXiv:2604.18619v1`):

1. **Theorem 2 (`thm:general`, General Solution)**: For every positive integer `N`, `nMax N` is
   both a valid basket count and the largest element of
   `{d ∈ ℤ⁺ : d ∣ N ∧ (d : ℝ) ≤ (1 + √(1 + 8N)) / 2}`, realizing the maximum valid basket count.
2. **Perfect Values (`sec:perfect`, Definition 3)**: Characterization of perfect values
   `N = n(n - 1) / 2` with `n ∣ N` as the positive even-indexed triangular numbers
   `N = m(2m + 1)` (`n = 2m + 1` odd), proof that `nMax N = n`, `basketEfficiency N = 1`, and
   uniqueness of the pear set `{0, 1, ..., n - 1}`.
3. **The Prime Barrier (`sec:primes`)**: Evaluation at primes `p = 2` (`nMax 2 = 2`), `p = 3`
   (`nMax 3 = 3`, perfect), and proof that every prime `p ≥ 5` exceeds `pearBound p` and satisfies
   `nMax p = 1`.
4. **Basket-Packing Efficiency**: Strict positivity `0 < basketEfficiency N`, upper bound
   `basketEfficiency N ≤ 1`, and characterization
   `basketEfficiency N = 1 ↔ IsPerfectBasketNumber N`.

## Main declarations

- `Papers.arxiv_2604_18619.nMax_isValidBasketCount` and
  `Papers.arxiv_2604_18619.le_nMax_of_isValidBasketCount`: optimality of `nMax N`
- `Papers.arxiv_2604_18619.isGreatest_validBasketCount_nMax`: `nMax N` is the maximum valid
  basket count for `1 ≤ N`
- `Papers.arxiv_2604_18619.isGreatest_divisor_le_pearBound_nMax` and
  `Papers.arxiv_2604_18619.nMax_eq_sSup`: Theorem 2 (`thm:general`)
- `Papers.arxiv_2604_18619.dvd_triangular_iff_odd` and
  `Papers.arxiv_2604_18619.isPerfectBasketNumber_iff_exists_odd`: classification of perfect
  values (`sec:perfect`)
- `Papers.arxiv_2604_18619.nMax_of_odd_triangular` and
  `Papers.arxiv_2604_18619.unique_pearSet_of_odd_triangular`: tightness and uniqueness at
  perfect values
- `Papers.arxiv_2604_18619.gt_pearBound_of_five_le` and
  `Papers.arxiv_2604_18619.nMax_prime_eq_one`: the Prime Barrier (`sec:primes`) for `p ≥ 5`
- `Papers.arxiv_2604_18619.basketEfficiency_pos`,
  `Papers.arxiv_2604_18619.basketEfficiency_le_one`, and
  `Papers.arxiv_2604_18619.basketEfficiency_eq_one_iff_isPerfect`: efficiency bounds

## Source correspondence

- `basket_problem_nature.tex`, Section 3:
  General Solution for `n_max`
- `basket_problem_nature.tex`, Section 4.1 (`\label{sec:perfect}`,
  Definition 3): Perfect values and even-indexed triangular numbers
- `basket_problem_nature.tex`, Section 4.2:
  The Prime Barrier for primes `p ≥ 5`
- `basket_problem_nature.tex`, Section 4.3: Efficiency ratio
  `n_max / pearBound`

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_18619

open Finset

/-! ### Theorem 2 (`thm:general`): General Solution -/

/-- For every `N ≥ 1`, `1` lies in the filtered divisor set defining `nMax N`, so `1 ≤ nMax N`. -/
theorem one_le_nMax {N : ℕ} (hN : 1 ≤ N) : 1 ≤ nMax N := by
  have hmem : 1 ∈ (Nat.divisors N).filter fun d ↦ d * (d - 1) / 2 ≤ N := by
    rw [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨one_dvd N, by omega⟩, by simp⟩
  exact Finset.le_sup (f := id) hmem

/-- For every `N ≥ 1`, `nMax N` belongs to the filtered divisor set defining `nMax N`. -/
theorem nMax_mem_filtered_divisors {N : ℕ} (hN : 1 ≤ N) :
    nMax N ∈ (Nat.divisors N).filter fun d ↦ d * (d - 1) / 2 ≤ N := by
  let S := (Nat.divisors N).filter fun d ↦ d * (d - 1) / 2 ≤ N
  have hne : S.Nonempty := by
    refine ⟨1, ?_⟩
    rw [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨one_dvd N, by omega⟩, by simp⟩
  have hmax : S.max' hne = nMax N := by
    apply le_antisymm
    · exact Finset.le_sup (f := id) (Finset.max'_mem S hne)
    · exact Finset.sup_le fun d hd ↦ Finset.le_max' S d hd
  rw [← hmax]
  exact Finset.max'_mem S hne

/-- `nMax N` divides `N` for every `N ≥ 1`. -/
theorem nMax_dvd {N : ℕ} (hN : 1 ≤ N) : nMax N ∣ N := by
  have hmem := Finset.mem_filter.mp (nMax_mem_filtered_divisors hN)
  exact (Nat.mem_divisors.mp hmem.1).1

/-- `nMax N` satisfies the triangular pear bound `nMax N * (nMax N - 1) / 2 ≤ N` for `N ≥ 1`. -/
theorem nMax_triangular_le {N : ℕ} (hN : 1 ≤ N) :
    nMax N * (nMax N - 1) / 2 ≤ N :=
  (Finset.mem_filter.mp (nMax_mem_filtered_divisors hN)).2

/-- `nMax N` satisfies `(nMax N : ℝ) ≤ pearBound N` for `N ≥ 1`. -/
theorem nMax_le_pearBound {N : ℕ} (hN : 1 ≤ N) :
    (nMax N : ℝ) ≤ pearBound N :=
  (triangular_le_iff_le_pearBound (nMax N) N).mp (nMax_triangular_le hN)

/-- For every `N ≥ 1`, `nMax N` is a valid basket count. -/
theorem nMax_isValidBasketCount {N : ℕ} (hN : 1 ≤ N) :
    IsValidBasketCount N (nMax N) :=
  (isValidBasketCount_iff_dvd_and_triangular N (nMax N)).mpr
    ⟨one_le_nMax hN, nMax_dvd hN, nMax_triangular_le hN⟩

/-- Every valid basket count `n` for `N ≥ 1` satisfies `n ≤ nMax N`. -/
theorem le_nMax_of_isValidBasketCount {N n : ℕ} (hN : 1 ≤ N) (h : IsValidBasketCount N n) :
    n ≤ nMax N := by
  obtain ⟨_, hdvd, htri⟩ := (isValidBasketCount_iff_dvd_and_triangular N n).mp h
  have hmem : n ∈ (Nat.divisors N).filter fun d ↦ d * (d - 1) / 2 ≤ N := by
    rw [Finset.mem_filter, Nat.mem_divisors]
    exact ⟨⟨hdvd, by omega⟩, htri⟩
  exact Finset.le_sup (f := id) hmem

/-- `nMax N` is the greatest valid basket count for `N ≥ 1`. -/
theorem isGreatest_validBasketCount_nMax {N : ℕ} (hN : 1 ≤ N) :
    IsGreatest {n : ℕ | IsValidBasketCount N n} (nMax N) :=
  ⟨nMax_isValidBasketCount hN, fun _ hn ↦ le_nMax_of_isValidBasketCount hN hn⟩

/-- Theorem 2 (`thm:general`): `nMax N` is the greatest element of
`{d : ℕ | 0 < d ∧ d ∣ N ∧ (d : ℝ) ≤ (1 + √(1 + 8N)) / 2}` for `N ≥ 1`. -/
theorem isGreatest_divisor_le_pearBound_nMax {N : ℕ} (hN : 1 ≤ N) :
    IsGreatest {d : ℕ | 0 < d ∧ d ∣ N ∧ (d : ℝ) ≤ pearBound N} (nMax N) := by
  refine ⟨⟨one_le_nMax hN, nMax_dvd hN, nMax_le_pearBound hN⟩, ?_⟩
  rintro d ⟨hdpos, hdvd, hbound⟩
  exact le_nMax_of_isValidBasketCount hN
    ((isValidBasketCount_iff_dvd_and_le_pearBound N d).mpr ⟨hdpos, hdvd, hbound⟩)

/-- Theorem 2 (`thm:general`) in supremum form: for every `N ≥ 1`,
`nMax N = sSup {d : ℕ | 0 < d ∧ d ∣ N ∧ (d : ℝ) ≤ (1 + √(1 + 8N)) / 2}`. -/
theorem nMax_eq_sSup {N : ℕ} (hN : 1 ≤ N) :
    nMax N = sSup {d : ℕ | 0 < d ∧ d ∣ N ∧ (d : ℝ) ≤ pearBound N} :=
  (isGreatest_divisor_le_pearBound_nMax hN).csSup_eq.symm

/-! ### Section 4.1 (`sec:perfect`): Perfect Values -/

/-- For `1 ≤ n`, `n` divides the triangular number `n(n - 1) / 2` if and only if `n` is odd. -/
theorem dvd_triangular_iff_odd {n : ℕ} (hn : 1 ≤ n) :
    n ∣ n * (n - 1) / 2 ↔ Odd n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  constructor
  · rintro ⟨q, hq⟩
    have hev : Even ((k + 1) * k) := by
      simpa [Nat.add_sub_cancel] using Nat.even_mul_pred_self (k + 1)
    obtain ⟨m, hm⟩ := hev
    have hdiv2 : (k + 1) * k = 2 * ((k + 1) * q) := by omega
    have hmul : (k + 1) * (2 * q) = (k + 1) * k := by linarith
    have h2q : 2 * q = k := Nat.mul_left_cancel (by omega) hmul
    exact ⟨q, by omega⟩
  · rintro ⟨q, hq⟩
    refine ⟨q, ?_⟩
    have hk : k = 2 * q := by omega
    have hmul : (k + 1) * k = 2 * ((k + 1) * q) := by
      calc (k + 1) * k = (k + 1) * (2 * q) := by rw [hk]
        _ = 2 * ((k + 1) * q) := by ring
    omega

/-- When `n` is odd, `(n(n - 1) / 2) / n = (n - 1) / 2`. -/
theorem triangular_div_self_of_odd {n : ℕ} (hodd : Odd n) :
    n * (n - 1) / 2 / n = (n - 1) / 2 := by
  obtain ⟨k, rfl⟩ := hodd
  simp only [Nat.add_sub_cancel]
  have hmul : (2 * k + 1) * (2 * k) / 2 = (2 * k + 1) * k := by
    have : (2 * k + 1) * (2 * k) = 2 * ((2 * k + 1) * k) := by ring
    omega
  rw [hmul, Nat.mul_div_cancel_left k (by omega)]
  omega

/-- Classification of positive perfect values (`sec:perfect`): `N ≥ 1` is perfect if and only if
`N = (2m + 1)(2m) / 2` (equivalently `N = m(2m + 1)`) for some `m ≥ 1`. -/
theorem isPerfectBasketNumber_iff_exists_odd {N : ℕ} (hN : 1 ≤ N) :
    IsPerfectBasketNumber N ↔ ∃ m ≥ 1, N = (2 * m + 1) * (2 * m) / 2 := by
  constructor
  · rintro ⟨_, n, hn, htri, hdvd⟩
    rw [htri] at hdvd
    obtain ⟨m, rfl⟩ := (dvd_triangular_iff_odd hn).mp hdvd
    have hm : 1 ≤ m := by
      cases m with
      | zero => simp at htri; omega
      | succ k => omega
    refine ⟨m, hm, ?_⟩
    simpa [Nat.add_sub_cancel] using htri
  · rintro ⟨m, hm, rfl⟩
    refine ⟨by omega, 2 * m + 1, by omega, by simp, ?_⟩
    simpa [Nat.add_sub_cancel] using
      (dvd_triangular_iff_odd (n := 2 * m + 1) (by omega)).mpr ⟨m, rfl⟩

/-- At any odd triangular number `N = n(n - 1) / 2` with `n ≥ 1` odd (`n ≥ 3` so `N ≥ 1`),
`nMax N = n`. -/
theorem nMax_of_odd_triangular {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    nMax (n * (n - 1) / 2) = n := by
  set N := n * (n - 1) / 2
  have hN : 1 ≤ N := by
    obtain ⟨k, rfl⟩ := hodd
    have hk : 1 ≤ k := by omega
    have hmul : (2 * k + 1) * (2 * k) = 2 * ((2 * k + 1) * k) := by ring
    have hpos : 1 ≤ (2 * k + 1) * k := Nat.mul_pos (by omega) hk
    simp only [N, Nat.add_sub_cancel]
    omega
  have hdvd : n ∣ N := (dvd_triangular_iff_odd (by omega)).mpr hodd
  apply le_antisymm
  · have htri := nMax_triangular_le hN
    have hev1 : Even (nMax N * (nMax N - 1)) := Nat.even_mul_pred_self (nMax N)
    have hev2 : Even (n * (n - 1)) := Nat.even_mul_pred_self n
    obtain ⟨a, ha⟩ := hev1
    obtain ⟨b, hb⟩ := hev2
    have hmul_le : nMax N * (nMax N - 1) ≤ n * (n - 1) := by omega
    by_contra hgt
    push Not at hgt
    have h1 : n ≤ nMax N - 1 := by omega
    have h2 : n - 1 ≤ nMax N - 1 := by omega
    have hprod : n * (n - 1) < nMax N * (nMax N - 1) :=
      Nat.mul_lt_mul_of_lt_of_le' hgt h2 (by omega)
    omega
  · exact le_nMax_of_isValidBasketCount hN
      ((isValidBasketCount_iff_dvd_and_triangular N n).mpr ⟨by omega, hdvd, le_rfl⟩)

/-- Uniqueness of the pear set at a perfect value `N = n(n - 1) / 2`: any `n`-element subset of `ℕ`
summing to `N` equals `Finset.range n`. -/
theorem unique_pearSet_of_odd_triangular {n : ℕ} {S : Finset ℕ}
    (hcard : S.card = n) (hsum : ∑ x ∈ S, x = n * (n - 1) / 2) :
    S = Finset.range n :=
  (sum_eq_triangular_iff_eq_range hcard).mp hsum

/-! ### Section 4.3: Basket-Packing Efficiency -/

/-- For every `N : ℕ`, `1 ≤ pearBound N` (hence `0 < pearBound N`). -/
theorem one_le_pearBound (N : ℕ) : (1 : ℝ) ≤ pearBound N := by
  rw [pearBound_def]
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (1 + 8 * (N : ℝ)) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + 8 * (N : ℝ)) :=
        Real.sqrt_le_sqrt (by linarith [Nat.cast_nonneg (α := ℝ) N])
  linarith

/-- For every `N ≥ 1`, `0 < basketEfficiency N`. -/
theorem basketEfficiency_pos {N : ℕ} (hN : 1 ≤ N) : 0 < basketEfficiency N := by
  rw [basketEfficiency_def]
  have hnum : (0 : ℝ) < (nMax N : ℝ) := Nat.cast_pos.mpr (by have := one_le_nMax hN; omega)
  have hden : (0 : ℝ) < pearBound N := lt_of_lt_of_le zero_lt_one (one_le_pearBound N)
  exact div_pos hnum hden

/-- For every `N ≥ 1`, `basketEfficiency N ≤ 1`. -/
theorem basketEfficiency_le_one {N : ℕ} (hN : 1 ≤ N) : basketEfficiency N ≤ 1 := by
  rw [basketEfficiency_def]
  have hden : (0 : ℝ) < pearBound N := lt_of_lt_of_le zero_lt_one (one_le_pearBound N)
  exact (div_le_one hden).mpr (nMax_le_pearBound hN)

/-- Characterization of perfection via efficiency: for `N ≥ 1`, `basketEfficiency N = 1` if and
only if `IsPerfectBasketNumber N`. -/
theorem basketEfficiency_eq_one_iff_isPerfect {N : ℕ} (hN : 1 ≤ N) :
    basketEfficiency N = 1 ↔ IsPerfectBasketNumber N := by
  rw [basketEfficiency_def]
  have hden : (0 : ℝ) < pearBound N := lt_of_lt_of_le zero_lt_one (one_le_pearBound N)
  rw [div_eq_one_iff_eq hden.ne']
  constructor
  · intro heq
    have htri : nMax N * (nMax N - 1) / 2 = N :=
      (triangular_eq_iff_eq_pearBound (one_le_nMax hN)).mpr heq
    exact ⟨hN, nMax N, one_le_nMax hN, htri.symm, nMax_dvd hN⟩
  · rintro ⟨_, n, hn, htri, hdvd⟩
    have hn3 : 3 ≤ n := by
      cases n with
      | zero => simp at htri; omega
      | succ k =>
        cases k with
        | zero => simp at htri; omega
        | succ m =>
          cases m with
          | zero => simp at htri; omega
          | succ r => omega
    have hodd : Odd n := (dvd_triangular_iff_odd hn).mp (htri ▸ hdvd)
    have hnmax : nMax N = n := by rw [htri]; exact nMax_of_odd_triangular hn3 hodd
    rw [hnmax]
    exact (triangular_eq_iff_eq_pearBound hn).mp htri.symm

/-! ### Section 4.2 (`sec:primes`): The Prime Barrier -/

/-- For `N = 2`, `nMax 2 = 2`. -/
theorem nMax_two : nMax 2 = 2 := by
  decide

/-- For `N = 3`, `nMax 3 = 3` and `3` is a perfect basket number. -/
theorem nMax_three : nMax 3 = 3 := by
  decide

/-- `3` is the smallest positive perfect basket number (`T_2 = 3`). -/
theorem isPerfectBasketNumber_three : IsPerfectBasketNumber 3 :=
  ⟨by omega, 3, by omega, by decide, dvd_refl 3⟩

/-- For every integer `p ≥ 5` (in particular every prime `p ≥ 5`), `p` strictly exceeds the pear
bound `(1 + √(1 + 8p)) / 2`. -/
theorem gt_pearBound_of_five_le {p : ℕ} (hp : 5 ≤ p) :
    pearBound p < (p : ℝ) := by
  rw [← not_le, ← triangular_le_iff_le_pearBound]
  have hev : Even (p * (p - 1)) := Nat.even_mul_pred_self p
  obtain ⟨m, hm⟩ := hev
  obtain ⟨k, rfl⟩ : ∃ k, p = k + 5 := ⟨p - 5, by omega⟩
  have hsub : k + 5 - 1 = k + 4 := by omega
  rw [hsub] at hm ⊢
  have hmul : (k + 5) * (k + 4) = k * k + 9 * k + 20 := by ring
  omega

/-- The Prime Barrier (`sec:primes`): for every prime `p ≥ 5`, `nMax p = 1`. -/
theorem nMax_prime_eq_one {p : ℕ} (hprime : Nat.Prime p) (hp : 5 ≤ p) :
    nMax p = 1 := by
  apply le_antisymm
  · have hdvd : nMax p ∣ p := nMax_dvd (by omega)
    rcases hprime.eq_one_or_self_of_dvd (nMax p) hdvd with h1 | heq
    · omega
    · exfalso
      have hle : (nMax p : ℝ) ≤ pearBound p := nMax_le_pearBound (by omega)
      rw [heq] at hle
      linarith [gt_pearBound_of_five_le hp]
  · exact one_le_nMax (by omega)

/-- Efficiency at any prime `p ≥ 5` equals `2 / (1 + √(1 + 8p))`. -/
theorem basketEfficiency_prime {p : ℕ} (hprime : Nat.Prime p) (hp : 5 ≤ p) :
    basketEfficiency p = 2 / (1 + Real.sqrt (1 + 8 * (p : ℝ))) := by
  rw [basketEfficiency_def, nMax_prime_eq_one hprime hp, pearBound_def]
  push_cast
  field_simp

end Papers.arxiv_2604_18619
