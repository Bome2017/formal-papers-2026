module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Mantovanelli, "Quadratic Reduction
   and Classical Multiple-Index Fibonacci-Lucas Identities", arXiv:2603.19343 (v2),
   https://arxiv.org/abs/2603.19343. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LinearRecurrence.Lucas
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.RingTheory.Polynomial.Dickson

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Data.Int.Cast.Lemmas

/-!
# Companion Lucas Sequence, Dickson Polynomials of the First Kind, and Explicit Formula

This module formalizes the companion sequence `Q_m(T, D) = LinearRecurrence.lucasV T D m` from
Section 3 ("Lucas, Dickson, and Chebyshev polynomials") of Marco Mantovanelli's paper
*Quadratic Reduction and Classical Multiple-Index Fibonacci--Lucas Identities*
(`arXiv:2603.19343v2`).

## Main definitions

* `Papers.«arxiv-2603.19343».universalLucasV`: the universal companion polynomial sequence
  `Q_m(T, D) ∈ ℤ[T, D]` (`MvPolynomial (Fin 2) ℤ`) defined by
  `LinearRecurrence.lucasV (MvPolynomial.X 0) (MvPolynomial.X 1)`.

## Main results

* `Papers.«arxiv-2603.19343».map_lucasV`: ring homomorphisms commute with `LinearRecurrence.lucasV`.
* `Papers.«arxiv-2603.19343».lucasV_eq_sub_of_one_le`: Eq. (10),
  `Q_m(t, d) = t * P_m(t, d) - 2 * d * P_{m - 1}(t, d)` for `m ≥ 1`.
* `Papers.«arxiv-2603.19343».lucasV_eq_dickson_one` and
  `Papers.«arxiv-2603.19343».lucasV_X_C_eq_dickson_one`: identification of `LinearRecurrence.lucasV`
  with the Dickson polynomial of the first kind `Polynomial.dickson 1`.
* `Papers.«arxiv-2603.19343».lucasV_choose_mul_identity`,
  `Papers.«arxiv-2603.19343».lucasV_sub_dvd_mul_choose`, and
  `Papers.«arxiv-2603.19343».lucasV_coeff_div_eq`: integer-coefficient identity
  `(m / (m - i)) * Nat.choose (m - i) i =`
  `Nat.choose (m - 1 - i) i + 2 * Nat.choose (m - 1 - i) (i - 1)`.
* `Papers.«arxiv-2603.19343».lucasV_eq_sum_of_one_le`,
  `Papers.«arxiv-2603.19343».lucasV_eq_sum_choose_of_one_le`, and
  `Papers.«arxiv-2603.19343».lucasV_eq_sum_field_of_one_le`: explicit summation formula Eq. (11)
  over arbitrary commutative rings and characteristic-zero fields.
* `Papers.«arxiv-2603.19343».eval₂_universalLucasV`,
  `Papers.«arxiv-2603.19343».universalLucasV_eq_sub_of_one_le`,
  `Papers.«arxiv-2603.19343».universalLucasV_eq_dickson_one`, and
  `Papers.«arxiv-2603.19343».universalLucasV_eq_sum`: universal bivariate identities in `ℤ[T, D]`.

## Source correspondence

* `main.tex` (Section 3, lines 195-225):
  * Eq. (9) (`eq:Qrec`, lines 196-200): `LinearRecurrence.lucasV`, `universalLucasV_zero`,
    `universalLucasV_one`, `universalLucasV_add_two`.
  * Dickson identification (lines 201-202): `lucasV_eq_dickson_one`, `lucasV_X_C_eq_dickson_one`.
  * Eq. (10) (`eq:QP`, lines 203-206): `lucasV_eq_sub_of_one_le`.
  * Eq. (11) (`eq:Qexplicit`, lines 208-214) and integrality identity (lines 215-224):
    `lucasV_choose_mul_identity`, `lucasV_sub_dvd_mul_choose`, `lucasV_coeff_div_eq`,
    `lucasV_eq_sum_choose_of_one_le`, `lucasV_eq_sum_of_one_le`, `lucasV_eq_sum_field_of_one_le`.
-/

public section

namespace Papers.arxiv_2603_19343

open LinearRecurrence Finset

section CompanionLucas

variable {R : Type*} [CommRing R]

/-- Ring homomorphisms commute with `LinearRecurrence.lucasV`. -/
theorem map_lucasV {S : Type*} [CommRing S] (f : R →+* S) (t d : R) (m : ℕ) :
    f (lucasV t d m) = lucasV (f t) (f d) m := by
  induction m using Nat.twoStepInduction with
  | zero =>
    rw [lucasV_zero, lucasV_zero]
    exact map_ofNat f 2
  | one => simp
  | more m ih0 ih1 =>
    rw [lucasV_add_two, map_sub, map_mul, map_mul, ih0, ih1, lucasV_add_two]

/-- Relation between the companion Lucas sequence `Q_m(t, d) = lucasV t d m` and `P_m(t, d)`
for every `m ≥ 1`: `lucasV t d m = t * lucasU t d m - 2 * d * lucasU t d (m - 1)`. -/
theorem lucasV_eq_sub_of_one_le (t d : R) {m : ℕ} (hm : 1 ≤ m) :
    lucasV t d m = t * lucasU t d m - 2 * d * lucasU t d (m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  simpa [Nat.add_sub_cancel] using lucasV_succ_eq t d k

/-- Evaluation of the first-kind Dickson polynomial `Polynomial.dickson 1 d m` at `t` equals
`LinearRecurrence.lucasV t d m` over any commutative ring `R`. -/
theorem lucasV_eq_dickson_one (t d : R) (m : ℕ) :
    lucasV t d m = (Polynomial.dickson 1 d m).eval t := by
  induction m using Nat.twoStepInduction with
  | zero =>
    rw [lucasV_zero, Polynomial.dickson_zero]
    simp only [Nat.cast_one, Polynomial.eval_sub, Polynomial.eval_ofNat, Polynomial.eval_one]
    norm_num
  | one => simp
  | more m ih0 ih1 =>
    rw [lucasV_add_two, ih0, ih1, Polynomial.dickson_add_two]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]

/-- Exact univariate polynomial identity in `R[X]`:
`lucasV X (C d) m = Polynomial.dickson 1 d m`. -/
theorem lucasV_X_C_eq_dickson_one (d : R) (m : ℕ) :
    lucasV (Polynomial.X : Polynomial R) (Polynomial.C d) m = Polynomial.dickson 1 d m := by
  induction m using Nat.twoStepInduction with
  | zero =>
    rw [lucasV_zero, Polynomial.dickson_zero]
    norm_num
  | one => simp
  | more m ih0 ih1 =>
    rw [lucasV_add_two, Polynomial.dickson_add_two, ih0, ih1]

end CompanionLucas

section CoefficientIdentity

/-- Cleared-denominator binomial identity for the coefficients in Eq. (11):
for `1 ≤ m`, `1 ≤ i`, and `2 * i ≤ m`,
`(m - i) * ((m - 1 - i).choose i + 2 * (m - 1 - i).choose (i - 1)) = m * (m - i).choose i`. -/
theorem lucasV_choose_mul_identity {m i : ℕ} (hm : 1 ≤ m) (hi1 : 1 ≤ i) (hi2 : 2 * i ≤ m) :
    (m - i) * ((m - 1 - i).choose i + 2 * (m - 1 - i).choose (i - 1)) =
      m * (m - i).choose i := by
  set a := m - 1 - i
  set j := i - 1
  have ha : m - i = a + 1 := by omega
  have hi : i = j + 1 := by omega
  have hm' : m = a + j + 2 := by omega
  rw [ha, hi, hm']
  have h1 : (a + 1) * a.choose j = (a + 1).choose (j + 1) * (j + 1) :=
    Nat.add_one_mul_choose_eq a j
  have h2 : a.choose (j + 1) + a.choose j = (a + 1).choose (j + 1) := by
    rw [add_comm]
    exact (Nat.choose_succ_succ a j).symm
  calc
    (a + 1) * (a.choose (j + 1) + 2 * a.choose j)
      = (a + 1) * (a.choose (j + 1) + a.choose j) + (a + 1) * a.choose j := by ring
    _ = (a + 1) * (a + 1).choose (j + 1) + (a + 1).choose (j + 1) * (j + 1) := by rw [h2, h1]
    _ = (a + j + 2) * (a + 1).choose (j + 1) := by ring

/-- Exact divisibility of the Eq. (11) numerator `m * (m - i).choose i` by `m - i` for all
`1 ≤ m` and `i ≤ m / 2`. -/
theorem lucasV_sub_dvd_mul_choose {m i : ℕ} (hm : 1 ≤ m) (hi : i ≤ m / 2) :
    (m - i) ∣ m * (m - i).choose i := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp
  · have hi2 : 2 * i ≤ m := by omega
    exact ⟨_, (lucasV_choose_mul_identity hm hi0 hi2).symm⟩

/-- Exact natural-number quotient for the Eq. (11) coefficient `m * (m - i).choose i / (m - i)`. -/
theorem lucasV_coeff_div_eq {m i : ℕ} (hm : 1 ≤ m) (hi : i ≤ m / 2) :
    m * (m - i).choose i / (m - i) =
      if i = 0 then 1 else (m - 1 - i).choose i + 2 * (m - 1 - i).choose (i - 1) := by
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · simp only [↓reduceIte, Nat.sub_zero, Nat.choose_zero_right, mul_one]
    exact Nat.div_self hm
  · have hi2 : 2 * i ≤ m := by omega
    have hpos : 0 < m - i := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hi0.ne',
      ← lucasV_choose_mul_identity hm hi0 hi2, Nat.mul_div_right _ hpos]

end CoefficientIdentity

section ExplicitFormula

variable {R : Type*} [CommRing R]

private def lucasUTerm (t d : R) (n i : ℕ) : R :=
  ((n - i).choose i : R) * t ^ (n - 2 * i) * (-d) ^ i

private lemma lucasUTerm_eq_zero_of_gt (t d : R) {n i : ℕ} (hi : n / 2 < i) :
    lucasUTerm t d n i = 0 := by
  have hlt : n - i < i := by omega
  simp [lucasUTerm, Nat.choose_eq_zero_of_lt hlt]

private lemma sum_lucasUTerm_eq (t d : R) (n N : ℕ) (hN : n / 2 + 1 ≤ N) :
    ∑ i ∈ range N, lucasUTerm t d n i = ∑ i ∈ range (n / 2 + 1), lucasUTerm t d n i := by
  symm
  refine sum_subset (range_mono hN) fun i hi hnot ↦ ?_
  rw [mem_range] at hi hnot
  exact lucasUTerm_eq_zero_of_gt t d (by omega)

private lemma lucasUTerm_step (t d : R) (n j : ℕ) (hj : 2 * (j + 1) ≤ n + 2) :
    lucasUTerm t d (n + 2) (j + 1) =
      t * lucasUTerm t d (n + 1) (j + 1) + (-d) * lucasUTerm t d n j := by
  by_cases hlt : 2 * (j + 1) ≤ n + 1
  · have h1 : n + 2 - 2 * (j + 1) = (n + 1 - 2 * (j + 1)) + 1 := by omega
    have h2 : n - 2 * j = n + 2 - 2 * (j + 1) := by omega
    have h3 : n + 1 - (j + 1) = n - j := by omega
    have h4 : n + 2 - (j + 1) = (n - j) + 1 := by omega
    simp only [lucasUTerm]
    have ht : t * (((n + 1 - (j + 1)).choose (j + 1) : R) *
        t ^ (n + 1 - 2 * (j + 1)) * (-d) ^ (j + 1)) =
        ((n - j).choose (j + 1) : R) * t ^ (n + 2 - 2 * (j + 1)) * (-d) ^ (j + 1) := by
      rw [h3, h1, pow_succ']
      ring
    have hd : (-d) * (((n - j).choose j : R) * t ^ (n - 2 * j) * (-d) ^ j) =
        ((n - j).choose j : R) * t ^ (n + 2 - 2 * (j + 1)) * (-d) ^ (j + 1) := by
      rw [h2, pow_succ']
      ring
    rw [ht, hd, h4, ← add_mul, ← add_mul, ← Nat.cast_add, add_comm ((n - j).choose (j + 1)),
      ← Nat.choose_succ_succ]
  · have heq : 2 * (j + 1) = n + 2 := by omega
    have hzero : n + 1 - (j + 1) < j + 1 := by omega
    have hpow : n - 2 * j = 0 := by omega
    have hpow' : n + 2 - 2 * (j + 1) = 0 := by omega
    have hc1 : n - j = j := by omega
    have hc2 : n + 2 - (j + 1) = j + 1 := by omega
    simp only [lucasUTerm, Nat.choose_eq_zero_of_lt hzero, Nat.cast_zero, zero_mul, mul_zero,
      zero_add, hpow, hpow', hc1, hc2, Nat.choose_self, Nat.cast_one, one_mul, pow_zero, mul_one,
      pow_succ']

private def lucasUBinomialSum (t d : R) (n : ℕ) : R :=
  ∑ i ∈ range (n / 2 + 1), lucasUTerm t d n i

private lemma lucasUBinomialSum_add_two (t d : R) (n : ℕ) :
    lucasUBinomialSum t d (n + 2) =
      t * lucasUBinomialSum t d (n + 1) - d * lucasUBinomialSum t d n := by
  let M := (n + 2) / 2
  have hlhs : lucasUBinomialSum t d (n + 2) =
      t ^ (n + 2) + ∑ j ∈ range M, lucasUTerm t d (n + 2) (j + 1) := by
    rw [lucasUBinomialSum, show (n + 2) / 2 = M from rfl, sum_range_succ']
    simp only [lucasUTerm, mul_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
      pow_zero, mul_one]
    rw [add_comm]
  have ht : t * lucasUBinomialSum t d (n + 1) =
      t ^ (n + 2) + ∑ j ∈ range M, t * lucasUTerm t d (n + 1) (j + 1) := by
    rw [lucasUBinomialSum, ← sum_lucasUTerm_eq t d (n + 1) (M + 1) (by omega), mul_sum,
      sum_range_succ']
    simp only [lucasUTerm, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, pow_zero,
      mul_one, mul_zero]
    rw [add_comm, ← pow_succ']
  have hd : (-d) * lucasUBinomialSum t d n =
      ∑ j ∈ range M, (-d) * lucasUTerm t d n j := by
    rw [lucasUBinomialSum, ← sum_lucasUTerm_eq t d n (M + 1) (by omega), mul_sum,
      sum_range_succ]
    have hzero : lucasUTerm t d n M = 0 := lucasUTerm_eq_zero_of_gt t d (by omega)
    simp [hzero]
  rw [sub_eq_add_neg, ← neg_mul, hlhs, ht, hd, add_assoc]
  congr 1
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [mem_range] at hj
  exact lucasUTerm_step t d n j (by omega)

private lemma lucasU_eq_sum_of_one_le_aux (t d : R) {m : ℕ} (hm : 1 ≤ m) :
    lucasU t d m = ∑ i ∈ range ((m - 1) / 2 + 1), lucasUTerm t d (m - 1) i := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  clear hm
  suffices h : lucasU t d (n + 1) = lucasUBinomialSum t d n by
    simpa [lucasUBinomialSum] using h
  induction n using Nat.twoStepInduction with
  | zero => simp [lucasUBinomialSum, lucasUTerm]
  | one => simp [lucasUBinomialSum, lucasUTerm]
  | more n ih0 ih1 =>
    rw [show n + 2 + 1 = (n + 1) + 2 from rfl, lucasU_add_two, ih1, ih0,
      lucasUBinomialSum_add_two]

/-- Explicit binomial expansion of the companion Lucas sequence `Q_m(t, d) = lucasV t d m` for
`m ≥ 1` in terms of `((m - 1 - i).choose i + 2 * (m - 1 - i).choose (i - 1))`. -/
theorem lucasV_eq_sum_choose_of_one_le (t d : R) {m : ℕ} (hm : 1 ≤ m) :
    lucasV t d m = t ^ m +
      ∑ i ∈ Icc 1 (m / 2),
        (((m - 1 - i).choose i + 2 * (m - 1 - i).choose (i - 1) : ℕ) : R) *
          t ^ (m - 2 * i) * (-d) ^ i := by
  rcases Nat.eq_or_lt_of_le hm with rfl | hm2
  · simp
  · rw [lucasV_eq_sub_of_one_le t d hm, lucasU_eq_sum_of_one_le_aux t d hm,
      lucasU_eq_sum_of_one_le_aux t d (by omega : 1 ≤ m - 1)]
    have hm_sub : m - 1 - 1 = m - 2 := by omega
    have hdiv : (m - 2) / 2 + 1 = m / 2 := by omega
    rw [hm_sub, hdiv, ← sum_lucasUTerm_eq t d (m - 1) (m / 2 + 1) (by omega),
      sub_eq_add_neg, mul_sum, sum_range_succ']
    have h0 : t * lucasUTerm t d (m - 1) 0 = t ^ m := by
      simp only [lucasUTerm, mul_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one,
        one_mul, pow_zero, mul_one]
      rw [← pow_succ', show m - 1 + 1 = m by omega]
    have hneg : -(2 * d * ∑ i ∈ range (m / 2), lucasUTerm t d (m - 2) i) =
        ∑ i ∈ range (m / 2), 2 * (-d) * lucasUTerm t d (m - 2) i := by
      rw [show -(2 * d * ∑ i ∈ range (m / 2), lucasUTerm t d (m - 2) i) =
          (2 * (-d)) * ∑ i ∈ range (m / 2), lucasUTerm t d (m - 2) i by ring, mul_sum]
    rw [h0, add_comm _ (t ^ m), hneg, add_assoc]
    congr 1
    have hicc :
        ∑ i ∈ Icc 1 (m / 2),
          (((m - 1 - i).choose i + 2 * (m - 1 - i).choose (i - 1) : ℕ) : R) *
            t ^ (m - 2 * i) * (-d) ^ i =
          ∑ j ∈ range (m / 2),
            (((m - 1 - (j + 1)).choose (j + 1) + 2 * (m - 1 - (j + 1)).choose j : ℕ) : R) *
              t ^ (m - 2 * (j + 1)) * (-d) ^ (j + 1) := by
      rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [add_comm 1 j, Nat.add_sub_cancel]
    rw [hicc, ← sum_add_distrib]
    refine sum_congr rfl fun j hj ↦ ?_
    rw [mem_range] at hj
    have hc2 : m - 2 - j = m - 1 - (j + 1) := by omega
    have hpow2 : m - 2 - 2 * j = m - 2 * (j + 1) := by omega
    have hd_term : 2 * (-d) * lucasUTerm t d (m - 2) j =
        ((2 * (m - 1 - (j + 1)).choose j : ℕ) : R) * t ^ (m - 2 * (j + 1)) * (-d) ^ (j + 1) := by
      simp only [lucasUTerm, hc2, hpow2, Nat.cast_mul, Nat.cast_ofNat, pow_succ']
      ring
    have ht_term : t * lucasUTerm t d (m - 1) (j + 1) =
        (((m - 1 - (j + 1)).choose (j + 1) : ℕ) : R) *
          t ^ (m - 2 * (j + 1)) * (-d) ^ (j + 1) := by
      by_cases hlt : 2 * (j + 1) ≤ m - 1
      · have hpow1 : m - 1 - 2 * (j + 1) + 1 = m - 2 * (j + 1) := by omega
        simp only [lucasUTerm]
        calc
          t * (((m - 1 - (j + 1)).choose (j + 1) : R) *
              t ^ (m - 1 - 2 * (j + 1)) * (-d) ^ (j + 1))
            = (((m - 1 - (j + 1)).choose (j + 1) : ℕ) : R) *
                (t ^ (m - 1 - 2 * (j + 1)) * t) * (-d) ^ (j + 1) := by ring
          _ = (((m - 1 - (j + 1)).choose (j + 1) : ℕ) : R) *
                t ^ (m - 2 * (j + 1)) * (-d) ^ (j + 1) := by rw [← pow_succ, hpow1]
      · have hlt' : m - 1 - (j + 1) < j + 1 := by omega
        simp [lucasUTerm, Nat.choose_eq_zero_of_lt hlt']
    rw [ht_term, hd_term, Nat.cast_add, add_mul, add_mul]

/-- Explicit Eq. (11) formula over an arbitrary commutative ring `R` using the exact integer
quotients `m * (m - i).choose i / (m - i)`. -/
theorem lucasV_eq_sum_of_one_le (t d : R) {m : ℕ} (hm : 1 ≤ m) :
    lucasV t d m =
      ∑ i ∈ range (m / 2 + 1),
        (((m * (m - i).choose i) / (m - i) : ℕ) : R) * t ^ (m - 2 * i) * (-d) ^ i := by
  rw [lucasV_eq_sum_choose_of_one_le t d hm, sum_range_succ', add_comm]
  have h0 : (((m * (m - 0).choose 0) / (m - 0) : ℕ) : R) * t ^ (m - 2 * 0) * (-d) ^ 0 =
      t ^ m := by
    rw [lucasV_coeff_div_eq hm (Nat.zero_le _), ite_eq_left_iff.mpr fun h ↦ absurd rfl h]
    simp
  rw [h0]
  congr 1
  rw [← Finset.Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  simp only [Nat.add_sub_cancel]
  refine sum_congr rfl fun j hj ↦ ?_
  rw [mem_range] at hj
  have hlt : j + 1 ≤ m / 2 := by omega
  rw [add_comm 1 j, lucasV_coeff_div_eq hm hlt,
    ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.succ_ne_zero j)]

/-- Classical characteristic-zero field form of Eq. (11):
`Q_m(t, d) = ∑ i ∈ range (m / 2 + 1),`
`(m / (m - i)) * (m - i).choose i * t ^ (m - 2 * i) * (-d) ^ i`. -/
theorem lucasV_eq_sum_field_of_one_le {K : Type*} [Field K] [CharZero K] (t d : K) {m : ℕ}
    (hm : 1 ≤ m) :
    lucasV t d m =
      ∑ i ∈ range (m / 2 + 1),
        ((m : K) / (m - i : K)) * ((m - i).choose i : K) * t ^ (m - 2 * i) * (-d) ^ i := by
  rw [lucasV_eq_sum_of_one_le t d hm]
  refine sum_congr rfl fun i hi ↦ ?_
  rw [mem_range] at hi
  have hi' : i ≤ m / 2 := by omega
  have hne : ((m - i : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsub : ((m - i : ℕ) : K) = (m : K) - (i : K) := Nat.cast_sub (by omega)
  have hne' : (m : K) - (i : K) ≠ 0 := hsub ▸ hne
  have hcast : (((m * (m - i).choose i) / (m - i) : ℕ) : K) =
      ((m : K) / (m - i : K)) * ((m - i).choose i : K) := by
    apply mul_right_cancel₀ hne
    have hdiv : (m * (m - i).choose i) / (m - i) * (m - i) = m * (m - i).choose i :=
      Nat.div_mul_cancel (lucasV_sub_dvd_mul_choose hm hi')
    calc
      (((m * (m - i).choose i) / (m - i) : ℕ) : K) * ((m - i : ℕ) : K)
        = ((((m * (m - i).choose i) / (m - i) * (m - i) : ℕ)) : K) := by rw [Nat.cast_mul]
      _ = ((m * (m - i).choose i : ℕ) : K) := by rw [hdiv]
      _ = (m : K) * ((m - i).choose i : K) := by rw [Nat.cast_mul]
      _ = ((m : K) / ((m : K) - (i : K))) * ((m - i).choose i : K) * ((m : K) - (i : K)) := by
          rw [mul_right_comm, div_mul_cancel₀ _ hne']
      _ = ((m : K) / (m - i : K)) * ((m - i).choose i : K) * ((m - i : ℕ) : K) := by
          rw [hsub]
  rw [hcast]

end ExplicitFormula

section UniversalPolynomial

open MvPolynomial

/-- The universal companion Lucas polynomial `Q_m(T, D) ∈ ℤ[T, D]` in `MvPolynomial (Fin 2) ℤ`,
where `T = MvPolynomial.X 0` and `D = MvPolynomial.X 1`. -/
noncomputable def universalLucasV : ℕ → MvPolynomial (Fin 2) ℤ :=
  lucasV (X 0) (X 1)

/-- Definitional unfolding of `universalLucasV`. -/
theorem universalLucasV_def :
    universalLucasV = lucasV (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) := by
  rfl

/-- Initial value `universalLucasV 0 = 2`. -/
@[simp]
theorem universalLucasV_zero : universalLucasV 0 = 2 := by
  exact lucasV_zero _ _

/-- Initial value `universalLucasV 1 = X 0`. -/
@[simp]
theorem universalLucasV_one : universalLucasV 1 = X 0 := by
  exact lucasV_one _ _

/-- Two-step recurrence for `universalLucasV`:
`universalLucasV (m + 2) = X 0 * universalLucasV (m + 1) - X 1 * universalLucasV m`. -/
@[simp]
theorem universalLucasV_add_two (m : ℕ) :
    universalLucasV (m + 2) = X 0 * universalLucasV (m + 1) - X 1 * universalLucasV m := by
  exact lucasV_add_two _ _ m

/-- Evaluating `universalLucasV m` at `(t, d)` in any commutative ring `R` yields
`LinearRecurrence.lucasV t d m`. -/
@[simp]
theorem eval₂_universalLucasV {R : Type*} [CommRing R] (t d : R) (m : ℕ) :
    eval₂ (Int.castRingHom R) ![t, d] (universalLucasV m) = lucasV t d m := by
  rw [universalLucasV_def, ← coe_eval₂Hom, map_lucasV]
  simp

/-- Universal companion relation Eq. (10) in `ℤ[T, D]`:
`universalLucasV m = X 0 * lucasU (X 0) (X 1) m - 2 * X 1 * lucasU (X 0) (X 1) (m - 1)`. -/
theorem universalLucasV_eq_sub_of_one_le {m : ℕ} (hm : 1 ≤ m) :
    universalLucasV m =
      X 0 * lucasU (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) m -
        2 * X 1 * lucasU (X 0 : MvPolynomial (Fin 2) ℤ) (X 1) (m - 1) := by
  exact lucasV_eq_sub_of_one_le (X 0) (X 1) hm

/-- Identification of `universalLucasV m` with the first-kind Dickson polynomial
`Polynomial.dickson 1 (X 1)` evaluated at `X 0`. -/
theorem universalLucasV_eq_dickson_one (m : ℕ) :
    universalLucasV m =
      (Polynomial.dickson 1 (X 1 : MvPolynomial (Fin 2) ℤ) m).eval (X 0) := by
  exact lucasV_eq_dickson_one (X 0) (X 1) m

/-- Explicit integer-coefficient expansion Eq. (11) for `universalLucasV m ∈ ℤ[T, D]` (`m ≥ 1`). -/
theorem universalLucasV_eq_sum {m : ℕ} (hm : 1 ≤ m) :
    universalLucasV m =
      ∑ i ∈ range (m / 2 + 1),
        (((m * (m - i).choose i) / (m - i) : ℕ) : MvPolynomial (Fin 2) ℤ) *
          (X 0 : MvPolynomial (Fin 2) ℤ) ^ (m - 2 * i) *
          (-(X 1 : MvPolynomial (Fin 2) ℤ)) ^ i := by
  exact lucasV_eq_sum_of_one_le (X 0) (X 1) hm

end UniversalPolynomial

section Witnesses

/-- Non-degenerate concrete integer witness checking `lucasV (3 : ℤ) (-2) 4 = 161` directly, via
the explicit sum formula `lucasV_eq_sum_of_one_le`, via the first-kind Dickson polynomial, and
via `universalLucasV`. -/
theorem lucasV_int_witness :
    lucasV (3 : ℤ) (-2) 4 = 161 ∧
      (∑ i ∈ range (4 / 2 + 1),
        (((4 * (4 - i).choose i) / (4 - i) : ℕ) : ℤ) * 3 ^ (4 - 2 * i) * (-(-2 : ℤ)) ^ i) =
          161 ∧
      (Polynomial.dickson 1 (-2 : ℤ) 4).eval 3 = 161 ∧
      MvPolynomial.eval₂ (Int.castRingHom ℤ) ![3, -2] (universalLucasV 4) = 161 := by
  have hsum : lucasV (3 : ℤ) (-2) 4 =
      ∑ i ∈ range (4 / 2 + 1),
        (((4 * (4 - i).choose i) / (4 - i) : ℕ) : ℤ) * 3 ^ (4 - 2 * i) * (-(-2 : ℤ)) ^ i :=
    lucasV_eq_sum_of_one_le 3 (-2) (by decide)
  have hdick : lucasV (3 : ℤ) (-2) 4 = (Polynomial.dickson 1 (-2 : ℤ) 4).eval 3 :=
    lucasV_eq_dickson_one 3 (-2) 4
  have huniv : MvPolynomial.eval₂ (Int.castRingHom ℤ) ![3, -2] (universalLucasV 4) =
      lucasV (3 : ℤ) (-2) 4 :=
    eval₂_universalLucasV 3 (-2) 4
  have hval : lucasV (3 : ℤ) (-2) 4 = 161 := by
    simp only [lucasV_add_two, lucasV_one, lucasV_zero]
    norm_num
  exact ⟨hval, hsum.symm.trans hval, hdick.symm.trans hval, huniv.trans hval⟩

/-- Non-degenerate rational-field witness checking `lucasV (3 : ℚ) 2 5 = 33` and the field sum
formula `lucasV_eq_sum_field_of_one_le`. -/
theorem lucasV_rat_field_witness :
    lucasV (3 : ℚ) 2 5 = 33 ∧
      (∑ i ∈ range (5 / 2 + 1),
        ((5 : ℚ) / (5 - i : ℚ)) * ((5 - i).choose i : ℚ) * 3 ^ (5 - 2 * i) * (-2 : ℚ) ^ i) =
          33 := by
  have hsum := lucasV_eq_sum_field_of_one_le (3 : ℚ) 2 (m := 5) (by decide)
  have hval : lucasV (3 : ℚ) 2 5 = 33 := by
    simp only [lucasV_add_two, lucasV_one, lucasV_zero]
    norm_num
  exact ⟨hval, hsum.symm.trans hval⟩

end Witnesses

end Papers.arxiv_2603_19343
