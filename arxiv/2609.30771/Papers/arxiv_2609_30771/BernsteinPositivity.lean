module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John M. Campbell, "Pinch's conjecture on
   $a$-convexity", arXiv:2609.30771, https://arxiv.org/abs/2609.30771. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Bernstein
public import Papers.arxiv_2609_30771.Preliminaries

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.Compact

/-!
# Bernstein Positivity and Membership in Pinch's Polynomial Family $D(X)$

This module establishes the linear independence and monomial expansion identities for Bernstein
basis polynomials over characteristic-zero fields, proves the uniform large-degree positivity
lemma for real polynomials positive on $(0, 1)$ and nonnegative at $\{0, 1\}$, and deduces
membership in Pinch's polynomial set $D(X)$ for integer polynomials mapping $(0, 1)$ into $(0, 1)$
and $\{0, 1\}$ into $\{0, 1\}$.

## Main declarations

* `Papers.arxiv_2609_30771.bernsteinPolynomial_linearIndependent`,
  `Papers.arxiv_2609_30771.bernsteinPolynomial_linearIndependent_real`,
  `Papers.arxiv_2609_30771.eq_of_sum_C_mul_bernsteinPolynomial_eq`: linear independence of
  `bernsteinPolynomial K n` over any characteristic-zero field `K` (and in particular `ℝ`), and
  uniqueness of Bernstein expansion coefficients.
* `Papers.arxiv_2609_30771.X_pow_eq_sum_bernstein_monomial`,
  `Papers.arxiv_2609_30771.X_pow_eq_sum_bernsteinPolynomial`,
  `Papers.arxiv_2609_30771.eq_sum_bernsteinPolynomial_of_natDegree_le`: explicit degree-$m$
  Bernstein representations of monomials $X^j$ ($j \le m$) and polynomials of degree at most $m$.
* `Papers.arxiv_2609_30771.exists_bernstein_nonneg_of_pos_on_Ioo`,
  `Papers.arxiv_2609_30771.bernstein_coeff_nonneg_of_pos_on_Ioo`: for any $R \in \mathbb{R}[X]$
  with $R > 0$ on $(0, 1)$ and $R(0), R(1) \ge 0$, all degree-$n$ Bernstein coefficients of $R$ are
  nonnegative for sufficiently large $n$.
* `Papers.arxiv_2609_30771.mem_dPoly_of_eval_Ioo`: if $P \in \mathbb{Z}[X]$ satisfies
  $P(0), P(1) \in \{0, 1\}$ and $P(x) \in (0, 1)$ for all $x \in (0, 1)$, then $P \in D(X)$.

## Source correspondence

* `aconvexityV94.tex` (`arXiv:2609.30771`):
  - Section 2 (`\eqref{displayBernstein}`): `bernsteinPolynomial_linearIndependent_real`,
    `eq_sum_bernsteinPolynomial_of_natDegree_le`.
  - Section 2: `exists_bernstein_nonneg_of_pos_on_Ioo`,
    `bernstein_coeff_nonneg_of_pos_on_Ioo`.
  - Section 2: `mem_dPoly_of_eval_Ioo`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_30771

open Polynomial

section BernsteinBasis

private lemma bernsteinPolynomial_linearIndependent_aux (K : Type*) [Field K] [CharZero K]
    (n k : ℕ) (h : k ≤ n + 1) :
    LinearIndependent K fun ν : Fin k ↦ bernsteinPolynomial K n ν := by
  induction k with
  | zero => exact linearIndependent_empty_type
  | succ k ih =>
    apply linearIndependent_finSucc'.mpr
    refine ⟨ih (Nat.le_of_lt h), ?_⟩
    clear ih
    simp only [Nat.add_le_add_iff_right] at h
    simp only [Fin.val_last, Fin.init_def]
    dsimp
    apply Submodule.notMem_span_of_apply_notMem_span_image
      (@Polynomial.derivative K _ ^ (n - k))
    simp only [not_exists, not_and, Submodule.mem_map, Submodule.span_image _]
    intro p hp
    apply_fun Polynomial.eval (1 : K)
    simp only [pow_apply_eq_iterate]
    suffices (Polynomial.derivative^[n - k] p).eval 1 = 0 by
      rw [this]
      exact (bernsteinPolynomial.iterate_derivative_at_1_ne_zero K n k h).symm
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
    · simp only [Set.mem_range, forall_exists_index, forall_apply_eq_imp_iff]
      rintro ⟨a, ha⟩
      dsimp only
      exact bernsteinPolynomial.iterate_derivative_at_1_eq_zero_of_lt K n
        ((tsub_lt_tsub_iff_left_of_le h).mpr ha)
    · simp
    · intro x y _ _ hx hy
      simp [hx, hy]
    · intro a x _ hx
      simp [hx]

/-- The degree-`n` Bernstein basis polynomials are linearly independent over any field `K` of
characteristic zero. -/
theorem bernsteinPolynomial_linearIndependent (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    LinearIndependent K fun k : Fin (n + 1) ↦ bernsteinPolynomial K n k :=
  bernsteinPolynomial_linearIndependent_aux K n (n + 1) le_rfl

/-- The degree-`n` Bernstein basis polynomials are linearly independent over `ℝ`. -/
theorem bernsteinPolynomial_linearIndependent_real (n : ℕ) :
    LinearIndependent ℝ fun k : Fin (n + 1) ↦ bernsteinPolynomial ℝ n k :=
  bernsteinPolynomial_linearIndependent ℝ n

/-- Coefficients of a linear combination of `bernsteinPolynomial K n` over a characteristic-zero
field `K` are uniquely determined. -/
theorem eq_of_sum_C_mul_bernsteinPolynomial_eq {K : Type*} [Field K] [CharZero K] {n : ℕ}
    {a b : Fin (n + 1) → K}
    (h : ∑ k : Fin (n + 1), Polynomial.C (a k) * bernsteinPolynomial K n k =
      ∑ k : Fin (n + 1), Polynomial.C (b k) * bernsteinPolynomial K n k) :
    ∀ k, a k = b k := by
  have hdiff : ∑ k : Fin (n + 1), (a k - b k) • bernsteinPolynomial K n k = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib, Polynomial.smul_eq_C_mul, sub_eq_zero]
    exact h
  have hzero := (linearIndependent_iff'.mp (bernsteinPolynomial_linearIndependent K n))
    Finset.univ (fun k ↦ a k - b k) hdiff
  intro k
  exact sub_eq_zero.mp (hzero k (Finset.mem_univ k))

/-- Explicit expansion of `X ^ j` in the Bernstein monomial basis `X ^ k * (1 - X) ^ (m - k)` over
any commutative ring `R` for `j ≤ m`. -/
theorem X_pow_eq_sum_bernstein_monomial (R : Type*) [CommRing R] {j m : ℕ} (hjm : j ≤ m) :
    (Polynomial.X : R[X]) ^ j =
      ∑ k : Fin (m + 1),
        (if j ≤ (k : ℕ) then ((m - j).choose ((k : ℕ) - j) : R[X]) else 0) *
          Polynomial.X ^ (k : ℕ) * (1 - Polynomial.X) ^ (m - (k : ℕ)) := by
  have h1 : (Polynomial.X : R[X]) ^ j =
      Polynomial.X ^ j * (Polynomial.X + (1 - Polynomial.X)) ^ (m - j) := by
    rw [add_sub_cancel, one_pow, mul_one]
  rw [h1, add_pow, Finset.mul_sum]
  have hleft :
      ∑ i ∈ Finset.range (m - j + 1),
          Polynomial.X ^ j *
            (Polynomial.X ^ i * (1 - Polynomial.X) ^ (m - j - i) *
              ((m - j).choose i : R[X])) =
        ∑ i ∈ Finset.range (m - j + 1),
          ((m - j).choose i : R[X]) * Polynomial.X ^ (j + i) *
            (1 - Polynomial.X) ^ (m - (j + i)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show m - j - i = m - (j + i) by omega, pow_add]
    ring
  rw [hleft, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦
    (if j ≤ k then ((m - j).choose (k - j) : R[X]) else 0) *
      Polynomial.X ^ k * (1 - Polynomial.X) ^ (m - k))]
  have hfilter :
      ∑ k ∈ Finset.range (m + 1),
          (if j ≤ k then ((m - j).choose (k - j) : R[X]) else 0) *
            Polynomial.X ^ k * (1 - Polynomial.X) ^ (m - k) =
        ∑ k ∈ (Finset.range (m + 1)).filter (fun k ↦ j ≤ k),
          ((m - j).choose (k - j) : R[X]) *
            Polynomial.X ^ k * (1 - Polynomial.X) ^ (m - k) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    split_ifs with hk
    · rfl
    · simp
  rw [hfilter]
  refine Finset.sum_bij (fun i _ ↦ j + i) ?_ ?_ ?_ ?_
  · intro i hi
    have him : i < m - j + 1 := Finset.mem_range.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), Nat.le_add_right j i⟩
  · intro i₁ _ i₂ _ heq
    omega
  · intro k hk
    rcases Finset.mem_filter.mp hk with ⟨hkm, hjk⟩
    have hkm' : k < m + 1 := Finset.mem_range.mp hkm
    exact ⟨k - j, Finset.mem_range.mpr (by omega), by omega⟩
  · intro i _
    rw [Nat.add_sub_cancel_left]

/-- Explicit expansion of `X ^ j` in the degree-`m` Bernstein basis over any characteristic-zero
field `K` for `j ≤ m`. -/
theorem X_pow_eq_sum_bernsteinPolynomial (K : Type*) [Field K] [CharZero K] {j m : ℕ}
    (hjm : j ≤ m) :
    (Polynomial.X : K[X]) ^ j =
      ∑ k : Fin (m + 1),
        Polynomial.C (((k : ℕ).choose j : K) / (m.choose j : K)) * bernsteinPolynomial K m k := by
  have hmul :
      (m.choose j : K[X]) * (Polynomial.X : K[X]) ^ j =
        ∑ k : Fin (m + 1), ((k : ℕ).choose j : K[X]) * bernsteinPolynomial K m k := by
    rw [X_pow_eq_sum_bernstein_monomial K hjm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hjk : j ≤ (k : ℕ)
    · rw [ite_eq_left hjk]
      have hch : m.choose (k : ℕ) * (k : ℕ).choose j = m.choose j * (m - j).choose ((k : ℕ) - j) :=
        Nat.choose_mul hjk
      have hchK : (m.choose (k : ℕ) : K[X]) * ((k : ℕ).choose j : K[X]) =
          (m.choose j : K[X]) * ((m - j).choose ((k : ℕ) - j) : K[X]) := by
        exact_mod_cast hch
      simp only [bernsteinPolynomial]
      calc
        (m.choose j : K[X]) *
            (((m - j).choose ((k : ℕ) - j) : K[X]) * Polynomial.X ^ (k : ℕ) *
              (1 - Polynomial.X) ^ (m - (k : ℕ)))
            = ((m.choose j : K[X]) * ((m - j).choose ((k : ℕ) - j) : K[X])) *
                Polynomial.X ^ (k : ℕ) * (1 - Polynomial.X) ^ (m - (k : ℕ)) := by ring
        _ = ((m.choose (k : ℕ) : K[X]) * ((k : ℕ).choose j : K[X])) *
                Polynomial.X ^ (k : ℕ) * (1 - Polynomial.X) ^ (m - (k : ℕ)) := by rw [← hchK]
        _ = ((k : ℕ).choose j : K[X]) *
              ((m.choose (k : ℕ) : K[X]) * Polynomial.X ^ (k : ℕ) *
                (1 - Polynomial.X) ^ (m - (k : ℕ))) := by ring
    · have hkj : (k : ℕ) < j := Nat.lt_of_not_ge hjk
      rw [ite_eq_right hjk, Nat.choose_eq_zero_of_lt hkj]
      simp
  have hmne : (m.choose j : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hjm).ne'
  have hmul' := congrArg (fun p : K[X] ↦ Polynomial.C (m.choose j : K)⁻¹ * p) hmul
  rw [← mul_assoc, show (m.choose j : K[X]) = Polynomial.C (m.choose j : K) by simp,
    ← Polynomial.C_mul, inv_mul_cancel₀ hmne, map_one, one_mul, Finset.mul_sum] at hmul'
  rw [hmul']
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← mul_assoc, show ((k : ℕ).choose j : K[X]) = Polynomial.C ((k : ℕ).choose j : K) by simp,
    ← Polynomial.C_mul, inv_mul_eq_div]

/-- Explicit degree-`m` Bernstein basis expansion of any polynomial `p : K[X]` with
`p.natDegree ≤ m` over a characteristic-zero field `K`. -/
theorem eq_sum_bernsteinPolynomial_of_natDegree_le (K : Type*) [Field K] [CharZero K]
    {p : K[X]} {m : ℕ} (hdeg : p.natDegree ≤ m) :
    p = ∑ k : Fin (m + 1),
      Polynomial.C (∑ j ∈ Finset.range (p.natDegree + 1),
        p.coeff j * (((k : ℕ).choose j : K) / (m.choose j : K))) *
          bernsteinPolynomial K m k := by
  conv_lhs => rw [p.as_sum_range_C_mul_X_pow]
  have hswap :
      ∑ j ∈ Finset.range (p.natDegree + 1),
          Polynomial.C (p.coeff j) * (Polynomial.X : K[X]) ^ j =
        ∑ j ∈ Finset.range (p.natDegree + 1), ∑ k : Fin (m + 1),
          Polynomial.C (p.coeff j * (((k : ℕ).choose j : K) / (m.choose j : K))) *
            bernsteinPolynomial K m k := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j ≤ m := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hdeg
    rw [X_pow_eq_sum_bernsteinPolynomial K hjm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← mul_assoc, ← Polynomial.C_mul]
  rw [hswap, Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_sum, Finset.sum_mul]

end BernsteinBasis

section BernsteinPositivity

private lemma telescoping_prod_abs_sub_le {ι : Type*} (s : Finset ι)
    (a b : ι → ℝ) (ha : ∀ i ∈ s, a i ∈ Set.Icc (0 : ℝ) 1)
    (hb : ∀ i ∈ s, b i ∈ Set.Icc (0 : ℝ) 1) :
    |∏ i ∈ s, a i - ∏ i ∈ s, b i| ≤ ∑ i ∈ s, |a i - b i| := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hai : a i ∈ Set.Icc (0 : ℝ) 1 := ha i (Finset.mem_insert_self i s)
    have hbi : b i ∈ Set.Icc (0 : ℝ) 1 := hb i (Finset.mem_insert_self i s)
    have has : ∀ x ∈ s, a x ∈ Set.Icc (0 : ℝ) 1 := fun x hx ↦ ha x (Finset.mem_insert_of_mem hx)
    have hbs : ∀ x ∈ s, b x ∈ Set.Icc (0 : ℝ) 1 := fun x hx ↦ hb x (Finset.mem_insert_of_mem hx)
    have hpa0 : 0 ≤ ∏ x ∈ s, a x := Finset.prod_nonneg fun x hx ↦ (has x hx).1
    have hpa1 : ∏ x ∈ s, a x ≤ 1 :=
      Finset.prod_le_one₀ (fun x hx ↦ (has x hx).1) fun x hx ↦ (has x hx).2
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    have hid : a i * ∏ x ∈ s, a x - b i * ∏ x ∈ s, b x =
        (a i - b i) * (∏ x ∈ s, a x) + b i * (∏ x ∈ s, a x - ∏ x ∈ s, b x) := by ring
    rw [hid]
    calc
      |(a i - b i) * (∏ x ∈ s, a x) + b i * (∏ x ∈ s, a x - ∏ x ∈ s, b x)|
          ≤ |(a i - b i) * (∏ x ∈ s, a x)| + |b i * (∏ x ∈ s, a x - ∏ x ∈ s, b x)| := abs_add_le _ _
      _ = |a i - b i| * |∏ x ∈ s, a x| + |b i| * |∏ x ∈ s, a x - ∏ x ∈ s, b x| := by
        rw [abs_mul, abs_mul]
      _ ≤ |a i - b i| * 1 + 1 * ∑ x ∈ s, |a x - b x| := by
        have hpa_abs : |∏ x ∈ s, a x| ≤ 1 := by rw [abs_of_nonneg hpa0]; exact hpa1
        have hbi_abs : |b i| ≤ 1 := by rw [abs_of_nonneg hbi.1]; exact hbi.2
        exact add_le_add
          (mul_le_mul_of_nonneg_left hpa_abs (abs_nonneg _))
          (mul_le_mul hbi_abs (ih has hbs) (abs_nonneg _) zero_le_one)
      _ = |a i - b i| + ∑ x ∈ s, |a x - b x| := by ring

private lemma cast_descFactorial_eq_prod_range {n j : ℕ} (hjn : j ≤ n) :
    (n.descFactorial j : ℝ) = ∏ ℓ ∈ Finset.range j, ((n : ℝ) - (ℓ : ℝ)) := by
  rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  refine Finset.prod_congr rfl fun ℓ hℓ ↦ ?_
  have hℓn : ℓ ≤ n := (Finset.mem_range.mp hℓ).le.trans hjn
  rw [Nat.cast_sub hℓn]

private lemma abs_choose_div_sub_pow_le {j m k : ℕ} (hm : max 1 (2 * j) ≤ m) (hk : k ≤ m) :
    |((k.choose j : ℝ) / (m.choose j : ℝ)) - ((k : ℝ) / m) ^ j| ≤
      (2 * (j : ℝ) ^ 2) / m := by
  have hm_pos : (0 : ℝ) < m := by
    have : 1 ≤ m := le_trans (le_max_left 1 (2 * j)) hm
    exact_mod_cast this
  rcases Nat.eq_zero_or_pos j with rfl | hj_pos
  · simp
  · have h2jm : 2 * j ≤ m := le_trans (le_max_right 1 (2 * j)) hm
    have hjm : j ≤ m := by omega
    by_cases hkj : k < j
    · rw [Nat.choose_eq_zero_of_lt hkj, Nat.cast_zero, zero_div, zero_sub, abs_neg]
      have hkm0 : 0 ≤ (k : ℝ) / m := by positivity
      have hkm1 : (k : ℝ) / m ≤ 1 := (div_le_one hm_pos).mpr (by exact_mod_cast hk)
      rw [abs_of_nonneg (pow_nonneg hkm0 j)]
      obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj_pos.ne'
      have hpow : ((k : ℝ) / m) ^ (j' + 1) ≤ (k : ℝ) / m := by
        rw [pow_succ']
        exact mul_le_of_le_one_right hkm0 (pow_le_one₀ hkm0 hkm1)
      have hkj_real : (k : ℝ) / m ≤ (j' + 1 : ℝ) / m := by
        gcongr
        exact_mod_cast hkj.le
      have hj_sq : (j' + 1 : ℝ) ≤ 2 * (j' + 1 : ℝ) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (j' + 1 : ℝ) := by exact_mod_cast hj_pos
        nlinarith
      calc
        ((k : ℝ) / m) ^ (j' + 1) ≤ (k : ℝ) / m := hpow
        _ ≤ ((j' + 1 : ℕ) : ℝ) / m := by simpa using hkj_real
        _ ≤ (2 * ((j' + 1 : ℕ) : ℝ) ^ 2) / m := by
          gcongr
          simpa using hj_sq
    · have hjk : j ≤ k := Nat.le_of_not_lt hkj
      have hfac_ne : (Nat.factorial j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hmj_ne : (m.choose j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hjm).ne'
      have hratio : (k.choose j : ℝ) / (m.choose j : ℝ) =
          ∏ ℓ ∈ Finset.range j, (((k : ℝ) - ℓ) / ((m : ℝ) - ℓ)) := by
        have h1 : (k.choose j : ℝ) * (Nat.factorial j : ℝ) = (k.descFactorial j : ℝ) := by
          exact_mod_cast (mul_comm _ _).trans (Nat.descFactorial_eq_factorial_mul_choose k j).symm
        have h2 : (m.choose j : ℝ) * (Nat.factorial j : ℝ) = (m.descFactorial j : ℝ) := by
          exact_mod_cast (mul_comm _ _).trans (Nat.descFactorial_eq_factorial_mul_choose m j).symm
        calc
          (k.choose j : ℝ) / (m.choose j : ℝ)
              = ((k.choose j : ℝ) * (Nat.factorial j : ℝ)) /
                  ((m.choose j : ℝ) * (Nat.factorial j : ℝ)) := by
            rw [mul_div_mul_right _ _ hfac_ne]
          _ = (k.descFactorial j : ℝ) / (m.descFactorial j : ℝ) := by rw [h1, h2]
          _ = (∏ ℓ ∈ Finset.range j, ((k : ℝ) - ℓ)) /
                (∏ ℓ ∈ Finset.range j, ((m : ℝ) - ℓ)) := by
            rw [cast_descFactorial_eq_prod_range hjk, cast_descFactorial_eq_prod_range hjm]
          _ = ∏ ℓ ∈ Finset.range j, (((k : ℝ) - ℓ) / ((m : ℝ) - ℓ)) := by
            rw [Finset.prod_div_distrib]
      have hpow_prod : ((k : ℝ) / m) ^ j = ∏ _ℓ ∈ Finset.range j, ((k : ℝ) / m) := by
        rw [Finset.prod_const, Finset.card_range]
      rw [hratio, hpow_prod]
      have ha_mem : ∀ ℓ ∈ Finset.range j,
          (((k : ℝ) - ℓ) / ((m : ℝ) - ℓ)) ∈ Set.Icc (0 : ℝ) 1 := by
        intro ℓ hℓ
        have hℓj : ℓ < j := Finset.mem_range.mp hℓ
        have hmℓ : 0 < (m : ℝ) - ℓ := by
          have : ℓ < m := hℓj.trans_le hjm
          have : (ℓ : ℝ) < (m : ℝ) := by exact_mod_cast this
          linarith
        refine ⟨div_nonneg ?_ hmℓ.le, (div_le_one hmℓ).mpr ?_⟩
        · have : (ℓ : ℝ) ≤ k := by exact_mod_cast (hℓj.le.trans hjk)
          linarith
        · have : (k : ℝ) ≤ m := by exact_mod_cast hk
          linarith
      have hb_mem : ∀ ℓ ∈ Finset.range j, ((k : ℝ) / m) ∈ Set.Icc (0 : ℝ) 1 := by
        intro _ _
        exact ⟨by positivity, (div_le_one hm_pos).mpr (by exact_mod_cast hk)⟩
      have htel := telescoping_prod_abs_sub_le (Finset.range j)
        (fun ℓ ↦ ((k : ℝ) - ℓ) / ((m : ℝ) - ℓ)) (fun _ ↦ (k : ℝ) / m) ha_mem hb_mem
      have hterm : ∀ ℓ ∈ Finset.range j,
          |(((k : ℝ) - ℓ) / ((m : ℝ) - ℓ)) - (k : ℝ) / m| ≤ (2 * (j : ℝ)) / m := by
        intro ℓ hℓ
        have hℓj : ℓ < j := Finset.mem_range.mp hℓ
        have hmℓ_half : (m : ℝ) / 2 ≤ (m : ℝ) - ℓ := by
          have : (2 * ℓ : ℝ) ≤ m := by exact_mod_cast (show 2 * ℓ ≤ m by omega)
          linarith
        have hmℓ_pos : 0 < (m : ℝ) - ℓ := by linarith
        have hmk_nonneg : 0 ≤ (m : ℝ) - k := by
          have : (k : ℝ) ≤ m := by exact_mod_cast hk
          linarith
        have hdiff : (((k : ℝ) - ℓ) / ((m : ℝ) - ℓ)) - (k : ℝ) / m =
            -(((ℓ : ℝ) * ((m : ℝ) - k)) / ((m : ℝ) * ((m : ℝ) - ℓ))) := by
          field_simp [hm_pos.ne', hmℓ_pos.ne']
          ring
        rw [hdiff, abs_neg, abs_of_nonneg (by positivity)]
        have hnum : (ℓ : ℝ) * ((m : ℝ) - k) ≤ (j : ℝ) * m := by
          have hℓj' : (ℓ : ℝ) ≤ j := by exact_mod_cast hℓj.le
          have hmkm : (m : ℝ) - k ≤ m := by linarith [show (0 : ℝ) ≤ k from Nat.cast_nonneg k]
          exact mul_le_mul hℓj' hmkm hmk_nonneg (Nat.cast_nonneg j)
        have hden : (m : ℝ) * ((m : ℝ) / 2) ≤ (m : ℝ) * ((m : ℝ) - ℓ) :=
          mul_le_mul_of_nonneg_left hmℓ_half hm_pos.le
        calc
          ((ℓ : ℝ) * ((m : ℝ) - k)) / ((m : ℝ) * ((m : ℝ) - ℓ))
              ≤ ((j : ℝ) * m) / ((m : ℝ) * ((m : ℝ) / 2)) :=
            div_le_div₀ (by positivity) hnum (by positivity) hden
          _ = (2 * (j : ℝ)) / m := by
            field_simp [hm_pos.ne']
      calc
        |∏ ℓ ∈ Finset.range j, (((k : ℝ) - ℓ) / ((m : ℝ) - ℓ)) -
            ∏ _ℓ ∈ Finset.range j, ((k : ℝ) / m)|
            ≤ ∑ ℓ ∈ Finset.range j, |(((k : ℝ) - ℓ) / ((m : ℝ) - ℓ)) - (k : ℝ) / m| := htel
        _ ≤ ∑ _ℓ ∈ Finset.range j, ((2 * (j : ℝ)) / m) := Finset.sum_le_sum hterm
        _ = (2 * (j : ℝ) ^ 2) / m := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          ring

private lemma exists_factorization_pos_on_Icc {R : ℝ[X]}
    (hpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < R.eval x)
    (h0 : 0 ≤ R.eval 0) (h1 : 0 ≤ R.eval 1) :
    ∃ r s : ℕ, ∃ H : ℝ[X],
      R = Polynomial.X ^ r * (1 - Polynomial.X) ^ s * H ∧
        ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < H.eval x := by
  have hR_half : 0 < R.eval (1 / 2 : ℝ) := hpos (1 / 2) ⟨by norm_num, by norm_num⟩
  have hR0 : R ≠ 0 := fun h ↦ by simp [h] at hR_half
  set r : ℕ := R.rootMultiplicity 0
  obtain ⟨Q, hRQ, hndvd0⟩ := R.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hR0 0
  simp only [map_zero, sub_zero] at hRQ hndvd0
  have hQ0 : Q ≠ 0 := by
    intro hq
    rw [hq, mul_zero] at hRQ
    exact hR0 hRQ
  have hQe0 : Q.eval 0 ≠ 0 := by
    intro hev
    have hroot : Q.IsRoot 0 := hev
    exact hndvd0 (by simpa using dvd_iff_isRoot.mpr hroot)
  set s : ℕ := Q.rootMultiplicity 1
  obtain ⟨H₀, hQH₀, hndvd1⟩ := Q.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hQ0 1
  simp only [map_one] at hQH₀ hndvd1
  let H : ℝ[X] := Polynomial.C ((-1 : ℝ) ^ s) * H₀
  have hQH : Q = (1 - Polynomial.X) ^ s * H := by
    have hneg : (Polynomial.X - 1 : ℝ[X]) ^ s =
        Polynomial.C ((-1 : ℝ) ^ s) * (1 - Polynomial.X) ^ s := by
      have h1 : (Polynomial.X - 1 : ℝ[X]) = (-1 : ℝ[X]) * (1 - Polynomial.X) := by ring
      rw [h1, mul_pow, show (-1 : ℝ[X]) = Polynomial.C (-1) by simp, ← Polynomial.C_pow]
    calc
      Q = (Polynomial.X - 1) ^ s * H₀ := hQH₀
      _ = Polynomial.C ((-1 : ℝ) ^ s) * (1 - Polynomial.X) ^ s * H₀ := by rw [hneg]
      _ = (1 - Polynomial.X) ^ s * (Polynomial.C ((-1 : ℝ) ^ s) * H₀) := by ring
  have hRH : R = Polynomial.X ^ r * (1 - Polynomial.X) ^ s * H := by
    rw [hRQ, hQH]
    ring
  have hHe0_ne : H.eval 0 ≠ 0 := by
    have hq : Q.eval 0 = H.eval 0 := by
      simp [hQH]
    rwa [← hq]
  have hHe1_ne : H.eval 1 ≠ 0 := by
    have hH₀1 : H₀.eval 1 ≠ 0 := by
      intro hev
      have hroot : H₀.IsRoot 1 := hev
      exact hndvd1 (by simpa using dvd_iff_isRoot.mpr hroot)
    simp only [H, eval_mul, eval_C]
    exact mul_ne_zero (pow_ne_zero s (by norm_num)) hH₀1
  have hHIoo : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < H.eval x := by
    intro x hx
    have hRx : R.eval x = x ^ r * (1 - x) ^ s * H.eval x := by
      simp [hRH]
    have hRx_pos : 0 < R.eval x := hpos x hx
    have hfac_pos : 0 < x ^ r * (1 - x) ^ s := by
      have hx0 : 0 < x := hx.1
      have hx1 : 0 < 1 - x := sub_pos.mpr hx.2
      positivity
    rw [hRx] at hRx_pos
    exact pos_of_mul_pos_right hRx_pos hfac_pos.le
  have hHe0_nonneg : 0 ≤ H.eval 0 := by
    by_cases hr : r = 0
    · have hR_at_0 : R.eval 0 = H.eval 0 := by simp [hRH, hr]
      rwa [← hR_at_0]
    · let u : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
      have hu_tend : Filter.Tendsto u Filter.atTop (nhds 0) := by
        have hbase : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) Filter.atTop (nhds 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have h' := hbase.comp (Filter.tendsto_add_atTop_nat 1)
        refine h'.congr fun k ↦ ?_
        dsimp [u]
        push_cast
        ring
      have hHu : Filter.Tendsto (fun k ↦ H.eval (u k)) Filter.atTop (nhds (H.eval 0)) :=
        H.continuous.continuousAt.tendsto.comp hu_tend
      refine ge_of_tendsto hHu (Filter.Eventually.of_forall fun k ↦ ?_)
      have huk : u k ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨by positivity, (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩
      exact (hHIoo (u k) huk).le
  have hHe1_nonneg : 0 ≤ H.eval 1 := by
    by_cases hs : s = 0
    · have hR_at_1 : R.eval 1 = H.eval 1 := by simp [hRH, hs]
      rwa [← hR_at_1]
    · let v : ℕ → ℝ := fun k ↦ 1 - 1 / ((k : ℝ) + 2)
      have hv_tend : Filter.Tendsto v Filter.atTop (nhds 1) := by
        have hu_tend : Filter.Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) Filter.atTop (nhds 0) := by
          have hbase : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1))
              Filter.atTop (nhds 0) := tendsto_one_div_add_atTop_nhds_zero_nat
          have h' := hbase.comp (Filter.tendsto_add_atTop_nat 1)
          refine h'.congr fun k ↦ ?_
          dsimp
          push_cast
          ring
        simpa [v] using tendsto_const_nhds.sub hu_tend
      have hHv : Filter.Tendsto (fun k ↦ H.eval (v k)) Filter.atTop (nhds (H.eval 1)) :=
        H.continuous.continuousAt.tendsto.comp hv_tend
      refine ge_of_tendsto hHv (Filter.Eventually.of_forall fun k ↦ ?_)
      have h1k : 0 < 1 / ((k : ℝ) + 2) := by positivity
      have h1k' : 1 / ((k : ℝ) + 2) < 1 :=
        (div_lt_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
      have hvk : v k ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      exact (hHIoo (v k) hvk).le
  have hHe0 : 0 < H.eval 0 := lt_of_le_of_ne hHe0_nonneg hHe0_ne.symm
  have hHe1 : 0 < H.eval 1 := lt_of_le_of_ne hHe1_nonneg hHe1_ne.symm
  refine ⟨r, s, H, hRH, fun x hx ↦ ?_⟩
  rcases lt_or_eq_of_le hx.1 with hx0 | rfl
  · rcases lt_or_eq_of_le hx.2 with hx1 | rfl
    · exact hHIoo x ⟨hx0, hx1⟩
    · exact hHe1
  · exact hHe0

/-- For any polynomial `R : ℝ[X]` that is strictly positive on `(0, 1)` and nonnegative at `0` and
`1`, there exist nonnegative degree-`n` Bernstein expansion coefficients for all sufficiently large
`n`. -/
theorem exists_bernstein_nonneg_of_pos_on_Ioo {R : ℝ[X]}
    (hpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < R.eval x)
    (h0 : 0 ≤ R.eval 0) (h1 : 0 ≤ R.eval 1) :
    ∀ᶠ n in Filter.atTop, ∃ c : Fin (n + 1) → ℝ, (∀ k, 0 ≤ c k) ∧
      R = ∑ k : Fin (n + 1), Polynomial.C (c k) * bernsteinPolynomial ℝ n k := by
  obtain ⟨r, s, H, hRH, hHpos⟩ := exists_factorization_pos_on_Icc hpos h0 h1
  obtain ⟨x₀, hx₀_mem, hx₀_min⟩ := isCompact_Icc.exists_isMinOn
    ⟨(0 : ℝ), Set.left_mem_Icc.mpr zero_le_one⟩ H.continuous.continuousOn
  set η : ℝ := H.eval x₀
  have hη_pos : 0 < η := hHpos x₀ hx₀_mem
  have hη_le : ∀ x ∈ Set.Icc (0 : ℝ) 1, η ≤ H.eval x := fun x hx ↦ hx₀_min hx
  set d : ℕ := H.natDegree
  set C_H : ℝ := ∑ j ∈ Finset.range (d + 1), |H.coeff j| * (2 * (j : ℝ) ^ 2)
  have hCH_nonneg : 0 ≤ C_H := Finset.sum_nonneg fun j _ ↦ by positivity
  obtain ⟨M₀, hM₀⟩ := exists_nat_gt (2 * C_H / η)
  set M : ℕ := max (max 1 (2 * d)) M₀
  have hM_bound : ∀ m : ℕ, M ≤ m →
      ∃ γ : Fin (m + 1) → ℝ, (∀ k, 0 ≤ γ k) ∧
        H = ∑ k : Fin (m + 1), Polynomial.C (γ k) * bernsteinPolynomial ℝ m k := by
    intro m hm
    have hm1 : 1 ≤ m := le_trans (le_trans (le_max_left 1 (2 * d)) (le_max_left _ M₀)) hm
    have hmd : d ≤ m := by
      have : 2 * d ≤ m := le_trans (le_trans (le_max_right 1 (2 * d)) (le_max_left _ M₀)) hm
      omega
    have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm1
    have hCH_div : C_H / m < η / 2 := by
      have hM_gt : 2 * C_H / η < m := lt_of_lt_of_le hM₀ (by
        exact_mod_cast le_trans (le_max_right (max 1 (2 * d)) M₀) hm)
      rw [div_lt_div_iff₀ hm_pos (by norm_num : (0 : ℝ) < 2)]
      have h2CH : 2 * C_H < m * η := (div_lt_iff₀ hη_pos).mp hM_gt
      linarith
    let γ : Fin (m + 1) → ℝ := fun k ↦
      ∑ j ∈ Finset.range (d + 1), H.coeff j * (((k : ℕ).choose j : ℝ) / (m.choose j : ℝ))
    refine ⟨γ, fun k ↦ ?_, eq_sum_bernsteinPolynomial_of_natDegree_le ℝ hmd⟩
    have hkm_mem : (k : ℝ) / m ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one hm_pos).mpr (by exact_mod_cast Nat.lt_succ_iff.mp k.isLt)⟩
    have hH_eval : H.eval ((k : ℝ) / m) =
        ∑ j ∈ Finset.range (d + 1), H.coeff j * ((k : ℝ) / m) ^ j := by
      conv_lhs => rw [H.as_sum_range_C_mul_X_pow]
      simp [eval_finsetSum, d]
    have hdiff_le : |γ k - H.eval ((k : ℝ) / m)| ≤ C_H / m := by
      rw [hH_eval]
      have hsub : γ k - ∑ j ∈ Finset.range (d + 1), H.coeff j * ((k : ℝ) / m) ^ j =
          ∑ j ∈ Finset.range (d + 1),
            H.coeff j * (((k : ℕ).choose j : ℝ) / (m.choose j : ℝ) - ((k : ℝ) / m) ^ j) := by
        simp only [γ, ← Finset.sum_sub_distrib, mul_sub]
      rw [hsub]
      calc
        |∑ j ∈ Finset.range (d + 1),
            H.coeff j * (((k : ℕ).choose j : ℝ) / (m.choose j : ℝ) - ((k : ℝ) / m) ^ j)|
            ≤ ∑ j ∈ Finset.range (d + 1),
              |H.coeff j * (((k : ℕ).choose j : ℝ) / (m.choose j : ℝ) - ((k : ℝ) / m) ^ j)| :=
          Finset.abs_sum_le_sum_abs _ _
        _ = ∑ j ∈ Finset.range (d + 1),
              |H.coeff j| * |((k : ℕ).choose j : ℝ) / (m.choose j : ℝ) - ((k : ℝ) / m) ^ j| := by
          refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
        _ ≤ ∑ j ∈ Finset.range (d + 1), |H.coeff j| * ((2 * (j : ℝ) ^ 2) / m) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          have hj_le : j ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          have hm_j : max 1 (2 * j) ≤ m := by
            have : max 1 (2 * d) ≤ m := le_trans (le_max_left _ M₀) hm
            omega
          exact mul_le_mul_of_nonneg_left
            (abs_choose_div_sub_pow_le hm_j (Nat.lt_succ_iff.mp k.isLt)) (abs_nonneg _)
        _ = C_H / m := by
          simp only [C_H, Finset.sum_mul, div_eq_mul_inv, mul_assoc]
    have hlow : H.eval ((k : ℝ) / m) - |γ k - H.eval ((k : ℝ) / m)| ≤ γ k := by
      rw [abs_sub_comm]
      linarith [le_abs_self (H.eval ((k : ℝ) / m) - γ k)]
    have hη_k : η ≤ H.eval ((k : ℝ) / m) := hη_le ((k : ℝ) / m) hkm_mem
    linarith
  refine Filter.eventually_atTop.mpr ⟨M + r + s, fun n hn ↦ ?_⟩
  set m : ℕ := n - (r + s)
  have hm_ge : M ≤ m := by omega
  have hmn : m + r + s = n := by omega
  obtain ⟨γ, hγ_nonneg, hH_bern⟩ := hM_bound m hm_ge
  let c : Fin (n + 1) → ℝ := fun i ↦
    if hi : r ≤ (i : ℕ) ∧ (i : ℕ) ≤ r + m then
      γ ⟨(i : ℕ) - r, by omega⟩ *
        ((m.choose ((i : ℕ) - r) : ℝ) / (n.choose (i : ℕ) : ℝ))
    else 0
  refine ⟨c, fun i ↦ ?_, ?_⟩
  · dsimp only [c]
    split_ifs with hi
    · exact mul_nonneg (hγ_nonneg _) (by positivity)
    · exact le_rfl
  · have hR_expand : R = ∑ k : Fin (m + 1),
        Polynomial.C (γ k * ((m.choose (k : ℕ) : ℝ) / (n.choose ((k : ℕ) + r) : ℝ))) *
          bernsteinPolynomial ℝ n ((k : ℕ) + r) := by
      conv_lhs => rw [hRH, hH_bern, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hkn : (k : ℕ) + r ≤ n := by
        have := Nat.lt_succ_iff.mp k.isLt
        omega
      have hch_ne : (n.choose ((k : ℕ) + r) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos hkn).ne'
      have hkm : (k : ℕ) ≤ m := Nat.lt_succ_iff.mp k.isLt
      have hexp : n - ((k : ℕ) + r) = (m - (k : ℕ)) + s := by omega
      simp only [bernsteinPolynomial]
      have hC : Polynomial.C ((m.choose (k : ℕ) : ℝ) / (n.choose ((k : ℕ) + r) : ℝ)) *
          (n.choose ((k : ℕ) + r) : ℝ[X]) = (m.choose (k : ℕ) : ℝ[X]) := by
        rw [show (n.choose ((k : ℕ) + r) : ℝ[X]) =
            Polynomial.C (n.choose ((k : ℕ) + r) : ℝ) by simp,
          ← Polynomial.C_mul, div_mul_cancel₀ _ hch_ne]
        simp
      calc
        Polynomial.X ^ r * (1 - Polynomial.X) ^ s *
            (Polynomial.C (γ k) *
              ((m.choose (k : ℕ) : ℝ[X]) * Polynomial.X ^ (k : ℕ) *
                (1 - Polynomial.X) ^ (m - (k : ℕ))))
            = Polynomial.C (γ k) *
                ((m.choose (k : ℕ) : ℝ[X]) * (Polynomial.X ^ r * Polynomial.X ^ (k : ℕ)) *
                  ((1 - Polynomial.X) ^ (m - (k : ℕ)) * (1 - Polynomial.X) ^ s)) := by ring
        _ = Polynomial.C (γ k) *
              ((m.choose (k : ℕ) : ℝ[X]) * Polynomial.X ^ ((k : ℕ) + r) *
                (1 - Polynomial.X) ^ (n - ((k : ℕ) + r))) := by
          rw [← pow_add, add_comm r (k : ℕ), ← pow_add, hexp]
        _ = Polynomial.C (γ k * ((m.choose (k : ℕ) : ℝ) / (n.choose ((k : ℕ) + r) : ℝ))) *
              ((n.choose ((k : ℕ) + r) : ℝ[X]) * Polynomial.X ^ ((k : ℕ) + r) *
                (1 - Polynomial.X) ^ (n - ((k : ℕ) + r))) := by
          rw [Polynomial.C_mul]
          calc
            Polynomial.C (γ k) *
                ((m.choose (k : ℕ) : ℝ[X]) * Polynomial.X ^ ((k : ℕ) + r) *
                  (1 - Polynomial.X) ^ (n - ((k : ℕ) + r)))
                = Polynomial.C (γ k) *
                    ((Polynomial.C ((m.choose (k : ℕ) : ℝ) / (n.choose ((k : ℕ) + r) : ℝ)) *
                        (n.choose ((k : ℕ) + r) : ℝ[X])) *
                      Polynomial.X ^ ((k : ℕ) + r) *
                        (1 - Polynomial.X) ^ (n - ((k : ℕ) + r))) := by rw [hC]
            _ = Polynomial.C (γ k) *
                  Polynomial.C ((m.choose (k : ℕ) : ℝ) / (n.choose ((k : ℕ) + r) : ℝ)) *
                  ((n.choose ((k : ℕ) + r) : ℝ[X]) * Polynomial.X ^ ((k : ℕ) + r) *
                    (1 - Polynomial.X) ^ (n - ((k : ℕ) + r))) := by ring
    have hsplit :
        ∑ i : Fin (n + 1), Polynomial.C (c i) * bernsteinPolynomial ℝ n i =
          ∑ i ∈ (Finset.univ : Finset (Fin (n + 1))).filter
              (fun i : Fin (n + 1) ↦ r ≤ (i : ℕ) ∧ (i : ℕ) ≤ r + m),
            Polynomial.C (c i) * bernsteinPolynomial ℝ n i := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs with hi
      · rfl
      · dsimp only [c]
        rw [dite_eq_right hi, map_zero, zero_mul]
    rw [hR_expand, hsplit]
    refine Finset.sum_bij (fun k _ ↦ ⟨(k : ℕ) + r, by
        have hk_le : (k : ℕ) ≤ m := Nat.lt_succ_iff.mp k.isLt
        omega⟩) ?_ ?_ ?_ ?_
    · intro k _
      have hk_le : (k : ℕ) ≤ m := Nat.lt_succ_iff.mp k.isLt
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; omega⟩
    · intro k₁ _ k₂ _ heq
      ext
      have := congrArg Fin.val heq
      dsimp only at this
      omega
    · intro i hi
      rcases Finset.mem_filter.mp hi with ⟨_, hri, him⟩
      exact ⟨⟨(i : ℕ) - r, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩
    · intro k _
      have hk_le : (k : ℕ) ≤ m := Nat.lt_succ_iff.mp k.isLt
      have hcond : r ≤ (k : ℕ) + r ∧ (k : ℕ) + r ≤ r + m := by omega
      have hsub : (⟨((k : ℕ) + r) - r, by omega⟩ : Fin (m + 1)) = k :=
        Fin.ext (by dsimp only; omega)
      dsimp only [c]
      rw [dite_eq_left hcond, hsub, Nat.add_sub_cancel]

/-- For any polynomial `R : ℝ[X]` strictly positive on `(0, 1)` and nonnegative at `0` and `1`,
every degree-`n` Bernstein expansion of `R` has nonnegative coefficients for all sufficiently large
`n`. -/
theorem bernstein_coeff_nonneg_of_pos_on_Ioo {R : ℝ[X]}
    (hpos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < R.eval x)
    (h0 : 0 ≤ R.eval 0) (h1 : 0 ≤ R.eval 1) :
    ∀ᶠ n in Filter.atTop, ∀ c : Fin (n + 1) → ℝ,
      R = ∑ k : Fin (n + 1), Polynomial.C (c k) * bernsteinPolynomial ℝ n k →
        ∀ k, 0 ≤ c k := by
  filter_upwards [exists_bernstein_nonneg_of_pos_on_Ioo hpos h0 h1] with n ⟨c₀, hc₀, hR₀⟩
  intro c hc k
  have heq : ∑ i : Fin (n + 1), Polynomial.C (c₀ i) * bernsteinPolynomial ℝ n i =
      ∑ i : Fin (n + 1), Polynomial.C (c i) * bernsteinPolynomial ℝ n i := hR₀.symm.trans hc
  rw [← eq_of_sum_C_mul_bernsteinPolynomial_eq heq k]
  exact hc₀ k

/-- If `P ∈ ℤ[X]` satisfies `P(0), P(1) ∈ {0, 1}` and `P(x) ∈ (0, 1)` for every `x ∈ (0, 1)`,
then `P ∈ DPoly`. -/
theorem mem_dPoly_of_eval_Ioo {P : ℤ[X]}
    (h0 : P.eval 0 = 0 ∨ P.eval 0 = 1)
    (h1 : P.eval 1 = 0 ∨ P.eval 1 = 1)
    (hIoo : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < Polynomial.aeval x P ∧ Polynomial.aeval x P < 1) :
    P ∈ DPoly := by
  let R₁ : ℝ[X] := P.map (Int.castRingHom ℝ)
  let R₂ : ℝ[X] := 1 - R₁
  have hR₁_eval : ∀ x : ℝ, R₁.eval x = Polynomial.aeval x P := fun x ↦ by
    simp [R₁, Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  have hR₁_pos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < R₁.eval x := fun x hx ↦ by
    rw [hR₁_eval]
    exact (hIoo x hx).1
  have hR₁_int : ∀ z : ℤ, R₁.eval (z : ℝ) = ((P.eval z : ℤ) : ℝ) := fun z ↦ by
    simp [R₁, Polynomial.eval_map]
  have hval0 : R₁.eval 0 = ((P.eval 0 : ℤ) : ℝ) := by simpa using hR₁_int 0
  have hval1 : R₁.eval 1 = ((P.eval 1 : ℤ) : ℝ) := by simpa using hR₁_int 1
  have hR₁_0 : 0 ≤ R₁.eval 0 := by
    rw [hval0]
    rcases h0 with hp0 | hp0 <;> simp [hp0]
  have hR₁_1 : 0 ≤ R₁.eval 1 := by
    rw [hval1]
    rcases h1 with hp1 | hp1 <;> simp [hp1]
  have hR₂_pos : ∀ x ∈ Set.Ioo (0 : ℝ) 1, 0 < R₂.eval x := fun x hx ↦ by
    simp only [R₂, eval_sub, eval_one, hR₁_eval]
    linarith [(hIoo x hx).2]
  have hR₂_0 : 0 ≤ R₂.eval 0 := by
    simp only [R₂, eval_sub, eval_one, hval0]
    rcases h0 with hp0 | hp0 <;> simp [hp0]
  have hR₂_1 : 0 ≤ R₂.eval 1 := by
    simp only [R₂, eval_sub, eval_one, hval1]
    rcases h1 with hp1 | hp1 <;> simp [hp1]
  have hcomb : ∀ᶠ N in Filter.atTop,
      (∃ β : Fin (N + 1) → ℝ, (∀ k, 0 ≤ β k) ∧
          R₁ = ∑ k : Fin (N + 1), Polynomial.C (β k) * bernsteinPolynomial ℝ N k) ∧
        (∃ β' : Fin (N + 1) → ℝ, (∀ k, 0 ≤ β' k) ∧
          R₂ = ∑ k : Fin (N + 1), Polynomial.C (β' k) * bernsteinPolynomial ℝ N k) ∧
        P.natDegree ≤ N :=
    (exists_bernstein_nonneg_of_pos_on_Ioo hR₁_pos hR₁_0 hR₁_1).and
      ((exists_bernstein_nonneg_of_pos_on_Ioo hR₂_pos hR₂_0 hR₂_1).and
        (Filter.eventually_ge_atTop P.natDegree))
  obtain ⟨N, ⟨β, hβ_nonneg, hR₁_eq⟩, ⟨β', hβ'_nonneg, hR₂_eq⟩, hdeg⟩ := hcomb.exists
  have hR₁_alt : R₁ = ∑ k : Fin (N + 1), Polynomial.C (1 - β' k) * bernsteinPolynomial ℝ N k := by
    have hone :
        (1 : ℝ[X]) = ∑ k : Fin (N + 1), Polynomial.C (1 : ℝ) * bernsteinPolynomial ℝ N k := by
      simp [Fin.sum_univ_eq_sum_range, bernsteinPolynomial.sum ℝ N]
    calc
      R₁ = 1 - R₂ := by simp [R₂]
      _ = (∑ k : Fin (N + 1), Polynomial.C (1 : ℝ) * bernsteinPolynomial ℝ N k) -
            (∑ k : Fin (N + 1), Polynomial.C (β' k) * bernsteinPolynomial ℝ N k) := by
        rw [hone, hR₂_eq]
      _ = ∑ k : Fin (N + 1), Polynomial.C (1 - β' k) * bernsteinPolynomial ℝ N k := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Polynomial.C_sub, sub_mul]
  let c : Fin (N + 1) → ℤ := fun k ↦
    ∑ j ∈ Finset.range (P.natDegree + 1),
      P.coeff j * (if j ≤ (k : ℕ) then ((N - j).choose ((k : ℕ) - j) : ℤ) else 0)
  have hP_int : P = ∑ k : Fin (N + 1),
      Polynomial.C (c k) * Polynomial.X ^ (k : ℕ) * (1 - Polynomial.X) ^ (N - (k : ℕ)) := by
    conv_lhs => rw [P.as_sum_range_C_mul_X_pow]
    have hswap :
        ∑ j ∈ Finset.range (P.natDegree + 1),
            Polynomial.C (P.coeff j) * (Polynomial.X : ℤ[X]) ^ j =
          ∑ j ∈ Finset.range (P.natDegree + 1), ∑ k : Fin (N + 1),
            Polynomial.C (P.coeff j *
                (if j ≤ (k : ℕ) then ((N - j).choose ((k : ℕ) - j) : ℤ) else 0)) *
              Polynomial.X ^ (k : ℕ) * (1 - Polynomial.X) ^ (N - (k : ℕ)) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjN : j ≤ N := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hdeg
      rw [X_pow_eq_sum_bernstein_monomial ℤ hjN, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      by_cases hjk : j ≤ (k : ℕ)
      · rw [ite_eq_left hjk, ite_eq_left hjk,
          show ((N - j).choose ((k : ℕ) - j) : ℤ[X]) =
            Polynomial.C (((N - j).choose ((k : ℕ) - j) : ℤ)) by simp,
          Polynomial.C_mul]
        ring
      · simp [hjk]
    rw [hswap, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [c, map_sum, Finset.sum_mul]
  have hR₁_c : R₁ = ∑ k : Fin (N + 1),
      Polynomial.C ((c k : ℝ) / (N.choose (k : ℕ) : ℝ)) * bernsteinPolynomial ℝ N k := by
    have hmap := congrArg (Polynomial.map (Int.castRingHom ℝ)) hP_int
    dsimp only [R₁]
    rw [hmap, Polynomial.map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hkN : (k : ℕ) ≤ N := Nat.lt_succ_iff.mp k.isLt
    have hch_ne : (N.choose (k : ℕ) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos hkN).ne'
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_X, Polynomial.map_C, Int.coe_castRingHom, bernsteinPolynomial]
    have hC : Polynomial.C ((c k : ℝ) / (N.choose (k : ℕ) : ℝ)) * (N.choose (k : ℕ) : ℝ[X]) =
        Polynomial.C (c k : ℝ) := by
      rw [show (N.choose (k : ℕ) : ℝ[X]) = Polynomial.C (N.choose (k : ℕ) : ℝ) by simp,
        ← Polynomial.C_mul, div_mul_cancel₀ _ hch_ne]
    calc
      Polynomial.C (c k : ℝ) * Polynomial.X ^ (k : ℕ) * (1 - Polynomial.X) ^ (N - (k : ℕ))
          = (Polynomial.C ((c k : ℝ) / (N.choose (k : ℕ) : ℝ)) * (N.choose (k : ℕ) : ℝ[X])) *
              Polynomial.X ^ (k : ℕ) * (1 - Polynomial.X) ^ (N - (k : ℕ)) := by rw [hC]
      _ = Polynomial.C ((c k : ℝ) / (N.choose (k : ℕ) : ℝ)) *
            ((N.choose (k : ℕ) : ℝ[X]) * Polynomial.X ^ (k : ℕ) *
              (1 - Polynomial.X) ^ (N - (k : ℕ))) := by ring
  have hc_bounds : ∀ k : Fin (N + 1), 0 ≤ c k ∧ c k ≤ (N.choose (k : ℕ) : ℤ) := by
    intro k
    have hkN : (k : ℕ) ≤ N := Nat.lt_succ_iff.mp k.isLt
    have hch_pos : (0 : ℝ) < N.choose (k : ℕ) := Nat.cast_pos.mpr (Nat.choose_pos hkN)
    have h1_eq : (c k : ℝ) / (N.choose (k : ℕ) : ℝ) = β k :=
      eq_of_sum_C_mul_bernsteinPolynomial_eq (hR₁_c.symm.trans hR₁_eq) k
    have h2_eq : (c k : ℝ) / (N.choose (k : ℕ) : ℝ) = 1 - β' k :=
      eq_of_sum_C_mul_bernsteinPolynomial_eq (hR₁_c.symm.trans hR₁_alt) k
    have hlowR : (0 : ℝ) ≤ c k := by
      have : 0 ≤ (c k : ℝ) / (N.choose (k : ℕ) : ℝ) := h1_eq ▸ hβ_nonneg k
      exact (div_nonneg_iff.mp this).elim (fun h ↦ h.1) (fun h ↦ by linarith)
    have hupR : (c k : ℝ) ≤ (N.choose (k : ℕ) : ℝ) := by
      have hle1 : (c k : ℝ) / (N.choose (k : ℕ) : ℝ) ≤ 1 := by
        rw [h2_eq]
        linarith [hβ'_nonneg k]
      exact (div_le_one hch_pos).mp hle1
    refine ⟨?_, ?_⟩
    · exact_mod_cast hlowR
    · exact_mod_cast hupR
  refine (mem_dPoly_iff P).mpr ⟨N, ?_⟩
  rw [pinch_dPolySeq_eq N]
  exact ⟨c, hc_bounds, hP_int⟩

end BernsteinPositivity

end Papers.arxiv_2609_30771
