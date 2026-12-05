module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc Ramsès Talla Waffo, "Asymptotic zero
   distribution of the polynomials $\widetildeΞ_n$", arXiv:2602.20192 (v1),
   https://arxiv.org/abs/2602.20192. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SignedPermutation.EulerianPolynomial
public import Mathlib.Analysis.RCLike.Sqrt
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Measure.ResolventTransform
public import Mathlib.Probability.CDF
public import Papers.arxiv_2602_20192.OddPowerSeries

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Polynomials $\Xi_n$, Rescaled Polynomials $\widetilde{\Xi}_n$, Zeros, and Stieltjes Transform

This module defines the polynomials $\Xi_n$ and $\widetilde{\Xi}_n$ expressed via Type B Eulerian
polynomials $B_{2n-1}$, establishes their algebraic identities, degree $n - 1$, leading
coefficients, and $n - 1$ simple roots $0 < x_{n,1} < \cdots < x_{n,n-1} < 1$, constructs the
empirical zero measure $\mu_n$, empirical CDF $F_n$, and empirical Stieltjes transform $s_n(z)$,
and proves the Type B Eulerian ratio limit and logarithmic derivative formula.

## Main declarations

- `xiOddPoly`, `xiPoly`, `xiTildePoly`: the palindromic difference polynomial and the polynomials
  $\Xi_n(X)$ and $\widetilde{\Xi}_n(X)$ satisfying $\widetilde{\Xi}_n(t^2) = \Xi_n(t)$.
- `xiPoly_eval_eq`, `xiPoly_aeval_eq`, `xiTildePoly_eval_sq`, `xiTildePoly_aeval_sq`,
  `leadingCoeff_xiTildePoly`, `natDegree_xiTildePoly`: evaluation identities, leading coefficient
  $(-1)^{n+1}/2^{2n}$, and degree $n - 1$.
- `exists_strictMono_zeros_xiTildePoly`, `zeroXiTilde`, `xiTildePoly_eq_prod`,
  `zeroXiTilde_two`: the strictly increasing zeros $x_{n,k} \in (0, 1)$, complete linear
  factorization of $\widetilde{\Xi}_n$, and exact evaluation $x_{2,1} = 5/6$.
- `empiricalZeroMeasure`, `empiricalCdf`, `stieltjesEmpirical`: the empirical probability measure
  $\mu_n$, empirical cumulative distribution function $F_n$, and normalized logarithmic derivative
  $s_n(z)$ matching the Stieltjes transform on $\mathbb{C} \setminus [0, 1]$.
- `oddPowerSeries_eq_div_pow_mul_eulerianPolyB`, `tendsto_eulerianPolyB_ratio`: generating-series
  bridge $S_m(x) = (1 - x)^{-(m+1)} B_m(x)$ and ratio limit $\frac{1}{m}\frac{B_{m+1}(x)}{B_m(x)}
  \to \frac{2(1 - x)}{-\log x}$ for $x \in (0, 1)$.
- `logDeriv_xiTilde`, `logDeriv_xiTilde_complex`: real and complex logarithmic derivative formulas
  for $\widetilde{\Xi}_n$.

## Source correspondence

- `article3.tex` (`\label{eq:Xi-def}`, `\label{eq:Xitilde-def}`,
  `\label{eq:mu-n-def}`, `\label{lemma:B-ratio}`, `\label{lem:log-derivative-Xi}`, and
  `\label{eq:sn-Stieltjes}`, lines 44–71 and 244–401, `arXiv:2602.20192v1`).
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Polynomial Topology

namespace Papers.arxiv_2602_20192

/-! ### Polynomials $\Xi_n$ and $\widetilde{\Xi}_n$ -/

private noncomputable def xiScale (n : ℕ) : ℝ :=
  (-1 : ℝ) ^ (n + 1) / (2 ^ (4 * n - 1) * ((2 * n - 1).factorial : ℝ))

private lemma xiScale_ne_zero (n : ℕ) : xiScale n ≠ 0 := by
  dsimp [xiScale]
  have h1 : (-1 : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h2 : (2 : ℝ) ^ (4 * n - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have h3 : ((2 * n - 1).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  exact div_ne_zero h1 (mul_ne_zero h2 h3)

private lemma eval_finset_sum {R : Type*} [Semiring R] {ι : Type*} (s : Finset ι)
    (f : ι → R[X]) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- The odd palindromic difference polynomial
$\sum_{k=0}^{2n-1} (-1)^k B(2n-1, k)(1 - X)^k (1 + X)^{2n-1-k} \in \mathbb{R}[X]$ for $n \ge 1$,
and $0$ for $n = 0$. -/
noncomputable def xiOddPoly (n : ℕ) : ℝ[X] :=
  if n = 0 then 0
  else ∑ k ∈ Finset.range (2 * n),
    Polynomial.C ((-1 : ℝ) ^ k * (Nat.eulerianNumberB (2 * n - 1) k : ℝ)) *
      (1 - Polynomial.X) ^ k * (1 + Polynomial.X) ^ (2 * n - 1 - k)

/-- Unfolding identity for `xiOddPoly` when $1 \le n$. -/
theorem xiOddPoly_def {n : ℕ} (hn : 1 ≤ n) :
    xiOddPoly n =
      ∑ k ∈ Finset.range (2 * n),
        Polynomial.C ((-1 : ℝ) ^ k * (Nat.eulerianNumberB (2 * n - 1) k : ℝ)) *
          (1 - Polynomial.X) ^ k * (1 + Polynomial.X) ^ (2 * n - 1 - k) := by
  simp [xiOddPoly, show n ≠ 0 by omega]

private lemma xiOddPoly_aeval_eq {R : Type*} [Field R] [CharZero R] [Algebra ℝ R]
    {n : ℕ} (hn : 1 ≤ n) {x : R} (hx1 : x ≠ -1) :
    (xiOddPoly n).aeval x =
      (1 + x) ^ (2 * n - 1) *
        (Polynomial.eulerianPolyB R (2 * n - 1)).aeval (-((1 - x) / (1 + x))) := by
  have hx1' : 1 + x ≠ 0 := by
    intro h
    exact hx1 (eq_neg_of_add_eq_zero_right h)
  rw [xiOddPoly_def hn, map_sum, Polynomial.eulerianPolyB_def, map_sum, Finset.mul_sum]
  have hrange : 2 * n - 1 + 1 = 2 * n := by omega
  rw [hrange]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ 2 * n - 1 := by
    have hk_lt : k < 2 * n := Finset.mem_range.mp hk
    omega
  simp only [map_mul, map_pow, map_sub, map_add, map_one, Polynomial.aeval_X, map_neg,
    map_natCast]
  have hpow_split : (1 + x) ^ (2 * n - 1) = (1 + x) ^ k * (1 + x) ^ (2 * n - 1 - k) := by
    rw [← pow_add, Nat.add_sub_of_le hk_le]
  have hneg_div : (-((1 - x) / (1 + x))) ^ k = (-1 : R) ^ k * (1 - x) ^ k / (1 + x) ^ k := by
    rw [neg_eq_neg_one_mul ((1 - x) / (1 + x)), mul_pow, div_pow, mul_div_assoc]
  rw [hpow_split, hneg_div]
  have hpow_ne : (1 + x) ^ k ≠ 0 := pow_ne_zero k hx1'
  field_simp [hpow_ne]

private lemma xiOddPoly_eval_neg (n : ℕ) (t : ℝ) :
    (xiOddPoly n).eval (-t) = -(xiOddPoly n).eval t := by
  by_cases hn0 : n = 0
  · subst hn0
    simp [xiOddPoly]
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  rw [xiOddPoly_def hn, eval_finset_sum, eval_finset_sum, ← Finset.sum_range_reflect,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_lt : k < 2 * n := Finset.mem_range.mp hk
  have hk_le : k ≤ 2 * n - 1 := by omega
  have hsub : 2 * n - 1 - (2 * n - 1 - k) = k := by omega
  simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add,
    Polynomial.eval_C, Polynomial.eval_one, Polynomial.eval_X, sub_neg_eq_add]
  rw [hsub, Nat.eulerianNumberB_rev hk_le]
  have hpow : (-1 : ℝ) ^ (2 * n - 1 - k) = -((-1 : ℝ) ^ k) := by
    have heq : (2 * n - 1 - k) + k = 2 * (n - 1) + 1 := by omega
    calc
      (-1 : ℝ) ^ (2 * n - 1 - k)
        = (-1 : ℝ) ^ (2 * n - 1 - k) * ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) := by
          rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, mul_one]
      _ = (-1 : ℝ) ^ ((2 * n - 1 - k) + k) * (-1 : ℝ) ^ k := by rw [← mul_assoc, ← pow_add]
      _ = -((-1 : ℝ) ^ k) := by
          rw [heq, pow_add, pow_mul, neg_one_sq, one_pow, one_mul, pow_one, neg_one_mul]
  rw [hpow]
  ring

private lemma coeff_xiOddPoly_even (n i : ℕ) : (xiOddPoly n).coeff (2 * i) = 0 := by
  have hzero : xiOddPoly n + (xiOddPoly n).comp (-Polynomial.X) = 0 := by
    refine Polynomial.funext fun t ↦ ?_
    simp [Polynomial.eval_comp, xiOddPoly_eval_neg]
  have hcoeff := congr_arg (fun P : ℝ[X] ↦ P.coeff (2 * i)) hzero
  simp only [Polynomial.coeff_add, Polynomial.coeff_zero] at hcoeff
  have hcomp :
      ((xiOddPoly n).comp (-Polynomial.X)).coeff (2 * i) = (xiOddPoly n).coeff (2 * i) := by
    have hnegX : (-Polynomial.X : ℝ[X]) = Polynomial.C (-1) * Polynomial.X := by
      rw [map_neg, map_one, neg_one_mul]
    rw [hnegX, Polynomial.comp_C_mul_X_coeff, pow_mul, neg_one_sq, one_pow, mul_one]
  rw [hcomp] at hcoeff
  linarith

private lemma natDegree_one_sub_X_pow_le (k : ℕ) :
    ((1 - Polynomial.X : ℝ[X]) ^ k).natDegree ≤ k := by
  have hdeg : (1 - Polynomial.X : ℝ[X]).natDegree ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (Polynomial.natDegree_add_le _ _).trans (by simp)
  exact (Polynomial.natDegree_pow_le).trans (by nlinarith)

private lemma natDegree_one_add_X_pow_le (m : ℕ) :
    ((1 + Polynomial.X : ℝ[X]) ^ m).natDegree ≤ m := by
  have hdeg : (1 + Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (by simp)
  exact (Polynomial.natDegree_pow_le).trans (by nlinarith)

private lemma natDegree_xiOddPoly_le {n : ℕ} (hn : 1 ≤ n) :
    (xiOddPoly n).natDegree ≤ 2 * n - 1 := by
  rw [xiOddPoly_def hn]
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun k hk ↦ ?_⟩
  have hk_lt : k < 2 * n := Finset.mem_range.mp hk
  have hd1 : (Polynomial.C ((-1 : ℝ) ^ k * (Nat.eulerianNumberB (2 * n - 1) k : ℝ)) *
      (1 - Polynomial.X) ^ k).natDegree ≤ k :=
    (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_one_sub_X_pow_le k)
  exact (Polynomial.natDegree_mul_le).trans
    (by have := natDegree_one_add_X_pow_le (2 * n - 1 - k); omega)

private lemma coeff_one_sub_X_pow_self (k : ℕ) :
    ((1 - Polynomial.X : ℝ[X]) ^ k).coeff k = (-1 : ℝ) ^ k := by
  have hdeg : (1 - Polynomial.X : ℝ[X]).natDegree ≤ 1 := by
    rw [sub_eq_add_neg]
    exact (Polynomial.natDegree_add_le _ _).trans (by simp)
  have hpow :
      ((1 - Polynomial.X : ℝ[X]) ^ k).coeff (k * 1) =
        ((1 - Polynomial.X : ℝ[X]).coeff 1) ^ k :=
    Polynomial.coeff_pow_of_natDegree_le hdeg
  rw [mul_one] at hpow
  have hcoeff1 : (1 - Polynomial.X : ℝ[X]).coeff 1 = -1 := by
    rw [Polynomial.coeff_sub, Polynomial.coeff_one, Polynomial.coeff_X_one]
    norm_num
  rw [hpow, hcoeff1]

private lemma coeff_one_add_X_pow_self (m : ℕ) :
    ((1 + Polynomial.X : ℝ[X]) ^ m).coeff m = 1 := by
  have h1x : (1 + Polynomial.X : ℝ[X]) = Polynomial.X + Polynomial.C 1 := by
    rw [map_one, add_comm]
  rw [h1x, Polynomial.coeff_X_add_C_pow]
  simp

private lemma coeff_xiOddPoly_top {n : ℕ} (hn : 1 ≤ n) :
    (xiOddPoly n).coeff (2 * n - 1) = (2 : ℝ) ^ (2 * n - 1) * ((2 * n - 1).factorial : ℝ) := by
  rw [xiOddPoly_def hn, Polynomial.finsetSum_coeff]
  have hterm :
      ∀ k ∈ Finset.range (2 * n),
        (Polynomial.C ((-1 : ℝ) ^ k * (Nat.eulerianNumberB (2 * n - 1) k : ℝ)) *
            (1 - Polynomial.X) ^ k * (1 + Polynomial.X) ^ (2 * n - 1 - k)).coeff (2 * n - 1) =
          (Nat.eulerianNumberB (2 * n - 1) k : ℝ) := by
    intro k hk
    have hk_lt : k < 2 * n := Finset.mem_range.mp hk
    have hk_sum : k + (2 * n - 1 - k) = 2 * n - 1 := by omega
    rw [mul_assoc, Polynomial.coeff_C_mul]
    conv_lhs =>
      arg 2
      arg 2
      rw [← hk_sum]
    rw [Polynomial.coeff_mul, Finset.sum_eq_single (k, 2 * n - 1 - k)]
    · rw [coeff_one_sub_X_pow_self, coeff_one_add_X_pow_self]
      calc
        (-1 : ℝ) ^ k * (Nat.eulerianNumberB (2 * n - 1) k : ℝ) * ((-1 : ℝ) ^ k * 1)
          = ((-1 : ℝ) ^ k * (-1 : ℝ) ^ k) * (Nat.eulerianNumberB (2 * n - 1) k : ℝ) := by ring
        _ = (Nat.eulerianNumberB (2 * n - 1) k : ℝ) := by
            rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
    · intro p hp hpne
      rw [Finset.mem_antidiagonal] at hp
      by_cases hgt1 : k < p.1
      · have hd1 : ((1 - Polynomial.X : ℝ[X]) ^ k).natDegree < p.1 :=
          lt_of_le_of_lt (natDegree_one_sub_X_pow_le k) hgt1
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hd1, zero_mul]
      · have hgt2 : 2 * n - 1 - k < p.2 := by
          by_contra hle2
          apply hpne
          ext <;> simp <;> omega
        have hd2 : ((1 + Polynomial.X : ℝ[X]) ^ (2 * n - 1 - k)).natDegree < p.2 :=
          lt_of_le_of_lt (natDegree_one_add_X_pow_le (2 * n - 1 - k)) hgt2
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hd2, mul_zero]
    · intro hnot
      exact (hnot (Finset.mem_antidiagonal.mpr rfl)).elim
  rw [Finset.sum_congr rfl hterm, ← Nat.cast_sum]
  have hsum_eq :
      (∑ k ∈ Finset.range (2 * n), Nat.eulerianNumberB (2 * n - 1) k) =
        2 ^ (2 * n - 1) * (2 * n - 1).factorial := by
    have hidx : 2 * n = (2 * n - 1) + 1 := by omega
    rw [hidx]
    exact Nat.sum_eulerianNumberB (2 * n - 1)
  rw [hsum_eq]
  push_cast
  ring

private noncomputable def xiTildeUnscaled (n : ℕ) : ℝ[X] :=
  ∑ i ∈ Finset.range n,
    Polynomial.C ((xiOddPoly n).coeff (2 * i + 1)) * Polynomial.X ^ i

private lemma xiOddPoly_eq_X_mul_comp_sq (n : ℕ) :
    xiOddPoly n = Polynomial.X * (xiTildeUnscaled n).comp (Polynomial.X ^ 2) := by
  by_cases hn0 : n = 0
  · subst hn0
    simp [xiOddPoly, xiTildeUnscaled]
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn0
  have hcomp :
      Polynomial.X * (xiTildeUnscaled n).comp (Polynomial.X ^ 2) =
        ∑ i ∈ Finset.range n,
          Polynomial.C ((xiOddPoly n).coeff (2 * i + 1)) * Polynomial.X ^ (2 * i + 1) := by
    simp only [xiTildeUnscaled, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← pow_mul, mul_comm 2 i, pow_succ']
    ring
  rw [hcomp]
  ext j
  rw [Polynomial.finsetSum_coeff]
  rcases Nat.even_or_odd j with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [← two_mul, coeff_xiOddPoly_even]
    symm
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · omega
    · rfl
  · by_cases hin : i < n
    · rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki
        rw [Polynomial.coeff_C_mul_X_pow]
        split_ifs with h
        · omega
        · rfl
      · intro hnot
        exact (hnot (Finset.mem_range.mpr hin)).elim
    · have hgt : 2 * n - 1 < 2 * i + 1 := by omega
      rw [Polynomial.coeff_eq_zero_of_natDegree_lt
        (lt_of_le_of_lt (natDegree_xiOddPoly_le hn) hgt)]
      symm
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      rw [Polynomial.coeff_C_mul_X_pow]
      split_ifs with h
      · omega
      · rfl

/-- The polynomial $\Xi_n(X) \in \mathbb{R}[X]$ for $n \ge 1$ (and $0$ for $n = 0$), satisfying
$\Xi_n(x) = \frac{(-1)^{n+1}}{2^{4n-1}(2n-1)!} \frac{(1+x)^{2n-1}}{x}
B_{2n-1}\!\left(-\frac{1-x}{1+x}\right)$ for $x \notin \{0, -1\}$. -/
noncomputable def xiPoly (n : ℕ) : ℝ[X] :=
  if n = 0 then 0 else Polynomial.C (xiScale n) * (xiTildeUnscaled n).comp (Polynomial.X ^ 2)

/-- The rescaled polynomial $\widetilde{\Xi}_n(X) \in \mathbb{R}[X]$ of degree $n - 1$ for $n \ge 1$
(and $0$ for $n = 0$), satisfying $\widetilde{\Xi}_n(t^2) = \Xi_n(t)$. -/
noncomputable def xiTildePoly (n : ℕ) : ℝ[X] :=
  if n = 0 then 0 else Polynomial.C (xiScale n) * xiTildeUnscaled n

/-- At $n = 0$, $\Xi_0 = 0$. -/
@[simp, grind =]
theorem xiPoly_zero : xiPoly 0 = 0 := by
  simp [xiPoly]

/-- At $n = 0$, $\widetilde{\Xi}_0 = 0$. -/
@[simp, grind =]
theorem xiTildePoly_zero : xiTildePoly 0 = 0 := by
  simp [xiTildePoly]

/-- For every $n \in \mathbb{N}$ and $t \in \mathbb{R}$, $\widetilde{\Xi}_n(t^2) = \Xi_n(t)$. -/
theorem xiTildePoly_eval_sq (n : ℕ) (t : ℝ) :
    (xiTildePoly n).eval (t ^ 2) = (xiPoly n).eval t := by
  by_cases hn0 : n = 0
  · subst hn0
    simp
  simp [xiTildePoly, xiPoly, hn0, Polynomial.eval_comp]

private lemma xiTildePoly_aeval_sq_field {R : Type*} [CommRing R] [Algebra ℝ R]
    (n : ℕ) (w : R) :
    (xiTildePoly n).aeval (w ^ 2) = (xiPoly n).aeval w := by
  by_cases hn0 : n = 0
  · subst hn0
    simp
  simp [xiTildePoly, xiPoly, hn0, Polynomial.aeval_comp]

/-- For every $n \in \mathbb{N}$ and $w \in \mathbb{C}$, $\widetilde{\Xi}_n(w^2) = \Xi_n(w)$. -/
theorem xiTildePoly_aeval_sq (n : ℕ) (w : ℂ) :
    (xiTildePoly n).aeval (w ^ 2) = (xiPoly n).aeval w :=
  xiTildePoly_aeval_sq_field n w

/-- For every $n \in \mathbb{N}$ and $x \ge 0$, $\widetilde{\Xi}_n(x) = \Xi_n(\sqrt{x})$. -/
theorem xiTildePoly_eval_of_nonneg (n : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (xiTildePoly n).eval x = (xiPoly n).eval (Real.sqrt x) := by
  rw [← xiTildePoly_eval_sq, Real.sq_sqrt hx]

private lemma aeval_xiPoly_eq {R : Type*} [Field R] [CharZero R] [Algebra ℝ R]
    {n : ℕ} (hn : 1 ≤ n) {x : R} (hx0 : x ≠ 0) (hx1 : x ≠ -1) :
    (xiPoly n).aeval x =
      (algebraMap ℝ R) ((-1 : ℝ) ^ (n + 1) / (2 ^ (4 * n - 1) * ((2 * n - 1).factorial : ℝ))) *
        ((1 + x) ^ (2 * n - 1) / x) *
        (Polynomial.eulerianPolyB R (2 * n - 1)).aeval (-((1 - x) / (1 + x))) := by
  have hn0 : n ≠ 0 := by omega
  have hmul :
      x * (xiPoly n).aeval x = (algebraMap ℝ R) (xiScale n) * (xiOddPoly n).aeval x := by
    have h1 : Polynomial.X * xiPoly n = Polynomial.C (xiScale n) * xiOddPoly n := by
      simp only [xiPoly, hn0, ↓reduceIte, xiOddPoly_eq_X_mul_comp_sq]
      ring
    have h2 := congr_arg (Polynomial.aeval x) h1
    simpa [map_mul, Polynomial.aeval_X, Polynomial.aeval_C] using h2
  rw [xiOddPoly_aeval_eq hn hx1] at hmul
  rw [← mul_div_cancel_left₀ ((xiPoly n).aeval x) hx0, hmul]
  dsimp [xiScale]
  ring

/-- Evaluation identity for $\Xi_n(x)$ at $x \notin \{0, -1\}$ (`eq:Xi-def`). -/
theorem xiPoly_eval_eq {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx0 : x ≠ 0) (hx1 : x ≠ -1) :
    (xiPoly n).eval x =
      ((-1 : ℝ) ^ (n + 1) / (2 ^ (4 * n - 1) * ((2 * n - 1).factorial : ℝ))) *
        ((1 + x) ^ (2 * n - 1) / x) *
        (Polynomial.eulerianPolyB ℝ (2 * n - 1)).eval (-((1 - x) / (1 + x))) := by
  simpa using aeval_xiPoly_eq (R := ℝ) hn hx0 hx1

/-- Complex evaluation identity for $\Xi_n(z)$ at $z \notin \{0, -1\}$. -/
theorem xiPoly_aeval_eq {n : ℕ} (hn : 1 ≤ n) {z : ℂ} (hz0 : z ≠ 0) (hz1 : z ≠ -1) :
    (xiPoly n).aeval z =
      ((((-1 : ℝ) ^ (n + 1) / (2 ^ (4 * n - 1) * ((2 * n - 1).factorial : ℝ)) : ℝ)) : ℂ) *
        ((1 + z) ^ (2 * n - 1) / z) *
        (Polynomial.eulerianPolyB ℂ (2 * n - 1)).aeval (-((1 - z) / (1 + z))) := by
  simpa using aeval_xiPoly_eq (R := ℂ) hn hz0 hz1

private lemma natDegree_xiTildeUnscaled {n : ℕ} (hn : 1 ≤ n) :
    (xiTildeUnscaled n).natDegree = n - 1 := by
  refine le_antisymm ?_ ?_
  · rw [xiTildeUnscaled]
    refine (Polynomial.natDegree_sum_le _ _).trans ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le _, fun i hi ↦ ?_⟩
    have hin : i < n := Finset.mem_range.mp hi
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (by omega)
  · refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [xiTildeUnscaled, Polynomial.finsetSum_coeff, Finset.sum_eq_single (n - 1)]
    · simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte]
      have hidx : 2 * (n - 1) + 1 = 2 * n - 1 := by omega
      rw [hidx, coeff_xiOddPoly_top hn]
      positivity
    · intro i _ hne
      rw [Polynomial.coeff_C_mul_X_pow]
      simp [hne.symm]
    · intro hnot
      exact (hnot (Finset.mem_range.mpr (by omega))).elim

/-- For every $n \ge 1$, $\deg \widetilde{\Xi}_n = n - 1$. -/
theorem natDegree_xiTildePoly {n : ℕ} (hn : 1 ≤ n) :
    (xiTildePoly n).natDegree = n - 1 := by
  have hn0 : n ≠ 0 := by omega
  simp only [xiTildePoly, hn0, ↓reduceIte]
  rw [Polynomial.natDegree_C_mul (xiScale_ne_zero n), natDegree_xiTildeUnscaled hn]

/-- For every $n \ge 1$, the leading coefficient of $\widetilde{\Xi}_n$ is
$(-1)^{n+1} / 2^{2n}$. -/
theorem leadingCoeff_xiTildePoly {n : ℕ} (hn : 1 ≤ n) :
    (xiTildePoly n).leadingCoeff = (-1 : ℝ) ^ (n + 1) / (2 ^ (2 * n) : ℝ) := by
  have hn0 : n ≠ 0 := by omega
  rw [Polynomial.leadingCoeff, natDegree_xiTildePoly hn]
  simp only [xiTildePoly, hn0, ↓reduceIte, Polynomial.coeff_C_mul]
  rw [xiTildeUnscaled, Polynomial.finsetSum_coeff, Finset.sum_eq_single (n - 1)]
  · simp only [Polynomial.coeff_C_mul_X_pow, ↓reduceIte]
    have hidx : 2 * (n - 1) + 1 = 2 * n - 1 := by omega
    rw [hidx, coeff_xiOddPoly_top hn]
    dsimp [xiScale]
    have hpow : (2 : ℝ) ^ (4 * n - 1) = (2 : ℝ) ^ (2 * n) * (2 : ℝ) ^ (2 * n - 1) := by
      rw [← pow_add]
      congr 1
      omega
    have h2_1 : (2 : ℝ) ^ (2 * n) ≠ 0 := pow_ne_zero _ (by norm_num)
    have h2_2 : (2 : ℝ) ^ (2 * n - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
    have hfac : ((2 * n - 1).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    rw [hpow]
    field_simp [h2_1, h2_2, hfac]
  · intro i _ hne
    rw [Polynomial.coeff_C_mul_X_pow]
    simp [hne.symm]
  · intro hnot
    exact (hnot (Finset.mem_range.mpr (by omega))).elim

private lemma xiTildePoly_ne_zero {n : ℕ} (hn : 1 ≤ n) : xiTildePoly n ≠ 0 := by
  intro h0
  have hlc := leadingCoeff_xiTildePoly hn
  rw [h0, Polynomial.leadingCoeff_zero] at hlc
  have hnum : (-1 : ℝ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hden : (2 : ℝ) ^ (2 * n) ≠ 0 := pow_ne_zero _ (by norm_num)
  exact div_ne_zero hnum hden hlc.symm

/-! ### Real Zeros of $\widetilde{\Xi}_n$ in $(0, 1)$ -/

/-- For every $n \ge 2$, $\widetilde{\Xi}_n$ has $n - 1$ strictly increasing roots in $(0, 1)$. -/
theorem exists_strictMono_zeros_xiTildePoly {n : ℕ} (hn : 2 ≤ n) :
    ∃ x : Fin (n - 1) → ℝ,
      StrictMono x ∧
      (∀ k, 0 < x k) ∧
      (∀ k, x k < 1) ∧
      (∀ k, (xiTildePoly n).eval (x k) = 0) := by
  obtain ⟨r, hr_mono, hr_neg, hr_root, _, hr_mid⟩ :=
    Polynomial.exists_strictMono_roots_eulerianPolyB (by omega : 1 ≤ 2 * n - 1)
  have hmid : r ⟨n - 1, by omega⟩ = -1 := hr_mid (n - 1) (by omega)
  let t : Fin (n - 1) → ℝ := fun k ↦
    (1 + r ⟨n + k.1, by omega⟩) / (1 - r ⟨n + k.1, by omega⟩)
  have hr_gt_neg1 : ∀ k : Fin (n - 1), -1 < r ⟨n + k.1, by omega⟩ := by
    intro k
    rw [← hmid]
    exact hr_mono (Fin.mk_lt_mk.mpr (by omega))
  have ht_pos : ∀ k : Fin (n - 1), 0 < t k := by
    intro k
    dsimp [t]
    have h1 := hr_gt_neg1 k
    have h2 := hr_neg ⟨n + k.1, by omega⟩
    exact div_pos (by linarith) (by linarith)
  have ht_lt_one : ∀ k : Fin (n - 1), t k < 1 := by
    intro k
    dsimp [t]
    have h2 := hr_neg ⟨n + k.1, by omega⟩
    rw [div_lt_one (by linarith)]
    linarith
  have ht_mono : StrictMono t := by
    intro k₁ k₂ hk
    dsimp [t]
    have h1 := hr_neg ⟨n + k₁.1, by omega⟩
    have h2 := hr_neg ⟨n + k₂.1, by omega⟩
    have hrlt : r ⟨n + k₁.1, by omega⟩ < r ⟨n + k₂.1, by omega⟩ :=
      hr_mono (Fin.mk_lt_mk.mpr (by omega))
    rw [div_lt_div_iff₀ (by linarith) (by linarith)]
    nlinarith
  refine ⟨fun k ↦ (t k) ^ 2, ?_, ?_, ?_, ?_⟩
  · intro k₁ k₂ hk
    have hlt := ht_mono hk
    have hpos := ht_pos k₁
    nlinarith
  · intro k
    exact sq_pos_of_pos (ht_pos k)
  · intro k
    have hpos := ht_pos k
    have hlt := ht_lt_one k
    nlinarith
  · intro k
    rw [xiTildePoly_eval_sq,
      xiPoly_eval_eq (by omega : 1 ≤ n) (ht_pos k).ne' (by linarith [ht_pos k])]
    have harg : -((1 - t k) / (1 + t k)) = r ⟨n + k.1, by omega⟩ := by
      dsimp [t]
      have h1 := hr_gt_neg1 k
      have h2 := hr_neg ⟨n + k.1, by omega⟩
      field_simp [show (1 : ℝ) - r ⟨n + k.1, by omega⟩ ≠ 0 by linarith]
      ring
    rw [harg, hr_root ⟨n + k.1, by omega⟩, mul_zero]

/-- The $k$-th zero $x_{n,k} \in (0, 1)$ of $\widetilde{\Xi}_n$ ($k \in \mathrm{Fin}(n - 1)$) for
$n \ge 2$, ordered increasingly as $0 < x_{n,0} < \cdots < x_{n,n-2} < 1$. -/
noncomputable def zeroXiTilde (n : ℕ) : Fin (n - 1) → ℝ :=
  if hn : 2 ≤ n then (exists_strictMono_zeros_xiTildePoly hn).choose else fun _ ↦ 0

/-- For $n \ge 2$, the zeros $k \mapsto x_{n,k}$ of $\widetilde{\Xi}_n$ are strictly increasing. -/
theorem strictMono_zeroXiTilde {n : ℕ} (hn : 2 ≤ n) : StrictMono (zeroXiTilde n) := by
  simpa [zeroXiTilde, hn] using (exists_strictMono_zeros_xiTildePoly hn).choose_spec.1

/-- For $n \ge 2$, every zero $x_{n,k}$ satisfies $0 < x_{n,k}$. -/
theorem zeroXiTilde_pos {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1)) : 0 < zeroXiTilde n k := by
  simpa [zeroXiTilde, hn] using (exists_strictMono_zeros_xiTildePoly hn).choose_spec.2.1 k

/-- For $n \ge 2$, every zero $x_{n,k}$ satisfies $x_{n,k} < 1$. -/
theorem zeroXiTilde_lt_one {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1)) : zeroXiTilde n k < 1 := by
  simpa [zeroXiTilde, hn] using (exists_strictMono_zeros_xiTildePoly hn).choose_spec.2.2.1 k

/-- For $n \ge 2$, $\widetilde{\Xi}_n(x_{n,k}) = 0$ for every $k \in \mathrm{Fin}(n - 1)$. -/
theorem xiTildePoly_eval_zeroXiTilde {n : ℕ} (hn : 2 ≤ n) (k : Fin (n - 1)) :
    (xiTildePoly n).eval (zeroXiTilde n k) = 0 := by
  simpa [zeroXiTilde, hn] using (exists_strictMono_zeros_xiTildePoly hn).choose_spec.2.2.2 k

private lemma eq_C_leadingCoeff_mul_prod_X_sub_C {P : ℝ[X]} {d : ℕ} (hP : P ≠ 0)
    (hdeg : P.natDegree = d) {r : Fin d → ℝ} (hr : StrictMono r) (hroot : ∀ i, P.eval (r i) = 0) :
    P = Polynomial.C P.leadingCoeff * ∏ i : Fin d, (Polynomial.X - Polynomial.C (r i)) := by
  induction d generalizing P with
  | zero =>
    rw [Finset.univ_eq_empty, Finset.prod_empty, mul_one, Polynomial.leadingCoeff, hdeg]
    exact Polynomial.eq_C_of_natDegree_eq_zero hdeg
  | succ d ih =>
    let last : Fin (d + 1) := Fin.last d
    obtain ⟨Q, hPQ⟩ := Polynomial.dvd_iff_isRoot.mpr (hroot last)
    have hQ0 : Q ≠ 0 := right_ne_zero_of_mul (hPQ ▸ hP)
    have hXsub_mon : (Polynomial.X - Polynomial.C (r last)).Monic :=
      Polynomial.monic_X_sub_C (r last)
    have hQ_deg : Q.natDegree = d := by
      have h1 := congr_arg Polynomial.natDegree hPQ
      rw [hdeg, hXsub_mon.natDegree_mul' hQ0, Polynomial.natDegree_X_sub_C] at h1
      omega
    have hQ_lc : Q.leadingCoeff = P.leadingCoeff := by
      have h1 := congr_arg Polynomial.leadingCoeff hPQ
      rwa [Polynomial.leadingCoeff_mul, hXsub_mon.leadingCoeff, one_mul, eq_comm] at h1
    have hQ_root : ∀ i : Fin d, Q.eval (r i.castSucc) = 0 := by
      intro i
      have h0 : P.eval (r i.castSucc) = 0 := hroot i.castSucc
      rw [hPQ, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at h0
      have hne : r i.castSucc - r last ≠ 0 :=
        sub_ne_zero.mpr (ne_of_lt (hr (Fin.castSucc_lt_last i)))
      exact (mul_eq_zero.mp h0).resolve_left hne
    have hQ_prod := ih hQ0 hQ_deg
      (fun i j hij ↦ hr (Fin.castSucc_lt_castSucc_iff.mpr hij)) hQ_root
    conv_lhs => rw [hPQ, hQ_prod, hQ_lc]
    rw [← mul_assoc,
      mul_comm (Polynomial.X - Polynomial.C (r last)) (Polynomial.C P.leadingCoeff),
      mul_assoc (Polynomial.C P.leadingCoeff),
      mul_comm (Polynomial.X - Polynomial.C (r last)),
      ← Fin.prod_univ_castSucc (fun i ↦ Polynomial.X - Polynomial.C (r i))]

/-- Complete factorization of $\widetilde{\Xi}_n$ over $\mathbb{R}$ for $n \ge 2$:
$\widetilde{\Xi}_n(X) = \frac{(-1)^{n+1}}{2^{2n}} \prod_{k=0}^{n-2} (X - x_{n,k})$. -/
theorem xiTildePoly_eq_prod {n : ℕ} (hn : 2 ≤ n) :
    xiTildePoly n =
      Polynomial.C ((xiTildePoly n).leadingCoeff) *
        ∏ k : Fin (n - 1), (Polynomial.X - Polynomial.C (zeroXiTilde n k)) :=
  eq_C_leadingCoeff_mul_prod_X_sub_C (xiTildePoly_ne_zero (by omega))
    (natDegree_xiTildePoly (by omega)) (strictMono_zeroXiTilde hn)
    (xiTildePoly_eval_zeroXiTilde hn)

private lemma eulerianPolyB_three_eval (R : Type*) [Ring R] (z : R) :
    (Polynomial.eulerianPolyB R 3).eval z = 1 + 23 * z + 23 * z ^ 2 + z ^ 3 := by
  rw [Polynomial.eulerianPolyB_def, eval_finset_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    Polynomial.C_mul_X_pow_eq_monomial, Polynomial.eval_monomial]
  have hb0 : Nat.eulerianNumberB 3 0 = 1 := rfl
  have hb1 : Nat.eulerianNumberB 3 1 = 23 := by decide
  have hb2 : Nat.eulerianNumberB 3 2 = 23 := by decide
  have hb3 : Nat.eulerianNumberB 3 3 = 1 := rfl
  rw [hb0, hb1, hb2, hb3]
  simp only [Nat.cast_one, Nat.cast_ofNat, pow_zero, mul_one, pow_one, one_mul, add_assoc]

/-- Concrete non-vacuity check at $n = 2$: the unique zero of $\widetilde{\Xi}_2$ in $(0, 1)$ is
$x_{2,0} = 5/6$. -/
theorem zeroXiTilde_two : zeroXiTilde 2 ⟨0, by omega⟩ = 5 / 6 := by
  have heval : (xiTildePoly 2).eval (5 / 6) = 0 := by
    let t : ℝ := Real.sqrt (5 / 6)
    have ht_sq : t ^ 2 = 5 / 6 := Real.sq_sqrt (by norm_num)
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (by norm_num)
    rw [← ht_sq, xiTildePoly_eval_sq,
      xiPoly_eval_eq (by omega : 1 ≤ 2) ht_pos.ne' (by linarith)]
    rw [eulerianPolyB_three_eval]
    have h1t : 1 + t ≠ 0 := by linarith
    have hB :
        1 + 23 * (-((1 - t) / (1 + t))) + 23 * (-((1 - t) / (1 + t))) ^ 2 +
          (-((1 - t) / (1 + t))) ^ 3 = 0 := by
      field_simp [h1t]
      nlinarith [ht_sq]
    rw [hB, mul_zero]
  have hprod := congr_arg (Polynomial.eval (5 / 6 : ℝ)) (xiTildePoly_eq_prod (by omega : 2 ≤ 2))
  rw [heval, Polynomial.eval_mul, Polynomial.eval_C,
    Finset.prod_eq_single ⟨0, by omega⟩] at hprod
  · simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C] at hprod
    obtain hlc | hzero := mul_eq_zero.mp hprod.symm
    · rw [leadingCoeff_xiTildePoly (by omega : 1 ≤ 2)] at hlc
      norm_num at hlc
    · linarith
  · intro k _ hk
    fin_cases k
    exact (hk rfl).elim
  · intro hnot
    exact (hnot (Finset.mem_univ _)).elim

/-! ### Empirical Zero Measure, Empirical CDF, and Stieltjes Transform -/

private lemma measure_smul_apply (c : ℝ≥0∞) (μ : Measure ℝ) (A : Set ℝ) :
    (c • μ) A = c * μ A := rfl

private lemma measure_finset_sum_apply {α : Type*} [MeasurableSpace α] {ι : Type*}
    (s : Finset ι) (μ : ι → Measure α) (A : Set α) :
    (∑ k ∈ s, μ k) A = ∑ k ∈ s, μ k A := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

private noncomputable def empiricalZeroRawMeasure (n : ℕ) : Measure ℝ :=
  if 2 ≤ n then
    (((n - 1 : ℕ) : ℝ≥0∞)⁻¹) • ∑ k : Fin (n - 1), Measure.dirac (zeroXiTilde n k)
  else
    Measure.dirac (1 / 2)

private lemma isProbabilityMeasure_empiricalZeroRawMeasure (n : ℕ) :
    IsProbabilityMeasure (empiricalZeroRawMeasure n) := by
  constructor
  by_cases hn : 2 ≤ n
  · simp only [empiricalZeroRawMeasure, hn, ↓reduceIte]
    calc
      (((n - 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ k : Fin (n - 1), Measure.dirac (zeroXiTilde n k)) Set.univ
        = (((n - 1 : ℕ) : ℝ≥0∞)⁻¹) *
            (∑ k : Fin (n - 1), Measure.dirac (zeroXiTilde n k)) Set.univ := rfl
      _ = (((n - 1 : ℕ) : ℝ≥0∞)⁻¹) *
            ∑ k : Fin (n - 1), Measure.dirac (zeroXiTilde n k) Set.univ := by
          rw [measure_finset_sum_apply]
      _ = (((n - 1 : ℕ) : ℝ≥0∞)⁻¹) * ((n - 1 : ℕ) : ℝ≥0∞) := by simp
      _ = 1 :=
          ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (by omega)) (ENNReal.natCast_ne_top _)
  · simp [empiricalZeroRawMeasure, hn]

/-- The empirical zero counting probability measure
$\mu_n = \frac{1}{n-1} \sum_{k=0}^{n-2} \delta_{x_{n,k}}$ on $\mathbb{R}$ for $n \ge 2$
(`eq:mu-n-def`), and $\delta_{1/2}$ for $n < 2$. -/
noncomputable def empiricalZeroMeasure (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨empiricalZeroRawMeasure n, isProbabilityMeasure_empiricalZeroRawMeasure n⟩

/-- Underlying measure expansion of `empiricalZeroMeasure n` for $n \ge 2$. -/
theorem empiricalZeroMeasure_coe_of_two_le {n : ℕ} (hn : 2 ≤ n) :
    (empiricalZeroMeasure n : Measure ℝ) =
      (((n - 1 : ℕ) : ℝ≥0∞)⁻¹) • ∑ k : Fin (n - 1), Measure.dirac (zeroXiTilde n k) := by
  simp [empiricalZeroMeasure, empiricalZeroRawMeasure, hn]

/-- For $n \ge 2$, $\mu_n((0, 1)^c) = 0$. -/
theorem empiricalZeroMeasure_Ioo_compl {n : ℕ} (hn : 2 ≤ n) :
    (empiricalZeroMeasure n : Measure ℝ) (Set.Ioo (0 : ℝ) 1)ᶜ = 0 := by
  rw [empiricalZeroMeasure_coe_of_two_le hn, measure_smul_apply, measure_finset_sum_apply,
    mul_eq_zero]
  right
  refine Finset.sum_eq_zero fun k _ ↦ ?_
  rw [Measure.dirac_apply (zeroXiTilde n k) (Set.Ioo (0 : ℝ) 1)ᶜ]
  have h1 := zeroXiTilde_pos hn k
  have h2 := zeroXiTilde_lt_one hn k
  have hnot : zeroXiTilde n k ∉ (Set.Ioo (0 : ℝ) 1)ᶜ := by
    simp only [Set.mem_compl_iff, Set.mem_Ioo, not_not]
    exact ⟨h1, h2⟩
  simp [hnot]

/-- For every $n \in \mathbb{N}$, $\mu_n([0, 1]^c) = 0$. -/
theorem empiricalZeroMeasure_Icc_compl (n : ℕ) :
    (empiricalZeroMeasure n : Measure ℝ) (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
  by_cases hn : 2 ≤ n
  · refine measure_mono_null ?_ (empiricalZeroMeasure_Ioo_compl hn)
    intro x hx
    simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_Ioo] at hx ⊢
    intro h
    exact hx ⟨h.1.le, h.2.le⟩
  · simp [empiricalZeroMeasure, empiricalZeroRawMeasure, hn]
    norm_num

/-- The empirical cumulative distribution function $F_n(x) = \mu_n((-\infty, x])$ on
$\mathbb{R}$. -/
noncomputable def empiricalCdf (n : ℕ) (x : ℝ) : ℝ :=
  ProbabilityTheory.cdf (empiricalZeroMeasure n) x

/-- Finite-count formula $F_n(x) = \frac{1}{n-1} \#\{k : x_{n,k} \le x\}$ for $n \ge 2$. -/
theorem empiricalCdf_eq_card {n : ℕ} (hn : 2 ≤ n) (x : ℝ) :
    empiricalCdf n x =
      ((Finset.univ.filter fun k : Fin (n - 1) ↦ zeroXiTilde n k ≤ x).card : ℝ) / (n - 1 : ℝ) := by
  rw [empiricalCdf, ProbabilityTheory.cdf_eq_real, Measure.real,
    empiricalZeroMeasure_coe_of_two_le hn, measure_smul_apply, measure_finset_sum_apply]
  have hdirac :
      (∑ k : Fin (n - 1), Measure.dirac (zeroXiTilde n k) (Set.Iic x)) =
        ∑ k : Fin (n - 1), (Set.Iic x).indicator (1 : ℝ → ℝ≥0∞) (zeroXiTilde n k) :=
    Finset.sum_congr rfl fun k _ ↦ Measure.dirac_apply (zeroXiTilde n k) (Set.Iic x)
  rw [hdirac, ENNReal.toReal_mul]
  have hsum :
      (∑ k : Fin (n - 1), (Set.Iic x).indicator (1 : ℝ → ℝ≥0∞) (zeroXiTilde n k)) =
        ((Finset.univ.filter fun k : Fin (n - 1) ↦ zeroXiTilde n k ≤ x).card : ℝ≥0∞) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hle : zeroXiTilde n k ≤ x <;> simp [hle]
  rw [hsum, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast,
    Nat.cast_sub (by omega), Nat.cast_one, inv_mul_eq_div]

/-- The normalized logarithmic derivative
$s_n(z) = \frac{1}{n-1} \frac{\widetilde{\Xi}_n'(z)}{\widetilde{\Xi}_n(z)}$ on $\mathbb{C}$. -/
noncomputable def stieltjesEmpirical (n : ℕ) (z : ℂ) : ℂ :=
  ((n - 1 : ℂ)⁻¹) * (Polynomial.derivative (xiTildePoly n)).aeval z / (xiTildePoly n).aeval z

private lemma aeval_derivative_prod_X_sub_C {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (r : ι → ℝ) (z : ℂ) :
    (Polynomial.derivative (∏ k ∈ s, (Polynomial.X - Polynomial.C (r k)))).aeval z =
      ∑ k ∈ s, ∏ j ∈ s.erase k, (z - (r j : ℂ)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Polynomial.derivative_mul, Polynomial.derivative_sub,
      Polynomial.derivative_X, Polynomial.derivative_C, sub_zero, one_mul, map_add, map_mul,
      Finset.sum_insert ha, Finset.erase_insert ha, ih]
    simp only [map_prod, map_sub, Polynomial.aeval_X, Polynomial.aeval_C, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hak : a ≠ k := fun h ↦ ha (h ▸ hk)
    have hnot : a ∉ s.erase k := fun hmem ↦ ha (Finset.mem_of_mem_erase hmem)
    rw [Finset.erase_insert_of_ne hak, Finset.prod_insert hnot]
    rfl

/-- Partial-fraction expansion $s_n(z) = \frac{1}{n-1}\sum_{k=0}^{n-2} (z - x_{n,k})^{-1}$ for
$n \ge 2$ and $z \notin \{x_{n,k}\}$. -/
theorem stieltjesEmpirical_eq_sum {n : ℕ} (hn : 2 ≤ n) {z : ℂ}
    (hz : ∀ k : Fin (n - 1), z ≠ (zeroXiTilde n k : ℂ)) :
    stieltjesEmpirical n z =
      ((n - 1 : ℂ)⁻¹) * ∑ k : Fin (n - 1), (z - (zeroXiTilde n k : ℂ))⁻¹ := by
  rw [stieltjesEmpirical, xiTildePoly_eq_prod hn, Polynomial.derivative_C_mul]
  simp only [map_mul, Polynomial.aeval_C, map_prod, aeval_derivative_prod_X_sub_C,
    map_sub, Polynomial.aeval_X]
  have hlc : (((xiTildePoly n).leadingCoeff : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, leadingCoeff_xiTildePoly (by omega)]
    exact div_ne_zero (pow_ne_zero _ (by norm_num)) (pow_ne_zero _ (by norm_num))
  have hprod_ne : (∏ k : Fin (n - 1), (z - (zeroXiTilde n k : ℂ))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ ↦ sub_ne_zero.mpr (hz k)
  have hsum :
      (∑ k : Fin (n - 1), ∏ j ∈ Finset.univ.erase k, (z - (zeroXiTilde n j : ℂ))) /
          (∏ k : Fin (n - 1), (z - (zeroXiTilde n k : ℂ))) =
        ∑ k : Fin (n - 1), (z - (zeroXiTilde n k : ℂ))⁻¹ := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsplit := Finset.mul_prod_erase Finset.univ
      (fun j : Fin (n - 1) ↦ z - (zeroXiTilde n j : ℂ)) (Finset.mem_univ k)
    have hA_ne : (∏ j ∈ Finset.univ.erase k, (z - (zeroXiTilde n j : ℂ))) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ ↦ sub_ne_zero.mpr (hz j)
    have hB_ne : z - (zeroXiTilde n k : ℂ) ≠ 0 := sub_ne_zero.mpr (hz k)
    rw [← hsplit]
    field_simp [hA_ne, hB_ne]
  calc
    ((n - 1 : ℂ)⁻¹) *
        ((((xiTildePoly n).leadingCoeff : ℝ) : ℂ) *
          ∑ k : Fin (n - 1), ∏ j ∈ Finset.univ.erase k, (z - (zeroXiTilde n j : ℂ))) /
      ((((xiTildePoly n).leadingCoeff : ℝ) : ℂ) *
        ∏ k : Fin (n - 1), (z - (zeroXiTilde n k : ℂ)))
      = ((n - 1 : ℂ)⁻¹) *
          ((∑ k : Fin (n - 1), ∏ j ∈ Finset.univ.erase k, (z - (zeroXiTilde n j : ℂ))) /
            (∏ k : Fin (n - 1), (z - (zeroXiTilde n k : ℂ)))) := by
        field_simp [hlc, hprod_ne]
    _ = ((n - 1 : ℂ)⁻¹) * ∑ k : Fin (n - 1), (z - (zeroXiTilde n k : ℂ))⁻¹ := by rw [hsum]

private lemma integrable_finset_sum_measure_aux {α E ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] (s : Finset ι) (μ : ι → Measure α) (f : α → E)
    (hf : ∀ k ∈ s, Integrable f (μ k)) :
    Integrable f (∑ k ∈ s, μ k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add_measure
      (ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk))

private lemma integral_finset_sum_measure {α E ι : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : Finset ι) (μ : ι → Measure α) (f : α → E)
    (hf : ∀ k ∈ s, Integrable f (μ k)) :
    (∫ x, f x ∂(∑ k ∈ s, μ k)) = ∑ k ∈ s, ∫ x, f x ∂(μ k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      MeasureTheory.integral_add_measure (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_measure_aux s μ f
          fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)),
      ih fun k hk ↦ hf k (Finset.mem_insert_of_mem hk)]

private lemma integrable_dirac_of_measurable {α E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [SecondCountableTopology E]
    [MeasurableSpace E] [BorelSpace E] {f : α → E} (hf : Measurable f) (a : α) :
    Integrable f (Measure.dirac a) :=
  ⟨hf.aestronglyMeasurable, by
    rw [HasFiniteIntegral, MeasureTheory.lintegral_dirac' _ hf.eNorm]
    exact eNorm_ne_top.lt_top⟩

/-- Stieltjes transform integral representation (`eq:sn-Stieltjes`):
$s_n(z) = \int_{\mathbb{R}} \frac{1}{z - x}\,\mu_n(dx)$ for $n \ge 2$ and $z \notin [0, 1]$. -/
theorem stieltjesEmpirical_eq_integral {n : ℕ} (hn : 2 ≤ n) {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (0 : ℝ) 1) :
    stieltjesEmpirical n z =
      ∫ x : ℝ, (z - (x : ℂ))⁻¹ ∂(empiricalZeroMeasure n : Measure ℝ) := by
  have hz_roots : ∀ k : Fin (n - 1), z ≠ (zeroXiTilde n k : ℂ) := by
    intro k hzk
    apply hz
    refine ⟨zeroXiTilde n k, ?_, hzk.symm⟩
    exact ⟨(zeroXiTilde_pos hn k).le, (zeroXiTilde_lt_one hn k).le⟩
  have hmeas : Measurable fun x : ℝ ↦ (z - (x : ℂ))⁻¹ :=
    (measurable_const.sub Complex.continuous_ofReal.measurable).inv
  rw [stieltjesEmpirical_eq_sum hn hz_roots, empiricalZeroMeasure_coe_of_two_le hn,
    integral_smul_measure, integral_finset_sum_measure]
  · simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one, Complex.real_smul, Complex.ofReal_inv,
      Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_one]
  · intro k _
    exact integrable_dirac_of_measurable hmeas _

/-- Relation to Mathlib's `MeasureTheory.resolventTransform`:
$\mathrm{resolventTransform}(\mu_n, z) = -s_n(z)$ for $n \ge 2$ and $z \notin [0, 1]$. -/
theorem resolventTransform_empiricalZeroMeasure {n : ℕ} (hn : 2 ≤ n) {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (0 : ℝ) 1) :
    MeasureTheory.resolventTransform (empiricalZeroMeasure n : Measure ℝ) z =
      -stieltjesEmpirical n z := by
  rw [stieltjesEmpirical_eq_integral hn hz, MeasureTheory.resolventTransform_apply, ← integral_neg]
  refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
  simp [resolvent, ← inv_neg]

/-! ### Type B Eulerian Ratio Limit and Logarithmic Derivative of $\widetilde{\Xi}_n$ -/

private def sigmaAntidiagonalEquiv :
    (Σ n : ℕ, ↥(Finset.antidiagonal n)) ≃ ℕ × ℕ where
  toFun s := s.2.1
  invFun p := ⟨p.1 + p.2, ⟨p, Finset.mem_antidiagonal.mpr rfl⟩⟩
  left_inv := by
    rintro ⟨n, ⟨p, hp⟩⟩
    obtain rfl : p.1 + p.2 = n := Finset.mem_antidiagonal.mp hp
    rfl
  right_inv _ := rfl

private lemma tsum_prod_eq_tsum_antidiagonal {g : ℕ × ℕ → ℝ}
    (hg : Summable fun p : ℕ × ℕ ↦ ‖g p‖) :
    (∑' p : ℕ × ℕ, g p) = ∑' n : ℕ, ∑ k ∈ Finset.antidiagonal n, g k := by
  let e := sigmaAntidiagonalEquiv
  have hsum : Summable fun c ↦ g (e c) := e.summable_iff.mpr hg.of_norm
  rw [← e.tsum_eq g, hsum.tsum_sigma' fun _ ↦ Summable.of_finite]
  refine tsum_congr fun n ↦ ?_
  exact Finset.tsum_subtype (Finset.antidiagonal n) g

private lemma summable_norm_one_sub_X_mul {g : PowerSeries ℝ} {x : ℝ}
    (hg : Summable fun k : ℕ ↦ ‖g.coeff k * x ^ k‖) :
    Summable fun k : ℕ ↦ ‖((1 - PowerSeries.X) * g).coeff k * x ^ k‖ := by
  have hshift :
      Summable fun k : ℕ ↦
        if k = 0 then (0 : ℝ) else |x| * ‖g.coeff (k - 1) * x ^ (k - 1)‖ := by
    rw [← summable_nat_add_iff 1]
    simpa using hg.mul_left |x|
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (hg.add hshift)
  rw [sub_mul, one_mul, map_sub]
  cases k with
  | zero =>
    simp only [pow_zero, mul_one, PowerSeries.coeff_zero_X_mul, sub_zero, Real.norm_eq_abs,
      ↓reduceIte, add_zero, le_rfl]
  | succ k =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp only [Real.norm_eq_abs, abs_mul, abs_pow, Nat.add_eq_zero_iff, one_ne_zero, and_false,
      ↓reduceIte, Nat.add_sub_cancel, pow_succ']
    calc
      |g.coeff (k + 1) - g.coeff k| * (|x| * |x| ^ k)
        ≤ (|g.coeff (k + 1)| + |g.coeff k|) * (|x| * |x| ^ k) :=
          mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)
      _ = |g.coeff (k + 1)| * (|x| * |x| ^ k) + |x| * (|g.coeff k| * |x| ^ k) := by ring

private lemma tsum_one_sub_X_mul_coeff {f : PowerSeries ℝ} {x : ℝ} (hx : |x| < 1)
    (hf : Summable fun k : ℕ ↦ ‖f.coeff k * x ^ k‖) :
    (∑' k : ℕ, ((1 - PowerSeries.X) * f).coeff k * x ^ k) =
      (1 - x) * ∑' k : ℕ, f.coeff k * x ^ k := by
  have hgeom : Summable fun k : ℕ ↦ ‖x ^ k‖ := by
    simpa [Real.norm_eq_abs, abs_pow] using summable_geometric_of_abs_lt_one hx
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt (abs_lt.mp hx).2)
  have hgeom_val : (∑' k : ℕ, x ^ k) = (1 - x)⁻¹ := tsum_geometric_of_abs_lt_one hx
  have hnorm_diff := summable_norm_one_sub_X_mul hf
  have hprod_norm :
      Summable fun p : ℕ × ℕ ↦
        ‖x ^ p.1 * (((1 - PowerSeries.X) * f).coeff p.2 * x ^ p.2)‖ := by
    simpa only [norm_mul] using hgeom.mul_of_nonneg hnorm_diff
      (fun _ ↦ norm_nonneg _) (fun _ ↦ norm_nonneg _)
  have hcauchy := tsum_mul_tsum_of_summable_norm hgeom hnorm_diff
  rw [hgeom_val, tsum_prod_eq_tsum_antidiagonal hprod_norm] at hcauchy
  have hanti :
      (∑' n : ℕ, ∑ k ∈ Finset.antidiagonal n,
          x ^ k.1 * (((1 - PowerSeries.X) * f).coeff k.2 * x ^ k.2)) =
        ∑' n : ℕ, f.coeff n * x ^ n := by
    refine tsum_congr fun n ↦ ?_
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    dsimp only
    have hterm :
        ∀ m ∈ Finset.range (n + 1),
          x ^ m * (((1 - PowerSeries.X) * f).coeff (n - m) * x ^ (n - m)) =
            (((1 - PowerSeries.X) * f).coeff (n - m)) * x ^ n := by
      intro m hm
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      calc
        x ^ m * (((1 - PowerSeries.X) * f).coeff (n - m) * x ^ (n - m))
          = (((1 - PowerSeries.X) * f).coeff (n - m)) * (x ^ m * x ^ (n - m)) := by ring
        _ = (((1 - PowerSeries.X) * f).coeff (n - m)) * x ^ n := by
            rw [← pow_add, Nat.add_sub_of_le hmn]
    have hreflect :
        (∑ i ∈ Finset.range (n + 1), ((1 - PowerSeries.X) * f).coeff (n - i)) =
          ∑ i ∈ Finset.range (n + 1), ((1 - PowerSeries.X) * f).coeff i := by
      refine Finset.sum_bij (fun i _ ↦ n - i) ?_ ?_ ?_ ?_
      · intro i hi
        rw [Finset.mem_range] at hi ⊢
        omega
      · intro i₁ hi₁ i₂ hi₂ heq
        rw [Finset.mem_range] at hi₁ hi₂
        omega
      · intro j hj
        rw [Finset.mem_range] at hj
        exact ⟨n - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _
        rfl
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hreflect]
    congr 1
    clear hterm hreflect
    induction n with
    | zero => simp [sub_mul, PowerSeries.coeff_zero_X_mul]
    | succ n ih =>
      rw [Finset.sum_range_succ, ih, sub_mul, one_mul, map_sub, PowerSeries.coeff_succ_X_mul]
      ring
  rw [hanti] at hcauchy
  exact (inv_mul_eq_iff_eq_mul₀ h1x).mp hcauchy

/-- Generating-series identity $S_m(x) = (1 - x)^{-(m+1)} B_m(x)$ for $|x| < 1$. -/
theorem oddPowerSeries_eq_div_pow_mul_eulerianPolyB {m : ℕ} {x : ℝ} (hx : |x| < 1) :
    oddPowerSeries m x = (1 - x) ^ (-(m + 1 : ℤ)) * (Polynomial.eulerianPolyB ℝ m).eval x := by
  let f : PowerSeries ℝ := PowerSeries.mk fun k : ℕ ↦ ((2 * k + 1 : ℕ) : ℝ) ^ m
  have hf_norm : ∀ d : ℕ, Summable fun k : ℕ ↦ ‖((1 - PowerSeries.X) ^ d * f).coeff k * x ^ k‖ := by
    intro d
    induction d with
    | zero =>
      simp only [pow_zero, one_mul, f, PowerSeries.coeff_mk, Nat.cast_add, Nat.cast_mul,
        Nat.cast_ofNat, Nat.cast_one, Real.norm_eq_abs]
      refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun k ↦ ?_)
        (summable_oddPowerSeries (m := m) (x := |x|) (by simpa using hx))
      rw [abs_mul, abs_of_nonneg (by positivity), abs_pow]
    | succ d ih =>
      have hpow : (1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1) * f =
          (1 - PowerSeries.X) * ((1 - PowerSeries.X) ^ d * f) := by
        rw [pow_succ', mul_assoc]
      rw [hpow]
      exact summable_norm_one_sub_X_mul ih
  have hind :
      ∀ d : ℕ,
        (∑' k : ℕ, ((1 - PowerSeries.X) ^ d * f).coeff k * x ^ k) =
          (1 - x) ^ d * oddPowerSeries m x := by
    intro d
    induction d with
    | zero =>
      simp [f, oddPowerSeries_def]
    | succ d ih =>
      have hpow : (1 - PowerSeries.X : PowerSeries ℝ) ^ (d + 1) * f =
          (1 - PowerSeries.X) * ((1 - PowerSeries.X) ^ d * f) := by
        rw [pow_succ', mul_assoc]
      rw [hpow, tsum_one_sub_X_mul_coeff hx (hf_norm d), ih, pow_succ', mul_assoc]
  have hgen := hind (m + 1)
  have hps := PowerSeries.one_sub_X_pow_mul_sum_two_mul_add_one_pow (R := ℝ) m
  have hps_eq : (1 - PowerSeries.X : PowerSeries ℝ) ^ (m + 1) * f =
      (Polynomial.eulerianPolyB ℝ m : PowerSeries ℝ) := hps
  rw [hps_eq] at hgen
  have hpoly_tsum :
      (∑' k : ℕ, ((Polynomial.eulerianPolyB ℝ m : PowerSeries ℝ).coeff k) * x ^ k) =
        (Polynomial.eulerianPolyB ℝ m).eval x := by
    rw [tsum_eq_sum (s := Finset.range (m + 1))]
    · rw [Polynomial.eval_eq_sum_range'
        (Nat.lt_succ_of_le (Polynomial.natDegree_eulerianPolyB_le ℝ m))]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Polynomial.coeff_coe]
    · intro k hk
      have hmk : m < k := Nat.lt_of_not_ge fun hle ↦
        hk (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))
      rw [Polynomial.coeff_coe, Polynomial.coeff_eulerianPolyB,
        Nat.eulerianNumberB_eq_zero_of_lt hmk, Nat.cast_zero, zero_mul]
  rw [hpoly_tsum] at hgen
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr (ne_of_gt (abs_lt.mp hx).2)
  rw [zpow_neg]
  norm_cast
  rw [← div_eq_inv_mul, eq_div_iff (pow_ne_zero _ h1x), mul_comm]
  exact hgen.symm

/-- **Lemma `lemma:B-ratio`**: for every $x \in (0, 1)$,
$$\lim_{m \to \infty} \frac{1}{m}\,\frac{B_{m+1}(x)}{B_m(x)} = \frac{2(1 - x)}{-\log x}.$$ -/
theorem tendsto_eulerianPolyB_ratio {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Tendsto
      (fun m : ℕ ↦
        (1 / (m : ℝ)) *
          ((Polynomial.eulerianPolyB ℝ (m + 1)).eval x / (Polynomial.eulerianPolyB ℝ m).eval x))
      atTop (𝓝 (2 * (1 - x) / (-Real.log x))) := by
  have hxabs : |x| < 1 := abs_lt.mpr ⟨by linarith, hx1⟩
  have h1x : 1 - x ≠ 0 := by linarith
  have hlim :
      Tendsto
        (fun m : ℕ ↦
          (1 - x) * ((1 / (m : ℝ)) * (oddPowerSeries (m + 1) x / oddPowerSeries m x)))
        atTop (𝓝 ((1 - x) * (2 / (-Real.log x)))) :=
    (tendsto_oddPowerSeries_ratio hx0 hx1).const_mul (1 - x)
  have htarget : (1 - x) * (2 / (-Real.log x)) = 2 * (1 - x) / (-Real.log x) := by ring
  rw [htarget] at hlim
  refine hlim.congr fun m ↦ ?_
  have hSm := oddPowerSeries_eq_div_pow_mul_eulerianPolyB (m := m) hxabs
  have hSm1 := oddPowerSeries_eq_div_pow_mul_eulerianPolyB (m := m + 1) hxabs
  have hBm_ne : (Polynomial.eulerianPolyB ℝ m).eval x ≠ 0 :=
    (Polynomial.eval_eulerianPolyB_pos m hx0.le).ne'
  rw [hSm, hSm1]
  have hzpow :
      (1 - x) ^ (-((m + 1 : ℕ) + 1 : ℤ)) = (1 - x)⁻¹ * (1 - x) ^ (-(m + 1 : ℤ)) := by
    have hexp : -((m + 1 : ℕ) + 1 : ℤ) = (-1 : ℤ) + (-(m + 1 : ℤ)) := by push_cast; ring
    rw [hexp, zpow_add₀ h1x, zpow_neg_one]
  have hzpow_ne : (1 - x) ^ (-(m + 1 : ℤ)) ≠ 0 := zpow_ne_zero _ h1x
  rw [hzpow]
  field_simp [h1x, hBm_ne, hzpow_ne]

private lemma logDeriv_xiTilde_of_sq {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]
    [Algebra ℝ 𝕜] {n : ℕ} (hn : 1 ≤ n) {w : 𝕜} (hw0 : w ≠ 0) (hw1 : w ≠ 1) (hwm1 : w ≠ -1)
    (hB : (Polynomial.eulerianPolyB 𝕜 (2 * n - 1)).aeval ((w - 1) / (w + 1)) ≠ 0) :
    ((Polynomial.derivative (xiTildePoly n)).aeval (w ^ 2)) / ((xiTildePoly n).aeval (w ^ 2)) =
      (2 * (n : 𝕜) - 1) / (2 * w * (1 + w)) - 1 / (2 * w ^ 2) -
        (1 / (4 * w * (1 - w))) *
          ((Polynomial.eulerianPolyB 𝕜 (2 * n)).aeval ((w - 1) / (w + 1)) /
              (Polynomial.eulerianPolyB 𝕜 (2 * n - 1)).aeval ((w - 1) / (w + 1)) -
            ((4 * (n : 𝕜) - 1) * ((w - 1) / (w + 1)) + 1)) := by
  let P : 𝕜[X] := (xiTildePoly n).map (algebraMap ℝ 𝕜)
  let Q : 𝕜[X] := Polynomial.eulerianPolyB 𝕜 (2 * n - 1)
  let c : 𝕜 := (algebraMap ℝ 𝕜) (xiScale n)
  let u : 𝕜 := (w - 1) / (w + 1)
  have hc_ne : c ≠ 0 := by
    intro hc
    exact xiScale_ne_zero n ((algebraMap ℝ 𝕜).injective (by simpa [c] using hc))
  have hw_plus : w + 1 ≠ 0 := by
    intro h
    exact hwm1 (eq_neg_of_add_eq_zero_right (add_comm w 1 ▸ h))
  have h1_plus_w : 1 + w ≠ 0 := by rwa [add_comm]
  have h1_sub_w : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
  have hPeval : ∀ ζ : 𝕜, P.eval ζ = (xiTildePoly n).aeval ζ := fun ζ ↦ by
    simp [P, Polynomial.aeval_def, Polynomial.eval_map]
  have hPder_eval : ∀ ζ : 𝕜, (Polynomial.derivative P).eval ζ =
      (Polynomial.derivative (xiTildePoly n)).aeval ζ := fun ζ ↦ by
    simp [P, Polynomial.derivative_map, Polynomial.aeval_def, Polynomial.eval_map]
  have hQeval : ∀ ζ : 𝕜, Q.eval ζ = (Polynomial.eulerianPolyB 𝕜 (2 * n - 1)).aeval ζ := fun ζ ↦ by
    simp [Q]
  have hQ_ne : Q.eval u ≠ 0 := by rwa [hQeval]
  have hid_eq :
      (fun ζ : 𝕜 ↦ P.eval (ζ ^ 2)) =ᶠ[𝓝 w]
        fun ζ : 𝕜 ↦ c * ((1 + ζ) ^ (2 * n - 1) * ζ⁻¹) * Q.eval ((ζ - 1) / (ζ + 1)) := by
    let bad : Set 𝕜 := {(0 : 𝕜), (-1 : 𝕜)}
    have hopen : IsOpen badᶜ := (isClosed_singleton.union isClosed_singleton).isOpen_compl
    have hmem : w ∈ badᶜ := by simp [bad, hw0, hwm1]
    filter_upwards [hopen.mem_nhds hmem] with ζ hζ
    have hζ0 : ζ ≠ 0 := fun h ↦ hζ (Or.inl h)
    have hζm1 : ζ ≠ -1 := fun h ↦ hζ (Or.inr h)
    rw [hPeval (ζ ^ 2), xiTildePoly_aeval_sq_field, aeval_xiPoly_eq hn hζ0 hζm1, hQeval]
    have hneg : -((1 - ζ) / (1 + ζ)) = (ζ - 1) / (ζ + 1) := by
      have hζ1 : ζ + 1 ≠ 0 := fun h ↦ hζm1 (eq_neg_of_add_eq_zero_right (add_comm ζ 1 ▸ h))
      field_simp [hζ1, add_comm 1 ζ]
      ring
    dsimp [c, xiScale]
    rw [hneg, div_eq_mul_inv ((1 + ζ) ^ (2 * n - 1)) ζ]
  have hd_lhs : HasDerivAt (fun ζ : 𝕜 ↦ P.eval (ζ ^ 2))
      ((Polynomial.derivative P).eval (w ^ 2) * (2 * w)) w := by
    have hc := (P.hasDerivAt (w ^ 2)).comp w (hasDerivAt_pow 2 w)
    have heq :
        (Polynomial.derivative P).eval (w ^ 2) * (2 * w) =
          (Polynomial.derivative P).eval (w ^ 2) * (((2 : ℕ) : 𝕜) * w ^ (2 - 1)) := by
      push_cast
      ring
    exact heq ▸ hc
  have hd_rat : HasDerivAt (fun ζ : 𝕜 ↦ (1 + ζ) ^ (2 * n - 1) * ζ⁻¹)
      (((2 * n - 1 : ℕ) : 𝕜) * (1 + w) ^ (2 * n - 2) * w⁻¹ +
        (1 + w) ^ (2 * n - 1) * (-(w ^ 2)⁻¹)) w := by
    have h1 : HasDerivAt (fun ζ : 𝕜 ↦ (1 + ζ) ^ (2 * n - 1))
        (((2 * n - 1 : ℕ) : 𝕜) * (1 + w) ^ (2 * n - 2)) w := by
      have hlin : HasDerivAt (fun ζ : 𝕜 ↦ 1 + ζ) 1 w := (hasDerivAt_id w).const_add 1
      have hpow := (hasDerivAt_pow (2 * n - 1) (1 + w)).comp w hlin
      have hsub : 2 * n - 1 - 1 = 2 * n - 2 := by omega
      rw [hsub] at hpow
      simpa only [Function.comp_def, mul_one] using hpow
    have h2 : HasDerivAt (fun ζ : 𝕜 ↦ ζ⁻¹) (-(w ^ 2)⁻¹) w := hasDerivAt_inv hw0
    have hmul := h1.mul h2
    convert hmul using 1
  have hd_frac : HasDerivAt (fun ζ : 𝕜 ↦ (ζ - 1) / (ζ + 1)) (2 / (w + 1) ^ 2) w := by
    have hrew : (fun ζ : 𝕜 ↦ (ζ - 1) / (ζ + 1)) =ᶠ[𝓝 w] fun ζ : 𝕜 ↦ 1 - 2 / (ζ + 1) := by
      have hopen : IsOpen ({(-1 : 𝕜)}ᶜ) := isClosed_singleton.isOpen_compl
      filter_upwards [hopen.mem_nhds (by simpa using hwm1)] with ζ hζ
      have hζ1 : ζ + 1 ≠ 0 := fun h ↦ hζ (eq_neg_of_add_eq_zero_right (add_comm ζ 1 ▸ h))
      field_simp [hζ1]
      ring
    have hinv : HasDerivAt (fun ζ : 𝕜 ↦ 1 - 2 / (ζ + 1)) (2 / (w + 1) ^ 2) w := by
      have h1 : HasDerivAt (fun ζ : 𝕜 ↦ ζ + 1) 1 w := (hasDerivAt_id w).add_const 1
      have h2 := (hasDerivAt_inv hw_plus).comp w h1
      have h3 := (h2.const_mul (2 : 𝕜)).const_sub (1 : 𝕜)
      have hval : (2 : 𝕜) / (w + 1) ^ 2 = -(2 * (-((w + 1) ^ 2)⁻¹ * 1)) := by
        field_simp [hw_plus]
      have hfun :
          (fun ζ : 𝕜 ↦ 1 - 2 / (ζ + 1)) =
            fun x : 𝕜 ↦ 1 - 2 * ((fun y : 𝕜 ↦ y⁻¹) ∘ fun ζ : 𝕜 ↦ ζ + 1) x := by
        ext ζ
        simp [div_eq_mul_inv]
      exact hfun ▸ hval ▸ h3
    exact hinv.congr_of_eventuallyEq hrew
  have hd_rhs : HasDerivAt
      (fun ζ : 𝕜 ↦ c * ((1 + ζ) ^ (2 * n - 1) * ζ⁻¹) * Q.eval ((ζ - 1) / (ζ + 1)))
      (c * (((2 * n - 1 : ℕ) : 𝕜) * (1 + w) ^ (2 * n - 2) * w⁻¹ +
          (1 + w) ^ (2 * n - 1) * (-(w ^ 2)⁻¹)) * Q.eval u +
        c * ((1 + w) ^ (2 * n - 1) * w⁻¹) *
          ((Polynomial.derivative Q).eval u * (2 / (w + 1) ^ 2))) w := by
    have hQcomp : HasDerivAt (fun ζ : 𝕜 ↦ Q.eval ((ζ - 1) / (ζ + 1)))
        ((Polynomial.derivative Q).eval u * (2 / (w + 1) ^ 2)) w := by
      have hc := (Q.hasDerivAt u).comp w hd_frac
      exact hc
    have hmul := (hd_rat.const_mul c).mul hQcomp
    convert hmul using 1
  have heq_deriv := (hd_lhs.congr_of_eventuallyEq hid_eq.symm).unique hd_rhs
  have hPz_eq : P.eval (w ^ 2) = c * ((1 + w) ^ (2 * n - 1) * w⁻¹) * Q.eval u :=
    hid_eq.self_of_nhds
  have hPz_ne : P.eval (w ^ 2) ≠ 0 := by
    rw [hPz_eq]
    exact mul_ne_zero
      (mul_ne_zero hc_ne (mul_ne_zero (pow_ne_zero _ h1_plus_w) (inv_ne_zero hw0))) hQ_ne
  have hrec := congr_arg (Polynomial.eval u) (Polynomial.eulerianPolyB_succ 𝕜 (2 * n - 1))
  have h2n_idx : 2 * n - 1 + 1 = 2 * n := by omega
  rw [h2n_idx] at hrec
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat] at hrec
  have hcast_2n1 : ((2 * n - 1 : ℕ) : 𝕜) = 2 * (n : 𝕜) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]
    push_cast
    ring
  rw [hcast_2n1] at hrec
  have hQder_eq :
      2 * u * (1 - u) * (Polynomial.derivative Q).eval u =
        (Polynomial.eulerianPolyB 𝕜 (2 * n)).eval u - ((4 * (n : 𝕜) - 1) * u + 1) * Q.eval u := by
    dsimp [Q] at hrec ⊢
    linear_combination -hrec
  have hu_ne : u ≠ 0 := div_ne_zero (sub_ne_zero.mpr hw1) hw_plus
  have h1u_ne : 1 - u ≠ 0 := by
    dsimp [u]
    intro h
    have : 2 / (w + 1) = 0 := by
      convert h using 1
      field_simp [hw_plus]
      ring
    exact div_ne_zero two_ne_zero hw_plus this
  have hpow_w : (1 + w) ^ (2 * n - 1) = (1 + w) * (1 + w) ^ (2 * n - 2) := by
    have hexp : 2 * n - 1 = (2 * n - 2) + 1 := by omega
    rw [hexp, pow_succ']
  rw [← hPder_eval, ← hPeval, ← hQeval]
  have hB2n_eval :
      (Polynomial.eulerianPolyB 𝕜 (2 * n)).aeval u =
        (Polynomial.eulerianPolyB 𝕜 (2 * n)).eval u := by
    simp [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map]
  rw [hB2n_eval]
  have hstep1 :
      (Polynomial.derivative P).eval (w ^ 2) / P.eval (w ^ 2) =
        (2 * (n : 𝕜) - 1) / (2 * w * (1 + w)) - 1 / (2 * w ^ 2) +
          (1 / (w * (1 + w) ^ 2)) * ((Polynomial.derivative Q).eval u / Q.eval u) := by
    rw [div_eq_iff hPz_ne]
    apply mul_right_cancel₀ (mul_ne_zero (two_ne_zero (α := 𝕜)) hw0)
    rw [heq_deriv, hPz_eq, hpow_w]
    have hcast_n : ((2 * n - 1 : ℕ) : 𝕜) = 2 * (n : 𝕜) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 2 * n)]
      push_cast
      ring
    rw [hcast_n]
    have h1w2_ne : (1 + w) ^ (2 * n - 2) ≠ 0 := pow_ne_zero _ h1_plus_w
    field_simp [hc_ne, hw0, h1_plus_w, hw_plus, hQ_ne, h1w2_ne]
    ring
  have hstep2 :
      (1 / (w * (1 + w) ^ 2)) * ((Polynomial.derivative Q).eval u / Q.eval u) =
        -(1 / (4 * w * (1 - w))) *
          ((Polynomial.eulerianPolyB 𝕜 (2 * n)).eval u / Q.eval u -
            ((4 * (n : 𝕜) - 1) * u + 1)) := by
    have hcoeff :
        (1 / (w * (1 + w) ^ 2)) / (2 * u * (1 - u)) = -(1 / (4 * w * (1 - w))) := by
      dsimp [u]
      field_simp [hw0, h1_plus_w, hw_plus, h1_sub_w, sub_ne_zero.mpr hw1]
      ring
    calc
      (1 / (w * (1 + w) ^ 2)) * ((Polynomial.derivative Q).eval u / Q.eval u)
        = ((1 / (w * (1 + w) ^ 2)) / (2 * u * (1 - u))) *
            ((2 * u * (1 - u) * (Polynomial.derivative Q).eval u) / Q.eval u) := by
          field_simp [hu_ne, h1u_ne, hQ_ne]
      _ = -(1 / (4 * w * (1 - w))) *
            (((Polynomial.eulerianPolyB 𝕜 (2 * n)).eval u -
                ((4 * (n : 𝕜) - 1) * u + 1) * Q.eval u) /
              Q.eval u) := by
          rw [hcoeff, hQder_eq]
      _ = -(1 / (4 * w * (1 - w))) *
            ((Polynomial.eulerianPolyB 𝕜 (2 * n)).eval u / Q.eval u -
              ((4 * (n : 𝕜) - 1) * u + 1)) := by
          rw [sub_div, mul_div_cancel_right₀ _ hQ_ne]
  dsimp [u] at hstep2
  rw [hstep1, hstep2]
  ring

/-- **Lemma `lem:log-derivative-Xi`** (real version on $(0, 1)$): for $n \ge 1$ and $x \in (0, 1)$
with $B_{2n-1}(y(x)) \neq 0$, where $y(x) = -\frac{1 - \sqrt{x}}{1 + \sqrt{x}}$, expresses
$\widetilde{\Xi}_n'(x) / \widetilde{\Xi}_n(x)$ via $B_{2n}(y(x)) / B_{2n-1}(y(x))$. -/
theorem logDeriv_xiTilde {n : ℕ} (hn : 1 ≤ n) {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1)
    (hB : (Polynomial.eulerianPolyB ℝ (2 * n - 1)).eval
      (-((1 - Real.sqrt x) / (1 + Real.sqrt x))) ≠ 0) :
    ((Polynomial.derivative (xiTildePoly n)).eval x) / ((xiTildePoly n).eval x) =
      (2 * (n : ℝ) - 1) / (2 * Real.sqrt x * (1 + Real.sqrt x)) - 1 / (2 * x) -
        (1 / (4 * Real.sqrt x * (1 - Real.sqrt x))) *
          ((Polynomial.eulerianPolyB ℝ (2 * n)).eval (-((1 - Real.sqrt x) / (1 + Real.sqrt x))) /
              (Polynomial.eulerianPolyB ℝ (2 * n - 1)).eval
                (-((1 - Real.sqrt x) / (1 + Real.sqrt x))) -
            ((4 * (n : ℝ) - 1) * (-((1 - Real.sqrt x) / (1 + Real.sqrt x))) + 1)) := by
  let w : ℝ := Real.sqrt x
  have hw_sq : w ^ 2 = x := Real.sq_sqrt hx0.le
  have hw_pos : 0 < w := Real.sqrt_pos.mpr hx0
  have hw_lt1 : w < 1 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt hx0.le hx1
  have harg : (w - 1) / (w + 1) = -((1 - w) / (1 + w)) := by
    field_simp [show w + 1 ≠ 0 by linarith, show 1 + w ≠ 0 by linarith]
    ring
  have hB' : (Polynomial.eulerianPolyB ℝ (2 * n - 1)).aeval ((w - 1) / (w + 1)) ≠ 0 := by
    simpa [harg] using hB
  have hmain :=
    logDeriv_xiTilde_of_sq (𝕜 := ℝ) hn hw_pos.ne' (by linarith) (by linarith) hB'
  simpa [w, hw_sq, harg] using hmain

private lemma complex_sq_sqrt (z : ℂ) : Complex.sqrt z ^ 2 = z := by
  by_cases hz0 : z = 0
  · subst hz0
    simp
  rw [sqrt_eq_exp hz0, ← Complex.exp_nat_mul]
  have hmul : (2 : ℕ) * (Complex.log z / 2) = Complex.log z := by
    push_cast
    ring
  rw [hmul, Complex.exp_log hz0]

private lemma complex_sqrt_re_nonneg (z : ℂ) : 0 ≤ (Complex.sqrt z).re := by
  rw [Complex.sqrt_eq_real_add_ite, Complex.add_re, Complex.ofReal_re]
  have hzero :
      ((if 0 ≤ z.im then (1 : ℂ) else -1) *
          ↑(Real.sqrt ((‖z‖ - z.re) / 2)) * Complex.I).re = 0 := by
    split_ifs <;> simp
  rw [hzero, add_zero]
  exact Real.sqrt_nonneg _

private lemma eulerianPolyB_complex_ne_zero_of_not_mem_Icc {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (0 : ℝ) 1) :
    (Polynomial.eulerianPolyB ℂ (2 * n - 1)).aeval
      ((Complex.sqrt z - 1) / (Complex.sqrt z + 1)) ≠ 0 := by
  obtain ⟨r, _, hr_neg, _, hprod, _⟩ :=
    Polynomial.exists_strictMono_roots_eulerianPolyB (by omega : 1 ≤ 2 * n - 1)
  have hprodC :
      Polynomial.eulerianPolyB ℂ (2 * n - 1) =
        ∏ i : Fin (2 * n - 1), (Polynomial.X - Polynomial.C (r i : ℂ)) := by
    have hmap := congr_arg (Polynomial.map (algebraMap ℝ ℂ)) hprod
    simpa [Polynomial.map_eulerianPolyB, Polynomial.map_prod] using hmap
  rw [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, Polynomial.map_eulerianPolyB, hprodC,
    Polynomial.eval_prod, Finset.prod_ne_zero_iff]
  intro i _ hzero
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hzero
  set w : ℂ := Complex.sqrt z
  have hw_sq : w ^ 2 = z := complex_sq_sqrt z
  have hw_plus : w + 1 ≠ 0 := by
    intro h
    have hw_eq : w = -1 := eq_neg_of_add_eq_zero_right (add_comm w 1 ▸ h)
    apply hz
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [← hw_sq, hw_eq]
    norm_num
  have hri_lt : r i < 0 := hr_neg i
  have h1_sub_ri : (1 - (r i : ℂ)) ≠ 0 := by
    norm_cast
    linarith
  have hw_real : w = (((1 + r i) / (1 - r i) : ℝ) : ℂ) := by
    have hcross : w - 1 = (r i : ℂ) * (w + 1) := (div_eq_iff hw_plus).mp hzero
    push_cast
    field_simp [h1_sub_ri]
    linear_combination hcross
  have hz_real : z = (((((1 + r i) / (1 - r i)) ^ 2 : ℝ)) : ℂ) := by
    rw [← hw_sq, hw_real]
    push_cast
    ring
  have hre_z : z.re = ((1 + r i) / (1 - r i)) ^ 2 := by
    rw [hz_real, Complex.ofReal_re]
  have him_z : z.im = 0 := by
    rw [hz_real, Complex.ofReal_im]
  have hre_nonneg : 0 ≤ z.re := by
    rw [hre_z]
    exact sq_nonneg _
  have hre_gt_one : 1 < z.re := by
    by_contra hle
    push Not at hle
    apply hz
    refine ⟨z.re, ⟨hre_nonneg, hle⟩, ?_⟩
    exact Complex.ext rfl him_z.symm
  have hw_re_nonneg : 0 ≤ w.re := complex_sqrt_re_nonneg z
  rw [hw_real, Complex.ofReal_re] at hw_re_nonneg
  have hfrac_gt_one : 1 < (1 + r i) / (1 - r i) := by
    have hsq1 : (1 : ℝ) ^ 2 < ((1 + r i) / (1 - r i)) ^ 2 := by
      rw [one_pow, ← hre_z]
      exact hre_gt_one
    nlinarith
  rw [one_lt_div (by linarith)] at hfrac_gt_one
  linarith

/-- **Lemma `lem:log-derivative-Xi`** (complex version on $\mathbb{C} \setminus [0, 1]$): for
$n \ge 1$ and $z \notin [0, 1]$, setting $w = \sqrt{z}$ (`Complex.sqrt z`) and
$u = \frac{w - 1}{w + 1}$, expresses $\widetilde{\Xi}_n'(z) / \widetilde{\Xi}_n(z)$ via
$B_{2n}(u) / B_{2n-1}(u)$. -/
theorem logDeriv_xiTilde_complex {n : ℕ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∉ Complex.ofReal '' Set.Icc (0 : ℝ) 1) :
    ((Polynomial.derivative (xiTildePoly n)).aeval z) / ((xiTildePoly n).aeval z) =
      (2 * (n : ℂ) - 1) / (2 * Complex.sqrt z * (1 + Complex.sqrt z)) - 1 / (2 * z) -
        (1 / (4 * Complex.sqrt z * (1 - Complex.sqrt z))) *
          ((Polynomial.eulerianPolyB ℂ (2 * n)).aeval
              ((Complex.sqrt z - 1) / (Complex.sqrt z + 1)) /
              (Polynomial.eulerianPolyB ℂ (2 * n - 1)).aeval
                ((Complex.sqrt z - 1) / (Complex.sqrt z + 1)) -
            ((4 * (n : ℂ) - 1) * ((Complex.sqrt z - 1) / (Complex.sqrt z + 1)) + 1)) := by
  let w : ℂ := Complex.sqrt z
  have hw_sq : w ^ 2 = z := complex_sq_sqrt z
  have hw0 : w ≠ 0 := by
    intro h
    apply hz
    refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
    rw [← hw_sq, h]
    norm_num
  have hw1 : w ≠ 1 := by
    intro h
    apply hz
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [← hw_sq, h]
    norm_num
  have hwm1 : w ≠ -1 := by
    intro h
    apply hz
    refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
    rw [← hw_sq, h]
    norm_num
  have hB := eulerianPolyB_complex_ne_zero_of_not_mem_Icc hn hz
  have hmain := logDeriv_xiTilde_of_sq (𝕜 := ℂ) hn hw0 hw1 hwm1 hB
  simpa [w, hw_sq] using hmain

end Papers.arxiv_2602_20192
