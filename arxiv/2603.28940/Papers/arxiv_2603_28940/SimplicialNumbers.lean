module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ronald Orozco, "Hypergeometric Bernoulli
   Polynomials Defined on Simplicial $d$-Polytopic Numbers", arXiv:2603.28940,
   https://arxiv.org/abs/2603.28940. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Enumerative.Narayana
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.RingTheory.Polynomial.Pochhammer

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Kummer
import PaperLib.Combinatorics.Enumerative.Stirling
import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Simplicial Polytopic Numbers, Hoggatt Binomials, and Simplicial Pochhammer Symbols

This module formalizes under standard Lean axioms the combinatorial and algebraic foundations of
simplicial $d$-polytopic calculus from Ronald Orozco, *"Hypergeometric Bernoulli Polynomials
Defined on Simplicial $d$-Polytopic Numbers"* (`arXiv:2603.28940`):

1. **Simplicial $d$-polytopic numbers** (`simplicialNumber`): rising-factorial and Pochhammer
   formulas, figurate specializations ($d = 1, \dots, 5$), the two-term recurrence, Vandermonde and
   Stirling first-kind expansions, and the simplicial Chu--Vandermonde convolution identity.
2. **$d$-Simplitorials and $d$-Hoggatt binomial coefficients** (`simplitorial`, `hoggattBinom`):
   symmetry, small-entry formulas, absorption, Narayana specialization at $d = 2$, superfactorial
   product formulas, and the $\mathrm{S}_d$-Pascal recurrence (`hoggattPascalFactor`).
3. **Bivariate and univariate $d$-Hoggatt polynomials** (`bivariateHoggattPoly`, `hoggattPoly`):
   symmetry, homogeneity, $\mathbb{Q}$-algebra naturality, $d = 1$ binomial specialization, and the
   deformed bivariate Pascal recurrence with its $d = 2$ Narayana specialization.
4. **Simplicial $d$-polytopic Pochhammer symbols** (`simplicialPolyEval`, `simplicialPochhammer`):
   natural evaluations, shift recurrences, $\mathbb{Q}$-algebra naturality, reduction to
   `ascPochhammer` ($d = 1$) and `simplitorial` ($a = 1$), tail-shift absorption, and positivity.

## Main declarations

* `Papers.arxiv_2603_28940.simplicialNumber`, `factorial_mul_simplicialNumber`,
  `simplicialNumber_succ_right`, `simplicialNumber_eq_sum_choose`,
  `simplicialNumber_eq_sum_stirlingFirst`, `simplicialNumber_add`.
* `Papers.arxiv_2603_28940.simplitorial`, `simplitorial_eq_ascFactorial_div_pow_mul`,
  `simplitorial_eq_prod_factorial`.
* `Papers.arxiv_2603_28940.hoggattBinom`, `hoggattBinom_two`,
  `hoggattBinom_two_eq_narayanaNumber`, `hoggattBinom_eq_prod_factorial`, `hoggattPascalFactor`,
  `hoggattBinom_succ_eq`, `hoggattBinom_two_succ_eq`, `choose_mul_choose_succ_eq`.
* `Papers.arxiv_2603_28940.bivariateHoggattPoly`, `hoggattPoly`, `bivariateHoggattPoly_succ`,
  `bivariateHoggattPoly_two_succ`.
* `Papers.arxiv_2603_28940.simplicialPolyEval`, `simplicialPochhammer`,
  `simplicialPochhammer_one_arg`, `simplicialPochhammer_natCast_succ_mul_simplitorial`,
  `simplicialPochhammer_rat_pos`.

## Source correspondence

Source: `main.tex`:
* Section 2 (`main.tex:176-205`): `simplicialNumber`, `factorial_mul_simplicialNumber`,
  `simplicialNumber_eq_ascFactorial_div`, `cast_simplicialNumber_eq_ascPochhammer_div`,
  `simplicialNumber_{two,three,four,five}`, `simplicialNumber_{triangular,tetrahedral,pentachoron,
  hexateron}_values`, `simplicialNumber_succ_right`,
  `simplicialNumber_eq_sum_choose`, `simplicialNumber_eq_sum_stirlingFirst`,
  `factorial_mul_simplicialNumber_eq_sum_stirlingFirst`,
  `simplicialNumber_stirlingFirst_source_counterexample`.
* Section 2 (`main.tex:206-318`): `simplitorial`, `hoggattBinom`, `hoggattBinom_symm`,
  `hoggattBinom_{one,sub_one}_right`,
  `hoggattBinom_{four_two,five_two,five_three,six_two,six_four,six_three}`,
  `hoggattBinom_mul_simplicialNumber`, `hoggattBinom_two`, `hoggattBinom_two_eq_narayanaNumber`,
  `simplitorial_eq_ascFactorial_div_pow_mul`,
  `simplitorial_eq_prod_factorial`, `hoggattBinom_eq_prod_factorial`, `simplicialNumber_add`,
  `hoggattPascalFactor`,
  `hoggattBinom_succ_eq`, `hoggattBinom_two_succ_eq`,
  `choose_mul_choose_succ_eq`.
* Section 3.2 (`main.tex:456-498`): `bivariateHoggattPoly`, `hoggattPoly`,
  `bivariateHoggattPoly_eq_ite`, `bivariateHoggattPoly_succ`, `bivariateHoggattPoly_two_succ`.
* Section 3.4 (`main.tex:624-637`): `simplicialPolyEval`, `simplicialPochhammer`,
  `simplicialPochhammer_one_arg`, `simplicialPochhammer_natCast_succ_mul_simplitorial`,
  `simplicialPochhammer_rat_pos`.

## Formalization Notes

* In `main.tex:203`, $\langle n \rangle_d$ is printed with upper Stirling index
  $n$ as $\frac{1}{d!}\sum_{k=0}^{d}\genfrac{[}{]}{0pt}{}{n}{k} n^k$, whereas $n^{(d)} =
  \sum_{k=0}^{d}\genfrac{[}{]}{0pt}{}{d}{k} n^k$ (used at `main.tex:407`) has upper index $d$. At
  $d = 2, n = 3$, $\langle 3 \rangle_2 = 6 \ne \frac{33}{2}$
  (`simplicialNumber_stirlingFirst_source_counterexample`); the repaired identity is proved in
  `factorial_mul_simplicialNumber_eq_sum_stirlingFirst` and `simplicialNumber_eq_sum_stirlingFirst`.
-/

@[expose] public section

namespace Papers.arxiv_2603_28940

open Finset Polynomial

/-! ### 1. Simplicial $d$-polytopic numbers -/

/-- The $n$-th simplicial $d$-polytopic number $\langle n \rangle_d = \binom{n + d - 1}{d}$. -/
def simplicialNumber (d n : ℕ) : ℕ := (n + d - 1).choose d

/-- Definitional unfolding of `simplicialNumber`. -/
theorem simplicialNumber_def (d n : ℕ) : simplicialNumber d n = (n + d - 1).choose d := rfl

@[simp, grind =]
theorem simplicialNumber_zero_left (n : ℕ) : simplicialNumber 0 n = 1 := Nat.choose_zero_right _

/-- For positive dimension $d \ge 1$, the zeroth simplicial $d$-polytopic number vanishes. -/
theorem simplicialNumber_zero_right {d : ℕ} (hd : 1 ≤ d) : simplicialNumber d 0 = 0 :=
  Nat.choose_eq_zero_of_lt (by omega)

@[simp, grind =]
theorem simplicialNumber_one_left (n : ℕ) : simplicialNumber 1 n = n := by
  cases n <;> simp [simplicialNumber_def]

@[simp, grind =]
theorem simplicialNumber_one_right (d : ℕ) : simplicialNumber d 1 = 1 := by simp [simplicialNumber]

/-- Every simplicial $d$-polytopic number at positive index $n \ge 1$ is strictly positive. -/
theorem simplicialNumber_pos {d n : ℕ} (hn : 1 ≤ n) : 0 < simplicialNumber d n :=
  Nat.choose_pos (by omega)

/-- For $d \ge 1$ and all $n \in \mathbb{N}$, $n \le \langle n \rangle_d$. -/
theorem le_simplicialNumber {d n : ℕ} (hd : 1 ≤ d) : n ≤ simplicialNumber d n := by
  induction d, hd using Nat.le_induction with
  | base => simp
  | succ m _ ih =>
    cases n with
    | zero => exact Nat.zero_le _
    | succ k =>
      have hstep : simplicialNumber (m + 1) (k + 1) =
          simplicialNumber m (k + 1) + (k + m).choose (m + 1) := by
        simp only [simplicialNumber_def]
        rw [show k + 1 + (m + 1) - 1 = (k + m) + 1 by omega,
          show k + 1 + m - 1 = k + m by omega, Nat.choose_succ_succ]
      omega

/-- Rising-factorial product identity $d!\, \langle n \rangle_d = n^{(d)}$ in $\mathbb{N}$. -/
theorem factorial_mul_simplicialNumber (d n : ℕ) :
    d.factorial * simplicialNumber d n = n.ascFactorial d :=
  (Nat.ascFactorial_eq_factorial_mul_choose' n d).symm

/-- Natural-division rising-factorial formula $\langle n \rangle_d = n^{(d)} / d!$. -/
theorem simplicialNumber_eq_ascFactorial_div (d n : ℕ) :
    simplicialNumber d n = n.ascFactorial d / d.factorial :=
  Nat.choose_eq_asc_factorial_div_factorial' n d

/-- Over any characteristic-zero field $K$, $\langle n \rangle_d = P_d(n) / d!$ where $P_d$ is the
rising Pochhammer polynomial `ascPochhammer K d`. -/
theorem cast_simplicialNumber_eq_ascPochhammer_div {K : Type*} [Field K] [CharZero K] (d n : ℕ) :
    (simplicialNumber d n : K) = (ascPochhammer K d).eval (n : K) / (d.factorial : K) := by
  have hdf : (d.factorial : K) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
  rw [ascPochhammer_nat_eq_natCast_ascFactorial, ← factorial_mul_simplicialNumber, Nat.cast_mul,
    mul_div_cancel_left₀ _ hdf]

/-- Closed formula $\langle n \rangle_2 = n(n + 1) / 2$ for the triangular numbers ($d = 2$). -/
theorem simplicialNumber_two (n : ℕ) : simplicialNumber 2 n = n * (n + 1) / 2 := by
  have h := factorial_mul_simplicialNumber 2 n
  simp only [Nat.factorial_two, Nat.ascFactorial, mul_one, add_zero] at h
  exact Nat.eq_div_of_mul_eq_right (by omega) (by linarith)

/-- Closed formula $\langle n \rangle_3 = n(n + 1)(n + 2) / 6$ for the tetrahedral numbers. -/
theorem simplicialNumber_three (n : ℕ) : simplicialNumber 3 n = n * (n + 1) * (n + 2) / 6 := by
  have h := factorial_mul_simplicialNumber 3 n
  simp only [show (3 : ℕ).factorial = 6 by decide, Nat.ascFactorial, mul_one, add_zero] at h
  exact Nat.eq_div_of_mul_eq_right (by omega) (by linarith)

/-- Closed formula $\langle n \rangle_4 = n(n + 1)(n + 2)(n + 3) / 24$ for pentachoron numbers. -/
theorem simplicialNumber_four (n : ℕ) :
    simplicialNumber 4 n = n * (n + 1) * (n + 2) * (n + 3) / 24 := by
  have h := factorial_mul_simplicialNumber 4 n
  simp only [show (4 : ℕ).factorial = 24 by decide, Nat.ascFactorial, mul_one, add_zero] at h
  exact Nat.eq_div_of_mul_eq_right (by omega) (by linarith)

/-- Closed formula $\langle n \rangle_5 = n(n + 1)(n + 2)(n + 3)(n + 4) / 120$ for hexateron
numbers ($d = 5$). -/
theorem simplicialNumber_five (n : ℕ) :
    simplicialNumber 5 n = n * (n + 1) * (n + 2) * (n + 3) * (n + 4) / 120 := by
  have h := factorial_mul_simplicialNumber 5 n
  simp only [show (5 : ℕ).factorial = 120 by decide, Nat.ascFactorial, mul_one, add_zero] at h
  exact Nat.eq_div_of_mul_eq_right (by omega) (by linarith)

/-- Initial values of the triangular numbers $\langle n \rangle_2$ for $0 \le n \le 11$. -/
theorem simplicialNumber_triangular_values :
    (List.range 12).map (simplicialNumber 2) = [0, 1, 3, 6, 10, 15, 21, 28, 36, 45, 55, 66] := by
  decide

/-- Initial values of the tetrahedral numbers $\langle n \rangle_3$ for $0 \le n \le 9$. -/
theorem simplicialNumber_tetrahedral_values :
    (List.range 10).map (simplicialNumber 3) = [0, 1, 4, 10, 20, 35, 56, 84, 120, 165] := by decide

/-- Initial values of the pentachoron numbers $\langle n \rangle_4$ for $0 \le n \le 10$. -/
theorem simplicialNumber_pentachoron_values :
    (List.range 11).map (simplicialNumber 4) = [0, 1, 5, 15, 35, 70, 126, 210, 330, 495, 715] := by
  decide

/-- Initial values of the hexateron numbers $\langle n \rangle_5$ for $0 \le n \le 9$. -/
theorem simplicialNumber_hexateron_values :
    (List.range 10).map (simplicialNumber 5) = [0, 1, 6, 21, 56, 126, 252, 462, 792, 1287] := by
  decide

/-- Two-term recurrence
$\langle n + 1 \rangle_d = \langle n \rangle_d + \langle n + 1 \rangle_{d-1}$ for $d \ge 1$ and all
$n \in \mathbb{N}$. -/
theorem simplicialNumber_succ_right (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    simplicialNumber d (n + 1) = simplicialNumber d n + simplicialNumber (d - 1) (n + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  cases n with
  | zero =>
    rw [simplicialNumber_one_right, simplicialNumber_zero_right (Nat.succ_pos m), zero_add,
      Nat.add_sub_cancel, simplicialNumber_one_right]
  | succ k =>
    simp only [simplicialNumber_def, Nat.add_sub_cancel]
    rw [show k + 2 + (m + 1) - 1 = (k + m + 1) + 1 by omega,
      show k + 1 + (m + 1) - 1 = k + m + 1 by omega,
      show k + 2 + m - 1 = k + m + 1 by omega, Nat.choose_succ_succ, add_comm]

/-- Vandermonde binomial representation
$\langle n \rangle_d = \sum_{k=0}^{d-1} \binom{d - 1}{k} \binom{n}{k + 1}$ for $d \ge 1$. -/
theorem simplicialNumber_eq_sum_choose (n : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    simplicialNumber d n = ∑ k ∈ Finset.range d, (d - 1).choose k * n.choose (k + 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  rw [simplicialNumber_def, show n + (m + 1) - 1 = m + n by omega, Nat.add_sub_cancel,
    Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ]
  simp only [Nat.choose_succ_self, zero_mul, add_zero]
  rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show m + 1 - 1 - k = m - k by omega, Nat.choose_symm hkm,
    show m + 1 - (m - k) = k + 1 by omega]

/-- Division-free unsigned Stirling first-kind expansion
$d!\, \langle n \rangle_d = \sum_{k=0}^{d} \genfrac{[}{]}{0pt}{}{d}{k} n^k$. -/
theorem factorial_mul_simplicialNumber_eq_sum_stirlingFirst (d n : ℕ) :
    d.factorial * simplicialNumber d n =
      ∑ k ∈ Finset.range (d + 1), Nat.stirlingFirst d k * n ^ k := by
  rw [factorial_mul_simplicialNumber, ← ascPochhammer_nat_eq_ascFactorial,
    ascPochhammer_eq_sum_C_stirlingFirst ℕ d, eval_finsetSum]; simp

/-- Rational unsigned Stirling first-kind representation
$\langle n \rangle_d = \frac{1}{d!} \sum_{k=0}^{d} \genfrac{[}{]}{0pt}{}{d}{k} n^k$. -/
theorem simplicialNumber_eq_sum_stirlingFirst (d n : ℕ) :
    (simplicialNumber d n : ℚ) =
      (1 / (d.factorial : ℚ)) *
        ∑ k ∈ Finset.range (d + 1), (Nat.stirlingFirst d k : ℚ) * (n : ℚ) ^ k := by
  have hdf : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
  have hcast : (d.factorial : ℚ) * (simplicialNumber d n : ℚ) =
      ∑ k ∈ Finset.range (d + 1), (Nat.stirlingFirst d k : ℚ) * (n : ℚ) ^ k := by
    exact_mod_cast factorial_mul_simplicialNumber_eq_sum_stirlingFirst d n
  rw [← hcast]; field_simp [hdf]

/-- Counterexample at $d = 2, n = 3$ showing that replacing the upper Stirling index $d$ by $n$ in
the Stirling representation yields $\frac{33}{2}$ rather than $\langle 3 \rangle_2 = 6$. -/
theorem simplicialNumber_stirlingFirst_source_counterexample :
    (simplicialNumber 2 3 : ℚ) ≠
      (1 / ((2 : ℕ).factorial : ℚ)) *
        ∑ k ∈ Finset.range (2 + 1), (Nat.stirlingFirst 3 k : ℚ) * (3 : ℚ) ^ k := by
  rw [show simplicialNumber 2 3 = 6 by decide, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one, show Nat.stirlingFirst 3 0 = 0 by decide,
    show Nat.stirlingFirst 3 1 = 2 by decide, show Nat.stirlingFirst 3 2 = 3 by decide,
    Nat.factorial_two]
  norm_num

/-! ### 2. $d$-Simplitorial and $d$-Hoggatt binomial coefficients -/

/-- The $d$-simplitorial $\langle n \rangle_d! = \prod_{k=1}^{n} \langle k \rangle_d$, with
$\langle 0 \rangle_d! = 1$. -/
def simplitorial (d n : ℕ) : ℕ := ∏ k ∈ Finset.Icc 1 n, simplicialNumber d k

/-- Definitional unfolding of `simplitorial`. -/
theorem simplitorial_def (d n : ℕ) :
    simplitorial d n = ∏ k ∈ Finset.Icc 1 n, simplicialNumber d k := rfl

@[simp, grind =]
theorem simplitorial_zero (d : ℕ) : simplitorial d 0 = 1 := by simp [simplitorial_def]

/-- Recurrence $\langle n + 1 \rangle_d! = \langle n \rangle_d! \cdot \langle n + 1 \rangle_d$. -/
theorem simplitorial_succ (d n : ℕ) :
    simplitorial d (n + 1) = simplitorial d n * simplicialNumber d (n + 1) :=
  Finset.prod_Icc_succ_top (by omega : 1 ≤ n + 1) (simplicialNumber d)

@[simp, grind =]
theorem simplitorial_one_right (d : ℕ) : simplitorial d 1 = 1 := by
  rw [simplitorial_succ, simplitorial_zero, one_mul, simplicialNumber_one_right]

@[simp, grind =]
theorem simplitorial_zero_left (n : ℕ) : simplitorial 0 n = 1 := by simp [simplitorial_def]

@[simp, grind =]
theorem simplitorial_one_left (n : ℕ) : simplitorial 1 n = n.factorial := by
  induction n with
  | zero => simp
  | succ m ih => rw [simplitorial_succ, ih, simplicialNumber_one_left, Nat.factorial_succ, mul_comm]

/-- Every $d$-simplitorial $\langle n \rangle_d!$ is strictly positive. -/
theorem simplitorial_pos (d n : ℕ) : 0 < simplitorial d n :=
  Finset.prod_pos fun _ hk ↦ simplicialNumber_pos (Finset.mem_Icc.mp hk).1

/-- For $d \ge 1$ and all $n \in \mathbb{N}$, $n! \le \langle n \rangle_d!$. -/
theorem factorial_le_simplitorial {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    n.factorial ≤ simplitorial d n := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, mul_comm, simplitorial_succ]
    exact Nat.mul_le_mul ih (le_simplicialNumber hd)

/-- The $d$-Hoggatt binomial coefficient (or $d$-simplinomial)
$\genfrac{\langle}{\rangle}{0pt}{}{n}{k}_d =
\frac{\langle n \rangle_d!}{\langle k \rangle_d!\, \langle n - k \rangle_d!}$ for $k \le n$,
extended by $0$ for $n < k$. -/
def hoggattBinom (d n k : ℕ) : ℚ :=
  if k ≤ n then (simplitorial d n : ℚ) / ((simplitorial d k : ℚ) * (simplitorial d (n - k) : ℚ))
  else 0

/-- Definitional unfolding of `hoggattBinom`. -/
theorem hoggattBinom_def (d n k : ℕ) :
    hoggattBinom d n k =
      if k ≤ n then (simplitorial d n : ℚ) / ((simplitorial d k : ℚ) * (simplitorial d (n - k) : ℚ))
      else 0 := rfl

/-- Quotient formula for `hoggattBinom d n k` in the range $k \le n$. -/
theorem hoggattBinom_of_le {d n k : ℕ} (h : k ≤ n) :
    hoggattBinom d n k =
      (simplitorial d n : ℚ) / ((simplitorial d k : ℚ) * (simplitorial d (n - k) : ℚ)) := by
  rw [hoggattBinom_def, ite_eq_left_iff.mpr fun hc ↦ absurd h hc]

/-- Vanishing of `hoggattBinom d n k` above the diagonal ($n < k$). -/
theorem hoggattBinom_eq_zero_of_lt {d n k : ℕ} (h : n < k) : hoggattBinom d n k = 0 := by
  rw [hoggattBinom_def, ite_eq_right_iff.mpr fun hc ↦ absurd hc (Nat.not_le_of_lt h)]

private lemma cast_simplitorial_ne_zero (d n : ℕ) : (simplitorial d n : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (simplitorial_pos d n).ne'

private lemma cast_simplicialNumber_ne_zero (d : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (simplicialNumber d n : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (simplicialNumber_pos hn).ne'

@[simp, grind =]
theorem hoggattBinom_zero_right (d n : ℕ) : hoggattBinom d n 0 = 1 := by
  rw [hoggattBinom_of_le (Nat.zero_le n), simplitorial_zero, Nat.sub_zero, Nat.cast_one, one_mul,
    div_self (cast_simplitorial_ne_zero d n)]

@[simp, grind =]
theorem hoggattBinom_self (d n : ℕ) : hoggattBinom d n n = 1 := by
  rw [hoggattBinom_of_le le_rfl, Nat.sub_self, simplitorial_zero, Nat.cast_one, mul_one,
    div_self (cast_simplitorial_ne_zero d n)]

private lemma cast_choose_eq_div_factorial {m k : ℕ} (hkm : k ≤ m) :
    (m.choose k : ℚ) = (m.factorial : ℚ) / ((k.factorial : ℚ) * ((m - k).factorial : ℚ)) := by
  have hfac : ((m.choose k * k.factorial * (m - k).factorial : ℕ) : ℚ) = (m.factorial : ℚ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
  have hk : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr k.factorial_ne_zero
  have hmk : ((m - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (m - k).factorial_ne_zero
  push_cast at hfac; rw [← hfac]; field_simp [hk, hmk]

@[simp, grind =]
theorem hoggattBinom_one_left (n k : ℕ) : hoggattBinom 1 n k = (n.choose k : ℚ) := by
  rcases le_or_gt k n with hkn | hnk
  · rw [hoggattBinom_of_le hkn, simplitorial_one_left, simplitorial_one_left, simplitorial_one_left,
      cast_choose_eq_div_factorial hkn]
  · rw [hoggattBinom_eq_zero_of_lt hnk, Nat.choose_eq_zero_of_lt hnk, Nat.cast_zero]

/-- Every $d$-Hoggatt binomial coefficient is nonnegative. -/
theorem hoggattBinom_nonneg (d n k : ℕ) : 0 ≤ hoggattBinom d n k := by
  rw [hoggattBinom_def]; split_ifs; · positivity
  rfl

/-- Symmetry $\genfrac{\langle}{\rangle}{0pt}{}{n}{k}_d =
\genfrac{\langle}{\rangle}{0pt}{}{n}{n - k}_d$ for $k \le n$. -/
theorem hoggattBinom_symm {d n k : ℕ} (h : k ≤ n) :
    hoggattBinom d n k = hoggattBinom d n (n - k) := by
  rw [hoggattBinom_of_le h, hoggattBinom_of_le (Nat.sub_le n k), Nat.sub_sub_self h, mul_comm]

/-- Evaluation $\genfrac{\langle}{\rangle}{0pt}{}{n}{1}_d = \langle n \rangle_d$ for $n \ge 1$. -/
theorem hoggattBinom_one_right {d n : ℕ} (hn : 1 ≤ n) :
    hoggattBinom d n 1 = (simplicialNumber d n : ℚ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [hoggattBinom_of_le (by omega), Nat.add_sub_cancel, simplitorial_one_right, simplitorial_succ,
    Nat.cast_one, one_mul, Nat.cast_mul, mul_div_cancel_left₀ _ (cast_simplitorial_ne_zero d m)]

/-- Evaluation $\genfrac{\langle}{\rangle}{0pt}{}{n}{n - 1}_d = \langle n \rangle_d$ ($n \ge 1$). -/
theorem hoggattBinom_sub_one_right {d n : ℕ} (hn : 1 ≤ n) :
    hoggattBinom d n (n - 1) = (simplicialNumber d n : ℚ) := by
  rw [← hoggattBinom_symm hn, hoggattBinom_one_right hn]

private lemma simplitorial_two_right (d : ℕ) : simplitorial d 2 = simplicialNumber d 2 := by
  rw [simplitorial_succ, simplitorial_one_right, one_mul]

/-- Small-entry formula $\genfrac{\langle}{\rangle}{0pt}{}{4}{2}_d =
\frac{\langle 3 \rangle_d \langle 4 \rangle_d}{\langle 2 \rangle_d}$. -/
theorem hoggattBinom_four_two (d : ℕ) :
    hoggattBinom d 4 2 =
      ((simplicialNumber d 3 : ℚ) * (simplicialNumber d 4 : ℚ)) / (simplicialNumber d 2 : ℚ) := by
  have hs2 := cast_simplicialNumber_ne_zero d (by omega : 1 ≤ 2)
  rw [hoggattBinom_of_le (by omega), show (4 : ℕ) - 2 = 2 by rfl, simplitorial_succ,
    simplitorial_succ, simplitorial_two_right]
  push_cast; field_simp [hs2]

/-- Small-entry formula $\genfrac{\langle}{\rangle}{0pt}{}{5}{2}_d =
\frac{\langle 4 \rangle_d \langle 5 \rangle_d}{\langle 2 \rangle_d}$. -/
theorem hoggattBinom_five_two (d : ℕ) :
    hoggattBinom d 5 2 =
      ((simplicialNumber d 4 : ℚ) * (simplicialNumber d 5 : ℚ)) / (simplicialNumber d 2 : ℚ) := by
  have hs2 := cast_simplicialNumber_ne_zero d (by omega : 1 ≤ 2)
  have hs3 := cast_simplitorial_ne_zero d 3
  rw [hoggattBinom_of_le (by omega), show (5 : ℕ) - 2 = 3 by rfl, simplitorial_succ d 4,
    simplitorial_succ d 3, simplitorial_two_right]
  push_cast; field_simp [hs2, hs3]

/-- Small-entry formula $\genfrac{\langle}{\rangle}{0pt}{}{5}{3}_d =
\frac{\langle 4 \rangle_d \langle 5 \rangle_d}{\langle 2 \rangle_d}$. -/
theorem hoggattBinom_five_three (d : ℕ) :
    hoggattBinom d 5 3 =
      ((simplicialNumber d 4 : ℚ) * (simplicialNumber d 5 : ℚ)) / (simplicialNumber d 2 : ℚ) := by
  rw [← hoggattBinom_five_two d, hoggattBinom_symm (by omega : 2 ≤ 5)]

/-- Small-entry formula $\genfrac{\langle}{\rangle}{0pt}{}{6}{2}_d =
\frac{\langle 5 \rangle_d \langle 6 \rangle_d}{\langle 2 \rangle_d}$. -/
theorem hoggattBinom_six_two (d : ℕ) :
    hoggattBinom d 6 2 =
      ((simplicialNumber d 5 : ℚ) * (simplicialNumber d 6 : ℚ)) / (simplicialNumber d 2 : ℚ) := by
  have hs2 := cast_simplicialNumber_ne_zero d (by omega : 1 ≤ 2)
  have hs4 := cast_simplitorial_ne_zero d 4
  rw [hoggattBinom_of_le (by omega), show (6 : ℕ) - 2 = 4 by rfl, simplitorial_succ d 5,
    simplitorial_succ d 4, simplitorial_two_right]
  push_cast; field_simp [hs2, hs4]

/-- Small-entry formula $\genfrac{\langle}{\rangle}{0pt}{}{6}{4}_d =
\frac{\langle 5 \rangle_d \langle 6 \rangle_d}{\langle 2 \rangle_d}$. -/
theorem hoggattBinom_six_four (d : ℕ) :
    hoggattBinom d 6 4 =
      ((simplicialNumber d 5 : ℚ) * (simplicialNumber d 6 : ℚ)) / (simplicialNumber d 2 : ℚ) := by
  rw [← hoggattBinom_six_two d, hoggattBinom_symm (by omega : 2 ≤ 6)]

/-- Small-entry formula $\genfrac{\langle}{\rangle}{0pt}{}{6}{3}_d =
\frac{\langle 4 \rangle_d \langle 5 \rangle_d \langle 6 \rangle_d}
{\langle 2 \rangle_d \langle 3 \rangle_d}$. -/
theorem hoggattBinom_six_three (d : ℕ) :
    hoggattBinom d 6 3 =
      ((simplicialNumber d 4 : ℚ) * (simplicialNumber d 5 : ℚ) * (simplicialNumber d 6 : ℚ)) /
        ((simplicialNumber d 2 : ℚ) * (simplicialNumber d 3 : ℚ)) := by
  have hs2 := cast_simplicialNumber_ne_zero d (by omega : 1 ≤ 2)
  have hs3 := cast_simplicialNumber_ne_zero d (by omega : 1 ≤ 3)
  have h3 : simplitorial d 3 = simplicialNumber d 2 * simplicialNumber d 3 := by
    rw [simplitorial_succ, simplitorial_two_right]
  rw [hoggattBinom_of_le (by omega), show (6 : ℕ) - 3 = 3 by rfl, simplitorial_succ d 5,
    simplitorial_succ d 4, simplitorial_succ d 3, h3]
  push_cast; field_simp [hs2, hs3]

private lemma cast_simplitorial_of_pos (d : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    (simplitorial d m : ℚ) = (simplitorial d (m - 1) : ℚ) * (simplicialNumber d m : ℚ) := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [Nat.add_sub_cancel, simplitorial_succ, Nat.cast_mul]

/-- Absorption identity $\genfrac{\langle}{\rangle}{0pt}{}{n}{k}_d \langle n - k \rangle_d =
\langle n \rangle_d \genfrac{\langle}{\rangle}{0pt}{}{n - 1}{k}_d$ for $k < n$. -/
theorem hoggattBinom_mul_simplicialNumber {d n k : ℕ} (hk : k < n) :
    hoggattBinom d n k * (simplicialNumber d (n - k) : ℚ) =
      (simplicialNumber d n : ℚ) * hoggattBinom d (n - 1) k := by
  have hsnk := cast_simplicialNumber_ne_zero d (by omega : 1 ≤ n - k)
  have hsk := cast_simplitorial_ne_zero d k
  have hsn1k := cast_simplitorial_ne_zero d (n - 1 - k)
  rw [hoggattBinom_of_le hk.le, hoggattBinom_of_le (by omega : k ≤ n - 1),
    cast_simplitorial_of_pos d (by omega : 1 ≤ n),
    cast_simplitorial_of_pos d (by omega : 1 ≤ n - k), show n - k - 1 = n - 1 - k by omega]
  field_simp [hsnk, hsk, hsn1k]

/-- Dimension-step recurrence $\langle n \rangle_d! = \frac{d^{(n)}}{d^n} \langle n \rangle_{d-1}!$
for $d \ge 1$ and all $n \in \mathbb{N}$. -/
theorem simplitorial_eq_ascFactorial_div_pow_mul {d : ℕ} (hd : 1 ≤ d) (n : ℕ) :
    (simplitorial d n : ℚ) =
      ((d.ascFactorial n : ℚ) / (d : ℚ) ^ n) * (simplitorial (d - 1) n : ℚ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hm : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  induction n with
  | zero => simp
  | succ k ih =>
    have hstep_nat : (m + 1) * simplicialNumber (m + 1) (k + 1) =
        (m + 1 + k) * simplicialNumber m (k + 1) := by
      simp only [simplicialNumber_def]
      rw [show k + 1 + (m + 1) - 1 = (k + m) + 1 by omega,
        show k + 1 + m - 1 = k + m by omega, mul_comm (m + 1),
        ← Nat.add_one_mul_choose_eq (k + m) m]; ring
    have hstep : (simplicialNumber (m + 1) (k + 1) : ℚ) =
        (((m + 1 + k : ℕ) : ℚ) / ((m + 1 : ℕ) : ℚ)) * (simplicialNumber m (k + 1) : ℚ) := by
      have hq : ((m + 1 : ℕ) : ℚ) * (simplicialNumber (m + 1) (k + 1) : ℚ) =
          ((m + 1 + k : ℕ) : ℚ) * (simplicialNumber m (k + 1) : ℚ) := by exact_mod_cast hstep_nat
      field_simp [hm]; linarith
    rw [simplitorial_succ, Nat.cast_mul, ih, hstep, Nat.add_sub_cancel, simplitorial_succ,
      Nat.ascFactorial_succ, pow_succ, Nat.cast_mul, Nat.cast_mul]
    field_simp [hm]

private lemma prod_add_factorial_ne_zero (d a : ℕ) :
    (∏ i ∈ Finset.range d, ((a + i).factorial : ℚ)) ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (a + i).factorial_ne_zero

/-- Superfactorial product formula
$\langle n \rangle_d! = \frac{\prod_{i=0}^{d-1} (n + i)!}{(d!)^n \prod_{i=0}^{d-1} i!}$ for all
$d, n \in \mathbb{N}$. -/
theorem simplitorial_eq_prod_factorial (d n : ℕ) :
    (simplitorial d n : ℚ) =
      (∏ i ∈ Finset.range d, ((n + i).factorial : ℚ)) /
        ((d.factorial : ℚ) ^ n * ∏ i ∈ Finset.range d, (i.factorial : ℚ)) := by
  induction d with
  | zero => simp
  | succ m ih =>
    have hm1 : ((m + 1 : ℕ) : ℚ) ≠ 0 := by positivity
    have hmf : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr m.factorial_ne_zero
    have hprod : (∏ i ∈ Finset.range m, (i.factorial : ℚ)) ≠ 0 := by
      simpa using prod_add_factorial_ne_zero m 0
    have hasc : (m.factorial : ℚ) * ((m + 1).ascFactorial n : ℚ) = ((n + m).factorial : ℚ) := by
      have h := Nat.factorial_mul_ascFactorial m n; rw [Nat.add_comm m n] at h; exact_mod_cast h
    rw [simplitorial_eq_ascFactorial_div_pow_mul (Nat.succ_pos m) n, Nat.succ_sub_one, ih,
      Finset.prod_range_succ, Finset.prod_range_succ, Nat.factorial_succ, Nat.cast_mul, mul_pow,
      ← hasc]
    field_simp [hm1, hmf, hprod]

/-- Factorial-product formula $\genfrac{\langle}{\rangle}{0pt}{}{n}{k}_d =
\prod_{i=0}^{d-1} \frac{i!\, (n + i)!}{(k + i)!\, (n - k + i)!}$ for $k \le n$. -/
theorem hoggattBinom_eq_prod_factorial (d : ℕ) {n k : ℕ} (hkn : k ≤ n) :
    hoggattBinom d n k =
      ∏ i ∈ Finset.range d,
        ((i.factorial : ℚ) * ((n + i).factorial : ℚ)) /
          (((k + i).factorial : ℚ) * ((n - k + i).factorial : ℚ)) := by
  have hdf : (d.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_ne_zero
  have hpi : (∏ i ∈ Finset.range d, (i.factorial : ℚ)) ≠ 0 := by
    simpa using prod_add_factorial_ne_zero d 0
  have hpk := prod_add_factorial_ne_zero d k
  have hpnk := prod_add_factorial_ne_zero d (n - k)
  rw [hoggattBinom_of_le hkn, simplitorial_eq_prod_factorial d n,
    simplitorial_eq_prod_factorial d k, simplitorial_eq_prod_factorial d (n - k),
    Finset.prod_div_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  field_simp [hdf, hpi, hpk, hpnk]; rw [← pow_add, Nat.add_sub_of_le hkn]

/-- At dimension $d = 2$, the $2$-Hoggatt binomial coefficient equals
$\frac{1}{k + 1} \binom{n}{k} \binom{n + 1}{k}$ for all $n, k \in \mathbb{N}$. -/
theorem hoggattBinom_two (n k : ℕ) :
    hoggattBinom 2 n k = (1 / ((k + 1 : ℕ) : ℚ)) * (n.choose k : ℚ) * ((n + 1).choose k : ℚ) := by
  rcases le_or_gt k n with hkn | hnk
  · rw [hoggattBinom_eq_prod_factorial 2 hkn, Finset.prod_range_succ, Finset.prod_range_one,
      cast_choose_eq_div_factorial hkn, cast_choose_eq_div_factorial (by omega : k ≤ n + 1)]
    simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, one_mul, add_zero,
      show n - k + 1 = n + 1 - k by omega, Nat.factorial_succ k, Nat.cast_mul]
    ring
  · rw [hoggattBinom_eq_zero_of_lt hnk, Nat.choose_eq_zero_of_lt hnk]; simp

open PaperLib in
/-- Bridge from $2$-Hoggatt binomial coefficients to Narayana numbers:
$\genfrac{\langle}{\rangle}{0pt}{}{n}{k}_2 = N(n + 1, k + 1)$ for all $n, k \in \mathbb{N}$. -/
theorem hoggattBinom_two_eq_narayanaNumber (n k : ℕ) :
    hoggattBinom 2 n k = (Nat.narayanaNumber (n + 1) (k + 1) : ℚ) := by
  have hmul : ((k + 1 : ℕ) : ℚ) * (Nat.narayanaNumber (n + 1) (k + 1) : ℚ) =
      (n.choose k : ℚ) * ((n + 1).choose k : ℚ) := by
    exact_mod_cast Nat.mul_narayanaNumber_succ n k
  have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  rw [hoggattBinom_two, mul_assoc, ← hmul]; field_simp [hk1]

/-- Simplicial Chu--Vandermonde convolution identity
$\langle a + b \rangle_n = \sum_{k=0}^{n} \langle a \rangle_{n - k} \langle b \rangle_k$ for all
$n, a, b \in \mathbb{N}$. -/
theorem simplicialNumber_add (n a b : ℕ) :
    simplicialNumber n (a + b) =
      ∑ k ∈ Finset.range (n + 1), simplicialNumber (n - k) a * simplicialNumber k b := by
  apply Nat.eq_of_mul_eq_mul_left n.factorial_pos
  rw [factorial_mul_simplicialNumber, ← ascPochhammer_nat_eq_ascFactorial,
    add_comm a b, ascPochhammer_eval_add_eq_sum b a n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [ascPochhammer_nat_eq_ascFactorial, ascPochhammer_nat_eq_ascFactorial,
    ← factorial_mul_simplicialNumber, ← factorial_mul_simplicialNumber]
  calc n.choose k * (k.factorial * simplicialNumber k b) *
        ((n - k).factorial * simplicialNumber (n - k) a)
      = (n.choose k * k.factorial * (n - k).factorial) *
          (simplicialNumber (n - k) a * simplicialNumber k b) := by ring
    _ = n.factorial * (simplicialNumber (n - k) a * simplicialNumber k b) := by
        rw [Nat.choose_mul_factorial_mul_factorial hkn]

private lemma sum_range_succ_eq_zero_add_Icc_add_last {M : Type*} [AddCommMonoid M]
    (m : ℕ) (f : ℕ → M) :
    ∑ i ∈ Finset.range (m + 2), f i = f 0 + (∑ i ∈ Finset.Icc 1 m, f i) + f (m + 1) := by
  induction m with
  | zero => simp [Finset.sum_range_succ]
  | succ r ih =>
    rw [Finset.sum_range_succ _ (r + 2), ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ r + 1)]; ac_rfl

/-- The $\mathrm{S}_d$-Pascal weighting factor $f(d; n, k) = 1 +
\frac{1}{\langle n + 1 - k \rangle_d}
\sum_{i=1}^{d-1} \langle n + 1 - k \rangle_{d - i} \langle k \rangle_i$. -/
def hoggattPascalFactor (d n k : ℕ) : ℚ :=
  1 + (1 / (simplicialNumber d (n + 1 - k) : ℚ)) *
    ∑ i ∈ Finset.Icc 1 (d - 1),
      (simplicialNumber (d - i) (n + 1 - k) : ℚ) * (simplicialNumber i k : ℚ)

/-- Definitional unfolding of `hoggattPascalFactor`. -/
theorem hoggattPascalFactor_def (d n k : ℕ) :
    hoggattPascalFactor d n k =
      1 + (1 / (simplicialNumber d (n + 1 - k) : ℚ)) *
        ∑ i ∈ Finset.Icc 1 (d - 1),
          (simplicialNumber (d - i) (n + 1 - k) : ℚ) * (simplicialNumber i k : ℚ) := rfl

private lemma hoggattBinom_succ_eq_of_one_le {d n k : ℕ} (hd : 1 ≤ d) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    hoggattBinom d (n + 1) k =
      hoggattPascalFactor d n k * hoggattBinom d n k + hoggattBinom d n (k - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hd
  have hconv : (simplicialNumber (m + 1) (n + 1) : ℚ) =
      (simplicialNumber (m + 1) (n + 1 - k) : ℚ) +
        (∑ i ∈ Finset.Icc 1 m,
          (simplicialNumber (m + 1 - i) (n + 1 - k) : ℚ) * (simplicialNumber i k : ℚ)) +
        (simplicialNumber (m + 1) k : ℚ) := by
    have hnat := simplicialNumber_add (m + 1) (n + 1 - k) k
    rw [show n + 1 - k + k = n + 1 by omega, sum_range_succ_eq_zero_add_Icc_add_last m] at hnat
    simp only [Nat.sub_zero, simplicialNumber_zero_left, mul_one, Nat.sub_self, one_mul] at hnat
    exact_mod_cast hnat
  have hne_k := cast_simplitorial_ne_zero (m + 1) (k - 1)
  have hne_nk := cast_simplitorial_ne_zero (m + 1) (n - k)
  have hne_sk := cast_simplicialNumber_ne_zero (m + 1) hk1
  have hne_snk := cast_simplicialNumber_ne_zero (m + 1) (by omega : 1 ≤ n + 1 - k)
  rw [hoggattBinom_of_le (by omega : k ≤ n + 1), hoggattBinom_of_le hkn,
    hoggattBinom_of_le (by omega : k - 1 ≤ n), show n - (k - 1) = n + 1 - k by omega,
    hoggattPascalFactor_def, Nat.add_sub_cancel, simplitorial_succ, Nat.cast_mul, hconv,
    cast_simplitorial_of_pos (m + 1) (by omega : 1 ≤ n + 1 - k),
    show n + 1 - k - 1 = n - k by omega, cast_simplitorial_of_pos (m + 1) hk1]
  field_simp [hne_k, hne_nk, hne_sk, hne_snk]

/-- The $\mathrm{S}_d$-analogue of Pascal's recurrence: for $d \ge 2$ and $1 \le k \le n$,
$\genfrac{\langle}{\rangle}{0pt}{}{n + 1}{k}_d =
f(d; n, k) \genfrac{\langle}{\rangle}{0pt}{}{n}{k}_d +
\genfrac{\langle}{\rangle}{0pt}{}{n}{k - 1}_d$. -/
theorem hoggattBinom_succ_eq {d n k : ℕ} (hd : 2 ≤ d) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    hoggattBinom d (n + 1) k =
      hoggattPascalFactor d n k * hoggattBinom d n k + hoggattBinom d n (k - 1) :=
  hoggattBinom_succ_eq_of_one_le (by omega) hk1 hkn

private lemma two_simplicial_ratio_eq {n k : ℕ} (hkn : k ≤ n) :
    (1 / (simplicialNumber 2 (n + 1 - k) : ℚ)) *
        ((simplicialNumber 1 (n + 1 - k) : ℚ) * (simplicialNumber 1 k : ℚ)) =
      ((2 * k : ℕ) : ℚ) / ((n + 2 - k : ℕ) : ℚ) := by
  have hs2 : (simplicialNumber 2 (n + 1 - k) : ℚ) =
      ((n + 1 - k : ℕ) : ℚ) * ((n + 2 - k : ℕ) : ℚ) / 2 := by
    have h := factorial_mul_simplicialNumber 2 (n + 1 - k)
    simp only [Nat.factorial_two, Nat.ascFactorial, mul_one, add_zero,
      show n + 1 - k + 1 = n + 2 - k by omega] at h
    have hq : (2 : ℚ) * (simplicialNumber 2 (n + 1 - k) : ℚ) =
        ((n + 2 - k : ℕ) : ℚ) * ((n + 1 - k : ℕ) : ℚ) := by exact_mod_cast h
    linarith
  have ha : ((n + 1 - k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hb : ((n + 2 - k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hs2, simplicialNumber_one_left, simplicialNumber_one_left, Nat.cast_mul, Nat.cast_ofNat]
  field_simp [ha, hb]

/-- Narayana Pascal recurrence ($d = 2$): for $1 \le k \le n$,
$\genfrac{\langle}{\rangle}{0pt}{}{n + 1}{k}_2 =
\frac{n + 2 + k}{n + 2 - k} \genfrac{\langle}{\rangle}{0pt}{}{n}{k}_2 +
\genfrac{\langle}{\rangle}{0pt}{}{n}{k - 1}_2$. -/
theorem hoggattBinom_two_succ_eq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    hoggattBinom 2 (n + 1) k =
      (((n + 2 + k : ℕ) : ℚ) / ((n + 2 - k : ℕ) : ℚ)) * hoggattBinom 2 n k +
        hoggattBinom 2 n (k - 1) := by
  rw [hoggattBinom_succ_eq (by omega) hk1 hkn]
  suffices hfac : hoggattPascalFactor 2 n k =
      ((n + 2 + k : ℕ) : ℚ) / ((n + 2 - k : ℕ) : ℚ) by rw [hfac]
  rw [hoggattPascalFactor_def]
  simp only [show (2 : ℕ) - 1 = 1 by rfl, Finset.Icc_self, Finset.sum_singleton]
  rw [two_simplicial_ratio_eq hkn]
  have hb : ((n + 2 - k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum : ((n + 2 - k : ℕ) : ℚ) + ((2 * k : ℕ) : ℚ) = ((n + 2 + k : ℕ) : ℚ) := by
    exact_mod_cast (by omega : (n + 2 - k) + 2 * k = n + 2 + k)
  field_simp [hb]; exact hsum

/-- Binomial-product recurrence deduced from the $d = 2$ Hoggatt--Narayana Pascal identity:
for $1 \le k \le n$, $\binom{n + 1}{k}\binom{n + 2}{k} =
\frac{n + 2 + k}{n + 2 - k}\binom{n}{k}\binom{n + 1}{k} +
\frac{k + 1}{k}\binom{n}{k - 1}\binom{n + 1}{k - 1}$. -/
theorem choose_mul_choose_succ_eq {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    (((n + 1).choose k * (n + 2).choose k : ℕ) : ℚ) =
      (((n + 2 + k : ℕ) : ℚ) / ((n + 2 - k : ℕ) : ℚ)) *
          ((n.choose k * (n + 1).choose k : ℕ) : ℚ) +
        (((k + 1 : ℕ) : ℚ) / (k : ℚ)) *
          ((n.choose (k - 1) * (n + 1).choose (k - 1) : ℕ) : ℚ) := by
  have h := hoggattBinom_two_succ_eq hk1 hkn
  rw [hoggattBinom_two, hoggattBinom_two, hoggattBinom_two,
    show k - 1 + 1 = k by omega, show n + 1 + 1 = n + 2 by rfl] at h
  have hk : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk1' : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hb : ((n + 2 - k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmul := congrArg (((k + 1 : ℕ) : ℚ) * ·) h
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul]
  field_simp [hk, hk1', hb] at hmul ⊢; linear_combination hmul

/-! ### 3. Bivariate and univariate $d$-Hoggatt polynomials -/

section HoggattPolynomials

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The bivariate $d$-Hoggatt polynomial
$(x \oplus_d y)^{(n)} = \sum_{k=0}^{n} \genfrac{\langle}{\rangle}{0pt}{}{n}{k}_d x^{n-k} y^k$
evaluated in any commutative $\mathbb{Q}$-algebra $R$. -/
def bivariateHoggattPoly (d n : ℕ) (x y : R) : R :=
  ∑ k ∈ Finset.range (n + 1), algebraMap ℚ R (hoggattBinom d n k) * x ^ (n - k) * y ^ k

/-- Definitional unfolding of `bivariateHoggattPoly`. -/
theorem bivariateHoggattPoly_def (d n : ℕ) (x y : R) :
    bivariateHoggattPoly d n x y =
      ∑ k ∈ Finset.range (n + 1), algebraMap ℚ R (hoggattBinom d n k) * x ^ (n - k) * y ^ k := rfl

/-- The univariate $d$-Hoggatt polynomial $(1 \oplus_d x)^{(n)}$ in any commutative
$\mathbb{Q}$-algebra $R$. -/
def hoggattPoly (d n : ℕ) (x : R) : R := bivariateHoggattPoly d n 1 x

/-- Definitional unfolding of `hoggattPoly`. -/
theorem hoggattPoly_def (d n : ℕ) (x : R) : hoggattPoly d n x = bivariateHoggattPoly d n 1 x := rfl

/-- Monomial expansion $(1 \oplus_d x)^{(n)} =
\sum_{k=0}^{n} \genfrac{\langle}{\rangle}{0pt}{}{n}{k}_d x^k$ of `hoggattPoly`. -/
theorem hoggattPoly_eq_sum (d n : ℕ) (x : R) :
    hoggattPoly d n x =
      ∑ k ∈ Finset.range (n + 1), algebraMap ℚ R (hoggattBinom d n k) * x ^ k := by
  simp [hoggattPoly_def, bivariateHoggattPoly_def]

/-- Piecewise case presentation of $(x \oplus_d y)^{(n)}$ distinguishing $n > 0$ and $n = 0$. -/
theorem bivariateHoggattPoly_eq_ite (d n : ℕ) (x y : R) :
    bivariateHoggattPoly d n x y =
      if 0 < n then
        ∑ k ∈ Finset.range (n + 1), algebraMap ℚ R (hoggattBinom d n k) * x ^ (n - k) * y ^ k
      else 1 := by
  split_ifs with hn
  · rfl
  · obtain rfl : n = 0 := by omega
    simp [bivariateHoggattPoly_def]

@[simp, grind =]
theorem bivariateHoggattPoly_zero (d : ℕ) (x y : R) : bivariateHoggattPoly d 0 x y = 1 := by
  simp [bivariateHoggattPoly_def]

@[simp, grind =]
theorem hoggattPoly_zero (d : ℕ) (x : R) : hoggattPoly d 0 x = 1 := by simp [hoggattPoly_def]

@[simp]
theorem bivariateHoggattPoly_zero_left (d n : ℕ) (y : R) :
    bivariateHoggattPoly d n 0 y = y ^ n := by
  rw [bivariateHoggattPoly_def, Finset.sum_range_succ]
  have hlow : ∑ k ∈ Finset.range n,
      algebraMap ℚ R (hoggattBinom d n k) * (0 : R) ^ (n - k) * y ^ k = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [zero_pow (by have := Finset.mem_range.mp hk; omega), mul_zero, zero_mul]
  rw [hlow, zero_add, Nat.sub_self, pow_zero, mul_one, hoggattBinom_self, map_one, one_mul]

@[simp]
theorem bivariateHoggattPoly_zero_right (d n : ℕ) (x : R) :
    bivariateHoggattPoly d n x 0 = x ^ n := by
  rw [bivariateHoggattPoly_def, Finset.sum_range_succ']
  have hhigh : ∑ k ∈ Finset.range n,
      algebraMap ℚ R (hoggattBinom d n (k + 1)) * x ^ (n - (k + 1)) * (0 : R) ^ (k + 1) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by rw [zero_pow (Nat.succ_ne_zero k), mul_zero]
  rw [hhigh, zero_add, Nat.sub_zero, pow_zero, mul_one, hoggattBinom_zero_right, map_one, one_mul]

/-- Symmetry $(x \oplus_d y)^{(n)} = (y \oplus_d x)^{(n)}$ of `bivariateHoggattPoly`. -/
theorem bivariateHoggattPoly_symm (d n : ℕ) (x y : R) :
    bivariateHoggattPoly d n x y = bivariateHoggattPoly d n y x := by
  rw [bivariateHoggattPoly_def, bivariateHoggattPoly_def,
    ← Finset.sum_range_reflect (fun k ↦ algebraMap ℚ R (hoggattBinom d n k) * x ^ (n - k) * y ^ k)]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show n + 1 - 1 - k = n - k by omega, Nat.sub_sub_self hkn, ← hoggattBinom_symm hkn]; ring

/-- Homogeneity $((x t) \oplus_d (y t))^{(n)} = (x \oplus_d y)^{(n)} t^n$. -/
theorem bivariateHoggattPoly_mul (d n : ℕ) (x y t : R) :
    bivariateHoggattPoly d n (x * t) (y * t) = bivariateHoggattPoly d n x y * t ^ n := by
  rw [bivariateHoggattPoly_def, bivariateHoggattPoly_def, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have ht : t ^ (n - k) * t ^ k = t ^ n := by rw [← pow_add, Nat.sub_add_cancel hkn]
  rw [mul_pow, mul_pow]
  calc algebraMap ℚ R (hoggattBinom d n k) * (x ^ (n - k) * t ^ (n - k)) * (y ^ k * t ^ k)
      = algebraMap ℚ R (hoggattBinom d n k) * x ^ (n - k) * y ^ k * (t ^ (n - k) * t ^ k) := by ring
    _ = algebraMap ℚ R (hoggattBinom d n k) * x ^ (n - k) * y ^ k * t ^ n := by rw [ht]

/-- Naturality of `bivariateHoggattPoly` under ring homomorphisms between commutative
$\mathbb{Q}$-algebras. -/
theorem map_bivariateHoggattPoly {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (d n : ℕ) (x y : R) :
    f (bivariateHoggattPoly d n x y) = bivariateHoggattPoly d n (f x) (f y) := by
  simp [bivariateHoggattPoly_def]

/-- Naturality of `hoggattPoly` under ring homomorphisms between commutative
$\mathbb{Q}$-algebras. -/
theorem map_hoggattPoly {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (d n : ℕ) (x : R) :
    f (hoggattPoly d n x) = hoggattPoly d n (f x) := by
  rw [hoggattPoly_def, hoggattPoly_def, map_bivariateHoggattPoly, map_one]

/-- At dimension $d = 1$, the bivariate $1$-Hoggatt polynomial coincides with $(x + y)^n$. -/
theorem bivariateHoggattPoly_one_left (n : ℕ) (x y : R) :
    bivariateHoggattPoly 1 n x y = (x + y) ^ n := by
  rw [bivariateHoggattPoly_def, add_comm x y, add_pow]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [hoggattBinom_one_left, map_natCast]; ring

private lemma range_eq_zero_add_Icc {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ k ∈ Finset.range (n + 1), f k = f 0 + ∑ k ∈ Finset.Icc 1 n, f k := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1), add_assoc]

private lemma sum_range_shift_eq_Icc {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ j ∈ Finset.range n, f (j + 1) = ∑ k ∈ Finset.Icc 1 n, f k := by
  induction n with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih, Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]

/-- Deformed Pascal recurrence for the bivariate $d$-Hoggatt polynomials ($d \ge 1$):
$(x \oplus_d y)^{(n + 1)} = (x + y)(x \oplus_d y)^{(n)} +
\sum_{k=1}^{n} \frac{1}{\langle n + 1 - k \rangle_d} \genfrac{\langle}{\rangle}{0pt}{}{n}{k}_d
\left(\sum_{i=1}^{d-1} \langle n + 1 - k \rangle_{d-i} \langle k \rangle_i\right) x^{n+1-k} y^k$. -/
theorem bivariateHoggattPoly_succ {d : ℕ} (hd : 1 ≤ d) (n : ℕ) (x y : R) :
    bivariateHoggattPoly d (n + 1) x y =
      (x + y) * bivariateHoggattPoly d n x y +
        ∑ k ∈ Finset.Icc 1 n,
          algebraMap ℚ R
            ((1 / (simplicialNumber d (n + 1 - k) : ℚ)) * hoggattBinom d n k *
              ∑ i ∈ Finset.Icc 1 (d - 1),
                (simplicialNumber (d - i) (n + 1 - k) : ℚ) * (simplicialNumber i k : ℚ)) *
            x ^ (n + 1 - k) * y ^ k := by
  let T (c : ℚ) (k : ℕ) : R := algebraMap ℚ R c * x ^ (n + 1 - k) * y ^ k
  let δ (k : ℕ) : ℚ := (1 / (simplicialNumber d (n + 1 - k) : ℚ)) * hoggattBinom d n k *
    ∑ i ∈ Finset.Icc 1 (d - 1),
      (simplicialNumber (d - i) (n + 1 - k) : ℚ) * (simplicialNumber i k : ℚ)
  have hlhs : bivariateHoggattPoly d (n + 1) x y =
      x ^ (n + 1) + (∑ k ∈ Finset.Icc 1 n, T (hoggattBinom d (n + 1) k) k) + y ^ (n + 1) := by
    rw [bivariateHoggattPoly_def, sum_range_succ_eq_zero_add_Icc_add_last n]; simp [T]
  have hx : x * bivariateHoggattPoly d n x y =
      x ^ (n + 1) + ∑ k ∈ Finset.Icc 1 n, T (hoggattBinom d n k) k := by
    rw [bivariateHoggattPoly_def, Finset.mul_sum, range_eq_zero_add_Icc n]
    simp only [hoggattBinom_zero_right, map_one, one_mul, Nat.sub_zero, pow_zero, mul_one,
      pow_succ', T]
    congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [show n + 1 - k = (n - k) + 1 by have := (Finset.mem_Icc.mp hk).2; omega, pow_succ]; ring
  have hy : y * bivariateHoggattPoly d n x y =
      (∑ k ∈ Finset.Icc 1 n, T (hoggattBinom d n (k - 1)) k) + y ^ (n + 1) := by
    rw [bivariateHoggattPoly_def, Finset.mul_sum, Finset.sum_range_succ]
    simp only [Nat.sub_self, pow_zero, mul_one, hoggattBinom_self, map_one, one_mul, pow_succ']
    congr 1; rw [← sum_range_shift_eq_Icc n (fun k ↦ T (hoggattBinom d n (k - 1)) k)]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [T]; rw [Nat.add_sub_cancel, Nat.add_sub_add_right, pow_succ]; ring
  have hmid : ∑ k ∈ Finset.Icc 1 n, T (hoggattBinom d (n + 1) k) k =
      (∑ k ∈ Finset.Icc 1 n, T (hoggattBinom d n k) k) +
        (∑ k ∈ Finset.Icc 1 n, T (hoggattBinom d n (k - 1)) k) +
        ∑ k ∈ Finset.Icc 1 n, T (δ k) k := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    obtain ⟨hk1, hkn⟩ := Finset.mem_Icc.mp hk
    dsimp only [T, δ]; rw [hoggattBinom_succ_eq_of_one_le hd hk1 hkn, hoggattPascalFactor_def]
    simp only [add_mul, one_mul, map_add, map_mul]; ring
  change bivariateHoggattPoly d (n + 1) x y =
    (x + y) * bivariateHoggattPoly d n x y + ∑ k ∈ Finset.Icc 1 n, T (δ k) k
  rw [hlhs, add_mul, hx, hy, hmid]; ring

/-- Bivariate Narayana recurrence ($d = 2$):
$(x \oplus_2 y)^{(n + 1)} = (x + y)(x \oplus_2 y)^{(n)} +
\sum_{k=1}^{n} \frac{2k}{(k + 1)(n + 2 - k)} \binom{n}{k}\binom{n + 1}{k} x^{n+1-k} y^k$. -/
theorem bivariateHoggattPoly_two_succ (n : ℕ) (x y : R) :
    bivariateHoggattPoly 2 (n + 1) x y =
      (x + y) * bivariateHoggattPoly 2 n x y +
        ∑ k ∈ Finset.Icc 1 n,
          algebraMap ℚ R
            (((2 * k : ℕ) : ℚ) / (((k + 1) * (n + 2 - k) : ℕ) : ℚ) *
              ((n.choose k * (n + 1).choose k : ℕ) : ℚ)) *
            x ^ (n + 1 - k) * y ^ k := by
  rw [bivariateHoggattPoly_succ (by omega : 1 ≤ 2) n x y]
  congr 1; refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := (Finset.mem_Icc.mp hk).2
  congr 2; congr 1
  simp only [show (2 : ℕ) - 1 = 1 by rfl, Finset.Icc_self, Finset.sum_singleton]
  rw [mul_right_comm, two_simplicial_ratio_eq hkn, hoggattBinom_two]
  have hk1 : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have hb : ((n + 2 - k : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  push_cast; field_simp [hk1, hb]

end HoggattPolynomials

/-! ### 4. Simplicial $d$-polytopic Pochhammer symbol -/

private lemma map_eval_ascPochhammer {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (d : ℕ) (a : R) : f ((ascPochhammer R d).eval a) = (ascPochhammer S d).eval (f a) := by
  induction d with
  | zero => simp
  | succ k ih => simp [ascPochhammer_succ_eval, ih]

section SimplicialPochhammer

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Polynomial extension $\langle a \rangle_d = \frac{1}{d!} a^{(d)}$ of the simplicial
$d$-polytopic number to an arbitrary element $a$ of a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def simplicialPolyEval (d : ℕ) (a : R) : R :=
  algebraMap ℚ R ((d.factorial : ℚ)⁻¹) * (ascPochhammer R d).eval a

/-- Definitional unfolding of `simplicialPolyEval`. -/
theorem simplicialPolyEval_def (d : ℕ) (a : R) :
    simplicialPolyEval d a =
      algebraMap ℚ R ((d.factorial : ℚ)⁻¹) * (ascPochhammer R d).eval a := rfl

/-- The simplicial $d$-polytopic Pochhammer symbol
$(a)_{d, n} = \prod_{j=0}^{n-1} \langle a + j \rangle_d$ in any commutative
$\mathbb{Q}$-algebra $R$. -/
noncomputable def simplicialPochhammer (d : ℕ) (a : R) (n : ℕ) : R :=
  ∏ j ∈ Finset.range n, simplicialPolyEval d (a + (j : R))

/-- Definitional unfolding of `simplicialPochhammer`. -/
theorem simplicialPochhammer_def (d : ℕ) (a : R) (n : ℕ) :
    simplicialPochhammer d a n = ∏ j ∈ Finset.range n, simplicialPolyEval d (a + (j : R)) := rfl

@[simp, grind =]
theorem simplicialPolyEval_natCast (d n : ℕ) :
    simplicialPolyEval d (n : R) = (simplicialNumber d n : R) := by
  have hq := cast_simplicialNumber_eq_ascPochhammer_div (K := ℚ) d n
  rw [ascPochhammer_nat_eq_natCast_ascFactorial, div_eq_inv_mul] at hq
  rw [simplicialPolyEval_def, ascPochhammer_nat_eq_natCast_ascFactorial,
    ← map_natCast (algebraMap ℚ R) (n.ascFactorial d), ← map_mul, ← hq, map_natCast]

@[simp, grind =]
theorem simplicialPolyEval_one_left (a : R) : simplicialPolyEval 1 a = a := by
  simp [simplicialPolyEval_def]

@[simp, grind =]
theorem simplicialPochhammer_zero (d : ℕ) (a : R) : simplicialPochhammer d a 0 = 1 := rfl

/-- Right-step recurrence $(a)_{d, n + 1} = (a)_{d, n} \langle a + n \rangle_d$. -/
theorem simplicialPochhammer_succ (d : ℕ) (a : R) (n : ℕ) :
    simplicialPochhammer d a (n + 1) =
      simplicialPochhammer d a n * simplicialPolyEval d (a + (n : R)) :=
  Finset.prod_range_succ _ n

/-- Left-step recurrence $(a)_{d, n + 1} = \langle a \rangle_d (a + 1)_{d, n}$. -/
theorem simplicialPochhammer_succ_left (d : ℕ) (a : R) (n : ℕ) :
    simplicialPochhammer d a (n + 1) =
      simplicialPolyEval d a * simplicialPochhammer d (a + 1) n := by
  rw [simplicialPochhammer_def, Finset.prod_range_succ', Nat.cast_zero, add_zero, mul_comm,
    simplicialPochhammer_def]
  congr 1; refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Nat.cast_succ, ← add_assoc, add_right_comm a (j : R) 1]

/-- Naturality of `simplicialPolyEval` under $\mathbb{Q}$-algebra ring homomorphisms. -/
theorem map_simplicialPolyEval {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (d : ℕ) (a : R) : f (simplicialPolyEval d a) = simplicialPolyEval d (f a) := by
  rw [simplicialPolyEval_def, simplicialPolyEval_def, map_mul, f.map_rat_algebraMap,
    map_eval_ascPochhammer]

/-- Naturality of `simplicialPochhammer` under $\mathbb{Q}$-algebra ring homomorphisms. -/
theorem map_simplicialPochhammer {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S)
    (d : ℕ) (a : R) (n : ℕ) :
    f (simplicialPochhammer d a n) = simplicialPochhammer d (f a) n := by
  simp [simplicialPochhammer_def, map_simplicialPolyEval]

@[simp]
theorem simplicialPochhammer_one_left (a : R) (n : ℕ) :
    simplicialPochhammer 1 a n = (ascPochhammer R n).eval a := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [simplicialPochhammer_succ, ih, simplicialPolyEval_one_left, ascPochhammer_succ_eval]

/-- Evaluation at $a = 1$ recovers the $d$-simplitorial: $(1)_{d, n} = \langle n \rangle_d!$. -/
@[simp, grind =]
theorem simplicialPochhammer_one_arg (d n : ℕ) :
    simplicialPochhammer d (1 : R) n = (simplitorial d n : R) := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [simplicialPochhammer_succ, ih, show (1 : R) + (m : R) = ((m + 1 : ℕ) : R) by
      push_cast; ring, simplicialPolyEval_natCast, simplitorial_succ, Nat.cast_mul]

/-- Tail-shift identity $(m + 1)_{d, k} \langle m \rangle_d! = \langle m + k \rangle_d!$ in $R$. -/
theorem simplicialPochhammer_natCast_succ_mul_simplitorial (d m k : ℕ) :
    simplicialPochhammer d ((m : R) + 1) k * (simplitorial d m : R) =
      (simplitorial d (m + k) : R) := by
  induction k with
  | zero => simp
  | succ r ih =>
    rw [simplicialPochhammer_succ, mul_right_comm, ih,
      show (m : R) + 1 + (r : R) = ((m + r + 1 : ℕ) : R) by push_cast; ring,
      simplicialPolyEval_natCast, ← Nat.cast_mul, ← simplitorial_succ, Nat.add_assoc]

end SimplicialPochhammer

/-- Strict positivity $0 < (a)_{d, n}$ of the rational simplicial Pochhammer symbol for $a > 0$. -/
theorem simplicialPochhammer_rat_pos {d : ℕ} {a : ℚ} (ha : 0 < a) (n : ℕ) :
    0 < simplicialPochhammer d a n := by
  rw [simplicialPochhammer_def]
  refine Finset.prod_pos fun j _ ↦ ?_
  rw [simplicialPolyEval_def, Algebra.algebraMap_self, RingHom.id_apply]
  have hdf : (0 : ℚ) < (d.factorial : ℚ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr d.factorial_pos)
  exact mul_pos hdf (ascPochhammer_pos d (a + (j : ℚ))
    (add_pos_of_pos_of_nonneg ha (Nat.cast_nonneg j)))

end Papers.arxiv_2603_28940
