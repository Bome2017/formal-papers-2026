module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae san Kim, "A study of
   degenerate Bernoulli and Euler numbers via operators", arXiv:2608.12927,
   https://arxiv.org/abs/2608.12927. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2608.12927/README.md.
-/

public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import PaperLib.NumberTheory.BernoulliPolynomial.HyperbolicGenerating
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.RingTheory.PowerSeries.Derivative

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Field
import Mathlib.Tactic.Ring

/-!
# Degenerate Stirling Numbers of the Second Kind, Exponentials, and Hyperbolic Series

This module develops the Section 1 preliminaries of Taekyun Kim and Dae san Kim, *A study of
degenerate Bernoulli and Euler numbers via operators* (`arXiv:2608.12927`), building directly on
the shared `degenerateDescFactorial`, `PowerSeries.degExp`, and `Real.degenerateExp` carriers from
`PaperLib.Combinatorics.Enumerative.DegenerateStirling`, and on the classical hyperbolic series
from `PaperLib.NumberTheory.BernoulliPolynomial.HyperbolicGenerating`.

## Main declarations

- `degenerateDescFactorial_div`: division scaling for `degenerateDescFactorial`.
- `degStirlingSecond`: the degenerate Stirling numbers of the second kind
  $\genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda$, together with their explicit finite-difference formula
  `factorial_mul_degStirlingSecond`, the falling-factorial expansion
  `degenerateDescFactorial_eq_sum_degStirlingSecond` (Eq. (4)), uniqueness
  `degStirlingSecond_unique`, and the classical limit `tendsto_degStirlingSecond_zero`.
- `isUnit_degExp`, `derivative_degExp`, `derivative_degExp_one`, `degExp_one_pow`,
  `rescale_two_degExp_half`, `coeff_degExp_sub_one_pow`: unit witness, formal derivatives, power,
  rescaling (Eq. (27)), and generating-function (Eq. (5)) identities for `PowerSeries.degExp`.
- `twoUnit`, `degCosh`, `degSinh`, `degSech`, `degSech_mul_degCosh`,
  `degSech_eq_two_mul_degExp_mul_inv`: degenerate hyperbolic series (Eq. (13)), denominator
  rewrite (Eq. (40)), and classical $\lambda = 0$ specializations to `PowerSeries.cosh`,
  `PowerSeries.sinh`, and `PowerSeries.euler`.
- `degenerateExp_pos`, `hasDerivAt_degenerateExp`, `contDiffAt_degenerateExp`,
  `iteratedDeriv_degenerateExp`, `iteratedDeriv_degenerateExp_zero`: smoothness and exact
  iterated-derivative formulas for `Real.degenerateExp`.

## Source correspondence

- Section 1 (`arXiv:2608.12927`):
  - Eq. (3): `PowerSeries.degExp`, `Real.degenerateExp`, `derivative_degExp`,
    `iteratedDeriv_degenerateExp`.
  - Eq. (4): `degStirlingSecond`, `degenerateDescFactorial_eq_sum_degStirlingSecond`,
    `degStirlingSecond_unique`, `tendsto_degStirlingSecond_zero`.
  - Eq. (5): `coeff_degExp_sub_one_pow`.
  - Eq. (13): `degCosh`, `degSinh`, `degSech`, `degSech_mul_degCosh`,
    `degSech_eq_two_mul_degExp_mul_inv`.
  - Eq. (27) (rescaling law): `rescale_two_degExp_half`.
-/

public section

namespace Papers.arxiv_2608_12927

open Finset PowerSeries
open scoped Topology PowerSeries

/-! ### Auxiliary degenerate falling factorial identities -/

section DegenerateFactorialAux

variable {R : Type*} [CommRing R]

/-- Left-shift recurrence $(x)_{n+1,\lambda} = x (x - \lambda)_{n,\lambda}$. -/
theorem degenerateDescFactorial_succ_left (lam x : R) (n : ℕ) :
    degenerateDescFactorial lam x (n + 1) = x * degenerateDescFactorial lam (x - lam) n := by
  rw [degenerateDescFactorial_def, Finset.prod_range_succ', Nat.cast_zero, zero_mul, sub_zero,
    mul_comm, degenerateDescFactorial_def]
  congr 1
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  push_cast
  ring

/-- Division scaling $(x)_{n,\lambda} = b^n (x / b)_{n,\lambda / b}$ for $b \neq 0$ in a field. -/
theorem degenerateDescFactorial_div {F : Type*} [Field F] {b : F} (hb : b ≠ 0) (lam x : F)
    (n : ℕ) :
    degenerateDescFactorial lam x n = b ^ n * degenerateDescFactorial (lam / b) (x / b) n := by
  rw [pow_mul_degenerateDescFactorial, mul_div_cancel₀ _ hb, mul_div_cancel₀ _ hb]

/-- Evaluation $(m)_{n,1} = (m)_n$ on natural numbers. -/
theorem degenerateDescFactorial_natCast_one_left (m n : ℕ) :
    degenerateDescFactorial (1 : R) (m : R) n = (m.descFactorial n : R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degenerateDescFactorial_succ, ih, Nat.descFactorial_succ, Nat.cast_mul]
    by_cases h : m < n
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt h), Nat.descFactorial_of_lt h]
      simp
    · push Not at h
      rw [Nat.cast_sub h, mul_one, mul_comm]

end DegenerateFactorialAux

/-! ### Degenerate Stirling numbers of the second kind -/

section DegStirlingSecond

variable {R : Type*} [Ring R]

/-- The degenerate Stirling numbers of the second kind $\genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda$,
defined recursively by $\genfrac{\{}{\}}{0pt}{}{0}{0}_\lambda = 1$ and
$\genfrac{\{}{\}}{0pt}{}{n+1}{k+1}_\lambda =
(k + 1 - n\lambda) \genfrac{\{}{\}}{0pt}{}{n}{k+1}_\lambda +
\genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda$. -/
def degStirlingSecond (lam : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | _ + 1, 0 => 0
  | 0, _ + 1 => 0
  | n + 1, k + 1 =>
    ((k + 1 : R) - (n : R) * lam) * degStirlingSecond lam n (k + 1) + degStirlingSecond lam n k

/-- Base value $\genfrac{\{}{\}}{0pt}{}{0}{0}_\lambda = 1$. -/
theorem degStirlingSecond_zero_zero (lam : R) : degStirlingSecond lam 0 0 = 1 := by rfl

@[simp]
theorem degStirlingSecond_succ_zero (lam : R) (n : ℕ) :
    degStirlingSecond lam (n + 1) 0 = 0 := by rfl

@[simp]
theorem degStirlingSecond_zero_succ (lam : R) (k : ℕ) :
    degStirlingSecond lam 0 (k + 1) = 0 := by rfl

/-- Triangular recurrence for `degStirlingSecond`. -/
theorem degStirlingSecond_succ_succ (lam : R) (n k : ℕ) :
    degStirlingSecond lam (n + 1) (k + 1) =
      ((k + 1 : R) - (n : R) * lam) * degStirlingSecond lam n (k + 1) +
        degStirlingSecond lam n k := by rfl

/-- Degenerate Stirling numbers of the second kind vanish for $n < k$. -/
theorem degStirlingSecond_eq_zero_of_lt (lam : R) :
    ∀ {n k : ℕ}, n < k → degStirlingSecond lam n k = 0
  | _, 0, hk => absurd hk (Nat.not_lt_zero _)
  | 0, _ + 1, _ => by rfl
  | n + 1, k + 1, hk => by
    rw [degStirlingSecond_succ_succ,
      degStirlingSecond_eq_zero_of_lt lam (Nat.lt_of_succ_lt_succ hk),
      degStirlingSecond_eq_zero_of_lt lam (Nat.lt_of_succ_lt hk), mul_zero, add_zero]

@[simp]
theorem degStirlingSecond_self (lam : R) (n : ℕ) : degStirlingSecond lam n n = 1 := by
  induction n with
  | zero => exact degStirlingSecond_zero_zero lam
  | succ n ih =>
    rw [degStirlingSecond_succ_succ, degStirlingSecond_eq_zero_of_lt lam (Nat.lt_succ_self n),
      ih, mul_zero, zero_add]

@[simp]
theorem degStirlingSecond_zero_param (n k : ℕ) :
    degStirlingSecond (0 : R) n k = (Nat.stirlingSecond n k : R) := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [degStirlingSecond_succ_succ, ih (k + 1), ih k, Nat.stirlingSecond_succ_succ]
      simp

/-- Ring homomorphisms preserve `degStirlingSecond`. -/
theorem map_degStirlingSecond {S : Type*} [Ring S] (f : R →+* S) (lam : R) (n k : ℕ) :
    f (degStirlingSecond lam n k) = degStirlingSecond (f lam) n k := by
  induction n generalizing k with
  | zero => cases k <;> simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [degStirlingSecond_succ_succ, degStirlingSecond_succ_succ, map_add, map_mul, map_sub,
        map_add, map_one, map_mul, map_natCast, map_natCast, ih (k + 1), ih k]

/-- Explicit finite-difference formula
$k! \genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda =
\sum_{j=0}^{k} (-1)^{k-j} \binom{k}{j} (j)_{n,\lambda}$. -/
theorem factorial_mul_degStirlingSecond {S : Type*} [CommRing S] (lam : S) (n k : ℕ) :
    (k.factorial : S) * degStirlingSecond lam n k =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : S) ^ (k - j) * (k.choose j : S) * degenerateDescFactorial lam (j : S) n := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      rw [degStirlingSecond_zero_succ, mul_zero]
      have hbin : (∑ j ∈ Finset.range (k + 2),
          (-1 : S) ^ (k + 1 - j) * ((k + 1).choose j : S)) = 0 := by
        have h := add_pow (1 : S) (-1 : S) (k + 1)
        simp only [add_neg_cancel, zero_pow (Nat.succ_ne_zero k), one_pow, one_mul] at h
        exact h.symm
      simpa using hbin.symm
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [degStirlingSecond_succ_succ, mul_add, ← mul_assoc,
        mul_comm ((k + 1).factorial : S) ((k + 1 : S) - (n : S) * lam), mul_assoc, ih (k + 1)]
      have hfac : ((k + 1).factorial : S) = ((k + 1 : ℕ) : S) * (k.factorial : S) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      rw [hfac, mul_assoc, ih k, Finset.mul_sum, Finset.mul_sum]
      symm
      have hsplit : ∀ j ∈ Finset.range (k + 2),
          (-1 : S) ^ (k + 1 - j) * ((k + 1).choose j : S) *
              degenerateDescFactorial lam (j : S) (n + 1) =
            ((k + 1 : S) - (n : S) * lam) *
                ((-1 : S) ^ (k + 1 - j) * ((k + 1).choose j : S) *
                  degenerateDescFactorial lam (j : S) n) +
              (-1 : S) ^ (k + 1 - j) * ((k + 1).choose j : S) *
                (((j : S) - (k + 1 : S)) * degenerateDescFactorial lam (j : S) n) := by
        intro j _
        rw [degenerateDescFactorial_succ]
        ring
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_range_succ]
      simp only [Nat.cast_add, Nat.cast_one, sub_self, zero_mul, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hpow : (-1 : S) ^ (k + 1 - j) = -((-1 : S) ^ (k - j)) := by
        rw [Nat.sub_add_comm hjk, pow_succ]
        ring
      have hch : ((k + 1).choose j : S) * ((k + 1 - j : ℕ) : S) =
          (((k : S) + 1) * (k.choose j : S)) := by
        have hnat : (k + 1).choose j * (k + 1 - j) = (k + 1) * k.choose j := by
          rw [mul_comm (k + 1), ← Nat.choose_mul_succ_eq k j]
        have hcast : (((k + 1).choose j * (k + 1 - j) : ℕ) : S) =
            (((k + 1) * k.choose j : ℕ) : S) := congrArg Nat.cast hnat
        simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_one] using hcast
      have hsub : (j : S) - ((k : S) + 1) = -((k + 1 - j : ℕ) : S) := by
        rw [Nat.cast_sub (by omega : j ≤ k + 1)]
        push_cast
        ring
      rw [hpow, hsub]
      linear_combination ((-1 : S) ^ (k - j) * degenerateDescFactorial lam (j : S) n) * hch

/-- Falling-factorial expansion
$(x)_{n,\lambda} = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda (x)_k$
in terms of degenerate Stirling numbers of the second kind. -/
theorem degenerateDescFactorial_eq_sum_degStirlingSecond {S : Type*} [CommRing S] (lam x : S)
    (n : ℕ) :
    degenerateDescFactorial lam x n =
      ∑ k ∈ Finset.range (n + 1),
        degStirlingSecond lam n k * degenerateDescFactorial (1 : S) x k := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degenerateDescFactorial_succ, ih, Finset.sum_mul]
    have hterm : ∀ k ∈ Finset.range (n + 1),
        degStirlingSecond lam n k * degenerateDescFactorial (1 : S) x k * (x - (n : S) * lam) =
          degStirlingSecond lam n k * degenerateDescFactorial (1 : S) x (k + 1) +
            ((k : S) - (n : S) * lam) * degStirlingSecond lam n k *
              degenerateDescFactorial (1 : S) x k := by
      intro k _
      rw [degenerateDescFactorial_succ (1 : S) x k]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ'
      (fun k ↦ degStirlingSecond lam (n + 1) k * degenerateDescFactorial (1 : S) x k) (n + 1),
      degStirlingSecond_succ_zero, zero_mul, add_zero]
    by_cases hn : n = 0
    · subst hn
      simp
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 :=
        ⟨n - 1, (Nat.sub_add_cancel (Nat.pos_of_ne_zero hn)).symm⟩
      rw [Finset.sum_range_succ'
        (fun k ↦ ((k : S) - ((m + 1 : ℕ) : S) * lam) * degStirlingSecond lam (m + 1) k *
          degenerateDescFactorial (1 : S) x k) (m + 1),
        degStirlingSecond_succ_zero, mul_zero, zero_mul, add_zero]
      rw [Finset.sum_range_succ
        (fun k ↦ degStirlingSecond lam (m + 1) k *
          degenerateDescFactorial (1 : S) x (k + 1)) (m + 1),
        degStirlingSecond_self]
      rw [Finset.sum_range_succ
        (fun k ↦ degStirlingSecond lam (m + 1 + 1) (k + 1) *
          degenerateDescFactorial (1 : S) x (k + 1)) (m + 1),
        degStirlingSecond_self]
      have hsum_eq :
          (∑ k ∈ Finset.range (m + 1),
              degStirlingSecond lam (m + 1) k * degenerateDescFactorial (1 : S) x (k + 1)) +
            ∑ k ∈ Finset.range (m + 1),
              (((k + 1 : ℕ) : S) - ((m + 1 : ℕ) : S) * lam) *
                degStirlingSecond lam (m + 1) (k + 1) *
                degenerateDescFactorial (1 : S) x (k + 1) =
          ∑ k ∈ Finset.range (m + 1),
            degStirlingSecond lam (m + 1 + 1) (k + 1) *
              degenerateDescFactorial (1 : S) x (k + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        conv_rhs => rw [degStirlingSecond_succ_succ]
        push_cast
        ring
      linear_combination hsum_eq

/-- Uniqueness of the falling-factorial expansion coefficients over any commutative
$\mathbb{Q}$-algebra: any coefficients satisfying
$(m)_{n,\lambda} = \sum_{k=0}^n c(k) (m)_k$ for all $m \le n$ coincide with
`degStirlingSecond lam n k`. -/
theorem degStirlingSecond_unique {S : Type*} [CommRing S] [Algebra ℚ S] (lam : S) (n : ℕ)
    (c : ℕ → S)
    (hc : ∀ m ≤ n, degenerateDescFactorial lam (m : S) n =
      ∑ k ∈ Finset.range (n + 1), c k * degenerateDescFactorial (1 : S) (m : S) k) :
    ∀ k ≤ n, c k = degStirlingSecond lam n k := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have h1 := hc k hk
    have h2 := degenerateDescFactorial_eq_sum_degStirlingSecond lam (k : S) n
    have hdiff : ∑ j ∈ Finset.range (n + 1),
        (c j - degStirlingSecond lam n j) * degenerateDescFactorial (1 : S) (k : S) j = 0 := by
      simp_rw [sub_mul]
      rw [Finset.sum_sub_distrib, ← h1, ← h2, sub_self]
    have hmem : k ∈ Finset.range (n + 1) := Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
    rw [← Finset.add_sum_erase _ _ hmem] at hdiff
    have herase : ∑ j ∈ (Finset.range (n + 1)).erase k,
        (c j - degStirlingSecond lam n j) * degenerateDescFactorial (1 : S) (k : S) j = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hne : j ≠ k := (Finset.mem_erase.mp hj).1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · rw [ih j hlt (le_trans (Nat.le_of_lt hlt) hk), sub_self, zero_mul]
      · rw [degenerateDescFactorial_natCast_one_left, Nat.descFactorial_of_lt hgt,
          Nat.cast_zero, mul_zero]
    rw [herase, add_zero, degenerateDescFactorial_natCast_one_left, Nat.descFactorial_self] at hdiff
    have hinv : (k.factorial : S) * algebraMap ℚ S (1 / (k.factorial : ℚ)) = 1 := by
      have hcast : (k.factorial : S) = algebraMap ℚ S (k.factorial : ℚ) := by simp
      rw [hcast, ← map_mul, mul_one_div_cancel
        (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), map_one]
    have hmul := congrArg (fun z ↦ z * algebraMap ℚ S (1 / (k.factorial : ℚ))) hdiff
    rw [mul_assoc, hinv, mul_one, zero_mul] at hmul
    exact sub_eq_zero.mp hmul

/-- Continuity of $\lambda \mapsto \genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda$ on $\mathbb{R}$. -/
theorem continuous_degStirlingSecond (n k : ℕ) :
    Continuous (fun lam : ℝ ↦ degStirlingSecond lam n k) := by
  induction n generalizing k with
  | zero =>
    cases k
    · exact continuous_const
    · exact continuous_const
  | succ n ih =>
    cases k with
    | zero => exact continuous_const
    | succ k =>
      have h : (fun lam : ℝ ↦ degStirlingSecond lam (n + 1) (k + 1)) =
          fun lam : ℝ ↦ (((k + 1 : ℝ) - (n : ℝ) * lam) * degStirlingSecond lam n (k + 1) +
            degStirlingSecond lam n k) := rfl
      rw [h]
      exact ((continuous_const.sub (continuous_const.mul continuous_id)).mul (ih (k + 1))).add
        (ih k)

/-- Classical limit $\lim_{\lambda \to 0} \genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda =
\genfrac{\{}{\}}{0pt}{}{n}{k}$ on $\mathbb{R}$. -/
theorem tendsto_degStirlingSecond_zero (n k : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degStirlingSecond lam n k) (𝓝 0)
      (𝓝 (Nat.stirlingSecond n k : ℝ)) := by
  simpa using (continuous_degStirlingSecond n k).tendsto 0

end DegStirlingSecond

/-! ### Additional power-series identities for `PowerSeries.degExp` -/

section DegExpPowerSeries

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- `PowerSeries.degExp lam x` is a unit in `R⟦X⟧`. -/
theorem isUnit_degExp (lam x : R) : IsUnit (PowerSeries.degExp lam x) :=
  PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)

/-- Integer power law $(e_\lambda(t))^k = e_\lambda^k(t)$ in `R⟦X⟧`. -/
theorem degExp_one_pow (lam : R) (k : ℕ) :
    PowerSeries.degExp lam 1 ^ k = PowerSeries.degExp lam (k : R) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, ← PowerSeries.degExp_add, Nat.cast_add, Nat.cast_one]

/-- Formal derivative identity
$\frac{d}{dt} e_\lambda^x(t) = x \, e_\lambda^{x - \lambda}(t)$ in `R⟦X⟧`. -/
theorem derivative_degExp (lam x : R) :
    PowerSeries.derivative (PowerSeries.degExp lam x) = x • PowerSeries.degExp lam (x - lam) := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_degExp, PowerSeries.coeff_smul,
    PowerSeries.coeff_degExp, smul_eq_mul, Algebra.smul_def, Algebra.smul_def,
    degenerateDescFactorial_succ_left]
  have hcast : ((n : R) + 1) = algebraMap ℚ R ((n + 1 : ℕ) : ℚ) := by simp
  have hfact : algebraMap ℚ R (((n + 1).factorial : ℚ)⁻¹) * ((n : R) + 1) =
      algebraMap ℚ R ((n.factorial : ℚ)⁻¹) := by
    rw [hcast, ← map_mul]
    congr 1
    have h1 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have h2 : ((n + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n + 1))
    rw [Nat.factorial_succ, Nat.cast_mul]
    field_simp
  calc
    algebraMap ℚ R (((n + 1).factorial : ℚ)⁻¹) * (x * degenerateDescFactorial lam (x - lam) n) *
        ((n : R) + 1)
      = x * ((algebraMap ℚ R (((n + 1).factorial : ℚ)⁻¹) * ((n : R) + 1)) *
          degenerateDescFactorial lam (x - lam) n) := by ring
    _ = x * (algebraMap ℚ R ((n.factorial : ℚ)⁻¹) * degenerateDescFactorial lam (x - lam) n) := by
        rw [hfact]

/-- Formal derivative $\frac{d}{dt} e_\lambda(t) = e_\lambda^{1 - \lambda}(t)$. -/
theorem derivative_degExp_one (lam : R) :
    PowerSeries.derivative (PowerSeries.degExp lam 1) = PowerSeries.degExp lam (1 - lam) := by
  rw [derivative_degExp, one_smul]

/-- Half-parameter rescaling identity $e_{\lambda/2}(2z) = e_\lambda^2(z)$ over any
characteristic-zero field. -/
theorem rescale_two_degExp_half {F : Type*} [Field F] [CharZero F] (lam : F) :
    PowerSeries.rescale (2 : F) (PowerSeries.degExp (lam / 2) 1) = PowerSeries.degExp lam 2 := by
  ext n
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_degExp, PowerSeries.coeff_degExp,
    Algebra.smul_def, Algebra.smul_def]
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  rw [degenerateDescFactorial_div h2 lam 2 n, div_self h2]
  ring

/-- Exponential generating-series coefficient identity:
$\frac{1}{k!} (e_\lambda(t) - 1)^k =
\sum_{n=k}^{\infty} \genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda \frac{t^n}{n!}$. -/
theorem coeff_degExp_sub_one_pow (lam : R) (k n : ℕ) :
    PowerSeries.coeff n ((PowerSeries.degExp lam 1 - 1) ^ k) =
      (n.factorial : ℚ)⁻¹ • ((k.factorial : R) * degStirlingSecond lam n k) := by
  rw [sub_eq_add_neg, add_pow]
  rw [map_sum]
  rw [factorial_mul_degStirlingSecond, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [degExp_one_pow, neg_one_pow_eq_pow_mod_two]
  have hneg : (-1 : R⟦X⟧) ^ (k - j) = PowerSeries.C ((-1 : R) ^ (k - j)) := by
    simp [map_pow]
  have hch : (k.choose j : R⟦X⟧) = PowerSeries.C (k.choose j : R) := by simp
  rw [← neg_one_pow_eq_pow_mod_two, hneg, hch, mul_assoc, ← map_mul, mul_comm,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_degExp]
  simp only [Algebra.smul_def]
  ring

end DegExpPowerSeries

/-! ### Degenerate hyperbolic cosine, sine, and secant series -/

section DegHyperbolic

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- Unit witness for `2` in any commutative $\mathbb{Q}$-algebra `R`. -/
noncomputable def twoUnit : Rˣ where
  val := 2
  inv := algebraMap ℚ R (1 / 2)
  val_inv := by
    have h2 : (2 : R) = algebraMap ℚ R (2 : ℚ) := by rw [map_ofNat]
    rw [h2, ← map_mul]
    norm_num
  inv_val := by
    have h2 : (2 : R) = algebraMap ℚ R (2 : ℚ) := by rw [map_ofNat]
    rw [h2, ← map_mul]
    norm_num

@[simp]
theorem twoUnit_val : ((twoUnit R : Rˣ) : R) = 2 := by rfl

@[simp]
theorem twoUnit_inv_val : (((twoUnit R)⁻¹ : Rˣ) : R) = algebraMap ℚ R (1 / 2) := by rfl

/-- The degenerate hyperbolic cosine power series
$\cosh_\lambda(t) = \frac{e_\lambda(t) + e_\lambda^{-1}(t)}{2}$. -/
noncomputable def degCosh (lam : R) : R⟦X⟧ :=
  algebraMap ℚ R (1 / 2) • (PowerSeries.degExp lam 1 + PowerSeries.degExp lam (-1))

/-- The degenerate hyperbolic sine power series
$\sinh_\lambda(t) = \frac{e_\lambda(t) - e_\lambda^{-1}(t)}{2}$. -/
noncomputable def degSinh (lam : R) : R⟦X⟧ :=
  algebraMap ℚ R (1 / 2) • (PowerSeries.degExp lam 1 - PowerSeries.degExp lam (-1))

/-- The degenerate hyperbolic secant power series
$\mathrm{sech}_\lambda(t) = \frac{2}{e_\lambda(t) + e_\lambda^{-1}(t)}$. -/
noncomputable def degSech (lam : R) : R⟦X⟧ :=
  (2 : R) • PowerSeries.invOfUnit (PowerSeries.degExp lam 1 + PowerSeries.degExp lam (-1))
    (twoUnit R)

variable {R}

/-- Unfolding identity for `degCosh`. -/
theorem degCosh_def (lam : R) :
    degCosh R lam =
      algebraMap ℚ R (1 / 2) • (PowerSeries.degExp lam 1 + PowerSeries.degExp lam (-1)) := by
  rfl

/-- Unfolding identity for `degSinh`. -/
theorem degSinh_def (lam : R) :
    degSinh R lam =
      algebraMap ℚ R (1 / 2) • (PowerSeries.degExp lam 1 - PowerSeries.degExp lam (-1)) := by
  rfl

/-- Unfolding identity for `degSech`. -/
theorem degSech_def (lam : R) :
    degSech R lam =
      (2 : R) • PowerSeries.invOfUnit (PowerSeries.degExp lam 1 + PowerSeries.degExp lam (-1))
        (twoUnit R) := by
  rfl

@[simp]
theorem constantCoeff_degCosh (lam : R) : PowerSeries.constantCoeff (degCosh R lam) = 1 := by
  rw [degCosh_def, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_smul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_add, PowerSeries.constantCoeff_degExp,
    PowerSeries.constantCoeff_degExp, smul_eq_mul]
  have h2 : (1 : R) + 1 = algebraMap ℚ R (2 : ℚ) := by
    rw [map_ofNat]
    norm_num
  rw [h2, ← map_mul]
  norm_num

@[simp]
theorem constantCoeff_degSech (lam : R) : PowerSeries.constantCoeff (degSech R lam) = 1 := by
  rw [degSech_def, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_smul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_invOfUnit,
    twoUnit_inv_val, smul_eq_mul]
  have h2 : (2 : R) = algebraMap ℚ R (2 : ℚ) := by rw [map_ofNat]
  rw [h2, ← map_mul]
  norm_num

/-- Reciprocal identity $\mathrm{sech}_\lambda(t) \cosh_\lambda(t) = 1$. -/
theorem degSech_mul_degCosh (lam : R) : degSech R lam * degCosh R lam = 1 := by
  have hc : PowerSeries.constantCoeff (PowerSeries.degExp lam 1 + PowerSeries.degExp lam (-1)) =
      (twoUnit R : R) := by
    simp only [map_add, PowerSeries.constantCoeff_degExp, twoUnit_val]
    ring
  rw [degSech_def, degCosh_def, Algebra.smul_mul_assoc, Algebra.mul_smul_comm,
    PowerSeries.invOfUnit_mul _ (twoUnit R) hc, smul_smul]
  have h2 : (2 : R) = algebraMap ℚ R (2 : ℚ) := by rw [map_ofNat]
  rw [h2, ← map_mul]
  norm_num

/-- Rational denominator rewrite for the degenerate hyperbolic secant series:
$\mathrm{sech}_\lambda(x) = 2 \, e_\lambda(x) \cdot (e_\lambda(x)^2 + 1)^{-1}$. -/
theorem degSech_eq_two_mul_degExp_mul_inv (lam : R) :
    degSech R lam =
      (2 : R) • (PowerSeries.degExp lam 1 *
        PowerSeries.invOfUnit (PowerSeries.degExp lam 1 ^ 2 + 1) (twoUnit R)) := by
  have hc1 : PowerSeries.constantCoeff (PowerSeries.degExp lam 1 + PowerSeries.degExp lam (-1)) =
      (twoUnit R : R) := by
    simp only [map_add, PowerSeries.constantCoeff_degExp, twoUnit_val]
    ring
  have hc2 : PowerSeries.constantCoeff (PowerSeries.degExp lam 1 ^ 2 + 1) = (twoUnit R : R) := by
    simp only [map_add, map_pow, PowerSeries.constantCoeff_degExp, one_pow, map_one, twoUnit_val]
    ring
  rw [degSech_def]
  congr 1
  have hrel : (PowerSeries.degExp lam 1 + PowerSeries.degExp lam (-1)) *
      PowerSeries.degExp lam 1 = PowerSeries.degExp lam 1 ^ 2 + 1 := by
    calc
      (PowerSeries.degExp lam 1 + PowerSeries.degExp lam (-1)) * PowerSeries.degExp lam 1
        = PowerSeries.degExp lam 1 ^ 2 +
            PowerSeries.degExp lam 1 * PowerSeries.degExp lam (-1) := by ring
      _ = PowerSeries.degExp lam 1 ^ 2 + 1 := by rw [PowerSeries.degExp_mul_neg]
  calc
    PowerSeries.invOfUnit (PowerSeries.degExp lam 1 + PowerSeries.degExp lam (-1)) (twoUnit R)
      = PowerSeries.invOfUnit (PowerSeries.degExp lam 1 + PowerSeries.degExp lam (-1)) (twoUnit R) *
          1 := by rw [mul_one]
    _ = PowerSeries.invOfUnit (PowerSeries.degExp lam 1 + PowerSeries.degExp lam (-1)) (twoUnit R) *
          ((PowerSeries.degExp lam 1 ^ 2 + 1) *
            PowerSeries.invOfUnit (PowerSeries.degExp lam 1 ^ 2 + 1) (twoUnit R)) := by
          rw [PowerSeries.mul_invOfUnit _ (twoUnit R) hc2]
    _ = PowerSeries.invOfUnit (PowerSeries.degExp lam 1 + PowerSeries.degExp lam (-1)) (twoUnit R) *
          (((PowerSeries.degExp lam 1 + PowerSeries.degExp lam (-1)) * PowerSeries.degExp lam 1) *
            PowerSeries.invOfUnit (PowerSeries.degExp lam 1 ^ 2 + 1) (twoUnit R)) := by
          rw [hrel]
    _ = (PowerSeries.invOfUnit (PowerSeries.degExp lam 1 + PowerSeries.degExp lam (-1))
            (twoUnit R) *
          (PowerSeries.degExp lam 1 + PowerSeries.degExp lam (-1))) *
          (PowerSeries.degExp lam 1 *
            PowerSeries.invOfUnit (PowerSeries.degExp lam 1 ^ 2 + 1) (twoUnit R)) := by ring
    _ = PowerSeries.degExp lam 1 *
          PowerSeries.invOfUnit (PowerSeries.degExp lam 1 ^ 2 + 1) (twoUnit R) := by
          rw [PowerSeries.invOfUnit_mul _ (twoUnit R) hc1, one_mul]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `degSech`. -/
theorem map_degSech {S : Type*} [CommRing S] [Algebra ℚ S] (f : R →+* S) (lam : R) :
    PowerSeries.map f (degSech R lam) = degSech S (f lam) := by
  have hmul : PowerSeries.map f (degSech R lam) * degCosh S (f lam) = 1 := by
    have h1 := congrArg (PowerSeries.map f) (degSech_mul_degCosh (R := R) lam)
    rw [map_mul, map_one] at h1
    have hcosh : PowerSeries.map f (degCosh R lam) = degCosh S (f lam) := by
      rw [degCosh_def, degCosh_def, smul_eq_C_mul, smul_eq_C_mul, map_mul, PowerSeries.map_C,
        RingHom.map_rat_algebraMap, map_add, PowerSeries.map_degExp, PowerSeries.map_degExp,
        map_one, map_neg, map_one]
    rwa [hcosh] at h1
  calc
    PowerSeries.map f (degSech R lam)
      = PowerSeries.map f (degSech R lam) * (degCosh S (f lam) * degSech S (f lam)) := by
        rw [mul_comm (degCosh S (f lam)), degSech_mul_degCosh, mul_one]
    _ = (PowerSeries.map f (degSech R lam) * degCosh S (f lam)) * degSech S (f lam) := by ring
    _ = degSech S (f lam) := by rw [hmul, one_mul]

/-- Classical specialization $\cosh_0(t) = \cosh(t)$. -/
theorem degCosh_zero_param : degCosh R 0 = PowerSeries.cosh R := by
  rw [degCosh_def, PowerSeries.cosh_def, smul_eq_C_mul]
  congr 1
  rw [PowerSeries.degExp_zero_left, PowerSeries.degExp_zero_left, PowerSeries.rescale_one,
    RingHom.id_apply]
  rfl

/-- Classical specialization $\sinh_0(t) = \sinh(t)$. -/
theorem degSinh_zero_param : degSinh R 0 = PowerSeries.sinh R := by
  rw [degSinh_def, PowerSeries.sinh_def, smul_eq_C_mul]
  congr 1
  rw [PowerSeries.degExp_zero_left, PowerSeries.degExp_zero_left, PowerSeries.rescale_one,
    RingHom.id_apply]
  rfl

/-- Classical specialization $\mathrm{sech}_0(t) = \sum_{n=0}^{\infty} E_n^* \frac{t^n}{n!}$. -/
theorem degSech_zero_param : degSech R 0 = PowerSeries.euler R := by
  calc
    degSech R 0 = degSech R 0 * (PowerSeries.cosh R * PowerSeries.euler R) := by
      rw [PowerSeries.cosh_mul_euler, mul_one]
    _ = (degSech R 0 * degCosh R 0) * PowerSeries.euler R := by rw [degCosh_zero_param]; ring
    _ = PowerSeries.euler R := by rw [degSech_mul_degCosh, one_mul]

end DegHyperbolic

/-! ### Derivatives of the real degenerate exponential function -/

section RealDegenerateExp

/-- Positivity of $e_\lambda^x(t)$ whenever $1 + \lambda t > 0$. -/
theorem degenerateExp_pos {lam x t : ℝ} (hpos : 0 < 1 + lam * t) :
    0 < Real.degenerateExp lam x t := by
  by_cases hlam : lam = 0
  · subst hlam
    simpa using Real.exp_pos (x * t)
  · rw [Real.degenerateExp_of_ne_zero hlam]
    exact Real.rpow_pos_of_pos hpos _

/-- Exact derivative $\frac{d}{dt} e_\lambda^x(t) = x \, e_\lambda^{x - \lambda}(t)$ whenever
$1 + \lambda t > 0$. -/
theorem hasDerivAt_degenerateExp {lam x t : ℝ} (hpos : 0 < 1 + lam * t) :
    HasDerivAt (Real.degenerateExp lam x) (x * Real.degenerateExp lam (x - lam) t) t := by
  by_cases hlam : lam = 0
  · subst hlam
    have heq : Real.degenerateExp 0 x = fun s : ℝ ↦ Real.exp (x * s) := by
      ext s
      simp
    rw [heq, sub_zero, Real.degenerateExp_zero_left]
    have h1 : HasDerivAt (fun s : ℝ ↦ x * s) x t := by
      simpa using (hasDerivAt_id t).const_mul x
    simpa [mul_comm] using h1.exp
  · have heq : Real.degenerateExp lam x = fun s : ℝ ↦ (1 + lam * s) ^ (x / lam) := by
      ext s
      exact Real.degenerateExp_of_ne_zero hlam x s
    rw [heq, Real.degenerateExp_of_ne_zero hlam]
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 + lam * s) lam t := by
      simpa using ((hasDerivAt_id t).const_mul lam).const_add 1
    have hrpow := hlin.rpow_const (p := x / lam) (Or.inl (ne_of_gt hpos))
    have hexp : x / lam - 1 = (x - lam) / lam := by field_simp [hlam]
    have hcoef : lam * (x / lam) = x := mul_div_cancel₀ x hlam
    simpa [hexp, hcoef] using hrpow

/-- Local $C^n$-regularity of $t \mapsto e_\lambda^x(t)$ on $\{1 + \lambda t > 0\}$. -/
theorem contDiffAt_degenerateExp {lam x t : ℝ} (n : ℕ) (hpos : 0 < 1 + lam * t) :
    ContDiffAt ℝ n (Real.degenerateExp lam x) t := by
  by_cases hlam : lam = 0
  · subst hlam
    have heq : Real.degenerateExp 0 x = fun s : ℝ ↦ Real.exp (x * s) := by
      ext s
      simp
    rw [heq]
    exact (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)).contDiffAt
  · have heq : Real.degenerateExp lam x = fun s : ℝ ↦ (1 + lam * s) ^ (x / lam) := by
      ext s
      exact Real.degenerateExp_of_ne_zero hlam x s
    rw [heq]
    have hlin : ContDiffAt ℝ n (fun s : ℝ ↦ 1 + lam * s) t :=
      (contDiff_const.add (contDiff_const.mul contDiff_id)).contDiffAt
    exact (Real.contDiffAt_rpow_const_of_ne (p := x / lam) (ne_of_gt hpos)).comp t hlin

/-- Iterated derivative formula
$\left(\frac{d}{dt}\right)^k e_\lambda^x(t) =
(x)_{k,\lambda} \, e_\lambda^{x - k\lambda}(t)$ whenever $1 + \lambda t > 0$. -/
theorem iteratedDeriv_degenerateExp {lam x t : ℝ} (k : ℕ) (hpos : 0 < 1 + lam * t) :
    iteratedDeriv k (Real.degenerateExp lam x) t =
      degenerateDescFactorial lam x k * Real.degenerateExp lam (x - (k : ℝ) * lam) t := by
  induction k generalizing x t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ']
    have hev : ∀ᶠ s in 𝓝 t, 0 < 1 + lam * s := by
      have hc : Continuous (fun s : ℝ ↦ 1 + lam * s) :=
        continuous_const.add (continuous_const.mul continuous_id)
      exact (hc.tendsto t).eventually (Ioi_mem_nhds hpos)
    have hloc : deriv (Real.degenerateExp lam x) =ᶠ[𝓝 t]
        fun s ↦ x * Real.degenerateExp lam (x - lam) s := by
      filter_upwards [hev] with s hs
      exact (hasDerivAt_degenerateExp hs).deriv
    rw [hloc.iteratedDeriv_eq, iteratedDeriv_const_mul_field, ih hpos,
      degenerateDescFactorial_succ_left, mul_assoc]
    congr 2
    push_cast
    ring

/-- Evaluation at zero:
$\left.\left(\frac{d}{dt}\right)^k e_\lambda^x(t)\right|_{t=0} = (x)_{k,\lambda}$. -/
theorem iteratedDeriv_degenerateExp_zero (lam x : ℝ) (k : ℕ) :
    iteratedDeriv k (Real.degenerateExp lam x) 0 = degenerateDescFactorial lam x k := by
  have hpos : (0 : ℝ) < 1 + lam * 0 := by norm_num
  rw [iteratedDeriv_degenerateExp k hpos, Real.degenerateExp_zero_arg, mul_one]

end RealDegenerateExp

end Papers.arxiv_2608_12927
