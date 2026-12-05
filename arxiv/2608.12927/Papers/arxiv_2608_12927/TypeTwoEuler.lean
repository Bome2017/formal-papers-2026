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

public import Papers.arxiv_2608_12927.Operators

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.Field
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Type 2 Degenerate Euler Numbers via Operators (Theorems 2.9 and 2.10)

This module formalizes the type 2 degenerate Euler numbers $E_{n,\lambda}$ (Eq. (12)) and the
operator identities leading to Theorems 2.9 and 2.10 in Taekyun Kim and Dae san Kim, *A study of
degenerate Bernoulli and Euler numbers via operators* (`arXiv:2608.12927`), under standard Lean
axioms.

## Main declarations

- `degTypeTwoEuler`: the type 2 degenerate Euler numbers $E_{n,\lambda}$ defined from the
  exponential generating series `degSech` (Eq. (12)), with generating-coefficient, derivative,
  functoriality, and classical $\lambda \to 0$ limit identities (`coeff_degSech`,
  `constantCoeff_iterate_derivative_degSech`, `degTypeTwoEuler_zero_param`,
  `tendsto_degTypeTwoEuler_zero`).
- `degSechCoeff`: the alternating binomial-factorial coefficients $a(n, k \mid \lambda)$
  (Eq. (37)), together with their two-term recurrence `degSechCoeff_succ`, triangular
  vanishing `degSechCoeff_eq_zero_of_lt`, involutive binomial inversion
  `binomial_inversion_involutive`, and inverse identity `degSechCoeff_binomial_identity`
  (Eq. (36)).
- `degSechOpFun`, `theorem_2_9_real`, `theorem_2_9_powerSeries`,
  `coeff_odd_degThetaFalling_X_mul_inv`: the operator rational-function expansion
  $g_{n,\lambda}(u)$ (Eqs. (32)–(37), Theorem 2.9) in both real-variable and formal
  power series forms.
- `coeff_degExp_mul_iterate_derivative_degSech`, `eq_34_printed_typo_counterexample`,
  `constantCoeff_degExp_mul_iterate_derivative_degSech`,
  `degExp_mul_iterate_derivative_degSech`, `realDegSech`, `eq_36_real`, `eq_37_real`: Eqs.
  (38)–(41), including the sharp repair and compiling counterexample for the
  display index typo in Eq. (38).
- `theorem_2_10`, `eulerNumber_eq_sum`, `exists_nontrivial_values_witness`: Theorem 2.10, its
  classical $\lambda = 0$ specialization to `eulerNumber`, and concrete non-vacuity evaluations.

## Source correspondence

- Section 1 (`arXiv:2608.12927`):
  - Eq. (12) and classical limit: `degTypeTwoEuler`, `coeff_degSech`,
    `degTypeTwoEuler_zero_param`, `tendsto_degTypeTwoEuler_zero`.
- Section 2 (`arXiv:2608.12927`):
  - Eqs. (32)–(37) & Theorem 2.9: `degSechOpFun`, `degSechCoeff`,
    `coeff_odd_degThetaFalling_X_mul_inv`, `binomial_inversion_involutive`,
    `degSechCoeff_binomial_identity`, `theorem_2_9_real`, `theorem_2_9_powerSeries`.
  - Eqs. (38)–(41) & Theorem 2.10:
    `coeff_degExp_mul_iterate_derivative_degSech`, `eq_34_printed_typo_counterexample`,
    `constantCoeff_degExp_mul_iterate_derivative_degSech`,
    `degExp_mul_iterate_derivative_degSech`, `realDegSech`, `eq_36_real`, `eq_37_real`,
    `theorem_2_10`, `eulerNumber_eq_sum`.

## Formalization notes

- In Eq. (38) (line 374 of `arXiv:2608.12927`), the Cauchy product prints
  $(n\lambda)_{m+k,\lambda}$ instead of $(n\lambda)_{m-k,\lambda}$. We refute the printed index
  at $\lambda = 1, n = 1, m = 1$ in `eq_34_printed_typo_counterexample` and prove the sharp
  $(m - k)$ formula in `coeff_degExp_mul_iterate_derivative_degSech`. Eq. (39)
  ($m = 0$) and Theorem 2.10 hold verbatim; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2608_12927

open Finset PowerSeries
open scoped Topology PowerSeries

/-! ### Type 2 degenerate Euler numbers (Eq. (12)) -/

section DegTypeTwoEuler

/-- The type 2 degenerate Euler numbers $E_{n,\lambda}$, defined as $n!$ times the
$X^n$-coefficient of $\mathrm{sech}_\lambda(X) = \frac{2}{e_\lambda(X) + e_\lambda^{-1}(X)}$. -/
noncomputable def degTypeTwoEuler {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) (n : ℕ) : R :=
  (n.factorial : R) * PowerSeries.coeff n (degSech R lam)

/-- Unfolding identity for `degTypeTwoEuler`. -/
theorem degTypeTwoEuler_def {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) (n : ℕ) :
    degTypeTwoEuler lam n = (n.factorial : R) * PowerSeries.coeff n (degSech R lam) := by rfl

@[simp]
theorem degTypeTwoEuler_zero {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) :
    degTypeTwoEuler lam 0 = 1 := by
  rw [degTypeTwoEuler_def, Nat.factorial_zero, Nat.cast_one, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_degSech]

/-- Exponential generating-series coefficient identity:
$[X^n] \mathrm{sech}_\lambda(X) = \frac{1}{n!} E_{n,\lambda}$. -/
theorem coeff_degSech {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) (n : ℕ) :
    PowerSeries.coeff n (degSech R lam) = (n.factorial : ℚ)⁻¹ • degTypeTwoEuler lam n := by
  rw [degTypeTwoEuler_def, Algebra.smul_def, ← mul_assoc]
  have hcast : (n.factorial : R) = algebraMap ℚ R (n.factorial : ℚ) := by simp
  have hinv : algebraMap ℚ R (n.factorial : ℚ)⁻¹ * (n.factorial : R) = 1 := by
    rw [hcast, ← map_mul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)),
      map_one]
  rw [hinv, one_mul]

/-- Coefficient formula for the $n$-th formal derivative of `degSech`:
$[X^k] \left(\frac{d}{dX}\right)^n \mathrm{sech}_\lambda(X) = \frac{1}{k!} E_{k+n,\lambda}$. -/
theorem coeff_iterate_derivative_degSech {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R)
    (n k : ℕ) :
    PowerSeries.coeff k ((PowerSeries.derivative^[n]) (degSech R lam)) =
      (k.factorial : ℚ)⁻¹ • degTypeTwoEuler lam (k + n) := by
  rw [PowerSeries.coeff_iterate_derivative, coeff_degSech, Algebra.smul_def, Algebra.smul_def]
  have hcast : ((k + 1).ascFactorial n : R) = algebraMap ℚ R ((k + 1).ascFactorial n : ℚ) := by
    simp
  have hfac :
      algebraMap ℚ R (((k + n).factorial : ℚ)⁻¹) * ((k + 1).ascFactorial n : R) =
        algebraMap ℚ R (k.factorial : ℚ)⁻¹ := by
    rw [hcast, ← map_mul]
    congr 1
    have hmul : (k.factorial : ℚ) * ((k + 1).ascFactorial n : ℚ) = ((k + n).factorial : ℚ) := by
      exact_mod_cast Nat.factorial_mul_ascFactorial k n
    have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hkn0 : ((k + n).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k + n))
    rw [← hmul]
    field_simp [hk0, hkn0]
  calc
    ((k + 1).ascFactorial n : R) *
        (algebraMap ℚ R (((k + n).factorial : ℚ)⁻¹) * degTypeTwoEuler lam (k + n))
      = (algebraMap ℚ R (((k + n).factorial : ℚ)⁻¹) * ((k + 1).ascFactorial n : R)) *
          degTypeTwoEuler lam (k + n) := by ring
    _ = algebraMap ℚ R (k.factorial : ℚ)⁻¹ * degTypeTwoEuler lam (k + n) := by rw [hfac]

/-- Constant-term identity
$\left.\left(\frac{d}{dX}\right)^n \mathrm{sech}_\lambda(X)\right|_{X=0} = E_{n,\lambda}$. -/
theorem constantCoeff_iterate_derivative_degSech {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R)
    (n : ℕ) :
    PowerSeries.constantCoeff ((PowerSeries.derivative^[n]) (degSech R lam)) =
      degTypeTwoEuler lam n := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_iterate_derivative_degSech, zero_add,
    Nat.factorial_zero, Nat.cast_one, inv_one, one_smul]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `degTypeTwoEuler`. -/
theorem map_degTypeTwoEuler {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam : R) (n : ℕ) :
    f (degTypeTwoEuler lam n) = degTypeTwoEuler (f lam) n := by
  rw [degTypeTwoEuler_def, degTypeTwoEuler_def, map_mul, map_natCast, ← PowerSeries.coeff_map,
    map_degSech]

/-- Classical specialization $E_{n,0} = E_n^*$ (`eulerNumber n`) over any commutative
$\mathbb{Q}$-algebra. -/
@[simp]
theorem degTypeTwoEuler_zero_param {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    degTypeTwoEuler (0 : R) n = algebraMap ℚ R (eulerNumber n) := by
  rw [degTypeTwoEuler_def, degSech_zero_param, PowerSeries.coeff_euler]
  have hcast : (n.factorial : R) = algebraMap ℚ R (n.factorial : ℚ) := by simp
  rw [hcast, ← map_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))]

/-- Continuity of $\lambda \mapsto E_{n,\lambda}$ on $\mathbb{R}$. -/
theorem continuous_degTypeTwoEuler (n : ℕ) :
    Continuous (fun lam : ℝ ↦ degTypeTwoEuler lam n) := by
  let P : Polynomial ℝ := degTypeTwoEuler (Polynomial.X : Polynomial ℝ) n
  have heq : (fun lam : ℝ ↦ degTypeTwoEuler lam n) = fun lam : ℝ ↦ P.eval lam := by
    ext lam
    have hmap := map_degTypeTwoEuler (Polynomial.evalRingHom lam) (Polynomial.X : Polynomial ℝ) n
    simpa [P] using hmap.symm
  rw [heq]
  exact P.continuous

/-- Classical limit $\lim_{\lambda \to 0} E_{n,\lambda} = E_n^*$ on $\mathbb{R}$. -/
theorem tendsto_degTypeTwoEuler_zero (n : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degTypeTwoEuler lam n) (𝓝 0) (𝓝 (eulerNumber n : ℝ)) := by
  simpa using (continuous_degTypeTwoEuler n).tendsto 0

end DegTypeTwoEuler

/-! ### Coefficients $a(n, k \mid \lambda)$ and binomial inversion (Eqs. (36)–(37)) -/

section DegSechCoeff

/-- The alternating binomial-factorial coefficients
$a(n, k \mid \lambda) = \sum_{j=0}^{k} (-1)^j \binom{k}{j} (2j + 1)_{n,\lambda}$. -/
def degSechCoeff {R : Type*} [CommRing R] (lam : R) (n k : ℕ) : R :=
  ∑ j ∈ Finset.range (k + 1),
    (-1 : R) ^ j * (k.choose j : R) * degenerateDescFactorial lam ((2 * j + 1 : ℕ) : R) n

/-- Unfolding identity for `degSechCoeff`. -/
theorem degSechCoeff_def {R : Type*} [CommRing R] (lam : R) (n k : ℕ) :
    degSechCoeff lam n k =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : R) ^ j * (k.choose j : R) *
          degenerateDescFactorial lam ((2 * j + 1 : ℕ) : R) n := by
  rfl

@[simp]
theorem degSechCoeff_zero_zero {R : Type*} [CommRing R] (lam : R) :
    degSechCoeff lam 0 0 = 1 := by
  simp [degSechCoeff_def]

@[simp]
theorem degSechCoeff_zero_succ {R : Type*} [CommRing R] (lam : R) (k : ℕ) :
    degSechCoeff lam 0 (k + 1) = 0 := by
  rw [degSechCoeff_def]
  have h := add_pow (-1 : R) (1 : R) (k + 1)
  simp only [neg_add_cancel, zero_pow (Nat.succ_ne_zero k), one_pow, mul_one] at h
  simpa [degenerateDescFactorial_zero] using h.symm

/-- Ring homomorphisms preserve `degSechCoeff`. -/
theorem map_degSechCoeff {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (lam : R)
    (n k : ℕ) :
    f (degSechCoeff lam n k) = degSechCoeff (f lam) n k := by
  rw [degSechCoeff_def, degSechCoeff_def, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_mul, map_pow, map_neg, map_one, map_natCast,
    RingHom.map_degenerateDescFactorial, map_natCast]

/-- Two-term recurrence for `degSechCoeff`:
$a(n+1, k \mid \lambda) = (2k + 1 - n\lambda)\, a(n, k \mid \lambda) -
2k\, a(n, k-1 \mid \lambda)$ (with the $k = 0$ boundary term equal to $0$). -/
theorem degSechCoeff_succ {R : Type*} [CommRing R] (lam : R) (n k : ℕ) :
    degSechCoeff lam (n + 1) k =
      ((2 * k + 1 : R) - (n : R) * lam) * degSechCoeff lam n k -
        (if k = 0 then 0 else (2 * k : R) * degSechCoeff lam n (k - 1)) := by
  cases k with
  | zero =>
    simp only [degSechCoeff_def, Finset.range_one, Finset.sum_singleton, pow_zero,
      Nat.choose_self, Nat.cast_one, mul_one, mul_zero, zero_add, Nat.cast_zero, ↓reduceIte,
      sub_zero, degenerateDescFactorial_succ]
    ring
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [degSechCoeff_def, degSechCoeff_def, degSechCoeff_def, Finset.mul_sum, Finset.mul_sum]
    have hsplit : ∀ j ∈ Finset.range (k + 2),
        (-1 : R) ^ j * ((k + 1).choose j : R) *
            degenerateDescFactorial lam ((2 * j + 1 : ℕ) : R) (n + 1) =
          ((2 * ((k + 1 : ℕ) : R) + 1) - (n : R) * lam) *
              ((-1 : R) ^ j * ((k + 1).choose j : R) *
                degenerateDescFactorial lam ((2 * j + 1 : ℕ) : R) n) -
            (-1 : R) ^ j * (((k + 1).choose j : R) * (2 * (((k + 1 : ℕ) : R) - (j : R)))) *
              degenerateDescFactorial lam ((2 * j + 1 : ℕ) : R) n := by
      intro j _
      rw [degenerateDescFactorial_succ]
      push_cast
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_range_succ]
    simp only [sub_self, mul_zero, zero_mul, add_zero]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hle : j ≤ k + 1 := Nat.le_of_lt_succ (Nat.lt_succ_of_lt (Finset.mem_range.mp hj))
    have hnat : (k + 1).choose j * (k + 1 - j) = (k + 1) * k.choose j := by
      rw [mul_comm (k + 1), ← Nat.choose_mul_succ_eq k j]
    have hch : ((k + 1).choose j : R) * (((k + 1 : ℕ) : R) - (j : R)) =
        ((k + 1 : ℕ) : R) * (k.choose j : R) := by
      rw [← Nat.cast_sub hle, ← Nat.cast_mul, hnat, Nat.cast_mul]
    calc
      (-1 : R) ^ j * (((k + 1).choose j : R) * (2 * (((k + 1 : ℕ) : R) - (j : R)))) *
          degenerateDescFactorial lam ((2 * j + 1 : ℕ) : R) n
        = 2 * (((k + 1).choose j : R) * (((k + 1 : ℕ) : R) - (j : R))) *
            ((-1 : R) ^ j * degenerateDescFactorial lam ((2 * j + 1 : ℕ) : R) n) := by ring
      _ = 2 * (((k + 1 : ℕ) : R) * (k.choose j : R)) *
            ((-1 : R) ^ j * degenerateDescFactorial lam ((2 * j + 1 : ℕ) : R) n) := by rw [hch]
      _ = (2 * ((k + 1 : ℕ) : R)) *
            ((-1 : R) ^ j * (k.choose j : R) *
              degenerateDescFactorial lam ((2 * j + 1 : ℕ) : R) n) := by ring

/-- Triangular vanishing $a(n, k \mid \lambda) = 0$ for $n < k$. -/
theorem degSechCoeff_eq_zero_of_lt {R : Type*} [CommRing R] (lam : R) :
    ∀ {n k : ℕ}, n < k → degSechCoeff lam n k = 0
  | 0, 0, hk => absurd hk (Nat.not_lt_zero 0)
  | 0, k + 1, _ => degSechCoeff_zero_succ lam k
  | n + 1, 0, hk => absurd hk (Nat.not_lt_zero (n + 1))
  | n + 1, k + 1, hk => by
    rw [degSechCoeff_succ, Nat.add_sub_cancel,
      degSechCoeff_eq_zero_of_lt lam (Nat.lt_of_succ_lt hk),
      degSechCoeff_eq_zero_of_lt lam (Nat.lt_of_succ_lt_succ hk)]
    simp

/-- Forward implication of binomial inversion over any commutative ring. -/
private lemma binomial_inversion_imp {R : Type*} [CommRing R] (f g : ℕ → R)
    (hg : ∀ j, g j = ∑ k ∈ Finset.range (j + 1), (j.choose k : R) * (-1 : R) ^ k * f k)
    (j : ℕ) :
    f j = ∑ k ∈ Finset.range (j + 1), (j.choose k : R) * (-1 : R) ^ k * g k := by
  have hsub : ∀ k ∈ Finset.range (j + 1),
      (j.choose k : R) * (-1 : R) ^ k * g k =
        ∑ i ∈ Finset.range (j + 1),
          (j.choose k : R) * (k.choose i : R) * (-1 : R) ^ k * (-1 : R) ^ i * f i := by
    intro k hk
    have hkj : k ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hg k]
    have hext : ∑ i ∈ Finset.range (k + 1), (k.choose i : R) * (-1 : R) ^ i * f i =
        ∑ i ∈ Finset.range (j + 1), (k.choose i : R) * (-1 : R) ^ i * f i := by
      refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hkj)) fun i _ hni ↦ ?_
      have hki : k < i :=
        Nat.lt_of_not_ge (fun hle ↦ hni (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)))
      rw [Nat.choose_eq_zero_of_lt hki, Nat.cast_zero, zero_mul, zero_mul]
    rw [hext, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  rw [Finset.sum_congr rfl hsub, Finset.sum_comm]
  rw [Finset.sum_eq_single j]
  · rw [Finset.sum_eq_single j]
    · rw [Nat.choose_self, Nat.cast_one, one_mul, one_mul, ← pow_add, ← two_mul, pow_mul]
      simp
    · intro k hk hkj
      have hlt : k < j := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hkj
      rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero]
      ring
    · intro hj
      exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self j)) hj
  · intro i hi hij
    have hij_lt : i < j := lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hij
    have hrange : j + 1 = i + (j - i + 1) := by omega
    rw [hrange, Finset.sum_range_add]
    have hlow : ∑ k ∈ Finset.range i,
        (j.choose k : R) * (k.choose i : R) * (-1 : R) ^ k * (-1 : R) ^ i * f i = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk), Nat.cast_zero]
      ring
    rw [hlow, zero_add]
    have hhigh : ∀ m ∈ Finset.range (j - i + 1),
        (j.choose (i + m) : R) * ((i + m).choose i : R) *
            (-1 : R) ^ (i + m) * (-1 : R) ^ i * f i =
          (j.choose i : R) * f i * (((j - i).choose m : R) * (-1 : R) ^ m) := by
      intro m _
      have hch : (j.choose (i + m) : R) * ((i + m).choose i : R) =
          (j.choose i : R) * ((j - i).choose m : R) := by
        have hnat := Nat.choose_mul (n := j) (Nat.le_add_right i m)
        rw [Nat.add_sub_cancel_left] at hnat
        rw [← Nat.cast_mul, ← Nat.cast_mul, hnat]
      have hsign : (-1 : R) ^ (i + m) * (-1 : R) ^ i = (-1 : R) ^ m := by
        rw [pow_add, mul_right_comm ((-1 : R) ^ i), ← pow_add, ← two_mul, pow_mul]
        simp
      calc
        (j.choose (i + m) : R) * ((i + m).choose i : R) *
            (-1 : R) ^ (i + m) * (-1 : R) ^ i * f i
          = ((j.choose (i + m) : R) * ((i + m).choose i : R)) *
              ((-1 : R) ^ (i + m) * (-1 : R) ^ i) * f i := by ring
        _ = ((j.choose i : R) * ((j - i).choose m : R)) * (-1 : R) ^ m * f i := by
            rw [hch, hsign]
        _ = (j.choose i : R) * f i * (((j - i).choose m : R) * (-1 : R) ^ m) := by ring
    rw [Finset.sum_congr rfl hhigh, ← Finset.mul_sum]
    obtain ⟨d, hd⟩ : ∃ d, j - i = d + 1 := ⟨j - i - 1, by omega⟩
    rw [hd]
    have hbin : ∑ m ∈ Finset.range (d + 1 + 1),
        ((d + 1).choose m : R) * (-1 : R) ^ m = 0 := by
      have h := add_pow (-1 : R) (1 : R) (d + 1)
      simp only [neg_add_cancel, zero_pow (Nat.succ_ne_zero d), one_pow, mul_one] at h
      simpa [mul_comm] using h.symm
    rw [hbin, mul_zero]
  · intro hj
    exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self j)) hj

/-- Involutive binomial inversion over any commutative ring:
$g(j) = \sum_{k=0}^j \binom{j}{k} (-1)^k f(k)$ for all $j$ if and only if
$f(j) = \sum_{k=0}^j \binom{j}{k} (-1)^k g(k)$ for all $j$. -/
theorem binomial_inversion_involutive {R : Type*} [CommRing R] (f g : ℕ → R) :
    (∀ j, g j = ∑ k ∈ Finset.range (j + 1), (j.choose k : R) * (-1 : R) ^ k * f k) ↔
      (∀ j, f j = ∑ k ∈ Finset.range (j + 1), (j.choose k : R) * (-1 : R) ^ k * g k) :=
  ⟨binomial_inversion_imp f g, binomial_inversion_imp g f⟩

/-- Inverse binomial identity for `degSechCoeff`:
$(2j + 1)_{n,\lambda} = \sum_{k=0}^{j} \binom{j}{k} a(n, k \mid \lambda) (-1)^k$. -/
theorem degSechCoeff_binomial_identity {R : Type*} [CommRing R] (lam : R) (n j : ℕ) :
    degenerateDescFactorial lam ((2 * j + 1 : ℕ) : R) n =
      ∑ k ∈ Finset.range (j + 1), (j.choose k : R) * degSechCoeff lam n k * (-1 : R) ^ k := by
  have hinv := (binomial_inversion_involutive
    (fun k ↦ degenerateDescFactorial lam ((2 * k + 1 : ℕ) : R) n)
    (fun k ↦ degSechCoeff lam n k)).mp
  have hg : ∀ i, degSechCoeff lam n i =
      ∑ k ∈ Finset.range (i + 1),
        (i.choose k : R) * (-1 : R) ^ k *
          degenerateDescFactorial lam ((2 * k + 1 : ℕ) : R) n := by
    intro i
    rw [degSechCoeff_def]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hinv hg j]
  refine Finset.sum_congr rfl fun k _ ↦ by ring

end DegSechCoeff

/-! ### Rational-function operator expansion $g_{n,\lambda}(u)$ and Theorem 2.9 -/

section Theorem29

/-- The function $g_{n,\lambda}(u) = u^{n\lambda} \left(u^{1-\lambda}\frac{d}{du}\right)^n
\left(\frac{u}{1 + u^2}\right)$ on $\mathbb{R}$. -/
noncomputable def degSechOpFun (lam : ℝ) (n : ℕ) (u : ℝ) : ℝ :=
  u ^ ((n : ℝ) * lam) * ((degDiffOp lam)^[n] (fun t : ℝ ↦ t / (1 + t ^ 2))) u

/-- Unfolding identity for `degSechOpFun`. -/
theorem degSechOpFun_def (lam : ℝ) (n : ℕ) (u : ℝ) :
    degSechOpFun lam n u =
      u ^ ((n : ℝ) * lam) * ((degDiffOp lam)^[n] (fun t : ℝ ↦ t / (1 + t ^ 2))) u := by rfl

@[simp]
theorem degSechOpFun_zero (lam u : ℝ) : degSechOpFun lam 0 u = u / (1 + u ^ 2) := by
  simp [degSechOpFun_def]

/-- Derivative step for the rational basis functions $t \mapsto t^{2k+1} (t^2 + 1)^{-(k+1)}$. -/
private lemma hasDerivAt_sechBasis (k : ℕ) (u : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t ^ (2 * k + 1) * (t ^ 2 + 1) ^ (-(k + 1 : ℤ)))
      (((2 * k + 1 : ℕ) : ℝ) * u ^ (2 * k) * (u ^ 2 + 1) ^ (-(k + 1 : ℤ)) -
        2 * (k + 1 : ℝ) * u ^ (2 * k + 2) * (u ^ 2 + 1) ^ (-(k + 2 : ℤ))) u := by
  have hnum : HasDerivAt (fun t : ℝ ↦ t ^ (2 * k + 1))
      (((2 * k + 1 : ℕ) : ℝ) * u ^ (2 * k)) u := by
    simpa using hasDerivAt_pow (2 * k + 1) u
  have hquad : HasDerivAt (fun t : ℝ ↦ t ^ 2 + 1) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).add_const (1 : ℝ)
  have hpow : HasDerivAt (fun t : ℝ ↦ (t ^ 2 + 1) ^ (k + 1))
      (((k + 1 : ℕ) : ℝ) * (u ^ 2 + 1) ^ k * (2 * u)) u :=
    hquad.pow (k + 1)
  have hpos : (0 : ℝ) < (u ^ 2 + 1) ^ (k + 1) := by positivity
  have hinv : HasDerivAt (fun t : ℝ ↦ ((t ^ 2 + 1) ^ (k + 1))⁻¹)
      (-(((k + 1 : ℕ) : ℝ) * (u ^ 2 + 1) ^ k * (2 * u)) / ((u ^ 2 + 1) ^ (k + 1)) ^ 2) u :=
    hpow.inv (ne_of_gt hpos)
  have hzpow_eq : (fun t : ℝ ↦ t ^ (2 * k + 1) * (t ^ 2 + 1) ^ (-(k + 1 : ℤ))) =
      fun t : ℝ ↦ t ^ (2 * k + 1) * ((t ^ 2 + 1) ^ (k + 1))⁻¹ := by
    ext t
    have he : (-(k + 1 : ℤ)) = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [he, zpow_neg, zpow_natCast]
  rw [hzpow_eq]
  refine (hnum.mul hinv).congr_deriv ?_
  have he1 : (-(k + 1 : ℤ)) = -((k + 1 : ℕ) : ℤ) := by push_cast; ring
  have he2 : (-(k + 2 : ℤ)) = -((k + 2 : ℕ) : ℤ) := by push_cast; ring
  rw [he1, he2, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
  have hq0 : u ^ 2 + 1 ≠ 0 := by positivity
  push_cast
  field_simp [hq0]
  ring

/-- Exact expansion of $\left(u \frac{d}{du}\right)_{n,\lambda} \left(\frac{u}{1 + u^2}\right)$
for all $u \in \mathbb{R}$. -/
theorem degEulerFallingOp_ratFun (lam : ℝ) (n : ℕ) (u : ℝ) :
    degEulerFallingOp lam n (fun t : ℝ ↦ t / (1 + t ^ 2)) u =
      ∑ k ∈ Finset.range (n + 1),
        degSechCoeff lam n k * u ^ (2 * k + 1) * (u ^ 2 + 1) ^ (-(k + 1 : ℤ)) := by
  induction n generalizing u with
  | zero =>
    simp only [degEulerFallingOp_zero, Finset.range_one, Finset.sum_singleton,
      degSechCoeff_zero_zero, mul_zero, zero_add, pow_one, one_mul, Nat.cast_zero]
    rw [zpow_neg_one, div_eq_mul_inv, add_comm (1 : ℝ) (u ^ 2)]
  | succ n ih =>
    rw [degEulerFallingOp_succ]
    have hfun : degEulerFallingOp lam n (fun t : ℝ ↦ t / (1 + t ^ 2)) =
        fun y : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
          degSechCoeff lam n k * y ^ (2 * k + 1) * (y ^ 2 + 1) ^ (-(k + 1 : ℤ)) :=
      funext ih
    have hderiv : HasDerivAt
        (fun y : ℝ ↦ ∑ k ∈ Finset.range (n + 1),
          degSechCoeff lam n k * y ^ (2 * k + 1) * (y ^ 2 + 1) ^ (-(k + 1 : ℤ)))
        (∑ k ∈ Finset.range (n + 1),
          degSechCoeff lam n k *
            ((((2 * k + 1 : ℕ) : ℝ) * u ^ (2 * k) * (u ^ 2 + 1) ^ (-(k + 1 : ℤ)) -
              2 * (k + 1 : ℝ) * u ^ (2 * k + 2) * (u ^ 2 + 1) ^ (-(k + 2 : ℤ))))) u := by
      refine HasDerivAt.fun_sum fun k _ ↦ ?_
      simpa [mul_assoc] using (hasDerivAt_sechBasis k u).const_mul (degSechCoeff lam n k)
    rw [hfun, hderiv.deriv, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hsplit : ∀ k ∈ Finset.range (n + 1),
        u * (degSechCoeff lam n k *
            ((((2 * k + 1 : ℕ) : ℝ) * u ^ (2 * k) * (u ^ 2 + 1) ^ (-(k + 1 : ℤ)) -
              2 * (k + 1 : ℝ) * u ^ (2 * k + 2) * (u ^ 2 + 1) ^ (-(k + 2 : ℤ))))) -
          (n : ℝ) * lam * (degSechCoeff lam n k * u ^ (2 * k + 1) * (u ^ 2 + 1) ^ (-(k + 1 : ℤ))) =
          ((2 * k + 1 : ℝ) - (n : ℝ) * lam) * degSechCoeff lam n k *
              u ^ (2 * k + 1) * (u ^ 2 + 1) ^ (-(k + 1 : ℤ)) -
            (2 * ((k + 1 : ℕ) : ℝ)) * degSechCoeff lam n k *
              u ^ (2 * (k + 1) + 1) * (u ^ 2 + 1) ^ (-((k + 1 : ℕ) + 1 : ℤ)) := by
      intro k _
      have hz : (-(k + 2 : ℤ)) = (-((k + 1 : ℕ) + 1 : ℤ)) := by push_cast; ring
      rw [hz]
      set A : ℝ := (u ^ 2 + 1) ^ (-(k + 1 : ℤ))
      set B : ℝ := (u ^ 2 + 1) ^ (-((k + 1 : ℕ) + 1 : ℤ))
      push_cast
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib]
    have hsum1 :
        ∑ k ∈ Finset.range (n + 1),
            ((2 * k + 1 : ℝ) - (n : ℝ) * lam) * degSechCoeff lam n k *
              u ^ (2 * k + 1) * (u ^ 2 + 1) ^ (-(k + 1 : ℤ)) =
          ∑ k ∈ Finset.range (n + 2),
            ((2 * k + 1 : ℝ) - (n : ℝ) * lam) * degSechCoeff lam n k *
              u ^ (2 * k + 1) * (u ^ 2 + 1) ^ (-(k + 1 : ℤ)) := by
      symm
      rw [Finset.sum_range_succ, degSechCoeff_eq_zero_of_lt lam (Nat.lt_succ_self n)]
      simp
    have hsum2 :
        ∑ k ∈ Finset.range (n + 1),
            (2 * ((k + 1 : ℕ) : ℝ)) * degSechCoeff lam n k *
              u ^ (2 * (k + 1) + 1) * (u ^ 2 + 1) ^ (-((k + 1 : ℕ) + 1 : ℤ)) =
          ∑ k ∈ Finset.range (n + 2),
            (if k = 0 then 0 else (2 * k : ℝ) * degSechCoeff lam n (k - 1)) *
              u ^ (2 * k + 1) * (u ^ 2 + 1) ^ (-(k + 1 : ℤ)) := by
      symm
      rw [Finset.sum_range_succ']
      simp
    rw [hsum1, hsum2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [degSechCoeff_succ]
    ring

/-- Real-variable rational expansion of $g_{n,\lambda}(u)$: for any integer $n \ge 0$,
$\lambda \in \mathbb{R}$, and $u > 0$,
$$g_{n,\lambda}(u) = \sum_{k=0}^{n} a(n, k \mid \lambda)\, u^{2k+1} (u^2 + 1)^{-k-1}.$$ -/
theorem theorem_2_9_real (lam : ℝ) (n : ℕ) {u : ℝ} (hu : 0 < u) :
    degSechOpFun lam n u =
      ∑ k ∈ Finset.range (n + 1),
        degSechCoeff lam n k * u ^ (2 * k + 1) * (u ^ 2 + 1) ^ (-(k + 1 : ℤ)) := by
  have hcd : ContDiffAt ℝ n (fun t : ℝ ↦ t / (1 + t ^ 2)) u := by
    refine (contDiff_id.div (contDiff_const.add (contDiff_id.pow 2)) ?_).contDiffAt
    intro t
    positivity
  have h21 := theorem_2_1_real lam n hu hcd
  rw [degSechOpFun_def, h21.1, h21.2, degEulerFallingOp_ratFun]

/-- Coefficient formula for $(X^2 + 1)^{-1}$ in $R\llbracket X \rrbracket$. -/
private lemma coeff_invOfUnit_X_sq_add_one {R : Type*} [CommRing R] :
    let Q : R⟦X⟧ := PowerSeries.invOfUnit ((PowerSeries.X : R⟦X⟧) ^ 2 + 1) 1
    (∀ j : ℕ, PowerSeries.coeff (2 * j) Q = (-1 : R) ^ j) ∧
      (∀ j : ℕ, PowerSeries.coeff (2 * j + 1) Q = 0) := by
  intro Q
  let S : R⟦X⟧ := PowerSeries.mk fun m ↦ if m % 2 = 0 then (-1 : R) ^ (m / 2) else 0
  have hc : PowerSeries.constantCoeff ((PowerSeries.X : R⟦X⟧) ^ 2 + 1) = ((1 : Rˣ) : R) := by
    simp
  have hmul : ((PowerSeries.X : R⟦X⟧) ^ 2 + 1) * S = 1 := by
    ext m
    rw [add_mul, one_mul, map_add, sq, mul_assoc]
    rcases m with _ | _ | m
    · simp [S]
    · simp [S]
    · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_one,
        ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero (m + 1))),
        PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      have hmod : (m + 2) % 2 = m % 2 := Nat.add_mod_right m 2
      rw [hmod]
      split_ifs with hm
      · have hdiv : (m + 2) / 2 = m / 2 + 1 := Nat.add_div_right m (by decide : 0 < 2)
        rw [hdiv, pow_succ]
        ring
      · simp
  have hQS : Q = S := by
    calc
      Q = Q * (((PowerSeries.X : R⟦X⟧) ^ 2 + 1) * S) := by rw [hmul, mul_one]
      _ = (Q * ((PowerSeries.X : R⟦X⟧) ^ 2 + 1)) * S := by ring
      _ = S := by rw [PowerSeries.invOfUnit_mul _ 1 hc, one_mul]
  rw [hQS]
  exact ⟨fun j ↦ by simp [S], fun j ↦ by simp [S]⟩

/-- Odd coefficients of the formal power series
$\left(X \frac{d}{dX}\right)_{n,\lambda} \left(\frac{X}{1 + X^2}\right)$ over any commutative ring
$R$. -/
theorem coeff_odd_degThetaFalling_X_mul_inv {R : Type*} [CommRing R] (lam : R) (n j : ℕ) :
    PowerSeries.coeff (2 * j + 1)
        (degThetaFalling lam n
          ((PowerSeries.X : R⟦X⟧) *
            PowerSeries.invOfUnit ((PowerSeries.X : R⟦X⟧) ^ 2 + 1) 1)) =
      (-1 : R) ^ j * degenerateDescFactorial lam ((2 * j + 1 : ℕ) : R) n := by
  rw [coeff_degThetaFalling, PowerSeries.coeff_succ_X_mul,
    (coeff_invOfUnit_X_sq_add_one (R := R)).1 j, mul_comm]

/-- Weighted formal derivative step on rational basis powers $U^{2k+1} W^{k+1}$ whenever
$(U^2 + 1) W = 1$ and $E \cdot \frac{d}{dX} U = U$. -/
private lemma weighted_derivative_sechBasis {R : Type*} [CommRing R] (E U W : R⟦X⟧)
    (hUW : (U ^ 2 + 1) * W = 1) (hdU : E * PowerSeries.derivative U = U) (k : ℕ) :
    E * PowerSeries.derivative (U ^ (2 * k + 1) * W ^ (k + 1)) =
      ((2 * k + 1 : ℕ) : R) • (U ^ (2 * k + 1) * W ^ (k + 1)) -
        ((2 * (k + 1) : ℕ) : R) • (U ^ (2 * (k + 1) + 1) * W ^ (k + 2)) := by
  have hdUpow : ∀ m : ℕ,
      E * PowerSeries.derivative (U ^ (m + 1)) = ((m + 1 : ℕ) : R) • U ^ (m + 1) := by
    intro m
    induction m with
    | zero => rw [pow_one, hdU, Nat.zero_add, Nat.cast_one, one_smul]
    | succ m ih =>
      rw [pow_succ U (m + 1), Derivation.leibniz]
      simp only [smul_eq_mul, smul_eq_C_mul] at ih ⊢
      rw [Nat.cast_succ (m + 1), map_add, map_one]
      linear_combination U ^ (m + 1) * hdU + U * ih
  have hdW : E * PowerSeries.derivative W = -(2 * U ^ 2 * W ^ 2) := by
    have h0 := congrArg (PowerSeries.derivative (R := R)) hUW
    rw [PowerSeries.derivative_one, Derivation.leibniz, map_add, PowerSeries.derivative_one,
      add_zero, sq, Derivation.leibniz] at h0
    simp only [smul_eq_mul] at h0
    linear_combination W * E * h0 - (E * PowerSeries.derivative W) * hUW - (2 * U * W ^ 2) * hdU
  have hdWpow : ∀ m : ℕ,
      E * PowerSeries.derivative (W ^ (m + 1)) =
        -(((2 * (m + 1) : ℕ) : R) • (U ^ 2 * W ^ (m + 2))) := by
    intro m
    induction m with
    | zero =>
      rw [pow_one, hdW, smul_eq_C_mul]
      simp only [Nat.zero_add, mul_one, Nat.cast_ofNat, map_ofNat]
      ring
    | succ m ih =>
      rw [pow_succ W (m + 1), Derivation.leibniz]
      simp only [smul_eq_mul, smul_eq_C_mul] at ih ⊢
      have hcast : ((2 * (m + 1 + 1) : ℕ) : R) = ((2 * (m + 1) : ℕ) : R) + 2 := by
        push_cast
        ring
      rw [hcast, map_add, map_ofNat, pow_succ W (m + 2)]
      linear_combination W ^ (m + 1) * hdW + W * ih
  have h1 := hdUpow (2 * k)
  have h2 := hdWpow k
  rw [Derivation.leibniz]
  simp only [smul_eq_mul, smul_eq_C_mul] at h1 h2 ⊢
  linear_combination U ^ (2 * k + 1) * h2 + W ^ (k + 1) * h1

/-- Formal power series rational expansion over any commutative ring $R$: with
$Q = (X^2 + 1)^{-1} \in R\llbracket X \rrbracket$,
$$\left(X \frac{d}{dX}\right)_{n,\lambda} (X Q) =
\sum_{k=0}^{n} a(n, k \mid \lambda)\, X^{2k+1} Q^{k+1}.$$ -/
theorem theorem_2_9_powerSeries {R : Type*} [CommRing R] (lam : R) (n : ℕ) :
    let Q : R⟦X⟧ := PowerSeries.invOfUnit ((PowerSeries.X : R⟦X⟧) ^ 2 + 1) 1
    degThetaFalling lam n ((PowerSeries.X : R⟦X⟧) * Q) =
      ∑ k ∈ Finset.range (n + 1),
        degSechCoeff lam n k • ((PowerSeries.X : R⟦X⟧) ^ (2 * k + 1) * Q ^ (k + 1)) := by
  intro Q
  have hc : PowerSeries.constantCoeff ((PowerSeries.X : R⟦X⟧) ^ 2 + 1) = ((1 : Rˣ) : R) := by
    simp
  have hPQ : ((PowerSeries.X : R⟦X⟧) ^ 2 + 1) * Q = 1 := PowerSeries.mul_invOfUnit _ 1 hc
  have hdX : (PowerSeries.X : R⟦X⟧) * PowerSeries.derivative (PowerSeries.X : R⟦X⟧) =
      (PowerSeries.X : R⟦X⟧) := by simp
  induction n with
  | zero => simp
  | succ n ih =>
    rw [degThetaFalling_succ, ih, map_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    have hsplit : ∀ k ∈ Finset.range (n + 1),
        thetaOp (degSechCoeff lam n k • ((PowerSeries.X : R⟦X⟧) ^ (2 * k + 1) * Q ^ (k + 1))) -
          ((n : R) * lam) •
            (degSechCoeff lam n k • ((PowerSeries.X : R⟦X⟧) ^ (2 * k + 1) * Q ^ (k + 1))) =
          (((2 * k + 1 : R) - (n : R) * lam) * degSechCoeff lam n k) •
              ((PowerSeries.X : R⟦X⟧) ^ (2 * k + 1) * Q ^ (k + 1)) -
            ((2 * ((k + 1 : ℕ) : R)) * degSechCoeff lam n k) •
              ((PowerSeries.X : R⟦X⟧) ^ (2 * (k + 1) + 1) * Q ^ ((k + 1) + 1)) := by
      intro k _
      rw [LinearMap.map_smul, thetaOp_def,
        weighted_derivative_sechBasis (PowerSeries.X : R⟦X⟧) (PowerSeries.X : R⟦X⟧) Q hPQ hdX k]
      simp only [smul_eq_C_mul]
      push_cast
      simp only [map_sub, map_mul, map_add, map_ofNat, map_natCast, map_one]
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib]
    have hsum1 :
        ∑ k ∈ Finset.range (n + 1),
            (((2 * k + 1 : R) - (n : R) * lam) * degSechCoeff lam n k) •
              ((PowerSeries.X : R⟦X⟧) ^ (2 * k + 1) * Q ^ (k + 1)) =
          ∑ k ∈ Finset.range (n + 2),
            (((2 * k + 1 : R) - (n : R) * lam) * degSechCoeff lam n k) •
              ((PowerSeries.X : R⟦X⟧) ^ (2 * k + 1) * Q ^ (k + 1)) := by
      symm
      rw [Finset.sum_range_succ, degSechCoeff_eq_zero_of_lt lam (Nat.lt_succ_self n)]
      simp
    have hsum2 :
        ∑ k ∈ Finset.range (n + 1),
            ((2 * ((k + 1 : ℕ) : R)) * degSechCoeff lam n k) •
              ((PowerSeries.X : R⟦X⟧) ^ (2 * (k + 1) + 1) * Q ^ ((k + 1) + 1)) =
          ∑ k ∈ Finset.range (n + 2),
            (if k = 0 then (0 : R) else (2 * k : R) * degSechCoeff lam n (k - 1)) •
              ((PowerSeries.X : R⟦X⟧) ^ (2 * k + 1) * Q ^ (k + 1)) := by
      symm
      rw [Finset.sum_range_succ']
      simp
    rw [hsum1, hsum2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [degSechCoeff_succ, sub_smul]

end Theorem29

/-! ### Eqs. (38)–(41), Theorem 2.10, and Eq. (38) note -/

section Theorem210

/-- Cauchy-product coefficient formula:
$$[X^m] \left(e_\lambda^{n\lambda}(X) \frac{d^n}{dX^n} \mathrm{sech}_\lambda(X)\right) =
\frac{1}{m!} \sum_{k=0}^{m} \binom{m}{k} E_{k+n,\lambda} (n\lambda)_{m-k,\lambda}.$$ -/
theorem coeff_degExp_mul_iterate_derivative_degSech {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) (n m : ℕ) :
    PowerSeries.coeff m
        (PowerSeries.degExp lam ((n : R) * lam) * (PowerSeries.derivative^[n]) (degSech R lam)) =
      (m.factorial : ℚ)⁻¹ •
        ∑ k ∈ Finset.range (m + 1),
          (m.choose k : R) * degTypeTwoEuler lam (k + n) *
            degenerateDescFactorial lam ((n : R) * lam) (m - k) := by
  rw [mul_comm, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.smul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [coeff_iterate_derivative_degSech, PowerSeries.coeff_degExp, Algebra.smul_def,
    Algebra.smul_def, Algebra.smul_def]
  have hq : algebraMap ℚ R (k.factorial : ℚ)⁻¹ * algebraMap ℚ R ((m - k).factorial : ℚ)⁻¹ =
      algebraMap ℚ R (m.factorial : ℚ)⁻¹ * (m.choose k : R) := by
    have hcast : (m.choose k : R) = algebraMap ℚ R (m.choose k : ℚ) := by simp
    rw [hcast, ← map_mul, ← map_mul]
    congr 1
    have hmul : (m.choose k : ℚ) * (k.factorial : ℚ) * ((m - k).factorial : ℚ) =
        (m.factorial : ℚ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
    have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hmk0 : ((m - k).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - k))
    have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    field_simp [hk0, hmk0, hm0]
    linarith
  calc
    (algebraMap ℚ R (k.factorial : ℚ)⁻¹ * degTypeTwoEuler lam (k + n)) *
        (algebraMap ℚ R ((m - k).factorial : ℚ)⁻¹ *
          degenerateDescFactorial lam ((n : R) * lam) (m - k))
      = (algebraMap ℚ R (k.factorial : ℚ)⁻¹ * algebraMap ℚ R ((m - k).factorial : ℚ)⁻¹) *
          (degTypeTwoEuler lam (k + n) *
            degenerateDescFactorial lam ((n : R) * lam) (m - k)) := by ring
    _ = (algebraMap ℚ R (m.factorial : ℚ)⁻¹ * (m.choose k : R)) *
          (degTypeTwoEuler lam (k + n) *
            degenerateDescFactorial lam ((n : R) * lam) (m - k)) := by rw [hq]
    _ = algebraMap ℚ R (m.factorial : ℚ)⁻¹ *
          ((m.choose k : R) * degTypeTwoEuler lam (k + n) *
            degenerateDescFactorial lam ((n : R) * lam) (m - k)) := by ring

/-- Constant-term evaluation ($m = 0$) of the Cauchy product:
$\left. e_\lambda^{n\lambda}(X) \frac{d^n}{dX^n} \mathrm{sech}_\lambda(X) \right|_{X=0} =
E_{n,\lambda}$. -/
theorem constantCoeff_degExp_mul_iterate_derivative_degSech {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) (n : ℕ) :
    PowerSeries.constantCoeff
        (PowerSeries.degExp lam ((n : R) * lam) * (PowerSeries.derivative^[n]) (degSech R lam)) =
      degTypeTwoEuler lam n := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    coeff_degExp_mul_iterate_derivative_degSech]
  simp

/-- Formal power series expansion over any commutative $\mathbb{Q}$-algebra $R$:
$$e_\lambda^{n\lambda}(X) \frac{d^n}{dX^n} \mathrm{sech}_\lambda(X) =
2 \sum_{k=0}^{n} a(n, k \mid \lambda)\, e_\lambda(X)^{2k+1} (e_\lambda(X)^2 + 1)^{-(k+1)}.$$ -/
theorem degExp_mul_iterate_derivative_degSech {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) (n : ℕ) :
    PowerSeries.degExp lam ((n : R) * lam) * (PowerSeries.derivative^[n]) (degSech R lam) =
      (2 : R) • ∑ k ∈ Finset.range (n + 1),
        degSechCoeff lam n k •
          (PowerSeries.degExp lam 1 ^ (2 * k + 1) *
            PowerSeries.invOfUnit (PowerSeries.degExp lam 1 ^ 2 + 1) (twoUnit R) ^ (k + 1)) := by
  let U : R⟦X⟧ := PowerSeries.degExp lam 1
  let W : R⟦X⟧ := PowerSeries.invOfUnit (U ^ 2 + 1) (twoUnit R)
  have hc : PowerSeries.constantCoeff (U ^ 2 + 1) = (twoUnit R : R) := by
    simp only [U, map_add, map_pow, PowerSeries.constantCoeff_degExp, one_pow, map_one,
      twoUnit_val]
    ring
  have hUW : (U ^ 2 + 1) * W = 1 := PowerSeries.mul_invOfUnit _ (twoUnit R) hc
  have hdU : PowerSeries.degExp lam lam * PowerSeries.derivative U = U := by
    rw [derivative_degExp_one, ← PowerSeries.degExp_add, add_sub_cancel]
  change PowerSeries.degExp lam ((n : R) * lam) * (PowerSeries.derivative^[n]) (degSech R lam) =
    (2 : R) • ∑ k ∈ Finset.range (n + 1), degSechCoeff lam n k • (U ^ (2 * k + 1) * W ^ (k + 1))
  induction n with
  | zero =>
    simp [U, W, degSech_eq_two_mul_degExp_mul_inv]
  | succ n ih =>
    let En : R⟦X⟧ := PowerSeries.degExp lam ((n : R) * lam)
    let Dn : R⟦X⟧ := (PowerSeries.derivative^[n]) (degSech R lam)
    have hstep : PowerSeries.degExp lam (((n + 1 : ℕ) : R) * lam) *
        (PowerSeries.derivative^[n + 1]) (degSech R lam) =
        PowerSeries.degExp lam lam * PowerSeries.derivative (En * Dn) -
          ((n : R) * lam) • (En * Dn) := by
      rw [Function.iterate_succ_apply', Derivation.leibniz]
      have hdEn : PowerSeries.degExp lam lam * PowerSeries.derivative En =
          ((n : R) * lam) • En := by
        rw [derivative_degExp, Algebra.mul_smul_comm, ← PowerSeries.degExp_add, add_sub_cancel]
      have hadd : PowerSeries.degExp lam lam * En =
          PowerSeries.degExp lam (((n + 1 : ℕ) : R) * lam) := by
        rw [← PowerSeries.degExp_add]
        congr 1
        push_cast
        ring
      simp only [smul_eq_mul, smul_eq_C_mul] at hdEn ⊢
      change PowerSeries.degExp lam (((n + 1 : ℕ) : R) * lam) * PowerSeries.derivative Dn =
        PowerSeries.degExp lam lam *
            (En * PowerSeries.derivative Dn + Dn * PowerSeries.derivative En) -
          PowerSeries.C ((n : R) * lam) * (En * Dn)
      linear_combination -(PowerSeries.derivative Dn) * hadd - Dn * hdEn
    rw [hstep]
    change PowerSeries.degExp lam lam * PowerSeries.derivative (En * Dn) -
        ((n : R) * lam) • (En * Dn) = _
    have hih : En * Dn =
        (2 : R) • ∑ k ∈ Finset.range (n + 1),
          degSechCoeff lam n k • (U ^ (2 * k + 1) * W ^ (k + 1)) := ih
    rw [hih, PowerSeries.derivative.map_smul, Algebra.mul_smul_comm,
      smul_comm ((n : R) * lam) (2 : R), ← smul_sub]
    congr 1
    rw [map_sum, Finset.mul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib]
    have hsplit : ∀ k ∈ Finset.range (n + 1),
        PowerSeries.degExp lam lam *
            PowerSeries.derivative (degSechCoeff lam n k • (U ^ (2 * k + 1) * W ^ (k + 1))) -
          ((n : R) * lam) • (degSechCoeff lam n k • (U ^ (2 * k + 1) * W ^ (k + 1))) =
          (((2 * k + 1 : R) - (n : R) * lam) * degSechCoeff lam n k) •
              (U ^ (2 * k + 1) * W ^ (k + 1)) -
            ((2 * ((k + 1 : ℕ) : R)) * degSechCoeff lam n k) •
              (U ^ (2 * (k + 1) + 1) * W ^ ((k + 1) + 1)) := by
      intro k _
      rw [PowerSeries.derivative.map_smul, Algebra.mul_smul_comm,
        weighted_derivative_sechBasis (PowerSeries.degExp lam lam) U W hUW hdU k]
      simp only [smul_eq_C_mul]
      push_cast
      simp only [map_sub, map_mul, map_add, map_ofNat, map_natCast, map_one]
      ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_sub_distrib]
    have hsum1 :
        ∑ k ∈ Finset.range (n + 1),
            (((2 * k + 1 : R) - (n : R) * lam) * degSechCoeff lam n k) •
              (U ^ (2 * k + 1) * W ^ (k + 1)) =
          ∑ k ∈ Finset.range (n + 2),
            (((2 * k + 1 : R) - (n : R) * lam) * degSechCoeff lam n k) •
              (U ^ (2 * k + 1) * W ^ (k + 1)) := by
      symm
      rw [Finset.sum_range_succ, degSechCoeff_eq_zero_of_lt lam (Nat.lt_succ_self n)]
      simp
    have hsum2 :
        ∑ k ∈ Finset.range (n + 1),
            ((2 * ((k + 1 : ℕ) : R)) * degSechCoeff lam n k) •
              (U ^ (2 * (k + 1) + 1) * W ^ ((k + 1) + 1)) =
          ∑ k ∈ Finset.range (n + 2),
            (if k = 0 then (0 : R) else (2 * k : R) * degSechCoeff lam n (k - 1)) •
              (U ^ (2 * k + 1) * W ^ (k + 1)) := by
      symm
      rw [Finset.sum_range_succ']
      simp
    rw [hsum1, hsum2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [degSechCoeff_succ, sub_smul]

/-- Explicit double-sum formula for the type 2 degenerate Euler numbers over any
characteristic-zero field $F$:
$E_{n,\lambda} = \sum_{k=0}^{n} 2^{-k} \sum_{j=0}^{k} (-1)^j \binom{k}{j} (2j + 1)_{n,\lambda}$. -/
theorem theorem_2_10 {F : Type*} [Field F] [CharZero F] (lam : F) (n : ℕ) :
    degTypeTwoEuler lam n =
      ∑ k ∈ Finset.range (n + 1),
        (2 : F) ^ (-(k : ℤ)) *
          ∑ j ∈ Finset.range (k + 1),
            (-1 : F) ^ j * (k.choose j : F) *
              degenerateDescFactorial lam ((2 * j + 1 : ℕ) : F) n := by
  rw [← constantCoeff_degExp_mul_iterate_derivative_degSech lam n,
    degExp_mul_iterate_derivative_degSech lam n]
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_smul, map_sum,
    smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [PowerSeries.coeff_smul, PowerSeries.coeff_zero_eq_constantCoeff_apply, smul_eq_mul,
    map_mul, map_pow, map_pow, PowerSeries.constantCoeff_degExp, one_pow, one_mul,
    PowerSeries.constantCoeff_invOfUnit, twoUnit_inv_val]
  have hhalf : algebraMap ℚ F (1 / 2) = (2 : F)⁻¹ := by simp
  rw [hhalf, degSechCoeff_def]
  have hpow : (2 : F) * ((2 : F)⁻¹ ^ (k + 1)) = (2 : F) ^ (-(k : ℤ)) := by
    have h2 : (2 : F) ≠ 0 := two_ne_zero
    rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ h2, one_mul, zpow_neg, zpow_natCast, inv_pow]
  calc
    (2 : F) * (degSechCoeff lam n k * (2 : F)⁻¹ ^ (k + 1))
      = ((2 : F) * ((2 : F)⁻¹ ^ (k + 1))) * degSechCoeff lam n k := by ring
    _ = (2 : F) ^ (-(k : ℤ)) * degSechCoeff lam n k := by rw [hpow]
    _ = _ := by rfl

/-- Classical $\lambda = 0$ double-sum identity for `eulerNumber n` ($E_n^*$). -/
theorem eulerNumber_eq_sum {F : Type*} [Field F] [CharZero F] (n : ℕ) :
    (eulerNumber n : F) =
      ∑ k ∈ Finset.range (n + 1),
        (2 : F) ^ (-(k : ℤ)) *
          ∑ j ∈ Finset.range (k + 1),
            (-1 : F) ^ j * (k.choose j : F) * ((2 * j + 1 : ℕ) : F) ^ n := by
  have h := theorem_2_10 (0 : F) n
  rw [degTypeTwoEuler_zero_param] at h
  have hcast : algebraMap ℚ F (eulerNumber n) = (eulerNumber n : F) := by simp
  rw [← hcast, h]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [degenerateDescFactorial_zero_left]

/-- The real-variable degenerate hyperbolic secant function
$\mathrm{sech}_\lambda(x) = \frac{2}{e_\lambda(x) + e_\lambda^{-1}(x)}$. -/
noncomputable def realDegSech (lam x : ℝ) : ℝ :=
  2 / (Real.degenerateExp lam 1 x + Real.degenerateExp lam (-1) x)

/-- Unfolding identity for `realDegSech`. -/
theorem realDegSech_def (lam x : ℝ) :
    realDegSech lam x =
      2 / (Real.degenerateExp lam 1 x + Real.degenerateExp lam (-1) x) := by rfl

@[simp]
theorem realDegSech_zero (lam : ℝ) : realDegSech lam 0 = 1 := by
  norm_num [realDegSech_def]

/-- Real-variable operator evaluation on $\{1 + \lambda x > 0\}$:
$$e_\lambda^{n\lambda}(x) \frac{d^n}{dx^n} \mathrm{sech}_\lambda(x) =
2 \, g_{n,\lambda}(e_\lambda(x)).$$ -/
theorem eq_36_real (lam : ℝ) (n : ℕ) {x : ℝ} (hpos : 0 < 1 + lam * x) :
    Real.degenerateExp lam ((n : ℝ) * lam) x * iteratedDeriv n (realDegSech lam) x =
      2 * degSechOpFun lam n (Real.degenerateExp lam 1 x) := by
  have hev_pos : ∀ᶠ w in 𝓝 x, 0 < 1 + lam * w := by
    have hc : Continuous (fun w : ℝ ↦ 1 + lam * w) :=
      continuous_const.add (continuous_const.mul continuous_id)
    exact (hc.tendsto x).eventually (Ioi_mem_nhds hpos)
  have hloc : realDegSech lam =ᶠ[𝓝 x]
      fun w ↦ 2 * ((fun t : ℝ ↦ t / (1 + t ^ 2)) (Real.degenerateExp lam 1 w)) := by
    filter_upwards [hev_pos] with w hw
    rw [realDegSech_def]
    have hu_pos : 0 < Real.degenerateExp lam 1 w := degenerateExp_pos hw
    have hu_ne : Real.degenerateExp lam 1 w ≠ 0 := ne_of_gt hu_pos
    have hprod : Real.degenerateExp lam 1 w * Real.degenerateExp lam (-1) w = 1 := by
      have hadd := Real.degenerateExp_add 1 (-1) w hw
      rw [add_neg_cancel, Real.degenerateExp_zero_right] at hadd
      exact hadd.symm
    have hinv : Real.degenerateExp lam (-1) w = (Real.degenerateExp lam 1 w)⁻¹ :=
      eq_inv_of_mul_eq_one_right hprod
    rw [hinv]
    have hden1 : 1 + Real.degenerateExp lam 1 w ^ 2 ≠ 0 := by positivity
    have hden2 : Real.degenerateExp lam 1 w + (Real.degenerateExp lam 1 w)⁻¹ ≠ 0 := by positivity
    field_simp [hu_ne, hden1, hden2]
    ring
  have hcd : ContDiffAt ℝ n (fun t : ℝ ↦ t / (1 + t ^ 2)) (Real.degenerateExp lam 1 x) := by
    refine (contDiff_id.div (contDiff_const.add (contDiff_id.pow 2)) ?_).contDiffAt
    intro t
    positivity
  rw [hloc.iteratedDeriv_eq, iteratedDeriv_const_mul_field,
    iteratedDeriv_comp_degenerateExp lam n hpos hcd, degSechOpFun_def]
  have hexp_pow : Real.degenerateExp lam ((n : ℝ) * lam) x =
      (Real.degenerateExp lam 1 x) ^ ((n : ℝ) * lam) := by
    by_cases hlam : lam = 0
    · subst hlam
      simp
    · rw [Real.degenerateExp_of_ne_zero hlam, Real.degenerateExp_of_ne_zero hlam,
        ← Real.rpow_mul (le_of_lt hpos)]
      congr 1
      ring
  rw [hexp_pow]
  ring

/-- Real-variable derivative evaluation at $x = 0$:
$\left.\frac{d^n}{dx^n} \mathrm{sech}_\lambda(x)\right|_{x=0} = 2 \, g_{n,\lambda}(1) =
\sum_{k=0}^{n} a(n, k \mid \lambda) 2^{-k} = E_{n,\lambda}$. -/
theorem eq_37_real (lam : ℝ) (n : ℕ) :
    iteratedDeriv n (realDegSech lam) 0 = 2 * degSechOpFun lam n 1 ∧
      2 * degSechOpFun lam n 1 =
        ∑ k ∈ Finset.range (n + 1), degSechCoeff lam n k * (2 : ℝ) ^ (-(k : ℤ)) ∧
      iteratedDeriv n (realDegSech lam) 0 = degTypeTwoEuler lam n := by
  have h0 : (0 : ℝ) < 1 + lam * 0 := by norm_num
  have h1 : iteratedDeriv n (realDegSech lam) 0 = 2 * degSechOpFun lam n 1 := by
    have h36 := eq_36_real lam n h0
    simpa using h36
  have h2 : 2 * degSechOpFun lam n 1 =
      ∑ k ∈ Finset.range (n + 1), degSechCoeff lam n k * (2 : ℝ) ^ (-(k : ℤ)) := by
    rw [theorem_2_9_real lam n zero_lt_one, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have h12 : ((1 : ℝ) ^ 2 + 1) = 2 := by norm_num
    rw [one_pow, mul_one, h12]
    have hpow : (2 : ℝ) * (2 : ℝ) ^ (-(k + 1 : ℤ)) = (2 : ℝ) ^ (-(k : ℤ)) := by
      have he : (-(k + 1 : ℤ)) = -1 + (-(k : ℤ)) := by ring
      rw [he, zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0), zpow_neg_one, ← mul_assoc,
        mul_inv_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0), one_mul]
    calc
      2 * (degSechCoeff lam n k * (2 : ℝ) ^ (-(k + 1 : ℤ)))
        = degSechCoeff lam n k * ((2 : ℝ) * (2 : ℝ) ^ (-(k + 1 : ℤ))) := by ring
      _ = degSechCoeff lam n k * (2 : ℝ) ^ (-(k : ℤ)) := by rw [hpow]
  refine ⟨h1, h2, ?_⟩
  rw [h1, h2, theorem_2_10 lam n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← degSechCoeff_def, mul_comm]

/-- Counterexample showing that replacing the $(m - k)$ falling-factorial order by $(m + k)$ in
the Cauchy product for $e_\lambda^{n\lambda}(X) \frac{d^n}{dX^n} \mathrm{sech}_\lambda(X)$ fails
at $R = \mathbb{Q}$, $\lambda = 1$, $n = 1$, $m = 1$: $E_{1,1} = 0$, $E_{2,1} = -1$, and the
actual $X^1$-coefficient is $-1$ whereas the $(m + k)$-indexed sum evaluates to $0$. -/
theorem eq_34_printed_typo_counterexample :
    degTypeTwoEuler (1 : ℚ) 1 = 0 ∧
      degTypeTwoEuler (1 : ℚ) 2 = -1 ∧
      ((1 : ℚ) *
        PowerSeries.coeff 1
          (PowerSeries.degExp (1 : ℚ) ((1 : ℚ) * 1) *
            (PowerSeries.derivative^[1]) (degSech ℚ 1))) ≠
        ∑ k ∈ Finset.range 2,
          ((1).choose k : ℚ) * degTypeTwoEuler (1 : ℚ) (k + 1) *
            degenerateDescFactorial (1 : ℚ) ((1 : ℚ) * 1) (1 + k) := by
  have he1 : degTypeTwoEuler (1 : ℚ) 1 = 0 := by
    rw [theorem_2_10]
    norm_num [Finset.sum_range_succ, degenerateDescFactorial_def, Finset.prod_range_succ]
  have he2 : degTypeTwoEuler (1 : ℚ) 2 = -1 := by
    rw [theorem_2_10]
    norm_num [Finset.sum_range_succ, degenerateDescFactorial_def, Finset.prod_range_succ]
  refine ⟨he1, he2, ?_⟩
  have h34 := coeff_degExp_mul_iterate_derivative_degSech (1 : ℚ) 1 1
  simp only [Nat.cast_one] at h34
  rw [h34]
  norm_num [Finset.sum_range_succ, he1, he2, degenerateDescFactorial_def, Finset.prod_range_succ]

/-- Non-vacuity sanity witness exhibiting nontrivial rational values and strict
$\lambda$-variation of `degTypeTwoEuler` and `degSechCoeff`. -/
theorem exists_nontrivial_values_witness :
    degTypeTwoEuler (1 : ℚ) 3 = 3 ∧
      degTypeTwoEuler (2 : ℚ) 3 = 6 ∧
      degTypeTwoEuler (0 : ℚ) 3 = 0 ∧
      degSechCoeff (1 : ℚ) 2 1 = -6 ∧
      degSechCoeff (0 : ℚ) 2 1 = -8 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [theorem_2_10]
    norm_num [Finset.sum_range_succ, degenerateDescFactorial_def, Finset.prod_range_succ]
  · rw [theorem_2_10]
    norm_num [Finset.sum_range_succ, degenerateDescFactorial_def, Finset.prod_range_succ]
  · rw [degTypeTwoEuler_zero_param, eulerNumber_three, map_zero]
  · norm_num [degSechCoeff_def, Finset.sum_range_succ, degenerateDescFactorial_def,
      Finset.prod_range_succ]
  · norm_num [degSechCoeff_def, Finset.sum_range_succ, degenerateDescFactorial_def,
      Finset.prod_range_succ]

end Theorem210

end Papers.arxiv_2608_12927
