module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pawan Singh Mehta, Biswajyoti Saha,
   "Ramaswami Type translation formulae for the polylogarithm functions", arXiv:2601.02921,
   https://arxiv.org/abs/2601.02921, DOI: https://doi.org/10.1007/s11139-026-01436-z. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
public import Papers.arxiv_2601_02921.Defs

import PaperLib.NumberTheory.BernoulliPolynomial.GeneratingKernel
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Generalized Euler Polynomials, Generating Series, and Power-Sum Formulae

This module establishes the algebraic, generating-function, and power-sum theory of the
generalized Euler polynomials $E_{q,n}(X)$ (`generalizedEulerPoly`) for the formalization of
`arXiv:2601.02921` under standard Lean axioms, built on canonical `Mathlib` and `PaperLib`
carriers (`Polynomial.bernoulli`, `Polynomial.euler`, `bernoulli`, `PowerSeries.exp`,
`Bernoulli.bernoulliGenKernel`, and `IsPrimitiveRoot`).

## Main declarations

- `Papers.arxiv_2601_02921.aeval_generalizedEulerPoly_of_ne_zero`,
  `Papers.arxiv_2601_02921.eval_generalizedEulerPoly_of_ne_zero`,
  `Papers.arxiv_2601_02921.generalizedEulerPoly_zero_right`,
  `Papers.arxiv_2601_02921.generalizedEulerPoly_one`,
  `Papers.arxiv_2601_02921.generalizedEulerPoly_two`: evaluations and identifications with
  $X^n$ at $q = 1$ and the classical Euler polynomials `Polynomial.euler` at $q = 2$.
- `Papers.arxiv_2601_02921.sum_range_generalizedEulerPoly_comp`,
  `Papers.arxiv_2601_02921.sum_range_aeval_generalizedEulerPoly`: difference-sum identity
  $\sum_{i=0}^{q-1} E_{q,n}(x + i) = q x^n$.
- `Papers.arxiv_2601_02921.generalizedEulerPoly_powerSeries_mul`,
  `Papers.arxiv_2601_02921.sum_range_exp_ne_zero`,
  `Papers.arxiv_2601_02921.hasSum_generalizedEulerPoly_generating`,
  `Papers.arxiv_2601_02921.tsum_generalizedEulerPoly_generating`,
  `Papers.arxiv_2601_02921.hasSum_real_generalizedEulerPoly_generating`,
  `Papers.arxiv_2601_02921.tsum_real_generalizedEulerPoly_generating`: formal and analytic
  exponential generating series for $E_{q,n}(x)$.
- `Papers.arxiv_2601_02921.sum_Icc_pow_mul_pow_eq_generalizedEulerPoly`,
  `Papers.arxiv_2601_02921.sum_Icc_inv_pow_mul_pow_eq_generalizedEulerPoly`: closed formulas for
  root-of-unity twisted power sums $\sum_{h=1}^{k-1} z^{\pm h} h^m$ via $E_{q,m}$.
- `Papers.arxiv_2601_02921.sum_Icc_pow_eq_bernoulli_sub`,
  `Papers.arxiv_2601_02921.sum_Icc_complex_pow_eq_bernoulli_sub`: Faulhaber-Bernoulli identity
  $\sum_{h=1}^{k-1} h^m = \frac{B_{m+1}(k) - B_{m+1}}{m + 1}$ over $\mathbb{Q}$ and $\mathbb{C}$.

## Source correspondence

- `Ramaswami-type-submission.tex` (`arXiv:2601.02921`):
  - Faulhaber-Bernoulli identity (, lines 200–204):
    `sum_Icc_pow_eq_bernoulli_sub`, `sum_Icc_complex_pow_eq_bernoulli_sub`
  - Generating series of generalized Euler polynomials (, lines 212–216):
    `generalizedEulerPoly_powerSeries_mul`, `sum_range_exp_ne_zero`,
    `hasSum_generalizedEulerPoly_generating`, `tsum_generalizedEulerPoly_generating`,
    `hasSum_real_generalizedEulerPoly_generating`, `tsum_real_generalizedEulerPoly_generating`
  - Difference-sum identity (, lines 428–436):
    `sum_range_generalizedEulerPoly_comp`, `sum_range_aeval_generalizedEulerPoly`
  - Lemma 2 (, `\eqref{m-power-sum-z}`, lines 421–455):
    `sum_Icc_pow_mul_pow_eq_generalizedEulerPoly`,
    `sum_Icc_inv_pow_mul_pow_eq_generalizedEulerPoly`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2601_02921

open Finset
open scoped BigOperators Polynomial

/-! ### Basic Evaluations and Classical Euler Bridge -/

/-- Algebra evaluation formula for `generalizedEulerPoly q n` when $q \ne 0$. -/
theorem aeval_generalizedEulerPoly_of_ne_zero {R : Type*} [CommRing R] [Algebra ℚ R]
    {q : ℕ} (hq : q ≠ 0) (n : ℕ) (x : R) :
    Polynomial.aeval x (generalizedEulerPoly q n) =
      algebraMap ℚ R ((q : ℚ) ^ (n + 1) / ((n : ℚ) + 1)) *
        (Polynomial.aeval (algebraMap ℚ R (1 / (q : ℚ)) * (x + 1))
            (Polynomial.bernoulli (n + 1)) -
          Polynomial.aeval (algebraMap ℚ R (1 / (q : ℚ)) * x)
            (Polynomial.bernoulli (n + 1))) := by
  rw [generalizedEulerPoly_of_ne_zero hq, map_mul, Polynomial.aeval_C, map_sub,
    Polynomial.aeval_comp, Polynomial.aeval_comp, map_mul, map_mul, Polynomial.aeval_C,
    Polynomial.aeval_X, map_add, Polynomial.aeval_X, map_one]

/-- Rational evaluation formula for `generalizedEulerPoly q n` when $q \ne 0$. -/
theorem eval_generalizedEulerPoly_of_ne_zero {q : ℕ} (hq : q ≠ 0) (n : ℕ) (x : ℚ) :
    (generalizedEulerPoly q n).eval x =
      (q : ℚ) ^ (n + 1) / ((n : ℚ) + 1) *
        ((Polynomial.bernoulli (n + 1)).eval ((x + 1) / (q : ℚ)) -
          (Polynomial.bernoulli (n + 1)).eval (x / (q : ℚ))) := by
  have h := aeval_generalizedEulerPoly_of_ne_zero (R := ℚ) hq n x
  simpa [div_eq_mul_inv, mul_comm] using h

/-- For $q \ge 1$, the $0$-th generalized Euler polynomial $E_{q,0}(X)$ is the constant $1$. -/
theorem generalizedEulerPoly_zero_right {q : ℕ} (hq : 1 ≤ q) :
    generalizedEulerPoly q 0 = 1 := by
  refine Polynomial.funext fun x ↦ ?_
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  rw [eval_generalizedEulerPoly_of_ne_zero (by omega) 0 x, Polynomial.eval_one]
  simp only [zero_add, pow_one, Nat.cast_zero, Polynomial.bernoulli_one, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_C]
  field_simp [hq0]
  ring

/-- For $q = 2$, the generalized Euler polynomial $E_{2,n}(X)$ coincides with the classical
Euler polynomial `Polynomial.euler n`. -/
theorem generalizedEulerPoly_two (n : ℕ) :
    generalizedEulerPoly 2 n = Polynomial.euler n := by
  refine Polynomial.funext fun x ↦ Rat.cast_injective (α := ℝ) ?_
  have hL : (((generalizedEulerPoly 2 n).eval x : ℚ) : ℝ) =
      Polynomial.aeval (x : ℝ) (generalizedEulerPoly 2 n) := by
    simpa [eq_ratCast] using
      (Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A := ℝ) x
        (generalizedEulerPoly 2 n)).symm
  have hR : (((Polynomial.euler n).eval x : ℚ) : ℝ) =
      Polynomial.aeval (x : ℝ) (Polynomial.euler n) := by
    simpa [eq_ratCast] using
      (Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A := ℝ) x (Polynomial.euler n)).symm
  rw [hL, hR, aeval_generalizedEulerPoly_of_ne_zero (R := ℝ) (by decide) n (x : ℝ),
    Polynomial.aeval_euler]
  have hrat2 : algebraMap ℚ ℝ (1 / ((2 : ℕ) : ℚ)) = (1 / 2 : ℝ) := by norm_num
  have hrat2' : algebraMap ℚ ℝ (1 / (2 : ℚ)) = (1 / 2 : ℝ) := by norm_num
  have hratc1 : algebraMap ℚ ℝ (((2 : ℕ) : ℚ) ^ (n + 1) / ((n : ℚ) + 1)) =
      (2 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) := by
    simp [map_div₀, map_pow, map_natCast, map_add, map_one]
  have hratc2 : algebraMap ℚ ℝ (2 / ((n : ℚ) + 1)) = 2 / ((n : ℝ) + 1) := by
    simp [map_div₀, map_natCast, map_add, map_one]
  rw [hrat2, hrat2', hratc1, hratc2]
  have ha1 : (1 / 2 : ℝ) * ((x : ℝ) + 1) = ((x : ℝ) + 1) / 2 := by ring
  have ha0 : (1 / 2 : ℝ) * (x : ℝ) = (x : ℝ) / 2 := by ring
  rw [ha1, ha0, ← bernoulliFun_eq_aeval, ← bernoulliFun_eq_aeval, ← bernoulliFun_eq_aeval]
  have hdup := bernoulliFun_duplication (n + 1) (x : ℝ)
  have hsub :
      (2 : ℝ) ^ (n + 1) *
          (bernoulliFun (n + 1) (((x : ℝ) + 1) / 2) - bernoulliFun (n + 1) ((x : ℝ) / 2)) =
        2 * (bernoulliFun (n + 1) (x : ℝ) -
          (2 : ℝ) ^ (n + 1) * bernoulliFun (n + 1) ((x : ℝ) / 2)) := by
    linear_combination hdup
  calc
    (2 : ℝ) ^ (n + 1) / ((n : ℝ) + 1) *
        (bernoulliFun (n + 1) (((x : ℝ) + 1) / 2) - bernoulliFun (n + 1) ((x : ℝ) / 2))
        = (2 : ℝ) ^ (n + 1) *
            (bernoulliFun (n + 1) (((x : ℝ) + 1) / 2) - bernoulliFun (n + 1) ((x : ℝ) / 2)) /
            ((n : ℝ) + 1) := by ring
    _ = 2 * (bernoulliFun (n + 1) (x : ℝ) -
            (2 : ℝ) ^ (n + 1) * bernoulliFun (n + 1) ((x : ℝ) / 2)) /
            ((n : ℝ) + 1) := by rw [hsub]
    _ = 2 / ((n : ℝ) + 1) *
          (bernoulliFun (n + 1) (x : ℝ) -
            (2 : ℝ) ^ (n + 1) * bernoulliFun (n + 1) ((x : ℝ) / 2)) := by ring

/-! ### Difference-Sum Polynomial and Evaluation Identities -/

/-- Difference-sum polynomial identity: for $q \ge 1$ and $n \in \mathbb{N}$,
$\sum_{i=0}^{q-1} E_{q,n}(X + i) = q X^n$ in $\mathbb{Q}[X]$. -/
theorem sum_range_generalizedEulerPoly_comp {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    ∑ i ∈ Finset.range q,
        (generalizedEulerPoly q n).comp (Polynomial.X + Polynomial.C (i : ℚ)) =
      (q : ℚ[X]) * Polynomial.X ^ n := by
  refine Polynomial.funext fun x ↦ ?_
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_natCast,
    Polynomial.eval_pow]
  have hterm : ∀ i ∈ Finset.range q,
      (generalizedEulerPoly q n).eval (x + (i : ℚ)) =
        (q : ℚ) ^ (n + 1) / ((n : ℚ) + 1) *
          ((Polynomial.bernoulli (n + 1)).eval ((x + ((i + 1 : ℕ) : ℚ)) / (q : ℚ)) -
            (Polynomial.bernoulli (n + 1)).eval ((x + (i : ℚ)) / (q : ℚ))) := by
    intro i _
    rw [eval_generalizedEulerPoly_of_ne_zero (by omega) n (x + (i : ℚ)), Nat.cast_add,
      Nat.cast_one, add_assoc]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  rw [Finset.sum_range_sub (fun i : ℕ ↦
    (Polynomial.bernoulli (n + 1)).eval ((x + (i : ℚ)) / (q : ℚ))) q]
  have hshift : (x + (q : ℚ)) / (q : ℚ) = 1 + x / (q : ℚ) := by
    field_simp [hq0]
    ring
  have hzero : (x + ((0 : ℕ) : ℚ)) / (q : ℚ) = x / (q : ℚ) := by simp
  rw [hshift, hzero, Polynomial.bernoulli_eval_one_add (n + 1) (x / (q : ℚ)), Nat.add_sub_cancel]
  push_cast
  rw [add_sub_cancel_left, div_pow, pow_succ' (q : ℚ) n]
  field_simp [hq0, hn]

/-- Difference-sum evaluation identity over any commutative $\mathbb{Q}$-algebra $R$:
for $q \ge 1$, $n \in \mathbb{N}$, and $x \in R$, $\sum_{i=0}^{q-1} E_{q,n}(x + i) = q x^n$. -/
theorem sum_range_aeval_generalizedEulerPoly {R : Type*} [CommRing R] [Algebra ℚ R]
    {q : ℕ} (hq : 1 ≤ q) (n : ℕ) (x : R) :
    ∑ i ∈ Finset.range q, Polynomial.aeval (x + (i : R)) (generalizedEulerPoly q n) =
      (q : R) * x ^ n := by
  have h := congr_arg (Polynomial.aeval x) (sum_range_generalizedEulerPoly_comp hq n)
  simpa [map_sum, Polynomial.aeval_comp, Polynomial.aeval_C] using h

/-- For $q = 1$, the generalized Euler polynomial $E_{1,n}(X)$ is the monomial $X^n$. -/
theorem generalizedEulerPoly_one (n : ℕ) : generalizedEulerPoly 1 n = Polynomial.X ^ n := by
  simpa using sum_range_generalizedEulerPoly_comp (q := 1) le_rfl n

/-! ### Formal and Analytic Exponential Generating Series -/

private lemma mul_X_cancel {R : Type*} [CommRing R] {f g : PowerSeries R}
    (h : PowerSeries.X * f = PowerSeries.X * g) : f = g := by
  ext n
  have hcoeff := congr_arg (PowerSeries.coeff (n + 1)) h
  simpa [PowerSeries.coeff_succ_X_mul] using hcoeff

private lemma exp_sub_one_eq_X_mul_unit (R : Type*) [CommRing R] [Algebra ℚ R] :
    ∃ u : PowerSeries R, IsUnit u ∧ PowerSeries.exp R - 1 = PowerSeries.X * u := by
  let u : PowerSeries R :=
    PowerSeries.mk fun n ↦ algebraMap ℚ R (1 / ((n + 1).factorial : ℚ))
  refine ⟨u, ?_, ?_⟩
  · rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [u]
  · ext n
    cases n with
    | zero =>
      simp [PowerSeries.coeff_zero_eq_constantCoeff]
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, map_sub, PowerSeries.coeff_exp,
        PowerSeries.coeff_one, ite_eq_right (Nat.succ_ne_zero n), sub_zero]
      simp [u]

private lemma sum_range_rescale_exp_mul_exp_sub_one {R : Type*} [CommRing R] [Algebra ℚ R]
    (q : ℕ) :
    (∑ j ∈ Finset.range q, PowerSeries.rescale (j : R) (PowerSeries.exp R)) *
        (PowerSeries.exp R - 1) =
      PowerSeries.rescale (q : R) (PowerSeries.exp R) - 1 := by
  rw [Finset.sum_mul]
  have hstep : ∀ j : ℕ,
      PowerSeries.rescale (j : R) (PowerSeries.exp R) * (PowerSeries.exp R - 1) =
        PowerSeries.rescale ((j + 1 : ℕ) : R) (PowerSeries.exp R) -
          PowerSeries.rescale (j : R) (PowerSeries.exp R) := by
    intro j
    have hexp :
        PowerSeries.rescale (j : R) (PowerSeries.exp R) * PowerSeries.exp R =
          PowerSeries.rescale ((j + 1 : ℕ) : R) (PowerSeries.exp R) := by
      conv_lhs => rhs; rw [← RingHom.id_apply (PowerSeries.exp R), ← PowerSeries.rescale_one]
      rw [PowerSeries.exp_mul_exp_eq_exp_add, Nat.cast_add, Nat.cast_one]
    rw [mul_sub, mul_one, hexp]
  rw [Finset.sum_congr rfl fun j _ ↦ hstep j]
  rw [Finset.sum_range_sub (fun j : ℕ ↦ PowerSeries.rescale (j : R) (PowerSeries.exp R)) q]
  simp

/-- Formal exponential generating series identity for `generalizedEulerPoly` in
$R\llbracket X \rrbracket$:
$\left(\sum_{j=0}^{q-1} \exp(j X)\right) \sum_{n=0}^{\infty} E_{q,n}(x) \frac{X^n}{n!} =
q \exp(x X)$. -/
theorem generalizedEulerPoly_powerSeries_mul {R : Type*} [CommRing R] [Algebra ℚ R]
    {q : ℕ} (hq : 1 ≤ q) (x : R) :
    (∑ j ∈ Finset.range q, PowerSeries.rescale (j : R) (PowerSeries.exp R)) *
        PowerSeries.mk (fun n ↦ (n.factorial : ℚ)⁻¹ •
          Polynomial.aeval x (generalizedEulerPoly q n)) =
      (q : R) • PowerSeries.rescale x (PowerSeries.exp R) := by
  let t1 : R := algebraMap ℚ R (1 / (q : ℚ)) * (x + 1)
  let t0 : R := algebraMap ℚ R (1 / (q : ℚ)) * x
  let S1 : PowerSeries R :=
    PowerSeries.mk fun n ↦ Polynomial.aeval t1 ((1 / n.factorial : ℚ) • Polynomial.bernoulli n)
  let S0 : PowerSeries R :=
    PowerSeries.mk fun n ↦ Polynomial.aeval t0 ((1 / n.factorial : ℚ) • Polynomial.bernoulli n)
  let G : PowerSeries R :=
    PowerSeries.mk fun n ↦ (n.factorial : ℚ)⁻¹ • Polynomial.aeval x (generalizedEulerPoly q n)
  have hB1 : S1 * (PowerSeries.exp R - 1) =
      PowerSeries.X * PowerSeries.rescale t1 (PowerSeries.exp R) :=
    Polynomial.bernoulli_generating_function t1
  have hB0 : S0 * (PowerSeries.exp R - 1) =
      PowerSeries.X * PowerSeries.rescale t0 (PowerSeries.exp R) :=
    Polynomial.bernoulli_generating_function t0
  have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
  have hq_inv : algebraMap ℚ R (1 / (q : ℚ)) * (q : R) = 1 := by
    rw [← map_natCast (algebraMap ℚ R) q, ← map_mul, one_div_mul_cancel hq0, map_one]
  have ht1q : t1 * (q : R) = x + 1 := by
    dsimp only [t1]
    calc
      algebraMap ℚ R (1 / (q : ℚ)) * (x + 1) * (q : R)
          = (algebraMap ℚ R (1 / (q : ℚ)) * (q : R)) * (x + 1) := by ring
      _ = x + 1 := by rw [hq_inv, one_mul]
  have ht0q : t0 * (q : R) = x := by
    dsimp only [t0]
    calc
      algebraMap ℚ R (1 / (q : ℚ)) * x * (q : R)
          = (algebraMap ℚ R (1 / (q : ℚ)) * (q : R)) * x := by ring
      _ = x := by rw [hq_inv, one_mul]
  have hres_diff : PowerSeries.rescale (q : R) (S1 - S0) = PowerSeries.X * G := by
    ext m
    cases m with
    | zero =>
      rw [PowerSeries.coeff_rescale, pow_zero, one_mul, map_sub, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk, Nat.factorial_zero, Nat.cast_one, div_one, one_smul,
        Polynomial.bernoulli_zero, map_one, map_one, sub_self,
        PowerSeries.coeff_zero_eq_constantCoeff, map_mul, PowerSeries.constantCoeff_X, zero_mul]
    | succ n =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_rescale, map_sub, PowerSeries.coeff_mk,
        PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        aeval_generalizedEulerPoly_of_ne_zero (by omega) n x]
      simp only [Algebra.smul_def, one_div, map_mul, Polynomial.aeval_C, Polynomial.algebraMap_eq]
      have hn1 : ((n : ℚ) + 1) ≠ 0 := by positivity
      have hfac : ((n + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n + 1)
      have hrat : (n.factorial : ℚ)⁻¹ * ((q : ℚ) ^ (n + 1) / ((n : ℚ) + 1)) =
          (q : ℚ) ^ (n + 1) * ((n + 1).factorial : ℚ)⁻¹ := by
        rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one]
        field_simp [hn1, hfac]
      have halg_q : algebraMap ℚ R ((q : ℚ) ^ (n + 1)) = (q : R) ^ (n + 1) := by
        simp [map_pow, map_natCast]
      have hlhs :
          (q : R) ^ (n + 1) *
              (algebraMap ℚ R ((n + 1).factorial : ℚ)⁻¹ *
                  Polynomial.aeval t1 (Polynomial.bernoulli (n + 1)) -
                algebraMap ℚ R ((n + 1).factorial : ℚ)⁻¹ *
                  Polynomial.aeval t0 (Polynomial.bernoulli (n + 1))) =
            algebraMap ℚ R ((q : ℚ) ^ (n + 1) * ((n + 1).factorial : ℚ)⁻¹) *
              (Polynomial.aeval t1 (Polynomial.bernoulli (n + 1)) -
                Polynomial.aeval t0 (Polynomial.bernoulli (n + 1))) := by
        rw [map_mul, halg_q]
        ring
      have hrhs :
          algebraMap ℚ R ((n.factorial : ℚ)⁻¹) *
              (algebraMap ℚ R ((q : ℚ) ^ (n + 1) / ((n : ℚ) + 1)) *
                (Polynomial.aeval (algebraMap ℚ R (q : ℚ)⁻¹ * (x + 1))
                    (Polynomial.bernoulli (n + 1)) -
                  Polynomial.aeval (algebraMap ℚ R (q : ℚ)⁻¹ * x)
                    (Polynomial.bernoulli (n + 1)))) =
            algebraMap ℚ R ((q : ℚ) ^ (n + 1) * ((n + 1).factorial : ℚ)⁻¹) *
              (Polynomial.aeval t1 (Polynomial.bernoulli (n + 1)) -
                Polynomial.aeval t0 (Polynomial.bernoulli (n + 1))) := by
        rw [← mul_assoc, ← map_mul (algebraMap ℚ R), hrat]
        simp only [t1, t0, one_div]
      exact hlhs.trans hrhs.symm
  have hsub : (S1 - S0) * (PowerSeries.exp R - 1) =
      PowerSeries.X * (PowerSeries.rescale t1 (PowerSeries.exp R) -
        PowerSeries.rescale t0 (PowerSeries.exp R)) := by
    linear_combination hB1 - hB0
  have hres := congr_arg (PowerSeries.rescale (q : R)) hsub
  simp only [map_mul, map_sub, map_one, PowerSeries.rescale_X, PowerSeries.rescale_rescale,
    ht1q, ht0q, hres_diff] at hres
  have hexp_sub : PowerSeries.rescale (x + 1) (PowerSeries.exp R) -
      PowerSeries.rescale x (PowerSeries.exp R) =
      PowerSeries.rescale x (PowerSeries.exp R) * (PowerSeries.exp R - 1) := by
    have hmul : PowerSeries.rescale x (PowerSeries.exp R) * PowerSeries.exp R =
        PowerSeries.rescale (x + 1) (PowerSeries.exp R) := by
      conv_lhs => rhs; rw [← RingHom.id_apply (PowerSeries.exp R), ← PowerSeries.rescale_one]
      rw [PowerSeries.exp_mul_exp_eq_exp_add]
    rw [mul_sub, mul_one, hmul]
  rw [← sum_range_rescale_exp_mul_exp_sub_one q, hexp_sub] at hres
  obtain ⟨u, hu, he⟩ := exp_sub_one_eq_X_mul_unit R
  rw [he] at hres
  have hC : PowerSeries.C (q : R) * PowerSeries.rescale x (PowerSeries.exp R) =
      (q : R) • PowerSeries.rescale x (PowerSeries.exp R) := by
    ext k
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_smul, smul_eq_mul]
  have hmul_eq :
      PowerSeries.X * (PowerSeries.X * (u *
          ((∑ j ∈ Finset.range q, PowerSeries.rescale (j : R) (PowerSeries.exp R)) * G))) =
        PowerSeries.X * (PowerSeries.X * (u *
          ((q : R) • PowerSeries.rescale x (PowerSeries.exp R)))) := by
    rw [← hC]
    calc
      PowerSeries.X * (PowerSeries.X * (u *
          ((∑ j ∈ Finset.range q, PowerSeries.rescale (j : R) (PowerSeries.exp R)) * G)))
          = PowerSeries.X * G *
              ((∑ j ∈ Finset.range q, PowerSeries.rescale (j : R) (PowerSeries.exp R)) *
                (PowerSeries.X * u)) := by ring
      _ = PowerSeries.C (q : R) * PowerSeries.X *
            (PowerSeries.rescale x (PowerSeries.exp R) * (PowerSeries.X * u)) := hres
      _ = PowerSeries.X * (PowerSeries.X * (u *
            (PowerSeries.C (q : R) * PowerSeries.rescale x (PowerSeries.exp R)))) := by ring
  exact hu.mul_left_cancel (mul_X_cancel (mul_X_cancel hmul_eq))

private lemma sum_range_exp_mul_exp_sub_one (q : ℕ) (t : ℂ) :
    (∑ j ∈ Finset.range q, Complex.exp ((j : ℂ) * t)) * (Complex.exp t - 1) =
      Complex.exp ((q : ℂ) * t) - 1 := by
  have hterm : ∀ j : ℕ, Complex.exp ((j : ℂ) * t) = (Complex.exp t) ^ j := fun j ↦ by
    rw [Complex.exp_nat_mul]
  simp_rw [hterm]
  rw [geom_sum_mul, ← Complex.exp_nat_mul]

/-- For $q \ge 2$ and $\|t\| < 2\pi / q$, the exponential sum
$\sum_{j=0}^{q-1} e^{j t}$ is nonzero. -/
theorem sum_range_exp_ne_zero {q : ℕ} (hq : 2 ≤ q) {t : ℂ}
    (ht : ‖t‖ < 2 * Real.pi / (q : ℝ)) :
    ∑ j ∈ Finset.range q, Complex.exp ((j : ℂ) * t) ≠ 0 := by
  by_cases ht0 : t = 0
  · subst ht0
    simp only [mul_zero, Complex.exp_zero, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]
    exact_mod_cast (by omega : q ≠ 0)
  · have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have hqt0 : (q : ℂ) * t ≠ 0 := mul_ne_zero (by exact_mod_cast (by omega : q ≠ 0)) ht0
    have hqt_norm : ‖(q : ℂ) * t‖ < 2 * Real.pi := by
      rw [norm_mul, Complex.norm_natCast]
      have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
      calc
        (q : ℝ) * ‖t‖ < (q : ℝ) * (2 * Real.pi / (q : ℝ)) :=
          mul_lt_mul_of_pos_left ht hq_pos
        _ = 2 * Real.pi := mul_div_cancel₀ _ hq0
    have hne := Bernoulli.exp_sub_one_ne_zero_of_norm_lt_two_pi hqt0 hqt_norm
    intro hsum
    have hmul := sum_range_exp_mul_exp_sub_one q t
    rw [hsum, zero_mul] at hmul
    exact hne hmul.symm

/-- Convergent complex exponential generating series for `generalizedEulerPoly q n` on the open
disk $\|t\| < 2\pi / q$ ($q \ge 2$):
$\sum_{n=0}^{\infty} E_{q,n}(x) \frac{t^n}{n!} = \frac{q e^{x t}}{\sum_{j=0}^{q-1} e^{j t}}$. -/
theorem hasSum_generalizedEulerPoly_generating {q : ℕ} (hq : 2 ≤ q) (x : ℂ) {t : ℂ}
    (ht : ‖t‖ < 2 * Real.pi / (q : ℝ)) :
    HasSum (fun n : ℕ ↦ Polynomial.aeval x (generalizedEulerPoly q n) * t ^ n / (n.factorial : ℂ))
      ((q : ℂ) * Complex.exp (x * t) / ∑ j ∈ Finset.range q, Complex.exp ((j : ℂ) * t)) := by
  by_cases ht0 : t = 0
  · subst ht0
    have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have hrhs :
        (q : ℂ) * Complex.exp (x * 0) / ∑ j ∈ Finset.range q, Complex.exp ((j : ℂ) * 0) = 1 := by
      simp [div_self hqC]
    rw [hrhs]
    refine (hasSum_ite_eq (0 : ℕ) (1 : ℂ)).congr_fun fun n ↦ ?_
    cases n with
    | zero =>
      simp [generalizedEulerPoly_zero_right (by omega : 1 ≤ q)]
    | succ n =>
      simp
  · let w : ℂ := (q : ℂ) * t
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have hq0 : (q : ℝ) ≠ 0 := hq_pos.ne'
    have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have hw_norm : ‖w‖ < 2 * Real.pi := by
      dsimp only [w]
      rw [norm_mul, Complex.norm_natCast]
      calc
        (q : ℝ) * ‖t‖ < (q : ℝ) * (2 * Real.pi / (q : ℝ)) :=
          mul_lt_mul_of_pos_left ht hq_pos
        _ = 2 * Real.pi := mul_div_cancel₀ _ hq0
    have hw0 : w ≠ 0 := mul_ne_zero hqC ht0
    have h1 := Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial ((x + 1) / (q : ℂ)) hw_norm
    have h0 := Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial (x / (q : ℂ)) hw_norm
    have hshift := (hasSum_nat_add_iff' 1).mpr (h1.sub h0)
    simp only [Finset.sum_range_one, pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, div_one,
      Polynomial.bernoulli_zero, map_one, sub_self, sub_zero] at hshift
    have ht_norm : ‖t‖ < 2 * Real.pi := by
      have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
      have hle : 2 * Real.pi / (q : ℝ) ≤ 2 * Real.pi := div_le_self (by positivity) hq1
      exact lt_of_lt_of_le ht hle
    have het1 : Complex.exp t - 1 ≠ 0 :=
      Bernoulli.exp_sub_one_ne_zero_of_norm_lt_two_pi ht0 ht_norm
    have hew1 : Complex.exp w - 1 ≠ 0 :=
      Bernoulli.exp_sub_one_ne_zero_of_norm_lt_two_pi hw0 hw_norm
    have hsum_ne : ∑ j ∈ Finset.range q, Complex.exp ((j : ℂ) * t) ≠ 0 :=
      sum_range_exp_ne_zero hq ht
    have hrhs :
        t⁻¹ * (Bernoulli.bernoulliGenKernel ((x + 1) / (q : ℂ)) w -
            Bernoulli.bernoulliGenKernel (x / (q : ℂ)) w) =
          (q : ℂ) * Complex.exp (x * t) / ∑ j ∈ Finset.range q, Complex.exp ((j : ℂ) * t) := by
      rw [Bernoulli.bernoulliGenKernel_of_ne_zero ((x + 1) / (q : ℂ)) hw0,
        Bernoulli.bernoulliGenKernel_of_ne_zero (x / (q : ℂ)) hw0]
      have hx1w : (x + 1) / (q : ℂ) * w = x * t + t := by
        dsimp only [w]
        field_simp [hqC]
      have hxw : x / (q : ℂ) * w = x * t := by
        dsimp only [w]
        field_simp [hqC]
      have hgeom : Complex.exp w - 1 =
          (∑ j ∈ Finset.range q, Complex.exp ((j : ℂ) * t)) * (Complex.exp t - 1) :=
        (sum_range_exp_mul_exp_sub_one q t).symm
      rw [hx1w, hxw, Complex.exp_add]
      rw [hgeom] at hew1 ⊢
      dsimp only [w]
      field_simp [ht0, het1, hsum_ne]
    rw [← hrhs]
    refine (hshift.mul_left t⁻¹).congr_fun fun n ↦ ?_
    rw [aeval_generalizedEulerPoly_of_ne_zero (by omega) n x]
    have halg : algebraMap ℚ ℂ ((q : ℚ) ^ (n + 1) / ((n : ℚ) + 1)) =
        (q : ℂ) ^ (n + 1) / ((n : ℂ) + 1) := by
      simp [map_div₀, map_pow, map_natCast, map_add, map_one]
    have hq_inv : algebraMap ℚ ℂ (1 / (q : ℚ)) = 1 / (q : ℂ) := by
      simp [map_natCast]
    have hx1 : 1 / (q : ℂ) * (x + 1) = (x + 1) / (q : ℂ) := by ring
    have hx0 : 1 / (q : ℂ) * x = x / (q : ℂ) := by ring
    rw [halg, hq_inv, hx1, hx0]
    have hn1 : ((n : ℂ) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hnfac : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
    dsimp only [w]
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one, pow_succ, mul_pow]
    field_simp [ht0, hn1, hnfac]
    ring

/-- `tsum` evaluation of the complex exponential generating series for `generalizedEulerPoly q n`
on $\|t\| < 2\pi / q$ ($q \ge 2$). -/
theorem tsum_generalizedEulerPoly_generating {q : ℕ} (hq : 2 ≤ q) (x : ℂ) {t : ℂ}
    (ht : ‖t‖ < 2 * Real.pi / (q : ℝ)) :
    (∑' n : ℕ, Polynomial.aeval x (generalizedEulerPoly q n) * t ^ n / (n.factorial : ℂ)) =
      (q : ℂ) * Complex.exp (x * t) / ∑ j ∈ Finset.range q, Complex.exp ((j : ℂ) * t) :=
  (hasSum_generalizedEulerPoly_generating hq x ht).tsum_eq

/-- Convergent real exponential generating series for `generalizedEulerPoly q n` on
$\lvert t \rvert < 2\pi / q$ ($q \ge 2$). -/
theorem hasSum_real_generalizedEulerPoly_generating {q : ℕ} (hq : 2 ≤ q) (x : ℝ) {t : ℝ}
    (ht : |t| < 2 * Real.pi / (q : ℝ)) :
    HasSum (fun n : ℕ ↦ Polynomial.aeval x (generalizedEulerPoly q n) * t ^ n / (n.factorial : ℝ))
      ((q : ℝ) * Real.exp (x * t) / ∑ j ∈ Finset.range q, Real.exp ((j : ℝ) * t)) := by
  have hC := hasSum_generalizedEulerPoly_generating hq (x : ℂ) (t := (t : ℂ))
    (by simpa [Complex.norm_real, Real.norm_eq_abs] using ht)
  have hval : Complex.reCLM
      ((q : ℂ) * Complex.exp ((x : ℂ) * (t : ℂ)) /
        ∑ j ∈ Finset.range q, Complex.exp ((j : ℂ) * (t : ℂ))) =
      (q : ℝ) * Real.exp (x * t) / ∑ j ∈ Finset.range q, Real.exp ((j : ℝ) * t) := by
    have hc :
        ((q : ℂ) * Complex.exp ((x : ℂ) * (t : ℂ)) /
          ∑ j ∈ Finset.range q, Complex.exp ((j : ℂ) * (t : ℂ))) =
          ((((q : ℝ) * Real.exp (x * t) /
            ∑ j ∈ Finset.range q, Real.exp ((j : ℝ) * t) : ℝ)) : ℂ) := by
      rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_exp,
        Complex.ofReal_mul]
      congr 2
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Complex.ofReal_exp, Complex.ofReal_mul, Complex.ofReal_natCast]
    rw [hc, Complex.reCLM_apply, Complex.ofReal_re]
  rw [← hval]
  refine (Complex.reCLM.hasSum hC).congr_fun fun n ↦ ?_
  have hpoly : Polynomial.aeval (x : ℂ) (generalizedEulerPoly q n) =
      (Polynomial.aeval x (generalizedEulerPoly q n) : ℂ) := by
    simpa using (Polynomial.map_aeval_eq_aeval_map (φ := RingHom.id ℚ)
      (ψ := Complex.ofRealHom) (Subsingleton.elim _ _) (generalizedEulerPoly q n) x).symm
  have hc : Polynomial.aeval (x : ℂ) (generalizedEulerPoly q n) * (t : ℂ) ^ n /
      (n.factorial : ℂ) =
      (((Polynomial.aeval x (generalizedEulerPoly q n) * t ^ n /
        (n.factorial : ℝ) : ℝ)) : ℂ) := by
    rw [hpoly]
    push_cast
    rfl
  rw [hc, Complex.reCLM_apply, Complex.ofReal_re]

/-- `tsum` evaluation of the real exponential generating series for `generalizedEulerPoly q n`
on $\lvert t \rvert < 2\pi / q$ ($q \ge 2$). -/
theorem tsum_real_generalizedEulerPoly_generating {q : ℕ} (hq : 2 ≤ q) (x : ℝ) {t : ℝ}
    (ht : |t| < 2 * Real.pi / (q : ℝ)) :
    (∑' n : ℕ, Polynomial.aeval x (generalizedEulerPoly q n) * t ^ n / (n.factorial : ℝ)) =
      (q : ℝ) * Real.exp (x * t) / ∑ j ∈ Finset.range q, Real.exp ((j : ℝ) * t) :=
  (hasSum_real_generalizedEulerPoly_generating hq x ht).tsum_eq

/-! ### Twisted Power Sums via Generalized Euler Polynomials -/

/-- Closed formula for root-of-unity twisted finite power sums $\sum_{h=1}^{k-1} z^h h^m$ in
terms of `generalizedEulerPoly q m`, for a primitive $q$-th root of unity $z$ ($q \ge 2$),
$k \ge 1$, and $m \in \mathbb{N}$. -/
theorem sum_Icc_pow_mul_pow_eq_generalizedEulerPoly {q : ℕ} (hq : 2 ≤ q) {z : ℂ}
    (hz : IsPrimitiveRoot z q) {k : ℕ} (hk : 1 ≤ k) (m : ℕ) :
    ∑ h ∈ Finset.Icc 1 (k - 1), z ^ h * (h : ℂ) ^ m =
      (1 / (q : ℂ)) * ∑ j ∈ Finset.Icc 1 (q - 1),
        (z * (z ^ j - 1) / (z - 1)) *
          (Polynomial.aeval (j : ℂ) (generalizedEulerPoly q m) -
            z ^ (k - 1) *
              Polynomial.aeval ((k + j - 1 : ℕ) : ℂ) (generalizedEulerPoly q m)) := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp
  | succ k hk ih =>
    have hqC : (q : ℂ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
    have hz_ne : z - 1 ≠ 0 := sub_ne_zero.mpr (hz.ne_one (by omega))
    have hsplit :
        ∑ h ∈ Finset.Icc 1 (k + 1 - 1), z ^ h * (h : ℂ) ^ m =
          (∑ h ∈ Finset.Icc 1 (k - 1), z ^ h * (h : ℂ) ^ m) + z ^ k * (k : ℂ) ^ m := by
      rw [Nat.add_sub_cancel]
      have hIcc : Finset.Icc 1 k = insert k (Finset.Icc 1 (k - 1)) := by
        ext h
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      rw [hIcc, Finset.sum_insert (by simp; omega), add_comm]
    rw [hsplit, ih]
    let E : ℕ → ℂ := fun n ↦ Polynomial.aeval (n : ℂ) (generalizedEulerPoly q m)
    have hS1 :
        ∑ j ∈ Finset.Icc 1 (q - 1), (z ^ j - 1) * E (k + j - 1) =
          ∑ i ∈ Finset.range q, (z ^ (i + 1) - 1) * E (k + i) := by
      have hrange : Finset.range q = insert (q - 1) (Finset.range (q - 1)) := by
        ext i
        simp only [Finset.mem_range, Finset.mem_insert]
        omega
      rw [hrange, Finset.sum_insert (by simp)]
      have hlast : (z ^ (q - 1 + 1) - 1) * E (k + (q - 1)) = 0 := by
        rw [show q - 1 + 1 = q by omega, hz.pow_eq_one, sub_self, zero_mul]
      rw [hlast, zero_add]
      refine Finset.sum_bij (fun j _ ↦ j - 1) (fun j hj ↦ ?_) (fun j₁ hj₁ j₂ hj₂ h ↦ ?_)
        (fun i hi ↦ ?_) (fun j hj ↦ ?_)
      · simp only [Finset.mem_Icc] at hj
        simp only [Finset.mem_range]
        omega
      · simp only [Finset.mem_Icc] at hj₁ hj₂
        omega
      · simp only [Finset.mem_range] at hi
        refine ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · simp only [Finset.mem_Icc] at hj
        rw [show j - 1 + 1 = j by omega, show k + j - 1 = k + (j - 1) by omega]
    have hS2 :
        ∑ j ∈ Finset.Icc 1 (q - 1), (z ^ (j + 1) - z) * E (k + j) =
          ∑ i ∈ Finset.range q, (z ^ (i + 1) - z) * E (k + i) := by
      have hrange : Finset.range q = insert 0 (Finset.Icc 1 (q - 1)) := by
        ext i
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
        omega
      rw [hrange, Finset.sum_insert (by simp)]
      simp
    have hdiff_sum :
        ∑ i ∈ Finset.range q, E (k + i) = (q : ℂ) * (k : ℂ) ^ m := by
      have h := sum_range_aeval_generalizedEulerPoly (R := ℂ) (by omega : 1 ≤ q) m (k : ℂ)
      refine Eq.trans ?_ h
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [E]
      rw [Nat.cast_add]
    have hzk : z ^ k = z * z ^ (k - 1) := by
      rw [← pow_succ', show k - 1 + 1 = k by omega]
    have hstep_sum :
        (1 / (q : ℂ)) * ∑ j ∈ Finset.Icc 1 (q - 1),
            (z * (z ^ j - 1) / (z - 1)) * (E j - z ^ (k + 1 - 1) * E (k + 1 + j - 1)) -
          (1 / (q : ℂ)) * ∑ j ∈ Finset.Icc 1 (q - 1),
            (z * (z ^ j - 1) / (z - 1)) * (E j - z ^ (k - 1) * E (k + j - 1)) =
          z ^ k * (k : ℂ) ^ m := by
      rw [← mul_sub, ← Finset.sum_sub_distrib]
      have hterm : ∀ j ∈ Finset.Icc 1 (q - 1),
          (z * (z ^ j - 1) / (z - 1)) * (E j - z ^ (k + 1 - 1) * E (k + 1 + j - 1)) -
            (z * (z ^ j - 1) / (z - 1)) * (E j - z ^ (k - 1) * E (k + j - 1)) =
            (z ^ k / (z - 1)) *
              ((z ^ j - 1) * E (k + j - 1) - (z ^ (j + 1) - z) * E (k + j)) := by
        intro j hj
        simp only [Finset.mem_Icc] at hj
        rw [Nat.add_sub_cancel, show k + 1 + j - 1 = k + j by omega, hzk, pow_succ']
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, hS1, hS2,
        ← Finset.sum_sub_distrib]
      have hcomb : ∀ i ∈ Finset.range q,
          (z ^ (i + 1) - 1) * E (k + i) - (z ^ (i + 1) - z) * E (k + i) =
            (z - 1) * E (k + i) := fun i _ ↦ by ring
      rw [Finset.sum_congr rfl hcomb, ← Finset.mul_sum, hdiff_sum]
      field_simp [hqC, hz_ne]
    linear_combination -hstep_sum

/-- Variant of `sum_Icc_pow_mul_pow_eq_generalizedEulerPoly` for $z^{-1}$ when $k = b q + 1$
($q \ge 2$, $b, m \in \mathbb{N}$). -/
theorem sum_Icc_inv_pow_mul_pow_eq_generalizedEulerPoly {q b k : ℕ} (hq : 2 ≤ q)
    {z : ℂ} (hz : IsPrimitiveRoot z q) (hk : k = b * q + 1) (m : ℕ) :
    ∑ h ∈ Finset.Icc 1 (k - 1), z⁻¹ ^ h * (h : ℂ) ^ m =
      (1 / (q : ℂ)) * ∑ j ∈ Finset.Icc 1 (q - 1),
        ((z ^ j - 1) / (z ^ j * (z - 1))) *
          (Polynomial.aeval (j : ℂ) (generalizedEulerPoly q m) -
            Polynomial.aeval ((k + j - 1 : ℕ) : ℂ) (generalizedEulerPoly q m)) := by
  have hk1 : 1 ≤ k := by omega
  rw [sum_Icc_pow_mul_pow_eq_generalizedEulerPoly hq hz.inv hk1 m]
  have hz0 : z ≠ 0 := hz.ne_zero (by omega)
  have hz_ne : z - 1 ≠ 0 := sub_ne_zero.mpr (hz.ne_one (by omega))
  have hzinv_ne : z⁻¹ - 1 ≠ 0 := sub_ne_zero.mpr (hz.inv.ne_one (by omega))
  have hpow : (z⁻¹) ^ (k - 1) = 1 := by
    have hk_sub : k - 1 = q * b := by rw [hk, mul_comm b q, Nat.add_sub_cancel]
    rw [hk_sub, pow_mul, hz.inv.pow_eq_one, one_pow]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hzj0 : z ^ j ≠ 0 := pow_ne_zero j hz0
  have hfactor : z⁻¹ * ((z⁻¹) ^ j - 1) / (z⁻¹ - 1) = (z ^ j - 1) / (z ^ j * (z - 1)) := by
    rw [inv_pow]
    have hinv : z⁻¹ - 1 = (1 - z) * z⁻¹ := by field_simp [hz0]
    have hinv_ne : (1 - z) * z⁻¹ ≠ 0 := hinv ▸ hzinv_ne
    rw [hinv, div_eq_div_iff hinv_ne (mul_ne_zero hzj0 hz_ne)]
    calc
      z⁻¹ * ((z ^ j)⁻¹ - 1) * (z ^ j * (z - 1))
          = (z⁻¹ * (z - 1)) * (1 - z ^ j) := by
            have hinvj : ((z ^ j)⁻¹ - 1) * z ^ j = 1 - z ^ j := by
              rw [sub_mul, inv_mul_cancel₀ hzj0, one_mul]
            linear_combination (z⁻¹ * (z - 1)) * hinvj
      _ = (z ^ j - 1) * ((1 - z) * z⁻¹) := by ring
  rw [hfactor, hpow, one_mul]

/-! ### Faulhaber-Bernoulli Power-Sum Identities -/

/-- Rational Faulhaber-Bernoulli identity for $k, m \ge 1$:
$\sum_{h=1}^{k-1} h^m = \frac{B_{m+1}(k) - B_{m+1}}{m + 1}$. -/
theorem sum_Icc_pow_eq_bernoulli_sub {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ∑ h ∈ Finset.Icc 1 (k - 1), (h : ℚ) ^ m =
      ((Polynomial.bernoulli (m + 1)).eval (k : ℚ) - bernoulli (m + 1)) / ((m : ℚ) + 1) := by
  have hrange : Finset.range k = insert 0 (Finset.Icc 1 (k - 1)) := by
    ext h
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hsum_eq : ∑ h ∈ Finset.Icc 1 (k - 1), (h : ℚ) ^ m = ∑ h ∈ Finset.range k, (h : ℚ) ^ m := by
    rw [hrange, Finset.sum_insert (by simp), Nat.cast_zero, zero_pow (by omega), zero_add]
  have hf := Polynomial.sum_range_pow_eq_bernoulli_sub k m
  have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
  rw [hsum_eq, eq_div_iff hm1]
  simpa [mul_comm] using hf

/-- Complex Faulhaber-Bernoulli identity for $k, m \ge 1$:
$\sum_{h=1}^{k-1} h^m = \frac{B_{m+1}(k) - B_{m+1}}{m + 1}$ in $\mathbb{C}$. -/
theorem sum_Icc_complex_pow_eq_bernoulli_sub {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m) :
    ∑ h ∈ Finset.Icc 1 (k - 1), (h : ℂ) ^ m =
      (Polynomial.aeval (k : ℂ) (Polynomial.bernoulli (m + 1)) -
        (bernoulli (m + 1) : ℂ)) / ((m : ℂ) + 1) := by
  have hq := congr_arg (algebraMap ℚ ℂ) (sum_Icc_pow_eq_bernoulli_sub hk hm)
  have heval : (algebraMap ℚ ℂ) ((Polynomial.bernoulli (m + 1)).eval (k : ℚ)) =
      Polynomial.aeval (k : ℂ) (Polynomial.bernoulli (m + 1)) := by
    have h := Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval (A := ℂ) (k : ℚ)
      (Polynomial.bernoulli (m + 1))
    simpa [eq_ratCast] using h.symm
  have hLHS : ((∑ h ∈ Finset.Icc 1 (k - 1), (h : ℚ) ^ m : ℚ) : ℂ) =
      ∑ h ∈ Finset.Icc 1 (k - 1), (h : ℂ) ^ m := by
    push_cast; rfl
  have hRHS :
      ((((Polynomial.bernoulli (m + 1)).eval (k : ℚ) - bernoulli (m + 1)) / ((m : ℚ) + 1) : ℚ) :
          ℂ) =
        (Polynomial.aeval (k : ℂ) (Polynomial.bernoulli (m + 1)) -
          (bernoulli (m + 1) : ℂ)) / ((m : ℂ) + 1) := by
    rw [Rat.cast_div, Rat.cast_sub, Rat.cast_add, Rat.cast_natCast, Rat.cast_one]
    congr 1
    simpa [eq_ratCast] using heval
  rw [← hLHS, ← hRHS]
  simpa [eq_ratCast] using hq

end Papers.arxiv_2601_02921
