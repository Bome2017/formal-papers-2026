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

public import PaperLib.NumberTheory.BernoulliPolynomial.EulerGenerating
public import Mathlib.NumberTheory.Bernoulli
public import Papers.arxiv_2608_12927.Operators

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.ZPow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Field
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Degenerate Bernoulli and Euler Numbers, Theorems 2.5–2.7, and Corollary 2.8

This module formalizes the degenerate Bernoulli numbers $\beta_{n,\lambda}$, the degenerate Euler
numbers $\mathcal{E}_{n,\lambda}$, and the identities of Theorems 2.5, 2.6, 2.7 and Corollary 2.8
from Taekyun Kim and Dae san Kim, *A study of degenerate Bernoulli and Euler numbers via operators*
(`arXiv:2608.12927`).

## Main declarations

- `dividedDegExpSubOne`, `degBernoulliSeries`, `degBernoulli`: formal exponential generating series
  $\frac{t}{e_\lambda(t) - 1}$ and degenerate Bernoulli numbers $\beta_{n,\lambda}$ (Eq. (10)),
  their ring-homomorphism functoriality, $\lambda = 0$ specialization to `bernoulli`, and classical
  limit `tendsto_degBernoulli_zero`.
- `degEulerSeries`, `degEuler`: formal exponential generating series $\frac{2}{e_\lambda(t) + 1}$
  and degenerate Euler numbers $\mathcal{E}_{n,\lambda}$ (Eq. (11)), their functoriality,
  $\lambda = 0$ specialization to `(Polynomial.euler n).eval 0`, and classical limit
  `tendsto_degEuler_zero`.
- `iterate_derivative_inv_one_add_degExp`, `iteratedDeriv_inv_one_add_degenerateExp`,
  `iteratedDeriv_inv_one_add_degenerateExp_zero`, `theorem_2_5`: Eqs. (23)–(25)
  (both formal and real-analytic) and Theorem 2.5 expressing $\mathcal{E}_{n,\lambda}$ via
  `degStirlingSecond`.
- `theorem_2_6_powerSeries`, `theorem_2_6_real`: Eq. (26) and Theorem 2.6 on iterated
  derivatives of $z f(z)$.
- `rescale_two_degBernoulliSeries_half`, `degBernoulliSeries_partial_fraction`,
  `iterate_derivative_degBernoulliSeries_partial_fraction`, `theorem_2_7`: Eqs. (27)–(31)
  and Theorem 2.7 relating $2^n \beta_{n,\lambda/2} - \beta_{n,\lambda}$
  and $\mathcal{E}_{n-1,\lambda}$.
- `corollary_2_8`, `corollary_2_8_rat`, `corollary_2_8_tendsto`: Corollary 2.8 expressing $B_n$ in
  terms of $E_{n-1}$ and classical Stirling numbers of the second kind.

## Source correspondence

- Section 1 (`arXiv:2608.12927`):
  - Eq. (10): `dividedDegExpSubOne`, `degBernoulliSeries`, `degBernoulli`,
    `degBernoulliSeries_mul_degExp_sub_one`, `degBernoulli_zero_param`, `tendsto_degBernoulli_zero`.
  - Eq. (11): `degEulerSeries`, `degEuler`, `degExp_add_one_mul_degEulerSeries`,
    `degEuler_zero_param`, `tendsto_degEuler_zero`.
- Section 2 (`arXiv:2608.12927`):
  - Eqs. (23), (24), (25) & Theorem 2.5:
    `iterate_derivative_inv_one_add_degExp`, `iteratedDeriv_inv_one_add_degenerateExp`,
    `iteratedDeriv_inv_one_add_degenerateExp_zero_eq_sum`,
    `iteratedDeriv_inv_one_add_degenerateExp_zero`, `theorem_2_5`.
  - Eq. (26) & Theorem 2.6: `theorem_2_6_powerSeries`, `theorem_2_6_real`.
  - Eqs. (27)–(31) & Theorem 2.7: `rescale_two_degBernoulliSeries_half`,
    `constantCoeff_iterate_derivative_rescale_two_degBernoulliSeries_half`,
    `degBernoulliSeries_partial_fraction`,
    `iterate_derivative_degBernoulliSeries_partial_fraction`, `theorem_2_7`.
  - Corollary 2.8: `corollary_2_8`, `corollary_2_8_rat`, `corollary_2_8_tendsto`.
-/

public section

namespace Papers.arxiv_2608_12927

open Finset PowerSeries
open scoped Topology PowerSeries

/-! ### Degenerate Bernoulli numbers (Eq. (10)) -/

section DegBernoulli

/-- Divided difference series $\frac{e_\lambda(X) - 1}{X} = \sum_{n=0}^{\infty} [X^{n+1}]
e_\lambda(X) \, X^n$ over a commutative $\mathbb{Q}$-algebra `R`. -/
noncomputable def dividedDegExpSubOne (R : Type*) [CommRing R] [Algebra ℚ R] (lam : R) : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) (PowerSeries.degExp lam 1)

/-- Unfolding identity for `dividedDegExpSubOne`. -/
theorem dividedDegExpSubOne_def (R : Type*) [CommRing R] [Algebra ℚ R] (lam : R) :
    dividedDegExpSubOne R lam =
      PowerSeries.mk fun n ↦ PowerSeries.coeff (n + 1) (PowerSeries.degExp lam 1) := by
  rfl

@[simp]
theorem coeff_dividedDegExpSubOne {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) (n : ℕ) :
    PowerSeries.coeff n (dividedDegExpSubOne R lam) =
      PowerSeries.coeff (n + 1) (PowerSeries.degExp lam 1) := by
  rw [dividedDegExpSubOne_def, PowerSeries.coeff_mk]

@[simp]
theorem constantCoeff_dividedDegExpSubOne {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) :
    PowerSeries.constantCoeff (dividedDegExpSubOne R lam) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_dividedDegExpSubOne,
    PowerSeries.coeff_degExp]
  simp

/-- Factorization $X \cdot \frac{e_\lambda(X) - 1}{X} = e_\lambda(X) - 1$ in `R⟦X⟧`. -/
theorem X_mul_dividedDegExpSubOne {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) :
    (PowerSeries.X : R⟦X⟧) * dividedDegExpSubOne R lam = PowerSeries.degExp lam 1 - 1 := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_dividedDegExpSubOne, map_sub, PowerSeries.coeff_one,
      ite_eq_right_iff.mpr (fun h ↦ absurd h (Nat.succ_ne_zero n)), sub_zero]

/-- Exponential generating power series $\frac{X}{e_\lambda(X) - 1} =
\sum_{n=0}^{\infty} \beta_{n,\lambda} \frac{X^n}{n!}$ of the degenerate Bernoulli numbers. -/
noncomputable def degBernoulliSeries (R : Type*) [CommRing R] [Algebra ℚ R] (lam : R) : R⟦X⟧ :=
  PowerSeries.invOfUnit (dividedDegExpSubOne R lam) 1

/-- Unfolding identity for `degBernoulliSeries`. -/
theorem degBernoulliSeries_def (R : Type*) [CommRing R] [Algebra ℚ R] (lam : R) :
    degBernoulliSeries R lam = PowerSeries.invOfUnit (dividedDegExpSubOne R lam) 1 := by
  rfl

@[simp]
theorem constantCoeff_degBernoulliSeries {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) :
    PowerSeries.constantCoeff (degBernoulliSeries R lam) = 1 := by
  rw [degBernoulliSeries_def, PowerSeries.constantCoeff_invOfUnit, inv_one, Units.val_one]

/-- Right-inverse relation `degBernoulliSeries R lam * dividedDegExpSubOne R lam = 1`. -/
theorem degBernoulliSeries_mul_dividedDegExpSubOne {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) : degBernoulliSeries R lam * dividedDegExpSubOne R lam = 1 :=
  PowerSeries.invOfUnit_mul (dividedDegExpSubOne R lam) 1 (by simp)

/-- Left-inverse relation `dividedDegExpSubOne R lam * degBernoulliSeries R lam = 1`. -/
theorem dividedDegExpSubOne_mul_degBernoulliSeries {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) : dividedDegExpSubOne R lam * degBernoulliSeries R lam = 1 :=
  PowerSeries.mul_invOfUnit (dividedDegExpSubOne R lam) 1 (by simp)

/-- The degenerate Bernoulli numbers $\beta_{n,\lambda}$, defined by
$\frac{t}{e_\lambda(t) - 1} = \sum_{n=0}^{\infty} \beta_{n,\lambda} \frac{t^n}{n!}$. -/
noncomputable def degBernoulli {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) (n : ℕ) : R :=
  (n.factorial : R) * PowerSeries.coeff n (degBernoulliSeries R lam)

/-- Unfolding identity for `degBernoulli`. -/
theorem degBernoulli_def {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) (n : ℕ) :
    degBernoulli lam n = (n.factorial : R) * PowerSeries.coeff n (degBernoulliSeries R lam) := by
  rfl

@[simp]
theorem degBernoulli_zero {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) :
    degBernoulli lam 0 = 1 := by
  rw [degBernoulli_def, Nat.factorial_zero, Nat.cast_one, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_degBernoulliSeries]

/-- Defining generating-function relation:
$\left(\sum_{n=0}^\infty \beta_{n,\lambda} \frac{X^n}{n!}\right) (e_\lambda(X) - 1) = X$. -/
theorem degBernoulliSeries_mul_degExp_sub_one {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) :
    degBernoulliSeries R lam * (PowerSeries.degExp lam 1 - 1) = PowerSeries.X := by
  calc
    degBernoulliSeries R lam * (PowerSeries.degExp lam 1 - 1)
      = degBernoulliSeries R lam * (dividedDegExpSubOne R lam * PowerSeries.X) := by
        rw [← X_mul_dividedDegExpSubOne, mul_comm PowerSeries.X]
    _ = (degBernoulliSeries R lam * dividedDegExpSubOne R lam) * PowerSeries.X := by ring
    _ = PowerSeries.X := by rw [degBernoulliSeries_mul_dividedDegExpSubOne, one_mul]

private lemma inv_factorial_smul_factorial_mul {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ)
    (x : R) : (n.factorial : ℚ)⁻¹ • ((n.factorial : R) * x) = x := by
  rw [Algebra.smul_def, ← mul_assoc]
  have hcast : (n.factorial : R) = algebraMap ℚ R (n.factorial : ℚ) := by simp
  have hne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hcast, ← map_mul, inv_mul_cancel₀ hne, map_one, one_mul]

/-- Coefficient formula $[X^n]\,\mathrm{degBernoulliSeries}\,R\,\lambda =
(n!)^{-1} \beta_{n,\lambda}$. -/
theorem coeff_degBernoulliSeries {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) (n : ℕ) :
    PowerSeries.coeff n (degBernoulliSeries R lam) = (n.factorial : ℚ)⁻¹ • degBernoulli lam n := by
  rw [degBernoulli_def, inv_factorial_smul_factorial_mul]

private lemma eq_of_mul_X_eq {R : Type*} [CommSemiring R] {P Q : R⟦X⟧}
    (h : P * PowerSeries.X = Q * PowerSeries.X) : P = Q := by
  ext n
  have hn := congr_arg (PowerSeries.coeff (n + 1)) h
  rwa [mul_comm P PowerSeries.X, mul_comm Q PowerSeries.X, PowerSeries.coeff_succ_X_mul,
    PowerSeries.coeff_succ_X_mul] at hn

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `degBernoulliSeries`. -/
theorem map_degBernoulliSeries {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam : R) :
    PowerSeries.map f (degBernoulliSeries R lam) = degBernoulliSeries S (f lam) := by
  have hdiv : PowerSeries.map f (dividedDegExpSubOne R lam) = dividedDegExpSubOne S (f lam) := by
    ext n
    rw [PowerSeries.coeff_map, coeff_dividedDegExpSubOne, coeff_dividedDegExpSubOne,
      ← PowerSeries.coeff_map, PowerSeries.map_degExp, map_one]
  have hmul : PowerSeries.map f (degBernoulliSeries R lam) * dividedDegExpSubOne S (f lam) = 1 := by
    have h1 := congr_arg (PowerSeries.map f) (degBernoulliSeries_mul_dividedDegExpSubOne lam)
    rwa [map_mul, map_one, hdiv] at h1
  calc
    PowerSeries.map f (degBernoulliSeries R lam)
      = PowerSeries.map f (degBernoulliSeries R lam) *
          (dividedDegExpSubOne S (f lam) * degBernoulliSeries S (f lam)) := by
        rw [dividedDegExpSubOne_mul_degBernoulliSeries, mul_one]
    _ = (PowerSeries.map f (degBernoulliSeries R lam) * dividedDegExpSubOne S (f lam)) *
          degBernoulliSeries S (f lam) := by ring
    _ = degBernoulliSeries S (f lam) := by rw [hmul, one_mul]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `degBernoulli`. -/
theorem map_degBernoulli {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam : R) (n : ℕ) :
    f (degBernoulli lam n) = degBernoulli (f lam) n := by
  rw [degBernoulli_def, degBernoulli_def, map_mul, map_natCast, ← PowerSeries.coeff_map,
    map_degBernoulliSeries]

/-- Classical specialization `degBernoulliSeries R 0 = bernoulliPowerSeries R`. -/
theorem degBernoulliSeries_zero_param (R : Type*) [CommRing R] [Algebra ℚ R] :
    degBernoulliSeries R 0 = bernoulliPowerSeries R := by
  have hexp : PowerSeries.degExp (0 : R) 1 = PowerSeries.exp R := by
    rw [PowerSeries.degExp_zero_left, PowerSeries.rescale_one, RingHom.id_apply]
  have hber : (bernoulliPowerSeries R * dividedDegExpSubOne R 0) * PowerSeries.X =
      1 * PowerSeries.X := by
    calc
      (bernoulliPowerSeries R * dividedDegExpSubOne R 0) * PowerSeries.X
        = bernoulliPowerSeries R * (PowerSeries.X * dividedDegExpSubOne R 0) := by ring
      _ = bernoulliPowerSeries R * (PowerSeries.exp R - 1) := by
          rw [X_mul_dividedDegExpSubOne, hexp]
      _ = 1 * PowerSeries.X := by rw [bernoulliPowerSeries_mul_exp_sub_one, one_mul]
  have hunit : bernoulliPowerSeries R * dividedDegExpSubOne R 0 = 1 := eq_of_mul_X_eq hber
  calc
    degBernoulliSeries R 0
      = (bernoulliPowerSeries R * dividedDegExpSubOne R 0) * degBernoulliSeries R 0 := by
        rw [hunit, one_mul]
    _ = bernoulliPowerSeries R * (dividedDegExpSubOne R 0 * degBernoulliSeries R 0) := by ring
    _ = bernoulliPowerSeries R := by rw [dividedDegExpSubOne_mul_degBernoulliSeries, mul_one]

/-- Classical specialization $\beta_{n,0} = B_n$ in any commutative $\mathbb{Q}$-algebra `R`. -/
@[simp]
theorem degBernoulli_zero_param {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    degBernoulli (0 : R) n = algebraMap ℚ R (_root_.bernoulli n) := by
  have hrat : degBernoulli (0 : ℚ) n = _root_.bernoulli n := by
    rw [degBernoulli_def, degBernoulliSeries_zero_param, bernoulliPowerSeries,
      PowerSeries.coeff_mk, eq_ratCast]
    have hne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    simpa using mul_div_cancel₀ (_root_.bernoulli n) hne
  have hmap := map_degBernoulli (algebraMap ℚ R) (0 : ℚ) n
  rw [map_zero, hrat] at hmap
  exact hmap.symm

/-- Continuity of $\lambda \mapsto \beta_{n,\lambda}$ on $\mathbb{R}$. -/
theorem continuous_degBernoulli (n : ℕ) : Continuous (fun lam : ℝ ↦ degBernoulli lam n) := by
  let P : Polynomial ℚ := degBernoulli (Polynomial.X : Polynomial ℚ) n
  have heq : (fun lam : ℝ ↦ degBernoulli lam n) =
      fun lam : ℝ ↦ Polynomial.eval lam (P.map (algebraMap ℚ ℝ)) := by
    ext lam
    have hm := map_degBernoulli (Polynomial.aeval lam).toRingHom (Polynomial.X : Polynomial ℚ) n
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X] at hm
    rw [← hm, Polynomial.eval_map_algebraMap]
  rw [heq]
  exact (P.map (algebraMap ℚ ℝ)).continuous

/-- Classical limit $\lim_{\lambda \to 0} \beta_{n,\lambda} = B_n$ on $\mathbb{R}$. -/
theorem tendsto_degBernoulli_zero (n : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degBernoulli lam n) (𝓝 0) (𝓝 (_root_.bernoulli n : ℝ)) := by
  have h := (continuous_degBernoulli n).tendsto 0
  rwa [degBernoulli_zero_param, eq_ratCast] at h

end DegBernoulli

/-! ### Degenerate Euler numbers (Eq. (11)) -/

section DegEuler

/-- Exponential generating power series $\frac{2}{e_\lambda(X) + 1} =
\sum_{n=0}^{\infty} \mathcal{E}_{n,\lambda} \frac{X^n}{n!}$ of the degenerate Euler numbers. -/
noncomputable def degEulerSeries (R : Type*) [CommRing R] [Algebra ℚ R] (lam : R) : R⟦X⟧ :=
  (2 : R) • PowerSeries.invOfUnit (PowerSeries.degExp lam 1 + 1) (twoUnit R)

/-- Unfolding identity for `degEulerSeries`. -/
theorem degEulerSeries_def (R : Type*) [CommRing R] [Algebra ℚ R] (lam : R) :
    degEulerSeries R lam =
      (2 : R) • PowerSeries.invOfUnit (PowerSeries.degExp lam 1 + 1) (twoUnit R) := by
  rfl

private lemma constantCoeff_degExp_add_one {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) :
    PowerSeries.constantCoeff (PowerSeries.degExp lam 1 + 1) = (twoUnit R : R) := by
  simp only [map_add, PowerSeries.constantCoeff_degExp, map_one, twoUnit_val]
  ring

@[simp]
theorem constantCoeff_degEulerSeries {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) :
    PowerSeries.constantCoeff (degEulerSeries R lam) = 1 := by
  rw [degEulerSeries_def, ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_smul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.constantCoeff_invOfUnit,
    twoUnit_inv_val, smul_eq_mul]
  have h2 : (2 : R) = algebraMap ℚ R (2 : ℚ) := by rw [map_ofNat]
  rw [h2, ← map_mul]
  norm_num

/-- The degenerate Euler numbers $\mathcal{E}_{n,\lambda}$, defined by
$\frac{2}{e_\lambda(t) + 1} = \sum_{n=0}^{\infty} \mathcal{E}_{n,\lambda} \frac{t^n}{n!}$. -/
noncomputable def degEuler {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) (n : ℕ) : R :=
  (n.factorial : R) * PowerSeries.coeff n (degEulerSeries R lam)

/-- Unfolding identity for `degEuler`. -/
theorem degEuler_def {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) (n : ℕ) :
    degEuler lam n = (n.factorial : R) * PowerSeries.coeff n (degEulerSeries R lam) := by
  rfl

@[simp]
theorem degEuler_zero {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) :
    degEuler lam 0 = 1 := by
  rw [degEuler_def, Nat.factorial_zero, Nat.cast_one, one_mul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, constantCoeff_degEulerSeries]

/-- Defining generating-function relation:
$(e_\lambda(X) + 1) \cdot \mathrm{degEulerSeries}\,R\,\lambda = 2$. -/
theorem degExp_add_one_mul_degEulerSeries {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) :
    (PowerSeries.degExp lam 1 + 1) * degEulerSeries R lam = 2 := by
  rw [degEulerSeries_def, Algebra.mul_smul_comm,
    PowerSeries.mul_invOfUnit _ (twoUnit R) (constantCoeff_degExp_add_one lam), two_smul,
    one_add_one_eq_two]

/-- Coefficient formula $[X^n]\,\mathrm{degEulerSeries}\,R\,\lambda =
(n!)^{-1} \mathcal{E}_{n,\lambda}$. -/
theorem coeff_degEulerSeries {R : Type*} [CommRing R] [Algebra ℚ R] (lam : R) (n : ℕ) :
    PowerSeries.coeff n (degEulerSeries R lam) = (n.factorial : ℚ)⁻¹ • degEuler lam n := by
  rw [degEuler_def, inv_factorial_smul_factorial_mul]

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `degEulerSeries`. -/
theorem map_degEulerSeries {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam : R) :
    PowerSeries.map f (degEulerSeries R lam) = degEulerSeries S (f lam) := by
  let Q : S⟦X⟧ := PowerSeries.invOfUnit (PowerSeries.degExp (f lam) 1 + 1) (twoUnit S)
  have hQ : Q * (PowerSeries.degExp (f lam) 1 + 1) = 1 :=
    PowerSeries.invOfUnit_mul _ (twoUnit S) (constantCoeff_degExp_add_one (f lam))
  have hmap :
      (PowerSeries.degExp (f lam) 1 + 1) * PowerSeries.map f (degEulerSeries R lam) = 2 := by
    have h1 := congr_arg (PowerSeries.map f) (degExp_add_one_mul_degEulerSeries lam)
    simpa only [map_mul, map_add, PowerSeries.map_degExp, map_one, map_ofNat] using h1
  calc
    PowerSeries.map f (degEulerSeries R lam)
      = (Q * (PowerSeries.degExp (f lam) 1 + 1)) * PowerSeries.map f (degEulerSeries R lam) := by
        rw [hQ, one_mul]
    _ = Q * ((PowerSeries.degExp (f lam) 1 + 1) * PowerSeries.map f (degEulerSeries R lam)) := by
        ring
    _ = Q * 2 := by rw [hmap]
    _ = degEulerSeries S (f lam) := by
        rw [degEulerSeries_def, two_smul]
        ring

/-- Ring homomorphisms between commutative $\mathbb{Q}$-algebras preserve `degEuler`. -/
theorem map_degEuler {R S : Type*} [CommRing R] [Algebra ℚ R] [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (lam : R) (n : ℕ) :
    f (degEuler lam n) = degEuler (f lam) n := by
  rw [degEuler_def, degEuler_def, map_mul, map_natCast, ← PowerSeries.coeff_map,
    map_degEulerSeries]

/-- Classical specialization `degEulerSeries R 0 = PowerSeries.eulerPoly (0 : R)`. -/
theorem degEulerSeries_zero_param (R : Type*) [CommRing R] [Algebra ℚ R] :
    degEulerSeries R 0 = PowerSeries.eulerPoly (0 : R) := by
  let Q : R⟦X⟧ := PowerSeries.invOfUnit (PowerSeries.degExp (0 : R) 1 + 1) (twoUnit R)
  have hexp : PowerSeries.degExp (0 : R) 1 = PowerSeries.exp R := by
    rw [PowerSeries.degExp_zero_left, PowerSeries.rescale_one, RingHom.id_apply]
  have hQ : Q * (PowerSeries.exp R + 1) = 1 := by
    rw [← hexp]
    exact PowerSeries.invOfUnit_mul _ (twoUnit R) (constantCoeff_degExp_add_one (0 : R))
  calc
    degEulerSeries R 0 = (Q * (PowerSeries.exp R + 1)) * degEulerSeries R 0 := by
      rw [hQ, one_mul]
    _ = Q * ((PowerSeries.degExp (0 : R) 1 + 1) * degEulerSeries R 0) := by
      rw [hexp]; ring
    _ = Q * ((PowerSeries.exp R + 1) * PowerSeries.eulerPoly (0 : R)) := by
      rw [degExp_add_one_mul_degEulerSeries, PowerSeries.exp_add_one_mul_eulerPoly_zero]
    _ = (Q * (PowerSeries.exp R + 1)) * PowerSeries.eulerPoly (0 : R) := by ring
    _ = PowerSeries.eulerPoly (0 : R) := by rw [hQ, one_mul]

/-- Classical specialization $\mathcal{E}_{n,0} = E_n(0)$ in any commutative
$\mathbb{Q}$-algebra `R`. -/
@[simp]
theorem degEuler_zero_param {R : Type*} [CommRing R] [Algebra ℚ R] (n : ℕ) :
    degEuler (0 : R) n = algebraMap ℚ R ((Polynomial.euler n).eval 0) := by
  rw [degEuler_def, degEulerSeries_zero_param, PowerSeries.coeff_eulerPoly]
  have haeval : Polynomial.aeval (0 : R) (Polynomial.euler n) =
      algebraMap ℚ R ((Polynomial.euler n).eval 0) := by
    rw [← map_zero (algebraMap ℚ R), Polynomial.aeval_algebraMap_apply_eq_algebraMap_eval]
  rw [haeval, Algebra.smul_def]
  have hcast : (n.factorial : R) = algebraMap ℚ R (n.factorial : ℚ) := by simp
  have hne : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  rw [hcast, ← map_mul, ← map_mul]
  congr 1
  rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- Continuity of $\lambda \mapsto \mathcal{E}_{n,\lambda}$ on $\mathbb{R}$. -/
theorem continuous_degEuler (n : ℕ) : Continuous (fun lam : ℝ ↦ degEuler lam n) := by
  let P : Polynomial ℚ := degEuler (Polynomial.X : Polynomial ℚ) n
  have heq : (fun lam : ℝ ↦ degEuler lam n) =
      fun lam : ℝ ↦ Polynomial.eval lam (P.map (algebraMap ℚ ℝ)) := by
    ext lam
    have hm := map_degEuler (Polynomial.aeval lam).toRingHom (Polynomial.X : Polynomial ℚ) n
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, Polynomial.aeval_X] at hm
    rw [← hm, Polynomial.eval_map_algebraMap]
  rw [heq]
  exact (P.map (algebraMap ℚ ℝ)).continuous

/-- Classical limit $\lim_{\lambda \to 0} \mathcal{E}_{n,\lambda} = E_n$ on $\mathbb{R}$. -/
theorem tendsto_degEuler_zero (n : ℕ) :
    Filter.Tendsto (fun lam : ℝ ↦ degEuler lam n) (𝓝 0)
      (𝓝 (((Polynomial.euler n).eval 0 : ℚ) : ℝ)) := by
  have h := (continuous_degEuler n).tendsto 0
  rwa [degEuler_zero_param, eq_ratCast] at h

end DegEuler

/-! ### Eqs. (23)–(25) and Theorem 2.5 -/

section Theorem25

private lemma derivative_inv_one_add_degExp_pow {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) (m : ℕ) :
    PowerSeries.derivative
        (PowerSeries.invOfUnit (PowerSeries.degExp lam 1 + 1) (twoUnit R) ^ m) =
      -((m : R) • (PowerSeries.degExp lam (1 - lam) *
        PowerSeries.invOfUnit (PowerSeries.degExp lam 1 + 1) (twoUnit R) ^ (m + 1))) := by
  let Q : R⟦X⟧ := PowerSeries.invOfUnit (PowerSeries.degExp lam 1 + 1) (twoUnit R)
  change PowerSeries.derivative (Q ^ m) =
    -((m : R) • (PowerSeries.degExp lam (1 - lam) * Q ^ (m + 1)))
  have hQ1 : PowerSeries.derivative Q = -(PowerSeries.degExp lam (1 - lam) * Q ^ 2) := by
    have hmul : (PowerSeries.degExp lam 1 + 1) * Q = 1 :=
      PowerSeries.mul_invOfUnit _ (twoUnit R) (constantCoeff_degExp_add_one lam)
    have hinv : Q * (PowerSeries.degExp lam 1 + 1) = 1 :=
      PowerSeries.invOfUnit_mul _ (twoUnit R) (constantCoeff_degExp_add_one lam)
    have hd := congr_arg (PowerSeries.derivative (R := R)) hmul
    rw [Derivation.leibniz, map_add, derivative_degExp_one,
      Derivation.map_one_eq_zero (PowerSeries.derivative (R := R)), add_zero, smul_eq_mul,
      smul_eq_mul] at hd
    calc
      PowerSeries.derivative Q
        = (Q * (PowerSeries.degExp lam 1 + 1)) * PowerSeries.derivative Q := by
          rw [hinv, one_mul]
      _ = Q * ((PowerSeries.degExp lam 1 + 1) * PowerSeries.derivative Q +
            Q * PowerSeries.degExp lam (1 - lam)) -
            PowerSeries.degExp lam (1 - lam) * Q ^ 2 := by ring
      _ = -(PowerSeries.degExp lam (1 - lam) * Q ^ 2) := by rw [hd, mul_zero, zero_sub]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, Derivation.leibniz, smul_eq_mul, smul_eq_mul, ih, hQ1]
    push_cast
    simp only [smul_eq_C_mul, map_add, map_one]
    ring

/-- Formal power series iterated-derivative formula over any commutative $\mathbb{Q}$-algebra `R`:
$$\left(\frac{d}{dX}\right)^n \frac{1}{1 + e_\lambda(X)} =
\sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda (-1)^k k! \,
e_\lambda^{k - n\lambda}(X) \,(1 + e_\lambda(X))^{-k-1}.$$ -/
theorem iterate_derivative_inv_one_add_degExp {R : Type*} [CommRing R] [Algebra ℚ R]
    (lam : R) (n : ℕ) :
    (PowerSeries.derivative^[n])
        (PowerSeries.invOfUnit (PowerSeries.degExp lam 1 + 1) (twoUnit R)) =
      ∑ k ∈ Finset.range (n + 1),
        (degStirlingSecond lam n k * (-1 : R) ^ k * (k.factorial : R)) •
          (PowerSeries.degExp lam ((k : R) - (n : R) * lam) *
            PowerSeries.invOfUnit (PowerSeries.degExp lam 1 + 1) (twoUnit R) ^ (k + 1)) := by
  let Q : R⟦X⟧ := PowerSeries.invOfUnit (PowerSeries.degExp lam 1 + 1) (twoUnit R)
  change (PowerSeries.derivative^[n]) Q =
    ∑ k ∈ Finset.range (n + 1),
      (degStirlingSecond lam n k * (-1 : R) ^ k * (k.factorial : R)) •
        (PowerSeries.degExp lam ((k : R) - (n : R) * lam) * Q ^ (k + 1))
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, map_sum]
    have hstep : ∀ k ∈ Finset.range (n + 1),
        PowerSeries.derivative
          ((degStirlingSecond lam n k * (-1 : R) ^ k * (k.factorial : R)) •
            (PowerSeries.degExp lam ((k : R) - (n : R) * lam) * Q ^ (k + 1))) =
        (degStirlingSecond lam n k * ((k : R) - (n : R) * lam) * (-1 : R) ^ k *
            (k.factorial : R)) •
          (PowerSeries.degExp lam ((k : R) - ((n + 1 : ℕ) : R) * lam) * Q ^ (k + 1)) +
        (degStirlingSecond lam n k * (-1 : R) ^ (k + 1) * ((k + 1).factorial : R)) •
          (PowerSeries.degExp lam (((k + 1 : ℕ) : R) - ((n + 1 : ℕ) : R) * lam) *
            Q ^ (k + 2)) := by
      intro k hk
      have hQp : PowerSeries.derivative (Q ^ (k + 1)) =
          -(((k + 1 : ℕ) : R) • (PowerSeries.degExp lam (1 - lam) * Q ^ (k + 2))) :=
        derivative_inv_one_add_degExp_pow lam (k + 1)
      rw [PowerSeries.derivative.map_smul, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
        derivative_degExp, hQp]
      have hexp1 : (k : R) - (n : R) * lam - lam = (k : R) - ((n + 1 : ℕ) : R) * lam := by
        push_cast
        ring
      have hexp2 : PowerSeries.degExp lam ((k : R) - (n : R) * lam) *
          PowerSeries.degExp lam (1 - lam) =
          PowerSeries.degExp lam (((k + 1 : ℕ) : R) - ((n + 1 : ℕ) : R) * lam) := by
        rw [← PowerSeries.degExp_add]
        congr 1
        push_cast
        ring
      have hfac : ((k + 1).factorial : R) = ((k + 1 : ℕ) : R) * (k.factorial : R) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      rw [hexp1, hfac, pow_succ (-1 : R) k]
      calc
        (degStirlingSecond lam n k * (-1 : R) ^ k * (k.factorial : R)) •
            (PowerSeries.degExp lam ((k : R) - (n : R) * lam) *
                (-(((k + 1 : ℕ) : R) • (PowerSeries.degExp lam (1 - lam) * Q ^ (k + 2)))) +
              Q ^ (k + 1) * (((k : R) - (n : R) * lam) •
                PowerSeries.degExp lam ((k : R) - ((n + 1 : ℕ) : R) * lam)))
          = (degStirlingSecond lam n k * (-1 : R) ^ k * (k.factorial : R)) •
              (((k : R) - (n : R) * lam) •
                  (PowerSeries.degExp lam ((k : R) - ((n + 1 : ℕ) : R) * lam) * Q ^ (k + 1)) -
                ((k + 1 : ℕ) : R) •
                  ((PowerSeries.degExp lam ((k : R) - (n : R) * lam) *
                      PowerSeries.degExp lam (1 - lam)) * Q ^ (k + 2))) := by
            simp only [smul_eq_C_mul]
            ring
        _ = (degStirlingSecond lam n k * (-1 : R) ^ k * (k.factorial : R)) •
              (((k : R) - (n : R) * lam) •
                  (PowerSeries.degExp lam ((k : R) - ((n + 1 : ℕ) : R) * lam) * Q ^ (k + 1)) -
                ((k + 1 : ℕ) : R) •
                  (PowerSeries.degExp lam (((k + 1 : ℕ) : R) - ((n + 1 : ℕ) : R) * lam) *
                    Q ^ (k + 2))) := by
            rw [hexp2]
        _ = _ := by
            simp only [smul_eq_C_mul, map_mul, map_neg, map_one]
            ring
    rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib]
    have hsum1 :
        ∑ k ∈ Finset.range (n + 1),
            (degStirlingSecond lam n k * ((k : R) - (n : R) * lam) * (-1 : R) ^ k *
                (k.factorial : R)) •
              (PowerSeries.degExp lam ((k : R) - ((n + 1 : ℕ) : R) * lam) * Q ^ (k + 1)) =
          ∑ k ∈ Finset.range (n + 2),
            (degStirlingSecond lam n k * ((k : R) - (n : R) * lam) * (-1 : R) ^ k *
                (k.factorial : R)) •
              (PowerSeries.degExp lam ((k : R) - ((n + 1 : ℕ) : R) * lam) * Q ^ (k + 1)) := by
      symm
      rw [Finset.sum_range_succ, degStirlingSecond_eq_zero_of_lt lam (Nat.lt_succ_self n)]
      simp
    have hsum2 :
        ∑ k ∈ Finset.range (n + 1),
            (degStirlingSecond lam n k * (-1 : R) ^ (k + 1) * ((k + 1).factorial : R)) •
              (PowerSeries.degExp lam (((k + 1 : ℕ) : R) - ((n + 1 : ℕ) : R) * lam) *
                Q ^ (k + 2)) =
          ∑ k ∈ Finset.range (n + 2),
            ((if k = 0 then 0 else degStirlingSecond lam n (k - 1)) * (-1 : R) ^ k *
                (k.factorial : R)) •
              (PowerSeries.degExp lam ((k : R) - ((n + 1 : ℕ) : R) * lam) * Q ^ (k + 1)) := by
      symm
      rw [Finset.sum_range_succ']
      simp
    rw [hsum1, hsum2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [← add_smul]
    congr 1
    cases k with
    | zero => cases n <;> simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      rw [degStirlingSecond_succ_succ]
      push_cast
      ring

private lemma iteratedDeriv_inv_one_add (k : ℕ) {u : ℝ} (hu : 1 + u ≠ 0) :
    iteratedDeriv k (fun v : ℝ ↦ (1 + v)⁻¹) u =
      (-1 : ℝ) ^ k * (k.factorial : ℝ) * (1 + u) ^ (-(k + 1 : ℤ)) := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hev : ∀ᶠ v in 𝓝 u, 1 + v ≠ 0 := by
      have hc : Continuous (fun v : ℝ ↦ 1 + v) := continuous_const.add continuous_id
      exact (hc.tendsto u).eventually (compl_singleton_mem_nhds hu)
    have hloc : iteratedDeriv k (fun v : ℝ ↦ (1 + v)⁻¹) =ᶠ[𝓝 u]
        fun v ↦ (-1 : ℝ) ^ k * (k.factorial : ℝ) * (1 + v) ^ (-(k + 1 : ℤ)) := by
      filter_upwards [hev] with v hv
      exact ih hv
    have hlin : HasDerivAt (fun v : ℝ ↦ 1 + v) 1 u := by
      simpa using (hasDerivAt_id' u).const_add 1
    have hzpow : HasDerivAt (fun v : ℝ ↦ (1 + v) ^ (-(k + 1 : ℤ)))
        (((-(k + 1 : ℤ) : ℤ) : ℝ) * (1 + u) ^ (-(k + 1 : ℤ) - 1) * 1) u :=
      (hasDerivAt_zpow (-(k + 1 : ℤ)) (1 + u) (Or.inl hu)).comp u hlin
    have hmul := hzpow.const_mul ((-1 : ℝ) ^ k * (k.factorial : ℝ))
    rw [hloc.deriv_eq, hmul.deriv, Nat.factorial_succ, Nat.cast_mul, pow_succ (-1 : ℝ) k]
    have hexp : -(k + 1 : ℤ) - 1 = -((k + 1 : ℕ) + 1 : ℤ) := by omega
    rw [hexp]
    push_cast
    ring

private lemma degenerateExp_one_rpow {lam z : ℝ} (hpos : 0 < 1 + lam * z) (p : ℝ) :
    (Real.degenerateExp lam 1 z) ^ p = Real.degenerateExp lam p z := by
  by_cases hlam : lam = 0
  · subst hlam
    simp [← Real.exp_mul, mul_comm]
  · rw [Real.degenerateExp_of_ne_zero hlam, Real.degenerateExp_of_ne_zero hlam,
      ← Real.rpow_mul (le_of_lt hpos)]
    congr 1
    ring

/-- Real-variable iterated-derivative formula: for $1 + \lambda z > 0$, substituting
$u = e_\lambda(z)$ gives
$$\left(\frac{d}{dz}\right)^n \left(\frac{1}{1 + e_\lambda(z)}\right) =
\sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda e_\lambda^{k - n\lambda}(z)
(-1)^k k! \,(1 + e_\lambda(z))^{-k-1}.$$ -/
theorem iteratedDeriv_inv_one_add_degenerateExp (lam : ℝ) (n : ℕ) {z : ℝ}
    (hpos : 0 < 1 + lam * z) :
    iteratedDeriv n (fun w ↦ (1 + Real.degenerateExp lam 1 w)⁻¹) z =
      ∑ k ∈ Finset.range (n + 1),
        degStirlingSecond lam n k * Real.degenerateExp lam ((k : ℝ) - (n : ℝ) * lam) z *
          (-1 : ℝ) ^ k * (k.factorial : ℝ) *
          (1 + Real.degenerateExp lam 1 z) ^ (-(k + 1 : ℤ)) := by
  let F : ℝ → ℝ := fun u ↦ (1 + u)⁻¹
  have hu : 0 < Real.degenerateExp lam 1 z := degenerateExp_pos hpos
  have hu1 : 1 + Real.degenerateExp lam 1 z ≠ 0 := by linarith
  have hF : ContDiffAt ℝ n F (Real.degenerateExp lam 1 z) :=
    (contDiffAt_const.add contDiffAt_id).inv hu1
  rw [iteratedDeriv_comp_degenerateExp lam n hpos hF, iterate_degDiffOp_eq_sum lam n hu hF]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [degenerateExp_one_rpow hpos, iteratedDeriv_inv_one_add k hu1]
  ring

/-- Evaluation at $z = 0$ of the iterated-derivative formula for $(1 + e_\lambda(z))^{-1}$. -/
theorem iteratedDeriv_inv_one_add_degenerateExp_zero_eq_sum (lam : ℝ) (n : ℕ) :
    iteratedDeriv n (fun w ↦ (1 + Real.degenerateExp lam 1 w)⁻¹) 0 =
      ∑ k ∈ Finset.range (n + 1),
        degStirlingSecond lam n k * (-1 : ℝ) ^ k * (k.factorial : ℝ) *
          (2 : ℝ) ^ (-(k + 1 : ℤ)) := by
  have hpos : (0 : ℝ) < 1 + lam * 0 := by norm_num
  rw [iteratedDeriv_inv_one_add_degenerateExp lam n hpos]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [Real.degenerateExp_zero_arg, Real.degenerateExp_zero_arg]
  norm_num

/-- Explicit formula for degenerate Euler numbers: for any $n \ge 0$ and any $\lambda$ in a
characteristic-zero field `F`,
$$\mathcal{E}_{n,\lambda} = \sum_{k=0}^{n} \genfrac{\{}{\}}{0pt}{}{n}{k}_\lambda (-1)^k k!
\, 2^{-k}.$$ -/
theorem theorem_2_5 {F : Type*} [Field F] [CharZero F] (lam : F) (n : ℕ) :
    degEuler lam n =
      ∑ k ∈ Finset.range (n + 1),
        degStirlingSecond lam n k * (-1 : F) ^ k * (k.factorial : F) * (2 : F) ^ (-(k : ℤ)) := by
  let Q : F⟦X⟧ := PowerSeries.invOfUnit (PowerSeries.degExp lam 1 + 1) (twoUnit F)
  have hQ0 : PowerSeries.constantCoeff Q = (2 : F)⁻¹ := by
    rw [PowerSeries.constantCoeff_invOfUnit, twoUnit_inv_val, eq_ratCast]
    norm_num
  have h2 : (2 : F) ≠ 0 := two_ne_zero
  have hc := congr_arg PowerSeries.constantCoeff (iterate_derivative_inv_one_add_degExp lam n)
  rw [PowerSeries.constantCoeff_iterate_derivative, map_sum] at hc
  have hlhs : degEuler lam n = (2 : F) * ((n.factorial : F) * PowerSeries.coeff n Q) := by
    rw [degEuler_def, degEulerSeries_def, PowerSeries.coeff_smul, smul_eq_mul]
    ring
  rw [hlhs, hc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_smul,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, PowerSeries.constantCoeff_degExp,
    one_mul, map_pow, hQ0, smul_eq_mul, pow_succ', zpow_neg, zpow_natCast, ← inv_pow]
  linear_combination
    (degStirlingSecond lam n k * (-1 : F) ^ k * (k.factorial : F) * (2 : F)⁻¹ ^ k) *
      mul_inv_cancel₀ h2

/-- Real-variable derivative evaluation at $z = 0$:
$\left.\left(\frac{d}{dz}\right)^n \left(\frac{1}{1 + e_\lambda(z)}\right)\right|_{z=0} =
\frac{1}{2} \mathcal{E}_{n,\lambda}$. -/
theorem iteratedDeriv_inv_one_add_degenerateExp_zero (lam : ℝ) (n : ℕ) :
    iteratedDeriv n (fun w ↦ (1 + Real.degenerateExp lam 1 w)⁻¹) 0 =
      (1 / 2 : ℝ) * degEuler lam n := by
  rw [iteratedDeriv_inv_one_add_degenerateExp_zero_eq_sum, theorem_2_5 lam n, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have h2pow : (2 : ℝ) ^ (-(k + 1 : ℤ)) = (1 / 2 : ℝ) * (2 : ℝ) ^ (-(k : ℤ)) := by
    rw [show (-(k + 1 : ℤ) : ℤ) = -1 + -(k : ℤ) by omega, zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
    norm_num
  rw [h2pow]
  ring

end Theorem25

/-! ### Eq. (26) and Theorem 2.6 -/

section Theorem26

/-- Formal power series Leibniz rule for $X f$: for any integer $n \ge 1$ and
$f \in R\llbracket X \rrbracket$,
$$\left(\frac{d}{dX}\right)^n (X f) = n \left(\frac{d}{dX}\right)^{n-1} f +
X \left(\frac{d}{dX}\right)^n f.$$ -/
theorem theorem_2_6_powerSeries {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n) (f : R⟦X⟧) :
    (PowerSeries.derivative^[n]) (PowerSeries.X * f) =
      (n : R) • (PowerSeries.derivative^[n - 1] f) +
        PowerSeries.X * (PowerSeries.derivative^[n] f) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero =>
    simp only [zero_add, Nat.sub_self, Function.iterate_one, Function.iterate_zero, id_eq,
      Nat.cast_one, one_smul]
    rw [Derivation.leibniz, PowerSeries.derivative_X, smul_eq_mul, smul_eq_mul, mul_one, add_comm]
  | succ m ih =>
    simp only [Nat.add_sub_cancel] at ih ⊢
    rw [Function.iterate_succ_apply' (PowerSeries.derivative (R := R)) (m + 1), ih, map_add,
      PowerSeries.derivative.map_smul, Derivation.leibniz, PowerSeries.derivative_X, smul_eq_mul,
      smul_eq_mul, mul_one,
      ← Function.iterate_succ_apply' (PowerSeries.derivative (R := R)) m f,
      ← Function.iterate_succ_apply' (PowerSeries.derivative (R := R)) (m + 1) f]
    push_cast
    simp only [smul_eq_C_mul, map_add, map_one]
    ring

/-- Differentiability of `iteratedDeriv l f` when `l < n` and `ContDiffAt ℝ n f z`. -/
private lemma hasDerivAt_iteratedDeriv_lt {n l : ℕ} {f : ℝ → ℝ} {z : ℝ}
    (hf : ContDiffAt ℝ n f z) (hl : l < n) :
    HasDerivAt (iteratedDeriv l f) (iteratedDeriv (l + 1) f z) z := by
  have hcd : ContDiffAt ℝ (n - l : ℕ) (iteratedDeriv l f) z := by
    induction l generalizing n with
    | zero => simpa using hf
    | succ l ihl =>
      have hpos : 1 ≤ n := by omega
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hpos
      have hprev : ContDiffAt ℝ (k + 1 - l : ℕ) (iteratedDeriv l f) z := ihl hf (by omega)
      have hle : ((k - l : ℕ) : WithTop ℕ∞) + 1 ≤ ((k + 1 - l : ℕ) : WithTop ℕ∞) := by
        exact_mod_cast (by omega : k - l + 1 ≤ k + 1 - l)
      rw [iteratedDeriv_succ, show k + 1 - (l + 1) = k - l by omega]
      exact hprev.derivWithin hle
  have h1 : (1 : WithTop ℕ∞) ≤ ((n - l : ℕ) : WithTop ℕ∞) := by
    exact_mod_cast (by omega : 1 ≤ n - l)
  rw [iteratedDeriv_succ]
  exact ((hcd.of_le h1).differentiableAt one_ne_zero).hasDerivAt

/-- Real-variable Leibniz rule for $z f(z)$: for any integer $n \ge 1$ and $f$ of class $C^n$ at
$z$,
$$\left(\frac{d}{dz}\right)^n (z f(z)) = n \left(\frac{d}{dz}\right)^{n-1} f(z) +
z \left(\frac{d}{dz}\right)^n f(z).$$ -/
theorem theorem_2_6_real {n : ℕ} (hn : 1 ≤ n) {f : ℝ → ℝ} {z : ℝ} (hf : ContDiffAt ℝ n f z) :
    iteratedDeriv n (fun w ↦ w * f w) z =
      (n : ℝ) * iteratedDeriv (n - 1) f z + z * iteratedDeriv n f z := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  induction m generalizing z with
  | zero =>
    simp only [zero_add, Nat.sub_self, iteratedDeriv_one, iteratedDeriv_zero, Nat.cast_one,
      one_mul]
    have hdf : HasDerivAt f (deriv f z) z := (hf.differentiableAt one_ne_zero).hasDerivAt
    have hprod := (hasDerivAt_id' z).fun_mul hdf
    simpa [one_mul] using hprod.deriv
  | succ m ih =>
    rw [iteratedDeriv_succ]
    have hev : ∀ᶠ y in 𝓝 z, ContDiffAt ℝ (m + 1 + 1) f y := hf.eventually (by simp)
    have hloc : iteratedDeriv (m + 1) (fun w ↦ w * f w) =ᶠ[𝓝 z]
        fun y ↦ ((m + 1 : ℕ) : ℝ) * iteratedDeriv m f y + y * iteratedDeriv (m + 1) f y := by
      filter_upwards [hev] with y hfy
      simpa [Nat.add_sub_cancel] using
        ih (Nat.succ_le_succ (Nat.zero_le m)) (hfy.of_le (by exact_mod_cast Nat.le_succ (m + 1)))
    have hd1 : HasDerivAt (fun y ↦ ((m + 1 : ℕ) : ℝ) * iteratedDeriv m f y)
        (((m + 1 : ℕ) : ℝ) * iteratedDeriv (m + 1) f z) z :=
      (hasDerivAt_iteratedDeriv_lt hf (by omega)).const_mul ((m + 1 : ℕ) : ℝ)
    have hd2 : HasDerivAt (fun y ↦ y * iteratedDeriv (m + 1) f y)
        (1 * iteratedDeriv (m + 1) f z + z * iteratedDeriv (m + 2) f z) z :=
      (hasDerivAt_id' z).fun_mul (hasDerivAt_iteratedDeriv_lt hf (by omega))
    rw [hloc.deriv_eq, (hd1.fun_add hd2).deriv]
    simp only [Nat.add_sub_cancel]
    push_cast
    ring

end Theorem26

/-! ### Eqs. (27)–(31), Theorem 2.7, and Corollary 2.8 -/

section Theorem27

private lemma iterate_derivative_neg {R : Type*} [CommRing R] (n : ℕ) (f : R⟦X⟧) :
    (PowerSeries.derivative^[n]) (-f) = -((PowerSeries.derivative^[n]) f) := by
  induction n with
  | zero => exact rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, map_neg]

private lemma iterate_derivative_sub {R : Type*} [CommRing R] (n : ℕ) (f g : R⟦X⟧) :
    (PowerSeries.derivative^[n]) (f - g) =
      (PowerSeries.derivative^[n]) f - (PowerSeries.derivative^[n]) g := by
  induction n with
  | zero => exact rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
      ih, map_sub]

/-- Rescaled generating relation for degenerate Bernoulli numbers:
$\left(\sum_{k=0}^\infty 2^k \beta_{k,\lambda/2} \frac{X^k}{k!}\right) (e_\lambda^2(X) - 1) =
2 X$. -/
theorem rescale_two_degBernoulliSeries_half {F : Type*} [Field F] [CharZero F] (lam : F) :
    PowerSeries.rescale (2 : F) (degBernoulliSeries F (lam / 2)) *
      (PowerSeries.degExp lam 2 - 1) = (2 : F) • PowerSeries.X := by
  have h := congr_arg (PowerSeries.rescale (2 : F))
    (degBernoulliSeries_mul_degExp_sub_one (R := F) (lam / 2))
  rw [map_mul, map_sub, rescale_two_degExp_half, map_one, PowerSeries.rescale_X] at h
  simpa [Algebra.smul_def] using h

/-- Formal derivative evaluation at $0$:
$\left.\left(\frac{d}{dX}\right)^n \frac{2X}{e_\lambda^2(X) - 1}\right|_{X=0} =
2^n \beta_{n,\lambda/2}$. -/
theorem constantCoeff_iterate_derivative_rescale_two_degBernoulliSeries_half
    {F : Type*} [Field F] [CharZero F] (lam : F) (n : ℕ) :
    PowerSeries.constantCoeff
        ((PowerSeries.derivative^[n])
          (PowerSeries.rescale (2 : F) (degBernoulliSeries F (lam / 2)))) =
      2 ^ n * degBernoulli (lam / 2) n := by
  rw [PowerSeries.constantCoeff_iterate_derivative, PowerSeries.coeff_rescale, degBernoulli_def]
  ring

/-- Partial-fraction generating-series identity for degenerate Bernoulli numbers:
$$\frac{2X}{e_{\lambda/2}(2X) - 1} - \frac{X}{e_\lambda(X) - 1} = -\frac{X}{e_\lambda(X) + 1}.$$ -/
theorem degBernoulliSeries_partial_fraction {F : Type*} [Field F] [CharZero F] (lam : F) :
    PowerSeries.rescale (2 : F) (degBernoulliSeries F (lam / 2)) - degBernoulliSeries F lam =
      -(PowerSeries.X * PowerSeries.invOfUnit (PowerSeries.degExp lam 1 + 1) (twoUnit F)) := by
  let Q : F⟦X⟧ := PowerSeries.invOfUnit (PowerSeries.degExp lam 1 + 1) (twoUnit F)
  have hQ : Q * (PowerSeries.degExp lam 1 + 1) = 1 :=
    PowerSeries.invOfUnit_mul _ (twoUnit F) (constantCoeff_degExp_add_one lam)
  have hQ' : (PowerSeries.degExp lam 1 + 1) * Q = 1 :=
    PowerSeries.mul_invOfUnit _ (twoUnit F) (constantCoeff_degExp_add_one lam)
  have hsq : PowerSeries.degExp lam 2 - 1 =
      (PowerSeries.degExp lam 1 - 1) * (PowerSeries.degExp lam 1 + 1) := by
    have hp := degExp_one_pow lam 2
    norm_num at hp
    rw [← hp]
    ring
  have hmul_eq :
      (PowerSeries.rescale (2 : F) (degBernoulliSeries F (lam / 2)) - degBernoulliSeries F lam) *
          (PowerSeries.degExp lam 2 - 1) =
        (-(PowerSeries.X * Q)) * (PowerSeries.degExp lam 2 - 1) := by
    rw [sub_mul, rescale_two_degBernoulliSeries_half, hsq]
    calc
      (2 : F) • (PowerSeries.X : F⟦X⟧) -
          degBernoulliSeries F lam *
            ((PowerSeries.degExp lam 1 - 1) * (PowerSeries.degExp lam 1 + 1))
        = (2 : F) • (PowerSeries.X : F⟦X⟧) -
            (degBernoulliSeries F lam * (PowerSeries.degExp lam 1 - 1)) *
              (PowerSeries.degExp lam 1 + 1) := by ring
      _ = (2 : F) • (PowerSeries.X : F⟦X⟧) -
            PowerSeries.X * (PowerSeries.degExp lam 1 + 1) := by
          rw [degBernoulliSeries_mul_degExp_sub_one]
      _ = -(PowerSeries.X * (PowerSeries.degExp lam 1 - 1)) * 1 := by
          rw [two_smul]
          ring
      _ = -(PowerSeries.X * (PowerSeries.degExp lam 1 - 1)) *
            (Q * (PowerSeries.degExp lam 1 + 1)) := by rw [hQ]
      _ = (-(PowerSeries.X * Q)) *
            ((PowerSeries.degExp lam 1 - 1) * (PowerSeries.degExp lam 1 + 1)) := by ring
  have hfac : PowerSeries.degExp lam 2 - 1 =
      PowerSeries.X * (dividedDegExpSubOne F lam * (PowerSeries.degExp lam 1 + 1)) := by
    rw [hsq, ← X_mul_dividedDegExpSubOne, mul_assoc]
  rw [hfac] at hmul_eq
  have hstep1 := congr_arg (fun P ↦ P * Q * degBernoulliSeries F lam) hmul_eq
  have hcancel :
      (PowerSeries.X : F⟦X⟧) * (dividedDegExpSubOne F lam * (PowerSeries.degExp lam 1 + 1)) * Q *
        degBernoulliSeries F lam = PowerSeries.X := by
    calc
      (PowerSeries.X : F⟦X⟧) * (dividedDegExpSubOne F lam * (PowerSeries.degExp lam 1 + 1)) * Q *
          degBernoulliSeries F lam
        = PowerSeries.X * (dividedDegExpSubOne F lam * degBernoulliSeries F lam) *
            ((PowerSeries.degExp lam 1 + 1) * Q) := by ring
      _ = PowerSeries.X := by rw [dividedDegExpSubOne_mul_degBernoulliSeries, hQ', mul_one, mul_one]
  have hstep2 :
      (PowerSeries.rescale (2 : F) (degBernoulliSeries F (lam / 2)) - degBernoulliSeries F lam) *
          PowerSeries.X = (-(PowerSeries.X * Q)) * PowerSeries.X := by
    calc
      (PowerSeries.rescale (2 : F) (degBernoulliSeries F (lam / 2)) - degBernoulliSeries F lam) *
          PowerSeries.X
        = (PowerSeries.rescale (2 : F) (degBernoulliSeries F (lam / 2)) -
            degBernoulliSeries F lam) *
          (PowerSeries.X * (dividedDegExpSubOne F lam * (PowerSeries.degExp lam 1 + 1)) * Q *
            degBernoulliSeries F lam) := by rw [hcancel]
      _ = (PowerSeries.rescale (2 : F) (degBernoulliSeries F (lam / 2)) -
            degBernoulliSeries F lam) *
          (PowerSeries.X * (dividedDegExpSubOne F lam * (PowerSeries.degExp lam 1 + 1))) * Q *
          degBernoulliSeries F lam := by ring
      _ = (-(PowerSeries.X * Q)) *
          (PowerSeries.X * (dividedDegExpSubOne F lam * (PowerSeries.degExp lam 1 + 1))) * Q *
          degBernoulliSeries F lam := hstep1
      _ = (-(PowerSeries.X * Q)) *
          (PowerSeries.X * (dividedDegExpSubOne F lam * (PowerSeries.degExp lam 1 + 1)) * Q *
            degBernoulliSeries F lam) := by ring
      _ = (-(PowerSeries.X * Q)) * PowerSeries.X := by rw [hcancel]
  exact eq_of_mul_X_eq hstep2

/-- Iterated formal derivative of the partial-fraction identity for degenerate Bernoulli series. -/
theorem iterate_derivative_degBernoulliSeries_partial_fraction {F : Type*} [Field F] [CharZero F]
    (lam : F) {n : ℕ} (hn : 1 ≤ n) :
    (PowerSeries.derivative^[n])
        (PowerSeries.rescale (2 : F) (degBernoulliSeries F (lam / 2)) - degBernoulliSeries F lam) =
      -((n : F) •
          (PowerSeries.derivative^[n - 1]
            (PowerSeries.invOfUnit (PowerSeries.degExp lam 1 + 1) (twoUnit F))) +
        PowerSeries.X *
          (PowerSeries.derivative^[n]
            (PowerSeries.invOfUnit (PowerSeries.degExp lam 1 + 1) (twoUnit F)))) := by
  rw [degBernoulliSeries_partial_fraction, iterate_derivative_neg, theorem_2_6_powerSeries hn]

/-- Relation between degenerate Bernoulli and Euler numbers: for any integer $n \ge 1$ and
$\lambda$ in a characteristic-zero field `F`,
$$2^n \beta_{n,\lambda/2} - \beta_{n,\lambda} =
n \sum_{k=0}^{n-1} \genfrac{\{}{\}}{0pt}{}{n-1}{k}_\lambda (-1)^{k-1} k! \, 2^{-k-1} =
-\frac{n}{2} \mathcal{E}_{n-1,\lambda}.$$ -/
theorem theorem_2_7 {F : Type*} [Field F] [CharZero F] (lam : F) {n : ℕ} (hn : 1 ≤ n) :
    2 ^ n * degBernoulli (lam / 2) n - degBernoulli lam n =
        (n : F) * ∑ k ∈ Finset.range n,
          degStirlingSecond lam (n - 1) k * (-1 : F) ^ ((k : ℤ) - 1) *
            (k.factorial : F) * (2 : F) ^ (-((k : ℤ) + 1)) ∧
      (n : F) * ∑ k ∈ Finset.range n,
          degStirlingSecond lam (n - 1) k * (-1 : F) ^ ((k : ℤ) - 1) *
            (k.factorial : F) * (2 : F) ^ (-((k : ℤ) + 1)) =
        -((n : F) / 2) * degEuler lam (n - 1) := by
  have hn_sub : n - 1 + 1 = n := Nat.sub_add_cancel hn
  have hneg1 : ∀ k : ℕ, (-1 : F) ^ ((k : ℤ) - 1) = -((-1 : F) ^ k) := fun k ↦ by
    rw [sub_eq_add_neg, zpow_add₀ (by norm_num : (-1 : F) ≠ 0), zpow_natCast, zpow_neg_one]
    norm_num
  have h2pow : ∀ k : ℕ, (2 : F) ^ (-((k : ℤ) + 1)) = (2 : F)⁻¹ * (2 : F) ^ (-(k : ℤ)) := fun k ↦ by
    rw [neg_add, add_comm, zpow_add₀ (two_ne_zero : (2 : F) ≠ 0), zpow_neg_one]
  have hmid_rhs :
      (n : F) * ∑ k ∈ Finset.range n,
          degStirlingSecond lam (n - 1) k * (-1 : F) ^ ((k : ℤ) - 1) *
            (k.factorial : F) * (2 : F) ^ (-((k : ℤ) + 1)) =
        -((n : F) / 2) * degEuler lam (n - 1) := by
    rw [theorem_2_5 lam (n - 1), hn_sub, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [hneg1 k, h2pow k]
    ring
  refine ⟨?_, hmid_rhs⟩
  rw [hmid_rhs]
  have hc := congr_arg PowerSeries.constantCoeff
    (iterate_derivative_degBernoulliSeries_partial_fraction lam hn)
  rw [iterate_derivative_sub, map_sub,
    constantCoeff_iterate_derivative_rescale_two_degBernoulliSeries_half,
    PowerSeries.constantCoeff_iterate_derivative, ← degBernoulli_def, map_neg, map_add, map_mul,
    PowerSeries.constantCoeff_X, zero_mul, add_zero,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_smul, PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.constantCoeff_iterate_derivative, smul_eq_mul] at hc
  have heul : degEuler lam (n - 1) =
      (2 : F) *
        (((n - 1).factorial : F) *
          PowerSeries.coeff (n - 1)
            (PowerSeries.invOfUnit (PowerSeries.degExp lam 1 + 1) (twoUnit F))) := by
    rw [degEuler_def, degEulerSeries_def, PowerSeries.coeff_smul, smul_eq_mul]
    ring
  rw [hc, heul]
  ring

private lemma two_pow_sub_one_ne_zero {F : Type*} [Field F] [CharZero F] {n : ℕ} (hn : 1 ≤ n) :
    (2 : F) ^ n - 1 ≠ 0 := by
  have hlt : (1 : ℕ) < 2 ^ n := by
    calc
      1 < 2 := by omega
      _ ≤ 2 ^ n := Nat.le_self_pow (by omega) 2
  have hne : ((2 ^ n : ℕ) : F) ≠ ((1 : ℕ) : F) :=
    (Nat.cast_injective (R := F)).ne (ne_of_gt hlt)
  rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hne
  exact sub_ne_zero.mpr hne

/-- Classical Bernoulli–Euler identity: for any integer $n \ge 1$ and any characteristic-zero
field `F`,
$$B_n = -\frac{n}{2(2^n - 1)} E_{n-1} =
\frac{n}{2^n - 1} \sum_{k=0}^{n-1} \genfrac{\{}{\}}{0pt}{}{n-1}{k}
(-1)^{k-1} k! \, 2^{-k-1}.$$ -/
theorem corollary_2_8 {F : Type*} [Field F] [CharZero F] {n : ℕ} (hn : 1 ≤ n) :
    (_root_.bernoulli n : F) =
        -((n : F) / (2 * ((2 : F) ^ n - 1))) *
          (((Polynomial.euler (n - 1)).eval 0 : ℚ) : F) ∧
      -((n : F) / (2 * ((2 : F) ^ n - 1))) *
          (((Polynomial.euler (n - 1)).eval 0 : ℚ) : F) =
        ((n : F) / ((2 : F) ^ n - 1)) *
          ∑ k ∈ Finset.range n,
            (Nat.stirlingSecond (n - 1) k : F) * (-1 : F) ^ ((k : ℤ) - 1) *
              (k.factorial : F) * (2 : F) ^ (-((k : ℤ) + 1)) := by
  obtain ⟨h1, h2⟩ := theorem_2_7 (0 : F) hn
  rw [zero_div, degBernoulli_zero_param, eq_ratCast] at h1
  rw [degEuler_zero_param, eq_ratCast] at h2
  have hsum :
      (∑ k ∈ Finset.range n,
        degStirlingSecond (0 : F) (n - 1) k * (-1 : F) ^ ((k : ℤ) - 1) *
          (k.factorial : F) * (2 : F) ^ (-((k : ℤ) + 1))) =
      ∑ k ∈ Finset.range n,
        (Nat.stirlingSecond (n - 1) k : F) * (-1 : F) ^ ((k : ℤ) - 1) *
          (k.factorial : F) * (2 : F) ^ (-((k : ℤ) + 1)) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    rw [degStirlingSecond_zero_param]
  rw [hsum] at h1 h2
  have hne : (2 : F) ^ n - 1 ≠ 0 := two_pow_sub_one_ne_zero hn
  have h2ne : (2 : F) ≠ 0 := two_ne_zero
  have hlhs : ((2 : F) ^ n - 1) * (_root_.bernoulli n : F) =
      -((n : F) / 2) * (((Polynomial.euler (n - 1)).eval 0 : ℚ) : F) := by
    linear_combination h1 + h2
  refine ⟨?_, ?_⟩
  · apply (mul_right_inj' hne).mp
    calc
      ((2 : F) ^ n - 1) * (_root_.bernoulli n : F)
        = -((n : F) / 2) * (((Polynomial.euler (n - 1)).eval 0 : ℚ) : F) := hlhs
      _ = ((2 : F) ^ n - 1) *
            (-((n : F) / (2 * ((2 : F) ^ n - 1))) *
              (((Polynomial.euler (n - 1)).eval 0 : ℚ) : F)) := by
          field_simp [hne, h2ne]
  · apply (mul_right_inj' hne).mp
    calc
      ((2 : F) ^ n - 1) *
          (-((n : F) / (2 * ((2 : F) ^ n - 1))) *
            (((Polynomial.euler (n - 1)).eval 0 : ℚ) : F))
        = -((n : F) / 2) * (((Polynomial.euler (n - 1)).eval 0 : ℚ) : F) := by
          field_simp [hne, h2ne]
      _ = (n : F) * ∑ k ∈ Finset.range n,
            (Nat.stirlingSecond (n - 1) k : F) * (-1 : F) ^ ((k : ℤ) - 1) *
              (k.factorial : F) * (2 : F) ^ (-((k : ℤ) + 1)) := h2.symm
      _ = ((2 : F) ^ n - 1) *
            (((n : F) / ((2 : F) ^ n - 1)) *
              ∑ k ∈ Finset.range n,
                (Nat.stirlingSecond (n - 1) k : F) * (-1 : F) ^ ((k : ℤ) - 1) *
                  (k.factorial : F) * (2 : F) ^ (-((k : ℤ) + 1))) := by
          field_simp [hne]

/-- Rational instantiation of the classical Bernoulli–Euler identity on $\mathbb{Q}$. -/
theorem corollary_2_8_rat {n : ℕ} (hn : 1 ≤ n) :
    _root_.bernoulli n =
        -((n : ℚ) / (2 * ((2 : ℚ) ^ n - 1))) * (Polynomial.euler (n - 1)).eval 0 ∧
      -((n : ℚ) / (2 * ((2 : ℚ) ^ n - 1))) * (Polynomial.euler (n - 1)).eval 0 =
        ((n : ℚ) / ((2 : ℚ) ^ n - 1)) *
          ∑ k ∈ Finset.range n,
            (Nat.stirlingSecond (n - 1) k : ℚ) * (-1 : ℚ) ^ ((k : ℤ) - 1) *
              (k.factorial : ℚ) * (2 : ℚ) ^ (-((k : ℤ) + 1)) := by
  simpa using corollary_2_8 (F := ℚ) hn

/-- Limit derivation of the classical Bernoulli–Euler identity on $\mathbb{R}$ as
$\lambda \to 0$. -/
theorem corollary_2_8_tendsto {n : ℕ} (hn : 1 ≤ n) :
    Filter.Tendsto
        (fun lam : ℝ ↦
          (2 ^ n * degBernoulli (lam / 2) n - degBernoulli lam n) / ((2 : ℝ) ^ n - 1))
        (𝓝 0) (𝓝 (_root_.bernoulli n : ℝ)) ∧
      Filter.Tendsto
        (fun lam : ℝ ↦
          (2 ^ n * degBernoulli (lam / 2) n - degBernoulli lam n) / ((2 : ℝ) ^ n - 1))
        (𝓝 0)
        (𝓝 (-((n : ℝ) / (2 * ((2 : ℝ) ^ n - 1))) *
          (((Polynomial.euler (n - 1)).eval 0 : ℚ) : ℝ))) := by
  have hne : (2 : ℝ) ^ n - 1 ≠ 0 := two_pow_sub_one_ne_zero hn
  have hhalf : Filter.Tendsto (fun lam : ℝ ↦ lam / 2) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_id.div_const (2 : ℝ)).tendsto 0
  have hb1 : Filter.Tendsto (fun lam : ℝ ↦ (2 : ℝ) ^ n * degBernoulli (lam / 2) n) (𝓝 0)
      (𝓝 ((2 : ℝ) ^ n * (_root_.bernoulli n : ℝ))) :=
    tendsto_const_nhds.mul ((tendsto_degBernoulli_zero n).comp hhalf)
  have hnum : Filter.Tendsto
      (fun lam : ℝ ↦ 2 ^ n * degBernoulli (lam / 2) n - degBernoulli lam n) (𝓝 0)
      (𝓝 (((2 : ℝ) ^ n - 1) * (_root_.bernoulli n : ℝ))) := by
    simpa [sub_mul, one_mul] using hb1.sub (tendsto_degBernoulli_zero n)
  have ht1 : Filter.Tendsto
      (fun lam : ℝ ↦
        (2 ^ n * degBernoulli (lam / 2) n - degBernoulli lam n) / ((2 : ℝ) ^ n - 1))
      (𝓝 0) (𝓝 (_root_.bernoulli n : ℝ)) := by
    simpa [mul_div_cancel_left₀ _ hne] using hnum.div_const ((2 : ℝ) ^ n - 1)
  refine ⟨ht1, ?_⟩
  rw [(corollary_2_8 (F := ℝ) hn).1] at ht1
  exact ht1

end Theorem27

end Papers.arxiv_2608_12927
