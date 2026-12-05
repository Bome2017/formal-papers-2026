module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Cugini, "Pathwise Random Hamiltonian
   Simulation", arXiv:2608.29756, https://arxiv.org/abs/2608.29756. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Enumerative.Stirling
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Exp

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Signed Stirling Numbers, Word Run Decompositions, and PRHS Quasi-Probability Weights

This module develops the combinatorial and formal-power-series foundations for
Pathwise Random Hamiltonian Simulation (`arXiv:2608.29756`, main text Eq. `eq:explicit` and
Appendix A Eqs. `eq:a_poly`–`eq:a_list`, plus the unsigned generating-function identities used
in Appendix B):

- Signed Stirling numbers of the first kind `signedStirlingFirst` built on Mathlib's
  `Nat.stirlingFirst`, their falling-factorial polynomial characterization, and their formal
  exponential generating functions in `PowerSeries ℝ` (`logOneAddSeries` and `negLogOneSubSeries`).
- Bijective decomposition `runDecomp` of finite words over an alphabet `ι` into maximal consecutive
  equal runs `(g_l, c_l)` (`g_l ≠ g_{l+1}`, `c_l ≥ 1`, `∑ c_l = M`).
- The PRHS quasi-probability distribution `qDist` (`eq:explicit`), its unsigned majorant
  `qDistAbs` (`\hat q`), run polynomials `runPoly` (`eq:a_poly`), falling-factorial functional
  `fallingPairing`, small-run formulas (`eq:a_list`), special cases (`M = 1`, no-repeat words,
  all-equal words), and the pairing equivalence `qDist_eq_pairing` (`eq:pairing`).
-/

public section

namespace Papers.arxiv_2608_29756

open Finset BigOperators

/-! ### Signed Stirling Numbers of the First Kind -/

/-- Signed Stirling number of the first kind `s(c, b) = (-1)^(c - b) * c(c, b)`,
defined from Mathlib's unsigned Stirling numbers `Nat.stirlingFirst`. -/
def signedStirlingFirst (c b : ℕ) : ℤ :=
  (-1 : ℤ) ^ (c - b) * (Nat.stirlingFirst c b : ℤ)

theorem signedStirlingFirst_zero : signedStirlingFirst 0 0 = 1 := by
  simp [signedStirlingFirst]

@[simp]
theorem signedStirlingFirst_zero_succ (b : ℕ) : signedStirlingFirst 0 (b + 1) = 0 := by
  simp [signedStirlingFirst]

@[simp]
theorem signedStirlingFirst_succ_zero (c : ℕ) : signedStirlingFirst (c + 1) 0 = 0 := by
  simp [signedStirlingFirst]

theorem signedStirlingFirst_eq_zero_of_lt {c b : ℕ} (h : c < b) :
    signedStirlingFirst c b = 0 := by
  simp [signedStirlingFirst, Nat.stirlingFirst_eq_zero_of_lt h]

@[simp]
theorem signedStirlingFirst_self (c : ℕ) : signedStirlingFirst c c = 1 := by
  simp [signedStirlingFirst, Nat.stirlingFirst_self]

theorem signedStirlingFirst_one_right (c : ℕ) :
    signedStirlingFirst (c + 1) 1 = (-1 : ℤ) ^ c * (c.factorial : ℤ) := by
  simp [signedStirlingFirst, Nat.stirlingFirst_one_right]

theorem signedStirlingFirst_succ_succ (c b : ℕ) :
    signedStirlingFirst (c + 1) (b + 1) =
      signedStirlingFirst c b - (c : ℤ) * signedStirlingFirst c (b + 1) := by
  unfold signedStirlingFirst
  rw [Nat.stirlingFirst_succ_succ, Nat.succ_sub_succ]
  by_cases h : c < b + 1
  · have h0 : Nat.stirlingFirst c (b + 1) = 0 := Nat.stirlingFirst_eq_zero_of_lt h
    simp [h0]
  · push Not at h
    have hsub : c - b = (c - (b + 1)) + 1 := by omega
    rw [hsub, pow_succ]
    push_cast
    ring

/-- The absolute value of the signed Stirling number is the unsigned Stirling number. -/
theorem abs_signedStirlingFirst (c b : ℕ) :
    |(signedStirlingFirst c b : ℝ)| = (Nat.stirlingFirst c b : ℝ) := by
  unfold signedStirlingFirst
  push_cast
  rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _)]

/-- Falling-factorial polynomial characterization of `signedStirlingFirst` (`main.tex:420`):
`∑_{b=0}^c s(c, b) X^b = ∏_{j=0}^{c-1} (X - j)`. -/
theorem sum_signedStirlingFirst_mul_X_pow (c : ℕ) :
    ∑ b ∈ range (c + 1), Polynomial.C (signedStirlingFirst c b) * Polynomial.X ^ b =
      ∏ j ∈ range c, (Polynomial.X - Polynomial.C (j : ℤ)) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [prod_range_succ, ← ih, mul_sub]
    have hX :
        (∑ b ∈ range (c + 1), Polynomial.C (signedStirlingFirst c b) * Polynomial.X ^ b) *
          Polynomial.X =
        ∑ b ∈ range (c + 1), Polynomial.C (signedStirlingFirst c b) * Polynomial.X ^ (b + 1) := by
      rw [sum_mul]
      refine sum_congr rfl fun b _ ↦ ?_
      rw [mul_assoc, ← pow_succ]
    rw [hX, sum_mul]
    rw [sum_range_succ' (fun b ↦ Polynomial.C (signedStirlingFirst (c + 1) b) * Polynomial.X ^ b)]
    rw [signedStirlingFirst_succ_zero, map_zero, zero_mul, add_zero]
    rw [sum_range_succ' (fun b ↦ Polynomial.C (signedStirlingFirst c b) * Polynomial.X ^ b *
      Polynomial.C (c : ℤ))]
    have h0 : Polynomial.C (signedStirlingFirst c 0) * Polynomial.X ^ 0 * Polynomial.C (c : ℤ) =
        0 := by
      cases c <;> simp
    rw [h0, add_zero]
    rw [sum_range_succ (fun b ↦ Polynomial.C (signedStirlingFirst c b) * Polynomial.X ^ (b + 1))]
    rw [sum_range_succ (fun b ↦
      Polynomial.C (signedStirlingFirst (c + 1) (b + 1)) * Polynomial.X ^ (b + 1))]
    rw [signedStirlingFirst_self, signedStirlingFirst_self]
    rw [add_sub_right_comm, ← sum_sub_distrib]
    congr 1
    refine sum_congr rfl fun b _ ↦ ?_
    rw [signedStirlingFirst_succ_succ, map_sub, map_mul, sub_mul]
    congr 1
    ring

/-! ### Formal Power Series for `log(1 + X)` and `-log(1 - X)` -/

/-- Formal power series `log(1 + X) = ∑_{k ≥ 1} ((-1)^(k - 1) / k) X^k`. -/
noncomputable def logOneAddSeries : PowerSeries ℝ :=
  PowerSeries.mk fun k ↦ if k = 0 then 0 else (-1 : ℝ) ^ (k - 1) / (k : ℝ)

/-- Formal power series `-log(1 - X) = ∑_{k ≥ 1} (1 / k) X^k`. -/
noncomputable def negLogOneSubSeries : PowerSeries ℝ :=
  PowerSeries.mk fun k ↦ if k = 0 then 0 else 1 / (k : ℝ)

@[simp]
theorem coeff_logOneAddSeries (k : ℕ) :
    PowerSeries.coeff k logOneAddSeries =
      if k = 0 then 0 else (-1 : ℝ) ^ (k - 1) / (k : ℝ) := by
  exact PowerSeries.coeff_mk k _

@[simp]
theorem coeff_negLogOneSubSeries (k : ℕ) :
    PowerSeries.coeff k negLogOneSubSeries = if k = 0 then 0 else 1 / (k : ℝ) := by
  exact PowerSeries.coeff_mk k _

@[simp]
theorem constantCoeff_logOneAddSeries : PowerSeries.constantCoeff logOneAddSeries = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_logOneAddSeries]
  simp

@[simp]
theorem constantCoeff_negLogOneSubSeries : PowerSeries.constantCoeff negLogOneSubSeries = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_negLogOneSubSeries]
  simp

/-- Derivative identity `(1 + X) * d/dX (log(1 + X)) = 1`. -/
theorem one_add_X_mul_derivative_logOneAddSeries :
    (1 + PowerSeries.X) * PowerSeries.derivative logOneAddSeries = 1 := by
  ext n
  rw [add_mul, one_mul, map_add, PowerSeries.coeff_derivative, coeff_logOneAddSeries]
  cases n with
  | zero =>
    simp [PowerSeries.coeff_one]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, coeff_logOneAddSeries]
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, PowerSeries.coeff_one,
      Nat.cast_add, Nat.cast_one]
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    rw [pow_succ]
    ring

/-- Derivative identity `(1 - X) * d/dX (-log(1 - X)) = 1`. -/
theorem one_sub_X_mul_derivative_negLogOneSubSeries :
    (1 - PowerSeries.X) * PowerSeries.derivative negLogOneSubSeries = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_derivative, coeff_negLogOneSubSeries]
  cases n with
  | zero =>
    simp [PowerSeries.coeff_one]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative, coeff_negLogOneSubSeries]
    simp only [Nat.succ_ne_zero, ↓reduceIte, PowerSeries.coeff_one, Nat.cast_add, Nat.cast_one]
    have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    field_simp
    ring

/-- Exponential generating function of signed Stirling numbers of the first kind (`main.tex:504`):
`[X^c] (log(1 + X))^b = b! * s(c, b) / c!`. -/
theorem coeff_logOneAddSeries_pow (b c : ℕ) :
    PowerSeries.coeff c (logOneAddSeries ^ b) =
      (b.factorial : ℝ) * (signedStirlingFirst c b : ℝ) / (c.factorial : ℝ) := by
  induction c generalizing b with
  | zero =>
    cases b with
    | zero => simp
    | succ b =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, constantCoeff_logOneAddSeries,
        zero_pow (Nat.succ_ne_zero b)]
      simp
  | succ c ih =>
    cases b with
    | zero =>
      rw [pow_zero, PowerSeries.coeff_one]
      simp
    | succ b =>
      have hderiv :
          (1 + PowerSeries.X) * PowerSeries.derivative (logOneAddSeries ^ (b + 1)) =
            ((b + 1 : ℕ) : ℝ) • (logOneAddSeries ^ b) := by
        rw [PowerSeries.derivative_pow]
        calc
          (1 + PowerSeries.X) *
              (((b + 1 : ℕ) : PowerSeries ℝ) * logOneAddSeries ^ b *
                PowerSeries.derivative logOneAddSeries)
            = ((b + 1 : ℕ) : PowerSeries ℝ) * logOneAddSeries ^ b *
                ((1 + PowerSeries.X) * PowerSeries.derivative logOneAddSeries) := by ring
          _ = ((b + 1 : ℕ) : PowerSeries ℝ) * logOneAddSeries ^ b * 1 := by
                rw [one_add_X_mul_derivative_logOneAddSeries]
          _ = ((b + 1 : ℕ) : ℝ) • (logOneAddSeries ^ b) := by
                rw [mul_one, Algebra.smul_def, map_natCast]
      have hcoeff := congrArg (PowerSeries.coeff c) hderiv
      rw [add_mul, one_mul, map_add, map_smul, PowerSeries.coeff_derivative] at hcoeff
      have hxmul :
          PowerSeries.coeff c (PowerSeries.X * PowerSeries.derivative (logOneAddSeries ^ (b + 1))) =
            PowerSeries.coeff c (logOneAddSeries ^ (b + 1)) * (c : ℝ) := by
        cases c with
        | zero => simp
        | succ c' =>
          rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
          push_cast
          rfl
      rw [hxmul] at hcoeff
      rw [ih b, ih (b + 1)] at hcoeff
      rw [signedStirlingFirst_succ_succ]
      have hc1 : ((c : ℝ) + 1) ≠ 0 := by positivity
      have hcf : (c.factorial : ℝ) ≠ 0 := by positivity
      rw [Nat.factorial_succ c, Nat.factorial_succ b]
      rw [Nat.factorial_succ b] at hcoeff
      simp only [smul_eq_mul] at hcoeff
      push_cast at hcoeff ⊢
      have hsolve :
          PowerSeries.coeff (c + 1) (logOneAddSeries ^ (b + 1)) * ((c : ℝ) + 1) =
            ((b : ℝ) + 1) * ((b.factorial : ℝ) * (signedStirlingFirst c b : ℝ) /
              (c.factorial : ℝ)) -
            (((b : ℝ) + 1) * (b.factorial : ℝ) * (signedStirlingFirst c (b + 1) : ℝ) /
              (c.factorial : ℝ)) * (c : ℝ) := by
        linarith
      apply mul_right_cancel₀ hc1
      rw [hsolve]
      field_simp

/-- Exponential generating function of unsigned Stirling numbers of the first kind
(`main.tex:630`): `[X^c] (-log(1 - X))^b = b! * c(c, b) / c!`. -/
theorem coeff_negLogOneSubSeries_pow (b c : ℕ) :
    PowerSeries.coeff c (negLogOneSubSeries ^ b) =
      (b.factorial : ℝ) * (Nat.stirlingFirst c b : ℝ) / (c.factorial : ℝ) := by
  induction c generalizing b with
  | zero =>
    cases b with
    | zero => simp
    | succ b =>
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_pow, constantCoeff_negLogOneSubSeries,
        zero_pow (Nat.succ_ne_zero b)]
      simp
  | succ c ih =>
    cases b with
    | zero =>
      rw [pow_zero, PowerSeries.coeff_one]
      simp
    | succ b =>
      have hderiv :
          (1 - PowerSeries.X) * PowerSeries.derivative (negLogOneSubSeries ^ (b + 1)) =
            ((b + 1 : ℕ) : ℝ) • (negLogOneSubSeries ^ b) := by
        rw [PowerSeries.derivative_pow]
        calc
          (1 - PowerSeries.X) *
              (((b + 1 : ℕ) : PowerSeries ℝ) * negLogOneSubSeries ^ b *
                PowerSeries.derivative negLogOneSubSeries)
            = ((b + 1 : ℕ) : PowerSeries ℝ) * negLogOneSubSeries ^ b *
                ((1 - PowerSeries.X) * PowerSeries.derivative negLogOneSubSeries) := by ring
          _ = ((b + 1 : ℕ) : PowerSeries ℝ) * negLogOneSubSeries ^ b * 1 := by
                rw [one_sub_X_mul_derivative_negLogOneSubSeries]
          _ = ((b + 1 : ℕ) : ℝ) • (negLogOneSubSeries ^ b) := by
                rw [mul_one, Algebra.smul_def, map_natCast]
      have hcoeff := congrArg (PowerSeries.coeff c) hderiv
      rw [sub_mul, one_mul, map_sub, map_smul, PowerSeries.coeff_derivative] at hcoeff
      have hxmul :
          PowerSeries.coeff c
              (PowerSeries.X * PowerSeries.derivative (negLogOneSubSeries ^ (b + 1))) =
            PowerSeries.coeff c (negLogOneSubSeries ^ (b + 1)) * (c : ℝ) := by
        cases c with
        | zero => simp
        | succ c' =>
          rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
          push_cast
          rfl
      rw [hxmul] at hcoeff
      rw [ih b, ih (b + 1)] at hcoeff
      rw [Nat.stirlingFirst_succ_succ]
      have hc1 : ((c : ℝ) + 1) ≠ 0 := by positivity
      have hcf : (c.factorial : ℝ) ≠ 0 := by positivity
      rw [Nat.factorial_succ c, Nat.factorial_succ b]
      rw [Nat.factorial_succ b] at hcoeff
      simp only [smul_eq_mul] at hcoeff
      push_cast at hcoeff ⊢
      have hsolve :
          PowerSeries.coeff (c + 1) (negLogOneSubSeries ^ (b + 1)) * ((c : ℝ) + 1) =
            ((b : ℝ) + 1) * ((b.factorial : ℝ) * (Nat.stirlingFirst c b : ℝ) /
              (c.factorial : ℝ)) +
            (((b : ℝ) + 1) * (b.factorial : ℝ) * (Nat.stirlingFirst c (b + 1) : ℝ) /
              (c.factorial : ℝ)) * (c : ℝ) := by
        linarith
      apply mul_right_cancel₀ hc1
      rw [hsolve]
      field_simp
      ring

/-- Coefficient extraction of `exp(M * (-log(1 - X))) = (1 - X)^(-M)` (`main.tex:636`):
the `k`-th coefficient of `∑_{n=0}^k (M^n / n!) (-log(1 - X))^n` is `Nat.choose (M + k - 1) k`
for `M ≥ 1`. -/
theorem coeff_exp_negLogOneSubSeries (M : ℕ) (hM : 1 ≤ M) (k : ℕ) :
    ∑ n ∈ range (k + 1), ((M : ℝ) ^ n / (n.factorial : ℝ)) *
      PowerSeries.coeff k (negLogOneSubSeries ^ n) =
        (Nat.choose (M + k - 1) k : ℝ) := by
  let E : PowerSeries ℝ := PowerSeries.mk fun m ↦
    ∑ n ∈ range (m + 1), ((M : ℝ) ^ n / (n.factorial : ℝ)) *
      PowerSeries.coeff m (negLogOneSubSeries ^ n)
  have hE_coeff : ∀ m, PowerSeries.coeff m E =
      ∑ n ∈ range (m + 1), ((M : ℝ) ^ n / (n.factorial : ℝ)) *
        PowerSeries.coeff m (negLogOneSubSeries ^ n) := fun m ↦ PowerSeries.coeff_mk m _
  have hpow_zero : ∀ n m, m < n → PowerSeries.coeff m (negLogOneSubSeries ^ n) = 0 := by
    intro n m hmn
    rw [coeff_negLogOneSubSeries_pow, Nat.stirlingFirst_eq_zero_of_lt hmn]
    simp
  have hE_trunc : ∀ N m, m ≤ N → PowerSeries.coeff m E =
      PowerSeries.coeff m (∑ n ∈ range (N + 1),
        ((M : ℝ) ^ n / (n.factorial : ℝ)) • negLogOneSubSeries ^ n) := by
    intro N m hm
    rw [hE_coeff, map_sum]
    simp only [map_smul, smul_eq_mul]
    refine sum_subset (fun x hx ↦ mem_range.mpr (by rw [mem_range] at hx; omega)) fun n _ hn ↦ ?_
    have hlt : m < n := by
      simp only [mem_range, not_lt] at hn
      omega
    rw [hpow_zero n m hlt, mul_zero]
  have hE_rec : ∀ m, PowerSeries.coeff (m + 1) E * ((m : ℝ) + 1) =
      ((M : ℝ) + (m : ℝ)) * PowerSeries.coeff m E := by
    intro m
    let S : PowerSeries ℝ := ∑ n ∈ range (m + 2),
      ((M : ℝ) ^ n / (n.factorial : ℝ)) • negLogOneSubSeries ^ n
    have hS_deriv :
        (1 - PowerSeries.X) * PowerSeries.derivative S =
          (M : ℝ) • (∑ n ∈ range (m + 1),
            ((M : ℝ) ^ n / (n.factorial : ℝ)) • negLogOneSubSeries ^ n) := by
      dsimp only [S]
      rw [map_sum, sum_range_succ']
      have h0 : PowerSeries.derivative
          (((M : ℝ) ^ 0 / ((0 : ℕ).factorial : ℝ)) • negLogOneSubSeries ^ 0) = 0 := by
        have hd : PowerSeries.derivative (negLogOneSubSeries ^ 0) = 0 := by
          rw [pow_zero]; exact PowerSeries.derivative_one
        rw [PowerSeries.derivative.map_smul, hd, smul_zero]
      rw [h0, add_zero, mul_sum, smul_sum]
      refine sum_congr rfl fun n _ ↦ ?_
      rw [PowerSeries.derivative.map_smul, mul_smul_comm, PowerSeries.derivative_pow,
        Nat.add_sub_cancel]
      have hstep :
          (1 - PowerSeries.X) *
            (((n + 1 : ℕ) : PowerSeries ℝ) * negLogOneSubSeries ^ n *
              PowerSeries.derivative negLogOneSubSeries) =
          ((n + 1 : ℕ) : ℝ) • negLogOneSubSeries ^ n := by
        calc
          (1 - PowerSeries.X) *
              (((n + 1 : ℕ) : PowerSeries ℝ) * negLogOneSubSeries ^ n *
                PowerSeries.derivative negLogOneSubSeries)
            = ((n + 1 : ℕ) : PowerSeries ℝ) * negLogOneSubSeries ^ n *
                ((1 - PowerSeries.X) * PowerSeries.derivative negLogOneSubSeries) := by ring
          _ = ((n + 1 : ℕ) : PowerSeries ℝ) * negLogOneSubSeries ^ n * 1 := by
                rw [one_sub_X_mul_derivative_negLogOneSubSeries]
          _ = ((n + 1 : ℕ) : ℝ) • negLogOneSubSeries ^ n := by
                rw [mul_one, Algebra.smul_def, map_natCast]
      rw [hstep, smul_smul, smul_smul]
      congr 1
      rw [pow_succ, Nat.factorial_succ]
      push_cast
      have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
      field_simp
    have hc := congrArg (PowerSeries.coeff m) hS_deriv
    rw [sub_mul, one_mul, map_sub, map_smul, PowerSeries.coeff_derivative] at hc
    have hxmul :
        PowerSeries.coeff m (PowerSeries.X * PowerSeries.derivative S) =
          PowerSeries.coeff m S * (m : ℝ) := by
      cases m with
      | zero => simp
      | succ m' =>
        rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
        push_cast
        rfl
    rw [hxmul] at hc
    have hSm1 : PowerSeries.coeff (m + 1) S = PowerSeries.coeff (m + 1) E :=
      (hE_trunc (m + 1) (m + 1) le_rfl).symm
    have hSm : PowerSeries.coeff m S = PowerSeries.coeff m E :=
      (hE_trunc (m + 1) m (Nat.le_succ m)).symm
    have hSm' : PowerSeries.coeff m (∑ n ∈ range (m + 1),
        ((M : ℝ) ^ n / (n.factorial : ℝ)) • negLogOneSubSeries ^ n) = PowerSeries.coeff m E :=
      (hE_trunc m m le_rfl).symm
    rw [hSm1, hSm, hSm'] at hc
    simp only [smul_eq_mul] at hc
    linarith
  suffices h : ∀ k, PowerSeries.coeff k E = (Nat.choose (M + k - 1) k : ℝ) by
    simpa [hE_coeff] using h k
  intro k
  induction k with
  | zero =>
    rw [hE_coeff]
    simp
  | succ k ih =>
    have hrec := hE_rec k
    rw [ih] at hrec
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    apply mul_right_cancel₀ hk1
    rw [hrec]
    have hchoose : (Nat.choose (M + (k + 1) - 1) (k + 1)) * (k + 1) =
        (M + k) * Nat.choose (M + k - 1) k := by
      have h1 : M + (k + 1) - 1 = (M + k - 1) + 1 := by omega
      have h2 : M + k - 1 + 1 = M + k := by omega
      rw [h1, ← Nat.add_one_mul_choose_eq (M + k - 1) k, h2]
    have hchooseR : ((Nat.choose (M + (k + 1) - 1) (k + 1) : ℝ)) * ((k : ℝ) + 1) =
        ((M : ℝ) + (k : ℝ)) * (Nat.choose (M + k - 1) k : ℝ) := by
      exact_mod_cast hchoose
    linarith

/-! ### Run Decomposition of Finite Words -/

/-- Run decomposition of a list into maximal consecutive equal runs `(g, c)` with `c ≥ 1`
and adjacent runs having distinct values. -/
def runDecomp {ι : Type*} [DecidableEq ι] : List ι → List (ι × ℕ)
  | [] => []
  | a :: rest =>
    match runDecomp rest with
    | [] => [(a, 1)]
    | (b, c) :: tl =>
      if a = b then (b, c + 1) :: tl
      else (a, 1) :: (b, c) :: tl

/-- Expand a list of `(value, multiplicity)` pairs back into the corresponding word. -/
def expandRuns {ι : Type*} : List (ι × ℕ) → List ι
  | [] => []
  | (g, c) :: tl => List.replicate c g ++ expandRuns tl

/-- Total length `∑ c_l` of a run list. -/
def runTotalLen {ι : Type*} (r : List (ι × ℕ)) : ℕ :=
  (r.map Prod.snd).sum

/-- Predicate asserting that a list of `(value, multiplicity)` pairs is a valid run decomposition:
every multiplicity is positive (`c_l ≥ 1`) and consecutive runs have distinct values
(`g_l ≠ g_{l+1}`). -/
def IsValidRunDecomp {ι : Type*} (r : List (ι × ℕ)) : Prop :=
  (∀ p ∈ r, 1 ≤ p.2) ∧ r.IsChain (fun a b ↦ a.1 ≠ b.1)

@[simp]
theorem runDecomp_nil {ι : Type*} [DecidableEq ι] : runDecomp ([] : List ι) = [] := by
  rfl

@[simp]
theorem expandRuns_nil {ι : Type*} : expandRuns ([] : List (ι × ℕ)) = [] := by
  rfl

@[simp]
theorem expandRuns_cons {ι : Type*} (g : ι) (c : ℕ) (tl : List (ι × ℕ)) :
    expandRuns ((g, c) :: tl) = List.replicate c g ++ expandRuns tl := by
  rfl

@[simp]
theorem runTotalLen_nil {ι : Type*} : runTotalLen ([] : List (ι × ℕ)) = 0 := by
  rfl

@[simp]
theorem runTotalLen_cons {ι : Type*} (g : ι) (c : ℕ) (tl : List (ι × ℕ)) :
    runTotalLen ((g, c) :: tl) = c + runTotalLen tl := by
  rfl

theorem length_expandRuns {ι : Type*} (r : List (ι × ℕ)) :
    (expandRuns r).length = runTotalLen r := by
  induction r with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨g, c⟩
    simp [ih]

/-- Sum of run multiplicities indexed over `Fin r.length` equals `runTotalLen r`. -/
theorem sum_get_snd_eq_runTotalLen {ι : Type*} (r : List (ι × ℕ)) :
    ∑ l : Fin r.length, (r.get l).2 = runTotalLen r := by
  unfold runTotalLen
  rw [← List.sum_ofFn]
  congr 1
  exact List.ext_getElem (by simp) fun i h1 h2 ↦ by simp

/-- `runTotalLen` of `List.ofFn f` equals the `Finset` sum of `(f i).2`. -/
theorem runTotalLen_ofFn {ι : Type*} {n : ℕ} (f : Fin n → ι × ℕ) :
    runTotalLen (List.ofFn f) = ∑ i : Fin n, (f i).2 := by
  rw [← sum_get_snd_eq_runTotalLen (List.ofFn f)]
  refine Fintype.sum_equiv (finCongr (List.length_ofFn (f := f))) _ _ fun l ↦ ?_
  simp only [List.get_eq_getElem, List.getElem_ofFn, finCongr_apply]
  rfl

/-- Positivity of every run multiplicity in a valid run decomposition. -/
theorem isValidRunDecomp_pos {ι : Type*} {r : List (ι × ℕ)} (hr : IsValidRunDecomp r) :
    ∀ p ∈ r, 1 ≤ p.2 :=
  hr.1

/-- Distinctness of consecutive run labels in a valid run decomposition. -/
theorem isValidRunDecomp_isChain {ι : Type*} {r : List (ι × ℕ)} (hr : IsValidRunDecomp r) :
    r.IsChain (fun a b ↦ a.1 ≠ b.1) :=
  hr.2

/-- Replacing run multiplicities in a valid run decomposition by positive lengths preserves
validity. -/
theorem isValidRunDecomp_ofFn_replace {ι : Type*} {r : List (ι × ℕ)}
    (hr : IsValidRunDecomp r) (c : Fin r.length → ℕ) (hc : ∀ l, 1 ≤ c l) :
    IsValidRunDecomp (List.ofFn fun l ↦ ((r.get l).1, c l)) := by
  refine ⟨?_, ?_⟩
  · intro p hp
    rw [List.mem_ofFn] at hp
    rcases hp with ⟨l, rfl⟩
    exact hc l
  · rw [List.isChain_iff_getElem]
    intro i hi
    simp only [List.length_ofFn] at hi
    simp only [List.getElem_ofFn, List.get_eq_getElem]
    exact (List.isChain_iff_getElem.mp hr.2) i hi

theorem isValidRunDecomp_nil {ι : Type*} : IsValidRunDecomp ([] : List (ι × ℕ)) := by
  exact ⟨by simp, List.IsChain.nil⟩

theorem isValidRunDecomp_singleton {ι : Type*} {g : ι} {c : ℕ} (hc : 1 ≤ c) :
    IsValidRunDecomp [(g, c)] := by
  refine ⟨?_, List.isChain_singleton _⟩
  intro p hp
  simp only [List.mem_singleton] at hp
  simpa [hp] using hc

theorem isValidRunDecomp_cons_iff {ι : Type*} {g : ι} {c : ℕ} {tl : List (ι × ℕ)} :
    IsValidRunDecomp ((g, c) :: tl) ↔
      1 ≤ c ∧ IsValidRunDecomp tl ∧ (∀ p ∈ tl.head?, g ≠ p.1) := by
  constructor
  · rintro ⟨hpos, hch⟩
    refine ⟨hpos _ List.mem_cons_self, ⟨fun p hp ↦ hpos p (List.mem_cons_of_mem _ hp), ?_⟩, ?_⟩
    · cases hch with
      | singleton => exact List.IsChain.nil
      | cons_cons _ htl => exact htl
    · intro p hp
      cases tl with
      | nil => simp at hp
      | cons q rest =>
        simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp
        subst hp
        cases hch with
        | cons_cons hne _ => exact hne
  · rintro ⟨hc, ⟨hpos, hch⟩, hhead⟩
    refine ⟨?_, ?_⟩
    · intro p hp
      rcases List.mem_cons.mp hp with rfl | hp'
      · exact hc
      · exact hpos p hp'
    · cases tl with
      | nil => exact List.isChain_singleton _
      | cons q rest =>
        exact List.IsChain.cons_cons (hhead q (by simp)) hch

theorem isValidRunDecomp_runDecomp {ι : Type*} [DecidableEq ι] (w : List ι) :
    IsValidRunDecomp (runDecomp w) := by
  induction w with
  | nil => exact isValidRunDecomp_nil
  | cons a rest ih =>
    simp only [runDecomp]
    cases h : runDecomp rest with
    | nil => exact isValidRunDecomp_singleton le_rfl
    | cons p tl =>
      rcases p with ⟨b, c⟩
      rw [h] at ih
      rcases isValidRunDecomp_cons_iff.mp ih with ⟨hc, htl, hhead⟩
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte]
        exact isValidRunDecomp_cons_iff.mpr ⟨by omega, htl, hhead⟩
      · simp only [hab, ↓reduceIte]
        exact isValidRunDecomp_cons_iff.mpr ⟨le_rfl, ih, fun q hq ↦ by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hq
          subst hq; exact hab⟩

theorem expandRuns_runDecomp {ι : Type*} [DecidableEq ι] (w : List ι) :
    expandRuns (runDecomp w) = w := by
  induction w with
  | nil => rfl
  | cons a rest ih =>
    simp only [runDecomp]
    cases h : runDecomp rest with
    | nil =>
      rw [h] at ih
      simp [expandRuns, ← ih]
    | cons p tl =>
      rcases p with ⟨b, c⟩
      rw [h] at ih
      by_cases hab : a = b
      · subst hab
        simp only [↓reduceIte, expandRuns_cons, List.replicate_succ, List.cons_append]
        simpa [expandRuns_cons] using congrArg (List.cons a) ih
      · simp only [hab, ↓reduceIte, expandRuns_cons, List.replicate_one, List.singleton_append]
        simpa [expandRuns_cons] using congrArg (List.cons a) ih

theorem runTotalLen_runDecomp {ι : Type*} [DecidableEq ι] (w : List ι) :
    runTotalLen (runDecomp w) = w.length := by
  rw [← length_expandRuns, expandRuns_runDecomp]

theorem runDecomp_replicate_append {ι : Type*} [DecidableEq ι] (g : ι) :
    ∀ (c : ℕ), 1 ≤ c → ∀ (w : List ι), (∀ p ∈ (runDecomp w).head?, g ≠ p.1) →
      runDecomp (List.replicate c g ++ w) = (g, c) :: runDecomp w := by
  intro c
  induction c with
  | zero => intro hc; omega
  | succ c ih =>
    intro _ w hhead
    cases c with
    | zero =>
      rw [Nat.zero_add, List.replicate_one, List.singleton_append]
      simp only [runDecomp]
      cases h : runDecomp w with
      | nil => rfl
      | cons p tl =>
        rcases p with ⟨b, d⟩
        have hne : g ≠ b := hhead (b, d) (by simp [h])
        exact ite_eq_right_iff.mpr fun hab ↦ (hne hab).elim
    | succ c' =>
      rw [List.replicate_succ, List.cons_append]
      simp only [runDecomp]
      rw [ih (Nat.succ_le_succ (Nat.zero_le c')) w hhead]
      exact ite_eq_left_iff.mpr fun hne ↦ (hne rfl).elim

theorem runDecomp_expandRuns {ι : Type*} [DecidableEq ι] {r : List (ι × ℕ)}
    (hr : IsValidRunDecomp r) : runDecomp (expandRuns r) = r := by
  induction r with
  | nil => rfl
  | cons p tl ih =>
    rcases p with ⟨g, c⟩
    rcases isValidRunDecomp_cons_iff.mp hr with ⟨hc, htl, hhead⟩
    rw [expandRuns_cons, runDecomp_replicate_append g c hc (expandRuns tl)]
    · rw [ih htl]
    · rw [ih htl]
      exact hhead

theorem runDecomp_eq_nil_iff {ι : Type*} [DecidableEq ι] (w : List ι) :
    runDecomp w = [] ↔ w = [] := by
  constructor
  · intro h
    have := expandRuns_runDecomp w
    rw [h, expandRuns_nil] at this
    exact this.symm
  · rintro rfl; rfl

theorem runDecomp_length_le {ι : Type*} [DecidableEq ι] (w : List ι) :
    (runDecomp w).length ≤ w.length := by
  have hlen : runTotalLen (runDecomp w) = w.length := runTotalLen_runDecomp w
  have hvalid := (isValidRunDecomp_runDecomp w).1
  rw [← hlen]
  unfold runTotalLen
  generalize runDecomp w = r at hvalid ⊢
  induction r with
  | nil => simp
  | cons p tl ih =>
    simp only [List.length_cons, List.map_cons, List.sum_cons]
    have hp : 1 ≤ p.2 := hvalid p List.mem_cons_self
    have htl : tl.length ≤ (tl.map Prod.snd).sum :=
      ih fun q hq ↦ hvalid q (List.mem_cons_of_mem _ hq)
    omega

theorem runDecomp_replicate {ι : Type*} [DecidableEq ι] (g : ι) {c : ℕ} (hc : 1 ≤ c) :
    runDecomp (List.replicate c g) = [(g, c)] := by
  have h := runDecomp_replicate_append g c hc [] (by simp)
  simpa using h

/-- Word `List.ofFn α` associated to an index tuple `α : Fin M → ι`. -/
def wordOfFn {ι : Type*} {M : ℕ} (α : Fin M → ι) : List ι :=
  List.ofFn α

/-- Run decomposition of an index tuple `α : Fin M → ι`. -/
def runDecompFn {ι : Type*} [DecidableEq ι] {M : ℕ} (α : Fin M → ι) : List (ι × ℕ) :=
  runDecomp (wordOfFn α)

theorem length_wordOfFn {ι : Type*} {M : ℕ} (α : Fin M → ι) :
    (wordOfFn α).length = M :=
  List.length_ofFn

theorem runTotalLen_runDecompFn {ι : Type*} [DecidableEq ι] {M : ℕ} (α : Fin M → ι) :
    runTotalLen (runDecompFn α) = M := by
  rw [runDecompFn, runTotalLen_runDecomp, length_wordOfFn]

theorem isValidRunDecomp_runDecompFn {ι : Type*} [DecidableEq ι] {M : ℕ} (α : Fin M → ι) :
    IsValidRunDecomp (runDecompFn α) :=
  isValidRunDecomp_runDecomp _

theorem expandRuns_runDecompFn {ι : Type*} [DecidableEq ι] {M : ℕ} (α : Fin M → ι) :
    expandRuns (runDecompFn α) = wordOfFn α :=
  expandRuns_runDecomp (wordOfFn α)

theorem wordOfFn_zero {ι : Type*} (α : Fin 0 → ι) : wordOfFn α = [] := by
  simp [wordOfFn]

theorem wordOfFn_snoc {ι : Type*} {n : ℕ} (δ : Fin n → ι) (g : ι) :
    wordOfFn (Fin.snoc δ g) = wordOfFn δ ++ [g] := by
  unfold wordOfFn
  apply List.ext_getElem
  · simp
  · intro i h1 h2
    simp only [List.getElem_ofFn, List.getElem_append, List.length_ofFn]
    split_ifs with hi
    · simp [Fin.snoc, hi]
    · have heq : i = n := by
        simp only [List.length_ofFn] at h1
        omega
      subst heq
      simp [Fin.snoc]

theorem getElem_wordOfFn {ι : Type*} {M : ℕ} (α : Fin M → ι) (i : ℕ)
    (hi : i < (wordOfFn α).length) :
    (wordOfFn α)[i]'hi = α ⟨i, by simpa [length_wordOfFn] using hi⟩ := by
  simp [wordOfFn]

theorem wordOfFn_eq_iff {ι : Type*} {M : ℕ} {α β : Fin M → ι} :
    wordOfFn α = wordOfFn β ↔ α = β := by
  constructor
  · intro h
    ext i
    have h1 := congrArg (fun l ↦ l[i.1]?) h
    simpa [wordOfFn] using h1
  · rintro rfl; rfl

theorem runDecompFn_eq_runDecomp {ι : Type*} [DecidableEq ι] {M : ℕ} (α : Fin M → ι) :
    runDecompFn α = runDecomp (wordOfFn α) := by
  rfl

/-! ### Run Polynomials, Falling-Factorial Pairing, and Closed-Form `q_M` -/

/-- Run polynomial `a_c(μ, z) = (1 / c!) ∑_{b=1}^c s(c, b) * b! * μ^b * z^(c - b)`
(`main.tex:422`, Eq. `eq:a_poly`). -/
noncomputable def runPoly (c : ℕ) (μ : ℝ) : Polynomial ℝ :=
  (1 / (c.factorial : ℝ)) •
    ∑ b ∈ Icc 1 c,
      Polynomial.C ((signedStirlingFirst c b : ℝ) * (b.factorial : ℝ) * μ ^ b) *
        Polynomial.X ^ (c - b)

/-- Linear functional `⟨·⟩_M : ℝ[z] →ₗ[ℝ] ℝ` sending `z^D ↦ M^{\underline{D}} / M^D`
(`main.tex:424`, Eq. `eq:a_poly`). -/
noncomputable def fallingPairing (M : ℕ) : Polynomial ℝ →ₗ[ℝ] ℝ where
  toFun p := p.sum fun D a ↦ a * ((M.descFactorial D : ℝ) / (M : ℝ) ^ D)
  map_add' p q := by
    let f : ℕ → ℝ → ℝ := fun D a ↦ a * ((M.descFactorial D : ℝ) / (M : ℝ) ^ D)
    have hf0 : ∀ D, f D 0 = 0 := fun D ↦ zero_mul _
    change (p + q).sum f = p.sum f + q.sum f
    rw [Polynomial.sum_def, Polynomial.sum_def, Polynomial.sum_def]
    have h1 : ∑ i ∈ (p + q).support, f i ((p + q).coeff i) =
        ∑ i ∈ p.support ∪ q.support, f i ((p + q).coeff i) :=
      sum_subset Polynomial.support_add fun i _ hi ↦ by
        rw [Polynomial.notMem_support_iff.mp hi, hf0]
    have h2 : ∑ i ∈ p.support, f i (p.coeff i) =
        ∑ i ∈ p.support ∪ q.support, f i (p.coeff i) :=
      sum_subset subset_union_left fun i _ hi ↦ by
        rw [Polynomial.notMem_support_iff.mp hi, hf0]
    have h3 : ∑ i ∈ q.support, f i (q.coeff i) =
        ∑ i ∈ p.support ∪ q.support, f i (q.coeff i) :=
      sum_subset subset_union_right fun i _ hi ↦ by
        rw [Polynomial.notMem_support_iff.mp hi, hf0]
    rw [h1, h2, h3, ← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ ?_
    simp only [f, Polynomial.coeff_add, add_mul]
  map_smul' r p := by
    rw [RingHom.id_apply, smul_eq_mul, Polynomial.sum_def, Polynomial.sum_def, mul_sum]
    have hsub : (r • p).support ⊆ p.support := Polynomial.support_smul r p
    rw [sum_subset hsub]
    · refine sum_congr rfl fun i _ ↦ ?_
      change (r * p.coeff i) * _ = _
      ring
    · intro i _ hi
      rw [Polynomial.notMem_support_iff] at hi
      rw [hi, zero_mul]

theorem fallingPairing_apply (M : ℕ) (p : Polynomial ℝ) :
    fallingPairing M p =
      p.sum fun D a ↦ a * ((M.descFactorial D : ℝ) / (M : ℝ) ^ D) := by
  rfl

theorem fallingPairing_C_mul_X_pow (M D : ℕ) (a : ℝ) :
    fallingPairing M (Polynomial.C a * Polynomial.X ^ D) =
      a * ((M.descFactorial D : ℝ) / (M : ℝ) ^ D) := by
  rw [fallingPairing_apply, Polynomial.C_mul_X_pow_eq_monomial, Polynomial.sum_monomial_index]
  simp

theorem fallingPairing_X_pow (M D : ℕ) :
    fallingPairing M (Polynomial.X ^ D) = (M.descFactorial D : ℝ) / (M : ℝ) ^ D := by
  simpa using fallingPairing_C_mul_X_pow M D 1

theorem fallingPairing_one (M : ℕ) : fallingPairing M 1 = 1 := by
  simpa using fallingPairing_X_pow M 0

theorem fallingPairing_X (M : ℕ) (hM : 1 ≤ M) : fallingPairing M Polynomial.X = 1 := by
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  simpa [Nat.descFactorial_one, hM0] using fallingPairing_X_pow M 1

theorem fallingPairing_X_sq (M : ℕ) (hM : 1 ≤ M) :
    fallingPairing M (Polynomial.X ^ 2) = ((M : ℝ) - 1) / (M : ℝ) := by
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  rw [fallingPairing_X_pow, Nat.descFactorial_succ, Nat.descFactorial_one]
  have h1 : ((M - 1 : ℕ) : ℝ) = (M : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) hM
  push_cast
  rw [h1]
  field_simp

/-- The PRHS quasi-probability weight of a run list `r = [(g_1, c_1), ..., (g_L, c_L)]`
at order `M` (`main.tex:159-162`, `416-418`, Eq. `eq:explicit`).
We sum over tuples `b : Fin r.length → ℕ` with `1 ≤ b l ≤ (r.get l).2`. -/
noncomputable def qWeightOfRuns {ι : Type*} (M : ℕ) (μ : ι → ℝ) (r : List (ι × ℕ)) : ℝ :=
  ∑ b ∈ Fintype.piFinset (fun l : Fin r.length ↦ Icc 1 (r.get l).2),
    let n := ∑ l : Fin r.length, b l
    ((M : ℝ) ^ n / (n.factorial : ℝ)) *
      ∏ l : Fin r.length,
        μ (r.get l).1 ^ (b l) *
          (((b l).factorial : ℝ) * (signedStirlingFirst (r.get l).2 (b l) : ℝ) /
            ((r.get l).2.factorial : ℝ))

/-- Unsigned majorant `\hat q` of `qWeightOfRuns` obtained by replacing `s(c_l, b_l)` with
the unsigned Stirling number `Nat.stirlingFirst c_l b_l` (`main.tex:630`). -/
noncomputable def qWeightAbsOfRuns {ι : Type*} (M : ℕ) (μ : ι → ℝ) (r : List (ι × ℕ)) : ℝ :=
  ∑ b ∈ Fintype.piFinset (fun l : Fin r.length ↦ Icc 1 (r.get l).2),
    let n := ∑ l : Fin r.length, b l
    ((M : ℝ) ^ n / (n.factorial : ℝ)) *
      ∏ l : Fin r.length,
        μ (r.get l).1 ^ (b l) *
          (((b l).factorial : ℝ) * (Nat.stirlingFirst (r.get l).2 (b l) : ℝ) /
            ((r.get l).2.factorial : ℝ))

/-- The order-`M` PRHS quasi-probability distribution `q_M : (Fin M → ι) → ℝ`
(`main.tex:159-162`, Eq. `eq:explicit`). -/
noncomputable def qDist {ι : Type*} [DecidableEq ι] (M : ℕ) (μ : ι → ℝ)
    (α : Fin M → ι) : ℝ :=
  qWeightOfRuns M μ (runDecompFn α)

/-- Unsigned majorant `\hat q_M : (Fin M → ι) → ℝ` used in Appendix B (`main.tex:630`). -/
noncomputable def qDistAbs {ι : Type*} [DecidableEq ι] (M : ℕ) (μ : ι → ℝ)
    (α : Fin M → ι) : ℝ :=
  qWeightAbsOfRuns M μ (runDecompFn α)

theorem qDist_eq_qWeightOfRuns {ι : Type*} [DecidableEq ι] (M : ℕ) (μ : ι → ℝ)
    (α : Fin M → ι) : qDist M μ α = qWeightOfRuns M μ (runDecompFn α) := by
  rfl

theorem qDistAbs_eq_qWeightAbsOfRuns {ι : Type*} [DecidableEq ι] (M : ℕ) (μ : ι → ℝ)
    (α : Fin M → ι) : qDistAbs M μ α = qWeightAbsOfRuns M μ (runDecompFn α) := by
  rfl

/-- Expansion formula for `qWeightOfRuns` as a sum over bounded run-multiplicity tuples. -/
theorem qWeightOfRuns_eq_sum {ι : Type*} (M : ℕ) (μ : ι → ℝ) (r : List (ι × ℕ)) :
    qWeightOfRuns M μ r =
      ∑ b ∈ Fintype.piFinset (fun l : Fin r.length ↦ Icc 1 (r.get l).2),
        ((M : ℝ) ^ (∑ l : Fin r.length, b l) / ((∑ l : Fin r.length, b l).factorial : ℝ)) *
          ∏ l : Fin r.length,
            μ (r.get l).1 ^ (b l) *
              (((b l).factorial : ℝ) * (signedStirlingFirst (r.get l).2 (b l) : ℝ) /
                ((r.get l).2.factorial : ℝ)) := by
  rfl

/-- Expansion formula for `qWeightAbsOfRuns` as a sum over bounded run-multiplicity tuples. -/
theorem qWeightAbsOfRuns_eq_sum {ι : Type*} (M : ℕ) (μ : ι → ℝ) (r : List (ι × ℕ)) :
    qWeightAbsOfRuns M μ r =
      ∑ b ∈ Fintype.piFinset (fun l : Fin r.length ↦ Icc 1 (r.get l).2),
        ((M : ℝ) ^ (∑ l : Fin r.length, b l) / ((∑ l : Fin r.length, b l).factorial : ℝ)) *
          ∏ l : Fin r.length,
            μ (r.get l).1 ^ (b l) *
              (((b l).factorial : ℝ) * (Nat.stirlingFirst (r.get l).2 (b l) : ℝ) /
                ((r.get l).2.factorial : ℝ)) := by
  rfl

/-- Termwise triangle inequality `|q(r)| ≤ \hat q(r)` whenever `μ ≥ 0` (`main.tex:630`). -/
theorem abs_qWeightOfRuns_le {ι : Type*} (M : ℕ) {μ : ι → ℝ} (hμ : ∀ γ, 0 ≤ μ γ)
    (r : List (ι × ℕ)) :
    |qWeightOfRuns M μ r| ≤ qWeightAbsOfRuns M μ r := by
  unfold qWeightOfRuns qWeightAbsOfRuns
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _ ↦ ?_)
  dsimp only
  rw [abs_mul, abs_of_nonneg (by positivity), abs_prod]
  refine mul_le_mul_of_nonneg_left (le_of_eq (prod_congr rfl fun l _ ↦ ?_)) (by positivity)
  rw [abs_mul, abs_div, abs_mul, abs_pow, abs_of_nonneg (hμ _),
    abs_of_nonneg (Nat.cast_nonneg ((b l).factorial)),
    abs_signedStirlingFirst, abs_of_nonneg (Nat.cast_nonneg ((r.get l).2.factorial))]

/-- Nonnegativity of `\hat q(r)` whenever `μ ≥ 0` (`main.tex:634`). -/
theorem qWeightAbsOfRuns_nonneg {ι : Type*} (M : ℕ) {μ : ι → ℝ} (hμ : ∀ γ, 0 ≤ μ γ)
    (r : List (ι × ℕ)) :
    0 ≤ qWeightAbsOfRuns M μ r := by
  unfold qWeightAbsOfRuns
  refine sum_nonneg fun b _ ↦ ?_
  dsimp only
  refine mul_nonneg (by positivity) (prod_nonneg fun l _ ↦ ?_)
  have h1 : 0 ≤ μ (r.get l).1 ^ b l := pow_nonneg (hμ _) _
  positivity

theorem abs_qDist_le {ι : Type*} [DecidableEq ι] (M : ℕ) {μ : ι → ℝ} (hμ : ∀ γ, 0 ≤ μ γ)
    (α : Fin M → ι) :
    |qDist M μ α| ≤ qDistAbs M μ α :=
  abs_qWeightOfRuns_le M hμ (runDecompFn α)

theorem qDistAbs_nonneg {ι : Type*} [DecidableEq ι] (M : ℕ) {μ : ι → ℝ} (hμ : ∀ γ, 0 ≤ μ γ)
    (α : Fin M → ι) :
    0 ≤ qDistAbs M μ α :=
  qWeightAbsOfRuns_nonneg M hμ (runDecompFn α)

/-! ### Explicit Small-Run Polynomials (`eq:a_list`) -/

theorem runPoly_one (μ : ℝ) : runPoly 1 μ = Polynomial.C μ := by
  unfold runPoly
  simp [Icc_self, signedStirlingFirst, Nat.stirlingFirst_self]

theorem runPoly_two (μ : ℝ) :
    runPoly 2 μ = Polynomial.C μ * (Polynomial.C μ - Polynomial.C (1 / 2 : ℝ) * Polynomial.X) := by
  unfold runPoly
  have hIcc : Icc 1 2 = {1, 2} := by decide
  rw [hIcc, sum_pair (by decide)]
  have hs21 : signedStirlingFirst 2 1 = -1 := by decide
  have hs22 : signedStirlingFirst 2 2 = 1 := by decide
  have hf1 : (1 : ℕ).factorial = 1 := rfl
  have hf2 : (2 : ℕ).factorial = 2 := rfl
  rw [hs21, hs22, hf1, hf2]
  ext n
  rcases n with _ | _ | n <;>
    simp [-map_mul, -map_pow, Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_C_mul] <;>
    ring

theorem runPoly_three (μ : ℝ) :
    runPoly 3 μ = Polynomial.C μ *
      (Polynomial.C (μ ^ 2) - Polynomial.C μ * Polynomial.X +
        Polynomial.C (1 / 3 : ℝ) * Polynomial.X ^ 2) := by
  unfold runPoly
  have hIcc : Icc 1 3 = {1, 2, 3} := by decide
  rw [hIcc, sum_insert (by decide), sum_pair (by decide)]
  have hs31 : signedStirlingFirst 3 1 = 2 := by decide
  have hs32 : signedStirlingFirst 3 2 = -3 := by decide
  have hs33 : signedStirlingFirst 3 3 = 1 := by decide
  have hf1 : (1 : ℕ).factorial = 1 := rfl
  have hf2 : (2 : ℕ).factorial = 2 := rfl
  have hf3 : (3 : ℕ).factorial = 6 := rfl
  rw [hs31, hs32, hs33, hf1, hf2, hf3]
  ext n
  rcases n with _ | _ | _ | n <;>
    simp [-map_mul, -map_pow, Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul] <;> ring

theorem runPoly_four (μ : ℝ) :
    runPoly 4 μ = Polynomial.C μ *
      (Polynomial.C (μ ^ 3) - Polynomial.C (3 / 2 : ℝ) * Polynomial.C (μ ^ 2) * Polynomial.X +
        Polynomial.C (11 / 12 : ℝ) * Polynomial.C μ * Polynomial.X ^ 2 -
        Polynomial.C (1 / 4 : ℝ) * Polynomial.X ^ 3) := by
  unfold runPoly
  have hIcc : Icc 1 4 = {1, 2, 3, 4} := by decide
  rw [hIcc, sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
  have hs41 : signedStirlingFirst 4 1 = -6 := by decide
  have hs42 : signedStirlingFirst 4 2 = 11 := by decide
  have hs43 : signedStirlingFirst 4 3 = -6 := by decide
  have hs44 : signedStirlingFirst 4 4 = 1 := by decide
  have hf1 : (1 : ℕ).factorial = 1 := rfl
  have hf2 : (2 : ℕ).factorial = 2 := rfl
  have hf3 : (3 : ℕ).factorial = 6 := rfl
  have hf4 : (4 : ℕ).factorial = 24 := rfl
  rw [hs41, hs42, hs43, hs44, hf1, hf2, hf3, hf4]
  ext n
  rcases n with _ | _ | _ | _ | n <;>
    simp [-map_mul, -map_pow, Polynomial.coeff_C, Polynomial.coeff_X, Polynomial.coeff_X_pow,
      Polynomial.coeff_C_mul, ← Polynomial.C_mul] <;> ring

/-! ### Theorem 1 (Pairing Equivalence, `eq:pairing`, `main.tex:428-430`, `528-544`) -/

private lemma descFactorial_mul_factorial_of_le {M n : ℕ} (hn : n ≤ M) :
    M.descFactorial (M - n) * n.factorial = M.factorial := by
  suffices ∀ k ≤ M, M.descFactorial k * (M - k).factorial = M.factorial by
    simpa [Nat.sub_sub_self hn] using this (M - n) (Nat.sub_le M n)
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, mul_comm (M - k), mul_assoc]
    have hsub : M - k = (M - (k + 1)) + 1 := by omega
    have hfac : (M - k) * (M - (k + 1)).factorial = (M - k).factorial := by
      conv_lhs => rw [hsub]
      rw [← Nat.factorial_succ, ← hsub]
    rw [hfac]
    exact ih (by omega)

/-- Product of run polynomials expands as a sum over tuples `b_1, ..., b_L` (`main.tex:530-533`). -/
theorem prod_runPoly_eq {ι : Type*} (μ : ι → ℝ) (r : List (ι × ℕ)) :
    (∏ l : Fin r.length, runPoly (r.get l).2 (μ (r.get l).1)) =
      ∑ b ∈ Fintype.piFinset (fun l : Fin r.length ↦ Icc 1 (r.get l).2),
        Polynomial.C (∏ l : Fin r.length,
          μ (r.get l).1 ^ (b l) *
            (((b l).factorial : ℝ) * (signedStirlingFirst (r.get l).2 (b l) : ℝ) /
              ((r.get l).2.factorial : ℝ))) *
          Polynomial.X ^ (runTotalLen r - ∑ l : Fin r.length, b l) := by
  have hpoly : ∀ l : Fin r.length,
      runPoly (r.get l).2 (μ (r.get l).1) =
        ∑ b ∈ Icc 1 (r.get l).2,
          Polynomial.C (μ (r.get l).1 ^ b *
            ((b.factorial : ℝ) * (signedStirlingFirst (r.get l).2 b : ℝ) /
              ((r.get l).2.factorial : ℝ))) *
            Polynomial.X ^ ((r.get l).2 - b) := by
    intro l
    unfold runPoly
    rw [smul_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [← Polynomial.C_mul', ← mul_assoc, ← Polynomial.C_mul]
    congr 2
    ring
  conv_lhs =>
    arg 2; ext l; rw [hpoly l]
  rw [Finset.prod_univ_sum]
  refine sum_congr rfl fun b hb ↦ ?_
  rw [prod_mul_distrib, ← map_prod, prod_pow_eq_pow_sum]
  congr 2
  have hle : ∀ l : Fin r.length, b l ≤ (r.get l).2 := fun l ↦
    (mem_Icc.mp (Fintype.mem_piFinset.mp hb l)).2
  have hsum_len : (∑ l : Fin r.length, (r.get l).2) = runTotalLen r := by
    unfold runTotalLen
    rw [← List.sum_ofFn]
    congr 1
    exact List.ext_getElem (by simp) fun i h1 h2 ↦ by simp
  rw [← hsum_len]
  have hsub :
      (∑ l : Fin r.length, ((r.get l).2 - b l)) + ∑ l : Fin r.length, b l =
        ∑ l : Fin r.length, (r.get l).2 := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun l _ ↦ Nat.sub_add_cancel (hle l)
  omega

/-- Equivalence between the explicit sum form (`eq:explicit`) and the polynomial pairing form
(`eq:pairing`) of Theorem 1 (`thm:closed_form`, `main.tex:428-430`, `528-544`). -/
theorem qWeightOfRuns_eq_pairing {ι : Type*} {M : ℕ} (hM : 1 ≤ M) (μ : ι → ℝ)
    (r : List (ι × ℕ)) (hr : runTotalLen r = M) :
    qWeightOfRuns M μ r =
      ((M : ℝ) ^ M / (M.factorial : ℝ)) *
        fallingPairing M (∏ l : Fin r.length, runPoly (r.get l).2 (μ (r.get l).1)) := by
  rw [prod_runPoly_eq, map_sum, mul_sum]
  unfold qWeightOfRuns
  refine sum_congr rfl fun b hb ↦ ?_
  dsimp only
  rw [hr, fallingPairing_C_mul_X_pow]
  have hn_le : (∑ l : Fin r.length, b l) ≤ M := by
    rw [← hr]
    have hsum_len : (∑ l : Fin r.length, (r.get l).2) = runTotalLen r := by
      unfold runTotalLen
      rw [← List.sum_ofFn]
      congr 1
      exact List.ext_getElem (by simp) fun i h1 h2 ↦ by simp
    rw [← hsum_len]
    exact sum_le_sum fun l _ ↦ (mem_Icc.mp (Fintype.mem_piFinset.mp hb l)).2
  set n := ∑ l : Fin r.length, b l
  have hdesc : (M.descFactorial (M - n) : ℝ) * (n.factorial : ℝ) = (M.factorial : ℝ) := by
    exact_mod_cast descFactorial_mul_factorial_of_le hn_le
  have hM0 : (M : ℝ) ≠ 0 := by positivity
  have hMf : (M.factorial : ℝ) ≠ 0 := by positivity
  have hnf : (n.factorial : ℝ) ≠ 0 := by positivity
  have hpow : (M : ℝ) ^ (M - n) * (M : ℝ) ^ n = (M : ℝ) ^ M := by
    rw [← pow_add, Nat.sub_add_cancel hn_le]
  have hcoeff :
      ((M : ℝ) ^ n / (n.factorial : ℝ)) =
        ((M : ℝ) ^ M / (M.factorial : ℝ)) *
          ((M.descFactorial (M - n) : ℝ) / (M : ℝ) ^ (M - n)) := by
    rw [← hdesc, ← hpow]
    have hMp : (M : ℝ) ^ (M - n) ≠ 0 := pow_ne_zero _ hM0
    have hdesc0 : (M.descFactorial (M - n) : ℝ) ≠ 0 := by
      intro hz
      rw [hz, zero_mul] at hdesc
      exact hMf hdesc.symm
    field_simp
  rw [hcoeff]
  ring

/-- Theorem 1 (pairing form, `main.tex:428-430`, Eq. `eq:pairing`) for words `α : Fin M → ι`. -/
theorem qDist_eq_pairing {ι : Type*} [DecidableEq ι] {M : ℕ} (hM : 1 ≤ M) (μ : ι → ℝ)
    (α : Fin M → ι) :
    qDist M μ α =
      ((M : ℝ) ^ M / (M.factorial : ℝ)) *
        fallingPairing M
          (∏ l : Fin (runDecompFn α).length,
            runPoly ((runDecompFn α).get l).2 (μ ((runDecompFn α).get l).1)) :=
  qWeightOfRuns_eq_pairing hM μ (runDecompFn α) (runTotalLen_runDecompFn α)

/-! ### Special Cases (`main.tex:167, 442`) -/

/-- For `M = 1`, PRHS reduces identically to Campbell's qDrift distribution (`main.tex:167`). -/
theorem qDist_one {ι : Type*} [DecidableEq ι] (μ : ι → ℝ) (α : Fin 1 → ι) :
    qDist 1 μ α = μ (α 0) := by
  rw [qDist_eq_pairing le_rfl]
  have hword : wordOfFn α = [α 0] := by
    simp [wordOfFn, List.ofFn_succ]
  have hrun : runDecompFn α = [(α 0, 1)] := by
    simp [runDecompFn, hword, runDecomp]
  rw [hrun]
  simp only [List.length_singleton, Fin.prod_univ_one, List.get_eq_getElem, Fin.val_zero,
    List.getElem_cons_zero, runPoly_one]
  have hC : Polynomial.C (μ (α 0)) = Polynomial.C (μ (α 0)) * Polynomial.X ^ 0 := by simp
  rw [hC, fallingPairing_C_mul_X_pow]
  simp

/-- For a constant (all-equal) word `(γ, ..., γ)` of length `M ≥ 1`, `q_M(γ, ..., γ)` equals
the generalized binomial coefficient `∏_{j=0}^{M-1} (M μ_γ - j) / M!` (`main.tex:442`). -/
theorem qDist_const {ι : Type*} [DecidableEq ι] {M : ℕ} (hM : 1 ≤ M) (μ : ι → ℝ) (γ : ι) :
    qDist M μ (fun _ ↦ γ) =
      (∏ j ∈ range M, ((M : ℝ) * μ γ - (j : ℝ))) / (M.factorial : ℝ) := by
  have hword : wordOfFn (fun _ : Fin M ↦ γ) = List.replicate M γ := by
    simp [wordOfFn]
  have hrun : runDecompFn (fun _ : Fin M ↦ γ) = [(γ, M)] := by
    rw [runDecompFn, hword, runDecomp_replicate γ hM]
  unfold qDist qWeightOfRuns
  rw [hrun]
  have hpi :
      Fintype.piFinset (fun l : Fin [(γ, M)].length ↦ Icc 1 ([(γ, M)].get l).2) =
        (Icc 1 M).image (fun b (_ : Fin 1) ↦ b) := by
    ext f
    simp only [Fintype.mem_piFinset, mem_image, mem_Icc]
    constructor
    · intro hf
      refine ⟨f 0, hf 0, ?_⟩
      ext i
      fin_cases i
      rfl
    · rintro ⟨b, hb, rfl⟩ i
      fin_cases i
      exact hb
  rw [hpi, sum_image (by intro a _ b _ h; exact congrFun h 0)]
  have hterm : ∀ b ∈ Icc 1 M,
      let n := ∑ l : Fin [(γ, M)].length, (fun (_ : Fin 1) ↦ b) l
      ((M : ℝ) ^ n / (n.factorial : ℝ)) *
        ∏ l : Fin [(γ, M)].length,
          μ ([(γ, M)].get l).1 ^ ((fun (_ : Fin 1) ↦ b) l) *
            ((((fun (_ : Fin 1) ↦ b) l).factorial : ℝ) *
              (signedStirlingFirst ([(γ, M)].get l).2 ((fun (_ : Fin 1) ↦ b) l) : ℝ) /
              (([(γ, M)].get l).2.factorial : ℝ)) =
      ((signedStirlingFirst M b : ℝ) * ((M : ℝ) * μ γ) ^ b) / (M.factorial : ℝ) := by
    intro b _
    dsimp only
    have hsum1 : (∑ _l : Fin [(γ, M)].length, b) = b := by simp
    have hprod1 :
        (∏ l : Fin [(γ, M)].length,
          μ ([(γ, M)].get l).1 ^ b *
            ((b.factorial : ℝ) * (signedStirlingFirst ([(γ, M)].get l).2 b : ℝ) /
              (([(γ, M)].get l).2.factorial : ℝ))) =
        μ γ ^ b * ((b.factorial : ℝ) * (signedStirlingFirst M b : ℝ) / (M.factorial : ℝ)) := by
      simp
    rw [hsum1, hprod1]
    have hbf : (b.factorial : ℝ) ≠ 0 := by positivity
    rw [mul_pow]
    field_simp
  rw [sum_congr rfl hterm, ← sum_div]
  congr 1
  have hpoly := congrArg (Polynomial.eval₂RingHom (Int.castRingHom ℝ) ((M : ℝ) * μ γ))
    (sum_signedStirlingFirst_mul_X_pow M)
  rw [map_sum, map_prod] at hpoly
  simp only [map_mul, map_pow, map_sub, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
    Polynomial.eval₂_X] at hpoly
  simp only [Int.coe_castRingHom, Int.cast_natCast] at hpoly
  rw [← hpoly, sum_range_succ']
  have hs0 : signedStirlingFirst M 0 = 0 := by
    cases M with
    | zero => omega
    | succ M' => exact signedStirlingFirst_succ_zero M'
  simp only [hs0, Int.cast_zero, zero_mul, add_zero]
  refine sum_bij (fun b _ ↦ b - 1) ?_ ?_ ?_ ?_
  · intro b hb; rw [mem_Icc] at hb; rw [mem_range]; omega
  · intro a ha b hb h; rw [mem_Icc] at ha hb; omega
  · intro b hb; rw [mem_range] at hb; exact ⟨b + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by simp⟩
  · intro b hb; rw [mem_Icc] at hb; rw [Nat.sub_add_cancel hb.1]

/-- For a no-repeat word (all adjacent entries distinct, so `L = M` and all `c_l = 1`),
`q_M(α) = (M^M / M!) ∏_{j=1}^M μ_{α_j}` (`main.tex:442`). -/
theorem qDist_no_repeat {ι : Type*} [DecidableEq ι] {M : ℕ} (hM : 1 ≤ M) (μ : ι → ℝ)
    (α : Fin M → ι) (hno : (runDecompFn α).length = M) :
    qDist M μ α = ((M : ℝ) ^ M / (M.factorial : ℝ)) * ∏ j : Fin M, μ (α j) := by
  have hall1 : ∀ l : Fin (runDecompFn α).length, ((runDecompFn α).get l).2 = 1 := by
    have hsum : ∑ l : Fin (runDecompFn α).length, ((runDecompFn α).get l).2 = M := by
      have h1 : ∑ l : Fin (runDecompFn α).length, ((runDecompFn α).get l).2 =
          runTotalLen (runDecompFn α) := by
        unfold runTotalLen
        rw [← List.sum_ofFn]
        congr 1
        exact List.ext_getElem (by simp) fun i h1 h2 ↦ by simp
      exact h1.trans (runTotalLen_runDecompFn α)
    have hge : ∀ l : Fin (runDecompFn α).length, 1 ≤ ((runDecompFn α).get l).2 := fun l ↦
      (isValidRunDecomp_runDecompFn α).1 _ (List.get_mem _ _)
    intro l
    by_contra hne
    have hgt : 2 ≤ ((runDecompFn α).get l).2 := by have := hge l; omega
    have hsum_gt : M < ∑ k : Fin (runDecompFn α).length, ((runDecompFn α).get k).2 := by
      have h1 : (∑ k ∈ univ.erase l, 1) + 2 ≤
          (∑ k ∈ univ.erase l, ((runDecompFn α).get k).2) + ((runDecompFn α).get l).2 :=
        add_le_add (sum_le_sum fun k _ ↦ hge k) hgt
      rw [sum_erase_add _ _ (mem_univ l)] at h1
      simp only [sum_const, card_erase_of_mem (mem_univ l), card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one, hno] at h1
      omega
    omega
  rw [qDist_eq_pairing hM]
  have hprod :
      (∏ l : Fin (runDecompFn α).length,
        runPoly ((runDecompFn α).get l).2 (μ ((runDecompFn α).get l).1)) =
      Polynomial.C (∏ j : Fin M, μ (α j)) := by
    have h1 : ∀ l : Fin (runDecompFn α).length,
        runPoly ((runDecompFn α).get l).2 (μ ((runDecompFn α).get l).1) =
          Polynomial.C (μ ((runDecompFn α).get l).1) := fun l ↦ by
      rw [hall1 l, runPoly_one]
    simp_rw [h1, ← map_prod]
    congr 1
    have hexp : expandRuns (runDecompFn α) = wordOfFn α := expandRuns_runDecomp _
    have hmap : (runDecompFn α).map Prod.fst = wordOfFn α := by
      rw [← hexp]
      have hall1' : ∀ p ∈ runDecompFn α, p.2 = 1 := fun p hp ↦ by
        obtain ⟨l, rfl⟩ := List.mem_iff_get.mp hp
        exact hall1 l
      generalize runDecompFn α = r at hall1' ⊢
      induction r with
      | nil => rfl
      | cons p tl ih =>
        rcases p with ⟨g, c⟩
        have hc : c = 1 := hall1' (g, c) List.mem_cons_self
        subst hc
        simp [expandRuns_cons, ih fun q hq ↦ hall1' q (List.mem_cons_of_mem _ hq)]
    have hlist : ((runDecompFn α).map (fun p ↦ μ p.1)).prod =
        ((wordOfFn α).map μ).prod := by
      change ((runDecompFn α).map (μ ∘ Prod.fst)).prod = _
      rw [← List.map_map, hmap]
    calc
      ∏ l : Fin (runDecompFn α).length, μ ((runDecompFn α).get l).1
        = ((runDecompFn α).map (fun p ↦ μ p.1)).prod := by
            rw [← List.prod_ofFn]; congr 1
            exact List.ext_getElem (by simp) fun i h1 h2 ↦ by simp
      _ = ((wordOfFn α).map μ).prod := hlist
      _ = ∏ j : Fin M, μ (α j) := by
            rw [wordOfFn, List.map_ofFn, List.prod_ofFn]
            rfl
  rw [hprod, show Polynomial.C (∏ j : Fin M, μ (α j)) =
      Polynomial.C (∏ j : Fin M, μ (α j)) * Polynomial.X ^ 0 by simp,
    fallingPairing_C_mul_X_pow]
  simp

end Papers.arxiv_2608_29756

end
