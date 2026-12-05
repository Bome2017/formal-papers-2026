module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "Order-3 pi-formulas,
   Apery-like kernels, and Clausen functoriality for Conservative Matrix Fields",
   arXiv:2604.09723, https://arxiv.org/abs/2604.09723. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_09723.InverseClassification

/-!
# Belyi Pullback Closure for the Domb Kernel

This module formalizes Section 4.7
of Alex Shvets, *Order-3 $\pi$-formulas, Apéry-like kernels, and Clausen functoriality for
Conservative Matrix Fields* (`arXiv:2604.09723`):

1. **Domb Belyi map and ramification (`\label{thm:domb-pullback}`(a))**:
   `dombBelyiMap` ($\phi(x) = 108 x^2 / (1 - 4x)^3$), `dombBelyiMap_deriv`,
   `dombBelyiMap_second_deriv`, `one_sub_dombBelyiMap`, and `dombBelyiMap_ramification`
   (ramification passport $[2 + 1, 2 + 1, 3]$ over $\{0, 1, \infty\}$).
2. **Heun differential equation (`\label{thm:domb-pullback}`(b))**:
   `invSqrtOneSubFourX` ($\sum_{m \ge 0} \binom{2m}{m} x^m$), `dombTwistedSeries`
   ($y(x) = (1 - 4x)^{-1/2} {}_2F_1(\tfrac{1}{6}, \tfrac{1}{3}; 1; \phi(x))$), and
   `dombTwistedSeries_heun_ode`
   ($x(1 - 4x)(1 - 16x) y'' + (1 - 30x + 128x^2) y' - 2(1 - 8x) y = 0$).
3. **Symmetric-square ODE and Domb generating function (`\label{thm:domb-pullback}`(c)–(d))**:
   `dombTwistedSeries_sq_ode`, `dombNumber_recurrence` (via an exact Gosper–Zeilberger
   telescoping certificate), `dombTwistedSeries_sq_eq_domb_gf` ($y(x)^2 = \sum_{n \ge 0} D_n x^n$),
   `dombNumber_first_eight` ($1, 4, 28, 256, 2716, 31504, 387136, 4951552$), and
   `dombTwistedSeries_sq_annihilates_second_pi_kernel`.

## Main declarations

- `dombBelyiMap`, `dombBelyiMap_deriv`, `dombBelyiMap_second_deriv`, `one_sub_dombBelyiMap`,
  `dombBelyiMap_ramification`.
- `invSqrtOneSubFourX`, `dombBelyiPowerSeries`, `dombTwistedSeries`,
  `dombTwistedSeries_heun_ode`, `dombTwistedSeries_sq_ode`, `dombNumber_recurrence`,
  `dombTwistedSeries_sq_eq_domb_gf`, `dombNumber_first_eight`,
  `dombTwistedSeries_sq_annihilates_second_pi_kernel`.

## Source correspondence

- `\label{thm:domb-pullback}`:
  `dombBelyiMap`, `dombBelyiMap_ramification`, `dombTwistedSeries_heun_ode`,
  `dombTwistedSeries_sq_ode`, `dombTwistedSeries_sq_eq_domb_gf`, `dombNumber_first_eight`,
  `dombTwistedSeries_sq_annihilates_second_pi_kernel`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_09723

noncomputable section

open Finset Polynomial
open scoped PowerSeries

/-! ### 1. Domb Belyi Map $\phi(x) = \frac{108x^2}{(1 - 4x)^3}$ (`\label{thm:domb-pullback}`(a)) -/

section DombBelyi

/-- Numerator polynomial $108 X^2 \in \mathbb{Q}[X]$ of the Domb Belyi map. -/
def dombBelyiNum : ℚ[X] := 108 * X ^ 2

/-- Denominator polynomial $(1 - 4 X)^3 \in \mathbb{Q}[X]$ of the Domb Belyi map. -/
def dombBelyiDen : ℚ[X] := (1 - 4 * X) ^ 3

/-- The degree-$3$ Belyi map $\phi(x) = \frac{108 x^2}{(1 - 4x)^3} \in \mathbb{Q}(X)$. -/
def dombBelyiMap : RatFunc ℚ := RatFunc.mk dombBelyiNum dombBelyiDen

/-- First derivative $\phi'(x) = \frac{216 x (1 + 2x)}{(1 - 4x)^4}$. -/
theorem dombBelyiMap_deriv :
    ratFuncDeriv dombBelyiMap =
      RatFunc.mk (216 * X * (1 + 2 * X)) ((1 - 4 * X) ^ 4) := by
  have hden : dombBelyiDen ≠ 0 := by
    intro h
    have := congrArg (Polynomial.eval 0) h
    norm_num [dombBelyiDen] at this
  have hden4 : ((1 - 4 * X : ℚ[X]) ^ 4) ≠ 0 := pow_ne_zero 4 (by
    intro h; have := congrArg (Polynomial.eval 0) h; norm_num at this)
  have hc2 : (Polynomial.C 2 : ℚ[X]) = 2 := rfl
  have hc3 : (Polynomial.C 3 : ℚ[X]) = 3 := rfl
  have hdp : Polynomial.derivative dombBelyiNum = 216 * X := by
    dsimp only [dombBelyiNum]
    simp only [Polynomial.derivative_mul, Polynomial.derivative_ofNat, zero_mul, zero_add,
      Polynomial.derivative_pow, Nat.cast_ofNat, hc2, Polynomial.derivative_X, mul_one]
    ring
  have hdq : Polynomial.derivative dombBelyiDen = -12 * (1 - 4 * X) ^ 2 := by
    dsimp only [dombBelyiDen]
    simp only [Polynomial.derivative_pow, Nat.cast_ofNat, hc3,
      Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_mul,
      Polynomial.derivative_ofNat, zero_mul, zero_add, Polynomial.derivative_X, mul_one]
    ring
  rw [dombBelyiMap, ratFuncDeriv_mk, hdp, hdq, RatFunc.mk_eq_div, RatFunc.mk_eq_div,
    div_eq_div_iff (RatFunc.algebraMap_ne_zero (pow_ne_zero 2 hden))
      (RatFunc.algebraMap_ne_zero hden4)]
  simp only [← map_mul]
  congr 1
  dsimp only [dombBelyiNum, dombBelyiDen]
  ring

/-- Second derivative $\phi''(x) = \frac{216(1 + 16x + 16x^2)}{(1 - 4x)^5}$. -/
theorem dombBelyiMap_second_deriv :
    ratFuncDeriv (ratFuncDeriv dombBelyiMap) =
      RatFunc.mk (216 * (1 + 16 * X + 16 * X ^ 2)) ((1 - 4 * X) ^ 5) := by
  have h14 : (1 - 4 * X : ℚ[X]) ≠ 0 := by
    intro h; have := congrArg (Polynomial.eval 0) h; norm_num at this
  have hc4 : (Polynomial.C 4 : ℚ[X]) = 4 := rfl
  have hdp : Polynomial.derivative (216 * X * (1 + 2 * X) : ℚ[X]) = 216 + 864 * X := by
    simp only [Polynomial.derivative_mul, Polynomial.derivative_ofNat, zero_mul, zero_add,
      Polynomial.derivative_X, mul_one, Polynomial.derivative_add, Polynomial.derivative_one]
    ring
  have hdq : Polynomial.derivative ((1 - 4 * X : ℚ[X]) ^ 4) = -16 * (1 - 4 * X) ^ 3 := by
    simp only [Polynomial.derivative_pow, Nat.cast_ofNat, hc4,
      Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_mul,
      Polynomial.derivative_ofNat, zero_mul, zero_add, Polynomial.derivative_X, mul_one]
    ring
  rw [dombBelyiMap_deriv, ratFuncDeriv_mk, hdp, hdq, RatFunc.mk_eq_div, RatFunc.mk_eq_div,
    div_eq_div_iff (RatFunc.algebraMap_ne_zero (pow_ne_zero 2 (pow_ne_zero 4 h14)))
      (RatFunc.algebraMap_ne_zero (pow_ne_zero 5 h14))]
  simp only [← map_mul]
  congr 1
  ring

/-- Ramification factorization $1 - \phi(x) = \frac{(1 + 2x)^2 (1 - 16x)}{(1 - 4x)^3}$
(`\label{thm:domb-pullback}`(a)). -/
theorem one_sub_dombBelyiMap :
    1 - dombBelyiMap =
      RatFunc.mk ((1 + 2 * X) ^ 2 * (1 - 16 * X)) ((1 - 4 * X) ^ 3) := by
  have hden : dombBelyiDen ≠ 0 := by
    intro h; have := congrArg (Polynomial.eval 0) h; norm_num [dombBelyiDen] at this
  rw [dombBelyiMap, RatFunc.mk_eq_div, RatFunc.mk_eq_div,
    one_sub_div (RatFunc.algebraMap_ne_zero hden)]
  congr 1
  simp only [← map_sub]
  congr 1
  dsimp only [dombBelyiNum, dombBelyiDen]
  ring

/-- **Theorem 4.10(a) (`\label{thm:domb-pullback}`(a))**:
$\phi(x) = \frac{108 x^2}{(1 - 4x)^3}$ is a degree-$3$ Belyi map ramified only over
$\{0, 1, \infty\}$ with ramification passport $[2 + 1, 2 + 1, 3]$:
1. Over $0$: double root at $x = 0$ and simple pole of $\phi$ at $\infty$ ($\deg Q - \deg P = 1$).
2. Over $1$: $Q(x) - P(x) = (1 + 2x)^2 (1 - 16x)$ (double root at $x = -\tfrac{1}{2}$ and
   simple root at $x = \tfrac{1}{16}$).
3. Over $\infty$: $Q(x) = (1 - 4x)^3$ (triple root at $x = \tfrac{1}{4}$).
4. Finite critical points: $216 x (1 + 2x) = 0 \iff x = 0 \lor x = -\tfrac{1}{2}$, with
   $\phi(0) = 0$ and $\phi(-\tfrac{1}{2}) = 1$. -/
theorem dombBelyiMap_ramification :
    dombBelyiNum = 108 * X ^ 2 ∧
      dombBelyiDen - dombBelyiNum = (1 + 2 * X) ^ 2 * (1 - 16 * X) ∧
      dombBelyiDen = (1 - 4 * X) ^ 3 ∧
      (∀ x : ℚ, 216 * x * (1 + 2 * x) = 0 ↔ x = 0 ∨ x = -(1 / 2)) ∧
      dombBelyiNum.eval 0 / dombBelyiDen.eval 0 = 0 ∧
      dombBelyiNum.eval (-(1 / 2)) / dombBelyiDen.eval (-(1 / 2)) = 1 := by
  refine ⟨rfl, ?_, rfl, ?_, ?_, ?_⟩
  · dsimp only [dombBelyiNum, dombBelyiDen]; ring
  · intro x
    constructor
    · intro h
      have h' : x * (2 * x + 1) = 0 := by linear_combination (1 / 216 : ℚ) * h
      rcases mul_eq_zero.mp h' with hx | hx2
      · exact Or.inl hx
      · exact Or.inr (by linear_combination (1 / 2 : ℚ) * hx2)
    · rintro (rfl | rfl) <;> norm_num
  · norm_num [dombBelyiNum, dombBelyiDen]
  · norm_num [dombBelyiNum, dombBelyiDen]

end DombBelyi

/-! ### 2. Heun Equation and Domb Generating Function (`\label{thm:domb-pullback}`(b)–(d)) -/

section DombHeun

private theorem deriv_mul' (a b : PowerSeries ℚ) :
    d⁄dX (a * b) = a * d⁄dX b + b * d⁄dX a := by
  rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]

private theorem deriv_C_mul' (c : ℚ) (a : PowerSeries ℚ) :
    d⁄dX (PowerSeries.C c * a) = PowerSeries.C c * d⁄dX a := by
  rw [deriv_mul', PowerSeries.derivative_C, mul_zero, add_zero]

private theorem deriv_four_X :
    d⁄dX (4 * PowerSeries.X : PowerSeries ℚ) = 4 := by
  have h4 : (4 : PowerSeries ℚ) = PowerSeries.C 4 := rfl
  rw [h4, deriv_C_mul', PowerSeries.derivative_X, mul_one]

private theorem choose_succ_right_mul (n k : ℕ) (hk : k + 1 ≤ n) :
    (Nat.choose n (k + 1) : ℚ) * ((k : ℚ) + 1) =
      ((n : ℚ) - (k : ℚ)) * (Nat.choose n k : ℚ) := by
  have h1 : (Nat.choose n (k + 1) : ℚ) * ((k : ℚ) + 1) =
      (Nat.choose n k : ℚ) * ((n - k : ℕ) : ℚ) := by
    exact_mod_cast Nat.choose_succ_right_eq n k
  rw [h1, Nat.cast_sub (by omega)]
  ring

private theorem choose_succ_left_mul (n k : ℕ) (hk : k ≤ n) :
    (Nat.choose (n + 1) k : ℚ) * ((n + 1 - k : ℕ) : ℚ) =
      ((n : ℚ) + 1) * (Nat.choose n k : ℚ) := by
  cases k with
  | zero =>
    simp
  | succ m =>
    have h1 : (Nat.choose n (m + 1) : ℚ) * ((m : ℚ) + 1) =
        ((n : ℚ) - (m : ℚ)) * (Nat.choose n m : ℚ) :=
      choose_succ_right_mul n m hk
    have h2 : (Nat.choose (n + 1) (m + 1) : ℚ) =
        (Nat.choose n m : ℚ) + (Nat.choose n (m + 1) : ℚ) := by
      exact_mod_cast Nat.choose_succ_succ n m
    have h3 : ((n + 1 - (m + 1) : ℕ) : ℚ) = (n : ℚ) - (m : ℚ) := by
      rw [show n + 1 - (m + 1) = n - m by omega, Nat.cast_sub (by omega)]
    rw [h2, h3]
    linear_combination -h1

private theorem centralBinom_succ_mul (m : ℕ) :
    (Nat.centralBinom (m + 1) : ℚ) * ((m : ℚ) + 1) =
      2 * (2 * (m : ℚ) + 1) * (Nat.centralBinom m : ℚ) := by
  have h1 : (Nat.choose (2 * m + 1) m : ℚ) * ((m : ℚ) + 1) =
      (2 * (m : ℚ) + 1) * (Nat.choose (2 * m) m : ℚ) := by
    have h := choose_succ_left_mul (2 * m) m (by omega)
    rw [show 2 * m + 1 - m = m + 1 by omega] at h
    push_cast at h
    linear_combination h
  have hsymm : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
    rw [← Nat.choose_symm (by omega : m + 1 ≤ 2 * m + 1)]
    congr 1
    omega
  have h4 : (Nat.centralBinom (m + 1) : ℚ) = 2 * (Nat.choose (2 * m + 1) m : ℚ) := by
    have hcb : Nat.centralBinom (m + 1) = Nat.choose (2 * m + 1 + 1) (m + 1) := by
      dsimp only [Nat.centralBinom]
      congr 1
    rw [hcb, Nat.choose_succ_succ, hsymm, Nat.cast_add]
    ring
  change (Nat.centralBinom (m + 1) : ℚ) * ((m : ℚ) + 1) =
    2 * (2 * (m : ℚ) + 1) * (Nat.choose (2 * m) m : ℚ)
  rw [h4]
  linear_combination 2 * h1

/-- Formal power series $(1 - 4X)^{-1/2} = \sum_{m \ge 0} \binom{2m}{m} X^m \in \mathbb{Q}\llbracket
X\rrbracket$. -/
def invSqrtOneSubFourX : PowerSeries ℚ :=
  PowerSeries.mk fun m ↦ (Nat.centralBinom m : ℚ)

/-- First-order ODE $(1 - 4X) \frac{\mathrm{d}}{\mathrm{d}X} (1 - 4X)^{-1/2} =
2 (1 - 4X)^{-1/2}$. -/
theorem invSqrtOneSubFourX_ode :
    (1 - 4 * PowerSeries.X) * d⁄dX invSqrtOneSubFourX = 2 * invSqrtOneSubFourX := by
  ext n
  rw [sub_mul, map_sub, one_mul, mul_assoc, PowerSeries.coeff_ofNat_mul,
    PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_derivative]
  cases n with
  | zero =>
    simp only [invSqrtOneSubFourX, PowerSeries.coeff_mk, Nat.cast_zero, zero_add, mul_one,
      PowerSeries.coeff_zero_X_mul, mul_zero, sub_zero]
    norm_num [Nat.centralBinom]
  | succ m =>
    rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
    simp only [invSqrtOneSubFourX, PowerSeries.coeff_mk, Nat.cast_add, Nat.cast_one]
    have hcb := centralBinom_succ_mul (m + 1)
    push_cast at hcb
    linear_combination hcb

/-- Algebraic square relation $((1 - 4X)^{-1/2})^2 (1 - 4X) = 1$ in
$\mathbb{Q}\llbracket X\rrbracket$. -/
theorem invSqrtOneSubFourX_sq :
    invSqrtOneSubFourX ^ 2 * (1 - 4 * PowerSeries.X) = 1 := by
  have hderiv : d⁄dX (invSqrtOneSubFourX ^ 2 * (1 - 4 * PowerSeries.X)) = 0 := by
    have hd1 : d⁄dX (invSqrtOneSubFourX ^ 2) =
        2 * invSqrtOneSubFourX * d⁄dX invSqrtOneSubFourX := by
      rw [sq, deriv_mul']; ring
    have hd2 : d⁄dX (1 - 4 * PowerSeries.X : PowerSeries ℚ) = -4 := by
      rw [map_sub, PowerSeries.derivative_one, deriv_four_X]
      ring
    rw [deriv_mul', hd1, hd2]
    have h1 := congrArg (2 * invSqrtOneSubFourX * ·) invSqrtOneSubFourX_ode
    linear_combination h1
  ext n
  cases n with
  | zero =>
    simp [sq, invSqrtOneSubFourX, PowerSeries.coeff_zero_eq_constantCoeff_apply]
  | succ m =>
    have hm := congrArg (PowerSeries.coeff m) hderiv
    rw [PowerSeries.coeff_derivative, map_zero] at hm
    simp only [PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte]
    have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hm).resolve_right hm1

/-- Taylor series expansion at $0$ of $\phi(x) = \frac{108 x^2}{(1 - 4x)^3}$ in
$\mathbb{Q}\llbracket X\rrbracket$. -/
def dombBelyiPowerSeries : PowerSeries ℚ :=
  108 * PowerSeries.X ^ 2 * invSqrtOneSubFourX ^ 6

theorem dombBelyiPowerSeries_mul_den :
    dombBelyiPowerSeries * (1 - 4 * PowerSeries.X) ^ 3 = 108 * PowerSeries.X ^ 2 := by
  dsimp only [dombBelyiPowerSeries]
  calc 108 * PowerSeries.X ^ 2 * invSqrtOneSubFourX ^ 6 * (1 - 4 * PowerSeries.X) ^ 3
      = 108 * PowerSeries.X ^ 2 * (invSqrtOneSubFourX ^ 2 * (1 - 4 * PowerSeries.X)) ^ 3 := by
        ring
    _ = 108 * PowerSeries.X ^ 2 := by rw [invSqrtOneSubFourX_sq]; ring

theorem dombBelyiPowerSeries_hasSubst : PowerSeries.HasSubst dombBelyiPowerSeries :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (by simp [dombBelyiPowerSeries])

theorem dombBelyiPowerSeries_deriv :
    d⁄dX dombBelyiPowerSeries =
      216 * PowerSeries.X * (1 + 2 * PowerSeries.X) * invSqrtOneSubFourX ^ 8 := by
  have hd : d⁄dX (dombBelyiPowerSeries * (1 - 4 * PowerSeries.X) ^ 3) =
      d⁄dX (108 * PowerSeries.X ^ 2 : PowerSeries ℚ) :=
    congrArg (d⁄dX) dombBelyiPowerSeries_mul_den
  have hd_rhs : d⁄dX (108 * PowerSeries.X ^ 2 : PowerSeries ℚ) = 216 * PowerSeries.X := by
    have h108 : (108 : PowerSeries ℚ) = PowerSeries.C 108 := rfl
    rw [h108, deriv_C_mul', PowerSeries.derivative_pow, ← h108]
    simp; ring
  have hd_q3 : d⁄dX ((1 - 4 * PowerSeries.X : PowerSeries ℚ) ^ 3) =
      -12 * (1 - 4 * PowerSeries.X) ^ 2 := by
    rw [PowerSeries.derivative_pow, map_sub, PowerSeries.derivative_one, deriv_four_X]
    simp; ring
  rw [deriv_mul', hd_q3, hd_rhs] at hd
  have hmul := congrArg (invSqrtOneSubFourX ^ 6 * ·) hd
  have hsq := invSqrtOneSubFourX_sq
  have h6 : invSqrtOneSubFourX ^ 6 = invSqrtOneSubFourX ^ 8 * (1 - 4 * PowerSeries.X) := by
    calc invSqrtOneSubFourX ^ 6
        = invSqrtOneSubFourX ^ 6 * (invSqrtOneSubFourX ^ 2 * (1 - 4 * PowerSeries.X)) := by
          rw [hsq, mul_one]
      _ = invSqrtOneSubFourX ^ 8 * (1 - 4 * PowerSeries.X) := by ring
  have hcalc : invSqrtOneSubFourX ^ 6 *
      (dombBelyiPowerSeries * (-12 * (1 - 4 * PowerSeries.X) ^ 2) +
        (1 - 4 * PowerSeries.X) ^ 3 * d⁄dX dombBelyiPowerSeries) -
      invSqrtOneSubFourX ^ 6 * (216 * PowerSeries.X) =
      (invSqrtOneSubFourX ^ 2 * (1 - 4 * PowerSeries.X)) ^ 3 * d⁄dX dombBelyiPowerSeries -
        1296 * PowerSeries.X ^ 2 * invSqrtOneSubFourX ^ 8 *
          (invSqrtOneSubFourX ^ 2 * (1 - 4 * PowerSeries.X)) ^ 2 -
        216 * PowerSeries.X * invSqrtOneSubFourX ^ 6 := by
    rw [show dombBelyiPowerSeries * (-12 * (1 - 4 * PowerSeries.X) ^ 2) =
      108 * PowerSeries.X ^ 2 * invSqrtOneSubFourX ^ 6 * (-12 * (1 - 4 * PowerSeries.X) ^ 2)
      from rfl]
    ring
  have hsub0 : invSqrtOneSubFourX ^ 6 *
      (dombBelyiPowerSeries * (-12 * (1 - 4 * PowerSeries.X) ^ 2) +
        (1 - 4 * PowerSeries.X) ^ 3 * d⁄dX dombBelyiPowerSeries) -
      invSqrtOneSubFourX ^ 6 * (216 * PowerSeries.X) = 0 := sub_eq_zero.mpr hmul
  rw [hcalc, hsq, h6] at hsub0
  linear_combination hsub0

theorem dombBelyiPowerSeries_second_deriv :
    d⁄dX (d⁄dX dombBelyiPowerSeries) =
      216 * (1 + 16 * PowerSeries.X + 16 * PowerSeries.X ^ 2) * invSqrtOneSubFourX ^ 10 := by
  have hd_lhs : d⁄dX (d⁄dX dombBelyiPowerSeries * (1 - 4 * PowerSeries.X) ^ 4) =
      d⁄dX (216 * PowerSeries.X * (1 + 2 * PowerSeries.X) : PowerSeries ℚ) := by
    congr 1
    rw [dombBelyiPowerSeries_deriv]
    calc 216 * PowerSeries.X * (1 + 2 * PowerSeries.X) * invSqrtOneSubFourX ^ 8 *
          (1 - 4 * PowerSeries.X) ^ 4
        = 216 * PowerSeries.X * (1 + 2 * PowerSeries.X) *
            (invSqrtOneSubFourX ^ 2 * (1 - 4 * PowerSeries.X)) ^ 4 := by ring
      _ = 216 * PowerSeries.X * (1 + 2 * PowerSeries.X) := by rw [invSqrtOneSubFourX_sq]; ring
  have hd_rhs : d⁄dX (216 * PowerSeries.X * (1 + 2 * PowerSeries.X) : PowerSeries ℚ) =
      216 + 864 * PowerSeries.X := by
    have h216 : (216 : PowerSeries ℚ) = PowerSeries.C 216 := rfl
    have h2 : (2 : PowerSeries ℚ) = PowerSeries.C 2 := rfl
    rw [deriv_mul', h216, deriv_C_mul', PowerSeries.derivative_X, map_add,
      PowerSeries.derivative_one, h2, deriv_C_mul', PowerSeries.derivative_X, ← h216, ← h2]
    ring
  have hd_q4 : d⁄dX ((1 - 4 * PowerSeries.X : PowerSeries ℚ) ^ 4) =
      -16 * (1 - 4 * PowerSeries.X) ^ 3 := by
    rw [PowerSeries.derivative_pow, map_sub, PowerSeries.derivative_one, deriv_four_X]
    simp; ring
  rw [deriv_mul', hd_q4, hd_rhs] at hd_lhs
  have hmul := congrArg (invSqrtOneSubFourX ^ 8 * ·) hd_lhs
  have hsq := invSqrtOneSubFourX_sq
  have h8 : invSqrtOneSubFourX ^ 8 = invSqrtOneSubFourX ^ 10 * (1 - 4 * PowerSeries.X) := by
    calc invSqrtOneSubFourX ^ 8
        = invSqrtOneSubFourX ^ 8 * (invSqrtOneSubFourX ^ 2 * (1 - 4 * PowerSeries.X)) := by
          rw [hsq, mul_one]
      _ = invSqrtOneSubFourX ^ 10 * (1 - 4 * PowerSeries.X) := by ring
  have hcalc : invSqrtOneSubFourX ^ 8 *
      (d⁄dX dombBelyiPowerSeries * (-16 * (1 - 4 * PowerSeries.X) ^ 3) +
        (1 - 4 * PowerSeries.X) ^ 4 * d⁄dX (d⁄dX dombBelyiPowerSeries)) -
      invSqrtOneSubFourX ^ 8 * (216 + 864 * PowerSeries.X) =
      (invSqrtOneSubFourX ^ 2 * (1 - 4 * PowerSeries.X)) ^ 4 *
          d⁄dX (d⁄dX dombBelyiPowerSeries) -
        3456 * PowerSeries.X * (1 + 2 * PowerSeries.X) * invSqrtOneSubFourX ^ 10 *
          (invSqrtOneSubFourX ^ 2 * (1 - 4 * PowerSeries.X)) ^ 3 -
        (216 + 864 * PowerSeries.X) * invSqrtOneSubFourX ^ 8 := by
    rw [show d⁄dX dombBelyiPowerSeries * (-16 * (1 - 4 * PowerSeries.X) ^ 3) =
      216 * PowerSeries.X * (1 + 2 * PowerSeries.X) * invSqrtOneSubFourX ^ 8 *
        (-16 * (1 - 4 * PowerSeries.X) ^ 3) by rw [dombBelyiPowerSeries_deriv]]
    ring
  have hsub0 : invSqrtOneSubFourX ^ 8 *
      (d⁄dX dombBelyiPowerSeries * (-16 * (1 - 4 * PowerSeries.X) ^ 3) +
        (1 - 4 * PowerSeries.X) ^ 4 * d⁄dX (d⁄dX dombBelyiPowerSeries)) -
      invSqrtOneSubFourX ^ 8 * (216 + 864 * PowerSeries.X) = 0 := sub_eq_zero.mpr hmul
  rw [hcalc, hsq, h8] at hsub0
  linear_combination hsub0

/-- The pulled-back twisted hypergeometric power series
$y(x) = \frac{1}{\sqrt{1 - 4x}} \, {}_2F_1(\tfrac{1}{6}, \tfrac{1}{3}; 1; \phi(x)) \in
\mathbb{Q}\llbracket X\rrbracket$. -/
def dombTwistedSeries : PowerSeries ℚ :=
  invSqrtOneSubFourX *
    PowerSeries.subst dombBelyiPowerSeries (formalHypergeometric2F1 (1 / 6 : ℚ) (1 / 3 : ℚ) 1)

/-- Helper: ordinary second-order Gauss ODE for $f(z) = {}_2F_1(\tfrac{1}{6}, \tfrac{1}{3}; 1; z)$:
$z(1 - z) f'' + (1 - \tfrac{3}{2} z) f' - \tfrac{1}{18} f = 0$. -/
private theorem gauss_1_6_1_3_ode :
    let f : PowerSeries ℚ := formalHypergeometric2F1 (1 / 6 : ℚ) (1 / 3 : ℚ) 1
    PowerSeries.X * (1 - PowerSeries.X) * d⁄dX (d⁄dX f) +
      (1 - PowerSeries.C (3 / 2 : ℚ) * PowerSeries.X) * d⁄dX f -
      PowerSeries.C (1 / 18 : ℚ) * f = 0 := by
  intro f
  have hθ := formalHypergeometric2F1_gauss_ode (1 / 6 : ℚ) (1 / 3 : ℚ) 1 (fun n ↦ by positivity)
  have hc1 : PowerSeries.C ((1 / 6 : ℚ) + (1 / 3 : ℚ)) = PowerSeries.C (1 / 2 : ℚ) := by
    norm_num
  have hc2 : PowerSeries.C ((1 / 6 : ℚ) * (1 / 3 : ℚ)) = PowerSeries.C (1 / 18 : ℚ) := by
    norm_num
  have hc0 : PowerSeries.C ((1 : ℚ) - 1) = 0 := by norm_num
  have h32 : PowerSeries.C (3 / 2 : ℚ) = 1 + PowerSeries.C (1 / 2 : ℚ) := by
    rw [← map_one PowerSeries.C, ← map_add]
    norm_num
  rw [hc1, hc2, hc0, sub_zero] at hθ
  have h1 : (1 - PowerSeries.X) * psTheta (psTheta f) -
      (PowerSeries.C (1 / 18 : ℚ) * PowerSeries.X * f +
        PowerSeries.C (1 / 2 : ℚ) * PowerSeries.X * psTheta f) =
      PowerSeries.X * (PowerSeries.X * (1 - PowerSeries.X) * d⁄dX (d⁄dX f) +
        (1 - PowerSeries.C (3 / 2 : ℚ) * PowerSeries.X) * d⁄dX f -
        PowerSeries.C (1 / 18 : ℚ) * f) := by
    rw [h32]
    simp only [psTheta_def]
    repeat rw [deriv_mul']
    simp only [PowerSeries.derivative_X]
    ring
  rw [sub_eq_zero.mpr hθ] at h1
  ext n
  have hn := congrArg (PowerSeries.coeff (n + 1)) h1.symm
  rw [PowerSeries.coeff_succ_X_mul, map_zero] at hn
  exact hn

/-- Helper: cancellation of a unit power series $U$ with `constantCoeff U ≠ 0` from
$U \cdot Y = 0$. -/
private theorem cancel_unit_left (U Y : PowerSeries ℚ) (hU : PowerSeries.constantCoeff U ≠ 0)
    (hUY : U * Y = 0) : Y = 0 := by
  ext n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have hn := congrArg (PowerSeries.coeff n) hUY
    rw [PowerSeries.coeff_mul, map_zero, Finset.sum_eq_single (0, n)] at hn
    · simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hn
      exact (mul_eq_zero.mp hn).resolve_left hU
    · intro p hp hne
      rw [Finset.mem_antidiagonal] at hp
      have hb : p.2 < n := by
        rcases Nat.eq_zero_or_pos p.1 with h0 | hpos
        · exfalso; apply hne; ext <;> [exact h0; omega]
        · omega
      rw [ih p.2 hb, map_zero, mul_zero]
    · intro hmem
      exfalso; apply hmem; simp

/-- **Theorem 4.10(b) (`\label{thm:domb-pullback}`(b))**:
$y(x) = \frac{1}{\sqrt{1 - 4x}}\,{}_2F_1(\tfrac{1}{6}, \tfrac{1}{3}; 1; \phi(x))$ satisfies the
Heun differential equation
$x(1 - 4x)(1 - 16x) y'' + (1 - 30x + 128x^2) y' - 2(1 - 8x) y = 0$. -/
theorem dombTwistedSeries_heun_ode :
    PowerSeries.X * (1 - 4 * PowerSeries.X) * (1 - 16 * PowerSeries.X) *
        d⁄dX (d⁄dX dombTwistedSeries) +
      (1 - 30 * PowerSeries.X + 128 * PowerSeries.X ^ 2) * d⁄dX dombTwistedSeries -
      2 * (1 - 8 * PowerSeries.X) * dombTwistedSeries = 0 := by
  let f : PowerSeries ℚ := formalHypergeometric2F1 (1 / 6 : ℚ) (1 / 3 : ℚ) 1
  let u : PowerSeries ℚ := dombBelyiPowerSeries
  let F : PowerSeries ℚ := PowerSeries.subst u f
  have hu : PowerSeries.HasSubst u := dombBelyiPowerSeries_hasSubst
  have hf_sub := congrArg (PowerSeries.substAlgHom hu) gauss_1_6_1_3_ode
  simp only [map_sub, map_add, map_mul, map_one, map_zero, PowerSeries.coe_substAlgHom,
    PowerSeries.subst_C, PowerSeries.subst_X hu] at hf_sub
  have hF1 : d⁄dX F = PowerSeries.subst u (d⁄dX f) * d⁄dX u := derivative_subst hu f
  have hF2 : d⁄dX (d⁄dX F) =
      PowerSeries.subst u (d⁄dX (d⁄dX f)) * (d⁄dX u) ^ 2 +
        PowerSeries.subst u (d⁄dX f) * d⁄dX (d⁄dX u) := by
    rw [hF1, deriv_mul', derivative_subst hu (d⁄dX f)]
    ring
  have hsq := invSqrtOneSubFourX_sq
  have hdu : d⁄dX u = 216 * PowerSeries.X * (1 + 2 * PowerSeries.X) * invSqrtOneSubFourX ^ 8 :=
    dombBelyiPowerSeries_deriv
  have hd2u : d⁄dX (d⁄dX u) =
      216 * (1 + 16 * PowerSeries.X + 16 * PowerSeries.X ^ 2) * invSqrtOneSubFourX ^ 10 :=
    dombBelyiPowerSeries_second_deriv
  have hF_scaled : 432 * PowerSeries.X * (1 + 2 * PowerSeries.X) ^ 2 *
      (PowerSeries.X * (1 - 4 * PowerSeries.X) ^ 2 * (1 - 16 * PowerSeries.X) *
          d⁄dX (d⁄dX F) +
        (1 - 4 * PowerSeries.X) * (64 * PowerSeries.X ^ 2 - 26 * PowerSeries.X + 1) * d⁄dX F -
        24 * PowerSeries.X * F) = 0 := by
    have hf_sub18 : 18 * u * (1 - u) * PowerSeries.subst u (d⁄dX (d⁄dX f)) +
        (18 - 27 * u) * PowerSeries.subst u (d⁄dX f) - F = 0 := by
      have h18 := congrArg (18 * ·) hf_sub
      have hc18 : (18 : PowerSeries ℚ) * MvPowerSeries.C (1 / 18 : ℚ) = 1 := by
        change PowerSeries.C 18 * PowerSeries.C (1 / 18 : ℚ) = 1
        rw [← map_mul]; norm_num
      have hc27 : (18 : PowerSeries ℚ) * MvPowerSeries.C (3 / 2 : ℚ) = 27 := by
        change PowerSeries.C 18 * PowerSeries.C (3 / 2 : ℚ) = PowerSeries.C 27
        rw [← map_mul]; norm_num
      have h18_exp : (18 : PowerSeries ℚ) *
          (u * (1 - u) * PowerSeries.subst u (d⁄dX (d⁄dX f)) +
            (1 - MvPowerSeries.C (3 / 2 : ℚ) * u) * PowerSeries.subst u (d⁄dX f) -
            MvPowerSeries.C (1 / 18 : ℚ) * F) =
          18 * u * (1 - u) * PowerSeries.subst u (d⁄dX (d⁄dX f)) +
            (18 - ((18 : PowerSeries ℚ) * MvPowerSeries.C (3 / 2 : ℚ)) * u) *
              PowerSeries.subst u (d⁄dX f) -
            ((18 : PowerSeries ℚ) * MvPowerSeries.C (1 / 18 : ℚ)) * F := by ring
      rw [mul_zero, h18_exp, hc18, hc27, one_mul] at h18
      exact h18
    have hu_val : u = 108 * PowerSeries.X ^ 2 * invSqrtOneSubFourX ^ 6 := rfl
    have hid : invSqrtOneSubFourX ^ 10 *
        (1944 * PowerSeries.X * (1 + 2 * PowerSeries.X) ^ 2 *
          (PowerSeries.X * (1 - 4 * PowerSeries.X) ^ 2 * (1 - 16 * PowerSeries.X) *
              d⁄dX (d⁄dX F) +
            (1 - 4 * PowerSeries.X) * (64 * PowerSeries.X ^ 2 - 26 * PowerSeries.X + 1) *
              d⁄dX F -
            24 * PowerSeries.X * F)) =
        46656 * PowerSeries.X ^ 2 * (1 + 2 * PowerSeries.X) ^ 2 * invSqrtOneSubFourX ^ 10 *
          (18 * u * (1 - u) * PowerSeries.subst u (d⁄dX (d⁄dX f)) +
            (18 - 27 * u) * PowerSeries.subst u (d⁄dX f) - F) +
        PowerSeries.subst u (d⁄dX (d⁄dX f)) * 90699264 * PowerSeries.X ^ 4 *
          (1 + 2 * PowerSeries.X) ^ 2 * invSqrtOneSubFourX ^ 16 *
          ((invSqrtOneSubFourX ^ 2 * (1 - 4 * PowerSeries.X)) ^ 3 - 1) +
        PowerSeries.subst u (d⁄dX f) * 839808 * PowerSeries.X ^ 2 *
          (1 + 2 * PowerSeries.X) ^ 2 * invSqrtOneSubFourX ^ 10 *
          ((invSqrtOneSubFourX ^ 2 * (1 - 4 * PowerSeries.X)) ^ 3 - 1) +
        PowerSeries.subst u (d⁄dX (d⁄dX f)) * 90699264 * PowerSeries.X ^ 4 *
          (1 + 2 * PowerSeries.X) ^ 4 * (1 - 16 * PowerSeries.X) * invSqrtOneSubFourX ^ 22 *
          ((invSqrtOneSubFourX ^ 2 * (1 - 4 * PowerSeries.X)) ^ 2 - 1) +
        PowerSeries.subst u (d⁄dX f) * 419904 * PowerSeries.X ^ 2 *
          (1 + 2 * PowerSeries.X) ^ 2 * (1 - 16 * PowerSeries.X) *
          (1 + 16 * PowerSeries.X + 16 * PowerSeries.X ^ 2) * invSqrtOneSubFourX ^ 16 *
          ((invSqrtOneSubFourX ^ 2 * (1 - 4 * PowerSeries.X)) ^ 2 - 1) +
        PowerSeries.subst u (d⁄dX f) * 419904 * PowerSeries.X ^ 2 *
          (1 + 2 * PowerSeries.X) ^ 3 * (64 * PowerSeries.X ^ 2 - 26 * PowerSeries.X + 1) *
          invSqrtOneSubFourX ^ 16 *
          (invSqrtOneSubFourX ^ 2 * (1 - 4 * PowerSeries.X) - 1) := by
      rw [hF2, hF1, hd2u, hdu]
      rw [show 46656 * PowerSeries.X ^ 2 * (1 + 2 * PowerSeries.X) ^ 2 * invSqrtOneSubFourX ^ 10 *
          (18 * u * (1 - u) * PowerSeries.subst u (d⁄dX (d⁄dX f)) +
            (18 - 27 * u) * PowerSeries.subst u (d⁄dX f) - F) =
          46656 * PowerSeries.X ^ 2 * (1 + 2 * PowerSeries.X) ^ 2 * invSqrtOneSubFourX ^ 10 *
            (18 * (108 * PowerSeries.X ^ 2 * invSqrtOneSubFourX ^ 6) *
              (1 - 108 * PowerSeries.X ^ 2 * invSqrtOneSubFourX ^ 6) *
              PowerSeries.subst u (d⁄dX (d⁄dX f)) +
              (18 - 27 * (108 * PowerSeries.X ^ 2 * invSqrtOneSubFourX ^ 6)) *
                PowerSeries.subst u (d⁄dX f) - F) by rw [← hu_val]]
      ring
    have h10_eq : invSqrtOneSubFourX ^ 10 *
        (1944 * PowerSeries.X * (1 + 2 * PowerSeries.X) ^ 2 *
          (PowerSeries.X * (1 - 4 * PowerSeries.X) ^ 2 * (1 - 16 * PowerSeries.X) *
              d⁄dX (d⁄dX F) +
            (1 - 4 * PowerSeries.X) * (64 * PowerSeries.X ^ 2 - 26 * PowerSeries.X + 1) *
              d⁄dX F -
            24 * PowerSeries.X * F)) = 0 := by
      rw [hid, hf_sub18, hsq]
      ring
    have hu10 : PowerSeries.constantCoeff (invSqrtOneSubFourX ^ 10) ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp [invSqrtOneSubFourX, Nat.centralBinom]
    have h1944 := cancel_unit_left (invSqrtOneSubFourX ^ 10) _ hu10 h10_eq
    have hc29 : PowerSeries.C (2 / 9 : ℚ) * (1944 : PowerSeries ℚ) = 432 := by
      change PowerSeries.C (2 / 9 : ℚ) * PowerSeries.C 1944 = PowerSeries.C 432
      rw [← map_mul]; norm_num
    have h432_eq : 432 * PowerSeries.X * (1 + 2 * PowerSeries.X) ^ 2 *
        (PowerSeries.X * (1 - 4 * PowerSeries.X) ^ 2 * (1 - 16 * PowerSeries.X) *
            d⁄dX (d⁄dX F) +
          (1 - 4 * PowerSeries.X) * (64 * PowerSeries.X ^ 2 - 26 * PowerSeries.X + 1) * d⁄dX F -
          24 * PowerSeries.X * F) =
        PowerSeries.C (2 / 9 : ℚ) *
          (1944 * PowerSeries.X * (1 + 2 * PowerSeries.X) ^ 2 *
            (PowerSeries.X * (1 - 4 * PowerSeries.X) ^ 2 * (1 - 16 * PowerSeries.X) *
                d⁄dX (d⁄dX F) +
              (1 - 4 * PowerSeries.X) * (64 * PowerSeries.X ^ 2 - 26 * PowerSeries.X + 1) *
                d⁄dX F -
              24 * PowerSeries.X * F)) := by
      rw [← hc29]
      ring
    rw [h432_eq, h1944, mul_zero]
  have hF_ode : PowerSeries.X * (1 - 4 * PowerSeries.X) ^ 2 * (1 - 16 * PowerSeries.X) *
      d⁄dX (d⁄dX F) +
      (1 - 4 * PowerSeries.X) * (64 * PowerSeries.X ^ 2 - 26 * PowerSeries.X + 1) * d⁄dX F -
      24 * PowerSeries.X * F = 0 := by
    set E_F := PowerSeries.X * (1 - 4 * PowerSeries.X) ^ 2 * (1 - 16 * PowerSeries.X) *
        d⁄dX (d⁄dX F) +
      (1 - 4 * PowerSeries.X) * (64 * PowerSeries.X ^ 2 - 26 * PowerSeries.X + 1) * d⁄dX F -
      24 * PowerSeries.X * F
    have hX : PowerSeries.X * ((1 + 2 * PowerSeries.X) ^ 2 * E_F) = 0 := by
      ext m
      have hm := congrArg (PowerSeries.coeff m) hF_scaled
      have hre : 432 * PowerSeries.X * (1 + 2 * PowerSeries.X) ^ 2 * E_F =
          432 * (PowerSeries.X * ((1 + 2 * PowerSeries.X) ^ 2 * E_F)) := by ring
      rw [hre, PowerSeries.coeff_ofNat_mul, map_zero] at hm
      exact (mul_eq_zero.mp hm).resolve_left (by norm_num)
    have hE1 : (1 + 2 * PowerSeries.X) ^ 2 * E_F = 0 := by
      ext m
      have hm := congrArg (PowerSeries.coeff (m + 1)) hX
      rw [PowerSeries.coeff_succ_X_mul m ((1 + 2 * PowerSeries.X) ^ 2 * E_F), map_zero] at hm
      exact hm
    have hu1 : PowerSeries.constantCoeff ((1 + 2 * PowerSeries.X) ^ 2 : PowerSeries ℚ) ≠ 0 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
      simp [sq]
    exact cancel_unit_left ((1 + 2 * PowerSeries.X) ^ 2) E_F hu1 hE1
  have hy_def : dombTwistedSeries = invSqrtOneSubFourX * F := rfl
  have hs_ode := invSqrtOneSubFourX_ode
  have hs_ode2 : (1 - 4 * PowerSeries.X) ^ 2 * d⁄dX (d⁄dX invSqrtOneSubFourX) =
      12 * invSqrtOneSubFourX := by
    have hd := congrArg (d⁄dX) hs_ode
    have hd1 : d⁄dX (1 - 4 * PowerSeries.X : PowerSeries ℚ) = -4 := by
      rw [map_sub, PowerSeries.derivative_one, deriv_four_X]
      ring
    have h2 : (2 : PowerSeries ℚ) = PowerSeries.C 2 := rfl
    rw [deriv_mul', hd1, h2, deriv_C_mul', ← h2] at hd
    have hmul := congrArg ((1 - 4 * PowerSeries.X) * ·) hd
    linear_combination hmul + 6 * hs_ode
  have hy1 : d⁄dX dombTwistedSeries =
      invSqrtOneSubFourX * d⁄dX F + d⁄dX invSqrtOneSubFourX * F := by
    rw [hy_def, deriv_mul']; ring
  have hy2 : d⁄dX (d⁄dX dombTwistedSeries) =
      invSqrtOneSubFourX * d⁄dX (d⁄dX F) +
        2 * d⁄dX invSqrtOneSubFourX * d⁄dX F +
        d⁄dX (d⁄dX invSqrtOneSubFourX) * F := by
    rw [hy1, map_add, deriv_mul', deriv_mul']; ring
  have h14_heun : (1 - 4 * PowerSeries.X) *
      (PowerSeries.X * (1 - 4 * PowerSeries.X) * (1 - 16 * PowerSeries.X) *
          d⁄dX (d⁄dX dombTwistedSeries) +
        (1 - 30 * PowerSeries.X + 128 * PowerSeries.X ^ 2) * d⁄dX dombTwistedSeries -
        2 * (1 - 8 * PowerSeries.X) * dombTwistedSeries) = 0 := by
    have hcalc : (1 - 4 * PowerSeries.X) *
        (PowerSeries.X * (1 - 4 * PowerSeries.X) * (1 - 16 * PowerSeries.X) *
            d⁄dX (d⁄dX dombTwistedSeries) +
          (1 - 30 * PowerSeries.X + 128 * PowerSeries.X ^ 2) * d⁄dX dombTwistedSeries -
          2 * (1 - 8 * PowerSeries.X) * dombTwistedSeries) =
        invSqrtOneSubFourX *
          (PowerSeries.X * (1 - 4 * PowerSeries.X) ^ 2 * (1 - 16 * PowerSeries.X) *
              d⁄dX (d⁄dX F) +
            (1 - 4 * PowerSeries.X) * (64 * PowerSeries.X ^ 2 - 26 * PowerSeries.X + 1) *
              d⁄dX F -
            24 * PowerSeries.X * F) +
        (2 * PowerSeries.X * (1 - 4 * PowerSeries.X) * (1 - 16 * PowerSeries.X) * d⁄dX F +
          (1 - 30 * PowerSeries.X + 128 * PowerSeries.X ^ 2) * F) *
          ((1 - 4 * PowerSeries.X) * d⁄dX invSqrtOneSubFourX - 2 * invSqrtOneSubFourX) +
        PowerSeries.X * (1 - 16 * PowerSeries.X) * F *
          ((1 - 4 * PowerSeries.X) ^ 2 * d⁄dX (d⁄dX invSqrtOneSubFourX) -
            12 * invSqrtOneSubFourX) := by
      rw [hy2, hy1, hy_def]
      ring
    rw [hcalc, hF_ode, sub_eq_zero.mpr hs_ode, sub_eq_zero.mpr hs_ode2]
    ring
  have hu14 : PowerSeries.constantCoeff (1 - 4 * PowerSeries.X : PowerSeries ℚ) ≠ 0 := by
    rw [map_sub, map_one, map_mul, PowerSeries.constantCoeff_X, mul_zero, sub_zero]
    exact one_ne_zero
  exact cancel_unit_left (1 - 4 * PowerSeries.X) _ hu14 h14_heun

/-- **Theorem 4.10(c), third-order Euler ODE**:
$G(x) = y(x)^2$ satisfies $\Sym^2$ of the Heun equation:
$\bigl[\theta_x^3 - 2x(2\theta_x + 1)(5\theta_x^2 + 5\theta_x + 2)
  + 64 x^2 (\theta_x + 1)^3\bigr] G = 0$. -/
theorem dombTwistedSeries_sq_ode :
    let G : PowerSeries ℚ := dombTwistedSeries ^ 2
    psTheta (psTheta (psTheta G)) -
      2 * PowerSeries.X *
        evalPsTheta ((2 * X + 1) * (5 * X ^ 2 + 5 * X + 2)) G +
      64 * PowerSeries.X ^ 2 * evalPsTheta ((X + 1) ^ 3) G = 0 := by
  intro G
  let y : PowerSeries ℚ := dombTwistedSeries
  have hy := dombTwistedSeries_heun_ode
  change PowerSeries.X * (1 - 4 * PowerSeries.X) * (1 - 16 * PowerSeries.X) *
      d⁄dX (d⁄dX y) +
    (1 - 30 * PowerSeries.X + 128 * PowerSeries.X ^ 2) * d⁄dX y -
    2 * (1 - 8 * PowerSeries.X) * y = 0 at hy
  have hpoly1 : (2 * X + 1 : ℚ[X]) * (5 * X ^ 2 + 5 * X + 2) =
      10 * X ^ 3 + 15 * X ^ 2 + 9 * X + 2 := by ring
  have hpoly2 : (X + 1 : ℚ[X]) ^ 3 = X ^ 3 + 3 * X ^ 2 + 3 * X + 1 := by ring
  have hc10 : (10 : ℚ[X]) = Polynomial.C 10 := rfl
  have hc15 : (15 : ℚ[X]) = Polynomial.C 15 := rfl
  have hc9 : (9 : ℚ[X]) = Polynomial.C 9 := rfl
  have hc2 : (2 : ℚ[X]) = Polynomial.C 2 := rfl
  have hc3 : (3 : ℚ[X]) = Polynomial.C 3 := rfl
  rw [hpoly1, hpoly2, hc10, hc15, hc9, hc2, hc3]
  simp only [evalPsTheta_add, evalPsTheta_C_mul, evalPsTheta_C, evalPsTheta_X_pow,
    evalPsTheta_X, evalPsTheta_one, Function.iterate_succ_apply', Function.iterate_zero_apply]
  have h10 : (10 : PowerSeries ℚ) = PowerSeries.C 10 := rfl
  have h15 : (15 : PowerSeries ℚ) = PowerSeries.C 15 := rfl
  have h9 : (9 : PowerSeries ℚ) = PowerSeries.C 9 := rfl
  have h2 : (2 : PowerSeries ℚ) = PowerSeries.C 2 := rfl
  have h3 : (3 : PowerSeries ℚ) = PowerSeries.C 3 := rfl
  rw [← h10, ← h15, ← h9, ← h2, ← h3]
  have hy3 := congrArg (d⁄dX) hy
  have hd_p2 : d⁄dX (PowerSeries.X * (1 - 4 * PowerSeries.X) * (1 - 16 * PowerSeries.X) :
      PowerSeries ℚ) = 1 - 40 * PowerSeries.X + 192 * PowerSeries.X ^ 2 := by
    have hd4 : d⁄dX (4 * PowerSeries.X : PowerSeries ℚ) = 4 := by
      have h4 : (4 : PowerSeries ℚ) = PowerSeries.C 4 := rfl
      rw [h4, deriv_C_mul', PowerSeries.derivative_X, mul_one]
    have hd16 : d⁄dX (16 * PowerSeries.X : PowerSeries ℚ) = 16 := by
      have h16 : (16 : PowerSeries ℚ) = PowerSeries.C 16 := rfl
      rw [h16, deriv_C_mul', PowerSeries.derivative_X, mul_one]
    simp only [deriv_mul', map_sub, PowerSeries.derivative_one, PowerSeries.derivative_X,
      hd4, hd16]
    ring
  have hd_p1 : d⁄dX (1 - 30 * PowerSeries.X + 128 * PowerSeries.X ^ 2 : PowerSeries ℚ) =
      -30 + 256 * PowerSeries.X := by
    have h30 : (30 : PowerSeries ℚ) = PowerSeries.C 30 := rfl
    have h128 : (128 : PowerSeries ℚ) = PowerSeries.C 128 := rfl
    simp only [map_add, map_sub, PowerSeries.derivative_one, PowerSeries.derivative_pow,
      h30, h128, deriv_C_mul', PowerSeries.derivative_X]
    simp [← h30, ← h128]; ring
  have hd_p0 : d⁄dX (2 * (1 - 8 * PowerSeries.X) : PowerSeries ℚ) = -16 := by
    have h8 : (8 : PowerSeries ℚ) = PowerSeries.C 8 := rfl
    simp only [h2, h8, deriv_C_mul', map_sub, PowerSeries.derivative_one, PowerSeries.derivative_X]
    simp [← h2, ← h8]; ring
  rw [map_sub, map_add,
    deriv_mul' (PowerSeries.X * (1 - 4 * PowerSeries.X) * (1 - 16 * PowerSeries.X)),
    deriv_mul' (1 - 30 * PowerSeries.X + 128 * PowerSeries.X ^ 2),
    deriv_mul' (2 * (1 - 8 * PowerSeries.X)), map_zero] at hy3
  rw [hd_p2, hd_p1, hd_p0] at hy3
  have hG_expand : psTheta (psTheta (psTheta G)) -
      2 * PowerSeries.X *
        (10 * psTheta (psTheta (psTheta G)) + 15 * psTheta (psTheta G) +
          9 * psTheta G + 2 * G) +
      64 * PowerSeries.X ^ 2 *
        (psTheta (psTheta (psTheta G)) + 3 * psTheta (psTheta G) +
          3 * psTheta G + G) =
      2 * PowerSeries.X ^ 2 * y *
        (PowerSeries.X * (1 - 4 * PowerSeries.X) * (1 - 16 * PowerSeries.X) *
            d⁄dX (d⁄dX (d⁄dX y)) +
          d⁄dX (d⁄dX y) * (1 - 40 * PowerSeries.X + 192 * PowerSeries.X ^ 2) +
          ((1 - 30 * PowerSeries.X + 128 * PowerSeries.X ^ 2) * d⁄dX (d⁄dX y) +
            d⁄dX y * (-30 + 256 * PowerSeries.X)) -
          (2 * (1 - 8 * PowerSeries.X) * d⁄dX y + y * (-16))) +
      (6 * PowerSeries.X ^ 2 * d⁄dX y + 2 * PowerSeries.X * y) *
        (PowerSeries.X * (1 - 4 * PowerSeries.X) * (1 - 16 * PowerSeries.X) * d⁄dX (d⁄dX y) +
          (1 - 30 * PowerSeries.X + 128 * PowerSeries.X ^ 2) * d⁄dX y -
          2 * (1 - 8 * PowerSeries.X) * y) := by
    dsimp only [G, y]
    simp only [psTheta_def, sq, deriv_mul', map_add, PowerSeries.derivative_X,
      PowerSeries.derivative_one]
    ring
  rw [hG_expand, hy3, hy]
  ring

/-- Helper: rational term $F(n, k) = \binom{n}{k}^2 \binom{2k}{k} \binom{2n - 2k}{n - k}$ in
the Domb sum. -/
private def dombTerm (n k : ℕ) : ℚ :=
  ((Nat.choose n k) ^ 2 * Nat.centralBinom k * Nat.centralBinom (n - k) : ℚ)

/-- Helper: Gosper–Zeilberger telescoping certificate $G(n, k)$ for the Domb recurrence:
for $n \ge 1$ and $0 \le k \le n$,
$G(n, k) = \frac{k^3}{(n + 1 - k)^3} \cdot 2\bigl(4 k^3 - 6(3n + 2) k^2 +
(26 n^2 + 37 n + 11) k - 2(n + 1)^2 (6n + 1)\bigr) F(n, k)$. -/
private def dombCert (n k : ℕ) : ℚ :=
  ((k : ℚ) ^ 3 / (((n + 1 - k : ℕ) : ℚ) ^ 3)) *
    (2 * (4 * (k : ℚ) ^ 3 - 6 * (3 * (n : ℚ) + 2) * (k : ℚ) ^ 2 +
      (26 * (n : ℚ) ^ 2 + 37 * (n : ℚ) + 11) * (k : ℚ) -
      2 * ((n : ℚ) + 1) ^ 2 * (6 * (n : ℚ) + 1))) *
    dombTerm n k

private theorem dombTerm_shift_n_plus (n k : ℕ) (hk : k ≤ n) :
    (((n + 1 - k : ℕ) : ℚ) ^ 3) * dombTerm (n + 1) k =
      2 * ((n : ℚ) + 1) ^ 2 * (2 * (n : ℚ) - 2 * (k : ℚ) + 1) * dombTerm n k := by
  have h1 := choose_succ_left_mul n k hk
  have h2 : (Nat.centralBinom (n + 1 - k) : ℚ) * ((n + 1 - k : ℕ) : ℚ) =
      2 * (2 * (n : ℚ) - 2 * (k : ℚ) + 1) * (Nat.centralBinom (n - k) : ℚ) := by
    have heq : n + 1 - k = (n - k) + 1 := by omega
    rw [heq]
    have hcb := centralBinom_succ_mul (n - k)
    have hcast : ((n - k : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := Nat.cast_sub hk
    rw [hcast] at hcb
    rw [Nat.cast_add, Nat.cast_one, hcast]
    linear_combination hcb
  dsimp only [dombTerm]
  calc (((n + 1 - k : ℕ) : ℚ) ^ 3) *
        ((Nat.choose (n + 1) k : ℚ) ^ 2 * (Nat.centralBinom k : ℚ) *
          (Nat.centralBinom (n + 1 - k) : ℚ))
      = ((Nat.choose (n + 1) k : ℚ) * ((n + 1 - k : ℕ) : ℚ)) ^ 2 *
          ((Nat.centralBinom (n + 1 - k) : ℚ) * ((n + 1 - k : ℕ) : ℚ)) *
          (Nat.centralBinom k : ℚ) := by ring
    _ = (((n : ℚ) + 1) * (Nat.choose n k : ℚ)) ^ 2 *
          (2 * (2 * (n : ℚ) - 2 * (k : ℚ) + 1) * (Nat.centralBinom (n - k) : ℚ)) *
          (Nat.centralBinom k : ℚ) := by rw [h1, h2]
    _ = 2 * ((n : ℚ) + 1) ^ 2 * (2 * (n : ℚ) - 2 * (k : ℚ) + 1) *
          ((Nat.choose n k : ℚ) ^ 2 * (Nat.centralBinom k : ℚ) *
            (Nat.centralBinom (n - k) : ℚ)) := by ring

private theorem dombTerm_shift_n_minus (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ n - 1) :
    2 * (n : ℚ) ^ 2 * (2 * (n : ℚ) - 2 * (k : ℚ) - 1) * dombTerm (n - 1) k =
      ((n : ℚ) - (k : ℚ)) ^ 3 * dombTerm n k := by
  have h1 := dombTerm_shift_n_plus (n - 1) k hk
  rw [show n - 1 + 1 = n by omega] at h1
  have hcast_n : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := Nat.cast_sub hn
  have hcast_nk : ((n - k : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := Nat.cast_sub (by omega)
  rw [hcast_n, hcast_nk] at h1
  linear_combination -h1

private theorem dombTerm_shift_k_plus (n k : ℕ) (hk : k + 1 ≤ n) :
    ((k : ℚ) + 1) ^ 3 * (2 * (n : ℚ) - 2 * (k : ℚ) - 1) * dombTerm n (k + 1) =
      ((n : ℚ) - (k : ℚ)) ^ 3 * (2 * (k : ℚ) + 1) * dombTerm n k := by
  have h1 := choose_succ_right_mul n k hk
  have h2 := centralBinom_succ_mul k
  have h3 : (Nat.centralBinom (n - k) : ℚ) * ((n : ℚ) - (k : ℚ)) =
      2 * (2 * (n : ℚ) - 2 * (k : ℚ) - 1) * (Nat.centralBinom (n - (k + 1)) : ℚ) := by
    have heq : n - k = (n - (k + 1)) + 1 := by omega
    rw [heq]
    have hcb := centralBinom_succ_mul (n - (k + 1))
    have hcast : ((n - (k + 1) : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) - 1 := by
      rw [Nat.cast_sub hk, Nat.cast_add, Nat.cast_one]; ring
    rw [hcast] at hcb
    linear_combination hcb
  dsimp only [dombTerm]
  have hprod :
      (((Nat.choose n (k + 1) : ℚ) * ((k : ℚ) + 1)) ^ 2 *
        ((Nat.centralBinom (k + 1) : ℚ) * ((k : ℚ) + 1))) *
      (2 * (2 * (n : ℚ) - 2 * (k : ℚ) - 1) * (Nat.centralBinom (n - (k + 1)) : ℚ)) =
      (((n : ℚ) - (k : ℚ)) * (Nat.choose n k : ℚ)) ^ 2 *
        (2 * (2 * (k : ℚ) + 1) * (Nat.centralBinom k : ℚ)) *
        ((Nat.centralBinom (n - k) : ℚ) * ((n : ℚ) - (k : ℚ))) := by
    rw [h1, h2, ← h3]
  linear_combination (1 / 2 : ℚ) * hprod

private theorem dombCert_telescope (n k : ℕ) (hn : 1 ≤ n) (hk : k + 1 ≤ n) :
    dombCert n (k + 1) - dombCert n k =
      ((n : ℚ) + 1) ^ 3 * dombTerm (n + 1) k -
        2 * (2 * (n : ℚ) + 1) * (5 * (n : ℚ) ^ 2 + 5 * (n : ℚ) + 2) * dombTerm n k +
        64 * (n : ℚ) ^ 3 * dombTerm (n - 1) k := by
  have hd_nk : ((n : ℚ) - (k : ℚ)) ≠ 0 := by
    have : (k : ℚ) < (n : ℚ) := by exact_mod_cast (by omega : k < n)
    linarith
  have hd_n1k : (((n + 1 - k : ℕ) : ℚ)) ≠ 0 := by exact_mod_cast (by omega : n + 1 - k ≠ 0)
  have hd_2nk : (2 * (n : ℚ) - 2 * (k : ℚ) - 1) ≠ 0 := by
    have : 2 * (k : ℚ) + 2 ≤ 2 * (n : ℚ) := by exact_mod_cast (by omega : 2 * k + 2 ≤ 2 * n)
    linarith
  have hn_ne : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hk1_ne : ((k : ℚ) + 1) ≠ 0 := by positivity
  have hplus := dombTerm_shift_n_plus n k (by omega)
  have hminus := dombTerm_shift_n_minus n k hn (by omega)
  have hkplus := dombTerm_shift_k_plus n k hk
  have hcast_n1k : ((n + 1 - k : ℕ) : ℚ) = (n : ℚ) + 1 - (k : ℚ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
  have hd_n1k' : ((n : ℚ) + 1 - (k : ℚ)) ≠ 0 := by rw [← hcast_n1k]; exact hd_n1k
  have hcast_nk : ((n + 1 - (k + 1) : ℕ) : ℚ) = (n : ℚ) - (k : ℚ) := by
    rw [show n + 1 - (k + 1) = n - k by omega, Nat.cast_sub (by omega)]
  have hterm_plus : dombTerm (n + 1) k =
      (2 * ((n : ℚ) + 1) ^ 2 * (2 * (n : ℚ) - 2 * (k : ℚ) + 1) /
        ((n : ℚ) + 1 - (k : ℚ)) ^ 3) * dombTerm n k := by
    rw [hcast_n1k] at hplus
    rw [div_mul_eq_mul_div, eq_div_iff (pow_ne_zero 3 hd_n1k')]
    linear_combination hplus
  have hterm_minus : dombTerm (n - 1) k =
      (((n : ℚ) - (k : ℚ)) ^ 3 / (2 * (n : ℚ) ^ 2 * (2 * (n : ℚ) - 2 * (k : ℚ) - 1))) *
        dombTerm n k := by
    rw [div_mul_eq_mul_div,
      eq_div_iff (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hn_ne)) hd_2nk)]
    linear_combination hminus
  have hterm_kplus : dombTerm n (k + 1) =
      (((n : ℚ) - (k : ℚ)) ^ 3 * (2 * (k : ℚ) + 1) /
        (((k : ℚ) + 1) ^ 3 * (2 * (n : ℚ) - 2 * (k : ℚ) - 1))) * dombTerm n k := by
    rw [div_mul_eq_mul_div, eq_div_iff (mul_ne_zero (pow_ne_zero 3 hk1_ne) hd_2nk)]
    linear_combination hkplus
  dsimp only [dombCert]
  rw [hcast_n1k, hcast_nk, hterm_plus, hterm_minus, hterm_kplus]
  push_cast
  have hden_all :
      ((n : ℚ) + 1 - (k : ℚ)) ^ 3 * ((n : ℚ) - (k : ℚ)) ^ 3 *
        (((k : ℚ) + 1) ^ 3 * (2 * (n : ℚ) - 2 * (k : ℚ) - 1)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hd_n1k') (pow_ne_zero 3 hd_nk))
      (mul_ne_zero (pow_ne_zero 3 hk1_ne) hd_2nk)
  apply mul_left_cancel₀ hden_all
  simp only [mul_sub, mul_add]
  have hd_n1k3 : ((n : ℚ) + 1 - (k : ℚ)) ^ 3 ≠ 0 := pow_ne_zero 3 hd_n1k'
  have hd_nk3 : ((n : ℚ) - (k : ℚ)) ^ 3 ≠ 0 := pow_ne_zero 3 hd_nk
  have hk1_3 : ((k : ℚ) + 1) ^ 3 ≠ 0 := pow_ne_zero 3 hk1_ne
  have h2n2 : 2 * (n : ℚ) ^ 2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 hn_ne)
  field_simp [hd_n1k3, hd_nk3, hk1_3, hd_2nk, h2n2]
  ring

/-- **Domb recurrence**:
for all $n \ge 1$, the Domb numbers $D_n = \sum_{k=0}^n \binom{n}{k}^2 \binom{2k}{k}
\binom{2n - 2k}{n - k}$ satisfy
$(n + 1)^3 D_{n + 1} = 2(2n + 1)(5n^2 + 5n + 2) D_n - 64 n^3 D_{n - 1}$. -/
theorem dombNumber_recurrence (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℚ) + 1) ^ 3 * (dombNumber (n + 1) : ℚ) =
      2 * (2 * (n : ℚ) + 1) * (5 * (n : ℚ) ^ 2 + 5 * (n : ℚ) + 2) * (dombNumber n : ℚ) -
        64 * (n : ℚ) ^ 3 * (dombNumber (n - 1) : ℚ) := by
  have hsum : ∀ m : ℕ, (dombNumber m : ℚ) = ∑ k ∈ range (m + 1), dombTerm m k := by
    intro m
    simp [dombNumber, dombTerm]
  rw [hsum (n + 1), hsum n, hsum (n - 1), show n - 1 + 1 = n by omega]
  rw [Finset.sum_range_succ _ (n + 1), Finset.sum_range_succ _ n, Finset.sum_range_succ _ n]
  have hT_zero : dombTerm (n - 1) n = 0 := by
    simp [dombTerm, Nat.choose_eq_zero_of_lt (by omega : n - 1 < n)]
  have htel : ∑ k ∈ range n, (dombCert n (k + 1) - dombCert n k) =
      dombCert n n - dombCert n 0 :=
    Finset.sum_range_sub (fun k ↦ dombCert n k) n
  have hcert0 : dombCert n 0 = 0 := by simp [dombCert]
  have htel_lhs : ∑ k ∈ range n, (dombCert n (k + 1) - dombCert n k) =
      ((n : ℚ) + 1) ^ 3 * ∑ k ∈ range n, dombTerm (n + 1) k -
        2 * (2 * (n : ℚ) + 1) * (5 * (n : ℚ) ^ 2 + 5 * (n : ℚ) + 2) *
          ∑ k ∈ range n, dombTerm n k +
        64 * (n : ℚ) ^ 3 * ∑ k ∈ range n, dombTerm (n - 1) k := by
    rw [Finset.sum_congr rfl fun k hk ↦
      dombCert_telescope n k hn (by rw [Finset.mem_range] at hk; omega)]
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hboundary : dombCert n n +
      ((n : ℚ) + 1) ^ 3 * (dombTerm (n + 1) n + dombTerm (n + 1) (n + 1)) -
      2 * (2 * (n : ℚ) + 1) * (5 * (n : ℚ) ^ 2 + 5 * (n : ℚ) + 2) * dombTerm n n = 0 := by
    have hnn : dombTerm n n = (Nat.centralBinom n : ℚ) := by
      simp [dombTerm]
    have hn1n1 : dombTerm (n + 1) (n + 1) = (Nat.centralBinom (n + 1) : ℚ) := by
      simp [dombTerm]
    have hn1n : dombTerm (n + 1) n = 2 * ((n : ℚ) + 1) ^ 2 * (Nat.centralBinom n : ℚ) := by
      have h1 := dombTerm_shift_n_plus n n le_rfl
      rw [show n + 1 - n = 1 by omega] at h1
      simp only [Nat.cast_one, one_pow, one_mul, sub_self, zero_add, mul_one] at h1
      rw [hnn] at h1
      exact h1
    have hcb_succ := centralBinom_succ_mul n
    have hcert_nn : dombCert n n =
        (n : ℚ) ^ 3 * (2 * (4 * (n : ℚ) ^ 3 - 6 * (3 * (n : ℚ) + 2) * (n : ℚ) ^ 2 +
          (26 * (n : ℚ) ^ 2 + 37 * (n : ℚ) + 11) * (n : ℚ) -
          2 * ((n : ℚ) + 1) ^ 2 * (6 * (n : ℚ) + 1))) * (Nat.centralBinom n : ℚ) := by
      dsimp only [dombCert]
      rw [show n + 1 - n = 1 by omega, hnn]
      simp
    rw [hcert_nn, hn1n, hn1n1, hnn, mul_add (((n : ℚ) + 1) ^ 3)]
    have h1 : ((n : ℚ) + 1) ^ 3 * (Nat.centralBinom (n + 1) : ℚ) =
        ((n : ℚ) + 1) ^ 2 * ((Nat.centralBinom (n + 1) : ℚ) * ((n : ℚ) + 1)) := by ring
    rw [h1, hcb_succ]
    ring
  rw [hT_zero] at *
  rw [hcert0] at htel
  linear_combination htel - htel_lhs + hboundary

/-- **Theorem 4.10(c) (`\label{thm:domb-pullback}`(c))**:
$y(x)^2 = \sum_{n \ge 0} D_n x^n$ in $\mathbb{Q}\llbracket X\rrbracket$, where $(D_n)$ are the
Domb numbers (`dombNumber`). -/
theorem dombTwistedSeries_sq_eq_domb_gf :
    dombTwistedSeries ^ 2 = PowerSeries.mk fun n ↦ (dombNumber n : ℚ) := by
  let G : PowerSeries ℚ := dombTwistedSeries ^ 2
  have hG_ode := dombTwistedSeries_sq_ode
  change psTheta (psTheta (psTheta G)) -
    2 * PowerSeries.X * evalPsTheta ((2 * X + 1) * (5 * X ^ 2 + 5 * X + 2)) G +
    64 * PowerSeries.X ^ 2 * evalPsTheta ((X + 1) ^ 3) G = 0 at hG_ode
  have hpoly1 : (2 * X + 1 : ℚ[X]) * (5 * X ^ 2 + 5 * X + 2) =
      10 * X ^ 3 + 15 * X ^ 2 + 9 * X + 2 := by ring
  have hpoly2 : (X + 1 : ℚ[X]) ^ 3 = X ^ 3 + 3 * X ^ 2 + 3 * X + 1 := by ring
  have hc10 : (10 : ℚ[X]) = Polynomial.C 10 := rfl
  have hc15 : (15 : ℚ[X]) = Polynomial.C 15 := rfl
  have hc9 : (9 : ℚ[X]) = Polynomial.C 9 := rfl
  have hc2 : (2 : ℚ[X]) = Polynomial.C 2 := rfl
  have hc3 : (3 : ℚ[X]) = Polynomial.C 3 := rfl
  rw [hpoly1, hpoly2, hc10, hc15, hc9, hc2, hc3] at hG_ode
  simp only [evalPsTheta_add, evalPsTheta_C_mul, evalPsTheta_C, evalPsTheta_X_pow,
    evalPsTheta_X, evalPsTheta_one, Function.iterate_succ_apply', Function.iterate_zero_apply]
    at hG_ode
  have h10 : (10 : PowerSeries ℚ) = PowerSeries.C 10 := rfl
  have h15 : (15 : PowerSeries ℚ) = PowerSeries.C 15 := rfl
  have h9 : (9 : PowerSeries ℚ) = PowerSeries.C 9 := rfl
  have h2 : (2 : PowerSeries ℚ) = PowerSeries.C 2 := rfl
  have h3 : (3 : PowerSeries ℚ) = PowerSeries.C 3 := rfl
  rw [← h10, ← h15, ← h9, ← h2, ← h3] at hG_ode
  have hG0 : PowerSeries.coeff 0 G = 1 := by
    dsimp only [G, dombTwistedSeries]
    rw [sq, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton]
    have hF0 : PowerSeries.coeff 0
        (PowerSeries.subst dombBelyiPowerSeries
          (formalHypergeometric2F1 (1 / 6 : ℚ) (1 / 3 : ℚ) 1)) = 1 := by
      rw [PowerSeries.coeff_subst' dombBelyiPowerSeries_hasSubst, finsum_eq_single _ 0]
      · rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_formalHypergeometric2F1]
        simp
      · intro d hd
        rcases Nat.eq_zero_or_pos d with rfl | hdpos
        · exact absurd rfl hd
        · simp [dombBelyiPowerSeries, zero_pow (Nat.ne_of_gt hdpos)]
    rw [PowerSeries.coeff_zero_eq_constantCoeff] at hF0
    simp only [PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul, hF0, mul_one]
    simp [invSqrtOneSubFourX]
  have hG1 : PowerSeries.coeff 1 G = 4 := by
    have hc := congrArg (PowerSeries.coeff 1) hG_ode
    have hX2 : PowerSeries.coeff 1
        (PowerSeries.X ^ 2 * (psTheta (psTheta (psTheta G)) +
          3 * psTheta (psTheta G) + 3 * psTheta G + G)) = 0 := by
      rw [PowerSeries.coeff_X_pow_mul']
      simp
    simp only [map_add, map_sub, mul_assoc, PowerSeries.coeff_ofNat_mul,
      PowerSeries.coeff_succ_X_mul, hX2, coeff_psTheta, hG0, Nat.cast_one, Nat.cast_zero,
      map_zero] at hc
    linear_combination hc
  ext n
  rw [PowerSeries.coeff_mk]
  change PowerSeries.coeff n G = (dombNumber n : ℚ)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | _ | k
    · rw [hG0]; norm_num [dombNumber]
    · rw [hG1]
      have hd1 : dombNumber 1 = 4 := by decide
      rw [hd1]; norm_num
    · have hG_rec : ((k : ℚ) + 2) ^ 3 * PowerSeries.coeff (k + 2) G =
          2 * (2 * (k : ℚ) + 3) * (5 * (k : ℚ) ^ 2 + 15 * (k : ℚ) + 12) *
              PowerSeries.coeff (k + 1) G -
            64 * ((k : ℚ) + 1) ^ 3 * PowerSeries.coeff k G := by
        have hc := congrArg (PowerSeries.coeff (k + 2)) hG_ode
        have h2le : 2 ≤ k + 2 := by omega
        have hX2 : PowerSeries.coeff (k + 2)
            (PowerSeries.X ^ 2 * (psTheta (psTheta (psTheta G)) +
              3 * psTheta (psTheta G) + 3 * psTheta G + G)) =
            PowerSeries.coeff k (psTheta (psTheta (psTheta G)) +
              3 * psTheta (psTheta G) + 3 * psTheta G + G) := by
          rw [PowerSeries.coeff_X_pow_mul', show k + 2 - 2 = k by omega]
          simp [h2le]
        simp only [map_add, map_sub, mul_assoc, PowerSeries.coeff_ofNat_mul,
          PowerSeries.coeff_succ_X_mul, hX2, coeff_psTheta, Nat.cast_add, Nat.cast_one,
          Nat.cast_ofNat, map_zero] at hc
        linear_combination hc
      have hD_rec := dombNumber_recurrence (k + 1) (by omega)
      simp only [show k + 1 + 1 = k + 2 by omega, show k + 1 - 1 = k by omega,
        Nat.cast_add, Nat.cast_one] at hD_rec
      have ih1 : PowerSeries.coeff (k + 1) G = (dombNumber (k + 1) : ℚ) := ih (k + 1) (by omega)
      have ih0 : PowerSeries.coeff k G = (dombNumber k : ℚ) := ih k (by omega)
      have hlead : ((k : ℚ) + 2) ^ 3 ≠ 0 := by positivity
      rw [ih1, ih0] at hG_rec
      apply mul_left_cancel₀ hlead
      linear_combination hG_rec - hD_rec

/-- Numerical sanity check (`\label{thm:domb-pullback}`(c)):
$(D_0, \dots, D_7) = (1, 4, 28, 256, 2716, 31504, 387136, 4951552)$. -/
theorem dombNumber_first_eight :
    [0, 1, 2, 3, 4, 5, 6, 7].map dombNumber =
      [1, 4, 28, 256, 2716, 31504, 387136, 4951552] := by
  decide

/-- **Theorem 4.10(d) (`\label{thm:domb-pullback}`(d))**:
the rescaled Domb coefficients $c_n = \frac{3n + 1}{(-32)^n} [X^n]\,y(x)^2$ are annihilated by
the second printed $\pi$-kernel operator $L_2^{(2)}$ (`secondPiKernelOp`). -/
theorem dombTwistedSeries_sq_annihilates_second_pi_kernel :
    let c : ℕ → ℚ := fun n ↦
      (3 * (n : ℚ) + 1) / (-32 : ℚ) ^ n * PowerSeries.coeff n (dombTwistedSeries ^ 2)
    ratShiftAction secondPiKernelOp c = 0 := by
  intro c
  have hiff := second_pi_kernel_eq_domb_rescaled c
  dsimp only at hiff
  rw [hiff]
  intro n hn
  have h1 : ((-32 : ℚ) ^ n / (3 * (n : ℚ) + 1)) * c n = (dombNumber n : ℚ) := by
    dsimp only [c]
    rw [dombTwistedSeries_sq_eq_domb_gf, PowerSeries.coeff_mk]
    have hd : (3 * (n : ℚ) + 1) ≠ 0 := by positivity
    have hp : (-32 : ℚ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    field_simp [hd, hp]
  have h2 : ((-32 : ℚ) ^ (n + 1) / (3 * ((n + 1 : ℕ) : ℚ) + 1)) * c (n + 1) =
      (dombNumber (n + 1) : ℚ) := by
    dsimp only [c]
    rw [dombTwistedSeries_sq_eq_domb_gf, PowerSeries.coeff_mk]
    have hd : (3 * ((n + 1 : ℕ) : ℚ) + 1) ≠ 0 := by positivity
    have hp : (-32 : ℚ) ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) (by norm_num)
    field_simp [hd, hp]
  have h3 : ((-32 : ℚ) ^ (n - 1) / (3 * ((n - 1 : ℕ) : ℚ) + 1)) * c (n - 1) =
      (dombNumber (n - 1) : ℚ) := by
    dsimp only [c]
    rw [dombTwistedSeries_sq_eq_domb_gf, PowerSeries.coeff_mk]
    have hd : (3 * ((n - 1 : ℕ) : ℚ) + 1) ≠ 0 := by positivity
    have hp : (-32 : ℚ) ^ (n - 1) ≠ 0 := pow_ne_zero (n - 1) (by norm_num)
    field_simp [hd, hp]
  rw [h1, h2, h3]
  exact dombNumber_recurrence n hn

end DombHeun

end
end Papers.arxiv_2604_09723
