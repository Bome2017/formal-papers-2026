module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Yaqubi and Madjid Mirzavaziri,
   "Riordan Arrays and Shifted Hankel Determinants of OEIS A005773", arXiv:2610.00775 (v1,
   2026-09-30), https://arxiv.org/abs/2610.00775. Original paper copyright (c) 2026 Daniel Yaqubi
   and Madjid Mirzavaziri, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (Section 5).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Riordan.Sequence
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2610_00775.Basic

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Generating Functions and Riordan Arrays of Motzkin Prefixes and OEIS A005773

Formal ordinary generating series, Howroyd's identity, radical formulas, linear differential
equations, recurrences, real-analytic generating functions, and proper Riordan arrays associated
with the Motzkin-prefix sequence $\mathcal{MP}_n$ and the shifted sequence $a_n$ (OEIS A005773)
studied in Sections 2 and 3 of Yaqubi and Mirzavaziri (`arXiv:2610.00775v1`).

## Main declarations

- **Formal generating series, radicals, and ODEs**: `perfectLatticeSeries`,
  `motzkinPrefixSeries`, `motzkinMultiplierSeries`, `invOneSubThreeX`, `motzkinRatioSqrt`,
  `one_sub_motzkinMultiplierSeries_mul_perfectLatticeSeries`, `motzkinMultiplierSeries_eq`,
  `one_sub_three_X_mul_motzkinPrefixSeries`, `perfectLatticeSeries_sq_eq`,
  `perfectLatticeSeries_eq_half_one_add_motzkinRatioSqrt`,
  `two_mul_X_mul_motzkinPrefixSeries_eq_motzkinRatioSqrt_sub_one`,
  `derivative_motzkinPrefixSeries_ode`, `derivative_perfectLatticeSeries_ode`.
- **Linear and inhomogeneous recurrences**: `succ_mul_motzkinPrefixCount_eq`,
  `mul_perfectLatticeCount_eq`, `perfectLatticeCount_succ_eq_three_mul_sub_motzkin_int`,
  `perfectLatticeCount_succ_eq_three_mul_sub_motzkin`,
  `perfectLatticeCount_eq_three_pow_sub_sum`.
- **Real-analytic generating functions**: `perfectLatticeRealGenFun`,
  `motzkinPrefixRealGenFun`, `hasSum_perfectLatticeCount`, `hasSum_motzkinPrefixCount`,
  `deriv_perfectLatticeRealGenFun_ode`, `deriv_motzkinPrefixRealGenFun_ode`,
  `deriv_tsum_perfectLatticeCount_ode`, `deriv_tsum_motzkinPrefixCount_ode`.
- **Proper Riordan arrays**: `motzkinPrefixRiordan`, `perfectLatticeRiordan`,
  `perfectLatticeRiordan_entry_of_pos`, `perfectLatticeRiordan_entry_succ_succ`,
  `perfectLatticeRiordan_entry_succ_zero`, `aSeries_perfectLatticeRiordan`,
  `zSeries_perfectLatticeRiordan`, `aSeries_motzkinPrefixRiordan`,
  `zSeries_motzkinPrefixRiordan`.

## Source correspondence

Source: `Generating_functions_for_I_m_n_,_D_m_n,k_,_and_D_n_n,n_.tex`
(`arXiv:2610.00775v1`, Section 2 `\label{sec:GF}`, lines 126–290, and Section 3
`\label{prop:A-quadratic}`):
- Lemma 2.1: `derivative_motzkinPrefixSeries_ode`,
  `derivative_perfectLatticeSeries_ode`, `deriv_perfectLatticeRealGenFun_ode`,
  `deriv_motzkinPrefixRealGenFun_ode`, `deriv_tsum_perfectLatticeCount_ode`,
  `deriv_tsum_motzkinPrefixCount_ode`, `succ_mul_motzkinPrefixCount_eq`,
  `mul_perfectLatticeCount_eq`.
- Theorem 2.2: `perfectLatticeSeries_eq_half_one_add_motzkinRatioSqrt`,
  `two_mul_X_mul_motzkinPrefixSeries_eq_motzkinRatioSqrt_sub_one`, `hasSum_perfectLatticeCount`,
  `hasSum_motzkinPrefixCount`.
- Howroyd's identity & Corollary 2.3:
  `one_sub_motzkinMultiplierSeries_mul_perfectLatticeSeries`, `motzkinMultiplierSeries_eq`,
  `two_mul_X_mul_motzkinMultiplierSeries_eq_sub_posSqrt`,
  `perfectLatticeCount_succ_eq_three_mul_sub_motzkin_int`,
  `perfectLatticeCount_succ_eq_three_mul_sub_motzkin`.
- Theorem 2.4, Lemma 2.5, and
  Proposition 2.6: `motzkinPrefixRiordan`, `perfectLatticeRiordan`,
  `perfectLatticeRiordan_entry_of_pos`, `perfectLatticeRiordan_entry_succ_succ`,
  `perfectLatticeRiordan_entry_succ_zero`, `aSeries_perfectLatticeRiordan`,
  `zSeries_perfectLatticeRiordan`, `aSeries_motzkinPrefixRiordan`,
  `zSeries_motzkinPrefixRiordan`.
- Proposition 3.1: `perfectLatticeSeries_sq_sub_eq`,
  `sum_antidiagonal_perfectLatticeCount`, `perfectLatticeCount_eq_three_pow_sub_sum`.
- Proposition 3.2:
  `one_sub_motzkinMultiplierSeries_mul_perfectLatticeSeries`,
  `perfectLatticeSeries_eq_one_add_motzkinMultiplierSeries_mul`,
  `perfectLatticeCount_succ_eq_sum_motzkin_mul`,
  `motzkinPrefixSeries_eq_motzkinSeries_mul_perfectLatticeSeries`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_00775

open Combinatorics PowerSeries
open scoped PowerSeries Topology

section SemiringSeries
variable (R : Type*) [Semiring R]

/-- Ordinary generating series $A(X) = \sum_{n \ge 0} a_n X^n \in R\llbracket X \rrbracket$ of
OEIS A005773 over a semiring `R`. -/
def perfectLatticeSeries : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (perfectLatticeCount n : R)

/-- Unfolding formula for `perfectLatticeSeries`. -/
theorem perfectLatticeSeries_def :
    perfectLatticeSeries R = PowerSeries.mk fun n ↦ (perfectLatticeCount n : R) := rfl

/-- Ordinary generating series $g(X) = \sum_{n \ge 0} \mathcal{MP}_n X^n \in
R\llbracket X \rrbracket$ of the Motzkin-prefix sequence over a semiring `R`. -/
def motzkinPrefixSeries : R⟦X⟧ :=
  PowerSeries.mk fun n ↦ (motzkinPrefixCount n : R)

/-- Unfolding formula for `motzkinPrefixSeries`. -/
theorem motzkinPrefixSeries_def :
    motzkinPrefixSeries R = PowerSeries.mk fun n ↦ (motzkinPrefixCount n : R) := rfl

/-- Motzkin multiplier generating series $f(X) = X M(X) \in R\llbracket X \rrbracket$ over a
semiring `R`. -/
noncomputable def motzkinMultiplierSeries : R⟦X⟧ := X * motzkinSeries R

/-- Unfolding formula for `motzkinMultiplierSeries`. -/
theorem motzkinMultiplierSeries_def :
    motzkinMultiplierSeries R = X * motzkinSeries R := rfl

/-- Formal geometric series $(1 - 3X)^{-1} = \sum_{n \ge 0} 3^n X^n \in R\llbracket X \rrbracket$
over a semiring `R`. -/
def invOneSubThreeX : R⟦X⟧ := PowerSeries.mk fun n ↦ (3 : R) ^ n

/-- Unfolding formula for `invOneSubThreeX`. -/
theorem invOneSubThreeX_def : invOneSubThreeX R = PowerSeries.mk fun n ↦ (3 : R) ^ n := rfl

variable {R}
@[simp, grind =] theorem coeff_perfectLatticeSeries (n : ℕ) :
    coeff n (perfectLatticeSeries R) = (perfectLatticeCount n : R) := coeff_mk n _
@[simp] theorem constantCoeff_perfectLatticeSeries :
    constantCoeff (perfectLatticeSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_perfectLatticeSeries,
    perfectLatticeCount_zero, Nat.cast_one]
@[simp] theorem map_perfectLatticeSeries {S : Type*} [Semiring S] (φ : R →+* S) :
    (perfectLatticeSeries R).map φ = perfectLatticeSeries S := by ext n; simp
@[simp, grind =] theorem coeff_motzkinPrefixSeries (n : ℕ) :
    coeff n (motzkinPrefixSeries R) = (motzkinPrefixCount n : R) := coeff_mk n _
@[simp] theorem constantCoeff_motzkinPrefixSeries :
    constantCoeff (motzkinPrefixSeries R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_motzkinPrefixSeries,
    motzkinPrefixCount_zero, Nat.cast_one]
@[simp] theorem map_motzkinPrefixSeries {S : Type*} [Semiring S] (φ : R →+* S) :
    (motzkinPrefixSeries R).map φ = motzkinPrefixSeries S := by ext n; simp
@[simp] theorem constantCoeff_motzkinMultiplierSeries :
    constantCoeff (motzkinMultiplierSeries R) = 0 := by simp [motzkinMultiplierSeries_def]
@[simp] theorem coeff_succ_motzkinMultiplierSeries (n : ℕ) :
    coeff (n + 1) (motzkinMultiplierSeries R) = (Nat.motzkin n : R) := by
  simp [motzkinMultiplierSeries_def]
theorem coeff_one_motzkinMultiplierSeries : coeff 1 (motzkinMultiplierSeries R) = 1 := by
  simp
@[simp] theorem map_motzkinMultiplierSeries {S : Type*} [Semiring S] (φ : R →+* S) :
    (motzkinMultiplierSeries R).map φ = motzkinMultiplierSeries S := by
  simp [motzkinMultiplierSeries_def]
@[simp, grind =] theorem coeff_invOneSubThreeX (n : ℕ) :
    coeff n (invOneSubThreeX R) = (3 : R) ^ n := coeff_mk n _
@[simp] theorem constantCoeff_invOneSubThreeX : constantCoeff (invOneSubThreeX R) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_invOneSubThreeX, pow_zero]
@[simp] theorem map_invOneSubThreeX {S : Type*} [Semiring S] (φ : R →+* S) :
    (invOneSubThreeX R).map φ = invOneSubThreeX S := by ext n; simp [map_ofNat]

variable (R)
/-- Shift relation $A(X) = 1 + X g(X)$ between OEIS A005773 and Motzkin-prefix series. -/
theorem perfectLatticeSeries_eq_one_add_X_mul_motzkinPrefixSeries :
    perfectLatticeSeries R = 1 + X * motzkinPrefixSeries R := by
  ext n; cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ n => simp [coeff_one]

/-- Shifting `perfectLatticeSeries R` yields `motzkinPrefixSeries R`. -/
@[simp] theorem shift_perfectLatticeSeries :
    shift (perfectLatticeSeries R) = motzkinPrefixSeries R := by ext n; simp

/-- Factorization $g(X) = M(X) A(X)$ from the last-zero-visit decomposition. -/
theorem motzkinPrefixSeries_eq_motzkinSeries_mul_perfectLatticeSeries :
    motzkinPrefixSeries R = motzkinSeries R * perfectLatticeSeries R := by
  ext n
  rw [coeff_motzkinPrefixSeries, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun k m ↦ coeff k (motzkinSeries R) * coeff m (perfectLatticeSeries R)),
    motzkinPrefixCount_eq_sum_motzkin_mul, Nat.cast_sum]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [coeff_motzkinSeries, coeff_perfectLatticeSeries, Nat.cast_mul]

/-- Fixed-point equation $A(X) = 1 + f(X) A(X)$ over any semiring `R`. -/
theorem perfectLatticeSeries_eq_one_add_motzkinMultiplierSeries_mul :
    perfectLatticeSeries R = 1 + motzkinMultiplierSeries R * perfectLatticeSeries R := by
  conv_lhs => rw [perfectLatticeSeries_eq_one_add_X_mul_motzkinPrefixSeries]
  rw [motzkinPrefixSeries_eq_motzkinSeries_mul_perfectLatticeSeries,
    motzkinMultiplierSeries_def, mul_assoc]

/-- Product identity $A(X) f(X) = X g(X)$ over any semiring `R`. -/
theorem perfectLatticeSeries_mul_motzkinMultiplierSeries :
    perfectLatticeSeries R * motzkinMultiplierSeries R = X * motzkinPrefixSeries R := by
  have hnat : perfectLatticeSeries ℕ * motzkinMultiplierSeries ℕ = X * motzkinPrefixSeries ℕ := by
    rw [mul_comm, motzkinMultiplierSeries_def, mul_assoc,
      ← motzkinPrefixSeries_eq_motzkinSeries_mul_perfectLatticeSeries]
  simpa using congrArg (PowerSeries.map (Nat.castRingHom R)) hnat

/-- Cubic functional equation $f(X) = X (1 + f(X) + f(X)^2)$ over any semiring `R`. -/
theorem motzkinMultiplierSeries_eq :
    motzkinMultiplierSeries R =
      X * (1 + motzkinMultiplierSeries R + motzkinMultiplierSeries R ^ 2) := by
  have hnat : motzkinMultiplierSeries ℕ =
      X * (1 + motzkinMultiplierSeries ℕ + motzkinMultiplierSeries ℕ ^ 2) := by
    rw [motzkinMultiplierSeries_def]; conv_lhs => rhs; rw [← motzkinSeries_eq ℕ]
    ring
  simpa using congrArg (PowerSeries.map (Nat.castRingHom R)) hnat

end SemiringSeries

section RingSeries
private theorem one_sub_three_mul_X_mul_invOneSubThreeX_int :
    (1 - 3 * X : ℤ⟦X⟧) * invOneSubThreeX ℤ = 1 := by
  ext n; cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    have hexp : (1 - 3 * X : ℤ⟦X⟧) * invOneSubThreeX ℤ =
        invOneSubThreeX ℤ - C 3 * (X * invOneSubThreeX ℤ) := by
      rw [show (3 * X : ℤ⟦X⟧) = C 3 * X by simp]; ring
    rw [hexp, map_sub, coeff_invOneSubThreeX, coeff_C_mul, coeff_succ_X_mul, coeff_invOneSubThreeX,
      pow_succ', sub_self, coeff_one, ite_eq_right n.succ_ne_zero]

variable (R : Type*) [Ring R]
/-- Left inverse identity $(1 - 3X)(1 - 3X)^{-1} = 1$ over any ring `R`. -/
@[simp] theorem one_sub_three_mul_X_mul_invOneSubThreeX :
    (1 - 3 * X) * invOneSubThreeX R = 1 := by
  simpa [map_ofNat] using
    congrArg (PowerSeries.map (Int.castRingHom R)) one_sub_three_mul_X_mul_invOneSubThreeX_int
/-- Right inverse identity $(1 - 3X)^{-1}(1 - 3X) = 1$ over any ring `R`. -/
@[simp] theorem invOneSubThreeX_mul_one_sub_three_mul_X :
    invOneSubThreeX R * (1 - 3 * X) = 1 := by
  have hint : invOneSubThreeX ℤ * (1 - 3 * X : ℤ⟦X⟧) = 1 := by
    rw [mul_comm, one_sub_three_mul_X_mul_invOneSubThreeX_int]
  simpa [map_ofNat] using congrArg (PowerSeries.map (Int.castRingHom R)) hint

/-- **Howroyd's identity (left form):** $(1 - X M(X)) A(X) = 1$ in $R\llbracket X \rrbracket$. -/
theorem one_sub_motzkinMultiplierSeries_mul_perfectLatticeSeries :
    (1 - motzkinMultiplierSeries R) * perfectLatticeSeries R = 1 := by
  rw [sub_mul, one_mul, sub_eq_iff_eq_add]
  exact perfectLatticeSeries_eq_one_add_motzkinMultiplierSeries_mul R

/-- **Howroyd's identity (right form):** $A(X) (1 - X M(X)) = 1$ in $R\llbracket X \rrbracket$. -/
theorem perfectLatticeSeries_mul_one_sub_motzkinMultiplierSeries :
    perfectLatticeSeries R * (1 - motzkinMultiplierSeries R) = 1 := by
  rw [mul_sub, mul_one, sub_eq_iff_eq_add, perfectLatticeSeries_mul_motzkinMultiplierSeries]
  conv_lhs => rw [perfectLatticeSeries_eq_one_add_X_mul_motzkinPrefixSeries]

private theorem one_sub_three_X_mul_motzkinPrefixSeries_int :
    (1 - 3 * X : ℤ⟦X⟧) * motzkinPrefixSeries ℤ = 1 - motzkinMultiplierSeries ℤ := by
  let g := motzkinPrefixSeries ℤ; let f := motzkinMultiplierSeries ℤ
  have hHow := one_sub_motzkinMultiplierSeries_mul_perfectLatticeSeries ℤ
  have hprod : X * ((1 - f) * ((1 - 3 * X) * g - (1 - f))) = 0 := by
    rw [perfectLatticeSeries_eq_one_add_X_mul_motzkinPrefixSeries ℤ] at hHow
    linear_combination (1 - 3 * X) * hHow + motzkinMultiplierSeries_eq ℤ
  have h1 : (1 - f) * ((1 - 3 * X) * g - (1 - f)) = 0 := by
    simpa only [shift_X_mul, shift_zero] using congrArg shift hprod
  refine sub_eq_zero.mp ?_
  rw [show (1 - 3 * X) * g - (1 - f) =
        (perfectLatticeSeries ℤ * (1 - f)) * ((1 - 3 * X) * g - (1 - f)) by
      rw [perfectLatticeSeries_mul_one_sub_motzkinMultiplierSeries ℤ, one_mul],
    mul_assoc, h1, mul_zero]

/-- Linear relation $(1 - 3X) g(X) = 1 - f(X)$ over any ring `R`. -/
theorem one_sub_three_X_mul_motzkinPrefixSeries :
    (1 - 3 * X) * motzkinPrefixSeries R = 1 - motzkinMultiplierSeries R := by
  simpa [map_ofNat] using
    congrArg (PowerSeries.map (Int.castRingHom R)) one_sub_three_X_mul_motzkinPrefixSeries_int

/-- Boundary $\mathcal{Z}$-equation $g(X) (1 - 2X - X f(X)) = 1$ over any ring `R`. -/
theorem motzkinPrefixSeries_mul_one_sub_two_X_sub_X_mul_motzkinMultiplierSeries :
    motzkinPrefixSeries R * (1 - 2 * X - X * motzkinMultiplierSeries R) = 1 := by
  have hint : motzkinPrefixSeries ℤ * (1 - 2 * X - X * motzkinMultiplierSeries ℤ) = 1 := by
    have hA := perfectLatticeSeries_eq_one_add_X_mul_motzkinPrefixSeries ℤ
    have hrel := one_sub_three_X_mul_motzkinPrefixSeries_int
    calc
      motzkinPrefixSeries ℤ * (1 - 2 * X - X * motzkinMultiplierSeries ℤ)
          = ((1 - 3 * X) * motzkinPrefixSeries ℤ) * perfectLatticeSeries ℤ := by
            rw [hA]; linear_combination -X * motzkinPrefixSeries ℤ * hrel
      _ = 1 := by rw [hrel, one_sub_motzkinMultiplierSeries_mul_perfectLatticeSeries]
  simpa [map_ofNat] using congrArg (PowerSeries.map (Int.castRingHom R)) hint

/-- Quadratic relation $(1 - 3X)(A(X)^2 - A(X)) = X$ over any ring `R`. -/
theorem one_sub_three_X_mul_perfectLatticeSeries_sq_sub :
    (1 - 3 * X) * (perfectLatticeSeries R ^ 2 - perfectLatticeSeries R) = X := by
  have hint : (1 - 3 * X : ℤ⟦X⟧) * (perfectLatticeSeries ℤ ^ 2 - perfectLatticeSeries ℤ) = X := by
    have hA := perfectLatticeSeries_eq_one_add_X_mul_motzkinPrefixSeries ℤ
    calc
      (1 - 3 * X) * (perfectLatticeSeries ℤ ^ 2 - perfectLatticeSeries ℤ)
          = X * ((1 - 3 * X) * motzkinPrefixSeries ℤ) * perfectLatticeSeries ℤ := by
            linear_combination (1 - 3 * X) * perfectLatticeSeries ℤ * hA
      _ = X := by rw [one_sub_three_X_mul_motzkinPrefixSeries_int, mul_assoc,
          one_sub_motzkinMultiplierSeries_mul_perfectLatticeSeries, mul_one]
  simpa [map_ofNat] using congrArg (PowerSeries.map (Int.castRingHom R)) hint

/-- Quadratic identity $A(X)^2 - A(X) = X (1 - 3X)^{-1}$ over any ring `R`. -/
theorem perfectLatticeSeries_sq_sub_eq :
    perfectLatticeSeries R ^ 2 - perfectLatticeSeries R = X * invOneSubThreeX R := by
  have hint : perfectLatticeSeries ℤ ^ 2 - perfectLatticeSeries ℤ = X * invOneSubThreeX ℤ := by
    calc
      perfectLatticeSeries ℤ ^ 2 - perfectLatticeSeries ℤ
          = invOneSubThreeX ℤ *
              ((1 - 3 * X) * (perfectLatticeSeries ℤ ^ 2 - perfectLatticeSeries ℤ)) := by
            rw [← mul_assoc, invOneSubThreeX_mul_one_sub_three_mul_X, one_mul]
      _ = X * invOneSubThreeX ℤ := by
            rw [one_sub_three_X_mul_perfectLatticeSeries_sq_sub, mul_comm]
  simpa using congrArg (PowerSeries.map (Int.castRingHom R)) hint

/-- Row-sum quadratic identity $A(X)^2 = A(X) + X (1 - 3X)^{-1}$ over any ring `R`. -/
theorem perfectLatticeSeries_sq_eq :
    perfectLatticeSeries R ^ 2 = perfectLatticeSeries R + X * invOneSubThreeX R := by
  rw [← perfectLatticeSeries_sq_sub_eq R, add_sub_cancel]

end RingSeries

section CommRingSeries
variable (R : Type*) [CommRing R]

/-- Quadratic identity $(1 + 2 X g(X))^2 = (1 + X)(1 - 3X)^{-1}$ over any commutative ring `R`. -/
theorem sq_one_add_two_mul_X_mul_motzkinPrefixSeries :
    (1 + 2 * X * motzkinPrefixSeries R) ^ 2 = (1 + X) * invOneSubThreeX R := by
  have h2A : 1 + 2 * X * motzkinPrefixSeries R = 2 * perfectLatticeSeries R - 1 := by
    linear_combination -2 * perfectLatticeSeries_eq_one_add_X_mul_motzkinPrefixSeries R
  rw [h2A]
  linear_combination 4 * perfectLatticeSeries_sq_eq R - one_sub_three_mul_X_mul_invOneSubThreeX R

private theorem derivative_perfectLatticeSeries_ode_int :
    (1 - 2 * X - 3 * X ^ 2 : ℤ⟦X⟧) * d⁄dX (perfectLatticeSeries ℤ) -
      2 * perfectLatticeSeries ℤ + 1 = 0 := by
  let A := perfectLatticeSeries ℤ
  let B : ℤ⟦X⟧ := 2 * A - 1
  have hB_sq : (1 - 3 * X) * B ^ 2 = 1 + X := by
    have h2A : B = 1 + 2 * X * motzkinPrefixSeries ℤ := by
      dsimp [B, A]
      linear_combination 2 * perfectLatticeSeries_eq_one_add_X_mul_motzkinPrefixSeries ℤ
    rw [h2A, sq_one_add_two_mul_X_mul_motzkinPrefixSeries]
    calc
      (1 - 3 * X) * ((1 + X) * invOneSubThreeX ℤ)
          = (1 + X) * ((1 - 3 * X) * invOneSubThreeX ℤ) := by ring
      _ = 1 + X := by rw [one_sub_three_mul_X_mul_invOneSubThreeX, mul_one]
  have hd : d⁄dX ((1 - 3 * X) * B ^ 2) = d⁄dX (1 + X : ℤ⟦X⟧) := congrArg (d⁄dX) hB_sq
  have hd_lhs : d⁄dX ((1 - 3 * X) * B ^ 2) = -3 * B ^ 2 + 4 * (1 - 3 * X) * B * d⁄dX A := by
    have hdB : d⁄dX B = 2 * d⁄dX A := by
      dsimp [B]; rw [map_sub, derivative_one, sub_zero, show (2 * A : ℤ⟦X⟧) = C 2 * A by simp,
        Derivation.leibniz, derivative_C, smul_zero, add_zero, smul_eq_mul]; simp
    have hd1 : d⁄dX (1 - 3 * X : ℤ⟦X⟧) = -3 := by
      rw [map_sub, derivative_one, zero_sub, show (3 * X : ℤ⟦X⟧) = C 3 * X by simp,
        Derivation.leibniz, derivative_X, derivative_C, smul_eq_mul, smul_zero, add_zero]; simp
    rw [Derivation.leibniz, derivative_pow, hdB, hd1]
    simp only [smul_eq_mul, Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  rw [hd_lhs, show d⁄dX (1 + X : ℤ⟦X⟧) = 1 by rw [map_add, derivative_one, derivative_X, zero_add]]
    at hd
  have hcomb : 4 * B * ((1 + X) * (1 - 3 * X) * d⁄dX A - B) = 0 := by
    linear_combination (1 + X) * hd - hB_sq
  have hunitB : IsUnit B := by rw [isUnit_iff_constantCoeff]; dsimp [B, A]; simp [map_ofNat]
  have h4 : (4 : ℤ⟦X⟧) * ((1 + X) * (1 - 3 * X) * d⁄dX A - B) = 0 :=
    hunitB.mul_left_cancel (by linear_combination hcomb)
  have hzero : (1 + X) * (1 - 3 * X) * d⁄dX A - B = 0 := by
    ext n; have hn := congrArg (coeff n) h4
    rw [show (4 : ℤ⟦X⟧) = C 4 by simp, coeff_C_mul, map_zero] at hn
    exact (mul_eq_zero.mp hn).resolve_left (by decide)
  dsimp [B, A] at hzero ⊢; linear_combination hzero

/-- **Formal linear differential equation for $A(X)$:**
$(1 - 2X - 3X^2) A'(X) - 2 A(X) + 1 = 0$ over any commutative ring `R`. -/
theorem derivative_perfectLatticeSeries_ode :
    (1 - 2 * X - 3 * X ^ 2) * d⁄dX (perfectLatticeSeries R) -
      2 * perfectLatticeSeries R + 1 = 0 := by
  have h := congrArg (PowerSeries.map (Int.castRingHom R)) derivative_perfectLatticeSeries_ode_int
  simpa only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat, map_X, map_zero,
    ← derivative_map, map_perfectLatticeSeries] using h

/-- **Formal linear differential equation for $g(X)$:**
$X(1 + X)(1 - 3X) g'(X) + (1 - 4X - 3X^2) g(X) - 1 = 0$ over any commutative ring `R`. -/
theorem derivative_motzkinPrefixSeries_ode :
    X * (1 + X) * (1 - 3 * X) * d⁄dX (motzkinPrefixSeries R) +
      (1 - 4 * X - 3 * X ^ 2) * motzkinPrefixSeries R - 1 = 0 := by
  have hA := derivative_perfectLatticeSeries_ode R
  rw [perfectLatticeSeries_eq_one_add_X_mul_motzkinPrefixSeries, map_add, derivative_one,
    zero_add, Derivation.leibniz, derivative_X] at hA
  simp only [smul_eq_mul] at hA; linear_combination hA

section Radical
variable [Invertible (2 : R)]
/-- Closed radical formula $2 X f(X) = 1 - X - \sqrt{1 - 2X - 3X^2}$ over any commutative ring `R`
in which `2` is invertible. -/
theorem two_mul_X_mul_motzkinMultiplierSeries_eq_sub_posSqrt :
    2 * X * motzkinMultiplierSeries R = 1 - X - posSqrt (motzkinDiscriminant R) := by
  rw [motzkinMultiplierSeries_def, ← mul_assoc, show (2 * X * X : R⟦X⟧) = 2 * X ^ 2 by ring]
  exact two_mul_X_sq_mul_motzkinSeries_eq_sub_posSqrt R

/-- Formal square root $\sqrt{\frac{1 + X}{1 - 3X}} \in R\llbracket X \rrbracket$ with constant
coefficient `1`. -/
noncomputable def motzkinRatioSqrt : R⟦X⟧ := posSqrt ((1 + X) * invOneSubThreeX R)
/-- Unfolding formula for `motzkinRatioSqrt`. -/
theorem motzkinRatioSqrt_def : motzkinRatioSqrt R = posSqrt ((1 + X) * invOneSubThreeX R) := rfl
@[simp] theorem constantCoeff_motzkinRatioSqrt : constantCoeff (motzkinRatioSqrt R) = 1 :=
  constantCoeff_posSqrt _
theorem motzkinRatioSqrt_sq : motzkinRatioSqrt R ^ 2 = (1 + X) * invOneSubThreeX R :=
  posSqrt_sq (by simp)

/-- Formal radical identity $1 + 2 X g(X) = \sqrt{\frac{1 + X}{1 - 3X}}$ over any commutative
ring `R` in which `2` is invertible. -/
theorem one_add_two_X_mul_motzkinPrefixSeries_eq_motzkinRatioSqrt :
    1 + 2 * X * motzkinPrefixSeries R = motzkinRatioSqrt R :=
  eq_posSqrt_of_sq_eq (by simp) (sq_one_add_two_mul_X_mul_motzkinPrefixSeries R)

/-- **Formal radical generating function for $g(X)$:**
$2 X g(X) = \sqrt{\frac{1 + X}{1 - 3X}} - 1$. -/
theorem two_mul_X_mul_motzkinPrefixSeries_eq_motzkinRatioSqrt_sub_one :
    2 * X * motzkinPrefixSeries R = motzkinRatioSqrt R - 1 := by
  linear_combination one_add_two_X_mul_motzkinPrefixSeries_eq_motzkinRatioSqrt R

/-- **Formal radical generating function for $A(X)$:**
$A(X) = \frac{1}{2}\left(1 + \sqrt{\frac{1 + X}{1 - 3X}}\right)$. -/
theorem perfectLatticeSeries_eq_half_one_add_motzkinRatioSqrt :
    perfectLatticeSeries R = C (⅟(2 : R)) * (1 + motzkinRatioSqrt R) := by
  have h2 : (2 : R⟦X⟧) * perfectLatticeSeries R = 1 + motzkinRatioSqrt R := by
    rw [← one_add_two_X_mul_motzkinPrefixSeries_eq_motzkinRatioSqrt R,
      perfectLatticeSeries_eq_one_add_X_mul_motzkinPrefixSeries R]; ring
  calc
    perfectLatticeSeries R
        = C (⅟(2 : R)) * ((2 : R⟦X⟧) * perfectLatticeSeries R) := by
          rw [← mul_assoc, show (2 : R⟦X⟧) = C 2 by simp [map_ofNat], ← map_mul, invOf_mul_self,
            map_one, one_mul]
    _ = C (⅟(2 : R)) * (1 + motzkinRatioSqrt R) := by rw [h2]
end Radical
end CommRingSeries

section Recurrences

/-- Shift-free three-term recurrence $(n + 2) a_{n + 2} = 2 (n + 2) a_{n + 1} + 3 n a_n$ for
OEIS A005773. -/
theorem perfectLatticeCount_add_two_mul (n : ℕ) :
    (n + 2) * perfectLatticeCount (n + 2) =
      2 * (n + 2) * perfectLatticeCount (n + 1) + 3 * n * perfectLatticeCount n := by
  have h := congrArg (coeff (n + 1)) derivative_perfectLatticeSeries_ode_int
  have hterm1 : coeff (n + 1)
      ((1 - 2 * X - 3 * X ^ 2 : ℤ⟦X⟧) * d⁄dX (perfectLatticeSeries ℤ)) =
      ((n + 2 : ℕ) : ℤ) * (perfectLatticeCount (n + 2) : ℤ) -
        2 * ((n + 1 : ℕ) : ℤ) * (perfectLatticeCount (n + 1) : ℤ) -
        3 * (n : ℤ) * (perfectLatticeCount n : ℤ) := by
    have hexp : (1 - 2 * X - 3 * X ^ 2 : ℤ⟦X⟧) * d⁄dX (perfectLatticeSeries ℤ) =
        d⁄dX (perfectLatticeSeries ℤ) -
          C 2 * (X * d⁄dX (perfectLatticeSeries ℤ)) -
          C 3 * (X ^ 2 * d⁄dX (perfectLatticeSeries ℤ)) := by
      simp only [map_ofNat]; ring
    rw [hexp, map_sub, map_sub, coeff_C_mul, coeff_C_mul, coeff_derivative, coeff_succ_X_mul,
      coeff_derivative, coeff_perfectLatticeSeries, coeff_perfectLatticeSeries]
    have hx2 : coeff (n + 1) (X ^ 2 * d⁄dX (perfectLatticeSeries ℤ)) =
        (n : ℤ) * (perfectLatticeCount n : ℤ) := by
      rw [coeff_X_pow_mul']; cases n with
      | zero => simp
      | succ m =>
        simp only [show 2 ≤ m + 1 + 1 by omega, ↓reduceIte, show m + 1 + 1 - 2 = m by omega,
          coeff_derivative, coeff_perfectLatticeSeries]
        push_cast; ring
    rw [hx2]; push_cast; ring
  have hterm2 : coeff (n + 1) (2 * perfectLatticeSeries ℤ) =
      2 * (perfectLatticeCount (n + 1) : ℤ) := by
    rw [show (2 * perfectLatticeSeries ℤ : ℤ⟦X⟧) = C 2 * perfectLatticeSeries ℤ by simp,
      coeff_C_mul, coeff_perfectLatticeSeries]
  rw [map_add, map_sub, hterm1, hterm2, coeff_one, ite_eq_right (Nat.succ_ne_zero n), add_zero,
    map_zero] at h
  exact_mod_cast (show (((n + 2) * perfectLatticeCount (n + 2) : ℕ) : ℤ) =
      ((2 * (n + 2) * perfectLatticeCount (n + 1) + 3 * n * perfectLatticeCount n : ℕ) : ℤ) by
    push_cast at h ⊢; linarith)

/-- Three-term recurrence $n a_n = 2 n a_{n - 1} + 3 (n - 2) a_{n - 2}$ for all $n \ge 2$. -/
theorem mul_perfectLatticeCount_eq {n : ℕ} (hn : 2 ≤ n) :
    n * perfectLatticeCount n =
      2 * n * perfectLatticeCount (n - 1) + 3 * (n - 2) * perfectLatticeCount (n - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn; simpa using perfectLatticeCount_add_two_mul m

/-- Shift-free three-term recurrence
$(n + 3)\,\mathcal{MP}_{n + 2} = 2 (n + 3)\,\mathcal{MP}_{n + 1} + 3 (n + 1)\,\mathcal{MP}_n$. -/
theorem motzkinPrefixCount_add_two_mul (n : ℕ) :
    (n + 3) * motzkinPrefixCount (n + 2) =
      2 * (n + 3) * motzkinPrefixCount (n + 1) + 3 * (n + 1) * motzkinPrefixCount n := by
  simpa [show n + 1 + 2 = n + 3 by omega] using perfectLatticeCount_add_two_mul (n + 1)

/-- Three-term recurrence
$(n + 1)\,\mathcal{MP}_n = 2 (n + 1)\,\mathcal{MP}_{n - 1} + 3 (n - 1)\,\mathcal{MP}_{n - 2}$ for
$n \ge 2$. -/
theorem succ_mul_motzkinPrefixCount_eq {n : ℕ} (hn : 2 ≤ n) :
    (n + 1) * motzkinPrefixCount n =
      2 * (n + 1) * motzkinPrefixCount (n - 1) + 3 * (n - 1) * motzkinPrefixCount (n - 2) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa [show m + 2 + 1 = m + 3 by omega] using motzkinPrefixCount_add_two_mul m

/-- Shift-free inhomogeneous Motzkin recurrence $a_{n + 2} = 3 a_{n + 1} - M_n$ over $\mathbb{Z}$.
-/
theorem perfectLatticeCount_add_two_eq_three_mul_sub_motzkin_int (n : ℕ) :
    (perfectLatticeCount (n + 2) : ℤ) =
      3 * (perfectLatticeCount (n + 1) : ℤ) - (Nat.motzkin n : ℤ) := by
  have h := congrArg (coeff (n + 1)) (one_sub_three_X_mul_motzkinPrefixSeries ℤ)
  rw [show (1 - 3 * X : ℤ⟦X⟧) * motzkinPrefixSeries ℤ =
      motzkinPrefixSeries ℤ - C 3 * (X * motzkinPrefixSeries ℤ) by simp only [map_ofNat]; ring,
    map_sub, coeff_C_mul, coeff_succ_X_mul, coeff_motzkinPrefixSeries, coeff_motzkinPrefixSeries,
    ← perfectLatticeCount_succ, ← perfectLatticeCount_succ, map_sub, coeff_one,
    ite_eq_right (Nat.succ_ne_zero n), zero_sub, coeff_succ_motzkinMultiplierSeries] at h
  linarith

/-- **Inhomogeneous Motzkin relation over $\mathbb{Z}$:** $a_{n + 1} = 3 a_n - M_{n - 1}$ for
$n \ge 1$. -/
theorem perfectLatticeCount_succ_eq_three_mul_sub_motzkin_int {n : ℕ} (hn : 1 ≤ n) :
    (perfectLatticeCount (n + 1) : ℤ) =
      3 * (perfectLatticeCount n : ℤ) - (Nat.motzkin (n - 1) : ℤ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simpa using perfectLatticeCount_add_two_eq_three_mul_sub_motzkin_int m

/-- Upper bound $M_{n - 1} \le 3 a_n$ for all $n \ge 1$. -/
theorem motzkin_le_three_mul_perfectLatticeCount {n : ℕ} (hn : 1 ≤ n) :
    Nat.motzkin (n - 1) ≤ 3 * perfectLatticeCount n := by
  have h := perfectLatticeCount_succ_eq_three_mul_sub_motzkin_int hn
  have hpos : (0 : ℤ) ≤ (perfectLatticeCount (n + 1) : ℤ) := Int.natCast_nonneg _
  exact_mod_cast (show (Nat.motzkin (n - 1) : ℤ) ≤ ((3 * perfectLatticeCount n : ℕ) : ℤ) by
    push_cast; linarith)

/-- **Inhomogeneous Motzkin relation over $\mathbb{N}$:** $a_{n + 1} = 3 a_n - M_{n - 1}$ for
$n \ge 1$. -/
theorem perfectLatticeCount_succ_eq_three_mul_sub_motzkin {n : ℕ} (hn : 1 ≤ n) :
    perfectLatticeCount (n + 1) = 3 * perfectLatticeCount n - Nat.motzkin (n - 1) := by
  have h := perfectLatticeCount_succ_eq_three_mul_sub_motzkin_int hn
  have hle := motzkin_le_three_mul_perfectLatticeCount hn
  omega

/-- Convolution identity $\sum_{k=0}^n a_k a_{n - k} = a_n + 3^{n - 1}$ for $n \ge 1$. -/
theorem sum_antidiagonal_perfectLatticeCount {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.range (n + 1), perfectLatticeCount k * perfectLatticeCount (n - k) =
      perfectLatticeCount n + 3 ^ (n - 1) := by
  have h := congrArg (coeff n) (perfectLatticeSeries_sq_eq ℤ)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ coeff i (perfectLatticeSeries ℤ) * coeff j (perfectLatticeSeries ℤ)),
    map_add, coeff_perfectLatticeSeries, coeff_succ_X_mul, coeff_invOneSubThreeX] at h
  simp only [coeff_perfectLatticeSeries] at h
  exact_mod_cast h

/-- Boundary-separated convolution recurrence $a_n = 3^{n - 1} - \sum_{k=1}^{n - 1} a_k a_{n - k}$
over $\mathbb{Z}$ for $n \ge 1$. -/
theorem perfectLatticeCount_eq_three_pow_sub_sum {n : ℕ} (hn : 1 ≤ n) :
    (perfectLatticeCount n : ℤ) =
      (3 : ℤ) ^ (n - 1) -
        ∑ k ∈ Finset.Ico 1 n, (perfectLatticeCount k : ℤ) * (perfectLatticeCount (n - k) : ℤ) := by
  have hsum := congrArg (Nat.cast : ℕ → ℤ) (sum_antidiagonal_perfectLatticeCount hn)
  rw [Finset.sum_range_succ, Nat.sub_self, perfectLatticeCount_zero, mul_one,
    Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hn, Nat.sub_zero,
    perfectLatticeCount_zero, one_mul] at hsum
  push_cast at hsum; linarith

/-- Evaluation $a_4 = 13$. -/
theorem perfectLatticeCount_four : perfectLatticeCount 4 = 13 := by
  rw [perfectLatticeCount_succ_eq_three_mul_sub_motzkin (by decide), perfectLatticeCount_three,
    Nat.motzkin_two]
/-- Evaluation $\mathcal{MP}_3 = 13$. -/
theorem motzkinPrefixCount_three : motzkinPrefixCount 3 = 13 := perfectLatticeCount_four
/-- Evaluation $a_5 = 35$. -/
theorem perfectLatticeCount_five : perfectLatticeCount 5 = 35 := by
  rw [perfectLatticeCount_succ_eq_three_mul_sub_motzkin (by decide), perfectLatticeCount_four,
    Nat.motzkin_three]
/-- Evaluation $\mathcal{MP}_4 = 35$. -/
theorem motzkinPrefixCount_four : motzkinPrefixCount 4 = 35 := perfectLatticeCount_five
/-- Evaluation $a_6 = 96$. -/
theorem perfectLatticeCount_six : perfectLatticeCount 6 = 96 := by
  rw [perfectLatticeCount_succ_eq_three_mul_sub_motzkin (by decide), perfectLatticeCount_five,
    Nat.motzkin_four]
/-- Evaluation $\mathcal{MP}_5 = 96$. -/
theorem motzkinPrefixCount_five : motzkinPrefixCount 5 = 96 := perfectLatticeCount_six
/-- Evaluation $a_7 = 267$. -/
theorem perfectLatticeCount_seven : perfectLatticeCount 7 = 267 := by
  rw [perfectLatticeCount_succ_eq_three_mul_sub_motzkin (by decide), perfectLatticeCount_six,
    Nat.motzkin_five]
/-- Evaluation $\mathcal{MP}_6 = 267$. -/
theorem motzkinPrefixCount_six : motzkinPrefixCount 6 = 267 := perfectLatticeCount_seven
/-- Evaluation $a_8 = 750$. -/
theorem perfectLatticeCount_eight : perfectLatticeCount 8 = 750 := by
  rw [perfectLatticeCount_succ_eq_three_mul_sub_motzkin (by decide), perfectLatticeCount_seven,
    Nat.motzkin_six]
/-- Evaluation $\mathcal{MP}_7 = 750$. -/
theorem motzkinPrefixCount_seven : motzkinPrefixCount 7 = 750 := perfectLatticeCount_eight
/-- Evaluation $a_9 = 2123$. -/
theorem perfectLatticeCount_nine : perfectLatticeCount 9 = 2123 := by
  have hm7 : Nat.motzkin 7 = 127 := by
    rw [Nat.motzkin_add_two]; simp [Finset.sum_range_succ, Nat.motzkin_two, Nat.motzkin_three,
      Nat.motzkin_four, Nat.motzkin_five, Nat.motzkin_six]
  rw [perfectLatticeCount_succ_eq_three_mul_sub_motzkin (by decide), perfectLatticeCount_eight]
  simpa using congrArg (2250 - ·) hm7
/-- Evaluation $\mathcal{MP}_8 = 2123$. -/
theorem motzkinPrefixCount_eight : motzkinPrefixCount 8 = 2123 := perfectLatticeCount_nine

end Recurrences

section RealAnalytic
/-- Closed-form real generating function $\frac{1}{2}\left(1 + \sqrt{\frac{1 + x}{1 - 3x}}\right)$
of OEIS A005773 on $(-1, 1 / 3)$. -/
noncomputable def perfectLatticeRealGenFun (x : ℝ) : ℝ :=
  (1 + Real.sqrt ((1 + x) / (1 - 3 * x))) / 2
/-- Unfolding formula for `perfectLatticeRealGenFun`. -/
theorem perfectLatticeRealGenFun_def (x : ℝ) :
    perfectLatticeRealGenFun x = (1 + Real.sqrt ((1 + x) / (1 - 3 * x))) / 2 := rfl
/-- Closed-form real generating function $\frac{1}{2x}\left(\sqrt{\frac{1 + x}{1 - 3x}} - 1\right)$
of the Motzkin-prefix sequence on $(-1, 1 / 3) \setminus \{0\}$. -/
noncomputable def motzkinPrefixRealGenFun (x : ℝ) : ℝ :=
  (Real.sqrt ((1 + x) / (1 - 3 * x)) - 1) / (2 * x)
/-- Unfolding formula for `motzkinPrefixRealGenFun`. -/
theorem motzkinPrefixRealGenFun_def (x : ℝ) :
    motzkinPrefixRealGenFun x = (Real.sqrt ((1 + x) / (1 - 3 * x)) - 1) / (2 * x) := rfl

private lemma summable_norm_perfectLatticeCount {x : ℝ} (hx : |x| < 1 / 3) :
    Summable fun n : ℕ ↦ ‖(perfectLatticeCount n : ℝ) * x ^ n‖ := by
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
    (summable_geometric_of_lt_one (by positivity) (by linarith) : Summable fun n ↦ (3 * |x|) ^ n)
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Nat.abs_cast, mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast perfectLatticeCount_le_three_pow n)
    (pow_nonneg (abs_nonneg x) n)

/-- Absolute summability of $\sum_{n \ge 0} a_n x^n$ on $|x| < 1 / 3$. -/
theorem summable_perfectLatticeCount {x : ℝ} (hx : |x| < 1 / 3) :
    Summable fun n : ℕ ↦ (perfectLatticeCount n : ℝ) * x ^ n :=
  (summable_norm_perfectLatticeCount hx).of_norm

/-- Summability of $\sum_{n \ge 0} \mathcal{MP}_n x^n$ on $|x| < 1 / 3$. -/
theorem summable_motzkinPrefixCount {x : ℝ} (hx : |x| < 1 / 3) :
    Summable fun n : ℕ ↦ (motzkinPrefixCount n : ℝ) * x ^ n := by
  refine Summable.of_norm_bounded
    (summable_geometric_of_lt_one (by positivity) (by linarith) : Summable fun n ↦ (3 * |x|) ^ n)
    fun n ↦ ?_
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Nat.abs_cast, mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast motzkinPrefixCount_le_three_pow n)
    (pow_nonneg (abs_nonneg x) n)

private lemma tsum_perfectLatticeCount_sq_eq {x : ℝ} (hx : |x| < 1 / 3) :
    (2 * (∑' n : ℕ, (perfectLatticeCount n : ℝ) * x ^ n) - 1) ^ 2 = (1 + x) / (1 - 3 * x) := by
  set S := ∑' n : ℕ, (perfectLatticeCount n : ℝ) * x ^ n
  have hsn := summable_norm_perfectLatticeCount hx
  have hant : ∀ n : ℕ,
      (∑ kl ∈ Finset.antidiagonal n,
        ((perfectLatticeCount kl.1 : ℝ) * x ^ kl.1) *
          ((perfectLatticeCount kl.2 : ℝ) * x ^ kl.2)) =
      (perfectLatticeCount n : ℝ) * x ^ n +
        coeff n (X * invOneSubThreeX ℝ) * x ^ n := fun n ↦ by
    have hpow : ∑ kl ∈ Finset.antidiagonal n,
        ((perfectLatticeCount kl.1 : ℝ) * x ^ kl.1) * ((perfectLatticeCount kl.2 : ℝ) * x ^ kl.2) =
        (∑ kl ∈ Finset.antidiagonal n,
          (perfectLatticeCount kl.1 : ℝ) * (perfectLatticeCount kl.2 : ℝ)) * x ^ n := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun kl hkl ↦ by
        rw [← Finset.mem_antidiagonal.mp hkl, pow_add]; ring
    have hps := congrArg (coeff n) (perfectLatticeSeries_sq_eq ℝ)
    rw [sq, coeff_mul, map_add] at hps
    simp only [coeff_perfectLatticeSeries] at hps; rw [hpow, hps, add_mul]
  have h3x : |3 * x| < 1 := by rw [abs_mul]; norm_num; linarith
  have hsum_geo : Summable fun n : ℕ ↦ coeff n (X * invOneSubThreeX ℝ) * x ^ n := by
    rw [← summable_nat_add_iff 1]
    refine ((summable_geometric_of_abs_lt_one h3x).mul_left x).congr fun n ↦ ?_
    rw [coeff_succ_X_mul, coeff_invOneSubThreeX, pow_succ', mul_pow]; ring
  have htsum_geo : (∑' n : ℕ, coeff n (X * invOneSubThreeX ℝ) * x ^ n) = x / (1 - 3 * x) := by
    rw [Summable.tsum_eq_zero_add hsum_geo]
    simp only [coeff_zero_X_mul, pow_zero, mul_one, zero_add]
    have hcongr : (fun n : ℕ ↦ coeff (n + 1) (X * invOneSubThreeX ℝ) * x ^ (n + 1)) =
        fun n : ℕ ↦ x * (3 * x) ^ n := by
      ext n; rw [coeff_succ_X_mul, coeff_invOneSubThreeX, pow_succ', mul_pow]; ring
    rw [hcongr, tsum_mul_left, tsum_geometric_of_abs_lt_one h3x, div_eq_mul_inv]
  have hS2 : S * S = S + x / (1 - 3 * x) := by
    rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsn hsn, tsum_congr hant,
      Summable.tsum_add (summable_perfectLatticeCount hx) hsum_geo, htsum_geo]
  have hden : 1 - 3 * x ≠ 0 := by linarith [abs_lt.mp hx]
  rw [show (2 * S - 1) ^ 2 = 4 * (S * S - S) + 1 by ring,
    show S * S - S = x / (1 - 3 * x) by linarith [hS2]]
  refine (eq_div_iff hden).mpr ?_
  calc
    (4 * (x / (1 - 3 * x)) + 1) * (1 - 3 * x)
        = 4 * (x / (1 - 3 * x) * (1 - 3 * x)) + (1 - 3 * x) := by ring
    _ = 1 + x := by rw [div_mul_cancel₀ _ hden]; ring

private lemma continuousOn_tsum_perfectLatticeCount {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1 / 3) :
    ContinuousOn (fun y : ℝ ↦ ∑' n : ℕ, (perfectLatticeCount n : ℝ) * y ^ n) (Set.Icc (-r) r) := by
  refine continuousOn_tsum (fun n ↦ by fun_prop)
    (summable_geometric_of_lt_one (by positivity) (by linarith) : Summable fun n ↦ (3 * r) ^ n)
    fun n y hy ↦ ?_
  rw [norm_mul, norm_pow, Real.norm_eq_abs, Nat.abs_cast, mul_pow]
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast perfectLatticeCount_le_three_pow n)
    (pow_nonneg (abs_nonneg y) n)).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) (abs_le.mpr hy) n) (by positivity))

/-- **Real analytic generating function for OEIS A005773 (`HasSum` form):** for $|x| < 1 / 3$,
$\sum_{n=0}^{\infty} a_n x^n = \frac{1}{2}\left(1 + \sqrt{\frac{1 + x}{1 - 3x}}\right)$. -/
theorem hasSum_perfectLatticeCount {x : ℝ} (hx : |x| < 1 / 3) :
    HasSum (fun n : ℕ ↦ (perfectLatticeCount n : ℝ) * x ^ n)
      ((1 + Real.sqrt ((1 + x) / (1 - 3 * x))) / 2) := by
  set S : ℝ → ℝ := fun y ↦ ∑' n : ℕ, (perfectLatticeCount n : ℝ) * y ^ n
  have hpos : 0 ≤ 2 * S x - 1 := by
    by_contra hneg; push Not at hneg
    let r : ℝ := (|x| + 1 / 3) / 2
    have hr0 : 0 ≤ r := by positivity
    have hr_lt : r < 1 / 3 := by dsimp [r]; linarith
    have hxr : |x| ≤ r := by dsimp [r]; linarith
    have hsub : Set.uIcc 0 x ⊆ Set.Icc (-r) r := fun y hy ↦ by
      rcases Set.mem_uIcc.mp hy with ⟨_, _⟩ | ⟨_, _⟩ <;>
        exact ⟨by linarith [(abs_le.mp hxr).1], by linarith [(abs_le.mp hxr).2]⟩
    have hcont : ContinuousOn (fun y ↦ 2 * S y - 1) (Set.uIcc 0 x) :=
      (continuousOn_const.mul
        ((continuousOn_tsum_perfectLatticeCount hr0 hr_lt).mono hsub)).sub continuousOn_const
    have hS0 : 2 * S 0 - 1 = 1 := by
      have h0 : S 0 = 1 := by
        dsimp [S]; rw [tsum_eq_single 0 (fun n hn ↦ by simp [zero_pow hn])]; simp
      linarith
    rcases intermediate_value_uIcc hcont
      (Set.mem_uIcc.mpr (Or.inr ⟨hneg.le, by linarith⟩)) with ⟨z, hz_mem, hz_eq⟩
    dsimp only at hz_eq
    have hz_lt : |z| < 1 / 3 := lt_of_le_of_lt (abs_le.mpr (hsub hz_mem)) hr_lt
    have hz_sq := tsum_perfectLatticeCount_sq_eq hz_lt
    change (2 * S z - 1) ^ 2 = (1 + z) / (1 - 3 * z) at hz_sq
    rw [hz_eq, zero_pow (by decide)] at hz_sq
    linarith [div_pos (by linarith [(abs_lt.mp hz_lt).1] : 0 < 1 + z)
      (by linarith [(abs_lt.mp hz_lt).2] : 0 < 1 - 3 * z)]
  have hsqrt : Real.sqrt ((1 + x) / (1 - 3 * x)) = 2 * S x - 1 := by
    rw [← tsum_perfectLatticeCount_sq_eq hx, Real.sqrt_sq hpos]
  rw [show (1 + Real.sqrt ((1 + x) / (1 - 3 * x))) / 2 = S x by linarith]
  exact (summable_perfectLatticeCount hx).hasSum

/-- **Real analytic generating function for OEIS A005773 (`tsum` form):** for $|x| < 1 / 3$,
$\sum_{n=0}^{\infty} a_n x^n = \frac{1}{2}\left(1 + \sqrt{\frac{1 + x}{1 - 3x}}\right)$. -/
theorem tsum_perfectLatticeCount {x : ℝ} (hx : |x| < 1 / 3) :
    (∑' n : ℕ, (perfectLatticeCount n : ℝ) * x ^ n) =
      (1 + Real.sqrt ((1 + x) / (1 - 3 * x))) / 2 :=
  (hasSum_perfectLatticeCount hx).tsum_eq

/-- **Real analytic generating function for Motzkin prefixes (`HasSum` form):** for $|x| < 1 / 3$
with $x \ne 0$,
$\sum_{n=0}^{\infty} \mathcal{MP}_n x^n = \frac{1}{2x}\left(\sqrt{\frac{1 + x}{1 - 3x}} - 1\right)$.
-/
theorem hasSum_motzkinPrefixCount {x : ℝ} (hx : |x| < 1 / 3) (hx0 : x ≠ 0) :
    HasSum (fun n : ℕ ↦ (motzkinPrefixCount n : ℝ) * x ^ n)
      ((Real.sqrt ((1 + x) / (1 - 3 * x)) - 1) / (2 * x)) := by
  have hshift := (hasSum_nat_add_iff' 1).mpr (hasSum_perfectLatticeCount hx)
  simp only [Finset.sum_range_one, perfectLatticeCount_zero, Nat.cast_one, pow_zero, mul_one,
    perfectLatticeCount_succ] at hshift
  have hmul := hshift.mul_left x⁻¹
  have hval : x⁻¹ * ((1 + Real.sqrt ((1 + x) / (1 - 3 * x))) / 2 - 1) =
      (Real.sqrt ((1 + x) / (1 - 3 * x)) - 1) / (2 * x) := by
    refine (eq_div_iff (mul_ne_zero two_ne_zero hx0)).mpr ?_
    calc
      x⁻¹ * ((1 + Real.sqrt ((1 + x) / (1 - 3 * x))) / 2 - 1) * (2 * x)
          = (x⁻¹ * x) * ((1 + Real.sqrt ((1 + x) / (1 - 3 * x))) - 2) := by ring
      _ = Real.sqrt ((1 + x) / (1 - 3 * x)) - 1 := by rw [inv_mul_cancel₀ hx0]; ring
  rw [hval] at hmul
  refine hmul.congr_fun fun n ↦ ?_
  rw [pow_succ']
  calc
    (motzkinPrefixCount n : ℝ) * x ^ n
        = (x⁻¹ * x) * ((motzkinPrefixCount n : ℝ) * x ^ n) := by rw [inv_mul_cancel₀ hx0, one_mul]
    _ = x⁻¹ * ((motzkinPrefixCount n : ℝ) * (x * x ^ n)) := by ring

/-- **Real analytic generating function for Motzkin prefixes (`tsum` form):** for $|x| < 1 / 3$
with $x \ne 0$,
$\sum_{n=0}^{\infty} \mathcal{MP}_n x^n = \frac{1}{2x}\left(\sqrt{\frac{1 + x}{1 - 3x}} - 1\right)$.
-/
theorem tsum_motzkinPrefixCount {x : ℝ} (hx : |x| < 1 / 3) (hx0 : x ≠ 0) :
    (∑' n : ℕ, (motzkinPrefixCount n : ℝ) * x ^ n) =
      ((Real.sqrt ((1 + x) / (1 - 3 * x)) - 1) / (2 * x)) :=
  (hasSum_motzkinPrefixCount hx hx0).tsum_eq

private lemma hasDerivAt_ratioSqrt {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) (1 / 3)) :
    HasDerivAt (fun y : ℝ ↦ Real.sqrt ((1 + y) / (1 - 3 * y)))
      (2 / ((1 - 3 * x) ^ 2 * Real.sqrt ((1 + x) / (1 - 3 * x)))) x := by
  have h1 : 0 < 1 + x := by linarith [hx.1]
  have h2 : 0 < 1 - 3 * x := by linarith [hx.2]
  have hpos : 0 < (1 + x) / (1 - 3 * x) := div_pos h1 h2
  have hd_num : HasDerivAt (fun y : ℝ ↦ 1 + y) 1 x := (hasDerivAt_id x).const_add 1
  have hd_den : HasDerivAt (fun y : ℝ ↦ 1 - 3 * y) (-3) x := by
    simpa using ((hasDerivAt_id x).const_mul (3 : ℝ)).const_sub 1
  have hd_div : HasDerivAt (fun y : ℝ ↦ (1 + y) / (1 - 3 * y)) (4 / (1 - 3 * x) ^ 2) x :=
    (hd_num.div hd_den h2.ne').congr_deriv (by ring)
  refine (hd_div.sqrt hpos.ne').congr_deriv ?_
  have hsq : Real.sqrt ((1 + x) / (1 - 3 * x)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  field_simp [h2.ne', hsq]; ring

private lemma hasDerivAt_perfectLatticeRealGenFun {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) (1 / 3)) :
    HasDerivAt perfectLatticeRealGenFun
      (1 / ((1 - 3 * x) ^ 2 * Real.sqrt ((1 + x) / (1 - 3 * x)))) x := by
  have h2 : 0 < 1 - 3 * x := by linarith [hx.2]
  have hpos : 0 < (1 + x) / (1 - 3 * x) := div_pos (by linarith [hx.1]) h2
  have hsq : Real.sqrt ((1 + x) / (1 - 3 * x)) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  refine (((hasDerivAt_ratioSqrt hx).const_add 1).div_const 2).congr_deriv ?_
  field_simp [h2.ne', hsq]

/-- Differentiability of `perfectLatticeRealGenFun` at every $x \in (-1, 1 / 3)$. -/
theorem differentiableAt_perfectLatticeRealGenFun {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) (1 / 3)) :
    DifferentiableAt ℝ perfectLatticeRealGenFun x :=
  (hasDerivAt_perfectLatticeRealGenFun hx).differentiableAt

/-- **Real analytic differential equation for the closed-form OEIS A005773 generating function** on
$(-1, 1 / 3)$: $(1 - 2x - 3x^2) A'(x) - 2 A(x) + 1 = 0$. -/
theorem deriv_perfectLatticeRealGenFun_ode {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) (1 / 3)) :
    (1 - 2 * x - 3 * x ^ 2) * deriv perfectLatticeRealGenFun x -
      2 * perfectLatticeRealGenFun x + 1 = 0 := by
  have h2 : 0 < 1 - 3 * x := by linarith [hx.2]
  have hpos : 0 < (1 + x) / (1 - 3 * x) := div_pos (by linarith [hx.1]) h2
  rw [(hasDerivAt_perfectLatticeRealGenFun hx).deriv, perfectLatticeRealGenFun_def]
  set R := Real.sqrt ((1 + x) / (1 - 3 * x))
  have hR0 : R ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hR2 : R ^ 2 * (1 - 3 * x) = 1 + x := by
    dsimp [R]; rw [Real.sq_sqrt hpos.le, div_mul_cancel₀ _ h2.ne']
  rw [show 1 - 2 * x - 3 * x ^ 2 = (1 + x) * (1 - 3 * x) by ring, ← hR2]
  field_simp [h2.ne', hR0]; ring

/-- Differentiability of `motzkinPrefixRealGenFun` on $(-1, 1 / 3) \setminus \{0\}$. -/
theorem differentiableAt_motzkinPrefixRealGenFun {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) (1 / 3))
    (hx0 : x ≠ 0) : DifferentiableAt ℝ motzkinPrefixRealGenFun x := by
  have hd2 : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 x := by
    simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
  exact (((hasDerivAt_ratioSqrt hx).sub_const 1).div hd2
    (mul_ne_zero two_ne_zero hx0)).differentiableAt

/-- **Real analytic differential equation for the closed-form Motzkin-prefix generating function**
on $(-1, 1 / 3) \setminus \{0\}$:
$x(1 + x)(1 - 3x) g'(x) + (1 - 4x - 3x^2) g(x) - 1 = 0$. -/
theorem deriv_motzkinPrefixRealGenFun_ode {x : ℝ} (hx : x ∈ Set.Ioo (-1 : ℝ) (1 / 3))
    (hx0 : x ≠ 0) :
    x * (1 + x) * (1 - 3 * x) * deriv motzkinPrefixRealGenFun x +
      (1 - 4 * x - 3 * x ^ 2) * motzkinPrefixRealGenFun x - 1 = 0 := by
  have heq : motzkinPrefixRealGenFun =ᶠ[𝓝 x]
      fun y ↦ (perfectLatticeRealGenFun y - 1) / y := by
    filter_upwards [eventually_ne_nhds hx0] with y hy
    rw [motzkinPrefixRealGenFun_def, perfectLatticeRealGenFun_def]; field_simp [hy]; ring
  have hdA := (differentiableAt_perfectLatticeRealGenFun hx).hasDerivAt
  have hdg : HasDerivAt (fun y ↦ (perfectLatticeRealGenFun y - 1) / y)
      ((deriv perfectLatticeRealGenFun x * x - (perfectLatticeRealGenFun x - 1) * 1) / x ^ 2) x :=
    (hdA.sub_const 1).div (hasDerivAt_id x) hx0
  rw [heq.deriv_eq, hdg.deriv]
  have hA_ode := deriv_perfectLatticeRealGenFun_ode hx
  have hrel : perfectLatticeRealGenFun x = 1 + x * motzkinPrefixRealGenFun x := by
    rw [motzkinPrefixRealGenFun_def, perfectLatticeRealGenFun_def]
    refine (div_eq_iff (two_ne_zero' ℝ)).mpr ?_
    have hx2 : 2 * x ≠ 0 := mul_ne_zero two_ne_zero hx0
    calc
      1 + Real.sqrt ((1 + x) / (1 - 3 * x))
          = 2 + (Real.sqrt ((1 + x) / (1 - 3 * x)) - 1) / (2 * x) * (2 * x) := by
            rw [div_mul_cancel₀ _ hx2]; ring
      _ = (1 + x * ((Real.sqrt ((1 + x) / (1 - 3 * x)) - 1) / (2 * x))) * 2 := by ring
  rw [hrel] at hA_ode ⊢
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx0
  have hmul : x * (x * (1 + x) * (1 - 3 * x) *
      ((deriv perfectLatticeRealGenFun x * x - (1 + x * motzkinPrefixRealGenFun x - 1) * 1) /
        x ^ 2) + (1 - 4 * x - 3 * x ^ 2) * motzkinPrefixRealGenFun x - 1) =
      x * ((1 - 2 * x - 3 * x ^ 2) * deriv perfectLatticeRealGenFun x -
        2 * (1 + x * motzkinPrefixRealGenFun x) + 1) := by
    calc
      x * (x * (1 + x) * (1 - 3 * x) *
          ((deriv perfectLatticeRealGenFun x * x - (1 + x * motzkinPrefixRealGenFun x - 1) * 1) /
            x ^ 2) + (1 - 4 * x - 3 * x ^ 2) * motzkinPrefixRealGenFun x - 1)
          = (1 + x) * (1 - 3 * x) * (((deriv perfectLatticeRealGenFun x * x -
              x * motzkinPrefixRealGenFun x) / x ^ 2) * x ^ 2) +
              x * ((1 - 4 * x - 3 * x ^ 2) * motzkinPrefixRealGenFun x - 1) := by ring
      _ = x * ((1 - 2 * x - 3 * x ^ 2) * deriv perfectLatticeRealGenFun x -
            2 * (1 + x * motzkinPrefixRealGenFun x) + 1) := by rw [div_mul_cancel₀ _ hx2]; ring
  rw [hA_ode, mul_zero] at hmul
  exact (mul_eq_zero.mp hmul).resolve_left hx0

/-- Differentiability of $x \mapsto \sum_{n=0}^{\infty} a_n x^n$ on $|x| < 1 / 3$. -/
theorem differentiableAt_tsum_perfectLatticeCount {x : ℝ} (hx : |x| < 1 / 3) :
    DifferentiableAt ℝ (fun y : ℝ ↦ ∑' n : ℕ, (perfectLatticeCount n : ℝ) * y ^ n) x := by
  have heq : (fun y : ℝ ↦ ∑' n : ℕ, (perfectLatticeCount n : ℝ) * y ^ n) =ᶠ[𝓝 x]
      perfectLatticeRealGenFun := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with y hy
    exact tsum_perfectLatticeCount hy
  exact (differentiableAt_perfectLatticeRealGenFun
    ⟨by linarith [(abs_lt.mp hx).1], (abs_lt.mp hx).2⟩).congr_of_eventuallyEq heq

/-- **Real analytic differential equation for $\sum_{n=0}^{\infty} a_n x^n$** on $|x| < 1 / 3$. -/
theorem deriv_tsum_perfectLatticeCount_ode {x : ℝ} (hx : |x| < 1 / 3) :
    (1 - 2 * x - 3 * x ^ 2) *
        deriv (fun y : ℝ ↦ ∑' n : ℕ, (perfectLatticeCount n : ℝ) * y ^ n) x -
      2 * (∑' n : ℕ, (perfectLatticeCount n : ℝ) * x ^ n) + 1 = 0 := by
  have heq : (fun y : ℝ ↦ ∑' n : ℕ, (perfectLatticeCount n : ℝ) * y ^ n) =ᶠ[𝓝 x]
      perfectLatticeRealGenFun := by
    filter_upwards [(isOpen_lt continuous_abs continuous_const).mem_nhds hx] with y hy
    exact tsum_perfectLatticeCount hy
  rw [heq.deriv_eq, tsum_perfectLatticeCount hx, ← perfectLatticeRealGenFun_def]
  exact deriv_perfectLatticeRealGenFun_ode ⟨by linarith [(abs_lt.mp hx).1], (abs_lt.mp hx).2⟩

/-- Differentiability of $x \mapsto \sum_{n=0}^{\infty} \mathcal{MP}_n x^n$ on $|x| < 1 / 3$. -/
theorem differentiableAt_tsum_motzkinPrefixCount {x : ℝ} (hx : |x| < 1 / 3) :
    DifferentiableAt ℝ (fun y : ℝ ↦ ∑' n : ℕ, (motzkinPrefixCount n : ℝ) * y ^ n) x := by
  rcases eq_or_ne x 0 with rfl | hx0
  · let U : ℝ → ℝ := fun y ↦ ∑' n : ℕ, (motzkinPrefixCount (n + 1) : ℝ) * y ^ n
    have hcontU : ContinuousOn U (Set.Icc (-1 / 6) (1 / 6)) := by
      refine continuousOn_tsum (fun n ↦ by fun_prop)
        ((summable_geometric_of_lt_one (by positivity) (by norm_num) :
          Summable fun n : ℕ ↦ (1 / 2 : ℝ) ^ n).mul_left 3) (fun n y hy ↦ ?_)
      have hy_abs : |y| ≤ 1 / 6 := abs_le.mpr ⟨by linarith [hy.1], by linarith [hy.2]⟩
      rw [norm_mul, norm_pow, Real.norm_eq_abs, Nat.abs_cast]
      calc
        (motzkinPrefixCount (n + 1) : ℝ) * |y| ^ n ≤ (3 : ℝ) ^ (n + 1) * |y| ^ n :=
          mul_le_mul_of_nonneg_right
            (by exact_mod_cast motzkinPrefixCount_le_three_pow (n + 1))
            (pow_nonneg (abs_nonneg y) n)
        _ ≤ (3 : ℝ) ^ (n + 1) * (1 / 6 : ℝ) ^ n :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg y) hy_abs n) (by positivity)
        _ = 3 * (1 / 2 : ℝ) ^ n := by rw [pow_succ', mul_assoc, ← mul_pow]; norm_num
    have hU0 : ContinuousAt U 0 :=
      hcontU.continuousAt (Icc_mem_nhds (by norm_num) (by norm_num))
    refine (hasDerivAt_iff_tendsto_slope.mpr ?_).differentiableAt (f' := U 0)
    refine (hU0.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [nhdsWithin_le_nhds
      ((isOpen_lt continuous_abs continuous_const).mem_nhds (by norm_num : |(0 : ℝ)| < 1 / 3)),
      self_mem_nhdsWithin] with y hy hy0
    have hy_ne : y ≠ 0 := hy0
    rw [slope_def_field, Summable.tsum_eq_zero_add (summable_motzkinPrefixCount hy),
      show (∑' n : ℕ, (motzkinPrefixCount n : ℝ) * (0 : ℝ) ^ n) = 1 by
        rw [tsum_eq_single 0 (fun n hn ↦ by simp [zero_pow hn])]; simp]
    have htail : (∑' n : ℕ, (motzkinPrefixCount (n + 1) : ℝ) * y ^ (n + 1)) = y * U y := by
      simp_rw [pow_succ', ← mul_assoc, mul_comm _ y, mul_assoc]; exact tsum_mul_left
    simp only [motzkinPrefixCount_zero, Nat.cast_one, pow_zero, mul_one, htail, sub_zero,
      add_sub_cancel_left]
    exact (mul_div_cancel_left₀ (U y) hy_ne).symm
  · have heq : (fun y : ℝ ↦ ∑' n : ℕ, (motzkinPrefixCount n : ℝ) * y ^ n) =ᶠ[𝓝 x]
        motzkinPrefixRealGenFun := by
      filter_upwards [((isOpen_lt continuous_abs continuous_const).inter isOpen_ne).mem_nhds
        ⟨hx, hx0⟩] with y hy
      exact tsum_motzkinPrefixCount hy.1 hy.2
    exact (differentiableAt_motzkinPrefixRealGenFun
      ⟨by linarith [(abs_lt.mp hx).1], (abs_lt.mp hx).2⟩ hx0).congr_of_eventuallyEq heq

/-- **Real analytic differential equation for $\sum_{n=0}^{\infty} \mathcal{MP}_n x^n$** on the
entire convergence disk $|x| < 1 / 3$ (including $x = 0$). -/
theorem deriv_tsum_motzkinPrefixCount_ode {x : ℝ} (hx : |x| < 1 / 3) :
    x * (1 + x) * (1 - 3 * x) *
        deriv (fun y : ℝ ↦ ∑' n : ℕ, (motzkinPrefixCount n : ℝ) * y ^ n) x +
      (1 - 4 * x - 3 * x ^ 2) * (∑' n : ℕ, (motzkinPrefixCount n : ℝ) * x ^ n) - 1 = 0 := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [show (∑' n : ℕ, (motzkinPrefixCount n : ℝ) * (0 : ℝ) ^ n) = 1 by
      rw [tsum_eq_single 0 (fun n hn ↦ by simp [zero_pow hn])]; simp]
    simp
  · have heq : (fun y : ℝ ↦ ∑' n : ℕ, (motzkinPrefixCount n : ℝ) * y ^ n) =ᶠ[𝓝 x]
        motzkinPrefixRealGenFun := by
      filter_upwards [((isOpen_lt continuous_abs continuous_const).inter isOpen_ne).mem_nhds
        ⟨hx, hx0⟩] with y hy
      exact tsum_motzkinPrefixCount hy.1 hy.2
    rw [heq.deriv_eq, tsum_motzkinPrefixCount hx hx0, ← motzkinPrefixRealGenFun_def]
    exact deriv_motzkinPrefixRealGenFun_ode ⟨by linarith [(abs_lt.mp hx).1], (abs_lt.mp hx).2⟩ hx0
end RealAnalytic

section Arrays
variable (R : Type*) [CommRing R]

/-- The **Motzkin-prefix Riordan array** $D_{\mathcal{MP}} = (g(X), f(X))$ over a commutative ring
`R`, where $g(X) = \sum_{n \ge 0} \mathcal{MP}_n X^n$ and $f(X) = X M(X)$. -/
noncomputable def motzkinPrefixRiordan : RiordanArray R :=
  { g := motzkinPrefixSeries R, f := motzkinMultiplierSeries R
    isUnit_constantCoeff_g := by simp,
    constantCoeff_f := constantCoeff_motzkinMultiplierSeries,
    isUnit_coeff_one_f := by simp }
@[simp, grind =] theorem motzkinPrefixRiordan_g :
    (motzkinPrefixRiordan R).g = motzkinPrefixSeries R := rfl
@[simp, grind =] theorem motzkinPrefixRiordan_f :
    (motzkinPrefixRiordan R).f = motzkinMultiplierSeries R := rfl
/-- `motzkinPrefixRiordan R` is a normalized proper Riordan array ($g(0) = 1$). -/
theorem isNormalized_motzkinPrefixRiordan : (motzkinPrefixRiordan R).IsNormalized := by simp
/-- The zeroth column of `motzkinPrefixRiordan R` is $\mathcal{MP}_n$. -/
@[simp, grind =] theorem motzkinPrefixRiordan_entry_zero_right (n : ℕ) :
    (motzkinPrefixRiordan R).entry n 0 = (motzkinPrefixCount n : R) := by
  rw [RiordanArray.entry_def, pow_zero, mul_one, motzkinPrefixRiordan_g,
    coeff_motzkinPrefixSeries]

/-- The **OEIS A005773 Riordan array** $\widehat{D} = (A(X), f(X))$ over a commutative ring `R`,
where $A(X) = \sum_{n \ge 0} a_n X^n$ and $f(X) = X M(X)$. -/
noncomputable def perfectLatticeRiordan : RiordanArray R :=
  { g := perfectLatticeSeries R, f := motzkinMultiplierSeries R
    isUnit_constantCoeff_g := by simp,
    constantCoeff_f := constantCoeff_motzkinMultiplierSeries,
    isUnit_coeff_one_f := by simp }
@[simp, grind =] theorem perfectLatticeRiordan_g :
    (perfectLatticeRiordan R).g = perfectLatticeSeries R := rfl
@[simp, grind =] theorem perfectLatticeRiordan_f :
    (perfectLatticeRiordan R).f = motzkinMultiplierSeries R := rfl
/-- `perfectLatticeRiordan R` is a normalized proper Riordan array ($A(0) = 1$). -/
theorem isNormalized_perfectLatticeRiordan : (perfectLatticeRiordan R).IsNormalized := by simp
/-- The zeroth column of `perfectLatticeRiordan R` is $a_n$ (OEIS A005773). -/
@[simp, grind =] theorem perfectLatticeRiordan_entry_zero_right (n : ℕ) :
    (perfectLatticeRiordan R).entry n 0 = (perfectLatticeCount n : R) := by
  rw [RiordanArray.entry_def, pow_zero, mul_one, perfectLatticeRiordan_g,
    coeff_perfectLatticeSeries]

variable {R}
/-- **Submatrix shift identity:** $\widehat{d}_{n + 1, k + 1} = d_{n, k}$ for all $n, k \in
\mathbb{N}$. -/
@[simp] theorem perfectLatticeRiordan_entry_succ_succ (n k : ℕ) :
    (perfectLatticeRiordan R).entry (n + 1) (k + 1) = (motzkinPrefixRiordan R).entry n k := by
  rw [RiordanArray.entry_def, RiordanArray.entry_def, perfectLatticeRiordan_g,
    perfectLatticeRiordan_f, motzkinPrefixRiordan_g, motzkinPrefixRiordan_f, pow_succ',
    ← mul_assoc, perfectLatticeSeries_mul_motzkinMultiplierSeries, mul_assoc, coeff_succ_X_mul]
/-- **Positive-index entry relation:** $\widehat{d}_{n, k} = d_{n - 1, k - 1}$ for $n, k \ge 1$. -/
theorem perfectLatticeRiordan_entry_of_pos {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    (perfectLatticeRiordan R).entry n k = (motzkinPrefixRiordan R).entry (n - 1) (k - 1) := by
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk; simp
/-- Column-`0` shift relation $\widehat{d}_{n + 1, 0} = d_{n, 0}$ for all $n \in \mathbb{N}$. -/
theorem perfectLatticeRiordan_entry_succ_zero (n : ℕ) :
    (perfectLatticeRiordan R).entry (n + 1) 0 = (motzkinPrefixRiordan R).entry n 0 := by simp

variable (R)
/-- The $\mathcal{A}$-series of $\widehat{D} = (A, f)$ is $1 + X + X^2$. -/
@[simp] theorem aSeries_perfectLatticeRiordan :
    (perfectLatticeRiordan R).aSeries = 1 + X + X ^ 2 := by
  refine ((perfectLatticeRiordan R).eq_aSeries_of_f_eq_X_mul_subst ?_).symm
  have hs := (perfectLatticeRiordan R).hasSubst_f
  rw [subst_add hs, subst_add hs, subst_one, subst_X hs, subst_pow hs, subst_X hs,
    perfectLatticeRiordan_f]
  exact motzkinMultiplierSeries_eq R
/-- The $\mathcal{Z}$-series of $\widehat{D} = (A, f)$ is $1 + X + X^2$. -/
@[simp] theorem zSeries_perfectLatticeRiordan :
    (perfectLatticeRiordan R).zSeries (isNormalized_perfectLatticeRiordan R) = 1 + X + X ^ 2 := by
  refine ((perfectLatticeRiordan R).eq_zSeries_of_g_mul_one_sub_X_mul_subst
    (isNormalized_perfectLatticeRiordan R) ?_).symm
  have hs := (perfectLatticeRiordan R).hasSubst_f
  rw [subst_add hs, subst_add hs, subst_one, subst_X hs, subst_pow hs, subst_X hs,
    perfectLatticeRiordan_g, perfectLatticeRiordan_f, ← motzkinMultiplierSeries_eq R]
  exact perfectLatticeSeries_mul_one_sub_motzkinMultiplierSeries R
/-- The $\mathcal{A}$-series of $D_{\mathcal{MP}} = (g, f)$ is $1 + X + X^2$. -/
@[simp] theorem aSeries_motzkinPrefixRiordan :
    (motzkinPrefixRiordan R).aSeries = 1 + X + X ^ 2 := by
  refine ((motzkinPrefixRiordan R).eq_aSeries_of_f_eq_X_mul_subst ?_).symm
  have hs := (motzkinPrefixRiordan R).hasSubst_f
  rw [subst_add hs, subst_add hs, subst_one, subst_X hs, subst_pow hs, subst_X hs,
    motzkinPrefixRiordan_f]
  exact motzkinMultiplierSeries_eq R
/-- The $\mathcal{Z}$-series of $D_{\mathcal{MP}} = (g, f)$ is $2 + X$. -/
@[simp] theorem zSeries_motzkinPrefixRiordan :
    (motzkinPrefixRiordan R).zSeries (isNormalized_motzkinPrefixRiordan R) = 2 + X := by
  refine ((motzkinPrefixRiordan R).eq_zSeries_of_g_mul_one_sub_X_mul_subst
    (isNormalized_motzkinPrefixRiordan R) ?_).symm
  have hs := (motzkinPrefixRiordan R).hasSubst_f
  have h2 : (2 : R⟦X⟧) = 1 + 1 := one_add_one_eq_two.symm
  rw [h2, subst_add hs, subst_add hs, subst_one, subst_X hs, ← h2, motzkinPrefixRiordan_g,
    motzkinPrefixRiordan_f,
    show (1 - X * (2 + motzkinMultiplierSeries R) : R⟦X⟧) =
      1 - 2 * X - X * motzkinMultiplierSeries R by ring]
  exact motzkinPrefixSeries_mul_one_sub_two_X_sub_X_mul_motzkinMultiplierSeries R

/-- Explicit $\mathcal{A}$-sequence of $\widehat{D}$: $1$ for $j \in \{0, 1, 2\}$ and $0$ for
$j \ge 3$. -/
theorem aSeq_perfectLatticeRiordan (j : ℕ) :
    (perfectLatticeRiordan R).aSeq j = if j = 0 ∨ j = 1 ∨ j = 2 then 1 else 0 := by
  rw [RiordanArray.aSeq_def, aSeries_perfectLatticeRiordan, map_add, map_add, coeff_one,
    coeff_X, coeff_X_pow]
  rcases j with _ | _ | _ | j <;> simp
/-- Explicit $\mathcal{Z}$-sequence of $\widehat{D}$: $1$ for $j \in \{0, 1, 2\}$ and $0$ for
$j \ge 3$. -/
theorem zSeq_perfectLatticeRiordan (j : ℕ) :
    (perfectLatticeRiordan R).zSeq (isNormalized_perfectLatticeRiordan R) j =
      if j = 0 ∨ j = 1 ∨ j = 2 then 1 else 0 := by
  rw [RiordanArray.zSeq_def, zSeries_perfectLatticeRiordan, map_add, map_add, coeff_one,
    coeff_X, coeff_X_pow]
  rcases j with _ | _ | _ | j <;> simp
/-- Explicit $\mathcal{A}$-sequence of $D_{\mathcal{MP}}$: $1$ for $j \in \{0, 1, 2\}$ and $0$ for
$j \ge 3$. -/
theorem aSeq_motzkinPrefixRiordan (j : ℕ) :
    (motzkinPrefixRiordan R).aSeq j = if j = 0 ∨ j = 1 ∨ j = 2 then 1 else 0 := by
  rw [RiordanArray.aSeq_def, aSeries_motzkinPrefixRiordan, map_add, map_add, coeff_one,
    coeff_X, coeff_X_pow]
  rcases j with _ | _ | _ | j <;> simp
/-- Explicit $\mathcal{Z}$-sequence of $D_{\mathcal{MP}}$: $2$ at $j = 0$, $1$ at $j = 1$, and $0$
for $j \ge 2$. -/
theorem zSeq_motzkinPrefixRiordan (j : ℕ) :
    (motzkinPrefixRiordan R).zSeq (isNormalized_motzkinPrefixRiordan R) j =
      if j = 0 then 2 else if j = 1 then 1 else 0 := by
  rw [RiordanArray.zSeq_def, zSeries_motzkinPrefixRiordan,
    show (2 : R⟦X⟧) = 1 + 1 from one_add_one_eq_two.symm, map_add, map_add, coeff_one, coeff_X]
  rcases j with _ | _ | j <;> simp [one_add_one_eq_two]

end Arrays

end Papers.arxiv_2610_00775
