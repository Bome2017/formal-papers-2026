module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Alvaro H. Salas, "Painlevé Integrability, Hamiltonian Structure and Exact Elliptic Reductions of a
Generalized Nonlinear Wave Equation", arXiv:2609.12006 (v1), https://arxiv.org/abs/2609.12006v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2609_12006/README.md. -/

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Algebraic Reduction of Quartic Traveling-Wave First Integrals to Weierstrass Form

Algebraic and differential transformation of quartic traveling-wave equations `(U')^2 = R_4(U)`
anchored at a simple root `U₀` into depressed Weierstrass form `(w')^2 = 4 w^3 - g₂ w - g₃`
(valid for arbitrary invariants `(g₂, g₃)`, including degenerate `Δ = 0` regimes), together with
explicit formulas for `g₂`, `g₃`, and the discriminant `Δ = g₂^3 - 27 g₃^2` in terms of roots and
derivatives of `R_4`.

## Main declarations

* `Papers.arxiv_2609_12006.quarticWeierstrassG2`, `quarticWeierstrassG2_def`,
  `quarticWeierstrassG3`, `quarticWeierstrassG3_def`, `weierstrassDiscriminant`,
  `weierstrassDiscriminant_def`: Weierstrass invariants `g₂`, `g₃`, and elliptic discriminant
  `Δ = g₂^3 - 27 g₃^2` anchored at `U₀`.
* `Papers.arxiv_2609_12006.quartic_taylor_eval`, `quartic_reciprocal_identity`,
  `cubic_to_depressed_weierstrass_identity`, `quartic_weierstrass_eval_identity`: exact
  fourth-order Taylor expansion at a root `U₀`, reciprocal cubic transformation `U = U₀ + 1 / y`,
  and depressed Weierstrass cubic identity.
* `Papers.arxiv_2609_12006.depressedWeierstrassTransform`,
  `quarticToDepressedWeierstrass`, `quartic_ode_of_depressed_weierstrass_ode`,
  `depressed_weierstrass_ode_of_quartic_ode`: bidirectional differential reduction between
  `(U')^2 = R_4(U)` at a simple root `U₀` and `(w')^2 = 4 w^3 - g₂ w - g₃` without any
  nondegeneracy hypothesis on `Δ`.
* `Papers.arxiv_2609_12006.weierstrassDiscriminant_factored_quartic`,
  `weierstrassDiscriminant_ne_zero_of_distinct_roots`,
  `weierstrassDiscriminant_pos_of_distinct_real_roots`,
  `weierstrassDiscriminant_eq_zero_of_repeated_root`,
  `weierstrassDiscriminant_eq_zero_of_double_root_at`: explicit discriminant factorization
  `(c^6 / 256) ∏_{i < j} (r_i - r_j)^2` and vanishing under repeated roots.

## Source correspondence

* `main.tex` (`arXiv:2609.12006v1`):
  * Section 6 (`\label{eq:quartic}`, Theorem 6.1) and Appendix B:
    `quarticWeierstrassG2`, `quarticWeierstrassG3`, `weierstrassDiscriminant`,
    `quartic_taylor_eval`, `quartic_reciprocal_identity`,
    `cubic_to_depressed_weierstrass_identity`, `quartic_weierstrass_eval_identity`,
    `depressedWeierstrassTransform`, `quarticToDepressedWeierstrass`,
    `quartic_ode_of_depressed_weierstrass_ode`, `depressed_weierstrass_ode_of_quartic_ode`,
    `weierstrassDiscriminant_factored_quartic`,
    `weierstrassDiscriminant_ne_zero_of_distinct_roots`,
    `weierstrassDiscriminant_pos_of_distinct_real_roots`,
    `weierstrassDiscriminant_eq_zero_of_repeated_root`,
    `weierstrassDiscriminant_eq_zero_of_double_root_at`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Polynomial

namespace Papers.arxiv_2609_12006

section FieldInvariants

variable {k : Type*} [Field k]

/-- Weierstrass invariant `g₂` associated to a polynomial `R` anchored at `U₀`:
`g₂ = R''(U₀)^2 / 48 - R'(U₀) R'''(U₀) / 24`. -/
def quarticWeierstrassG2 (R : Polynomial k) (U₀ : k) : k :=
  R.derivative.derivative.eval U₀ ^ 2 / 48 -
    R.derivative.eval U₀ * R.derivative.derivative.derivative.eval U₀ / 24

/-- Definitional expansion of `quarticWeierstrassG2`. -/
theorem quarticWeierstrassG2_def (R : Polynomial k) (U₀ : k) :
    quarticWeierstrassG2 R U₀ = R.derivative.derivative.eval U₀ ^ 2 / 48 -
      R.derivative.eval U₀ * R.derivative.derivative.derivative.eval U₀ / 24 := by rfl

/-- Weierstrass invariant `g₃` associated to a polynomial `R` anchored at `U₀`:
`g₃ = -R''(U₀)^3 / 1728 + R'(U₀) R''(U₀) R'''(U₀) / 576 - R'(U₀)^2 R''''(U₀) / 384`. -/
def quarticWeierstrassG3 (R : Polynomial k) (U₀ : k) : k :=
  -(R.derivative.derivative.eval U₀ ^ 3 / 1728) +
    R.derivative.eval U₀ * R.derivative.derivative.eval U₀ *
      R.derivative.derivative.derivative.eval U₀ / 576 -
    R.derivative.eval U₀ ^ 2 *
      R.derivative.derivative.derivative.derivative.eval U₀ / 384

/-- Definitional expansion of `quarticWeierstrassG3`. -/
theorem quarticWeierstrassG3_def (R : Polynomial k) (U₀ : k) :
    quarticWeierstrassG3 R U₀ =
      -(R.derivative.derivative.eval U₀ ^ 3 / 1728) +
        R.derivative.eval U₀ * R.derivative.derivative.eval U₀ *
          R.derivative.derivative.derivative.eval U₀ / 576 -
        R.derivative.eval U₀ ^ 2 *
          R.derivative.derivative.derivative.derivative.eval U₀ / 384 := by rfl

/-- Fractional-linear transformation `U(z) = U₀ + R'(U₀) / (4 (w(z) - R''(U₀) / 24))` mapping a
depressed Weierstrass trajectory `w` to a quartic trajectory anchored at `U₀`. -/
def depressedWeierstrassTransform (R : Polynomial k) (U₀ : k) (w : k → k) (z : k) : k :=
  U₀ + R.derivative.eval U₀ / (4 * (w z - R.derivative.derivative.eval U₀ / 24))

/-- Definitional expansion of `depressedWeierstrassTransform`. -/
theorem depressedWeierstrassTransform_def (R : Polynomial k) (U₀ : k) (w : k → k) (z : k) :
    depressedWeierstrassTransform R U₀ w z =
      U₀ + R.derivative.eval U₀ / (4 * (w z - R.derivative.derivative.eval U₀ / 24)) := by rfl

/-- Inverse fractional-linear transformation `w(z) = R'(U₀) / (4 (U(z) - U₀)) + R''(U₀) / 24`
mapping a quartic trajectory `U` away from `U₀` to depressed Weierstrass coordinates. -/
def quarticToDepressedWeierstrass (R : Polynomial k) (U₀ : k) (U : k → k) (z : k) : k :=
  R.derivative.eval U₀ / (4 * (U z - U₀)) + R.derivative.derivative.eval U₀ / 24

/-- Definitional expansion of `quarticToDepressedWeierstrass`. -/
theorem quarticToDepressedWeierstrass_def (R : Polynomial k) (U₀ : k) (U : k → k) (z : k) :
    quarticToDepressedWeierstrass R U₀ U z =
      R.derivative.eval U₀ / (4 * (U z - U₀)) + R.derivative.derivative.eval U₀ / 24 := by rfl

private lemma deriv_C_mul_X_sub_C_one (a r : k) :
    derivative (C a * (X - C r) ^ 1) = C a := by
  simp

private lemma deriv_C_mul_X_sub_C_two (a r : k) :
    derivative (C a * (X - C r) ^ 2) = C (2 * a) * (X - C r) ^ 1 := by
  rw [derivative_C_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero,
    mul_one]
  simp only [Nat.reduceSub, pow_one, Nat.cast_ofNat]
  rw [← mul_assoc, ← C_mul, mul_comm a 2]

private lemma deriv_C_mul_X_sub_C_three (a r : k) :
    derivative (C a * (X - C r) ^ 3) = C (3 * a) * (X - C r) ^ 2 := by
  rw [derivative_C_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero,
    mul_one]
  simp only [Nat.reduceSub, Nat.cast_ofNat]
  rw [← mul_assoc, ← C_mul, mul_comm a 3]

private lemma deriv_C_mul_X_sub_C_four (a r : k) :
    derivative (C a * (X - C r) ^ 4) = C (4 * a) * (X - C r) ^ 3 := by
  rw [derivative_C_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero,
    mul_one]
  simp only [Nat.reduceSub, Nat.cast_ofNat]
  rw [← mul_assoc, ← C_mul, mul_comm a 4]

private lemma eq_sum_degree_le_four {R : Polynomial k} (hdeg : R.natDegree ≤ 4) :
    R = C (R.coeff 0) + C (R.coeff 1) * X + C (R.coeff 2) * X ^ 2 +
      C (R.coeff 3) * X ^ 3 + C (R.coeff 4) * X ^ 4 := by
  ext n
  rcases n with _ | _ | _ | _ | _ | n
  · simp
  · simp
  · simp
  · simp
  · simp
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
    simp

private lemma cubic_discriminant_symm (s₂ s₃ s₄ : k) :
    let p₁ := s₂ + s₃ + s₄
    let p₂ := s₂ * s₃ + s₂ * s₄ + s₃ * s₄
    let p₃ := s₂ * s₃ * s₄
    p₁ ^ 2 * p₂ ^ 2 - 4 * p₂ ^ 3 - 4 * p₁ ^ 3 * p₃ +
      18 * p₁ * p₂ * p₃ - 27 * p₃ ^ 2 =
    (s₃ - s₂) ^ 2 * (s₄ - s₃) ^ 2 * (s₂ - s₄) ^ 2 := by
  ring

end FieldInvariants

/-- Elliptic discriminant `Δ = g₂^3 - 27 g₃^2`. -/
def weierstrassDiscriminant {k : Type*} [CommRing k] (g₂ g₃ : k) : k :=
  g₂ ^ 3 - 27 * g₃ ^ 2

/-- Definitional expansion of `weierstrassDiscriminant`. -/
theorem weierstrassDiscriminant_def {k : Type*} [CommRing k] (g₂ g₃ : k) :
    weierstrassDiscriminant g₂ g₃ = g₂ ^ 3 - 27 * g₃ ^ 2 := by rfl

section CharZeroAlgebra

variable {k : Type*} [Field k] [CharZero k]

/-- Exact fourth-order Taylor expansion of a polynomial `R` of degree `≤ 4` at a root `U₀`:
`R(U) = R'(U₀)(U - U₀) + (R''(U₀)/2)(U - U₀)^2 + (R'''(U₀)/6)(U - U₀)^3 +`
`(R''''(U₀)/24)(U - U₀)^4`. -/
theorem quartic_taylor_eval {R : Polynomial k} (hdeg : R.natDegree ≤ 4) {U₀ : k}
    (hroot : R.eval U₀ = 0) (U : k) :
    R.eval U = R.derivative.eval U₀ * (U - U₀) +
      (R.derivative.derivative.eval U₀ / 2) * (U - U₀) ^ 2 +
      (R.derivative.derivative.derivative.eval U₀ / 6) * (U - U₀) ^ 3 +
      (R.derivative.derivative.derivative.derivative.eval U₀ / 24) * (U - U₀) ^ 4 := by
  rw [eq_sum_degree_le_four hdeg] at hroot ⊢
  simp only [derivative_add, derivative_C, zero_add, derivative_mul, derivative_X, mul_one,
    derivative_X_pow, Nat.reduceSub, Nat.cast_ofNat, pow_one, mul_zero, zero_mul, add_zero,
    eval_add, eval_C, eval_mul, eval_X, eval_pow] at hroot ⊢
  have hid :
      (R.coeff 1 + R.coeff 2 * (2 * U₀) + R.coeff 3 * (3 * U₀ ^ 2) +
          R.coeff 4 * (4 * U₀ ^ 3)) * (U - U₀) +
        (R.coeff 2 * 2 + R.coeff 3 * (3 * (2 * U₀)) +
          R.coeff 4 * (4 * (3 * U₀ ^ 2))) / 2 * (U - U₀) ^ 2 +
        (R.coeff 3 * (3 * 2) + R.coeff 4 * (4 * (3 * (2 * U₀)))) / 6 * (U - U₀) ^ 3 +
        R.coeff 4 * (4 * (3 * 2)) / 24 * (U - U₀) ^ 4 =
      (R.coeff 0 + R.coeff 1 * U + R.coeff 2 * U ^ 2 + R.coeff 3 * U ^ 3 + R.coeff 4 * U ^ 4) -
        (R.coeff 0 + R.coeff 1 * U₀ + R.coeff 2 * U₀ ^ 2 + R.coeff 3 * U₀ ^ 3 +
          R.coeff 4 * U₀ ^ 4) := by
    ring
  rw [hid, hroot, sub_zero]

/-- Reciprocal cubic identity for a polynomial `R` of degree `≤ 4` with `R(U₀) = 0`:
for `y ≠ 0`, `R(U₀ + y⁻¹) = (A y^3 + B y^2 + C y + D) / y^4`. -/
theorem quartic_reciprocal_identity {R : Polynomial k} (hdeg : R.natDegree ≤ 4) {U₀ : k}
    (hroot : R.eval U₀ = 0) {y : k} (hy : y ≠ 0) :
    R.eval (U₀ + y⁻¹) =
      (R.derivative.eval U₀ * y ^ 3 +
        (R.derivative.derivative.eval U₀ / 2) * y ^ 2 +
        (R.derivative.derivative.derivative.eval U₀ / 6) * y +
        (R.derivative.derivative.derivative.derivative.eval U₀ / 24)) / y ^ 4 := by
  rw [quartic_taylor_eval hdeg hroot (U₀ + y⁻¹), add_sub_cancel_left]
  field_simp

/-- Depressed Weierstrass cubic identity: under `y = (4 w - B / 3) / A` (`A ≠ 0`),
`(A^2 / 16) (A y^3 + B y^2 + C y + D) = 4 w^3 - (B^2 / 12 - A C / 4) w -`
`(-(B^3 / 216) + A B C / 48 - A^2 D / 16)`. -/
theorem cubic_to_depressed_weierstrass_identity {A B C D w : k} (hA : A ≠ 0) :
    let y := (4 * w - B / 3) / A
    (A ^ 2 / 16) * (A * y ^ 3 + B * y ^ 2 + C * y + D) =
      4 * w ^ 3 - (B ^ 2 / 12 - A * C / 4) * w -
        (-(B ^ 3 / 216) + A * B * C / 48 - A ^ 2 * D / 16) := by
  intro y
  dsimp only [y]
  field_simp
  ring

/-- Combined fractional-linear evaluation identity for a polynomial `R` of degree `≤ 4` at a root
`U₀`: for `w ≠ R''(U₀) / 24`,
`R(U₀ + R'(U₀) / (4 (w - R''(U₀) / 24))) =`
`(R'(U₀)^2 / (16 (w - R''(U₀) / 24)^4)) * (4 w^3 - g₂ w - g₃)`. -/
theorem quartic_weierstrass_eval_identity {R : Polynomial k} (hdeg : R.natDegree ≤ 4) {U₀ : k}
    (hroot : R.eval U₀ = 0) {w : k} (hw : w ≠ R.derivative.derivative.eval U₀ / 24) :
    R.eval (U₀ + R.derivative.eval U₀ / (4 * (w - R.derivative.derivative.eval U₀ / 24))) =
      (R.derivative.eval U₀ ^ 2 / (16 * (w - R.derivative.derivative.eval U₀ / 24) ^ 4)) *
        (4 * w ^ 3 - quarticWeierstrassG2 R U₀ * w - quarticWeierstrassG3 R U₀) := by
  by_cases hA : R.derivative.eval U₀ = 0
  · simp only [hA, zero_div, add_zero, hroot, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_mul]
  · set A := R.derivative.eval U₀
    set B := R.derivative.derivative.eval U₀ / 2
    set C_c := R.derivative.derivative.derivative.eval U₀ / 6
    set D := R.derivative.derivative.derivative.derivative.eval U₀ / 24
    have hsub : w - R.derivative.derivative.eval U₀ / 24 ≠ 0 := sub_ne_zero.mpr hw
    have hy_ne : (4 * w - B / 3) / A ≠ 0 := by
      have hnum : 4 * w - B / 3 = 4 * (w - R.derivative.derivative.eval U₀ / 24) := by
        dsimp only [B]; ring
      rw [hnum]
      exact div_ne_zero (mul_ne_zero (by norm_num) hsub) hA
    have hy_inv : U₀ + A / (4 * (w - R.derivative.derivative.eval U₀ / 24)) =
        U₀ + ((4 * w - B / 3) / A)⁻¹ := by
      dsimp only [B]
      field_simp
      ring
    rw [hy_inv, quartic_reciprocal_identity hdeg hroot hy_ne]
    have hcub := cubic_to_depressed_weierstrass_identity (B := B) (C := C_c) (D := D) (w := w) hA
    dsimp only at hcub
    have hg2 : quarticWeierstrassG2 R U₀ = B ^ 2 / 12 - A * C_c / 4 := by
      rw [quarticWeierstrassG2_def]; dsimp only [A, B, C_c]; ring
    have hg3 : quarticWeierstrassG3 R U₀ = -(B ^ 3 / 216) + A * B * C_c / 48 - A ^ 2 * D / 16 := by
      rw [quarticWeierstrassG3_def]; dsimp only [A, B, C_c, D]; ring
    rw [hg2, hg3, ← hcub]
    have hpow4 : ((4 * w - B / 3) / A) ^ 4 =
        256 * (w - R.derivative.derivative.eval U₀ / 24) ^ 4 / A ^ 4 := by
      dsimp only [B]; ring
    rw [hpow4]
    field_simp [hsub, hA]
    ring

private lemma factored_quartic_poly_taylor {R : Polynomial k} {c r₁ r₂ r₃ r₄ : k}
    (hR : ∀ U : k, R.eval U = c * (U - r₁) * (U - r₂) * (U - r₃) * (U - r₄)) :
    let s₂ := r₁ - r₂
    let s₃ := r₁ - r₃
    let s₄ := r₁ - r₄
    R = C (c * (s₂ * s₃ * s₄)) * (X - C r₁) ^ 1 +
      C (c * (s₂ * s₃ + s₂ * s₄ + s₃ * s₄)) * (X - C r₁) ^ 2 +
      C (c * (s₂ + s₃ + s₄)) * (X - C r₁) ^ 3 +
      C c * (X - C r₁) ^ 4 := by
  have : Infinite k := Infinite.of_injective (Nat.cast : ℕ → k) Nat.cast_injective
  apply Polynomial.funext
  intro U
  simp only [eval_add, eval_mul, eval_C, eval_pow, eval_sub, eval_X, hR U]
  ring

private lemma discriminant_symm_poly (p₁ p₂ p₃ : k) :
    ((2 * p₂) ^ 2 / 48 - p₃ * (6 * p₁) / 24) ^ 3 -
      27 * (-((2 * p₂) ^ 3 / 1728) + p₃ * (2 * p₂) * (6 * p₁) / 576 -
        p₃ ^ 2 * 24 / 384) ^ 2 =
    p₃ ^ 2 * (p₁ ^ 2 * p₂ ^ 2 - 4 * p₂ ^ 3 - 4 * p₁ ^ 3 * p₃ +
      18 * p₁ * p₂ * p₃ - 27 * p₃ ^ 2) / 256 := by
  ring

/-- Explicit discriminant factorization for a split quartic
`R(U) = c (U - r₁)(U - r₂)(U - r₃)(U - r₄)` anchored at `r₁`:
`Δ(g₂, g₃) = c^6 (r₁ - r₂)^2 (r₁ - r₃)^2 (r₁ - r₄)^2 (r₂ - r₃)^2 (r₃ - r₄)^2 (r₄ - r₂)^2 / 256`. -/
theorem weierstrassDiscriminant_factored_quartic {R : Polynomial k} {c r₁ r₂ r₃ r₄ : k}
    (hR : ∀ U : k, R.eval U = c * (U - r₁) * (U - r₂) * (U - r₃) * (U - r₄)) :
    weierstrassDiscriminant (quarticWeierstrassG2 R r₁) (quarticWeierstrassG3 R r₁) =
      c ^ 6 * (r₁ - r₂) ^ 2 * (r₁ - r₃) ^ 2 * (r₁ - r₄) ^ 2 *
        (r₂ - r₃) ^ 2 * (r₃ - r₄) ^ 2 * (r₄ - r₂) ^ 2 / 256 := by
  set s₂ := r₁ - r₂
  set s₃ := r₁ - r₃
  set s₄ := r₁ - r₄
  set p₁ := s₂ + s₃ + s₄
  set p₂ := s₂ * s₃ + s₂ * s₄ + s₃ * s₄
  set p₃ := s₂ * s₃ * s₄
  have hR_poly : R = C (c * p₃) * (X - C r₁) ^ 1 + C (c * p₂) * (X - C r₁) ^ 2 +
      C (c * p₁) * (X - C r₁) ^ 3 + C c * (X - C r₁) ^ 4 :=
    factored_quartic_poly_taylor hR
  have hd1 : R.derivative = C (c * p₃) + C (2 * (c * p₂)) * (X - C r₁) ^ 1 +
      C (3 * (c * p₁)) * (X - C r₁) ^ 2 + C (4 * c) * (X - C r₁) ^ 3 := by
    rw [hR_poly]
    simp only [derivative_add, deriv_C_mul_X_sub_C_one, deriv_C_mul_X_sub_C_two,
      deriv_C_mul_X_sub_C_three, deriv_C_mul_X_sub_C_four]
  have hd2 : R.derivative.derivative = C (2 * (c * p₂)) +
      C (2 * (3 * (c * p₁))) * (X - C r₁) ^ 1 + C (3 * (4 * c)) * (X - C r₁) ^ 2 := by
    rw [hd1]
    simp only [derivative_add, derivative_C, zero_add, deriv_C_mul_X_sub_C_one,
      deriv_C_mul_X_sub_C_two, deriv_C_mul_X_sub_C_three]
  have hd3 : R.derivative.derivative.derivative =
      C (2 * (3 * (c * p₁))) + C (2 * (3 * (4 * c))) * (X - C r₁) ^ 1 := by
    rw [hd2]
    simp only [derivative_add, derivative_C, zero_add, deriv_C_mul_X_sub_C_one,
      deriv_C_mul_X_sub_C_two]
  have hd4 : R.derivative.derivative.derivative.derivative = C (2 * (3 * (4 * c))) := by
    rw [hd3]
    simp only [derivative_add, derivative_C, zero_add, deriv_C_mul_X_sub_C_one]
  have h1 : R.derivative.eval r₁ = c * p₃ := by rw [hd1]; simp
  have h2 : R.derivative.derivative.eval r₁ = c * (2 * p₂) := by rw [hd2]; simp; ring
  have h3 : R.derivative.derivative.derivative.eval r₁ = c * (6 * p₁) := by rw [hd3]; simp; ring
  have h4 : R.derivative.derivative.derivative.derivative.eval r₁ = c * 24 := by
    rw [hd4]; simp; ring
  rw [weierstrassDiscriminant_def, quarticWeierstrassG2_def, quarticWeierstrassG3_def,
    h1, h2, h3, h4]
  have h23 : r₂ - r₃ = s₃ - s₂ := by dsimp [s₂, s₃]; ring
  have h34 : r₃ - r₄ = s₄ - s₃ := by dsimp [s₃, s₄]; ring
  have h42 : r₄ - r₂ = s₂ - s₄ := by dsimp [s₂, s₄]; ring
  rw [h23, h34, h42]
  have hsym1 := discriminant_symm_poly p₁ p₂ p₃
  have hsym2 := cubic_discriminant_symm s₂ s₃ s₄
  dsimp only at hsym2
  rw [hsym2] at hsym1
  linear_combination c ^ 6 * hsym1

/-- A split quartic `R(U) = c (U - r₁)(U - r₂)(U - r₃)(U - r₄)` with `c ≠ 0` and pairwise
distinct roots has nonzero Weierstrass discriminant `Δ ≠ 0`. -/
theorem weierstrassDiscriminant_ne_zero_of_distinct_roots {R : Polynomial k} {c r₁ r₂ r₃ r₄ : k}
    (hR : ∀ U : k, R.eval U = c * (U - r₁) * (U - r₂) * (U - r₃) * (U - r₄))
    (hc : c ≠ 0) (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h14 : r₁ ≠ r₄)
    (h23 : r₂ ≠ r₃) (h34 : r₃ ≠ r₄) (h42 : r₄ ≠ r₂) :
    weierstrassDiscriminant (quarticWeierstrassG2 R r₁) (quarticWeierstrassG3 R r₁) ≠ 0 := by
  rw [weierstrassDiscriminant_factored_quartic hR]
  exact div_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
      (pow_ne_zero 6 hc) (pow_ne_zero 2 (sub_ne_zero.mpr h12)))
      (pow_ne_zero 2 (sub_ne_zero.mpr h13)))
      (pow_ne_zero 2 (sub_ne_zero.mpr h14)))
      (pow_ne_zero 2 (sub_ne_zero.mpr h23)))
      (pow_ne_zero 2 (sub_ne_zero.mpr h34)))
      (pow_ne_zero 2 (sub_ne_zero.mpr h42)))
    (by norm_num)

/-- Over `ℝ`, a split quartic with `c ≠ 0` and four distinct real roots has strictly positive
Weierstrass discriminant `0 < Δ`. -/
theorem weierstrassDiscriminant_pos_of_distinct_real_roots {R : Polynomial ℝ} {c r₁ r₂ r₃ r₄ : ℝ}
    (hR : ∀ U : ℝ, R.eval U = c * (U - r₁) * (U - r₂) * (U - r₃) * (U - r₄))
    (hc : c ≠ 0) (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h14 : r₁ ≠ r₄)
    (h23 : r₂ ≠ r₃) (h34 : r₃ ≠ r₄) (h42 : r₄ ≠ r₂) :
    0 < weierstrassDiscriminant (quarticWeierstrassG2 R r₁) (quarticWeierstrassG3 R r₁) := by
  rw [weierstrassDiscriminant_factored_quartic hR]
  have hc2 : 0 < c ^ 6 := by
    rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul]
    exact pow_pos (sq_pos_of_ne_zero hc) 3
  have hs12 : 0 < (r₁ - r₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h12)
  have hs13 : 0 < (r₁ - r₃) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h13)
  have hs14 : 0 < (r₁ - r₄) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h14)
  have hs23 : 0 < (r₂ - r₃) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h23)
  have hs34 : 0 < (r₃ - r₄) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h34)
  have hs42 : 0 < (r₄ - r₂) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr h42)
  positivity

/-- If a split quartic `R(U) = c (U - r₁)(U - r₂)(U - r₃)(U - r₄)` has a repeated root among
`{r₂, r₃, r₄}`, then its Weierstrass discriminant vanishes (`Δ = 0`). -/
theorem weierstrassDiscriminant_eq_zero_of_repeated_root {R : Polynomial k} {c r₁ r₂ r₃ r₄ : k}
    (hR : ∀ U : k, R.eval U = c * (U - r₁) * (U - r₂) * (U - r₃) * (U - r₄))
    (hrep : r₂ = r₃ ∨ r₃ = r₄ ∨ r₄ = r₂) :
    weierstrassDiscriminant (quarticWeierstrassG2 R r₁) (quarticWeierstrassG3 R r₁) = 0 := by
  rw [weierstrassDiscriminant_factored_quartic hR]
  rcases hrep with rfl | rfl | rfl <;> simp

/-- If `U₀` is a multiple root of `R` (`R'(U₀) = 0`), then `Δ(g₂, g₃) = 0`. -/
theorem weierstrassDiscriminant_eq_zero_of_double_root_at {R : Polynomial k} {U₀ : k}
    (hmult : R.derivative.eval U₀ = 0) :
    weierstrassDiscriminant (quarticWeierstrassG2 R U₀) (quarticWeierstrassG3 R U₀) = 0 := by
  rw [weierstrassDiscriminant_def, quarticWeierstrassG2_def, quarticWeierstrassG3_def, hmult]
  ring

end CharZeroAlgebra

section DifferentialReduction

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CharZero 𝕜]

/-- **Forward differential Weierstrass reduction (arbitrary `Δ`, including `Δ = 0`)**: let `R` be a
polynomial of degree `≤ 4` with a root `U₀`. For any trajectory `w : 𝕜 → 𝕜` differentiable at `z`
with `w z ≠ R''(U₀) / 24` satisfying `(w'(z))^2 = 4 w(z)^3 - g₂ w(z) - g₃`, the transformed
trajectory `U = depressedWeierstrassTransform R U₀ w` is differentiable at `z` and satisfies
`(U'(z))^2 = R(U(z))`. -/
theorem quartic_ode_of_depressed_weierstrass_ode {R : Polynomial 𝕜} (hdeg : R.natDegree ≤ 4)
    {U₀ : 𝕜} (hroot : R.eval U₀ = 0) {w : 𝕜 → 𝕜} {z : 𝕜}
    (hw_diff : DifferentiableAt 𝕜 w z) (hw_ne : w z ≠ R.derivative.derivative.eval U₀ / 24)
    (hw_ode : deriv w z ^ 2 =
      4 * w z ^ 3 - quarticWeierstrassG2 R U₀ * w z - quarticWeierstrassG3 R U₀) :
    DifferentiableAt 𝕜 (depressedWeierstrassTransform R U₀ w) z ∧
      deriv (depressedWeierstrassTransform R U₀ w) z ^ 2 =
        R.eval (depressedWeierstrassTransform R U₀ w z) := by
  have hsub : w z - R.derivative.derivative.eval U₀ / 24 ≠ 0 := sub_ne_zero.mpr hw_ne
  have hden : 4 * (w z - R.derivative.derivative.eval U₀ / 24) ≠ 0 :=
    mul_ne_zero (by norm_num) hsub
  have hd : HasDerivAt (fun ξ ↦ 4 * (w ξ - R.derivative.derivative.eval U₀ / 24))
      (4 * deriv w z) z := by
    simpa using (hw_diff.hasDerivAt.sub_const (R.derivative.derivative.eval U₀ / 24)).const_mul 4
  have hU_has : HasDerivAt (depressedWeierstrassTransform R U₀ w)
      (R.derivative.eval U₀ * (-(4 * deriv w z) /
        (4 * (w z - R.derivative.derivative.eval U₀ / 24)) ^ 2)) z := by
    refine (((hd.inv hden).const_mul (R.derivative.eval U₀)).const_add U₀).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    simp [depressedWeierstrassTransform_def, div_eq_mul_inv]
  refine ⟨hU_has.differentiableAt, ?_⟩
  rw [hU_has.deriv, depressedWeierstrassTransform_def,
    quartic_weierstrass_eval_identity hdeg hroot hw_ne, ← hw_ode]
  field_simp [hsub]
  ring

/-- **Converse differential Weierstrass reduction (arbitrary `Δ`, including `Δ = 0`)**: let `R` be
a polynomial of degree `≤ 4` and let `U₀` be a simple root of `R` (`R(U₀) = 0`, `R'(U₀) ≠ 0`).
For any trajectory `U : 𝕜 → 𝕜` differentiable at `z` with `U z ≠ U₀` satisfying
`(U'(z))^2 = R(U(z))`, the transformed trajectory `w = quarticToDepressedWeierstrass R U₀ U`
satisfies `w z ≠ R''(U₀) / 24`, recovers `U z = depressedWeierstrassTransform R U₀ w z`, is
differentiable at `z`, and satisfies `(w'(z))^2 = 4 w(z)^3 - g₂ w(z) - g₃`. -/
theorem depressed_weierstrass_ode_of_quartic_ode {R : Polynomial 𝕜} (hdeg : R.natDegree ≤ 4)
    {U₀ : 𝕜} (hroot : R.eval U₀ = 0) (hsimple : R.derivative.eval U₀ ≠ 0)
    {U : 𝕜 → 𝕜} {z : 𝕜} (hU_diff : DifferentiableAt 𝕜 U z) (hU_ne : U z ≠ U₀)
    (hU_ode : deriv U z ^ 2 = R.eval (U z)) :
    let w := quarticToDepressedWeierstrass R U₀ U
    w z ≠ R.derivative.derivative.eval U₀ / 24 ∧
      U z = depressedWeierstrassTransform R U₀ w z ∧
      DifferentiableAt 𝕜 w z ∧
      deriv w z ^ 2 =
        4 * w z ^ 3 - quarticWeierstrassG2 R U₀ * w z - quarticWeierstrassG3 R U₀ := by
  intro w
  have hsub : U z - U₀ ≠ 0 := sub_ne_zero.mpr hU_ne
  have hden : 4 * (U z - U₀) ≠ 0 := mul_ne_zero (by norm_num) hsub
  have hw_sub : w z - R.derivative.derivative.eval U₀ / 24 =
      R.derivative.eval U₀ / (4 * (U z - U₀)) := by
    simp [w, quarticToDepressedWeierstrass_def]
  have hw_ne : w z ≠ R.derivative.derivative.eval U₀ / 24 := by
    intro heq
    have h0 : w z - R.derivative.derivative.eval U₀ / 24 = 0 := sub_eq_zero.mpr heq
    rw [hw_sub] at h0
    exact div_ne_zero hsimple hden h0
  have hrec : U z = depressedWeierstrassTransform R U₀ w z := by
    rw [depressedWeierstrassTransform_def, hw_sub]
    field_simp [hsimple, hsub]
    ring
  have hd : HasDerivAt (fun ξ ↦ 4 * (U ξ - U₀)) (4 * deriv U z) z := by
    simpa using (hU_diff.hasDerivAt.sub_const U₀).const_mul 4
  have hw_has : HasDerivAt w
      (R.derivative.eval U₀ * (-(4 * deriv U z) / (4 * (U z - U₀)) ^ 2)) z := by
    refine (((hd.inv hden).const_mul (R.derivative.eval U₀)).add_const
      (R.derivative.derivative.eval U₀ / 24)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun ξ ↦ ?_)
    simp [w, quarticToDepressedWeierstrass_def, div_eq_mul_inv]
  refine ⟨hw_ne, hrec, hw_has.differentiableAt, ?_⟩
  have heval := quartic_weierstrass_eval_identity hdeg hroot hw_ne
  rw [← depressedWeierstrassTransform_def R U₀ w z, ← hrec, ← hU_ode, hw_sub] at heval
  rw [hw_has.deriv]
  have hw_sub_ne : R.derivative.eval U₀ / (4 * (U z - U₀)) ≠ 0 := div_ne_zero hsimple hden
  have h4w : 4 * w z ^ 3 - quarticWeierstrassG2 R U₀ * w z - quarticWeierstrassG3 R U₀ =
      (16 * (R.derivative.eval U₀ / (4 * (U z - U₀))) ^ 4 / R.derivative.eval U₀ ^ 2) *
        deriv U z ^ 2 := by
    rw [heval]
    field_simp [hsimple, hw_sub_ne]
  rw [h4w]
  field_simp [hsimple, hsub]
  ring

end DifferentialReduction

end Papers.arxiv_2609_12006
