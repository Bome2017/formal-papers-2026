module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Motzkin paths with two
   variants of level steps on odd levels -- a kernel method approach", arXiv:2605.10113,
   https://arxiv.org/abs/2605.10113. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_10113.KernelMethod
public import Mathlib.RingTheory.PowerSeries.Derivative
public import TauCeti.RingTheory.PowerSeries.DFinite.Basic
import PaperLib.RingTheory.PowerSeries.DFinite
import TauCeti.RingTheory.PowerSeries.Derivative

/-!
# Holonomic Recurrence, D-Finiteness, and Coefficient Verification

Formalization of Section 2 ("Automatic derivation of a holonomic recurrence for the Motzkin numbers
in question") of Helmut Prodinger, *Motzkin paths with two variants of level steps on odd levels ---
a kernel method approach* (`arXiv:2605.10113v2`), exact initial coefficients for A176677 and open
paths, D-finiteness of `openWalkSeries K 1 2`, and sanity-check inequalities for Section 1.

## Main declarations

- `topWalkSeries_one_two_algebraic_eq`, `topWalkSeries_one_two_ode_first`,
  `topWalkSeries_one_two_ode_hom`, `topWalkSeries_one_two_isDFinite`,
  `topWalkSeries_one_two_recurrence`, `topWalkSeries_one_two_init`,
  `topWalkSeries_one_two_unique_of_recurrence`, `topWalkSeries_one_two_coeffs`: Section 2
  algebraic equation `(z^3 - z^2) y^2 + (1 - 3z + 2z^2) y + (2z - 1) = 0`, first-order
  inhomogeneous and second-order homogeneous differential equations, `PowerSeries.IsDFinite`,
  four-term holonomic recurrence with uniqueness, and OEIS A176677 coefficients `1, 1, 2, 5, 14,
  41, 123, 375, 1158, 3615`.
- `openWalkSeries_one_two_algebraic_eq`, `openWalkSeries_one_two_isDFinite`,
  `openWalkSeries_one_two_coeffs`: quadratic algebraic equation, D-finiteness, and exact open-path
  Taylor coefficients `1, 2, 6, 19, 62, 205, 684, 2298, 7764, 26355`.
- `erratum_f0_printed_ne`, `erratum_evenLevel_printed_ne`, `erratum_openWalkSeries_card_one`,
  `erratum_openWalkSeries_card_two`: sanity-check inequalities ruling out alternative sign and
  coefficient expressions (historically present in v1 `A176677.tex` and corrected in v2
  `A176677-neu.tex`).

## Source correspondence

- `A176677-neu.tex` (`arXiv:2605.10113v2`), Section 2.
-/

public section

namespace Papers.arxiv_2605_10113

open scoped PowerSeries LaurentSeries

private lemma one_sub_X_ne_zero' (K : Type*) [Field K] : (1 - PowerSeries.X : K⟦X⟧) ≠ 0 := by
  intro h
  have h0 := congrArg PowerSeries.constantCoeff h
  simp at h0

private lemma one_plus_X_ne_zero' (K : Type*) [Field K] : (1 + PowerSeries.X : K⟦X⟧) ≠ 0 := by
  intro h
  have h0 := congrArg PowerSeries.constantCoeff h
  simp at h0

private lemma one_sub_three_sub_two_X_ne_zero' (K : Type*) [Field K] :
    (1 - 3 * PowerSeries.X - 2 * PowerSeries.X ^ 2 : K⟦X⟧) ≠ 0 := by
  intro h
  have h0 := congrArg PowerSeries.constantCoeff h
  simp at h0

private lemma four_X_ne_zero' (K : Type*) [Field K] [CharZero K] :
    (4 * PowerSeries.X : K⟦X⟧) ≠ 0 := by
  intro h
  have h1 := congrArg (PowerSeries.coeff 1) h
  norm_num [PowerSeries.coeff_X] at h1

private lemma powerSeries_C_ne_zero'' {R : Type*} [Ring R] {a : R} (ha : a ≠ 0) :
    PowerSeries.C a ≠ 0 :=
  fun h ↦ ha (by simpa using congrArg PowerSeries.constantCoeff h)

private lemma four_ne_zero_ps' (K : Type*) [Field K] [CharZero K] : (4 : K⟦X⟧) ≠ 0 := by
  rw [← map_ofNat PowerSeries.C 4]
  exact powerSeries_C_ne_zero'' (by norm_num)

private lemma deriv_C_mul_X_pow (K : Type*) [Field K] (c : K) (k : ℕ) :
    d⁄dX (PowerSeries.C c * PowerSeries.X ^ (k + 1)) =
      PowerSeries.C (c * ((k + 1 : ℕ) : K)) * PowerSeries.X ^ k := by
  rw [(d⁄dX).leibniz, PowerSeries.derivative_C, smul_zero, add_zero,
    PowerSeries.derivative_pow, PowerSeries.derivative_X, mul_one,
    Nat.add_sub_cancel, smul_eq_mul, map_mul, map_natCast]
  ring

private lemma deriv_mul_eq' {R : Type*} [CommRing R] (f g : R⟦X⟧) :
    d⁄dX (f * g) = f * d⁄dX g + g * d⁄dX f := by
  rw [(d⁄dX).leibniz, smul_eq_mul, smul_eq_mul, add_comm]

private lemma coeff_nat_mul_X_pow' {R : Type*} [CommRing R] (c : R) (k : ℕ) (f : R⟦X⟧) (m : ℕ)
    (hkm : k ≤ m) :
    PowerSeries.coeff m (PowerSeries.C c * (PowerSeries.X ^ k * f)) =
      c * PowerSeries.coeff (m - k) f := by
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', ite_eq_left hkm]

private lemma coeff_nat_mul_X_pow_lt' {R : Type*} [CommRing R] (c : R) (k : ℕ) (f : R⟦X⟧) (m : ℕ)
    (hkm : m < k) :
    PowerSeries.coeff m (PowerSeries.C c * (PowerSeries.X ^ k * f)) = 0 := by
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
    ite_eq_right (not_le.mpr hkm), mul_zero]

/-! ### Section 2: Algebraic equation, ODEs, D-finiteness, and P-recursive recurrence -/

/-- Quadratic algebraic equation satisfied by `y = topWalkSeries K 1 2 0`
(`arXiv:2605.10113v2`, Section 2, `A176677-neu.tex`):
`(z^3 - z^2) y^2 + (1 - 3z + 2z^2) y + (2z - 1) = 0`. -/
theorem topWalkSeries_one_two_algebraic_eq (K : Type*) [Field K] [CharZero K] :
    let y : K⟦X⟧ := topWalkSeries K 1 2 0
    (PowerSeries.X ^ 3 - PowerSeries.X ^ 2) * y ^ 2 +
        (1 - 3 * PowerSeries.X + 2 * PowerSeries.X ^ 2) * y +
      (2 * PowerSeries.X - 1) = 0 := by
  intro y
  have hcl := two_mul_one_sub_X_mul_X_sq_mul_topWalkSeries_one_two K
  have hW := kernelRadical_sq K
  rw [kernelDiscriminant_eq] at hW
  set S : K⟦X⟧ :=
    1 - 3 * PowerSeries.X + 2 * PowerSeries.X ^ 2 -
      2 * (1 - PowerSeries.X) * PowerSeries.X ^ 2 * y
  have hS : S = kernelRadical K := by simp only [S, y]; linear_combination -hcl
  have hmul : (4 : K⟦X⟧) * (1 - PowerSeries.X) * PowerSeries.X ^ 2 *
      ((PowerSeries.X ^ 3 - PowerSeries.X ^ 2) * y ^ 2 +
        (1 - 3 * PowerSeries.X + 2 * PowerSeries.X ^ 2) * y + (2 * PowerSeries.X - 1)) = 0 := by
    have hS2 : S ^ 2 = (1 - 3 * PowerSeries.X) ^ 2 - 4 * PowerSeries.X ^ 4 := by rw [hS, hW]
    simp only [S] at hS2
    linear_combination -hS2
  have h4x : (4 : K⟦X⟧) * (1 - PowerSeries.X) * PowerSeries.X ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (four_ne_zero_ps' K) (one_sub_X_ne_zero' K))
      (pow_ne_zero 2 PowerSeries.X_ne_zero)
  exact (mul_eq_zero.mp hmul).resolve_left h4x

/-- First-order inhomogeneous differential equation satisfied by `y = topWalkSeries K 1 2 0`
(`arXiv:2605.10113v2`, Section 2, `A176677-neu.tex`):
`6z^2 - 7z + 2 + (10z - 14z^2 + 4z^3 + 4z^4 - 2) y + (4z^5 - 9z^3 - z + 6z^2) y' = 0`. -/
theorem topWalkSeries_one_two_ode_first (K : Type*) [Field K] [CharZero K] :
    let y : K⟦X⟧ := topWalkSeries K 1 2 0
    (6 * PowerSeries.X ^ 2 - 7 * PowerSeries.X + 2) +
        (10 * PowerSeries.X - 14 * PowerSeries.X ^ 2 + 4 * PowerSeries.X ^ 3 +
          4 * PowerSeries.X ^ 4 - 2) * y +
        (4 * PowerSeries.X ^ 5 - 9 * PowerSeries.X ^ 3 - PowerSeries.X +
          6 * PowerSeries.X ^ 2) * d⁄dX y = 0 := by
  intro y
  have hcl := two_mul_one_sub_X_mul_X_sq_mul_topWalkSeries_one_two K
  have hW := kernelRadical_sq K
  rw [kernelDiscriminant_eq] at hW
  set S : K⟦X⟧ :=
    1 - 3 * PowerSeries.X + 2 * PowerSeries.X ^ 2 -
      2 * (1 - PowerSeries.X) * PowerSeries.X ^ 2 * y
  have hS : S = kernelRadical K := by simp only [S, y]; linear_combination -hcl
  have hS2 : S ^ 2 = (1 - 3 * PowerSeries.X) ^ 2 - 4 * PowerSeries.X ^ 4 := by rw [hS, hW]
  have hdS2 := congrArg (d⁄dX) hS2
  have hd_lhs : d⁄dX (S ^ 2) = 2 * S * d⁄dX S := by
    rw [PowerSeries.derivative_pow, show (2 - 1 : ℕ) = 1 from rfl, pow_one]; ring
  have hd_3 : d⁄dX (3 * PowerSeries.X : K⟦X⟧) = 3 := by
    have h : (3 : K⟦X⟧) * PowerSeries.X = PowerSeries.C (3 : K) * PowerSeries.X ^ (0 + 1) := by
      simp [map_ofNat]
    rw [h, deriv_C_mul_X_pow K 3 0]; simp [map_ofNat]
  have hd_4_4 : d⁄dX (4 * PowerSeries.X ^ 4 : K⟦X⟧) = 16 * PowerSeries.X ^ 3 := by
    have h : (4 : K⟦X⟧) * PowerSeries.X ^ 4 =
        PowerSeries.C (4 : K) * PowerSeries.X ^ (3 + 1) := by
      simp [map_ofNat]
    rw [h, deriv_C_mul_X_pow K 4 3]; norm_num [map_ofNat]
  have hd_rhs : d⁄dX ((1 - 3 * PowerSeries.X : K⟦X⟧) ^ 2 - 4 * PowerSeries.X ^ 4) =
      (-6 : K⟦X⟧) + 18 * PowerSeries.X - 16 * PowerSeries.X ^ 3 := by
    rw [map_sub, PowerSeries.derivative_pow, map_sub, PowerSeries.derivative_one, zero_sub,
      hd_3, hd_4_4]
    simp only [show (2 - 1 : ℕ) = 1 from rfl, pow_one]
    ring
  rw [hd_lhs, hd_rhs] at hdS2
  have hdS_eq : d⁄dX S = (-3 + 4 * PowerSeries.X) -
      (4 * PowerSeries.X - 6 * PowerSeries.X ^ 2) * y -
      (2 * PowerSeries.X ^ 2 - 2 * PowerSeries.X ^ 3) * d⁄dX y := by
    have hS' : S = 1 - 3 * PowerSeries.X + 2 * PowerSeries.X ^ 2 -
        (2 * PowerSeries.X ^ 2 - 2 * PowerSeries.X ^ 3) * y := by
      simp only [S]; ring
    have hd_2 : d⁄dX (2 * PowerSeries.X ^ 2 : K⟦X⟧) = 4 * PowerSeries.X := by
      have h : (2 : K⟦X⟧) * PowerSeries.X ^ 2 =
          PowerSeries.C (2 : K) * PowerSeries.X ^ (1 + 1) := by
        simp [map_ofNat]
      rw [h, deriv_C_mul_X_pow K 2 1]; norm_num [map_ofNat]
    have hd_2_3 : d⁄dX (2 * PowerSeries.X ^ 3 : K⟦X⟧) = 6 * PowerSeries.X ^ 2 := by
      have h : (2 : K⟦X⟧) * PowerSeries.X ^ 3 =
          PowerSeries.C (2 : K) * PowerSeries.X ^ (2 + 1) := by
        simp [map_ofNat]
      rw [h, deriv_C_mul_X_pow K 2 2]; norm_num [map_ofNat]
    rw [hS', map_sub, map_add, map_sub, PowerSeries.derivative_one, zero_sub,
      hd_3, hd_2, deriv_mul_eq' _ y, map_sub, hd_2, hd_2_3]
    ring
  have hS_sq_mul : 2 * ((1 - 3 * PowerSeries.X) ^ 2 - 4 * PowerSeries.X ^ 4) * d⁄dX S =
      (-6 + 18 * PowerSeries.X - 16 * PowerSeries.X ^ 3) * S := by
    calc
      2 * ((1 - 3 * PowerSeries.X) ^ 2 - 4 * PowerSeries.X ^ 4) * d⁄dX S
          = S * (2 * S * d⁄dX S) := by rw [← hS2]; ring
      _ = S * (-6 + 18 * PowerSeries.X - 16 * PowerSeries.X ^ 3) := by rw [hdS2]
      _ = (-6 + 18 * PowerSeries.X - 16 * PowerSeries.X ^ 3) * S := by ring
  rw [hdS_eq] at hS_sq_mul
  have hmul : (4 * PowerSeries.X : K⟦X⟧) * (1 - PowerSeries.X) *
      ((6 * PowerSeries.X ^ 2 - 7 * PowerSeries.X + 2) +
        (10 * PowerSeries.X - 14 * PowerSeries.X ^ 2 + 4 * PowerSeries.X ^ 3 +
          4 * PowerSeries.X ^ 4 - 2) * y +
        (4 * PowerSeries.X ^ 5 - 9 * PowerSeries.X ^ 3 - PowerSeries.X +
          6 * PowerSeries.X ^ 2) * d⁄dX y) = 0 := by
    linear_combination hS_sq_mul
  exact (mul_eq_zero.mp hmul).resolve_left
    (mul_ne_zero (four_X_ne_zero' K) (one_sub_X_ne_zero' K))

/-- Second-order homogeneous linear ODE satisfied by `y = topWalkSeries K 1 2 0`
(`arXiv:2605.10113v2`, Section 2, `A176677-neu.tex`). -/
theorem topWalkSeries_one_two_ode_hom (K : Type*) [Field K] [CharZero K] :
    let y : K⟦X⟧ := topWalkSeries K 1 2 0
    2 * (24 * PowerSeries.X ^ 4 - 6 * PowerSeries.X ^ 3 - 18 * PowerSeries.X ^ 2 +
        13 * PowerSeries.X - 3) * (PowerSeries.X - 1) * y +
      2 * (2 * PowerSeries.X - 1) * (24 * PowerSeries.X ^ 5 - 17 * PowerSeries.X ^ 4 -
        38 * PowerSeries.X ^ 3 + 54 * PowerSeries.X ^ 2 - 23 * PowerSeries.X + 3) * d⁄dX y +
      PowerSeries.X * (PowerSeries.X - 1) * (3 * PowerSeries.X - 2) *
        (2 * PowerSeries.X ^ 2 + 3 * PowerSeries.X - 1) * (2 * PowerSeries.X - 1) ^ 2 *
        (d⁄dX)^[2] y = 0 := by
  intro y
  have hode := topWalkSeries_one_two_ode_first K
  dsimp only at hode
  have hd_ode := congrArg (d⁄dX) hode
  rw [map_zero] at hd_ode
  have hd2 : d⁄dX (d⁄dX y) = (d⁄dX)^[2] y := rfl
  have hd_p0 : d⁄dX (6 * PowerSeries.X ^ 2 - 7 * PowerSeries.X + 2 : K⟦X⟧) =
      12 * PowerSeries.X - 7 := by
    have hexp : (6 * PowerSeries.X ^ 2 - 7 * PowerSeries.X + 2 : K⟦X⟧) =
        PowerSeries.C (6 : K) * PowerSeries.X ^ (1 + 1) -
          PowerSeries.C (7 : K) * PowerSeries.X ^ (0 + 1) + PowerSeries.C (2 : K) := by
      simp [map_ofNat]
    rw [hexp, map_add, map_sub, PowerSeries.derivative_C, deriv_C_mul_X_pow K 6 1,
      deriv_C_mul_X_pow K 7 0]
    norm_num [map_ofNat]
  have hd_p1 : d⁄dX (10 * PowerSeries.X - 14 * PowerSeries.X ^ 2 + 4 * PowerSeries.X ^ 3 +
      4 * PowerSeries.X ^ 4 - 2 : K⟦X⟧) =
      10 - 28 * PowerSeries.X + 12 * PowerSeries.X ^ 2 + 16 * PowerSeries.X ^ 3 := by
    have hexp : (10 * PowerSeries.X - 14 * PowerSeries.X ^ 2 + 4 * PowerSeries.X ^ 3 +
        4 * PowerSeries.X ^ 4 - 2 : K⟦X⟧) =
        PowerSeries.C (10 : K) * PowerSeries.X ^ (0 + 1) -
          PowerSeries.C (14 : K) * PowerSeries.X ^ (1 + 1) +
          PowerSeries.C (4 : K) * PowerSeries.X ^ (2 + 1) +
          PowerSeries.C (4 : K) * PowerSeries.X ^ (3 + 1) - PowerSeries.C (2 : K) := by
      simp [map_ofNat]
    rw [hexp, map_sub, map_add, map_add, map_sub, PowerSeries.derivative_C,
      deriv_C_mul_X_pow K 10 0, deriv_C_mul_X_pow K 14 1, deriv_C_mul_X_pow K 4 2,
      deriv_C_mul_X_pow K 4 3]
    norm_num [map_ofNat]
  have hd_p2 : d⁄dX (4 * PowerSeries.X ^ 5 - 9 * PowerSeries.X ^ 3 - PowerSeries.X +
      6 * PowerSeries.X ^ 2 : K⟦X⟧) =
      20 * PowerSeries.X ^ 4 - 27 * PowerSeries.X ^ 2 - 1 + 12 * PowerSeries.X := by
    have hexp : (4 * PowerSeries.X ^ 5 - 9 * PowerSeries.X ^ 3 - PowerSeries.X +
        6 * PowerSeries.X ^ 2 : K⟦X⟧) =
        PowerSeries.C (4 : K) * PowerSeries.X ^ (4 + 1) -
          PowerSeries.C (9 : K) * PowerSeries.X ^ (2 + 1) - PowerSeries.X +
          PowerSeries.C (6 : K) * PowerSeries.X ^ (1 + 1) := by
      simp [map_ofNat]
    rw [hexp, map_add, map_sub, map_sub, PowerSeries.derivative_X,
      deriv_C_mul_X_pow K 4 4, deriv_C_mul_X_pow K 9 2, deriv_C_mul_X_pow K 6 1]
    norm_num [map_ofNat]
  have hcomb :
      (6 * PowerSeries.X ^ 2 - 7 * PowerSeries.X + 2) * d⁄dX
        ((6 * PowerSeries.X ^ 2 - 7 * PowerSeries.X + 2) +
          (10 * PowerSeries.X - 14 * PowerSeries.X ^ 2 + 4 * PowerSeries.X ^ 3 +
            4 * PowerSeries.X ^ 4 - 2) * y +
          (4 * PowerSeries.X ^ 5 - 9 * PowerSeries.X ^ 3 - PowerSeries.X +
            6 * PowerSeries.X ^ 2) * d⁄dX y) -
      (12 * PowerSeries.X - 7) *
        ((6 * PowerSeries.X ^ 2 - 7 * PowerSeries.X + 2) +
          (10 * PowerSeries.X - 14 * PowerSeries.X ^ 2 + 4 * PowerSeries.X ^ 3 +
            4 * PowerSeries.X ^ 4 - 2) * y +
          (4 * PowerSeries.X ^ 5 - 9 * PowerSeries.X ^ 3 - PowerSeries.X +
            6 * PowerSeries.X ^ 2) * d⁄dX y) = 0 := by
    rw [hd_ode, hode, mul_zero, mul_zero, sub_zero]
  rw [map_add, map_add, deriv_mul_eq', deriv_mul_eq', hd_p0, hd_p1, hd_p2, hd2] at hcomb
  linear_combination hcomb

/-- `topWalkSeries K 1 2 0` (the A176677 generating function) is D-finite (`PowerSeries.IsDFinite`)
over `K`. -/
theorem topWalkSeries_one_two_isDFinite (K : Type*) [Field K] [CharZero K] :
    PowerSeries.IsDFinite K (topWalkSeries K 1 2 0) := by
  let p₀ : Polynomial K := 2 * (24 * Polynomial.X ^ 4 - 6 * Polynomial.X ^ 3 -
    18 * Polynomial.X ^ 2 + 13 * Polynomial.X - 3) * (Polynomial.X - 1)
  let p₁ : Polynomial K := 2 * (2 * Polynomial.X - 1) * (24 * Polynomial.X ^ 5 -
    17 * Polynomial.X ^ 4 - 38 * Polynomial.X ^ 3 + 54 * Polynomial.X ^ 2 -
    23 * Polynomial.X + 3)
  let p₂ : Polynomial K := Polynomial.X * (Polynomial.X - 1) * (3 * Polynomial.X - 2) *
    (2 * Polynomial.X ^ 2 + 3 * Polynomial.X - 1) * (2 * Polynomial.X - 1) ^ 2
  refine PowerSeries.isDFinite_def.mpr ⟨2, ![p₀, p₁, p₂], ?_, ?_⟩
  · change p₂ ≠ 0
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero Polynomial.X_ne_zero ?_) ?_) ?_) ?_
    · exact fun h ↦ by have := congrArg (Polynomial.eval 0) h; norm_num at this
    · exact fun h ↦ by have := congrArg (Polynomial.eval 0) h; norm_num at this
    · exact fun h ↦ by have := congrArg (Polynomial.eval 0) h; norm_num at this
    · exact pow_ne_zero 2 (fun h ↦ by have := congrArg (Polynomial.eval 0) h; norm_num at this)
  · rw [Fin.sum_univ_three]
    change p₀ • topWalkSeries K 1 2 0 + p₁ • d⁄dX (topWalkSeries K 1 2 0) +
      p₂ • (d⁄dX)^[2] (topWalkSeries K 1 2 0) = 0
    have hsmul : ∀ q : Polynomial K, ∀ f : K⟦X⟧,
        q • f = (q : K⟦X⟧) * f := fun q f ↦ by
      rw [Algebra.smul_def, PowerSeries.algebraMap_apply']
      simp only [Algebra.algebraMap_self, PowerSeries.map_id, id_eq]
    rw [hsmul, hsmul, hsmul]
    have hp₀ : (p₀ : K⟦X⟧) = 2 * (24 * PowerSeries.X ^ 4 - 6 * PowerSeries.X ^ 3 -
        18 * PowerSeries.X ^ 2 + 13 * PowerSeries.X - 3) * (PowerSeries.X - 1) := by
      rw [← Polynomial.coeToPowerSeries.ringHom_apply]
      simp only [p₀, map_mul, map_add, map_sub, map_pow, map_one, map_ofNat,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
    have hp₁ : (p₁ : K⟦X⟧) = 2 * (2 * PowerSeries.X - 1) * (24 * PowerSeries.X ^ 5 -
        17 * PowerSeries.X ^ 4 - 38 * PowerSeries.X ^ 3 + 54 * PowerSeries.X ^ 2 -
        23 * PowerSeries.X + 3) := by
      rw [← Polynomial.coeToPowerSeries.ringHom_apply]
      simp only [p₁, map_mul, map_add, map_sub, map_pow, map_one, map_ofNat,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
    have hp₂ : (p₂ : K⟦X⟧) = PowerSeries.X * (PowerSeries.X - 1) * (3 * PowerSeries.X - 2) *
        (2 * PowerSeries.X ^ 2 + 3 * PowerSeries.X - 1) * (2 * PowerSeries.X - 1) ^ 2 := by
      rw [← Polynomial.coeToPowerSeries.ringHom_apply]
      simp only [p₂, map_mul, map_add, map_sub, map_pow, map_one, map_ofNat,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
    rw [hp₀, hp₁, hp₂]
    exact topWalkSeries_one_two_ode_hom K

/-- Four-term holonomic recurrence for `m(n) = coeff n (topWalkSeries K 1 2 0)`
(`arXiv:2605.10113v2`, Section 2, `A176677-neu.tex`):
`4(n + 1)m(n) + 4m(n + 1) - (9n + 32)m(n + 2) + 2(3n + 14)m(n + 3) - (n + 6)m(n + 4) = 0`. -/
theorem topWalkSeries_one_two_recurrence (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    let m : ℕ → K := fun j ↦ PowerSeries.coeff j (topWalkSeries K 1 2 0)
    4 * ((n : K) + 1) * m n + 4 * m (n + 1) - (9 * (n : K) + 32) * m (n + 2) +
        2 * (3 * (n : K) + 14) * m (n + 3) - ((n : K) + 6) * m (n + 4) = 0 := by
  intro m
  set y : K⟦X⟧ := topWalkSeries K 1 2 0
  have hode := congrArg (PowerSeries.coeff (n + 4)) (topWalkSeries_one_two_ode_first K)
  rw [map_zero, map_add, map_add] at hode
  have h1 : PowerSeries.coeff (n + 4)
      (6 * PowerSeries.X ^ 2 - 7 * PowerSeries.X + 2 : K⟦X⟧) = 0 := by
    have hpoly : (6 * PowerSeries.X ^ 2 - 7 * PowerSeries.X + 2 : K⟦X⟧) =
        PowerSeries.C (6 : K) * (PowerSeries.X ^ 2 * 1) -
          PowerSeries.C (7 : K) * (PowerSeries.X ^ 1 * 1) +
          PowerSeries.C (2 : K) * (PowerSeries.X ^ 0 * 1) := by
      simp [map_ofNat]
    rw [hpoly, map_add, map_sub, coeff_nat_mul_X_pow' 6 2 _ _ (by omega),
      coeff_nat_mul_X_pow' 7 1 _ _ (by omega), coeff_nat_mul_X_pow' 2 0 _ _ (by omega)]
    have h0' : PowerSeries.coeff (n + 4 - 0) (1 : K⟦X⟧) = 0 := by
      rw [PowerSeries.coeff_one]; exact ite_eq_right (by omega)
    have h1' : PowerSeries.coeff (n + 4 - 1) (1 : K⟦X⟧) = 0 := by
      rw [PowerSeries.coeff_one]; exact ite_eq_right (by omega)
    have h2' : PowerSeries.coeff (n + 4 - 2) (1 : K⟦X⟧) = 0 := by
      rw [PowerSeries.coeff_one]; exact ite_eq_right (by omega)
    rw [h0', h1', h2']; ring
  have h2 : PowerSeries.coeff (n + 4)
      ((10 * PowerSeries.X - 14 * PowerSeries.X ^ 2 + 4 * PowerSeries.X ^ 3 +
        4 * PowerSeries.X ^ 4 - 2) * y) =
      -2 * m (n + 4) + 10 * m (n + 3) - 14 * m (n + 2) + 4 * m (n + 1) + 4 * m n := by
    have hexp : (10 * PowerSeries.X - 14 * PowerSeries.X ^ 2 + 4 * PowerSeries.X ^ 3 +
        4 * PowerSeries.X ^ 4 - 2) * y =
        PowerSeries.C (10 : K) * (PowerSeries.X ^ 1 * y) -
          PowerSeries.C (14 : K) * (PowerSeries.X ^ 2 * y) +
          PowerSeries.C (4 : K) * (PowerSeries.X ^ 3 * y) +
          PowerSeries.C (4 : K) * (PowerSeries.X ^ 4 * y) -
          PowerSeries.C (2 : K) * (PowerSeries.X ^ 0 * y) := by
      simp [map_ofNat]; ring
    rw [hexp, map_sub, map_add, map_add, map_sub, coeff_nat_mul_X_pow' 10 1 _ _ (by omega),
      coeff_nat_mul_X_pow' 14 2 _ _ (by omega), coeff_nat_mul_X_pow' 4 3 _ _ (by omega),
      coeff_nat_mul_X_pow' 4 4 _ _ (by omega), coeff_nat_mul_X_pow' 2 0 _ _ (by omega),
      show n + 4 - 1 = n + 3 by omega, show n + 4 - 2 = n + 2 by omega,
      show n + 4 - 3 = n + 1 by omega, show n + 4 - 4 = n by omega,
      show n + 4 - 0 = n + 4 by omega]
    norm_num [m, y]; ring
  have h3 : PowerSeries.coeff (n + 4)
      ((4 * PowerSeries.X ^ 5 - 9 * PowerSeries.X ^ 3 - PowerSeries.X +
        6 * PowerSeries.X ^ 2) * d⁄dX y) =
      4 * (n : K) * m n - 9 * ((n : K) + 2) * m (n + 2) + 6 * ((n : K) + 3) * m (n + 3) -
        ((n : K) + 4) * m (n + 4) := by
    have hexp : (4 * PowerSeries.X ^ 5 - 9 * PowerSeries.X ^ 3 - PowerSeries.X +
        6 * PowerSeries.X ^ 2) * d⁄dX y =
        PowerSeries.C (4 : K) * (PowerSeries.X ^ 5 * d⁄dX y) -
          PowerSeries.C (9 : K) * (PowerSeries.X ^ 3 * d⁄dX y) -
          PowerSeries.X ^ 1 * d⁄dX y + PowerSeries.C (6 : K) * (PowerSeries.X ^ 2 * d⁄dX y) := by
      simp [map_ofNat]; ring
    rw [hexp, map_add, map_sub, map_sub, coeff_nat_mul_X_pow' 9 3 _ _ (by omega),
      coeff_nat_mul_X_pow' 6 2 _ _ (by omega), PowerSeries.coeff_X_pow_mul']
    rw [ite_eq_left (by omega : 1 ≤ n + 4), show n + 4 - 3 = n + 1 by omega,
      show n + 4 - 2 = n + 2 by omega, show n + 4 - 1 = n + 3 by omega]
    by_cases hn0 : n = 0
    · subst hn0
      rw [coeff_nat_mul_X_pow_lt' 4 5 _ _ (by omega)]
      simp only [PowerSeries.coeff_derivative, Nat.cast_zero, mul_zero, zero_mul, zero_sub]
      norm_num [m, y]; ring
    · rw [coeff_nat_mul_X_pow' 4 5 _ _ (by omega), show n + 4 - 5 = n - 1 by omega]
      simp only [PowerSeries.coeff_derivative, show n - 1 + 1 = n by omega]
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hn0), Nat.cast_one]
      simp only [Nat.cast_add, Nat.cast_ofNat, m, y]
      ring
  rw [h1, zero_add, h2, h3] at hode
  linear_combination hode

/-- Initial coefficients `m(0) = 1, m(1) = 1, m(2) = 2, m(3) = 5` for OEIS A176677. -/
theorem topWalkSeries_one_two_init (K : Type*) [Semiring K] :
    PowerSeries.coeff 0 (topWalkSeries K 1 2 0) = 1 ∧
    PowerSeries.coeff 1 (topWalkSeries K 1 2 0) = 1 ∧
    PowerSeries.coeff 2 (topWalkSeries K 1 2 0) = 2 ∧
    PowerSeries.coeff 3 (topWalkSeries K 1 2 0) = 5 := by
  simp only [coeff_topWalkSeries]
  have h0 : Fintype.card (TwoLayerWalk 1 2 0 (0, .even) (0, .even)) = 1 := by decide
  have h1 : Fintype.card (TwoLayerWalk 1 2 1 (0, .even) (0, .even)) = 1 := by decide
  have h2 : Fintype.card (TwoLayerWalk 1 2 2 (0, .even) (0, .even)) = 2 := by decide
  have h3 : Fintype.card (TwoLayerWalk 1 2 3 (0, .even) (0, .even)) = 5 := by decide
  simp [h0, h1, h2, h3]

/-- Uniqueness of the sequence satisfying the Section 2 holonomic recurrence and initial values
`m(0) = 1, m(1) = 1, m(2) = 2, m(3) = 5`. -/
theorem topWalkSeries_one_two_unique_of_recurrence (K : Type*) [Field K] [CharZero K]
    (a : ℕ → K)
    (ha0 : a 0 = 1) (ha1 : a 1 = 1) (ha2 : a 2 = 2) (ha3 : a 3 = 5)
    (hrec : ∀ n : ℕ, 4 * ((n : K) + 1) * a n + 4 * a (n + 1) -
      (9 * (n : K) + 32) * a (n + 2) + 2 * (3 * (n : K) + 14) * a (n + 3) -
      ((n : K) + 6) * a (n + 4) = 0) :
    ∀ n : ℕ, a n = PowerSeries.coeff n (topWalkSeries K 1 2 0) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind k ih =>
    rcases k with _ | _ | _ | _ | n
    · simp [ha0, (topWalkSeries_one_two_init K).1]
    · simp [ha1, (topWalkSeries_one_two_init K).2.1]
    · simp [ha2, (topWalkSeries_one_two_init K).2.2.1]
    · simp [ha3, (topWalkSeries_one_two_init K).2.2.2]
    · have ih0 := ih n (by omega)
      have ih1 := ih (n + 1) (by omega)
      have ih2 := ih (n + 2) (by omega)
      have ih3 := ih (n + 3) (by omega)
      have hrec_a := hrec n
      have hrec_m := topWalkSeries_one_two_recurrence K n
      dsimp only at hrec_m
      have h6 : (n : K) + 6 ≠ 0 := by norm_cast
      have hdiff : ((n : K) + 6) *
          (a (n + 4) - PowerSeries.coeff (n + 4) (topWalkSeries K 1 2 0)) = 0 := by
        rw [ih0, ih1, ih2, ih3] at hrec_a
        linear_combination -hrec_a + hrec_m
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left h6)

/-- Exact A176677 coefficients `m(0)..m(9) = 1, 1, 2, 5, 14, 41, 123, 375, 1158, 3615`
(`arXiv:2605.10113v2`, `A176677-neu.tex`). -/
theorem topWalkSeries_one_two_coeffs (K : Type*) [Field K] [CharZero K] :
    PowerSeries.coeff 0 (topWalkSeries K 1 2 0) = 1 ∧
    PowerSeries.coeff 1 (topWalkSeries K 1 2 0) = 1 ∧
    PowerSeries.coeff 2 (topWalkSeries K 1 2 0) = 2 ∧
    PowerSeries.coeff 3 (topWalkSeries K 1 2 0) = 5 ∧
    PowerSeries.coeff 4 (topWalkSeries K 1 2 0) = 14 ∧
    PowerSeries.coeff 5 (topWalkSeries K 1 2 0) = 41 ∧
    PowerSeries.coeff 6 (topWalkSeries K 1 2 0) = 123 ∧
    PowerSeries.coeff 7 (topWalkSeries K 1 2 0) = 375 ∧
    PowerSeries.coeff 8 (topWalkSeries K 1 2 0) = 1158 ∧
    PowerSeries.coeff 9 (topWalkSeries K 1 2 0) = 3615 := by
  obtain ⟨m0, m1, m2, m3⟩ := topWalkSeries_one_two_init K
  have r0 := topWalkSeries_one_two_recurrence K 0
  have r1 := topWalkSeries_one_two_recurrence K 1
  have r2 := topWalkSeries_one_two_recurrence K 2
  have r3 := topWalkSeries_one_two_recurrence K 3
  have r4 := topWalkSeries_one_two_recurrence K 4
  have r5 := topWalkSeries_one_two_recurrence K 5
  dsimp only at r0 r1 r2 r3 r4 r5
  rw [m0, m1, m2, m3] at r0
  have m4 : PowerSeries.coeff 4 (topWalkSeries K 1 2 0) = 14 :=
    mul_left_cancel₀ (by norm_num : (6 : K) ≠ 0)
      (by simp only [Nat.cast_zero] at r0; linear_combination -r0)
  rw [m1, m2, m3, m4] at r1
  have m5 : PowerSeries.coeff 5 (topWalkSeries K 1 2 0) = 41 :=
    mul_left_cancel₀ (by norm_num : (7 : K) ≠ 0)
      (by simp only [Nat.cast_one] at r1; linear_combination -r1)
  rw [m2, m3, m4, m5] at r2
  have m6 : PowerSeries.coeff 6 (topWalkSeries K 1 2 0) = 123 :=
    mul_left_cancel₀ (by norm_num : (8 : K) ≠ 0)
      (by simp only [Nat.cast_ofNat] at r2; linear_combination -r2)
  rw [m3, m4, m5, m6] at r3
  have m7 : PowerSeries.coeff 7 (topWalkSeries K 1 2 0) = 375 :=
    mul_left_cancel₀ (by norm_num : (9 : K) ≠ 0)
      (by simp only [Nat.cast_ofNat] at r3; linear_combination -r3)
  rw [m4, m5, m6, m7] at r4
  have m8 : PowerSeries.coeff 8 (topWalkSeries K 1 2 0) = 1158 :=
    mul_left_cancel₀ (by norm_num : (10 : K) ≠ 0)
      (by simp only [Nat.cast_ofNat] at r4; linear_combination -r4)
  rw [m5, m6, m7, m8] at r5
  have m9 : PowerSeries.coeff 9 (topWalkSeries K 1 2 0) = 3615 :=
    mul_left_cancel₀ (by norm_num : (11 : K) ≠ 0)
      (by simp only [Nat.cast_ofNat] at r5; linear_combination -r5)
  exact ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, m9⟩

/-! ### Open Motzkin paths: algebraic equation, D-finiteness, and exact coefficients -/

private lemma two_X_sq_add_three_X_sub_one_ne_zero (K : Type*) [Field K] :
    (2 * PowerSeries.X ^ 2 + 3 * PowerSeries.X - 1 : K⟦X⟧) ≠ 0 := by
  intro h
  have h0 := congrArg PowerSeries.constantCoeff h
  simp at h0

/-- Quadratic algebraic equation satisfied by `o = openWalkSeries K 1 2`:
`(z - 4z^2 + z^3 + 2z^4) o^2 + (1 - 4z + z^2 + 2z^3) o + (z^2 + z - 1) = 0`. -/
theorem openWalkSeries_one_two_algebraic_eq (K : Type*) [Field K] [CharZero K] :
    let o : K⟦X⟧ := openWalkSeries K 1 2
    (PowerSeries.X - 4 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3 + 2 * PowerSeries.X ^ 4) * o ^ 2 +
        (1 - 4 * PowerSeries.X + PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3) * o +
      (PowerSeries.X ^ 2 + PowerSeries.X - 1) = 0 := by
  intro o
  set y : K⟦X⟧ := topWalkSeries K 1 2 0
  have halg := topWalkSeries_one_two_algebraic_eq K
  dsimp only at halg
  have hfeq := openWalkSeries_functional_eq K 1 2
  have hfeq' : (1 - 3 * PowerSeries.X - 2 * PowerSeries.X ^ 2) * o =
      1 - PowerSeries.X * (1 + PowerSeries.X) * y := by
    have hl : (1 : K⟦X⟧) - ((1 + 2 : ℕ) : K⟦X⟧) * PowerSeries.X +
        (((1 * 2 : ℕ) : K⟦X⟧) - 4) * PowerSeries.X ^ 2 =
        1 - 3 * PowerSeries.X - 2 * PowerSeries.X ^ 2 := by
      push_cast; ring
    have hr : (1 : K⟦X⟧) + (2 - ((2 : ℕ) : K⟦X⟧)) * PowerSeries.X -
        PowerSeries.X * (1 + (2 - ((1 : ℕ) : K⟦X⟧)) * PowerSeries.X) * y =
        1 - PowerSeries.X * (1 + PowerSeries.X) * y := by
      push_cast; ring
    rwa [hl, hr] at hfeq
  set A : K⟦X⟧ := 1 - (1 - 3 * PowerSeries.X - 2 * PowerSeries.X ^ 2) * o
  have hA : A = PowerSeries.X * (1 + PowerSeries.X) * y := by
    simp only [A]; linear_combination -hfeq'
  have hpoly :
      PowerSeries.X * (2 * PowerSeries.X ^ 2 + 3 * PowerSeries.X - 1) *
        ((PowerSeries.X - 4 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3 +
            2 * PowerSeries.X ^ 4) * o ^ 2 +
          (1 - 4 * PowerSeries.X + PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3) * o +
          (PowerSeries.X ^ 2 + PowerSeries.X - 1)) =
      (PowerSeries.X * (1 + PowerSeries.X)) ^ 2 *
        ((PowerSeries.X ^ 3 - PowerSeries.X ^ 2) * y ^ 2 +
          (1 - 3 * PowerSeries.X + 2 * PowerSeries.X ^ 2) * y + (2 * PowerSeries.X - 1)) := by
    have hsub :
        (PowerSeries.X ^ 3 - PowerSeries.X ^ 2) * A ^ 2 +
          (1 - 3 * PowerSeries.X + 2 * PowerSeries.X ^ 2) *
            (PowerSeries.X * (1 + PowerSeries.X)) * A +
          (2 * PowerSeries.X - 1) * (PowerSeries.X * (1 + PowerSeries.X)) ^ 2 =
        (PowerSeries.X * (1 + PowerSeries.X)) ^ 2 *
          ((PowerSeries.X ^ 3 - PowerSeries.X ^ 2) * y ^ 2 +
            (1 - 3 * PowerSeries.X + 2 * PowerSeries.X ^ 2) * y + (2 * PowerSeries.X - 1)) := by
      rw [hA]; ring
    rw [← hsub]
    simp only [A]; ring
  rw [halg, mul_zero] at hpoly
  exact (mul_eq_zero.mp hpoly).resolve_left
    (mul_ne_zero PowerSeries.X_ne_zero (two_X_sq_add_three_X_sub_one_ne_zero K))

/-- `openWalkSeries K 1 2` is algebraic over `K[X]`, hence D-finite (`PowerSeries.IsDFinite`). -/
theorem openWalkSeries_one_two_isDFinite (K : Type*) [Field K] [CharZero K] :
    PowerSeries.IsDFinite K (openWalkSeries K 1 2) := by
  refine PowerSeries.isDFinite_of_isAlgebraic ?_
  let P : Polynomial (Polynomial K) :=
    Polynomial.C (Polynomial.X - 4 * Polynomial.X ^ 2 + Polynomial.X ^ 3 +
        2 * Polynomial.X ^ 4) * Polynomial.X ^ 2 +
      Polynomial.C ((1 : Polynomial K) - 4 * Polynomial.X + Polynomial.X ^ 2 +
        2 * Polynomial.X ^ 3) * Polynomial.X +
      Polynomial.C (Polynomial.X ^ 2 + Polynomial.X - 1)
  refine ⟨P, ?_, ?_⟩
  · intro h0
    have hcoeff0 := congrArg (fun p : Polynomial (Polynomial K) ↦ p.coeff 0) h0
    have hmid : (Polynomial.C ((1 : Polynomial K) - 4 * Polynomial.X +
        Polynomial.X ^ 2 + 2 * Polynomial.X ^ 3) * Polynomial.X).coeff 0 = 0 := by
      simp
    simp only [P, Polynomial.coeff_add, Polynomial.coeff_C_mul_X_pow,
      Polynomial.coeff_C_zero, Polynomial.coeff_zero, hmid] at hcoeff0
    have hev : (Polynomial.X ^ 2 + Polynomial.X - 1 : Polynomial K).eval 0 = 0 := by
      have hterm : Polynomial.X ^ 2 + Polynomial.X - (1 : Polynomial K) = 0 := by
        simpa using hcoeff0
      rw [hterm, Polynomial.eval_zero]
    norm_num at hev
  · simp only [P, Polynomial.aeval_add, Polynomial.aeval_mul, Polynomial.aeval_C,
      Polynomial.aeval_X_pow, Polynomial.aeval_X]
    have halg := openWalkSeries_one_two_algebraic_eq K
    dsimp only at halg
    have hcoe : ∀ q : Polynomial K,
        algebraMap (Polynomial K) K⟦X⟧ q = (q : K⟦X⟧) := fun q ↦ by
      rw [PowerSeries.algebraMap_apply']
      simp only [Algebra.algebraMap_self, PowerSeries.map_id, id_eq]
    rw [hcoe, hcoe, hcoe]
    have h1 : ((Polynomial.X - 4 * Polynomial.X ^ 2 + Polynomial.X ^ 3 +
        2 * Polynomial.X ^ 4 : Polynomial K) : K⟦X⟧) =
        PowerSeries.X - 4 * PowerSeries.X ^ 2 + PowerSeries.X ^ 3 + 2 * PowerSeries.X ^ 4 := by
      rw [← Polynomial.coeToPowerSeries.ringHom_apply]
      simp only [map_add, map_sub, map_mul, map_pow, map_ofNat,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
    have h2 : (((1 : Polynomial K) - 4 * Polynomial.X + Polynomial.X ^ 2 +
        2 * Polynomial.X ^ 3 : Polynomial K) : K⟦X⟧) =
        1 - 4 * PowerSeries.X + PowerSeries.X ^ 2 + 2 * PowerSeries.X ^ 3 := by
      rw [← Polynomial.coeToPowerSeries.ringHom_apply]
      simp only [map_add, map_sub, map_mul, map_pow, map_one, map_ofNat,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
    have h3 : ((Polynomial.X ^ 2 + Polynomial.X - 1 : Polynomial K) : K⟦X⟧) =
        PowerSeries.X ^ 2 + PowerSeries.X - 1 := by
      rw [← Polynomial.coeToPowerSeries.ringHom_apply]
      simp only [map_add, map_sub, map_pow, map_one,
        Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
    rw [h1, h2, h3]
    exact halg

/-- Closed-form Taylor recurrence relating open-path counts `o(n) = coeff n (openWalkSeries K 1 2)`
to A176677 counts `m(n) = coeff n (topWalkSeries K 1 2 0)`:
`o(n + 2) - 3 o(n + 1) - 2 o(n) = -m(n + 1) - m(n)` for all `n`. -/
theorem openWalkSeries_one_two_recurrence (K : Type*) [CommRing K] (n : ℕ) :
    PowerSeries.coeff (n + 2) (openWalkSeries K 1 2) -
        3 * PowerSeries.coeff (n + 1) (openWalkSeries K 1 2) -
        2 * PowerSeries.coeff n (openWalkSeries K 1 2) =
      -PowerSeries.coeff (n + 1) (topWalkSeries K 1 2 0) -
        PowerSeries.coeff n (topWalkSeries K 1 2 0) := by
  have hfeq := congrArg (PowerSeries.coeff (n + 2)) (openWalkSeries_functional_eq K 1 2)
  have hl : (1 - ((1 + 2 : ℕ) : K⟦X⟧) * PowerSeries.X +
      (((1 * 2 : ℕ) : K⟦X⟧) - 4) * PowerSeries.X ^ 2) * openWalkSeries K 1 2 =
      openWalkSeries K 1 2 -
        PowerSeries.C (3 : K) * (PowerSeries.X ^ 1 * openWalkSeries K 1 2) -
        PowerSeries.C (2 : K) * (PowerSeries.X ^ 2 * openWalkSeries K 1 2) := by
    simp [map_ofNat]; ring
  have hr : (1 : K⟦X⟧) + (2 - ((2 : ℕ) : K⟦X⟧)) * PowerSeries.X -
      PowerSeries.X * (1 + (2 - ((1 : ℕ) : K⟦X⟧)) * PowerSeries.X) * topWalkSeries K 1 2 0 =
      1 - PowerSeries.X ^ 1 * topWalkSeries K 1 2 0 -
        PowerSeries.X ^ 2 * topWalkSeries K 1 2 0 := by
    push_cast; ring
  rw [hl, hr] at hfeq
  rw [map_sub, map_sub, coeff_nat_mul_X_pow' 3 1 _ _ (by omega),
    coeff_nat_mul_X_pow' 2 2 _ _ (by omega)] at hfeq
  have h1c : PowerSeries.coeff (n + 2) (1 : K⟦X⟧) = 0 := by
    rw [PowerSeries.coeff_one]; exact ite_eq_right (by omega)
  rw [map_sub, map_sub, h1c, zero_sub, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_X_pow_mul', ite_eq_left (by omega : 1 ≤ n + 2),
    ite_eq_left (by omega : 2 ≤ n + 2), show n + 2 - 1 = n + 1 by omega,
    show n + 2 - 2 = n by omega] at hfeq
  exact hfeq

/-- Exact Taylor coefficients for open odd-variant Motzkin paths (`A176677-neu.tex`,
`arXiv:2605.10113v2`, Section 1 & Theorem 1):
`o(0)..o(9) = 1, 2, 6, 19, 62, 205, 684, 2298, 7764, 26355`. -/
theorem openWalkSeries_one_two_coeffs (K : Type*) [Field K] [CharZero K] :
    PowerSeries.coeff 0 (openWalkSeries K 1 2) = 1 ∧
    PowerSeries.coeff 1 (openWalkSeries K 1 2) = 2 ∧
    PowerSeries.coeff 2 (openWalkSeries K 1 2) = 6 ∧
    PowerSeries.coeff 3 (openWalkSeries K 1 2) = 19 ∧
    PowerSeries.coeff 4 (openWalkSeries K 1 2) = 62 ∧
    PowerSeries.coeff 5 (openWalkSeries K 1 2) = 205 ∧
    PowerSeries.coeff 6 (openWalkSeries K 1 2) = 684 ∧
    PowerSeries.coeff 7 (openWalkSeries K 1 2) = 2298 ∧
    PowerSeries.coeff 8 (openWalkSeries K 1 2) = 7764 ∧
    PowerSeries.coeff 9 (openWalkSeries K 1 2) = 26355 := by
  have o0 : PowerSeries.coeff 0 (openWalkSeries K 1 2) = 1 := by
    rw [coeff_openWalkSeries_eq_card_oddVariant]
    have hcard : Fintype.card (Σ l, OddVariantMotzkinPath 0 0 l) = 1 := by decide
    simp [hcard]
  have o1 : PowerSeries.coeff 1 (openWalkSeries K 1 2) = 2 := by
    rw [coeff_openWalkSeries_eq_card_oddVariant]
    have hcard : Fintype.card (Σ l, OddVariantMotzkinPath 1 0 l) = 2 := by decide
    simp [hcard]
  obtain ⟨m0, m1, m2, m3, m4, m5, m6, m7, m8, _⟩ := topWalkSeries_one_two_coeffs K
  have q0 := openWalkSeries_one_two_recurrence K 0
  have q1 := openWalkSeries_one_two_recurrence K 1
  have q2 := openWalkSeries_one_two_recurrence K 2
  have q3 := openWalkSeries_one_two_recurrence K 3
  have q4 := openWalkSeries_one_two_recurrence K 4
  have q5 := openWalkSeries_one_two_recurrence K 5
  have q6 := openWalkSeries_one_two_recurrence K 6
  have q7 := openWalkSeries_one_two_recurrence K 7
  have o2 : PowerSeries.coeff 2 (openWalkSeries K 1 2) = 6 := by
    rw [o0, o1, m0, m1] at q0; linear_combination q0
  have o3 : PowerSeries.coeff 3 (openWalkSeries K 1 2) = 19 := by
    rw [o1, o2, m1, m2] at q1; linear_combination q1
  have o4 : PowerSeries.coeff 4 (openWalkSeries K 1 2) = 62 := by
    rw [o2, o3, m2, m3] at q2; linear_combination q2
  have o5 : PowerSeries.coeff 5 (openWalkSeries K 1 2) = 205 := by
    rw [o3, o4, m3, m4] at q3; linear_combination q3
  have o6 : PowerSeries.coeff 6 (openWalkSeries K 1 2) = 684 := by
    rw [o4, o5, m4, m5] at q4; linear_combination q4
  have o7 : PowerSeries.coeff 7 (openWalkSeries K 1 2) = 2298 := by
    rw [o5, o6, m5, m6] at q5; linear_combination q5
  have o8 : PowerSeries.coeff 8 (openWalkSeries K 1 2) = 7764 := by
    rw [o6, o7, m6, m7] at q6; linear_combination q6
  have o9 : PowerSeries.coeff 9 (openWalkSeries K 1 2) = 26355 := by
    rw [o7, o8, m7, m8] at q7; linear_combination q7
  exact ⟨o0, o1, o2, o3, o4, o5, o6, o7, o8, o9⟩

/-! ### Section 1 Sanity-Check Inequalities (Historical v1 Checks) -/

private lemma one_sub_laurentX_ne_zero' (K : Type*) [Field K] : 1 - laurentX K ≠ 0 := by
  intro h
  have hL : HahnSeries.ofPowerSeries ℤ K (1 - PowerSeries.X) = 0 := by
    rw [map_sub, map_one, laurentX_eq]; exact h
  have h1 : (1 - PowerSeries.X : K⟦X⟧) = 0 :=
    HahnSeries.ofPowerSeries_injective (hL.trans (map_zero _).symm)
  have h0 := congrArg PowerSeries.constantCoeff h1
  simp at h0

private lemma natCast_laurent_ne_zero'' (n : ℕ) (hn : n ≠ 0) : (n : ℚ⸨X⸩) ≠ 0 := by
  have h : (n : ℚ⸨X⸩) = (((n : ℚ⟦X⟧)) : ℚ⸨X⸩) := by simp
  rw [h]
  intro h0
  have h1 : (n : ℚ⟦X⟧) = 0 :=
    HahnSeries.ofPowerSeries_injective (h0.trans (map_zero _).symm)
  have h2 : (n : ℚ) = 0 := by simpa using congrArg PowerSeries.constantCoeff h1
  exact hn (Nat.cast_eq_zero.mp h2)

/-- Sanity-check inequality over `ℚ⸨X⸩` (historical check against v1 `A176677.tex`; already
corrected to `+2z^2` in `arXiv:2605.10113v2` / `A176677-neu.tex`): the expression
`(1 - 3z - 2z^2 - W) / (2(1 - z)z^2)` has constant coefficient `-1` and does not equal `f₀(z)`. -/
theorem erratum_f0_printed_ne :
    (topWalkSeries ℚ 1 2 0 : ℚ⸨X⸩) ≠
      (1 - 3 * laurentX ℚ - 2 * laurentX ℚ ^ 2 - (kernelRadical ℚ : ℚ⸨X⸩)) /
        (2 * (1 - laurentX ℚ) * laurentX ℚ ^ 2) := by
  intro heq
  rw [topWalkSeries_one_two_zero_laurent] at heq
  have hz : laurentX ℚ ≠ 0 := laurentX_ne_zero ℚ
  have h2 : (2 : ℚ⸨X⸩) ≠ 0 := natCast_laurent_ne_zero'' 2 (by decide)
  have h4 : (4 : ℚ⸨X⸩) ≠ 0 := natCast_laurent_ne_zero'' 4 (by decide)
  have h1z : 1 - laurentX ℚ ≠ 0 := one_sub_laurentX_ne_zero' ℚ
  have hdenom : 2 * (1 - laurentX ℚ) * laurentX ℚ ^ 2 ≠ 0 :=
    mul_ne_zero (mul_ne_zero h2 h1z) (pow_ne_zero 2 hz)
  have hnum := mul_right_cancel₀ (inv_ne_zero hdenom) heq
  have h4z2 : (4 : ℚ⸨X⸩) * laurentX ℚ ^ 2 = 0 := by linear_combination hnum
  exact (mul_ne_zero h4 (pow_ne_zero 2 hz)) h4z2

/-- Sanity-check inequality over `ℚ⸨X⸩` (historical check against v1 `A176677.tex`; already
corrected in `arXiv:2605.10113v2` / `A176677-neu.tex`): the expression
`[-(1 + s₁^2)/(1 - z) + 1/z^2 - 2/z] / s₁^2` differs from `f₀(z) = (1 + s₁^2) / ((1 - z) s₁^2)`. -/
theorem erratum_evenLevel_printed_ne :
    (topWalkSeries ℚ 1 2 0 : ℚ⸨X⸩) ≠
      (-(1 + kernelRoot₁ ℚ ^ 2) / (1 - laurentX ℚ) +
          1 / laurentX ℚ ^ 2 - 2 / laurentX ℚ) /
        kernelRoot₁ ℚ ^ 2 := by
  intro heq
  have h0 := topWalkSeries_one_two_even_laurent ℚ 0
  simp only [mul_zero, zero_add] at h0
  rw [h0] at heq
  have hz : laurentX ℚ ≠ 0 := laurentX_ne_zero ℚ
  have h1z : 1 - laurentX ℚ ≠ 0 := one_sub_laurentX_ne_zero' ℚ
  have hs1 : kernelRoot₁ ℚ ^ 2 ≠ 0 := pow_ne_zero 2 (kernelRoot₁_ne_zero ℚ)
  have h2 : (2 : ℚ⸨X⸩) ≠ 0 := natCast_laurent_ne_zero'' 2 (by decide)
  have hnum : (1 + kernelRoot₁ ℚ ^ 2) / (1 - laurentX ℚ) =
      (-(1 + kernelRoot₁ ℚ ^ 2) / (1 - laurentX ℚ) + 1 / laurentX ℚ ^ 2 - 2 / laurentX ℚ) := by
    have hmul := congrArg (· * kernelRoot₁ ℚ ^ 2) heq
    rw [div_mul_eq_mul_div, mul_div_mul_right _ _ hs1, div_mul_cancel₀ _ hs1] at hmul
    exact hmul
  have hs1_cl : (2 : ℚ⸨X⸩) * laurentX ℚ ^ 2 * kernelRoot₁ ℚ ^ 2 =
      1 - 3 * laurentX ℚ + (kernelRadical ℚ : ℚ⸨X⸩) := by
    rw [kernelRoot₁_sq]
    exact mul_div_cancel₀ _ (mul_ne_zero h2 (pow_ne_zero 2 hz))
  have hmul : (1 + kernelRoot₁ ℚ ^ 2) / (1 - laurentX ℚ) * ((1 - laurentX ℚ) * laurentX ℚ ^ 2) =
      (-(1 + kernelRoot₁ ℚ ^ 2) / (1 - laurentX ℚ) + 1 / laurentX ℚ ^ 2 - 2 / laurentX ℚ) *
        ((1 - laurentX ℚ) * laurentX ℚ ^ 2) :=
    congrArg (· * ((1 - laurentX ℚ) * laurentX ℚ ^ 2)) hnum
  have hL : (1 + kernelRoot₁ ℚ ^ 2) / (1 - laurentX ℚ) * ((1 - laurentX ℚ) * laurentX ℚ ^ 2) =
      laurentX ℚ ^ 2 * (1 + kernelRoot₁ ℚ ^ 2) := by
    rw [← mul_assoc, div_mul_cancel₀ _ h1z]; ring
  have hR : (-(1 + kernelRoot₁ ℚ ^ 2) / (1 - laurentX ℚ) + 1 / laurentX ℚ ^ 2 -
        2 / laurentX ℚ) * ((1 - laurentX ℚ) * laurentX ℚ ^ 2) =
      -(laurentX ℚ ^ 2 * (1 + kernelRoot₁ ℚ ^ 2)) + (1 - 2 * laurentX ℚ) * (1 - laurentX ℚ) := by
    have t1 : (-(1 + kernelRoot₁ ℚ ^ 2) / (1 - laurentX ℚ)) * ((1 - laurentX ℚ) * laurentX ℚ ^ 2) =
        -(laurentX ℚ ^ 2 * (1 + kernelRoot₁ ℚ ^ 2)) := by
      rw [← mul_assoc, div_mul_cancel₀ _ h1z]; ring
    have t2 : (1 / laurentX ℚ ^ 2) * ((1 - laurentX ℚ) * laurentX ℚ ^ 2) = 1 - laurentX ℚ := by
      rw [mul_comm (1 - laurentX ℚ), ← mul_assoc, div_mul_cancel₀ _ (pow_ne_zero 2 hz), one_mul]
    have t3 : (2 / laurentX ℚ) * ((1 - laurentX ℚ) * laurentX ℚ ^ 2) =
        2 * laurentX ℚ * (1 - laurentX ℚ) := by
      rw [pow_two, mul_comm (1 - laurentX ℚ), ← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ hz]
    rw [sub_mul, add_mul, t1, t2, t3]
    ring
  rw [hL, hR] at hmul
  have hW : (kernelRadical ℚ : ℚ⸨X⸩) = 0 := by linear_combination hmul - hs1_cl
  have h0_K : kernelRadical ℚ = 0 :=
    HahnSeries.ofPowerSeries_injective (hW.trans (map_zero _).symm)
  have hconst := congrArg PowerSeries.constantCoeff h0_K
  rw [constantCoeff_kernelRadical, map_zero] at hconst
  exact one_ne_zero hconst

/-- Sanity-check counting lemma (historical check against v1 `A176677.tex`; already corrected to
`2z` in `arXiv:2605.10113v2` / `A176677-neu.tex`): there are `2` length-1 open odd-variant Motzkin
paths (`↑` and `→`), so the linear coefficient of `F(1) + G(1)` is `2 ≠ 3`. -/
theorem erratum_openWalkSeries_card_one :
    Fintype.card (Σ l, OddVariantMotzkinPath 1 0 l) = 2 ∧
    PowerSeries.coeff 1 (openWalkSeries ℚ 1 2) ≠ 3 := by
  have hcard : Fintype.card (Σ l, OddVariantMotzkinPath 1 0 l) = 2 := by decide
  refine ⟨hcard, ?_⟩
  rw [(openWalkSeries_one_two_coeffs ℚ).2.1]
  norm_num

/-- Sanity-check counting lemma (historical check against v1 `A176677.tex`; already corrected to
`6z^2` in `arXiv:2605.10113v2` / `A176677-neu.tex`): there are `6` length-2 open odd-variant Motzkin
paths (`→→`, `→↑`, `↑→₁`, `↑→₂`, `↑↓`, `↑↑`), so the quadratic coefficient of `F(1) + G(1)` is
`6 ≠ 3`. -/
theorem erratum_openWalkSeries_card_two :
    Fintype.card (Σ l, OddVariantMotzkinPath 2 0 l) = 6 ∧
    PowerSeries.coeff 2 (openWalkSeries ℚ 1 2) ≠ 3 := by
  have hcard : Fintype.card (Σ l, OddVariantMotzkinPath 2 0 l) = 6 := by decide
  refine ⟨hcard, ?_⟩
  rw [(openWalkSeries_one_two_coeffs ℚ).2.2.1]
  norm_num

end Papers.arxiv_2605_10113
