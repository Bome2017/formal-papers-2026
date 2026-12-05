module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gerardo Barrera, Waldemar Barrera, Juan
   Pablo Navarrete, "Unimodular Zeros of Selmer's Harmonic Trinomials", arXiv:2610.22132,
   https://arxiv.org/abs/2610.22132. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

import Mathlib.RingTheory.RootsOfUnity.Complex
import TauCeti.RingTheory.RootsOfUnity.FourthAndSixth

/-!
# Geometry of Unit-Circle Solutions and Primitive Roots of Unity

This module develops the explicit arithmetic and geometry of the canonical primitive cube root of
unity `HarmonicTrinomial.zeta` ($e^{2\pi i / 3}$) and primitive sixth roots of unity needed to
classify unimodular zeros of harmonic trinomials (Gerardo Barrera, Waldemar Barrera, and
Juan Pablo Navarrete, *Unimodular Zeros of Selmer's Harmonic Trinomials*, `arXiv:2610.22132`).

## Main declarations

- **Canonical cube root of unity and exponential values**:
  `HarmonicTrinomial.zeta`, `HarmonicTrinomial.zeta_def`, `HarmonicTrinomial.norm_zeta`,
  `HarmonicTrinomial.zeta_ne_zero`, `HarmonicTrinomial.zeta_eq`, `HarmonicTrinomial.zeta_sq_eq`,
  `HarmonicTrinomial.exp_two_pi_div_three_mul_I`,
  `HarmonicTrinomial.exp_neg_two_pi_div_three_mul_I`,
  `HarmonicTrinomial.exp_pi_div_three_mul_I`, `HarmonicTrinomial.exp_neg_pi_div_three_mul_I`,
  `HarmonicTrinomial.zeta_pow_three`, `HarmonicTrinomial.zeta_ne_one`,
  `HarmonicTrinomial.zeta_sq_ne_one`, `HarmonicTrinomial.zeta_ne_zeta_sq`,
  `HarmonicTrinomial.one_add_zeta_add_zeta_sq`, `HarmonicTrinomial.zeta_inv`,
  `HarmonicTrinomial.zeta_sq_inv`, `HarmonicTrinomial.neg_zeta_sq_pow_six`,
  `HarmonicTrinomial.neg_zeta_pow_six`, `HarmonicTrinomial.neg_zeta_eq_neg_zeta_sq_inv`.
- **Unit-circle geometry**:
  `HarmonicTrinomial.unit_add_add_one_eq_zero_iff`,
  `HarmonicTrinomial.unit_add_sub_one_eq_zero_iff`,
  `HarmonicTrinomial.unit_sub_add_one_eq_zero_iff`,
  `HarmonicTrinomial.unit_sub_sub_one_eq_zero_iff`.
- **Cube and sixth roots of unity, orders, and congruences**:
  `HarmonicTrinomial.pow_three_eq_one_iff`, `HarmonicTrinomial.pow_six_eq_one_iff`,
  `HarmonicTrinomial.zeta_sq_zpow_eq_one_iff_three_dvd_two_mul`,
  `HarmonicTrinomial.zeta_sq_zpow_eq_one_iff`, `HarmonicTrinomial.zeta_zpow_eq_one_iff`,
  `HarmonicTrinomial.neg_zeta_sq_zpow_eq_one_iff`, `HarmonicTrinomial.neg_zeta_zpow_eq_one_iff`,
  `HarmonicTrinomial.orderOf_zeta`, `HarmonicTrinomial.orderOf_zeta_sq`,
  `HarmonicTrinomial.orderOf_neg_one_complex`, `HarmonicTrinomial.orderOf_neg_zeta_sq`,
  `HarmonicTrinomial.orderOf_neg_zeta`, `HarmonicTrinomial.isPrimitiveRoot_zeta`,
  `HarmonicTrinomial.isPrimitiveRoot_zeta_sq`, `HarmonicTrinomial.isPrimitiveRoot_neg_zeta_sq`,
  `HarmonicTrinomial.isPrimitiveRoot_neg_zeta`, `HarmonicTrinomial.orderOf_eq_six_iff`,
  `HarmonicTrinomial.isPrimitiveRoot_six_iff`, `HarmonicTrinomial.zeta_zpow_eq_zeta_zpow_iff`,
  `HarmonicTrinomial.neg_zeta_sq_zpow_eq_neg_zeta_sq_zpow_iff`.

## Source correspondence

- `Unimodular_harmonic_trinomials.tex`:
  - : `HarmonicTrinomial.unit_add_add_one_eq_zero_iff`,
    `HarmonicTrinomial.unit_add_sub_one_eq_zero_iff`,
    `HarmonicTrinomial.unit_sub_add_one_eq_zero_iff`,
    `HarmonicTrinomial.unit_sub_sub_one_eq_zero_iff`.
  - : `HarmonicTrinomial.pow_three_eq_one_iff`,
    `HarmonicTrinomial.pow_six_eq_one_iff`,
    `HarmonicTrinomial.zeta_sq_zpow_eq_one_iff_three_dvd_two_mul`,
    `HarmonicTrinomial.zeta_sq_zpow_eq_one_iff`, `HarmonicTrinomial.zeta_zpow_eq_one_iff`,
    `HarmonicTrinomial.neg_zeta_sq_zpow_eq_one_iff`, `HarmonicTrinomial.neg_zeta_zpow_eq_one_iff`,
    `HarmonicTrinomial.orderOf_zeta`, `HarmonicTrinomial.orderOf_zeta_sq`,
    `HarmonicTrinomial.orderOf_neg_one_complex`, `HarmonicTrinomial.orderOf_neg_zeta_sq`,
    `HarmonicTrinomial.orderOf_neg_zeta`, `HarmonicTrinomial.isPrimitiveRoot_zeta`,
    `HarmonicTrinomial.isPrimitiveRoot_zeta_sq`, `HarmonicTrinomial.isPrimitiveRoot_neg_zeta_sq`,
    `HarmonicTrinomial.isPrimitiveRoot_neg_zeta`, `HarmonicTrinomial.orderOf_eq_six_iff`,
    `HarmonicTrinomial.isPrimitiveRoot_six_iff`, `HarmonicTrinomial.zeta_zpow_eq_zeta_zpow_iff`,
    `HarmonicTrinomial.neg_zeta_sq_zpow_eq_neg_zeta_sq_zpow_iff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace HarmonicTrinomial

/-! ### Canonical cube root of unity and basic identities -/

/-- The canonical primitive cube root of unity $\zeta = \exp(2\pi i / 3)$. -/
noncomputable def zeta : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)

/-- Definitional unfolding of `HarmonicTrinomial.zeta`. -/
theorem zeta_def : zeta = Complex.exp (2 * Real.pi * Complex.I / 3) := rfl

/-- `HarmonicTrinomial.zeta` lies on the unit circle. -/
@[simp, grind =]
theorem norm_zeta : ‖zeta‖ = 1 := by
  rw [zeta_def, show (2 * Real.pi * Complex.I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I
    by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- `HarmonicTrinomial.zeta` is nonzero. -/
theorem zeta_ne_zero : zeta ≠ 0 := by
  rw [zeta_def]
  exact Complex.exp_ne_zero _

/-- Cartesian form of `HarmonicTrinomial.zeta`: $\zeta = -1/2 + (\sqrt{3}/2) i$. -/
theorem zeta_eq : zeta = (-1 / 2 : ℂ) + (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
  rw [zeta_def, show (2 * Real.pi * Complex.I / 3 : ℂ) = ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I
    by push_cast; ring, Complex.exp_ofReal_mul_I]
  have hcos : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]
    ring
  have hsin : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  rw [hcos, hsin]
  push_cast
  ring

/-- Cartesian form of `zeta ^ 2`: $\zeta^2 = -1/2 - (\sqrt{3}/2) i$. -/
theorem zeta_sq_eq : zeta ^ 2 = (-1 / 2 : ℂ) - (Real.sqrt 3 / 2 : ℂ) * Complex.I := by
  have hsqrt : (Real.sqrt 3 : ℂ) ^ 2 = 3 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  rw [zeta_eq]
  simp only [add_sq, mul_pow, div_pow, Complex.I_sq, hsqrt]
  ring

/-- The third power of `HarmonicTrinomial.zeta` is `1`. -/
theorem zeta_pow_three : zeta ^ 3 = 1 := by
  rw [zeta_def, ← Complex.exp_nat_mul,
    show ((3 : ℕ) : ℂ) * (2 * Real.pi * Complex.I / 3) = 2 * Real.pi * Complex.I
      by push_cast; ring]
  exact Complex.exp_two_pi_mul_I

/-- `HarmonicTrinomial.zeta` is not equal to `1`. -/
theorem zeta_ne_one : zeta ≠ 1 := by
  intro h
  have hre := congr_arg Complex.re h
  rw [zeta_eq] at hre
  norm_num at hre

/-- `zeta ^ 2` is not equal to `1`. -/
theorem zeta_sq_ne_one : zeta ^ 2 ≠ 1 := by
  intro h
  have hre := congr_arg Complex.re h
  rw [zeta_sq_eq] at hre
  norm_num at hre

/-- `HarmonicTrinomial.zeta` is distinct from `zeta ^ 2`. -/
theorem zeta_ne_zeta_sq : zeta ≠ zeta ^ 2 := by
  intro h
  apply zeta_ne_one
  apply mul_left_cancel₀ zeta_ne_zero
  rw [← sq, ← h, mul_one]

/-- Cyclotomic relation `1 + zeta + zeta ^ 2 = 0`. -/
theorem one_add_zeta_add_zeta_sq : 1 + zeta + zeta ^ 2 = 0 := by
  rw [zeta_sq_eq, zeta_eq]
  ring

/-- Multiplicative inverse of `HarmonicTrinomial.zeta`: `zeta⁻¹ = zeta ^ 2`. -/
theorem zeta_inv : zeta⁻¹ = zeta ^ 2 :=
  inv_eq_of_mul_eq_one_right (by rw [show zeta * zeta ^ 2 = zeta ^ 3 by ring, zeta_pow_three])

/-- Multiplicative inverse of `zeta ^ 2`: `(zeta ^ 2)⁻¹ = zeta`. -/
theorem zeta_sq_inv : (zeta ^ 2)⁻¹ = zeta :=
  inv_eq_of_mul_eq_one_right (by rw [show zeta ^ 2 * zeta = zeta ^ 3 by ring, zeta_pow_three])

/-- The sixth power of `-zeta ^ 2` is `1`. -/
theorem neg_zeta_sq_pow_six : (-zeta ^ 2) ^ 6 = 1 := by
  calc (-zeta ^ 2) ^ 6 = (zeta ^ 3) ^ 4 := by ring
    _ = 1 := by rw [zeta_pow_three, one_pow]

/-- The sixth power of `-zeta` is `1`. -/
theorem neg_zeta_pow_six : (-zeta) ^ 6 = 1 := by
  calc (-zeta) ^ 6 = (zeta ^ 3) ^ 2 := by ring
    _ = 1 := by rw [zeta_pow_three, one_pow]

/-- Multiplicative inverse relation `-zeta = (-zeta ^ 2)⁻¹`. -/
theorem neg_zeta_eq_neg_zeta_sq_inv : -zeta = (-zeta ^ 2)⁻¹ :=
  eq_inv_of_mul_eq_one_left
    (by rw [neg_mul_neg, show zeta * zeta ^ 2 = zeta ^ 3 by ring, zeta_pow_three])

/-- Exponential evaluation $\exp((2\pi / 3) i) = \zeta$. -/
theorem exp_two_pi_div_three_mul_I :
    Complex.exp ((2 * Real.pi / 3 : ℂ) * Complex.I) = zeta := by
  rw [zeta_def]
  congr 1
  ring

/-- Exponential evaluation $\exp(-(2\pi / 3) i) = \zeta^2$. -/
theorem exp_neg_two_pi_div_three_mul_I :
    Complex.exp (-(2 * Real.pi / 3 : ℂ) * Complex.I) = zeta ^ 2 := by
  rw [neg_mul, Complex.exp_neg, exp_two_pi_div_three_mul_I, zeta_inv]

/-- Exponential evaluation $\exp((\pi / 3) i) = -\zeta^2$. -/
theorem exp_pi_div_three_mul_I :
    Complex.exp ((Real.pi / 3 : ℂ) * Complex.I) = -zeta ^ 2 := by
  rw [show (Real.pi / 3 : ℂ) * Complex.I = Real.pi * Complex.I + -(2 * Real.pi / 3 : ℂ) * Complex.I
    by ring, Complex.exp_add, Complex.exp_pi_mul_I, exp_neg_two_pi_div_three_mul_I, neg_one_mul]

/-- Exponential evaluation $\exp(-(\pi / 3) i) = -\zeta$. -/
theorem exp_neg_pi_div_three_mul_I :
    Complex.exp (-(Real.pi / 3 : ℂ) * Complex.I) = -zeta := by
  rw [neg_mul, Complex.exp_neg, exp_pi_div_three_mul_I, ← neg_zeta_eq_neg_zeta_sq_inv]

/-! ### Unit-circle solutions to trinomial equations -/

/-- Unit-modulus solutions to `u + v + 1 = 0` are `{zeta, zeta ^ 2}` in either order. -/
theorem unit_add_add_one_eq_zero_iff {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    u + v + 1 = 0 ↔ (u = zeta ∧ v = zeta ^ 2) ∨ (u = zeta ^ 2 ∧ v = zeta) := by
  constructor
  · intro h
    have hv_eq : v = -(1 + u) := eq_neg_of_add_eq_zero_right (by linear_combination h)
    have hu_norm : u.re ^ 2 + u.im ^ 2 = 1 := by
      have hsq : Complex.normSq u = 1 := by rw [Complex.normSq_eq_norm_sq, hu, one_pow]
      simpa [Complex.normSq_apply, sq] using hsq
    have h1u_norm : (1 + u.re) ^ 2 + u.im ^ 2 = 1 := by
      have hsq : Complex.normSq (1 + u) = 1 := by
        rw [Complex.normSq_eq_norm_sq, ← norm_neg, ← hv_eq, hv, one_pow]
      simpa [Complex.normSq_apply, sq] using hsq
    have hre : u.re = -1 / 2 := by linarith
    have him_sq : u.im ^ 2 = (Real.sqrt 3 / 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]
      rw [hre] at hu_norm
      linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp him_sq with him | him
    · left
      have hu_eq : u = zeta := by
        apply Complex.ext
        · simpa [zeta_eq] using hre
        · simpa [zeta_eq] using him
      refine ⟨hu_eq, ?_⟩
      rw [hv_eq, hu_eq]
      linear_combination -one_add_zeta_add_zeta_sq
    · right
      have hu_eq : u = zeta ^ 2 := by
        apply Complex.ext
        · simpa [zeta_sq_eq] using hre
        · simpa [zeta_sq_eq] using him
      refine ⟨hu_eq, ?_⟩
      rw [hv_eq, hu_eq]
      linear_combination -one_add_zeta_add_zeta_sq
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · linear_combination one_add_zeta_add_zeta_sq
    · linear_combination one_add_zeta_add_zeta_sq

/-- Unit-modulus solutions to `u + v - 1 = 0` are `{-zeta, -zeta ^ 2}` in either order. -/
theorem unit_add_sub_one_eq_zero_iff {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    u + v - 1 = 0 ↔ (u = -zeta ∧ v = -zeta ^ 2) ∨ (u = -zeta ^ 2 ∧ v = -zeta) := by
  have h := unit_add_add_one_eq_zero_iff (u := -u) (v := -v) (by simpa using hu) (by simpa using hv)
  rw [show (-u) + (-v) + 1 = -(u + v - 1) by ring, neg_eq_zero] at h
  simpa [neg_eq_iff_eq_neg] using h

/-- Unit-modulus solutions to `u - v + 1 = 0` are `(zeta, -zeta ^ 2)` and `(zeta ^ 2, -zeta)`. -/
theorem unit_sub_add_one_eq_zero_iff {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    u - v + 1 = 0 ↔ (u = zeta ∧ v = -zeta ^ 2) ∨ (u = zeta ^ 2 ∧ v = -zeta) := by
  have h := unit_add_add_one_eq_zero_iff (u := u) (v := -v) hu (by simpa using hv)
  rw [show u + (-v) + 1 = u - v + 1 by ring] at h
  simpa [neg_eq_iff_eq_neg] using h

/-- Unit-modulus solutions to `u - v - 1 = 0` are `(-zeta, zeta ^ 2)` and `(-zeta ^ 2, zeta)`. -/
theorem unit_sub_sub_one_eq_zero_iff {u v : ℂ} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    u - v - 1 = 0 ↔ (u = -zeta ∧ v = zeta ^ 2) ∨ (u = -zeta ^ 2 ∧ v = zeta) := by
  have h := unit_add_add_one_eq_zero_iff (u := -u) (v := v) (by simpa using hu) hv
  rw [show (-u) + v + 1 = -(u - v - 1) by ring, neg_eq_zero] at h
  simpa [neg_eq_iff_eq_neg] using h

/-! ### Cube and sixth roots of unity, orders, and primitive roots -/

/-- The complex cube roots of unity are `1`, `zeta`, and `zeta ^ 2`. -/
theorem pow_three_eq_one_iff {z : ℂ} : z ^ 3 = 1 ↔ z = 1 ∨ z = zeta ∨ z = zeta ^ 2 := by
  have hfac : z ^ 3 - 1 = (z - 1) * (z - zeta) * (z - zeta ^ 2) := by
    calc
      z ^ 3 - 1 = z ^ 3 - (1 + zeta + zeta ^ 2) * z ^ 2 +
          ((1 + zeta + zeta ^ 2) - 1 + zeta ^ 3) * z - zeta ^ 3 := by
        rw [one_add_zeta_add_zeta_sq, zeta_pow_three]
        ring
      _ = (z - 1) * (z - zeta) * (z - zeta ^ 2) := by ring
  rw [← sub_eq_zero, hfac, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero,
    or_assoc]

/-- The complex sixth roots of unity are `1`, `-zeta ^ 2`, `zeta`, `-1`, `zeta ^ 2`, `-zeta`. -/
theorem pow_six_eq_one_iff {z : ℂ} :
    z ^ 6 = 1 ↔ z = 1 ∨ z = -zeta ^ 2 ∨ z = zeta ∨ z = -1 ∨ z = zeta ^ 2 ∨ z = -zeta := by
  have hfac : z ^ 6 - 1 = (z ^ 3 - 1) * -((-z) ^ 3 - 1) := by ring
  rw [← sub_eq_zero, hfac, mul_eq_zero, neg_eq_zero, sub_eq_zero, sub_eq_zero,
    pow_three_eq_one_iff, pow_three_eq_one_iff]
  simp only [neg_eq_iff_eq_neg]
  tauto

/-- `HarmonicTrinomial.zeta` is a primitive cube root of unity. -/
theorem isPrimitiveRoot_zeta : IsPrimitiveRoot zeta 3 := by
  rw [zeta_def]
  simpa using Complex.isPrimitiveRoot_exp 3 (by decide)

/-- `zeta ^ 2` is a primitive cube root of unity. -/
theorem isPrimitiveRoot_zeta_sq : IsPrimitiveRoot (zeta ^ 2) 3 :=
  isPrimitiveRoot_zeta.pow_of_coprime 2 (by decide)

/-- The complex primitive sixth roots of unity are precisely `-zeta` and `-zeta ^ 2`. -/
theorem isPrimitiveRoot_six_iff {z : ℂ} :
    IsPrimitiveRoot z 6 ↔ z = -zeta ∨ z = -zeta ^ 2 := by
  rw [TauCeti.isPrimitiveRoot_six_iff]
  have hfac : z ^ 2 - z + 1 = (z + zeta) * (z + zeta ^ 2) := by
    calc
      z ^ 2 - z + 1 = z ^ 2 + (zeta + zeta ^ 2) * z + zeta ^ 3 := by
        linear_combination -z * one_add_zeta_add_zeta_sq - zeta_pow_three
      _ = (z + zeta) * (z + zeta ^ 2) := by ring
  rw [hfac, mul_eq_zero, add_eq_zero_iff_eq_neg, add_eq_zero_iff_eq_neg]

/-- `-zeta ^ 2` is a primitive sixth root of unity. -/
theorem isPrimitiveRoot_neg_zeta_sq : IsPrimitiveRoot (-zeta ^ 2) 6 :=
  isPrimitiveRoot_six_iff.mpr (Or.inr rfl)

/-- `-zeta` is a primitive sixth root of unity. -/
theorem isPrimitiveRoot_neg_zeta : IsPrimitiveRoot (-zeta) 6 :=
  isPrimitiveRoot_six_iff.mpr (Or.inl rfl)

/-- For `m : ℤ`, `(zeta ^ 2) ^ m = 1` if and only if `3 ∣ 2 * m`. -/
theorem zeta_sq_zpow_eq_one_iff_three_dvd_two_mul (m : ℤ) :
    (zeta ^ 2) ^ m = 1 ↔ (3 : ℤ) ∣ 2 * m := by
  rw [← zpow_natCast zeta 2, ← zpow_mul]
  norm_cast
  exact isPrimitiveRoot_zeta.zpow_eq_one_iff_dvd (2 * m)

/-- For `m : ℤ`, `(zeta ^ 2) ^ m = 1` if and only if `3 ∣ m`. -/
theorem zeta_sq_zpow_eq_one_iff (m : ℤ) : (zeta ^ 2) ^ m = 1 ↔ (3 : ℤ) ∣ m := by
  rw [zeta_sq_zpow_eq_one_iff_three_dvd_two_mul]
  exact ⟨(by decide : IsCoprime (3 : ℤ) 2).dvd_of_dvd_mul_left, fun h ↦ dvd_mul_of_dvd_right h 2⟩

/-- For `m : ℤ`, `zeta ^ m = 1` if and only if `3 ∣ m`. -/
theorem zeta_zpow_eq_one_iff (m : ℤ) : zeta ^ m = 1 ↔ (3 : ℤ) ∣ m :=
  isPrimitiveRoot_zeta.zpow_eq_one_iff_dvd m

/-- For `m : ℤ`, `(-zeta ^ 2) ^ m = 1` if and only if `6 ∣ m`. -/
theorem neg_zeta_sq_zpow_eq_one_iff (m : ℤ) : (-zeta ^ 2) ^ m = 1 ↔ (6 : ℤ) ∣ m :=
  isPrimitiveRoot_neg_zeta_sq.zpow_eq_one_iff_dvd m

/-- For `m : ℤ`, `(-zeta) ^ m = 1` if and only if `6 ∣ m`. -/
theorem neg_zeta_zpow_eq_one_iff (m : ℤ) : (-zeta) ^ m = 1 ↔ (6 : ℤ) ∣ m :=
  isPrimitiveRoot_neg_zeta.zpow_eq_one_iff_dvd m

/-- `HarmonicTrinomial.zeta` has multiplicative order `3`. -/
theorem orderOf_zeta : orderOf zeta = 3 :=
  isPrimitiveRoot_zeta.eq_orderOf.symm

/-- `zeta ^ 2` has multiplicative order `3`. -/
theorem orderOf_zeta_sq : orderOf (zeta ^ 2) = 3 :=
  isPrimitiveRoot_zeta_sq.eq_orderOf.symm

/-- `-1 : ℂ` has multiplicative order `2`. -/
theorem orderOf_neg_one_complex : orderOf (-1 : ℂ) = 2 := by
  rw [orderOf_neg_one, ringChar.eq_zero]
  norm_num

/-- `-zeta ^ 2` has multiplicative order `6`. -/
theorem orderOf_neg_zeta_sq : orderOf (-zeta ^ 2) = 6 :=
  isPrimitiveRoot_neg_zeta_sq.eq_orderOf.symm

/-- `-zeta` has multiplicative order `6`. -/
theorem orderOf_neg_zeta : orderOf (-zeta) = 6 :=
  isPrimitiveRoot_neg_zeta.eq_orderOf.symm

/-- A complex number has multiplicative order `6` if and only if it is `-zeta` or `-zeta ^ 2`. -/
theorem orderOf_eq_six_iff {z : ℂ} : orderOf z = 6 ↔ z = -zeta ∨ z = -zeta ^ 2 :=
  IsPrimitiveRoot.iff_orderOf.symm.trans isPrimitiveRoot_six_iff

private lemma zpow_eq_zpow_iff_modEq_of_zpow_eq_one_iff {z : ℂ} (hz : z ≠ 0) {n : ℤ}
    (h : ∀ m : ℤ, z ^ m = 1 ↔ n ∣ m) (a b : ℤ) : z ^ a = z ^ b ↔ a ≡ b [ZMOD n] := by
  rw [← div_eq_one_iff_eq (zpow_ne_zero b hz), ← zpow_sub₀ hz, h, Int.modEq_iff_dvd, dvd_sub_comm]

/-- Integer powers `zeta ^ a = zeta ^ b` coincide if and only if `a ≡ b [ZMOD 3]`. -/
theorem zeta_zpow_eq_zeta_zpow_iff (a b : ℤ) : zeta ^ a = zeta ^ b ↔ a ≡ b [ZMOD 3] :=
  zpow_eq_zpow_iff_modEq_of_zpow_eq_one_iff zeta_ne_zero zeta_zpow_eq_one_iff a b

/-- Integer powers `(-zeta ^ 2) ^ a = (-zeta ^ 2) ^ b` coincide if and only if `a ≡ b [ZMOD 6]`. -/
theorem neg_zeta_sq_zpow_eq_neg_zeta_sq_zpow_iff (a b : ℤ) :
    (-zeta ^ 2) ^ a = (-zeta ^ 2) ^ b ↔ a ≡ b [ZMOD 6] :=
  zpow_eq_zpow_iff_modEq_of_zpow_eq_one_iff
    (neg_ne_zero.mpr (pow_ne_zero 2 zeta_ne_zero)) neg_zeta_sq_zpow_eq_one_iff a b

end HarmonicTrinomial
