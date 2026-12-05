module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Calderon, "Ljunggren--Jacobsthal and
   Bailey-Type Congruences for Rectangular Gaussian Binomial Coefficients", arXiv:2608.00347,
   https://arxiv.org/abs/2608.00347. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_00347.Defs

import PaperLib.NumberTheory.Supercongruence.Wolstenholme
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Padics.PadicIntegers

/-!
# Kalinin's Gaussian Wolstenholme Theorem and Shared Congruence Helpers

Formalization of Kalinin's Gaussian Wolstenholme theorem from Section 1 of Kevin Calderon's
*Ljunggren--Jacobsthal and Bailey-Type Congruences for Rectangular Gaussian Binomial Coefficients*
(`arXiv:2608.00347`, `reccongruencestex.tex`), together with shared
modular and $p$-adic congruence helpers, under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2608_00347.admissibleSquare`, `Papers.arxiv_2608_00347.kalininPowerSum`,
  `Papers.arxiv_2608_00347.kalininPowerSum_isModIntegral`,
  `Papers.arxiv_2608_00347.kalininPowerSum_modEq`,
  `Papers.arxiv_2608_00347.kalinin_rectangular_special_case`
* Shared helpers: `not_dvd_abs_sq`, `not_dvd_sq_add_sq`, `padicCoeHom`, `toPadicI`,
  `rectToPadicInt`, `qModEq_ppow_iff_dvd_padicI`, `sum_Icc_qa_inv_pow_eq_zero`

## Source correspondence

* `reccongruencestex.tex`: `\label{eq:admissible-gaussian-block}`,
  `\label{eq:kalinin-rectangular-special-case}`.

## Formalization Notes

None.
-/

public section

open QuadraticAlgebra
open scoped Finset QuadraticAlgebra

namespace Papers.arxiv_2608_00347

/-! ### 0. Shared Arithmetic and Modular Congruence Helpers -/

section Helpers

/-- Rational Gaussian quadratic extension parameter check `r ^ 2 ≠ -1 + 0 * r`. -/
theorem fact_neg_one_rat : Fact (∀ r : ℚ, r ^ 2 ≠ (-1 : ℚ) + 0 * r) :=
  ⟨fun r hr ↦ by nlinarith [sq_nonneg r]⟩

/-- The imaginary unit `ω` in `QuadraticAlgebra ℚ (-1) 0` satisfies `ω ^ 2 = -1`. -/
theorem omega_sq_rat : (ω : QuadraticAlgebra ℚ (-1) 0) ^ 2 = -1 := by ext <;> simp [sq]

/-- Coordinate embedding `(n, m) ↦ ⟨n, m⟩` into `QuadraticAlgebra ℤ (-1) 0` is injective. -/
theorem injOn_mk_int (s : Set (ℕ × ℕ)) :
    Set.InjOn (fun nm : ℕ × ℕ ↦ (⟨(nm.1 : ℤ), (nm.2 : ℤ)⟩ : QuadraticAlgebra ℤ (-1) 0)) s :=
  fun _ _ _ _ h ↦ Prod.ext (Int.ofNat.inj (congrArg re h)) (Int.ofNat.inj (congrArg im h))

/-- Any integer in `[1, p - 1]` is not divisible by `p`. -/
theorem not_dvd_Icc {p n : ℕ} (hn : n ∈ Finset.Icc 1 (p - 1)) : ¬ p ∣ n :=
  fun hd ↦ by simp only [Finset.mem_Icc] at hn; have := Nat.le_of_dvd (by omega) hd; omega

/-- Sum of `d`-th powers over the unit group `Fˣ` vanishes for `0 < d` and `d + 1 < |F|`. -/
theorem sum_units_pow_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F] {d : ℕ}
    (hd : 0 < d) (hlt : d + 1 < Fintype.card F) : ∑ u : Fˣ, (u : F) ^ d = 0 := by
  rw [FiniteField.sum_pow_units F d, ite_eq_right_iff]
  exact fun hdvd ↦ by have := Nat.le_of_dvd hd hdvd; omega

/-- Split a sum over `Icc 1 p` at the top endpoint `p`. -/
theorem sum_Icc_one_succ {M : Type*} [AddCommMonoid M] {p : ℕ} (hp : 1 ≤ p) (f : ℕ → M) :
    ∑ x ∈ Finset.Icc 1 p, f x = f p + ∑ x ∈ Finset.Icc 1 (p - 1), f x := by
  rw [show Finset.Icc 1 p = insert p (Finset.Icc 1 (p - 1)) by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
    Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]

/-- Nonzero integer coordinates give a nonzero `rectToRat` image. -/
theorem rectToRat_ne_zero {z : QuadraticAlgebra ℤ (-1) 0} (hz : z.re ≠ 0 ∨ z.im ≠ 0) :
    rectToRat z ≠ 0 := fun h0 ↦ hz.elim
  (fun h ↦ h (Int.cast_injective (α := ℚ) (by simpa using congrArg re h0)))
  (fun h ↦ h (Int.cast_injective (α := ℚ) (by simpa using congrArg im h0)))

/-- Power of a natural number cast in `QuadraticAlgebra ℤ (-1) 0`. -/
theorem natCast_pow_qa (p k : ℕ) :
    (p : QuadraticAlgebra ℤ (-1) 0) ^ k = ⟨(p : ℤ) ^ k, 0⟩ := by
  rw [show (p : QuadraticAlgebra ℤ (-1) 0) ^ k = algebraMap ℤ _ ((p : ℤ) ^ k) by
    rw [map_pow, map_natCast]]; rfl

/-- The `rectToRat` image of any Gaussian integer is `M`-integral. -/
theorem isModInt_rect (M : ℕ) (z : QuadraticAlgebra ℤ (-1) 0) :
    IsModIntegral M (rectToRat z) :=
  ⟨Rat.isModIntegral_intCast M _, Rat.isModIntegral_intCast M _⟩

/-- Product of `M`-integral elements in `QuadraticAlgebra ℚ (-1) 0` is `M`-integral. -/
theorem isModInt_mul {M : ℕ} {x y : QuadraticAlgebra ℚ (-1) 0}
    (hx : IsModIntegral M x) (hy : IsModIntegral M y) : IsModIntegral M (x * y) :=
  hx.mul (Rat.isModIntegral_intCast M (-1)) (Rat.isModIntegral_zero M) hy

/-- Natural powers of `M`-integral elements in `QuadraticAlgebra ℚ (-1) 0` are `M`-integral. -/
theorem isModInt_pow {M : ℕ} {x : QuadraticAlgebra ℚ (-1) 0}
    (hx : IsModIntegral M x) (n : ℕ) : IsModIntegral M (x ^ n) :=
  hx.pow (Rat.isModIntegral_intCast M (-1)) (Rat.isModIntegral_zero M) n

/-- Any `p`-integral element in `QuadraticAlgebra ℚ (-1) 0` is `p ^ r`-integral. -/
theorem isModInt_pow_r {p r : ℕ} {x : QuadraticAlgebra ℚ (-1) 0}
    (hx : IsModIntegral p x) : IsModIntegral (p ^ r) x := by
  rcases eq_or_ne r 0 with rfl | _
  · rw [pow_zero, isModIntegral_iff]; simp [Rat.isModIntegral_iff]
  · exact ⟨hx.1.pow_right r, hx.2.pow_right r⟩

private def modIntSubring (p : ℕ) : Subring (QuadraticAlgebra ℚ (-1) 0) where
  carrier := {x | IsModIntegral p x}; zero_mem' := isModIntegral_zero p
  one_mem' := isModIntegral_one p; add_mem' hx hy := hx.add hy
  neg_mem' hx := hx.neg; mul_mem' hx hy := isModInt_mul hx hy

private lemma coe_modIntSubring_ofNat (p n : ℕ) [n.AtLeastTwo] :
    ((no_index (OfNat.ofNat n) : modIntSubring p) : QuadraticAlgebra ℚ (-1) 0) =
      no_index (OfNat.ofNat n) := rfl

/-- Left multiplication of a `QModEq` congruence by an `M`-integral factor. -/
theorem qModEq_mul_l {M : ℕ} {c x y : QuadraticAlgebra ℚ (-1) 0}
    (hc : IsModIntegral M c) (h : QModEq M x y) : QModEq M (c * x) (c * y) :=
  h.mul_left (Rat.isModIntegral_intCast M (-1)) (Rat.isModIntegral_zero M) hc

/-- Multiplication of two `QModEq` congruences in `QuadraticAlgebra ℚ (-1) 0`. -/
theorem qModEq_qa_mul {M : ℕ} {x₁ y₁ x₂ y₂ : QuadraticAlgebra ℚ (-1) 0}
    (hx₁ : IsModIntegral M x₁) (hy₂ : IsModIntegral M y₂)
    (h₁ : QModEq M x₁ y₁) (h₂ : QModEq M x₂ y₂) : QModEq M (x₁ * x₂) (y₁ * y₂) :=
  h₁.mul (Rat.isModIntegral_intCast M (-1)) (Rat.isModIntegral_zero M) hx₁ hy₂ h₂

/-- Left multiplication of `QModEq M x 0` by an `M`-integral factor preserves congruence to `0`. -/
theorem qModEq_mul_zero_l {M : ℕ} {c x : QuadraticAlgebra ℚ (-1) 0}
    (hc : IsModIntegral M c) (h : QModEq M x 0) : QModEq M (c * x) 0 :=
  (qModEq_mul_l hc h).congr rfl (by simp)

/-- Multiplying a `p`-integral element by `p ^ k` yields `QModEq (p ^ m) ... 0` for `m ≤ k`. -/
theorem qModEq_mul_ppow_zero {p k m : ℕ} {x : QuadraticAlgebra ℚ (-1) 0}
    (hx : IsModIntegral p x) (hkm : m ≤ k) :
    QModEq (p ^ m) ((p : QuadraticAlgebra ℚ (-1) 0) ^ k * x) 0 := by
  rw [qModEq_iff, show (p : QuadraticAlgebra ℚ (-1) 0) ^ k = algebraMap ℚ _ ((p : ℚ) ^ k) by
    rw [map_pow, map_natCast]]
  simp only [re_mul, im_mul, algebraMap_re, algebraMap_im, mul_zero, zero_mul, add_zero, re_zero,
    im_zero]
  exact ⟨Rat.qModEq_mul_prime_pow_zero hx.1 hkm, Rat.qModEq_mul_prime_pow_zero hx.2 hkm⟩

private lemma qModEq_cancel_four {p r : ℕ} (hp2 : (2 : ℕ).Coprime p)
    {x : QuadraticAlgebra ℚ (-1) 0} (h : QModEq (p ^ r) (4 * x) 0) : QModEq (p ^ r) x 0 := by
  have h14 := (Rat.isModIntegral_and_dvd_num_of_eq_div (by norm_num)
    (by simpa using (hp2.pow_right r).pow_left 2) (by norm_num : (1 / 4 : ℚ) = (1 : ℤ) / 4)).1
  refine (qModEq_mul_l (c := ((1 / 4 : ℚ) : QuadraticAlgebra ℚ (-1) 0))
    ⟨h14, Rat.isModIntegral_zero _⟩ h).congr ?_ (by simp)
  rw [← mul_assoc, show (((1 / 4 : ℚ) : QuadraticAlgebra ℚ (-1) 0) * 4) = 1 by ext <;> norm_num,
    one_mul]

private def zmodI (M : ℕ) (z : QuadraticAlgebra ℚ (-1) 0) : QuadraticAlgebra (ZMod M) (-1) 0 :=
  ⟨Rat.zmodOf M z.re, Rat.zmodOf M z.im⟩

private lemma zmodI_mul {M : ℕ} {x y : QuadraticAlgebra ℚ (-1) 0} (hx : IsModIntegral M x)
    (hy : IsModIntegral M y) : zmodI M (x * y) = zmodI M x * zmodI M y := by
  have hm := zmodOf_mul (a := -1) (b := 0) (M := M) (x := ⟨x.re, x.im⟩) (y := ⟨y.re, y.im⟩) hx hy
  have h1 := congrArg re hm; have h2 := congrArg im hm
  simp only [re_mul, im_mul, re_zmodOf, im_zmodOf, Int.cast_neg, Int.cast_one, Int.cast_zero]
    at h1 h2; exact QuadraticAlgebra.ext h1 h2

private lemma zmodI_pow {M : ℕ} {x : QuadraticAlgebra ℚ (-1) 0} (hx : IsModIntegral M x) :
    ∀ n : ℕ, zmodI M (x ^ n) = zmodI M x ^ n
  | 0 => by ext <;> simp [zmodI, Rat.zmodOf_def]
  | n + 1 => by rw [pow_succ, pow_succ, zmodI_mul (isModInt_pow hx n) hx, zmodI_pow hx n]

private lemma zmodI_sum {ι : Type*} {M : ℕ} (s : Finset ι) (f : ι → QuadraticAlgebra ℚ (-1) 0)
    (hf : ∀ i ∈ s, IsModIntegral M (f i)) :
    zmodI M (∑ i ∈ s, f i) = ∑ i ∈ s, zmodI M (f i) := QuadraticAlgebra.ext
  (by dsimp [zmodI]; rw [show (∑ i ∈ s, f i).re = ∑ i ∈ s, (f i).re from
        map_sum (reₗ (-1 : ℚ) 0) f s, Rat.zmodOf_sum s _ fun i hi ↦ (hf i hi).1]
      exact (map_sum (reₗ (-1 : ZMod M) 0) (fun i ↦ zmodI M (f i)) s).symm)
  (by dsimp [zmodI]; rw [show (∑ i ∈ s, f i).im = ∑ i ∈ s, (f i).im from
        map_sum (imₗ (-1 : ℚ) 0) f s, Rat.zmodOf_sum s _ fun i hi ↦ (hf i hi).2]
      exact (map_sum (imₗ (-1 : ZMod M) 0) (fun i ↦ zmodI M (f i)) s).symm)

private lemma qModEq_zero_iff_zmodI {M : ℕ} {x : QuadraticAlgebra ℚ (-1) 0}
    (hx : IsModIntegral M x) : QModEq M x 0 ↔ zmodI M x = 0 := by
  have hz : (Rat.zmodOf M 0 : ZMod M) = 0 := by simp [Rat.zmodOf_def]
  rw [qModEq_iff, QuadraticAlgebra.ext_iff, re_zero, im_zero]
  exact and_congr
    (by simpa [zmodI, hz] using Rat.qModEq_iff_zmodOf_eq hx.1 (Rat.isModIntegral_zero M))
    (by simpa [zmodI, hz] using Rat.qModEq_iff_zmodOf_eq hx.2 (Rat.isModIntegral_zero M))

private lemma zmod_val_eq_Icc (p : ℕ) {a b : ℕ} (ha1 : 1 ≤ a) (hap : a ≤ p) (hb1 : 1 ≤ b)
    (hbp : b ≤ p) (h : (a : ZMod p) = b) : a = b := by
  have hv := congrArg ZMod.val h; by_cases h1 : a = p <;> by_cases h2 : b = p
  · omega
  · rw [h1, ZMod.natCast_self, ZMod.val_zero, ZMod.val_natCast_of_lt (by omega)] at hv; omega
  · rw [h2, ZMod.natCast_self, ZMod.val_zero, ZMod.val_natCast_of_lt (by omega)] at hv; omega
  · rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at hv

/-- Convert `¬ p ∣ (x ^ 2 + y ^ 2)` to `natAbs` form on `ℤ`. -/
theorem not_dvd_abs_sq {p x y : ℕ} (h : ¬ p ∣ (x ^ 2 + y ^ 2)) :
    ¬ p ∣ ((x : ℤ) ^ 2 + (y : ℤ) ^ 2).natAbs := by
  simpa only [← Nat.cast_pow, ← Nat.cast_add, Int.natAbs_natCast] using h

/-- If `p` does not divide `z.re ^ 2 + z.im ^ 2`, then `(rectToRat z)⁻¹` is `p`-integral. -/
theorem rectToRat_inv_isModInt {p : ℕ} (hp : p.Prime) {z : QuadraticAlgebra ℤ (-1) 0}
    (hnd : ¬ p ∣ (z.re ^ 2 + z.im ^ 2).natAbs) : IsModIntegral p (rectToRat z)⁻¹ := by
  have := fact_neg_one_rat
  refine isModIntegral_inv_of_coprime_norm (Rat.isModIntegral_zero p)
    (rectToRat_ne_zero (by by_contra h0; push Not at h0; exact hnd (by simp [h0.1, h0.2])))
    (isModInt_rect p z) ?_
  rw [norm_def, re_rectToRat, im_rectToRat, show ((z.re : ℚ) * z.re + 0 * z.re * z.im -
    (-1 : ℚ) * z.im * z.im) = ((z.re ^ 2 + z.im ^ 2 : ℤ) : ℚ) by push_cast; ring,
    Rat.num_intCast]; exact (hp.coprime_iff_not_dvd.mpr hnd).symm

private lemma unit_inv_eq_inv_zmod {p : ℕ} [Fact p.Prime]
    (u : (QuadraticAlgebra (ZMod p) (-1) 0)ˣ) :
    ((u⁻¹ : (QuadraticAlgebra (ZMod p) (-1) 0)ˣ) : QuadraticAlgebra (ZMod p) (-1) 0) =
      (u : QuadraticAlgebra (ZMod p) (-1) 0)⁻¹ := by
  refine u.isUnit.mul_left_cancel ?_; rw [← Units.val_mul, mul_inv_cancel, Units.val_one]; symm
  simp only [inv_def, Algebra.mul_smul_comm]; rw [← C_mul_eq_smul, C_eq_algebraMap,
    ← algebraMap_norm_eq_mul_star, ← map_mul,
    inv_mul_cancel₀ (isUnit_iff_norm_isUnit.mp u.isUnit).ne_zero, map_one]

private lemma zmodI_rectToRat_inv_eq {p : ℕ} [Fact p.Prime] {z : QuadraticAlgebra ℤ (-1) 0}
    (hnd : ¬ p ∣ (z.re ^ 2 + z.im ^ 2).natAbs) : zmodI p (rectToRat z)⁻¹ =
      (⟨(z.re : ZMod p), (z.im : ZMod p)⟩ : QuadraticAlgebra (ZMod p) (-1) 0)⁻¹ := by
  have := fact_neg_one_rat; have hp : p.Prime := Fact.out
  have hz0 := rectToRat_ne_zero (z := z)
    (by by_contra h0; push Not at h0; exact hnd (by simp [h0.1, h0.2]))
  have h1 : zmodI p (rectToRat z) * zmodI p (rectToRat z)⁻¹ = 1 := by
    rw [← zmodI_mul (isModInt_rect p z) (rectToRat_inv_isModInt hp hnd), mul_inv_cancel₀ hz0]
    ext <;> simp [zmodI, Rat.zmodOf_def]
  let w : QuadraticAlgebra (ZMod p) (-1) 0 := ⟨(z.re : ZMod p), (z.im : ZMod p)⟩
  have hnu : norm w ≠ 0 := fun h0 ↦ hnd (Int.natCast_dvd.mp
    ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
      (by rw [norm_def] at h0; simpa [w, sq, sub_eq_add_neg] using h0)))
  have hiu := isUnit_iff_norm_isUnit.mpr (Ne.isUnit hnu); set u := hiu.unit
  rw [show zmodI p (rectToRat z) = w by ext <;> simp [zmodI, w, Rat.zmodOf_intCast],
    ← hiu.unit_spec] at h1
  change zmodI p (rectToRat z)⁻¹ = w⁻¹; rw [← hiu.unit_spec, ← unit_inv_eq_inv_zmod u]
  exact u.isUnit.mul_left_cancel (by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, h1])

/-- Congruence modulo prime `p` for a sum of reciprocal `d`-th powers in `ℤ[i]`. -/
theorem qModEq_prime_sum_rectToRat_inv_pow {p d : ℕ} [hp : Fact p.Prime]
    (S : Finset (QuadraticAlgebra ℤ (-1) 0))
    (hnd : ∀ z ∈ S, ¬ p ∣ (z.re ^ 2 + z.im ^ 2).natAbs) :
    QModEq p (∑ z ∈ S, (rectToRat z)⁻¹ ^ d) 0 ↔
      ∑ z ∈ S, (⟨(z.re : ZMod p), (z.im : ZMod p)⟩ :
        QuadraticAlgebra (ZMod p) (-1) 0)⁻¹ ^ d = 0 := by
  have hInt : ∀ z ∈ S, IsModIntegral p ((rectToRat z)⁻¹ ^ d) :=
    fun z hz ↦ isModInt_pow (rectToRat_inv_isModInt hp.out (hnd z hz)) d
  rw [qModEq_zero_iff_zmodI (isModIntegral_sum S _ hInt), zmodI_sum S _ hInt,
    Finset.sum_congr rfl fun z hz ↦ by
      rw [zmodI_pow (rectToRat_inv_isModInt hp.out (hnd z hz)) d,
        zmodI_rectToRat_inv_eq (hnd z hz)]]

/-- Sum of `d`-th powers of unit inverses over `[1, p] × [1, p]` modulo `p` vanishes for
`0 < d` and `d + 1 < p`. -/
theorem sum_Icc_qa_inv_pow_eq_zero {p d : ℕ} [hp : Fact p.Prime]
    (hd0 : 0 < d) (hd : d + 1 < p) :
    ∑ nm ∈ (Finset.Icc 1 p ×ˢ Finset.Icc 1 p).filter (fun nm ↦ ¬ p ∣ (nm.1 ^ 2 + nm.2 ^ 2)),
      (⟨(nm.1 : ZMod p), (nm.2 : ZMod p)⟩ : QuadraticAlgebra (ZMod p) (-1) 0)⁻¹ ^ d = 0 := by
  classical
  let R := QuadraticAlgebra (ZMod p) (-1) 0
  let _ : Fintype R := Fintype.ofEquiv (ZMod p × ZMod p) (equivProd (-1 : ZMod p) 0).symm
  let _ : Fintype Rˣ := Fintype.ofFinite Rˣ
  have hTotal : ∑ u : Rˣ, ((u⁻¹ : Rˣ) : R) ^ d = 0 := by
    have hZd := sum_units_pow_zero (F := ZMod p) (d := d) hd0 (by rw [ZMod.card]; omega)
    rw [Fintype.sum_equiv (Equiv.inv Rˣ) (fun u : Rˣ ↦ ((u⁻¹ : Rˣ) : R) ^ d)
      (fun u : Rˣ ↦ (u : R) ^ d) (fun _ ↦ rfl)]
    have hdiscr : discr (-1 : ZMod p) 0 ≠ 0 := by
      rw [discr_def]; simp only [ne_eq, zero_pow two_ne_zero, mul_neg, mul_one, zero_add,
        neg_eq_zero]
      intro h0; have := Nat.le_of_dvd (by decide) (hp.out.dvd_of_dvd_pow
        ((ZMod.natCast_eq_zero_iff (2 ^ 2) p).mp (by exact_mod_cast h0))); omega
    rcases nonempty_algEquiv_prod_or_isField_of_discr_ne_zero_finite hdiscr with ⟨⟨e⟩⟩ | hf
    · apply e.injective; rw [map_zero, map_sum,
        Fintype.sum_equiv (unitsMulEquivProdOfAlgEquivProd e).toEquiv _
          (fun q : (ZMod p)ˣ × (ZMod p)ˣ ↦ ((q.1 : ZMod p) ^ d, (q.2 : ZMod p) ^ d))
          fun u ↦ by rw [map_pow]; ext <;> simp, Fintype.sum_prod_type]
      ext
      · rw [Prod.fst_sum]; simp_rw [Prod.fst_sum, Finset.sum_const, Finset.card_univ]
        simp [nsmul_eq_mul, ← Finset.mul_sum, hZd]
      · rw [Prod.snd_sum]; simp_rw [Prod.snd_sum, hZd, Finset.sum_const_zero]; rfl
    · let _ : Field R := fieldZModOfIsField hf
      have hcard : Fintype.card R = p ^ 2 := by
        simpa [ZMod.card, sq] using Fintype.card_congr (equivProd (-1 : ZMod p) 0)
      exact (Finset.sum_congr (by congr 1; exact Subsingleton.elim _ _) fun _ _ ↦ rfl).trans
        (sum_units_pow_zero (F := R) (d := d) hd0
          (by rw [hcard]; exact lt_of_lt_of_le hd (Nat.le_self_pow two_ne_zero p)))
  have hIsU (nm : ℕ × ℕ) (hnd : ¬ p ∣ (nm.1 ^ 2 + nm.2 ^ 2)) :
      IsUnit (⟨(nm.1 : ZMod p), (nm.2 : ZMod p)⟩ : R) :=
    isUnit_iff_norm_isUnit.mpr (Ne.isUnit fun h0 ↦ hnd ((ZMod.natCast_eq_zero_iff _ p).mp
      (by rw [norm_def] at h0; simpa [sq, sub_eq_add_neg] using h0)))
  have hRep (a : ZMod p) : let n := if a = 0 then p else a.val
      (n : ZMod p) = a ∧ n ∈ Finset.Icc 1 p := by
    intro n; refine ⟨by dsimp [n]; split_ifs with h0; exacts [by simp [h0],
      ZMod.natCast_zmod_val _], Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero fun h0 ↦ by
        dsimp [n] at h0; split_ifs at h0 with ha
        · exact hp.out.ne_zero h0
        · exact ha (by rw [← ZMod.natCast_zmod_val a, h0, Nat.cast_zero]),
        by dsimp [n]; split_ifs; exacts [le_rfl, Nat.le_of_lt (ZMod.val_lt _)]⟩⟩
  refine (Finset.sum_bij (fun nm hnm ↦ (hIsU nm (Finset.mem_filter.mp hnm).2).unit)
    (fun _ _ ↦ Finset.mem_univ _) (fun _ h₁ _ h₂ hEq ↦ ?_) (fun u _ ↦ ?_)
    fun _ _ ↦ by rw [unit_inv_eq_inv_zmod, IsUnit.unit_spec]).trans hTotal
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h₁ h₂
    have hv := congrArg Units.val hEq; simp only [IsUnit.unit_spec] at hv
    exact Prod.ext
      (zmod_val_eq_Icc p h₁.1.1.1 h₁.1.1.2 h₂.1.1.1 h₂.1.1.2 (by simpa using congrArg re hv))
      (zmod_val_eq_Icc p h₁.1.2.1 h₁.1.2.2 h₂.1.2.1 h₂.1.2.2 (by simpa using congrArg im hv))
  · obtain ⟨hx_c, hxI⟩ := hRep (u : R).re; obtain ⟨hy_c, hyI⟩ := hRep (u : R).im
    set x := if (u : R).re = 0 then p else (u : R).re.val
    set y := if (u : R).im = 0 then p else (u : R).im.val
    have hnd : ¬ p ∣ (x ^ 2 + y ^ 2) := fun hdvd ↦ (isUnit_iff_norm_isUnit.mp u.isUnit).ne_zero
      (by rw [norm_def]; simpa [hx_c, hy_c, sq, sub_eq_add_neg] using
        (ZMod.natCast_eq_zero_iff _ p).mpr hdvd)
    exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hxI, hyI⟩, hnd⟩,
      Units.ext (by rw [IsUnit.unit_spec]; ext <;> simp [hx_c, hy_c])⟩

/-- For a prime `p % 4 = 3`, `p ∣ n ^ 2 + m ^ 2` iff `p ∣ n ∧ p ∣ m` (contrapositive form). -/
theorem not_dvd_sq_add_sq {p n m : ℕ} (hp : p.Prime)
    (hp4 : p % 4 = 3) (hnd : ¬ (p ∣ n ∧ p ∣ m)) : ¬ p ∣ (n ^ 2 + m ^ 2) := by
  intro hdvd; have : Fact p.Prime := ⟨hp⟩
  have hf := isField_zmod_neg_one_zero_of_mod_four_eq_three (p := p) hp4
  let _ : Field (QuadraticAlgebra (ZMod p) (-1) 0) := fieldZModOfIsField hf
  let _ : Fact (∀ r : ZMod p, r ^ 2 ≠ (-1 : ZMod p) + 0 * r) := ⟨isField_iff_forall_sq_ne.mp hf⟩
  have hz := norm_eq_zero_iff_eq_zero.mp (by
    rw [norm_def]; simpa [sq, sub_eq_add_neg] using (ZMod.natCast_eq_zero_iff _ p).mpr hdvd :
    norm (⟨(n : ZMod p), (m : ZMod p)⟩ : QuadraticAlgebra (ZMod p) (-1) 0) = 0)
  exact hnd ⟨(ZMod.natCast_eq_zero_iff n p).mp (congrArg re hz),
    (ZMod.natCast_eq_zero_iff m p).mp (congrArg im hz)⟩

/-- Canonical map from `QuadraticAlgebra ℤ_[p] (-1) 0` to `QuadraticAlgebra ℚ_[p] (-1) 0`. -/
@[expose] noncomputable def padicCoeHom (p : ℕ) [Fact p.Prime] :
    QuadraticAlgebra ℤ_[p] (-1) 0 →+* QuadraticAlgebra ℚ_[p] (-1) 0 :=
  mapRingHom (algebraMap ℤ_[p] ℚ_[p]) (-1) 0

/-- Coordinatewise application of `padicCoeHom`. -/
@[simp] theorem padicCoeHom_apply (p : ℕ) [Fact p.Prime] (w : QuadraticAlgebra ℤ_[p] (-1) 0) :
    padicCoeHom p w = ⟨(w.re : ℚ_[p]), (w.im : ℚ_[p])⟩ := rfl

/-- Canonical map from `QuadraticAlgebra ℚ (-1) 0` to `QuadraticAlgebra ℚ_[p] (-1) 0`. -/
@[expose] noncomputable def toPadicI (p : ℕ) [Fact p.Prime] :
    QuadraticAlgebra ℚ (-1) 0 →+* QuadraticAlgebra ℚ_[p] (-1) 0 := toPadic p (-1) 0

/-- Coordinatewise application of `toPadicI`. -/
@[simp] theorem toPadicI_apply (p : ℕ) [Fact p.Prime] (z : QuadraticAlgebra ℚ (-1) 0) :
    toPadicI p z = ⟨(z.re : ℚ_[p]), (z.im : ℚ_[p])⟩ := rfl

/-- Canonical map from `QuadraticAlgebra ℤ (-1) 0` to `QuadraticAlgebra ℤ_[p] (-1) 0`. -/
@[expose] noncomputable def rectToPadicInt (p : ℕ) [Fact p.Prime] :
    QuadraticAlgebra ℤ (-1) 0 →+* QuadraticAlgebra ℤ_[p] (-1) 0 :=
  mapRingHom (algebraMap ℤ ℤ_[p]) (-1) 0

/-- Coordinatewise application of `rectToPadicInt`. -/
@[simp] theorem rectToPadicInt_apply (p : ℕ) [Fact p.Prime] (z : QuadraticAlgebra ℤ (-1) 0) :
    rectToPadicInt p z = ⟨(z.re : ℤ_[p]), (z.im : ℤ_[p])⟩ := rfl

/-- Compatibility between `padicCoeHom ∘ rectToPadicInt` and `toPadicI ∘ rectToRat`. -/
theorem padicCoeHom_rect (p : ℕ) [Fact p.Prime] (z : QuadraticAlgebra ℤ (-1) 0) :
    padicCoeHom p (rectToPadicInt p z) = toPadicI p (rectToRat z) := by ext <;> rfl

/-- If `¬ p ∣ (x ^ 2 + y ^ 2)`, then `rectToPadicInt p ⟨x, y⟩` is a unit. -/
theorem isUnit_padicInt_nat {p x y : ℕ} [Fact p.Prime]
    (hnd : ¬ p ∣ (x ^ 2 + y ^ 2)) : IsUnit (rectToPadicInt p ⟨(x : ℤ), (y : ℤ)⟩) := by
  refine isUnit_iff_norm_isUnit.mpr ?_; rw [norm_def]
  convert PadicInt.isUnit_intCast_iff.mpr (show ¬ (p : ℤ) ∣ ((x : ℤ) ^ 2 + (y : ℤ) ^ 2) by
    simpa only [← Nat.cast_pow, ← Nat.cast_add, Int.natCast_dvd_natCast] using hnd) using 1
  change (x : ℤ_[p]) * (x : ℤ_[p]) + 0 * (x : ℤ_[p]) * (y : ℤ_[p]) -
    -1 * (y : ℤ_[p]) * (y : ℤ_[p]) = _; push_cast; ring

/-- Compatibility between `Ring.inverse` in `QuadraticAlgebra ℤ_[p] (-1) 0` and `(rectToRat z)⁻¹`.
-/
theorem padicCoeHom_inv_rect {p : ℕ} [Fact p.Prime] {z : QuadraticAlgebra ℤ (-1) 0}
    (hu : IsUnit (rectToPadicInt p z)) :
    padicCoeHom p (Ring.inverse (rectToPadicInt p z)) = toPadicI p (rectToRat z)⁻¹ := by
  have := fact_neg_one_rat
  have h1 : padicCoeHom p (Ring.inverse (rectToPadicInt p z)) * toPadicI p (rectToRat z) = 1 := by
    rw [← padicCoeHom_rect, ← map_mul, Ring.inverse_mul_cancel _ hu, map_one]
  have hz0 : rectToRat z ≠ 0 :=
    fun h0 ↦ by rw [h0, map_zero, mul_zero] at h1; exact zero_ne_one h1
  rw [← mul_one (padicCoeHom p _), ← map_one (toPadicI p), ← mul_inv_cancel₀ hz0, map_mul,
    ← mul_assoc, h1, one_mul]

/-- An element of `QuadraticAlgebra ℚ (-1) 0` lifting to `QuadraticAlgebra ℤ_[p] (-1) 0` is
`p`-integral. -/
theorem isModInt_of_toPadicI_eq {p : ℕ} [Fact p.Prime]
    {z : QuadraticAlgebra ℚ (-1) 0} {w : QuadraticAlgebra ℤ_[p] (-1) 0}
    (h : toPadicI p z = padicCoeHom p w) : IsModIntegral p z :=
  (mem_range_mapRingHom_padicInt_iff (p := p) (a := -1) (b := 0) z).mp ⟨w, h.symm⟩

/-- Congruence `QModEq (p ^ r) x y` is equivalent to `(p : QuadraticAlgebra ℤ_[p] (-1) 0) ^ r`
dividing the difference of `p`-adic integer lifts. -/
theorem qModEq_ppow_iff_dvd_padicI {p r : ℕ} [Fact p.Prime]
    {x y : QuadraticAlgebra ℚ (-1) 0} {xL yL : QuadraticAlgebra ℤ_[p] (-1) 0}
    (hx : toPadicI p x = padicCoeHom p xL) (hy : toPadicI p y = padicCoeHom p yL) :
    QModEq (p ^ r) x y ↔ (p : QuadraticAlgebra ℤ_[p] (-1) 0) ^ r ∣ xL - yL := by
  have hxI := isModInt_of_toPadicI_eq hx; have hyI := isModInt_of_toPadicI_eq hy
  have hinj := mapRingHom_injective (algebraMap ℤ_[p] ℚ_[p]) (-1) 0 Subtype.coe_injective
  rw [← hinj ((mapRingHom_padicLift (p := p) x hxI).trans hx),
    ← hinj ((mapRingHom_padicLift (p := p) y hyI).trans hy)]
  exact qModEq_prime_pow_iff_dvd_padicLift (a := -1) (b := 0) (r := r) hxI hyI

end Helpers

/-! ### 1. Kalinin's Gaussian Wolstenholme Theorem -/

section Kalinin

/-- Admissible Gaussian square $\mathcal{U}_p = \{n + mi : 1 \le n, m \le p - 1,\
p \nmid (n^2 + m^2)\}$ in `QuadraticAlgebra ℤ (-1) 0`.
-/
@[expose] def admissibleSquare (p : ℕ) : Finset (QuadraticAlgebra ℤ (-1) 0) :=
  ((Finset.Icc 1 (p - 1) ×ˢ Finset.Icc 1 (p - 1)).filter
    (fun nm ↦ ¬ p ∣ (nm.1 ^ 2 + nm.2 ^ 2))).image (fun nm ↦ ⟨(nm.1 : ℤ), (nm.2 : ℤ)⟩)

/-- Definitional unfolding of `admissibleSquare`. -/
theorem admissibleSquare_def (p : ℕ) : admissibleSquare p =
    ((Finset.Icc 1 (p - 1) ×ˢ Finset.Icc 1 (p - 1)).filter
      (fun nm ↦ ¬ p ∣ (nm.1 ^ 2 + nm.2 ^ 2))).image
      (fun nm ↦ ⟨(nm.1 : ℤ), (nm.2 : ℤ)⟩) := rfl

/-- Membership characterization for `admissibleSquare p`. -/
theorem mem_admissibleSquare_iff {p : ℕ} {z : QuadraticAlgebra ℤ (-1) 0} :
    z ∈ admissibleSquare p ↔ ∃ n ∈ Finset.Icc 1 (p - 1), ∃ m ∈ Finset.Icc 1 (p - 1),
      ¬ p ∣ (n ^ 2 + m ^ 2) ∧ z = ⟨(n : ℤ), (m : ℤ)⟩ := by
  rw [admissibleSquare_def, Finset.mem_image]; refine ⟨?_, ?_⟩
  · rintro ⟨⟨n, m⟩, hnm, hEq⟩; simp only [Finset.mem_filter, Finset.mem_product] at hnm
    exact ⟨n, hnm.1.1, m, hnm.1.2, hnm.2, hEq.symm⟩
  · rintro ⟨n, hn, m, hm, hnd, rfl⟩
    exact ⟨(n, m), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hn, hm⟩, hnd⟩, rfl⟩

/-- When `p % 4 = 3` and `p.Prime`, `admissibleSquare p` is the full $(p - 1) \times (p - 1)$
square. -/
theorem admissibleSquare_eq_full_of_mod_four_eq_three {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) :
    admissibleSquare p =
      (Finset.Icc 1 (p - 1) ×ˢ Finset.Icc 1 (p - 1)).image
        (fun nm ↦ ⟨(nm.1 : ℤ), (nm.2 : ℤ)⟩) := by
  rw [admissibleSquare_def]; congr 1; ext ⟨n, m⟩
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, and_iff_left_iff_imp]
  exact fun h ↦ not_dvd_sq_add_sq hp hp4 fun ⟨hdn, _⟩ ↦ by
    have := Nat.le_of_dvd (by omega) hdn; omega

/-- Kalinin's reciprocal power sum $S_p^{(j)} = \sum_{\alpha \in \mathcal{U}_p} \alpha^{-j}$
in `QuadraticAlgebra ℚ (-1) 0`. -/
@[expose] def kalininPowerSum (p j : ℕ) : QuadraticAlgebra ℚ (-1) 0 :=
  ∑ α ∈ admissibleSquare p, (rectToRat α)⁻¹ ^ j

/-- Definitional unfolding of `kalininPowerSum`. -/
theorem kalininPowerSum_def (p j : ℕ) :
    kalininPowerSum p j = ∑ α ∈ admissibleSquare p, (rectToRat α)⁻¹ ^ j := rfl

/-- For every prime `p` and `j : ℕ`, `kalininPowerSum p j` is $p$-integral. -/
theorem kalininPowerSum_isModIntegral {p : ℕ} (hp : p.Prime) (j : ℕ) :
    IsModIntegral p (kalininPowerSum p j) := by
  rw [kalininPowerSum_def]; refine isModIntegral_sum _ _ fun α hα ↦ ?_
  obtain ⟨_, _, _, _, hnd, rfl⟩ := mem_admissibleSquare_iff.mp hα
  exact isModInt_pow (rectToRat_inv_isModInt hp (not_dvd_abs_sq hnd)) j

private lemma kalininPowerSum_four_modEq_zero {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) :
    QModEq p (kalininPowerSum p 4) 0 := by
  have : Fact p.Prime := ⟨hp⟩; let R := QuadraticAlgebra (ZMod p) (-1) 0
  have hZ4 := sum_units_pow_zero (F := ZMod p) (d := 4) (by decide) (by rw [ZMod.card]; omega)
  have hnd : ∀ α ∈ admissibleSquare p, ¬ p ∣ (α.re ^ 2 + α.im ^ 2).natAbs := fun α hα ↦ by
    obtain ⟨_, _, _, _, h, rfl⟩ := mem_admissibleSquare_iff.mp hα; exact not_dvd_abs_sq h
  rw [kalininPowerSum_def, qModEq_prime_sum_rectToRat_inv_pow _ hnd, admissibleSquare_def,
    Finset.sum_image (injOn_mk_int _)]
  have hS := sum_Icc_qa_inv_pow_eq_zero (p := p) (d := 4) (by decide) (by omega)
  let F := (Finset.Icc 1 p ×ˢ Finset.Icc 1 p).filter (fun nm ↦ ¬ p ∣ (nm.1 ^ 2 + nm.2 ^ 2))
  let S₀ := (Finset.Icc 1 (p - 1) ×ˢ Finset.Icc 1 (p - 1)).filter
    (fun nm ↦ ¬ p ∣ (nm.1 ^ 2 + nm.2 ^ 2))
  have hF_split : F = S₀ ∪ (Finset.Icc 1 (p - 1)).image (fun x ↦ (x, p)) ∪
      (Finset.Icc 1 (p - 1)).image (fun y ↦ (p, y)) := by
    ext ⟨x, y⟩
    simp only [F, S₀, Finset.mem_union, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
      Finset.mem_image]
    constructor
    · rintro ⟨⟨⟨hx1, hxp⟩, ⟨hy1, hyp⟩⟩, hnd⟩
      rcases lt_or_eq_of_le hxp with hxlt | rfl <;> rcases lt_or_eq_of_le hyp with hylt | rfl
      · exact Or.inl (Or.inl ⟨⟨⟨hx1, by omega⟩, ⟨hy1, by omega⟩⟩, hnd⟩)
      · exact Or.inl (Or.inr ⟨x, ⟨hx1, by omega⟩, rfl⟩)
      · exact Or.inr ⟨y, ⟨hy1, by omega⟩, rfl⟩
      · exact absurd (dvd_add (dvd_pow_self _ two_ne_zero) (dvd_pow_self _ two_ne_zero)) hnd
    · rintro ((⟨⟨⟨hx1, hxp⟩, ⟨hy1, hyp⟩⟩, hnd⟩ | ⟨x, ⟨hx1, hxp⟩, hEq⟩) | ⟨y, ⟨hy1, hyp⟩, hEq⟩)
      · exact ⟨⟨⟨hx1, by omega⟩, ⟨hy1, by omega⟩⟩, hnd⟩
      · cases hEq; exact ⟨⟨⟨hx1, by omega⟩, ⟨hp.pos, le_rfl⟩⟩, fun hd ↦ not_dvd_Icc
          (Finset.mem_Icc.mpr ⟨hx1, hxp⟩)
          (hp.dvd_of_dvd_pow ((Nat.dvd_add_left (by simp)).mp hd))⟩
      · cases hEq; exact ⟨⟨⟨hp.pos, le_rfl⟩, ⟨hy1, by omega⟩⟩, fun hd ↦ not_dvd_Icc
          (Finset.mem_Icc.mpr ⟨hy1, hyp⟩)
          (hp.dvd_of_dvd_pow ((Nat.dvd_add_right (by simp)).mp hd))⟩
  have hD1 : Disjoint S₀ ((Finset.Icc 1 (p - 1)).image (fun x ↦ (x, p))) :=
    Finset.disjoint_left.mpr fun ⟨x, y⟩ h1 h2 ↦ by
      simp only [S₀, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc] at h1
      simp only [Finset.mem_image, Finset.mem_Icc, Prod.mk.injEq] at h2
      rcases h2 with ⟨_, _, _, rfl⟩; omega
  have hD2 : Disjoint (S₀ ∪ (Finset.Icc 1 (p - 1)).image (fun x ↦ (x, p)))
      ((Finset.Icc 1 (p - 1)).image (fun y ↦ (p, y))) :=
    Finset.disjoint_left.mpr fun ⟨x, y⟩ h1 h2 ↦ by
      simp only [Finset.mem_union, S₀, Finset.mem_filter, Finset.mem_product, Finset.mem_Icc,
        Finset.mem_image, Prod.mk.injEq] at h1 h2
      rcases h2 with ⟨y', hy', rfl, rfl⟩
      rcases h1 with ⟨⟨⟨_, _⟩, _⟩, _⟩ | ⟨x', hx', rfl, _⟩ <;> omega
  have hStrip (f : ℕ → R) (hf : ∀ x ∈ Finset.Icc 1 (p - 1),
      f x = algebraMap (ZMod p) R ((x : ZMod p)⁻¹ ^ 4)) :
      ∑ x ∈ Finset.Icc 1 (p - 1), f x = 0 := by
    rw [Finset.sum_congr rfl hf, ← map_sum]
    have hBij : ∑ x ∈ Finset.Icc 1 (p - 1), (x : ZMod p)⁻¹ ^ 4 =
        ∑ u : (ZMod p)ˣ, (u : ZMod p) ^ 4 :=
      Finset.sum_bij (fun x hx ↦ (Ne.isUnit (fun h0 ↦ not_dvd_Icc hx
          ((ZMod.natCast_eq_zero_iff x p).mp h0))).unit⁻¹) (fun _ _ ↦ Finset.mem_univ _)
        (fun x hx y hy hEq ↦ by
          have hv := congrArg (fun u : (ZMod p)ˣ ↦ (u⁻¹ : (ZMod p)ˣ).val.val) hEq
          simp only [inv_inv, IsUnit.unit_spec] at hv
          simp only [Finset.mem_Icc] at hx hy
          have hve : ((x : ZMod p) : ZMod p) = (y : ZMod p) := by
            rw [← ZMod.natCast_zmod_val (x : ZMod p), ← ZMod.natCast_zmod_val (y : ZMod p), hv]
          exact zmod_val_eq_Icc p hx.1 (by omega) hy.1 (by omega) hve)
        (fun u _ ↦ ⟨(u⁻¹ : (ZMod p)ˣ).val.val, Finset.mem_Icc.mpr
          ⟨Nat.pos_of_ne_zero fun h0 ↦ (u⁻¹ : (ZMod p)ˣ).ne_zero
            (by rw [← ZMod.natCast_zmod_val (u⁻¹ : (ZMod p)ˣ).val, h0, Nat.cast_zero]),
           Nat.le_pred_of_lt (ZMod.val_lt _)⟩, by
          rw [inv_eq_iff_eq_inv, Units.ext_iff, IsUnit.unit_spec, ZMod.natCast_zmod_val]⟩)
        fun x _ ↦ by simp [inv_pow]
    rw [hBij, hZ4, map_zero]
  change ∑ nm ∈ F, _ = 0 at hS
  rw [hF_split, Finset.sum_union hD2, Finset.sum_union hD1,
    Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).1),
    Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)] at hS
  have hX0 := hStrip (fun x ↦ (⟨(x : ZMod p), (p : ZMod p)⟩ : R)⁻¹ ^ 4) fun x hx ↦ by
    rw [ZMod.natCast_self, map_pow]; congr 1
    have hxu : IsUnit (x : ZMod p) :=
      Ne.isUnit fun h0 ↦ not_dvd_Icc hx ((ZMod.natCast_eq_zero_iff x p).mp h0)
    rw [inv_def, norm_def]; ext <;> dsimp only [R] <;> simp
    field_simp [hxu.ne_zero]
  have hY0 := hStrip (fun y ↦ (⟨(p : ZMod p), (y : ZMod p)⟩ : R)⁻¹ ^ 4) fun y hy ↦ by
    rw [ZMod.natCast_self]
    have hω4 : (ω : R) ^ 4 = 1 := by
      have hω2 : (ω : R) ^ 2 = -1 := by ext <;> simp [sq]
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hω2]; norm_num
    have hyu : IsUnit (y : ZMod p) :=
      Ne.isUnit fun h0 ↦ not_dvd_Icc hy ((ZMod.natCast_eq_zero_iff y p).mp h0)
    have hinv : (⟨0, (y : ZMod p)⟩ : R)⁻¹ = -ω * algebraMap (ZMod p) R (y : ZMod p)⁻¹ := by
      rw [inv_def, norm_def]; ext <;> dsimp only [R] <;> simp
      field_simp [hyu.ne_zero]
    rw [hinv, mul_pow, show (-ω : R) ^ 4 = 1 by linear_combination hω4, one_mul, ← map_pow]
  rw [hX0, hY0, add_zero, add_zero] at hS
  simpa only [S₀, Int.cast_natCast] using hS

private def qTurn (p : ℕ) (z : QuadraticAlgebra ℤ (-1) 0) : QuadraticAlgebra ℤ (-1) 0 :=
  ⟨(p : ℤ) - z.im, z.re⟩

private lemma qTurn_mem_admissibleSquare {p : ℕ} {z : QuadraticAlgebra ℤ (-1) 0}
    (hz : z ∈ admissibleSquare p) : qTurn p z ∈ admissibleSquare p := by
  obtain ⟨n, hn, m, hm, hnd, rfl⟩ := mem_admissibleSquare_iff.mp hz
  simp only [Finset.mem_Icc] at hn hm; have hpm : m ≤ p := by omega
  refine mem_admissibleSquare_iff.mpr ⟨p - m, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, n,
    Finset.mem_Icc.mpr ⟨hn.1, hn.2⟩, fun hdvd ↦ hnd ?_, by ext <;> simp [qTurn, Nat.cast_sub hpm]⟩
  exact ((Nat.modEq_iff_dvd.mpr ⟨2 * (m : ℤ) - p, by push_cast [Nat.cast_sub hpm]; ring⟩ :
    ((p - m) ^ 2 + n ^ 2 : ℕ) ≡ n ^ 2 + m ^ 2 [MOD p]).dvd_iff (dvd_refl p)).mp hdvd

private lemma qTurn_pow_four {p : ℕ} (z : QuadraticAlgebra ℤ (-1) 0) :
    qTurn p (qTurn p (qTurn p (qTurn p z))) = z := by ext <;> simp [qTurn]

private lemma sum_admissibleSquare_qTurn {p : ℕ} (f : QuadraticAlgebra ℤ (-1) 0 →
    QuadraticAlgebra ℚ (-1) 0) :
    ∑ z ∈ admissibleSquare p, f (qTurn p z) = ∑ z ∈ admissibleSquare p, f z :=
  Finset.sum_bij (fun z _ ↦ qTurn p z) (fun _ hz ↦ qTurn_mem_admissibleSquare hz)
    (fun _ _ _ _ h ↦ by simpa [qTurn_pow_four] using congrArg (fun w ↦
      qTurn p (qTurn p (qTurn p w))) h) (fun w hw ↦ ⟨qTurn p (qTurn p (qTurn p w)),
      qTurn_mem_admissibleSquare (qTurn_mem_admissibleSquare (qTurn_mem_admissibleSquare hw)),
      qTurn_pow_four w⟩) fun _ _ ↦ rfl

private lemma four_orbit_inv_identities {p : ℕ} (hp : p.Prime) {z : QuadraticAlgebra ℤ (-1) 0}
    (hz : z ∈ admissibleSquare p) :
    let ζ := rectToRat z; let pQ : QuadraticAlgebra ℚ (-1) 0 := (p : QuadraticAlgebra ℚ (-1) 0)
    let z₁ := rectToRat (qTurn p z); let z₂ := rectToRat (qTurn p (qTurn p z))
    let z₃ := rectToRat (qTurn p (qTurn p (qTurn p z)))
    (∃ r₁ : QuadraticAlgebra ℚ (-1) 0, IsModIntegral p r₁ ∧
      ζ⁻¹ + z₁⁻¹ + z₂⁻¹ + z₃⁻¹ = (1 - ω) * pQ ^ 3 * ζ⁻¹ ^ 4 + pQ ^ 4 * r₁) ∧
    (∃ r₂ : QuadraticAlgebra ℚ (-1) 0, IsModIntegral p r₂ ∧
      ζ⁻¹ ^ 2 + z₁⁻¹ ^ 2 + z₂⁻¹ ^ 2 + z₃⁻¹ ^ 2 = 6 * ω * pQ ^ 2 * ζ⁻¹ ^ 4 + pQ ^ 3 * r₂) ∧
    (∃ r₃ : QuadraticAlgebra ℚ (-1) 0, IsModIntegral p r₃ ∧
      ζ⁻¹ ^ 3 + z₁⁻¹ ^ 3 + z₂⁻¹ ^ 3 + z₃⁻¹ ^ 3 = (-6 - 6 * ω) * pQ * ζ⁻¹ ^ 4 + pQ ^ 2 * r₃) := by
  have := fact_neg_one_rat; intro ζ pQ z₁ z₂ z₃
  have h1m := qTurn_mem_admissibleSquare hz
  have h2m := qTurn_mem_admissibleSquare h1m; have h3m := qTurn_mem_admissibleSquare h2m
  have hne (w : QuadraticAlgebra ℤ (-1) 0) (hw : w ∈ admissibleSquare p) : rectToRat w ≠ 0 := by
    obtain ⟨n, hn, _, _, _, rfl⟩ := mem_admissibleSquare_iff.mp hw
    have hn1 := (Finset.mem_Icc.mp hn).1; exact rectToRat_ne_zero (Or.inl (by simp; omega))
  have hz0 := hne z hz
  have hf1 : z₁ = ω * (ζ - ω * pQ) := by ext <;> simp [z₁, ζ, pQ, qTurn]
  have hf2 : z₂ = -(ζ - (1 + ω) * pQ) := by ext <;> simp [z₂, ζ, pQ, qTurn]
  have hf3 : z₃ = -ω * (ζ - pQ) := by ext <;> simp [z₃, ζ, pQ, qTurn]
  have hz1 : ζ - ω * pQ ≠ 0 := fun h0 ↦ hne _ h1m (by change z₁ = 0; rw [hf1, h0, mul_zero])
  have hz2 : ζ - (1 + ω) * pQ ≠ 0 := fun h0 ↦ hne _ h2m (by change z₂ = 0; rw [hf2, h0, neg_zero])
  have hz3 : ζ - pQ ≠ 0 := fun h0 ↦ hne _ h3m (by change z₃ = 0; rw [hf3, h0, mul_zero])
  have hiInv (w : QuadraticAlgebra ℤ (-1) 0) (hw : w ∈ admissibleSquare p) :
      IsModIntegral p (rectToRat w)⁻¹ := by
    obtain ⟨_, _, _, _, hnd, rfl⟩ := mem_admissibleSquare_iff.mp hw
    exact rectToRat_inv_isModInt hp (not_dvd_abs_sq hnd)
  have hz1inv : z₁⁻¹ = -ω * (ζ - ω * pQ)⁻¹ := by
    apply inv_eq_of_mul_eq_one_left; rw [hf1]
    linear_combination -((ζ - ω * pQ)⁻¹ * (ζ - ω * pQ)) * omega_sq_rat + mul_inv_cancel₀ hz1
  have hz2inv : z₂⁻¹ = -(ζ - (1 + ω) * pQ)⁻¹ := by rw [hf2, inv_neg]
  have hz3inv : z₃⁻¹ = ω * (ζ - pQ)⁻¹ := by
    apply inv_eq_of_mul_eq_one_left; rw [hf3]
    linear_combination -((ζ - pQ)⁻¹ * (ζ - pQ)) * omega_sq_rat + mul_inv_cancel₀ hz3
  let ζL : modIntSubring p := ⟨ζ, isModInt_rect p z⟩
  let pL : modIntSubring p := ⟨pQ, isModIntegral_natCast p p⟩
  let ωL : modIntSubring p := ⟨ω, isModIntegral_omega p⟩
  let z0L : modIntSubring p := ⟨ζ⁻¹, hiInv z hz⟩
  let z1L : modIntSubring p := ⟨(ζ - ω * pQ)⁻¹, by
    rw [show (ζ - ω * pQ)⁻¹ = ω * z₁⁻¹ by
      rw [hz1inv]; linear_combination ((ζ - ω * pQ)⁻¹) * omega_sq_rat]
    exact Subring.mul_mem _ (isModIntegral_omega p) (hiInv _ h1m)⟩
  let z2L : modIntSubring p := ⟨(ζ - (1 + ω) * pQ)⁻¹, by
    rw [show (ζ - (1 + ω) * pQ)⁻¹ = -z₂⁻¹ by rw [hz2inv, neg_neg]]
    exact Subring.neg_mem _ (hiInv _ h2m)⟩
  let z3L : modIntSubring p := ⟨(ζ - pQ)⁻¹, by
    rw [show (ζ - pQ)⁻¹ = -ω * z₃⁻¹ by
      rw [hz3inv]; linear_combination ((ζ - pQ)⁻¹) * omega_sq_rat]
    exact Subring.mul_mem _ (Subring.neg_mem _ (isModIntegral_omega p)) (hiInv _ h3m)⟩
  have hω3 : (ω : QuadraticAlgebra ℚ (-1) 0) ^ 3 = -ω := by rw [pow_succ, omega_sq_rat]; ring
  have hω4 : (ω : QuadraticAlgebra ℚ (-1) 0) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, omega_sq_rat]; norm_num
  have hω5 : (ω : QuadraticAlgebra ℚ (-1) 0) ^ 5 = ω := by rw [pow_succ, hω4, one_mul]
  have hω6 : (ω : QuadraticAlgebra ℚ (-1) 0) ^ 6 = -1 := by rw [pow_succ, hω5, ← sq, omega_sq_rat]
  have hω7 : (ω : QuadraticAlgebra ℚ (-1) 0) ^ 7 = -ω := by rw [pow_succ, hω6]; ring
  have ht1 {w : QuadraticAlgebra ℚ (-1) 0} (hzw : ζ - w ≠ 0) : (ζ - w)⁻¹ = ζ⁻¹ + w * ζ⁻¹ ^ 2 +
      w ^ 2 * ζ⁻¹ ^ 3 + w ^ 3 * ζ⁻¹ ^ 4 + w ^ 4 * (ζ⁻¹ ^ 4 * (ζ - w)⁻¹) := by
    field_simp [hz0, hzw]; rw [eq_div_iff (pow_ne_zero 4 hz0)]; ring
  have ht2 {w : QuadraticAlgebra ℚ (-1) 0} (hzw : ζ - w ≠ 0) : (ζ - w)⁻¹ ^ 2 = ζ⁻¹ ^ 2 +
      2 * w * ζ⁻¹ ^ 3 + 3 * w ^ 2 * ζ⁻¹ ^ 4 + w ^ 3 * (4 * ζ - 3 * w) *
      (ζ⁻¹ ^ 4 * (ζ - w)⁻¹ ^ 2) := by
    field_simp [hz0, hzw]; rw [eq_div_iff (pow_ne_zero 4 hz0)]; ring
  have ht3 {w : QuadraticAlgebra ℚ (-1) 0} (hzw : ζ - w ≠ 0) : (ζ - w)⁻¹ ^ 3 = ζ⁻¹ ^ 3 +
      3 * w * ζ⁻¹ ^ 4 + w ^ 2 * (6 * ζ ^ 2 - 8 * ζ * w + 3 * w ^ 2) * (ζ⁻¹ ^ 4 * (ζ - w)⁻¹ ^ 3) :=
    by field_simp [hz0, hzw]; rw [eq_div_iff (pow_ne_zero 4 hz0)]; ring
  let r₁L : modIntSubring p := -ωL * (z0L ^ 4 * z1L) + 4 * (z0L ^ 4 * z2L) + ωL * (z0L ^ 4 * z3L)
  let r₂L : modIntSubring p := ωL * ((4 * ζL - 3 * ωL * pL) * (z0L ^ 4 * z1L ^ 2)) +
    (-2 + 2 * ωL) * ((4 * ζL - 3 * (1 + ωL) * pL) * (z0L ^ 4 * z2L ^ 2)) -
    (4 * ζL - 3 * pL) * (z0L ^ 4 * z3L ^ 2)
  let r₃L : modIntSubring p := -ωL * ((6 * ζL ^ 2 - 8 * ζL * (ωL * pL) + 3 * (ωL * pL) ^ 2) *
      (z0L ^ 4 * z1L ^ 3)) - 2 * ωL * ((6 * ζL ^ 2 - 8 * ζL * ((1 + ωL) * pL) +
      3 * ((1 + ωL) * pL) ^ 2) * (z0L ^ 4 * z2L ^ 3)) -
    ωL * ((6 * ζL ^ 2 - 8 * ζL * pL + 3 * pL ^ 2) * (z0L ^ 4 * z3L ^ 3))
  refine ⟨⟨r₁L, r₁L.2, ?_⟩, ⟨r₂L, r₂L.2, ?_⟩, ⟨r₃L, r₃L.2, ?_⟩⟩
  · conv_lhs => rw [hz1inv, hz2inv, hz3inv, ht1 hz1, ht1 hz2, ht1 hz3]
    dsimp only [r₁L, ζL, pL, ωL, z0L, z1L, z2L, z3L]; push_cast
    simp only [coe_modIntSubring_ofNat]; ring_nf; simp only [hω5, hω4, hω3, omega_sq_rat]; ring
  · conv_lhs =>
      rw [hz1inv, hz2inv, hz3inv, mul_pow, neg_sq, neg_sq, mul_pow, ht2 hz1, ht2 hz2, ht2 hz3]
    dsimp only [r₂L, ζL, pL, ωL, z0L, z1L, z2L, z3L]; push_cast
    simp only [coe_modIntSubring_ofNat]; ring_nf
    simp only [hω6, hω5, hω4, hω3, omega_sq_rat]; ring
  · conv_lhs => rw [hz1inv, hz2inv, hz3inv, mul_pow, show (-(ζ - (1 + ω) * pQ)⁻¹) ^ 3 =
      -((ζ - (1 + ω) * pQ)⁻¹ ^ 3) by ring, mul_pow, ht3 hz1, ht3 hz2, ht3 hz3]
    dsimp only [r₃L, ζL, pL, ωL, z0L, z1L, z2L, z3L]; push_cast
    simp only [coe_modIntSubring_ofNat]; ring_nf
    simp only [hω7, hω6, hω5, hω4, hω3, omega_sq_rat]; ring

private lemma kalinin_step {p j k : ℕ} (hp2 : (2 : ℕ).Coprime p) (hk : 1 ≤ k)
    (hS4 : QModEq p (kalininPowerSum p 4) 0) (c : QuadraticAlgebra ℚ (-1) 0)
    (hc : IsModIntegral p c)
    (hId : ∀ z ∈ admissibleSquare p, ∃ r : QuadraticAlgebra ℚ (-1) 0, IsModIntegral p r ∧
      (rectToRat z)⁻¹ ^ j + (rectToRat (qTurn p z))⁻¹ ^ j +
        (rectToRat (qTurn p (qTurn p z)))⁻¹ ^ j +
        (rectToRat (qTurn p (qTurn p (qTurn p z))))⁻¹ ^ j =
      c * (p : QuadraticAlgebra ℚ (-1) 0) ^ (k - 1) * (rectToRat z)⁻¹ ^ 4 +
        (p : QuadraticAlgebra ℚ (-1) 0) ^ k * r) :
    QModEq (p ^ k) (kalininPowerSum p j) 0 := by
  refine qModEq_cancel_four hp2 ?_; choose r hr_int hr_eq using hId
  have h1 := sum_admissibleSquare_qTurn (p := p) fun w ↦ (rectToRat w)⁻¹ ^ j
  have h2 := (sum_admissibleSquare_qTurn (p := p) fun w ↦ (rectToRat (qTurn p w))⁻¹ ^ j).trans h1
  have h3 := (sum_admissibleSquare_qTurn (p := p) fun w ↦
    (rectToRat (qTurn p (qTurn p w)))⁻¹ ^ j).trans h2
  rw [show 4 * kalininPowerSum p j = c * ((p : QuadraticAlgebra ℚ (-1) 0) ^ (k - 1) *
      kalininPowerSum p 4) + (p : QuadraticAlgebra ℚ (-1) 0) ^ k *
      ∑ z ∈ (admissibleSquare p).attach, r z.1 z.2 by
    have h4 : 4 * kalininPowerSum p j = ∑ z ∈ (admissibleSquare p).attach,
        ((rectToRat z.1)⁻¹ ^ j + (rectToRat (qTurn p z.1))⁻¹ ^ j +
          (rectToRat (qTurn p (qTurn p z.1)))⁻¹ ^ j +
          (rectToRat (qTurn p (qTurn p (qTurn p z.1))))⁻¹ ^ j) := by
      rw [Finset.sum_attach (admissibleSquare p) (fun z ↦ (rectToRat z)⁻¹ ^ j +
        (rectToRat (qTurn p z))⁻¹ ^ j + (rectToRat (qTurn p (qTurn p z)))⁻¹ ^ j +
        (rectToRat (qTurn p (qTurn p (qTurn p z))))⁻¹ ^ j)]
      simp only [Finset.sum_add_distrib, ← kalininPowerSum_def, h1, h2, h3]; ring
    rw [h4, Finset.sum_congr rfl fun z _ ↦ hr_eq z.1 z.2, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum,
      Finset.sum_attach (admissibleSquare p) (fun w ↦ (rectToRat w)⁻¹ ^ 4),
      ← kalininPowerSum_def]; ring]
  have hScaled : QModEq (p ^ k) ((p : QuadraticAlgebra ℚ (-1) 0) ^ (k - 1) * kalininPowerSum p 4)
      ((p : QuadraticAlgebra ℚ (-1) 0) ^ (k - 1) * 0) := by
    have h := (by rwa [pow_one] : QModEq (p ^ 1) (kalininPowerSum p 4) 0).mul_prime_pow_modulus
      (k := k - 1) (m := 1) (le_refl 1)
    rwa [Nat.sub_add_cancel hk] at h
  exact ((qModEq_mul_zero_l (isModInt_pow_r hc) (hScaled.congr rfl (by simp))).add
    (qModEq_mul_ppow_zero (isModIntegral_sum (admissibleSquare p).attach _
      fun z _ ↦ hr_int z.1 z.2) (le_refl k))).congr rfl (by simp)

/-- **Kalinin's Gaussian Wolstenholme theorem**:
for every prime $p > 5$, $S_p^{(1)} \equiv 0 \pmod{p^4}$, $S_p^{(2)} \equiv 0 \pmod{p^3}$,
$S_p^{(3)} \equiv 0 \pmod{p^2}$, and $S_p^{(4)} \equiv 0 \pmod{p}$. -/
theorem kalininPowerSum_modEq {p : ℕ} (hp : p.Prime) (hp5 : 5 < p) :
    QModEq (p ^ 4) (kalininPowerSum p 1) 0 ∧ QModEq (p ^ 3) (kalininPowerSum p 2) 0 ∧
    QModEq (p ^ 2) (kalininPowerSum p 3) 0 ∧ QModEq p (kalininPowerSum p 4) 0 := by
  have hp2 : (2 : ℕ).Coprime p :=
    (hp.coprime_iff_not_dvd.mpr fun hd ↦ by have := Nat.le_of_dvd (by decide) hd; omega).symm
  have hS4 := kalininPowerSum_four_modEq_zero hp hp5
  refine ⟨kalinin_step (j := 1) (k := 4) hp2 (by decide) hS4 (1 - ω)
      ((isModIntegral_one p).sub (isModIntegral_omega p)) fun z hz ↦ by
      simpa only [Nat.reduceSub, pow_one] using (four_orbit_inv_identities hp hz).1,
    kalinin_step (j := 2) (k := 3) hp2 (by decide) hS4 (6 * ω)
      (isModInt_mul (isModIntegral_natCast p 6) (isModIntegral_omega p)) fun z hz ↦
      (four_orbit_inv_identities hp hz).2.1,
    kalinin_step (j := 3) (k := 2) hp2 (by decide) hS4 (-6 - 6 * ω)
      ((isModIntegral_intCast p (-6)).sub (isModInt_mul (isModIntegral_natCast p 6)
        (isModIntegral_omega p))) fun z hz ↦ by
      simpa only [Nat.reduceSub, pow_one] using (four_orbit_inv_identities hp hz).2.2, hS4⟩

private lemma exists_prod_one_add_mul_sub_eq_pow_five {ι R : Type*} [CommRing R]
    [Invertible (24 : R)] (p t : R) (s : Finset ι) (a : ι → R) :
    let S₁ := ∑ z ∈ s, a z; let S₂ := ∑ z ∈ s, a z ^ 2
    let S₃ := ∑ z ∈ s, a z ^ 3; let S₄ := ∑ z ∈ s, a z ^ 4
    ∃ w : R, ∏ z ∈ s, (1 + p * t * a z) -
      (1 + p * t * S₁ + p ^ 2 * t ^ 2 * (12 * ⅟24 * (S₁ ^ 2 - S₂)) +
        p ^ 3 * t ^ 3 * (4 * ⅟24 * (S₁ ^ 3 - 3 * S₁ * S₂ + 2 * S₃)) +
        p ^ 4 * t ^ 4 * (⅟24 * (S₁ ^ 4 - 6 * S₁ ^ 2 * S₂ + 3 * S₂ ^ 2 +
          8 * S₁ * S₃ - 6 * S₄))) = p ^ 5 * w := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert j s hj ih =>
    obtain ⟨w, hw⟩ := ih
    set S₁ := ∑ z ∈ s, a z; set S₂ := ∑ z ∈ s, a z ^ 2
    set S₃ := ∑ z ∈ s, a z ^ 3; set S₄ := ∑ z ∈ s, a z ^ 4
    refine ⟨t ^ 5 * a j * (⅟24 * (S₁ ^ 4 - 6 * S₁ ^ 2 * S₂ + 3 * S₂ ^ 2 + 8 * S₁ * S₃ - 6 * S₄)) +
      (1 + p * t * a j) * w, ?_⟩
    rw [Finset.prod_insert hj, eq_add_of_sub_eq hw]; simp only [Finset.sum_insert hj]
    linear_combination (-(p ^ 2 * t ^ 2 * a j * S₁)) * (mul_invOf_self (24 : R))

/-- **Kalinin's rectangular special case**:
for any prime $p > 5$ with $p \equiv 3 \pmod 4$ and $A, B \ge 1$,
$\mathcal{R}(pA - 1, pB - 1; p - 1, p - 1) \equiv 1 \pmod{p^5}$. -/
theorem kalinin_rectangular_special_case {p A B : ℕ} (hp : p.Prime) (hp5 : 5 < p)
    (hp4 : p % 4 = 3) (hA : 1 ≤ A) (hB : 1 ≤ B) :
    QModEq (p ^ 5) (rectBinom (p * A - 1) (p * B - 1) (p - 1) (p - 1)) 1 := by
  have : Fact p.Prime := ⟨hp⟩; have := fact_neg_one_rat
  let t : QuadraticAlgebra ℚ (-1) 0 := -⟨(A : ℚ), (B : ℚ)⟩
  have hFull := admissibleSquare_eq_full_of_mod_four_eq_three hp hp4
  rw [show rectBinom (p * A - 1) (p * B - 1) (p - 1) (p - 1) =
      ∏ z ∈ admissibleSquare p, (1 + (p : QuadraticAlgebra ℚ (-1) 0) * t * (rectToRat z)⁻¹) by
    rw [rectBinom_gaussianProductQuotient hA hB hp.one_lt, ← Finset.prod_div_distrib]
    have hcard_even : Even #(admissibleSquare p) := by
      rw [hFull, Finset.card_image_of_injOn (injOn_mk_int _), Finset.card_product, Nat.card_Icc]
      have hpOdd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
      exact Even.mul_left ⟨(p - 1) / 2, by omega⟩ _
    rw [show (∏ n ∈ Finset.Icc 1 (p - 1), (∏ m ∈ Finset.Icc 1 (p - 1),
          (⟨(p : ℚ) * A - n, (p : ℚ) * B - m⟩ : QuadraticAlgebra ℚ (-1) 0)) /
          ∏ m ∈ Finset.Icc 1 (p - 1), (⟨(n : ℚ), (m : ℚ)⟩ : QuadraticAlgebra ℚ (-1) 0)) =
        ∏ z ∈ admissibleSquare p,
          (-(1 + (p : QuadraticAlgebra ℚ (-1) 0) * t * (rectToRat z)⁻¹)) by
      simp_rw [← Finset.prod_div_distrib]
      rw [← Finset.prod_product', hFull, Finset.prod_image (injOn_mk_int _)]
      refine Finset.prod_congr rfl fun nm hnm ↦ ?_
      have hn1 := (Finset.mem_Icc.mp (Finset.mem_product.mp hnm).1).1
      have hnz := rectToRat_ne_zero (z := ⟨(nm.1 : ℤ), (nm.2 : ℤ)⟩) (Or.inl (by simp; omega))
      rw [show (⟨(p : ℚ) * A - nm.1, (p : ℚ) * B - nm.2⟩ : QuadraticAlgebra ℚ (-1) 0) =
          (p : QuadraticAlgebra ℚ (-1) 0) * (-t) - rectToRat ⟨(nm.1 : ℤ), (nm.2 : ℤ)⟩ by
          ext <;> simp [t], show (⟨(nm.1 : ℚ), (nm.2 : ℚ)⟩ : QuadraticAlgebra ℚ (-1) 0) =
          rectToRat ⟨(nm.1 : ℤ), (nm.2 : ℤ)⟩ by ext <;> simp]
      field_simp [hnz]; ring, Finset.prod_neg, hcard_even.neg_one_pow, one_mul]]
  let R := QuadraticAlgebra ℤ_[p] (-1) 0
  have hu24 : IsUnit (24 : R) := by
    rw [show (24 : R) = algebraMap ℤ_[p] R (24 : ℤ_[p]) by rw [map_ofNat]]
    refine (PadicInt.isUnit_natCast_of_coprime (hp.coprime_iff_not_dvd.mpr fun hd ↦ ?_)).map _
    rcases hp.dvd_mul.mp (show p ∣ 2 ^ 3 * 3 from hd) with h8 | h3
    · have := Nat.le_of_dvd (by decide) (hp.dvd_of_dvd_pow h8); omega
    · have := Nat.le_of_dvd (by decide) h3; omega
  let _ : Invertible (24 : R) := hu24.invertible
  let aL : QuadraticAlgebra ℤ (-1) 0 → R := fun z ↦ Ring.inverse (rectToPadicInt p z)
  let tL : R := -rectToPadicInt p ⟨(A : ℤ), (B : ℤ)⟩
  have htLift : toPadicI p t = padicCoeHom p tL := by
    rw [show t = -rectToRat ⟨(A : ℤ), (B : ℤ)⟩ by ext <;> simp [t], map_neg,
      show tL = -rectToPadicInt p ⟨(A : ℤ), (B : ℤ)⟩ from rfl, map_neg, padicCoeHom_rect]
  have haLift (z : QuadraticAlgebra ℤ (-1) 0) (hz : z ∈ admissibleSquare p) :
      toPadicI p (rectToRat z)⁻¹ = padicCoeHom p (aL z) := by
    obtain ⟨_, _, _, _, hnd, rfl⟩ := mem_admissibleSquare_iff.mp hz
    exact (padicCoeHom_inv_rect (isUnit_padicInt_nat hnd)).symm
  have hProdLift : toPadicI p (∏ z ∈ admissibleSquare p,
      (1 + (p : QuadraticAlgebra ℚ (-1) 0) * t * (rectToRat z)⁻¹)) =
      padicCoeHom p (∏ z ∈ admissibleSquare p, (1 + (p : R) * tL * aL z)) := by
    simp only [map_prod, map_add, map_one, map_mul, map_natCast]
    exact Finset.prod_congr rfl fun z hz ↦ by rw [htLift, haLift z hz]
  refine (qModEq_ppow_iff_dvd_padicI hProdLift (map_one _).symm).mpr ?_
  obtain ⟨hS1, hS2, hS3, hS4⟩ := kalininPowerSum_modEq hp hp5
  have hdvd (k r : ℕ) (h : QModEq (p ^ r) (kalininPowerSum p k) 0) :
      (p : R) ^ r ∣ ∑ z ∈ admissibleSquare p, aL z ^ k := by
    have hLift : toPadicI p (kalininPowerSum p k) =
        padicCoeHom p (∑ z ∈ admissibleSquare p, aL z ^ k) := by
      rw [kalininPowerSum_def, map_sum, map_sum]
      exact Finset.sum_congr rfl fun z hz ↦ by rw [map_pow, map_pow, haLift z hz]
    simpa only [sub_zero] using (qModEq_ppow_iff_dvd_padicI hLift (map_zero _).symm).mp h
  obtain ⟨c₁, hc₁⟩ : (p : R) ^ 4 ∣ ∑ z ∈ admissibleSquare p, aL z := by
    simpa only [pow_one] using hdvd 1 4 hS1
  obtain ⟨c₂, hc₂⟩ := hdvd 2 3 hS2; obtain ⟨c₃, hc₃⟩ := hdvd 3 2 hS3
  obtain ⟨c₄, hc₄⟩ : (p : R) ∣ ∑ z ∈ admissibleSquare p, aL z ^ 4 := by
    simpa [pow_one] using hdvd 4 1 (by simpa [pow_one] using hS4)
  obtain ⟨wL, hwL⟩ := exists_prod_one_add_mul_sub_eq_pow_five (p : R) tL (admissibleSquare p) aL
  refine ⟨wL + tL * c₁ + tL ^ 2 * (12 * ⅟24 * ((p : R) ^ 5 * c₁ ^ 2 - c₂)) +
    tL ^ 3 * (4 * ⅟24 * ((p : R) ^ 10 * c₁ ^ 3 - 3 * (p : R) ^ 5 * c₁ * c₂ + 2 * c₃)) +
    tL ^ 4 * (⅟24 * ((p : R) ^ 15 * c₁ ^ 4 - 6 * (p : R) ^ 10 * c₁ ^ 2 * c₂ +
      3 * (p : R) ^ 5 * c₂ ^ 2 + 8 * (p : R) ^ 5 * c₁ * c₃ - 6 * c₄)), ?_⟩
  rw [hc₁, hc₂, hc₃, hc₄] at hwL; linear_combination hwL

end Kalinin

end Papers.arxiv_2608_00347
