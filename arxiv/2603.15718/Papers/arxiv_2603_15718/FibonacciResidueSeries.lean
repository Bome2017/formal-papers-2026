module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helmut Prodinger, "Fibonacci numbers along
   residue classes and convolutions", arXiv:2603.15718 (v1), https://arxiv.org/abs/2603.15718.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Int.Fib.Basic
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.PowerSeries.Inverse
public import PaperLib.Data.Int.Lucas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generating Functions for Fibonacci and Lucas Residue Classes

This module formalizes Binet's formulas and the formal and analytic residue-class generating
functions from Section 2 ("The $d$-section of Fibonacci numbers") of Helmut Prodinger,
*Fibonacci numbers along residue classes and convolutions* (`arXiv:2603.15718v1`).

## Main declarations

- `binet_fib_real`, `binet_fib_nat`, `binet_lucas_real`, `binet_lucas_nat`: Binet's closed-form
  formulas for `Int.fib`, `Nat.fib`, `Int.lucas`, and `Nat.lucas` over `ℝ`.
- `fib_two_mul_generating_mul`, `fib_two_mul_generating_eq_mul_powerSeriesInv`,
  `fib_two_mul_hasSum_real`: the `d = 2, h = 0` specialization
  `\sum_{n \ge 0} F_{2n} Z^n = Z / (1 - 3 Z + Z^2)`.
- `fib_residue_generating_mul`, `fib_residue_generating_eq_mul_inv`,
  `fib_residue_generating_eq_mul_ringInverse`, `fib_residue_generating_eq_mul_powerSeriesInv`:
  the Proposition establishing
  `\sum_{n \ge 0} F_{nd+h} Z^n = \frac{F_h + (-1)^h F_{d-h} Z}{1 - L_d Z + (-1)^d Z^2}`
  in formal power series.
- `fib_residue_summable_norm_real`, `fib_residue_hasSum_real`: absolute summability and analytic
  `HasSum` convergence over `ℝ` for `|z * φ^d| < 1` and `|z * ψ^d| < 1`.
- `lucas_residue_generating_mul`, `lucas_residue_generating_eq_mul_inv`,
  `lucas_residue_generating_eq_mul_ringInverse`, `lucas_residue_generating_eq_mul_powerSeriesInv`,
  `lucas_residue_summable_norm_real`, `lucas_residue_hasSum_real`: the Remark giving the analogous
  formal and analytic generating functions for `L_{nd+h}`.
-/

namespace Papers.arxiv_2603_15718

open Polynomial PowerSeries Finset Real

public section

/-! ### Binet formulas and characteristic identities for `φ` and `ψ` -/

/-- Binet's formula for integer-indexed Fibonacci numbers `Int.fib n` over `ℝ`. -/
theorem binet_fib_real (n : ℤ) :
    (Int.fib n : ℝ) =
      (Real.goldenRatio ^ n - Real.goldenConj ^ n) /
        (Real.goldenRatio - Real.goldenConj) := by
  rw [Real.coe_intFib_eq, Real.goldenRatio_sub_goldenConj]

/-- Binet's formula for natural-indexed Fibonacci numbers `Nat.fib n` over `ℝ`. -/
theorem binet_fib_nat (n : ℕ) :
    (Nat.fib n : ℝ) =
      (Real.goldenRatio ^ n - Real.goldenConj ^ n) /
        (Real.goldenRatio - Real.goldenConj) := by
  have h := binet_fib_real n
  simpa [Int.fib_natCast] using h

private lemma goldenRatio_ne_zero' : Real.goldenRatio ≠ 0 := Real.goldenRatio_ne_zero

private lemma goldenConj_ne_zero' : Real.goldenConj ≠ 0 := Real.goldenConj_ne_zero

private lemma goldenRatio_zpow_pred_add_succ (n : ℤ) :
    Real.goldenRatio ^ (n - 1) + Real.goldenRatio ^ (n + 1) =
      Real.sqrt 5 * Real.goldenRatio ^ n := by
  have hφ0 := goldenRatio_ne_zero'
  rw [sub_eq_add_neg, zpow_add₀ hφ0, zpow_neg_one, zpow_add₀ hφ0, zpow_one,
    Real.inv_goldenRatio, ← Real.goldenRatio_sub_goldenConj]
  ring

private lemma goldenConj_zpow_pred_add_succ (n : ℤ) :
    Real.goldenConj ^ (n - 1) + Real.goldenConj ^ (n + 1) =
      -Real.sqrt 5 * Real.goldenConj ^ n := by
  have hψ0 := goldenConj_ne_zero'
  have hinv : Real.goldenConj⁻¹ = -Real.goldenRatio := by
    apply inv_eq_of_mul_eq_one_right
    calc
      Real.goldenConj * -Real.goldenRatio = -(Real.goldenRatio * Real.goldenConj) := by ring
      _ = 1 := by rw [Real.goldenRatio_mul_goldenConj]; ring
  rw [sub_eq_add_neg, zpow_add₀ hψ0, zpow_neg_one, zpow_add₀ hψ0, zpow_one,
    hinv, ← Real.goldenRatio_sub_goldenConj]
  ring

/-- Binet's formula for integer-indexed Lucas numbers `Int.lucas n` over `ℝ`. -/
theorem binet_lucas_real (n : ℤ) :
    (Int.lucas n : ℝ) = Real.goldenRatio ^ n + Real.goldenConj ^ n := by
  have hdef := congrArg (Int.cast (R := ℝ)) (Int.lucas_eq_fib_sub_one_add_fib_add_one n)
  push_cast at hdef
  rw [hdef, Real.coe_intFib_eq, Real.coe_intFib_eq]
  have hsqrt : Real.sqrt 5 ≠ 0 := by positivity
  calc
    (Real.goldenRatio ^ (n - 1) - Real.goldenConj ^ (n - 1)) / Real.sqrt 5 +
        (Real.goldenRatio ^ (n + 1) - Real.goldenConj ^ (n + 1)) / Real.sqrt 5
      = ((Real.goldenRatio ^ (n - 1) + Real.goldenRatio ^ (n + 1)) -
          (Real.goldenConj ^ (n - 1) + Real.goldenConj ^ (n + 1))) / Real.sqrt 5 := by ring
    _ = (Real.sqrt 5 * Real.goldenRatio ^ n - (-Real.sqrt 5 * Real.goldenConj ^ n)) /
          Real.sqrt 5 := by
        rw [goldenRatio_zpow_pred_add_succ, goldenConj_zpow_pred_add_succ]
    _ = Real.goldenRatio ^ n + Real.goldenConj ^ n := by
        field_simp [hsqrt]
        ring

/-- Binet's formula for natural-indexed Lucas numbers `Nat.lucas n` over `ℝ`. -/
theorem binet_lucas_nat (n : ℕ) :
    (Nat.lucas n : ℝ) = Real.goldenRatio ^ n + Real.goldenConj ^ n := by
  have h := binet_lucas_real n
  simpa [Int.lucas_natCast] using h

private lemma neg_one_zpow_eq_golden_mul (d : ℤ) :
    (-1 : ℝ) ^ d = Real.goldenRatio ^ d * Real.goldenConj ^ d := by
  rw [← Real.goldenRatio_mul_goldenConj, mul_zpow]

private lemma goldenRatio_zpow_quadratic (d : ℤ) :
    (Real.goldenRatio ^ d) ^ 2 - (Int.lucas d : ℝ) * Real.goldenRatio ^ d +
      (-1 : ℝ) ^ d = 0 := by
  rw [binet_lucas_real, neg_one_zpow_eq_golden_mul]
  ring

private lemma goldenConj_zpow_quadratic (d : ℤ) :
    (Real.goldenConj ^ d) ^ 2 - (Int.lucas d : ℝ) * Real.goldenConj ^ d +
      (-1 : ℝ) ^ d = 0 := by
  rw [binet_lucas_real, neg_one_zpow_eq_golden_mul]
  ring

private lemma int_unit_neg_one_zpow_cast_real (h : ℤ) :
    ((((-1 : ℤˣ) ^ h).val : ℝ)) = (-1 : ℝ) ^ h := by
  rcases Int.even_or_odd h with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : (k + k : ℤ) = (2 : ℕ) * k := by push_cast; ring
    rw [hk, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
    simp
  · have hk : (2 * k + 1 : ℤ) = (2 : ℕ) * k + 1 := by push_cast; ring
    rw [hk, zpow_add, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
      zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
    simp

private lemma unit_neg_one_zpow_cast (R : Type*) [Ring R] (d : ℤ) :
    ((((-1 : ℤˣ) ^ d).val : R)) = (((-1 : Rˣ) ^ d : Rˣ) : R) := by
  rcases Int.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · have hk : (k + k : ℤ) = (2 : ℕ) * k := by push_cast; ring
    rw [hk, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
    simp
  · have hk : (2 * k + 1 : ℤ) = (2 : ℕ) * k + 1 := by push_cast; ring
    rw [hk, zpow_add, zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast]
    simp

private lemma unit_neg_one_zpow_eq_zpow (K : Type*) [Field K] (d : ℤ) :
    (((-1 : Kˣ) ^ d : Kˣ) : K) = (-1 : K) ^ d := by
  simp [Units.val_zpow_eq_zpow_val]

private lemma zpow_nat_mul_add {x : ℝ} (hx : x ≠ 0) (n : ℕ) (d h : ℤ) :
    x ^ ((n : ℤ) * d + h) = (x ^ d) ^ n * x ^ h := by
  rw [zpow_add₀ hx, mul_comm (n : ℤ) d, zpow_mul, zpow_natCast]

private lemma residue_generating_mul_of_step (R : Type*) [CommRing R]
    (a : ℤ → ℤ) (d h c₁ : ℤ)
    (h1 : a (d + h) - Int.lucas d * a h = c₁)
    (hstep : ∀ n : ℕ,
      a (((n + 2 : ℕ) : ℤ) * d + h) -
        Int.lucas d * a (((n + 1 : ℕ) : ℤ) * d + h) +
        ((-1 : ℤˣ) ^ d).val * a ((n : ℤ) * d + h) = 0) :
    (1 - PowerSeries.C (Int.lucas d : R) * PowerSeries.X +
        PowerSeries.C (((-1 : Rˣ) ^ d : Rˣ) : R) * PowerSeries.X ^ 2) *
      PowerSeries.mk (fun n : ℕ ↦ (a ((n : ℤ) * d + h) : R)) =
    PowerSeries.C (a h : R) + PowerSeries.C (c₁ : R) * PowerSeries.X := by
  apply PowerSeries.ext
  intro n
  rcases n with _ | _ | n
  · rw [add_mul, sub_mul, one_mul, mul_assoc, mul_assoc, map_add, map_sub,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_zero_X_mul,
      PowerSeries.coeff_C_mul, sq, mul_assoc PowerSeries.X, PowerSeries.coeff_zero_X_mul]
    simp
  · rw [add_mul, sub_mul, one_mul, mul_assoc, mul_assoc, map_add, map_sub, map_add,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_C_mul, sq, mul_assoc PowerSeries.X,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    simp only [PowerSeries.coeff_mk, Nat.cast_one, one_mul, Nat.cast_zero, zero_mul, zero_add,
      mul_zero, add_zero, PowerSeries.coeff_C, one_ne_zero, ite_false, ite_true, mul_one]
    have h1R := congrArg (Int.cast (R := R)) h1
    push_cast at h1R
    exact h1R
  · rw [add_mul, sub_mul, one_mul, mul_assoc, mul_assoc, map_add, map_sub, map_add,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_C_mul, sq, mul_assoc PowerSeries.X,
      PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_X]
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_C, Nat.add_one_ne_zero, Nat.succ_inj,
      ite_false, mul_zero, add_zero]
    have hs := congrArg (Int.cast (R := R)) (hstep n)
    push_cast at hs ⊢
    rw [unit_neg_one_zpow_cast R d] at hs
    have heq : ((n : ℤ) + 1 + 1) * d + h = ((n : ℤ) + 2) * d + h := by ring
    rw [heq]
    exact hs

private lemma residue_generating_eq_mul_inv_of_mul (R : Type*) [CommRing R]
    (D F N : PowerSeries R) (u : (PowerSeries R)ˣ)
    (hu : (u : PowerSeries R) = D) (hmul : D * F = N) :
    F = N * (↑u⁻¹ : PowerSeries R) := by
  rw [← hu] at hmul
  calc
    F = (↑u⁻¹ : PowerSeries R) * ((u : PowerSeries R) * F) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = (↑u⁻¹ : PowerSeries R) * N := by rw [hmul]
    _ = N * (↑u⁻¹ : PowerSeries R) := mul_comm _ _

private lemma isUnit_residue_denom (R : Type*) [CommRing R] (d : ℤ) :
    IsUnit (1 - PowerSeries.C (Int.lucas d : R) * PowerSeries.X +
      PowerSeries.C (((-1 : Rˣ) ^ d : Rˣ) : R) * PowerSeries.X ^ 2) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  simp

private lemma residue_generating_eq_mul_ringInverse_of_mul (R : Type*) [CommRing R]
    (d : ℤ) (F N : PowerSeries R)
    (hmul : (1 - PowerSeries.C (Int.lucas d : R) * PowerSeries.X +
      PowerSeries.C (((-1 : Rˣ) ^ d : Rˣ) : R) * PowerSeries.X ^ 2) * F = N) :
    F = N * Ring.inverse (1 - PowerSeries.C (Int.lucas d : R) * PowerSeries.X +
      PowerSeries.C (((-1 : Rˣ) ^ d : Rˣ) : R) * PowerSeries.X ^ 2) := by
  have hu := isUnit_residue_denom R d
  rw [← hu.unit_spec, Ring.inverse_unit]
  exact residue_generating_eq_mul_inv_of_mul R _ F N hu.unit hu.unit_spec hmul

private lemma residue_generating_eq_mul_powerSeriesInv_of_mul (K : Type*) [Field K]
    (d : ℤ) (F N : PowerSeries K)
    (hmul : (1 - PowerSeries.C (Int.lucas d : K) * PowerSeries.X +
      PowerSeries.C ((-1 : K) ^ d) * PowerSeries.X ^ 2) * F = N) :
    F = N * (1 - PowerSeries.C (Int.lucas d : K) * PowerSeries.X +
      PowerSeries.C ((-1 : K) ^ d) * PowerSeries.X ^ 2)⁻¹ := by
  let D : PowerSeries K :=
    1 - PowerSeries.C (Int.lucas d : K) * PowerSeries.X +
      PowerSeries.C ((-1 : K) ^ d) * PowerSeries.X ^ 2
  have hD0 : PowerSeries.constantCoeff D ≠ 0 := by simp [D]
  change D * F = N at hmul
  change F = N * D⁻¹
  calc
    F = D⁻¹ * (D * F) := by rw [← mul_assoc, PowerSeries.inv_mul_cancel D hD0, one_mul]
    _ = D⁻¹ * N := by rw [hmul]
    _ = N * D⁻¹ := mul_comm _ _

private lemma binet_combo_summable_norm_real (d h : ℤ) (z a b : ℝ)
    (hzφ : |z * Real.goldenRatio ^ d| < 1)
    (hzψ : |z * Real.goldenConj ^ d| < 1) :
    Summable (fun n : ℕ ↦
      ‖(a * Real.goldenRatio ^ ((n : ℤ) * d + h) +
        b * Real.goldenConj ^ ((n : ℤ) * d + h)) * z ^ n‖) := by
  have hφ0 := goldenRatio_ne_zero'
  have hψ0 := goldenConj_ne_zero'
  have hdom : Summable (fun n : ℕ ↦
      |a * Real.goldenRatio ^ h| * |z * Real.goldenRatio ^ d| ^ n +
        |b * Real.goldenConj ^ h| * |z * Real.goldenConj ^ d| ^ n) :=
    ((summable_geometric_of_lt_one (abs_nonneg _) hzφ).mul_left _).add
      ((summable_geometric_of_lt_one (abs_nonneg _) hzψ).mul_left _)
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hdom
  rw [Real.norm_eq_abs, zpow_nat_mul_add hφ0 n d h, zpow_nat_mul_add hψ0 n d h]
  have hsplit :
      (a * ((Real.goldenRatio ^ d) ^ n * Real.goldenRatio ^ h) +
        b * ((Real.goldenConj ^ d) ^ n * Real.goldenConj ^ h)) * z ^ n =
      (a * Real.goldenRatio ^ h) * (z * Real.goldenRatio ^ d) ^ n +
        (b * Real.goldenConj ^ h) * (z * Real.goldenConj ^ d) ^ n := by
    rw [mul_pow, mul_pow]
    ring
  rw [hsplit]
  calc
    |(a * Real.goldenRatio ^ h) * (z * Real.goldenRatio ^ d) ^ n +
        (b * Real.goldenConj ^ h) * (z * Real.goldenConj ^ d) ^ n|
      ≤ |(a * Real.goldenRatio ^ h) * (z * Real.goldenRatio ^ d) ^ n| +
          |(b * Real.goldenConj ^ h) * (z * Real.goldenConj ^ d) ^ n| :=
        abs_add_le _ _
    _ = |a * Real.goldenRatio ^ h| * |z * Real.goldenRatio ^ d| ^ n +
          |b * Real.goldenConj ^ h| * |z * Real.goldenConj ^ d| ^ n := by
        simp only [abs_mul, abs_pow]

private lemma binet_combo_hasSum_real (d h : ℤ) (z a b : ℝ)
    (hzφ : |z * Real.goldenRatio ^ d| < 1)
    (hzψ : |z * Real.goldenConj ^ d| < 1) :
    HasSum
      (fun n : ℕ ↦
        (a * Real.goldenRatio ^ ((n : ℤ) * d + h) +
          b * Real.goldenConj ^ ((n : ℤ) * d + h)) * z ^ n)
      ((a * Real.goldenRatio ^ h) * (1 - z * Real.goldenRatio ^ d)⁻¹ +
        (b * Real.goldenConj ^ h) * (1 - z * Real.goldenConj ^ d)⁻¹) := by
  rw [← Real.norm_eq_abs] at hzφ hzψ
  have hφ0 := goldenRatio_ne_zero'
  have hψ0 := goldenConj_ne_zero'
  have h1 : HasSum (fun n : ℕ ↦ (z * Real.goldenRatio ^ d) ^ n)
      ((1 - z * Real.goldenRatio ^ d)⁻¹) :=
    hasSum_geometric_of_norm_lt_one hzφ
  have h2 : HasSum (fun n : ℕ ↦ (z * Real.goldenConj ^ d) ^ n)
      ((1 - z * Real.goldenConj ^ d)⁻¹) :=
    hasSum_geometric_of_norm_lt_one hzψ
  have hcomb := (h1.mul_left (a * Real.goldenRatio ^ h)).add
    (h2.mul_left (b * Real.goldenConj ^ h))
  have hterm :
      (fun n : ℕ ↦
        (a * Real.goldenRatio ^ h) * (z * Real.goldenRatio ^ d) ^ n +
          (b * Real.goldenConj ^ h) * (z * Real.goldenConj ^ d) ^ n) =
      (fun n : ℕ ↦
        (a * Real.goldenRatio ^ ((n : ℤ) * d + h) +
          b * Real.goldenConj ^ ((n : ℤ) * d + h)) * z ^ n) := by
    ext n
    rw [zpow_nat_mul_add hφ0 n d h, zpow_nat_mul_add hψ0 n d h, mul_pow, mul_pow]
    ring
  rwa [hterm] at hcomb

private lemma one_sub_z_mul_goldenRatio_ne_zero {d : ℤ} {z : ℝ}
    (hzφ : |z * Real.goldenRatio ^ d| < 1) :
    1 - z * Real.goldenRatio ^ d ≠ 0 := by
  intro heq
  have h1 : z * Real.goldenRatio ^ d = 1 := by linarith
  rw [h1, abs_one] at hzφ
  linarith

private lemma one_sub_z_mul_goldenConj_ne_zero {d : ℤ} {z : ℝ}
    (hzψ : |z * Real.goldenConj ^ d| < 1) :
    1 - z * Real.goldenConj ^ d ≠ 0 := by
  intro heq
  have h1 : z * Real.goldenConj ^ d = 1 := by linarith
  rw [h1, abs_one] at hzψ
  linarith

/-! ### Fibonacci residue-class generating functions -/

private lemma int_fib_residue_one (d h : ℤ) :
    Int.fib (d + h) - Int.lucas d * Int.fib h = ((-1 : ℤˣ) ^ h).val * Int.fib (d - h) := by
  apply Int.cast_injective (α := ℝ)
  push_cast
  rw [Real.coe_intFib_eq, Real.coe_intFib_eq, Real.coe_intFib_eq, binet_lucas_real,
    int_unit_neg_one_zpow_cast_real, neg_one_zpow_eq_golden_mul]
  have hφ0 := goldenRatio_ne_zero'
  have hψ0 := goldenConj_ne_zero'
  have hsqrt : Real.sqrt 5 ≠ 0 := by positivity
  have hφ_sub : Real.goldenRatio ^ (d - h) = Real.goldenRatio ^ d * (Real.goldenRatio ^ h)⁻¹ := by
    rw [sub_eq_add_neg, zpow_add₀ hφ0, zpow_neg]
  have hψ_sub : Real.goldenConj ^ (d - h) = Real.goldenConj ^ d * (Real.goldenConj ^ h)⁻¹ := by
    rw [sub_eq_add_neg, zpow_add₀ hψ0, zpow_neg]
  rw [zpow_add₀ hφ0, zpow_add₀ hψ0, hφ_sub, hψ_sub]
  have hφh : Real.goldenRatio ^ h ≠ 0 := zpow_ne_zero h hφ0
  have hψh : Real.goldenConj ^ h ≠ 0 := zpow_ne_zero h hψ0
  field_simp [hsqrt, hφh, hψh]
  ring

private lemma zpow_step_zero {x : ℝ} (hx : x ≠ 0) (n : ℕ) (d h : ℤ)
    (hq : (x ^ d) ^ 2 - (Int.lucas d : ℝ) * x ^ d + (-1 : ℝ) ^ d = 0) :
    x ^ (((n : ℤ) + 2) * d + h) -
      (Int.lucas d : ℝ) * x ^ (((n : ℤ) + 1) * d + h) +
      (-1 : ℝ) ^ d * x ^ ((n : ℤ) * d + h) = 0 := by
  have heq2 : ((n : ℤ) + 2) * d + h = ((n + 2 : ℕ) : ℤ) * d + h := by push_cast; ring
  have heq1 : ((n : ℤ) + 1) * d + h = ((n + 1 : ℕ) : ℤ) * d + h := by push_cast; ring
  rw [heq2, heq1, zpow_nat_mul_add hx (n + 2) d h, zpow_nat_mul_add hx (n + 1) d h,
    zpow_nat_mul_add hx n d h]
  calc
    _ = (x ^ d) ^ n * x ^ h * ((x ^ d) ^ 2 - (Int.lucas d : ℝ) * x ^ d + (-1 : ℝ) ^ d) := by ring
    _ = 0 := by rw [hq, mul_zero]

private lemma int_fib_residue_step (d h : ℤ) (n : ℕ) :
    Int.fib (((n + 2 : ℕ) : ℤ) * d + h) -
      Int.lucas d * Int.fib (((n + 1 : ℕ) : ℤ) * d + h) +
      ((-1 : ℤˣ) ^ d).val * Int.fib ((n : ℤ) * d + h) = 0 := by
  apply Int.cast_injective (α := ℝ)
  push_cast
  rw [Real.coe_intFib_eq, Real.coe_intFib_eq, Real.coe_intFib_eq,
    int_unit_neg_one_zpow_cast_real]
  have hsqrt : Real.sqrt 5 ≠ 0 := by positivity
  have hφ := zpow_step_zero goldenRatio_ne_zero' n d h (goldenRatio_zpow_quadratic d)
  have hψ := zpow_step_zero goldenConj_ne_zero' n d h (goldenConj_zpow_quadratic d)
  field_simp [hsqrt]
  linarith

/-- Cleared-denominator generating function for Fibonacci numbers along residue classes in
`PowerSeries R`:
`(1 - L_d Z + (-1)^d Z^2) \sum_{n \ge 0} F_{nd+h} Z^n = F_h + (-1)^h F_{d-h} Z`. -/
theorem fib_residue_generating_mul (R : Type*) [CommRing R] (d h : ℤ) :
    (1 - PowerSeries.C (Int.lucas d : R) * PowerSeries.X +
        PowerSeries.C (((-1 : Rˣ) ^ d : Rˣ) : R) * PowerSeries.X ^ 2) *
      PowerSeries.mk (fun n : ℕ ↦ (Int.fib ((n : ℤ) * d + h) : R)) =
    PowerSeries.C (Int.fib h : R) +
      PowerSeries.C ((((-1 : Rˣ) ^ h : Rˣ) : R) * (Int.fib (d - h) : R)) * PowerSeries.X := by
  have hbase := residue_generating_mul_of_step R Int.fib d h
    (((-1 : ℤˣ) ^ h).val * Int.fib (d - h)) (int_fib_residue_one d h) (int_fib_residue_step d h)
  have hcast : (((((-1 : ℤˣ) ^ h).val * Int.fib (d - h) : ℤ) : R)) =
      ((((-1 : Rˣ) ^ h : Rˣ) : R) * (Int.fib (d - h) : R)) := by
    push_cast
    rw [unit_neg_one_zpow_cast R h]
  rwa [hcast] at hbase

/-- Special case `d = 2, h = 0` of the Fibonacci residue-class generating function:
`(1 - 3 Z + Z^2) \sum_{n \ge 0} F_{2n} Z^n = Z` in `PowerSeries R`. -/
theorem fib_two_mul_generating_mul (R : Type*) [CommRing R] :
    (1 - 3 * PowerSeries.X + PowerSeries.X ^ 2) *
      PowerSeries.mk (fun n : ℕ ↦ (Int.fib (2 * n) : R)) = PowerSeries.X := by
  have h := fib_residue_generating_mul R 2 0
  have hl2 : Int.lucas 2 = 3 := Int.lucas_two
  have hf0 : Int.fib 0 = 0 := by simp
  have hf2 : Int.fib 2 = 1 := by simp
  have hmk : PowerSeries.mk (fun n : ℕ ↦ (Int.fib ((n : ℤ) * 2 + 0) : R)) =
      PowerSeries.mk (fun n : ℕ ↦ (Int.fib (2 * n) : R)) := by
    congr 1
    ext n
    congr 2
    ring
  rw [hl2, hf0, hmk] at h
  norm_num [hf2] at h
  exact h

/-- Rational unit-inverse form of the Fibonacci residue-class generating function in
`PowerSeries R`. -/
theorem fib_residue_generating_eq_mul_inv (R : Type*) [CommRing R] (d h : ℤ)
    (u : (PowerSeries R)ˣ)
    (hu : (u : PowerSeries R) =
      1 - PowerSeries.C (Int.lucas d : R) * PowerSeries.X +
        PowerSeries.C (((-1 : Rˣ) ^ d : Rˣ) : R) * PowerSeries.X ^ 2) :
    PowerSeries.mk (fun n : ℕ ↦ (Int.fib ((n : ℤ) * d + h) : R)) =
      (PowerSeries.C (Int.fib h : R) +
        PowerSeries.C ((((-1 : Rˣ) ^ h : Rˣ) : R) * (Int.fib (d - h) : R)) * PowerSeries.X) *
        (↑u⁻¹ : PowerSeries R) :=
  residue_generating_eq_mul_inv_of_mul R _ _ _ u hu (fib_residue_generating_mul R d h)

/-- Rational `Ring.inverse` form of the Fibonacci residue-class generating function in
`PowerSeries R` over any commutative ring `R`. -/
theorem fib_residue_generating_eq_mul_ringInverse (R : Type*) [CommRing R] (d h : ℤ) :
    PowerSeries.mk (fun n : ℕ ↦ (Int.fib ((n : ℤ) * d + h) : R)) =
      (PowerSeries.C (Int.fib h : R) +
        PowerSeries.C ((((-1 : Rˣ) ^ h : Rˣ) : R) * (Int.fib (d - h) : R)) * PowerSeries.X) *
        Ring.inverse (1 - PowerSeries.C (Int.lucas d : R) * PowerSeries.X +
          PowerSeries.C (((-1 : Rˣ) ^ d : Rˣ) : R) * PowerSeries.X ^ 2) :=
  residue_generating_eq_mul_ringInverse_of_mul R d _ _ (fib_residue_generating_mul R d h)

/-- Rational `PowerSeries.inv` form of the Fibonacci residue-class generating function in
`PowerSeries K` over any field `K`. -/
theorem fib_residue_generating_eq_mul_powerSeriesInv (K : Type*) [Field K] (d h : ℤ) :
    PowerSeries.mk (fun n : ℕ ↦ (Int.fib ((n : ℤ) * d + h) : K)) =
      (PowerSeries.C (Int.fib h : K) +
        PowerSeries.C ((-1 : K) ^ h * (Int.fib (d - h) : K)) * PowerSeries.X) *
        (1 - PowerSeries.C (Int.lucas d : K) * PowerSeries.X +
          PowerSeries.C ((-1 : K) ^ d) * PowerSeries.X ^ 2)⁻¹ := by
  have hmul := fib_residue_generating_mul K d h
  rw [unit_neg_one_zpow_eq_zpow K d, unit_neg_one_zpow_eq_zpow K h] at hmul
  exact residue_generating_eq_mul_powerSeriesInv_of_mul K d _ _ hmul

/-- Rational `PowerSeries.inv` form of the `d = 2, h = 0` Fibonacci generating function in
`PowerSeries K`: `\sum_{n \ge 0} F_{2n} Z^n = Z (1 - 3 Z + Z^2)⁻¹`. -/
theorem fib_two_mul_generating_eq_mul_powerSeriesInv (K : Type*) [Field K] :
    PowerSeries.mk (fun n : ℕ ↦ (Int.fib (2 * n) : K)) =
      PowerSeries.X * (1 - 3 * PowerSeries.X + PowerSeries.X ^ 2)⁻¹ := by
  have h := fib_residue_generating_eq_mul_powerSeriesInv K 2 0
  have hmk : PowerSeries.mk (fun n : ℕ ↦ (Int.fib ((n : ℤ) * 2 + 0) : K)) =
      PowerSeries.mk (fun n : ℕ ↦ (Int.fib (2 * n) : K)) := by
    congr 1
    ext n
    congr 2
    ring
  have hf0 : Int.fib 0 = 0 := by simp
  have hf2 : Int.fib (2 - 0) = 1 := by simp
  have hl2 : Int.lucas 2 = 3 := Int.lucas_two
  rw [hmk, hf0, hf2, hl2] at h
  norm_num at h
  exact h

/-! ### Analytic convergence and `HasSum` for Fibonacci residue classes over `ℝ` -/

/-- Absolute summability of `\sum_{n \ge 0} F_{nd+h} z^n` over `ℝ` whenever
`|z * φ^d| < 1` and `|z * ψ^d| < 1`. -/
theorem fib_residue_summable_norm_real (d h : ℤ) (z : ℝ)
    (hzφ : |z * Real.goldenRatio ^ d| < 1)
    (hzψ : |z * Real.goldenConj ^ d| < 1) :
    Summable (fun n : ℕ ↦ ‖(Int.fib ((n : ℤ) * d + h) : ℝ) * z ^ n‖) := by
  have hsum := binet_combo_summable_norm_real d h z (1 / Real.sqrt 5) (-1 / Real.sqrt 5) hzφ hzψ
  have hterm :
      (fun n : ℕ ↦
        ‖(1 / Real.sqrt 5 * Real.goldenRatio ^ ((n : ℤ) * d + h) +
          -1 / Real.sqrt 5 * Real.goldenConj ^ ((n : ℤ) * d + h)) * z ^ n‖) =
      (fun n : ℕ ↦ ‖(Int.fib ((n : ℤ) * d + h) : ℝ) * z ^ n‖) := by
    ext n
    congr 2
    rw [Real.coe_intFib_eq]
    ring
  rwa [hterm] at hsum

/-- Analytic `HasSum` formula for `\sum_{n \ge 0} F_{nd+h} z^n` over `ℝ` within the radius of
convergence `|z * φ ^ d| < 1` and `|z * ψ ^ d| < 1`. -/
theorem fib_residue_hasSum_real (d h : ℤ) (z : ℝ)
    (hzφ : |z * Real.goldenRatio ^ d| < 1)
    (hzψ : |z * Real.goldenConj ^ d| < 1) :
    HasSum (fun n : ℕ ↦ (Int.fib ((n : ℤ) * d + h) : ℝ) * z ^ n)
      (((Int.fib h : ℝ) + (-1 : ℝ) ^ h * z * (Int.fib (d - h) : ℝ)) /
        (1 - z * (Int.lucas d : ℝ) + (-1 : ℝ) ^ d * z ^ 2)) := by
  have hφ0 := goldenRatio_ne_zero'
  have hψ0 := goldenConj_ne_zero'
  have hsqrt : Real.sqrt 5 ≠ 0 := by positivity
  have hcomb := binet_combo_hasSum_real d h z (1 / Real.sqrt 5) (-1 / Real.sqrt 5) hzφ hzψ
  have hterm :
      (fun n : ℕ ↦
        (1 / Real.sqrt 5 * Real.goldenRatio ^ ((n : ℤ) * d + h) +
          -1 / Real.sqrt 5 * Real.goldenConj ^ ((n : ℤ) * d + h)) * z ^ n) =
      (fun n : ℕ ↦ (Int.fib ((n : ℤ) * d + h) : ℝ) * z ^ n) := by
    ext n
    congr 1
    rw [Real.coe_intFib_eq]
    ring
  rw [hterm] at hcomb
  have h1φ := one_sub_z_mul_goldenRatio_ne_zero hzφ
  have h1ψ := one_sub_z_mul_goldenConj_ne_zero hzψ
  have hval :
      1 / Real.sqrt 5 * Real.goldenRatio ^ h * (1 - z * Real.goldenRatio ^ d)⁻¹ +
        -1 / Real.sqrt 5 * Real.goldenConj ^ h * (1 - z * Real.goldenConj ^ d)⁻¹ =
      ((Int.fib h : ℝ) + (-1 : ℝ) ^ h * z * (Int.fib (d - h) : ℝ)) /
        (1 - z * (Int.lucas d : ℝ) + (-1 : ℝ) ^ d * z ^ 2) := by
    rw [Real.coe_intFib_eq, Real.coe_intFib_eq, binet_lucas_real,
      neg_one_zpow_eq_golden_mul h, neg_one_zpow_eq_golden_mul d]
    have hφ_sub : Real.goldenRatio ^ (d - h) = Real.goldenRatio ^ d * (Real.goldenRatio ^ h)⁻¹ := by
      rw [sub_eq_add_neg, zpow_add₀ hφ0, zpow_neg]
    have hψ_sub : Real.goldenConj ^ (d - h) = Real.goldenConj ^ d * (Real.goldenConj ^ h)⁻¹ := by
      rw [sub_eq_add_neg, zpow_add₀ hψ0, zpow_neg]
    rw [hφ_sub, hψ_sub]
    have hφh : Real.goldenRatio ^ h ≠ 0 := zpow_ne_zero h hφ0
    have hψh : Real.goldenConj ^ h ≠ 0 := zpow_ne_zero h hψ0
    have hden' : (1 - z * Real.goldenRatio ^ d) * (1 - z * Real.goldenConj ^ d) ≠ 0 :=
      mul_ne_zero h1φ h1ψ
    have hden_eq : 1 - z * (Real.goldenRatio ^ d + Real.goldenConj ^ d) +
        Real.goldenRatio ^ d * Real.goldenConj ^ d * z ^ 2 =
        (1 - z * Real.goldenRatio ^ d) * (1 - z * Real.goldenConj ^ d) := by ring
    rw [hden_eq]
    field_simp [hsqrt, hφh, hψh, h1φ, h1ψ]
    ring
  rwa [hval] at hcomb

/-- Analytic `HasSum` formula for `\sum_{n \ge 0} F_{2n} z^n = z / (1 - 3 z + z^2)` over `ℝ`
whenever `|z * φ ^ 2| < 1` and `|z * ψ ^ 2| < 1`. -/
theorem fib_two_mul_hasSum_real (z : ℝ)
    (hzφ : |z * Real.goldenRatio ^ (2 : ℤ)| < 1)
    (hzψ : |z * Real.goldenConj ^ (2 : ℤ)| < 1) :
    HasSum (fun n : ℕ ↦ (Int.fib (2 * n) : ℝ) * z ^ n) (z / (1 - 3 * z + z ^ 2)) := by
  have h := fib_residue_hasSum_real 2 0 z hzφ hzψ
  have hterm : (fun n : ℕ ↦ (Int.fib ((n : ℤ) * 2 + 0) : ℝ) * z ^ n) =
      (fun n : ℕ ↦ (Int.fib (2 * n) : ℝ) * z ^ n) := by
    ext n
    congr 3
    ring
  have hf0 : Int.fib 0 = 0 := by simp
  have hf2 : Int.fib (2 - 0) = 1 := by simp
  have hl2 : Int.lucas 2 = 3 := Int.lucas_two
  rw [hterm, hf0, hf2, hl2] at h
  norm_num at h
  have hsum_eq : (z / (1 - z * 3 + z ^ 2)) = (z / (1 - 3 * z + z ^ 2)) := by ring
  rwa [hsum_eq] at h

/-! ### Lucas residue-class generating functions -/

private lemma int_lucas_residue_one (d h : ℤ) :
    Int.lucas (d + h) - Int.lucas d * Int.lucas h =
      ((-1 : ℤˣ) ^ (h - 1)).val * Int.lucas (d - h) := by
  apply Int.cast_injective (α := ℝ)
  push_cast
  rw [binet_lucas_real, binet_lucas_real, binet_lucas_real, binet_lucas_real,
    int_unit_neg_one_zpow_cast_real]
  have hφ0 := goldenRatio_ne_zero'
  have hψ0 := goldenConj_ne_zero'
  have hprod : (-1 : ℝ) ^ (h - 1) = -(Real.goldenRatio ^ h * Real.goldenConj ^ h) := by
    have hh : h = (h - 1) + 1 := by ring
    have hmul : (-1 : ℝ) ^ h = Real.goldenRatio ^ h * Real.goldenConj ^ h :=
      neg_one_zpow_eq_golden_mul h
    conv_rhs => rw [← hmul, hh, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]
    ring
  have hφ_sub : Real.goldenRatio ^ (d - h) = Real.goldenRatio ^ d * (Real.goldenRatio ^ h)⁻¹ := by
    rw [sub_eq_add_neg, zpow_add₀ hφ0, zpow_neg]
  have hψ_sub : Real.goldenConj ^ (d - h) = Real.goldenConj ^ d * (Real.goldenConj ^ h)⁻¹ := by
    rw [sub_eq_add_neg, zpow_add₀ hψ0, zpow_neg]
  rw [zpow_add₀ hφ0, zpow_add₀ hψ0, hprod, hφ_sub, hψ_sub]
  have hφh : Real.goldenRatio ^ h ≠ 0 := zpow_ne_zero h hφ0
  have hψh : Real.goldenConj ^ h ≠ 0 := zpow_ne_zero h hψ0
  field_simp [hφh, hψh]
  ring

private lemma int_lucas_residue_step (d h : ℤ) (n : ℕ) :
    Int.lucas (((n + 2 : ℕ) : ℤ) * d + h) -
      Int.lucas d * Int.lucas (((n + 1 : ℕ) : ℤ) * d + h) +
      ((-1 : ℤˣ) ^ d).val * Int.lucas ((n : ℤ) * d + h) = 0 := by
  apply Int.cast_injective (α := ℝ)
  push_cast
  have hφ := zpow_step_zero goldenRatio_ne_zero' n d h (goldenRatio_zpow_quadratic d)
  have hψ := zpow_step_zero goldenConj_ne_zero' n d h (goldenConj_zpow_quadratic d)
  rw [binet_lucas_real] at hφ hψ
  rw [binet_lucas_real, binet_lucas_real, binet_lucas_real, binet_lucas_real,
    int_unit_neg_one_zpow_cast_real]
  linarith

/-- Cleared-denominator generating function for Lucas numbers along residue classes in
`PowerSeries R`:
`(1 - L_d Z + (-1)^d Z^2) \sum_{n \ge 0} L_{nd+h} Z^n = L_h + (-1)^{h-1} L_{d-h} Z`. -/
theorem lucas_residue_generating_mul (R : Type*) [CommRing R] (d h : ℤ) :
    (1 - PowerSeries.C (Int.lucas d : R) * PowerSeries.X +
        PowerSeries.C (((-1 : Rˣ) ^ d : Rˣ) : R) * PowerSeries.X ^ 2) *
      PowerSeries.mk (fun n : ℕ ↦ (Int.lucas ((n : ℤ) * d + h) : R)) =
    PowerSeries.C (Int.lucas h : R) +
      PowerSeries.C ((((-1 : Rˣ) ^ (h - 1) : Rˣ) : R) * (Int.lucas (d - h) : R)) *
        PowerSeries.X := by
  have hbase := residue_generating_mul_of_step R Int.lucas d h
    (((-1 : ℤˣ) ^ (h - 1)).val * Int.lucas (d - h))
    (int_lucas_residue_one d h) (int_lucas_residue_step d h)
  have hcast : (((((-1 : ℤˣ) ^ (h - 1)).val * Int.lucas (d - h) : ℤ) : R)) =
      ((((-1 : Rˣ) ^ (h - 1) : Rˣ) : R) * (Int.lucas (d - h) : R)) := by
    push_cast
    rw [unit_neg_one_zpow_cast R (h - 1)]
  rwa [hcast] at hbase

/-- Rational unit-inverse form of the Lucas residue-class generating function in `PowerSeries R`. -/
theorem lucas_residue_generating_eq_mul_inv (R : Type*) [CommRing R] (d h : ℤ)
    (u : (PowerSeries R)ˣ)
    (hu : (u : PowerSeries R) =
      1 - PowerSeries.C (Int.lucas d : R) * PowerSeries.X +
        PowerSeries.C (((-1 : Rˣ) ^ d : Rˣ) : R) * PowerSeries.X ^ 2) :
    PowerSeries.mk (fun n : ℕ ↦ (Int.lucas ((n : ℤ) * d + h) : R)) =
      (PowerSeries.C (Int.lucas h : R) +
        PowerSeries.C ((((-1 : Rˣ) ^ (h - 1) : Rˣ) : R) * (Int.lucas (d - h) : R)) *
          PowerSeries.X) *
        (↑u⁻¹ : PowerSeries R) :=
  residue_generating_eq_mul_inv_of_mul R _ _ _ u hu (lucas_residue_generating_mul R d h)

/-- Rational `Ring.inverse` form of the Lucas residue-class generating function in
`PowerSeries R` over any commutative ring `R`. -/
theorem lucas_residue_generating_eq_mul_ringInverse (R : Type*) [CommRing R] (d h : ℤ) :
    PowerSeries.mk (fun n : ℕ ↦ (Int.lucas ((n : ℤ) * d + h) : R)) =
      (PowerSeries.C (Int.lucas h : R) +
        PowerSeries.C ((((-1 : Rˣ) ^ (h - 1) : Rˣ) : R) * (Int.lucas (d - h) : R)) *
          PowerSeries.X) *
        Ring.inverse (1 - PowerSeries.C (Int.lucas d : R) * PowerSeries.X +
          PowerSeries.C (((-1 : Rˣ) ^ d : Rˣ) : R) * PowerSeries.X ^ 2) :=
  residue_generating_eq_mul_ringInverse_of_mul R d _ _ (lucas_residue_generating_mul R d h)

/-- Rational `PowerSeries.inv` form of the Lucas residue-class generating function in
`PowerSeries K` over any field `K`. -/
theorem lucas_residue_generating_eq_mul_powerSeriesInv (K : Type*) [Field K] (d h : ℤ) :
    PowerSeries.mk (fun n : ℕ ↦ (Int.lucas ((n : ℤ) * d + h) : K)) =
      (PowerSeries.C (Int.lucas h : K) +
        PowerSeries.C ((-1 : K) ^ (h - 1) * (Int.lucas (d - h) : K)) * PowerSeries.X) *
        (1 - PowerSeries.C (Int.lucas d : K) * PowerSeries.X +
          PowerSeries.C ((-1 : K) ^ d) * PowerSeries.X ^ 2)⁻¹ := by
  have hmul := lucas_residue_generating_mul K d h
  rw [unit_neg_one_zpow_eq_zpow K d, unit_neg_one_zpow_eq_zpow K (h - 1)] at hmul
  exact residue_generating_eq_mul_powerSeriesInv_of_mul K d _ _ hmul

/-! ### Analytic convergence and `HasSum` for Lucas residue classes over `ℝ` -/

/-- Absolute summability of `\sum_{n \ge 0} L_{nd+h} z^n` over `ℝ` whenever
`|z * φ^d| < 1` and `|z * ψ^d| < 1`. -/
theorem lucas_residue_summable_norm_real (d h : ℤ) (z : ℝ)
    (hzφ : |z * Real.goldenRatio ^ d| < 1)
    (hzψ : |z * Real.goldenConj ^ d| < 1) :
    Summable (fun n : ℕ ↦ ‖(Int.lucas ((n : ℤ) * d + h) : ℝ) * z ^ n‖) := by
  have hsum := binet_combo_summable_norm_real d h z 1 1 hzφ hzψ
  have hterm :
      (fun n : ℕ ↦
        ‖(1 * Real.goldenRatio ^ ((n : ℤ) * d + h) +
          1 * Real.goldenConj ^ ((n : ℤ) * d + h)) * z ^ n‖) =
      (fun n : ℕ ↦ ‖(Int.lucas ((n : ℤ) * d + h) : ℝ) * z ^ n‖) := by
    ext n
    congr 2
    rw [binet_lucas_real]
    ring
  rwa [hterm] at hsum

/-- Analytic `HasSum` formula for `\sum_{n \ge 0} L_{nd+h} z^n` over `ℝ` within the radius of
convergence `|z * φ ^ d| < 1` and `|z * ψ ^ d| < 1`. -/
theorem lucas_residue_hasSum_real (d h : ℤ) (z : ℝ)
    (hzφ : |z * Real.goldenRatio ^ d| < 1)
    (hzψ : |z * Real.goldenConj ^ d| < 1) :
    HasSum (fun n : ℕ ↦ (Int.lucas ((n : ℤ) * d + h) : ℝ) * z ^ n)
      (((Int.lucas h : ℝ) + (-1 : ℝ) ^ (h - 1) * z * (Int.lucas (d - h) : ℝ)) /
        (1 - z * (Int.lucas d : ℝ) + (-1 : ℝ) ^ d * z ^ 2)) := by
  have hφ0 := goldenRatio_ne_zero'
  have hψ0 := goldenConj_ne_zero'
  have hcomb := binet_combo_hasSum_real d h z 1 1 hzφ hzψ
  have hterm :
      (fun n : ℕ ↦
        (1 * Real.goldenRatio ^ ((n : ℤ) * d + h) +
          1 * Real.goldenConj ^ ((n : ℤ) * d + h)) * z ^ n) =
      (fun n : ℕ ↦ (Int.lucas ((n : ℤ) * d + h) : ℝ) * z ^ n) := by
    ext n
    congr 1
    rw [binet_lucas_real]
    ring
  rw [hterm] at hcomb
  have h1φ := one_sub_z_mul_goldenRatio_ne_zero hzφ
  have h1ψ := one_sub_z_mul_goldenConj_ne_zero hzψ
  have hprod : (-1 : ℝ) ^ (h - 1) = -(Real.goldenRatio ^ h * Real.goldenConj ^ h) := by
    have hh : h = (h - 1) + 1 := by ring
    have hmul : (-1 : ℝ) ^ h = Real.goldenRatio ^ h * Real.goldenConj ^ h :=
      neg_one_zpow_eq_golden_mul h
    conv_rhs => rw [← hmul, hh, zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), zpow_one]
    ring
  have hval :
      (1 * Real.goldenRatio ^ h) * (1 - z * Real.goldenRatio ^ d)⁻¹ +
        (1 * Real.goldenConj ^ h) * (1 - z * Real.goldenConj ^ d)⁻¹ =
      ((Int.lucas h : ℝ) + (-1 : ℝ) ^ (h - 1) * z * (Int.lucas (d - h) : ℝ)) /
        (1 - z * (Int.lucas d : ℝ) + (-1 : ℝ) ^ d * z ^ 2) := by
    rw [binet_lucas_real h, binet_lucas_real (d - h), binet_lucas_real d,
      hprod, neg_one_zpow_eq_golden_mul d]
    have hφ_sub : Real.goldenRatio ^ (d - h) = Real.goldenRatio ^ d * (Real.goldenRatio ^ h)⁻¹ := by
      rw [sub_eq_add_neg, zpow_add₀ hφ0, zpow_neg]
    have hψ_sub : Real.goldenConj ^ (d - h) = Real.goldenConj ^ d * (Real.goldenConj ^ h)⁻¹ := by
      rw [sub_eq_add_neg, zpow_add₀ hψ0, zpow_neg]
    rw [hφ_sub, hψ_sub]
    have hφh : Real.goldenRatio ^ h ≠ 0 := zpow_ne_zero h hφ0
    have hψh : Real.goldenConj ^ h ≠ 0 := zpow_ne_zero h hψ0
    have hden' : (1 - z * Real.goldenRatio ^ d) * (1 - z * Real.goldenConj ^ d) ≠ 0 :=
      mul_ne_zero h1φ h1ψ
    have hden_eq : 1 - z * (Real.goldenRatio ^ d + Real.goldenConj ^ d) +
        Real.goldenRatio ^ d * Real.goldenConj ^ d * z ^ 2 =
        (1 - z * Real.goldenRatio ^ d) * (1 - z * Real.goldenConj ^ d) := by ring
    rw [hden_eq]
    field_simp [hφh, hψh, h1φ, h1ψ]
    ring
  rwa [hval] at hcomb

end

end Papers.arxiv_2603_15718
