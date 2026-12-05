module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wadim Zudilin, "A supercongruence fantasy on
   Fibonacci and Lucas (after Guillera)", arXiv:2602.06679 (v1),
   https://arxiv.org/abs/2602.06679v1. Original paper copyright (c) 2026 Wadim Zudilin, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4 (licensed under Apache-2.0); no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Papers.arxiv_2602_06679.SequencesAndRecurrences
import PaperLib.Algebra.LinearRecurrence.GeneratingFunction
import Mathlib.Analysis.SpecificLimits.Normed
import TauCeti.Topology.Algebra.InfiniteSum.LinearRecurrence

/-!
# Formal and Analytic Ordinary Generating Functions

This module formalizes all eight formal `PowerSeries ℚ` ordinary generating functions (both
cleared-denominator polynomial identities and rational power series formulas) and all eight analytic
`ℝ` ordinary generating functions (`HasSum` and `tsum` evaluations on their open disks of
convergence) for the Fibonacci, Lucas, rarefied `8n` and `15n`, and Pell--Lucas companion
sequences from Wadim Zudilin, *A supercongruence fantasy on Fibonacci and Lucas (after Guillera)*,
`arXiv:2602.06679v1`, using standard Lean axioms.

## Main declarations

* Formal `PowerSeries ℚ` generating functions:
  `mul_powerSeries_fib`, `powerSeries_fib`, `mul_powerSeries_lucas`, `powerSeries_lucas`,
  `mul_powerSeries_fib_eight_mul`, `powerSeries_fib_eight_mul`,
  `mul_powerSeries_lucas_eight_mul`, `powerSeries_lucas_eight_mul`,
  `mul_powerSeries_fib_fifteen_mul`, `powerSeries_fib_fifteen_mul`,
  `mul_powerSeries_lucas_fifteen_mul`, `powerSeries_lucas_fifteen_mul`,
  `mul_powerSeries_zudilinU`, `powerSeries_zudilinU`,
  `mul_powerSeries_zudilinV`, `powerSeries_zudilinV`.
* Analytic `ℝ` generating functions (`HasSum` and `tsum`):
  `hasSum_fib_mul_pow`, `tsum_fib_mul_pow`, `hasSum_lucas_mul_pow`, `tsum_lucas_mul_pow`,
  `hasSum_fib_eight_mul_pow`, `tsum_fib_eight_mul_pow`,
  `hasSum_lucas_eight_mul_pow`, `tsum_lucas_eight_mul_pow`,
  `hasSum_fib_fifteen_mul_pow`, `tsum_fib_fifteen_mul_pow`,
  `hasSum_lucas_fifteen_mul_pow`, `tsum_lucas_fifteen_mul_pow`,
  `hasSum_zudilinU_mul_pow`, `tsum_zudilinU_mul_pow`,
  `hasSum_zudilinV_mul_pow`, `tsum_zudilinV_mul_pow`.

## Source correspondence

* `2026-02-05_fibolucas.tex` (`arXiv:2602.06679v1`):
  * Lines 71--76: `powerSeries_fib`, `powerSeries_lucas`, `hasSum_fib_mul_pow`,
    `hasSum_lucas_mul_pow`.
  * Lines 145--156: `powerSeries_fib_eight_mul`, `powerSeries_lucas_eight_mul`,
    `powerSeries_fib_fifteen_mul`, `powerSeries_lucas_fifteen_mul`,
    `hasSum_fib_eight_mul_pow`, `hasSum_lucas_eight_mul_pow`, `hasSum_fib_fifteen_mul_pow`,
    `hasSum_lucas_fifteen_mul_pow`.
  * Lines 176--186: `powerSeries_zudilinU`, `powerSeries_zudilinV`, `hasSum_zudilinU_mul_pow`,
    `hasSum_zudilinV_mul_pow`.
-/

public section

namespace Papers.arxiv_2602_06679

/-! ### 1. Formal `PowerSeries ℚ` ordinary generating functions -/

section PowerSeriesOGF

open scoped PowerSeries

private lemma isSolution_orderTwo_intCast {R : Type*} [CommRing R] {p q : ℤ} {u : ℕ → ℤ}
    (hu : (LinearRecurrence.orderTwo p q).IsSolution u) :
    (LinearRecurrence.orderTwo (p : R) (q : R)).IsSolution (fun n ↦ (u n : R)) := by
  rw [LinearRecurrence.isSolution_orderTwo_iff] at hu ⊢
  exact fun n ↦ by simpa only [Int.cast_sub, Int.cast_mul] using congrArg (Int.cast (R := R)) (hu n)

private lemma denomPoly_orderTwo {R : Type*} [CommRing R] (p q : R) :
    (LinearRecurrence.orderTwo p q).denomPoly =
      1 - Polynomial.C p * Polynomial.X + Polynomial.C q * Polynomial.X ^ 2 := by
  ext k
  rcases k with _ | _ | _ | k
  · simp
  · rw [LinearRecurrence.denomPoly_coeff_of_pos _ Nat.zero_lt_one (by simp)]
    have hidx : (⟨(LinearRecurrence.orderTwo p q).order - 1, by simp⟩ :
        Fin (LinearRecurrence.orderTwo p q).order) = 1 := by ext; simp
    rw [hidx, LinearRecurrence.orderTwo_coeffs_one]; simp [Polynomial.coeff_one]
  · rw [LinearRecurrence.denomPoly_coeff_of_pos _ Nat.zero_lt_two (by simp)]
    have hidx : (⟨(LinearRecurrence.orderTwo p q).order - 2, by simp⟩ :
        Fin (LinearRecurrence.orderTwo p q).order) = 0 := by ext; simp
    rw [hidx, LinearRecurrence.orderTwo_coeffs_zero]; simp [Polynomial.coeff_one]
  · rw [LinearRecurrence.denomPoly_coeff_of_gt _ (by simp)]; simp [Polynomial.coeff_one]

private lemma coe_denomPoly_orderTwo {R : Type*} [CommRing R] (p q : R) :
    ((LinearRecurrence.orderTwo p q).denomPoly : R⟦X⟧) =
      1 - PowerSeries.C p * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2 := by
  rw [denomPoly_orderTwo]
  simp [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow]

private lemma coe_numeratorPoly_orderTwo {R : Type*} [CommRing R] (p q : R) (u : ℕ → R) :
    ((LinearRecurrence.orderTwo p q).numeratorPoly u : R⟦X⟧) =
      PowerSeries.C (u 0) + PowerSeries.C (u 1 - p * u 0) * PowerSeries.X := by
  have hpoly : (LinearRecurrence.orderTwo p q).numeratorPoly u =
      Polynomial.C (u 0) + Polynomial.C (u 1 - p * u 0) * Polynomial.X := by
    ext m
    rcases m with _ | _ | m
    · rw [LinearRecurrence.coeff_numeratorPoly_of_lt _ u (by simp), coe_denomPoly_orderTwo]
      simp [sub_mul, add_mul]
    · rw [LinearRecurrence.coeff_numeratorPoly_of_lt _ u (by simp), coe_denomPoly_orderTwo]
      have h1 : (1 - PowerSeries.C p * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2) *
          PowerSeries.mk u =
          PowerSeries.mk u - PowerSeries.C p * (PowerSeries.X * PowerSeries.mk u) +
            PowerSeries.C q * (PowerSeries.X * (PowerSeries.X * PowerSeries.mk u)) := by ring
      rw [h1, map_add, map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul, mul_zero, add_zero]
      simp
    · rw [LinearRecurrence.coeff_numeratorPoly_of_le _ u (by simp)]; simp
  rw [hpoly]; simp [Polynomial.coe_add, Polynomial.coe_mul]

private lemma orderTwo_powerSeries_eq {p q : ℤ} {u : ℕ → ℤ}
    (hu : (LinearRecurrence.orderTwo p q).IsSolution u) :
    ((1 - PowerSeries.C (p : ℚ) * PowerSeries.X + PowerSeries.C (q : ℚ) * PowerSeries.X ^ 2) *
        PowerSeries.mk (fun n : ℕ ↦ (u n : ℚ)) =
      PowerSeries.C (u 0 : ℚ) + PowerSeries.C ((u 1 : ℚ) - (p : ℚ) * (u 0 : ℚ)) *
        PowerSeries.X) ∧
    (PowerSeries.mk (fun n : ℕ ↦ (u n : ℚ)) =
      (PowerSeries.C (u 0 : ℚ) + PowerSeries.C ((u 1 : ℚ) - (p : ℚ) * (u 0 : ℚ)) *
        PowerSeries.X) *
      (1 - PowerSeries.C (p : ℚ) * PowerSeries.X +
        PowerSeries.C (q : ℚ) * PowerSeries.X ^ 2)⁻¹) := by
  have huq := isSolution_orderTwo_intCast (R := ℚ) hu
  let E := LinearRecurrence.orderTwo (p : ℚ) (q : ℚ)
  have hmul := (E.isSolution_iff_coe_denomPoly_mul_mk_eq_coe_numeratorPoly
    (fun n ↦ (u n : ℚ))).mp huq
  rw [coe_denomPoly_orderTwo, coe_numeratorPoly_orderTwo] at hmul
  have hconst : PowerSeries.constantCoeff
      (1 - PowerSeries.C (p : ℚ) * PowerSeries.X +
        PowerSeries.C (q : ℚ) * PowerSeries.X ^ 2) ≠ 0 := by simp
  exact ⟨hmul, (PowerSeries.eq_mul_inv_iff_mul_eq hconst).mpr (by rw [mul_comm]; exact hmul)⟩

section
open PowerSeries

/-- Cleared-denominator formal power series identity for `F_n` in `PowerSeries ℚ`. -/
theorem mul_powerSeries_fib :
    (1 - X - X ^ 2) * mk (fun n : ℕ ↦ (Nat.fib n : ℚ)) = X := by
  simpa [sub_eq_add_neg] using (orderTwo_powerSeries_eq isSolution_orderTwo_fib).1

/-- Rational formal power series generating function for `F_n` in `PowerSeries ℚ`. -/
theorem powerSeries_fib :
    mk (fun n : ℕ ↦ (Nat.fib n : ℚ)) = X * (1 - X - X ^ 2)⁻¹ := by
  simpa [sub_eq_add_neg] using (orderTwo_powerSeries_eq isSolution_orderTwo_fib).2

/-- Cleared-denominator formal power series identity for `L_n` in `PowerSeries ℚ`. -/
theorem mul_powerSeries_lucas :
    (1 - X - X ^ 2) * mk (fun n : ℕ ↦ (Nat.lucas n : ℚ)) = 2 - X := by
  have h := (orderTwo_powerSeries_eq isSolution_orderTwo_lucas).1
  norm_num [map_ofNat] at h; simpa [sub_eq_add_neg] using h

/-- Rational formal power series generating function for `L_n` in `PowerSeries ℚ`. -/
theorem powerSeries_lucas :
    mk (fun n : ℕ ↦ (Nat.lucas n : ℚ)) = (2 - X) * (1 - X - X ^ 2)⁻¹ := by
  have h := (orderTwo_powerSeries_eq isSolution_orderTwo_lucas).2
  norm_num [map_ofNat] at h; simpa [sub_eq_add_neg] using h

/-- Cleared-denominator formal power series identity for `F_{8n}` in `PowerSeries ℚ`. -/
theorem mul_powerSeries_fib_eight_mul :
    (1 - 47 * X + X ^ 2) * mk (fun n : ℕ ↦ (Nat.fib (8 * n) : ℚ)) = 21 * X := by
  have h := (orderTwo_powerSeries_eq isSolution_orderTwo_fib_eight_mul).1
  rw [mul_one, fib_eight] at h; simpa [map_ofNat] using h

/-- Rational formal power series generating function for `F_{8n}` in `PowerSeries ℚ`. -/
theorem powerSeries_fib_eight_mul :
    mk (fun n : ℕ ↦ (Nat.fib (8 * n) : ℚ)) = 21 * X * (1 - 47 * X + X ^ 2)⁻¹ := by
  have h := (orderTwo_powerSeries_eq isSolution_orderTwo_fib_eight_mul).2
  rw [mul_one, fib_eight] at h; simpa [map_ofNat] using h

/-- Cleared-denominator formal power series identity for `L_{8n}` in `PowerSeries ℚ`. -/
theorem mul_powerSeries_lucas_eight_mul :
    (1 - 47 * X + X ^ 2) * mk (fun n : ℕ ↦ (Nat.lucas (8 * n) : ℚ)) = 2 - 47 * X := by
  have h := (orderTwo_powerSeries_eq isSolution_orderTwo_lucas_eight_mul).1
  rw [mul_one, lucas_eight] at h; norm_num [map_ofNat] at h; simpa [sub_eq_add_neg] using h

/-- Rational formal power series generating function for `L_{8n}` in `PowerSeries ℚ`. -/
theorem powerSeries_lucas_eight_mul :
    mk (fun n : ℕ ↦ (Nat.lucas (8 * n) : ℚ)) = (2 - 47 * X) * (1 - 47 * X + X ^ 2)⁻¹ := by
  have h := (orderTwo_powerSeries_eq isSolution_orderTwo_lucas_eight_mul).2
  rw [mul_one, lucas_eight] at h; norm_num [map_ofNat] at h; simpa [sub_eq_add_neg] using h

/-- Cleared-denominator formal power series identity for `F_{15n}` in `PowerSeries ℚ`. -/
theorem mul_powerSeries_fib_fifteen_mul :
    (1 - 1364 * X - X ^ 2) * mk (fun n : ℕ ↦ (Nat.fib (15 * n) : ℚ)) = 610 * X := by
  have h := (orderTwo_powerSeries_eq isSolution_orderTwo_fib_fifteen_mul).1
  rw [mul_one, fib_fifteen] at h; simpa [map_ofNat, sub_eq_add_neg] using h

/-- Rational formal power series generating function for `F_{15n}` in `PowerSeries ℚ`. -/
theorem powerSeries_fib_fifteen_mul :
    mk (fun n : ℕ ↦ (Nat.fib (15 * n) : ℚ)) = 610 * X * (1 - 1364 * X - X ^ 2)⁻¹ := by
  have h := (orderTwo_powerSeries_eq isSolution_orderTwo_fib_fifteen_mul).2
  rw [mul_one, fib_fifteen] at h; simpa [map_ofNat, sub_eq_add_neg] using h

/-- Cleared-denominator formal power series identity for `L_{15n}` in `PowerSeries ℚ`. -/
theorem mul_powerSeries_lucas_fifteen_mul :
    (1 - 1364 * X - X ^ 2) * mk (fun n : ℕ ↦ (Nat.lucas (15 * n) : ℚ)) = 2 - 1364 * X := by
  have h := (orderTwo_powerSeries_eq isSolution_orderTwo_lucas_fifteen_mul).1
  rw [mul_one, lucas_fifteen] at h; norm_num [map_ofNat] at h; simpa [sub_eq_add_neg] using h

/-- Rational formal power series generating function for `L_{15n}` in `PowerSeries ℚ`. -/
theorem powerSeries_lucas_fifteen_mul :
    mk (fun n : ℕ ↦ (Nat.lucas (15 * n) : ℚ)) = (2 - 1364 * X) * (1 - 1364 * X - X ^ 2)⁻¹ := by
  have h := (orderTwo_powerSeries_eq isSolution_orderTwo_lucas_fifteen_mul).2
  rw [mul_one, lucas_fifteen] at h; norm_num [map_ofNat] at h; simpa [sub_eq_add_neg] using h

/-- Cleared-denominator formal power series identity for `U_n` in `PowerSeries ℚ`. -/
theorem mul_powerSeries_zudilinU :
    (1 - 98 * X + X ^ 2) * mk (fun n : ℕ ↦ (zudilinU n : ℚ)) = X := by
  simpa [map_ofNat] using (orderTwo_powerSeries_eq isSolution_orderTwo_zudilinU).1

/-- Rational formal power series generating function for `U_n` in `PowerSeries ℚ`. -/
theorem powerSeries_zudilinU :
    mk (fun n : ℕ ↦ (zudilinU n : ℚ)) = X * (1 - 98 * X + X ^ 2)⁻¹ := by
  simpa [map_ofNat] using (orderTwo_powerSeries_eq isSolution_orderTwo_zudilinU).2

/-- Cleared-denominator formal power series identity for `V_n` in `PowerSeries ℚ`. -/
theorem mul_powerSeries_zudilinV :
    (1 - 98 * X + X ^ 2) * mk (fun n : ℕ ↦ (zudilinV n : ℚ)) = 1 - 49 * X := by
  have h := (orderTwo_powerSeries_eq isSolution_orderTwo_zudilinV).1
  norm_num [map_ofNat] at h; simpa [sub_eq_add_neg] using h

/-- Rational formal power series generating function for `V_n` in `PowerSeries ℚ`. -/
theorem powerSeries_zudilinV :
    mk (fun n : ℕ ↦ (zudilinV n : ℚ)) = (1 - 49 * X) * (1 - 98 * X + X ^ 2)⁻¹ := by
  have h := (orderTwo_powerSeries_eq isSolution_orderTwo_zudilinV).2
  norm_num [map_ofNat] at h; simpa [sub_eq_add_neg] using h

end

end PowerSeriesOGF

/-! ### 2. Analytic `ℝ` ordinary generating functions -/

section AnalyticOGF

private lemma hasSum_of_orderTwo_binet {p q : ℤ} {u : ℕ → ℤ}
    (hu : (LinearRecurrence.orderTwo p q).IsSolution u)
    {α β c₁ c₂ t : ℝ} (hα : 0 < α) (hβα : |β| ≤ α)
    (hsum : α + β = (p : ℝ)) (hmul : α * β = (q : ℝ))
    (hbinet : ∀ n : ℕ, (u n : ℝ) = c₁ * α ^ n + c₂ * β ^ n) (ht : |t| < 1 / α) :
    HasSum (fun n : ℕ ↦ (u n : ℝ) * t ^ n)
      (((u 0 : ℝ) + ((u 1 : ℝ) - (p : ℝ) * (u 0 : ℝ)) * t) /
        (1 - (p : ℝ) * t + (q : ℝ) * t ^ 2)) := by
  have hαt : |α * t| < 1 := by
    rw [abs_mul, abs_of_pos hα]
    exact (mul_lt_mul_of_pos_left ht hα).trans_eq (mul_one_div_cancel hα.ne')
  have hβt : |β * t| < 1 := by
    calc |β * t| = |β| * |t| := abs_mul β t
      _ ≤ α * |t| := mul_le_mul_of_nonneg_right hβα (abs_nonneg t)
      _ = |α * t| := by rw [abs_mul, abs_of_pos hα]
      _ < 1 := hαt
  have hsumm : Summable (fun n : ℕ ↦ (u n : ℝ) * t ^ n) :=
    ((((hasSum_geometric_of_abs_lt_one hαt).mul_left c₁).summable).add
      (((hasSum_geometric_of_abs_lt_one hβt).mul_left c₂).summable)).congr
        fun n ↦ by rw [hbinet n, mul_pow, mul_pow]; ring
  have hhs := hsumm.hasSum
  have hd : ∀ r : ℕ, (u (r + 2) : ℝ) * t ^ (r + 2) =
      ((p : ℝ) * t) * ((u (r + 1) : ℝ) * t ^ (r + 1)) -
        ((q : ℝ) * t ^ 2) * ((u r : ℝ) * t ^ r) := fun r ↦ by
    have hur := congrArg (Int.cast (R := ℝ))
      ((LinearRecurrence.isSolution_orderTwo_iff p q).mp hu r)
    push_cast at hur; rw [hur]; ring
  have hlin := hhs.one_sub_add_mul_eq_of_linearRec₂ (D := (p : ℝ) * t) (S := (q : ℝ) * t ^ 2) hd
  have hden_ne : 1 - (p : ℝ) * t + (q : ℝ) * t ^ 2 ≠ 0 := by
    rw [show 1 - (p : ℝ) * t + (q : ℝ) * t ^ 2 = (1 - α * t) * (1 - β * t) by
      rw [← hsum, ← hmul]; ring]
    exact mul_ne_zero (by linarith [(abs_lt.mp hαt).2]) (by linarith [(abs_lt.mp hβt).2])
  have htsum : (∑' n : ℕ, (u n : ℝ) * t ^ n) =
      ((u 0 : ℝ) + ((u 1 : ℝ) - (p : ℝ) * (u 0 : ℝ)) * t) /
        (1 - (p : ℝ) * t + (q : ℝ) * t ^ 2) := by
    rw [eq_div_iff hden_ne, mul_comm]
    simp only [pow_zero, pow_one, mul_one] at hlin
    linear_combination hlin
  rwa [htsum] at hhs

private lemma abs_goldenConj_le_goldenRatio : |Real.goldenConj| ≤ Real.goldenRatio := by
  rw [abs_of_neg Real.goldenConj_neg]
  linarith [Real.neg_one_lt_goldenConj, Real.one_lt_goldenRatio]

private lemma golden_pow_bounds (k : ℕ) :
    0 < Real.goldenRatio ^ k ∧ |Real.goldenConj ^ k| ≤ Real.goldenRatio ^ k ∧
      Real.goldenRatio ^ k + Real.goldenConj ^ k = (Nat.lucas k : ℝ) ∧
      Real.goldenRatio ^ k * Real.goldenConj ^ k = (-1 : ℝ) ^ k :=
  ⟨pow_pos Real.goldenRatio_pos k,
   (abs_pow _ _).trans_le (pow_le_pow_left₀ (abs_nonneg _) abs_goldenConj_le_goldenRatio k),
   (coe_lucas_eq k).symm,
   by rw [← mul_pow, Real.goldenRatio_mul_goldenConj]⟩

/-- Analytic ordinary generating function for `F_n` on `|t| < 1 / φ`. -/
theorem hasSum_fib_mul_pow {t : ℝ} (ht : |t| < 1 / Real.goldenRatio) :
    HasSum (fun n : ℕ ↦ (Nat.fib n : ℝ) * t ^ n) (t / (1 - t - t ^ 2)) := by
  have h := hasSum_of_orderTwo_binet isSolution_orderTwo_fib Real.goldenRatio_pos
    abs_goldenConj_le_goldenRatio (by exact_mod_cast Real.goldenRatio_add_goldenConj)
    (by exact_mod_cast Real.goldenRatio_mul_goldenConj)
    (c₁ := (Real.sqrt 5)⁻¹) (c₂ := -(Real.sqrt 5)⁻¹)
    (fun n ↦ by rw [Int.cast_natCast, Real.coe_fib_eq]; ring) ht
  convert h using 1; norm_num; ring

/-- `tsum` evaluation `∑' n, F_n t ^ n = t / (1 - t - t ^ 2)` for `|t| < 1 / φ`. -/
theorem tsum_fib_mul_pow {t : ℝ} (ht : |t| < 1 / Real.goldenRatio) :
    (∑' n : ℕ, (Nat.fib n : ℝ) * t ^ n) = t / (1 - t - t ^ 2) := (hasSum_fib_mul_pow ht).tsum_eq

/-- Analytic ordinary generating function for `L_n` on `|t| < 1 / φ`. -/
theorem hasSum_lucas_mul_pow {t : ℝ} (ht : |t| < 1 / Real.goldenRatio) :
    HasSum (fun n : ℕ ↦ (Nat.lucas n : ℝ) * t ^ n) ((2 - t) / (1 - t - t ^ 2)) := by
  have h := hasSum_of_orderTwo_binet isSolution_orderTwo_lucas Real.goldenRatio_pos
    abs_goldenConj_le_goldenRatio (by exact_mod_cast Real.goldenRatio_add_goldenConj)
    (by exact_mod_cast Real.goldenRatio_mul_goldenConj) (c₁ := 1) (c₂ := 1)
    (fun n ↦ by simpa using coe_lucas_eq n) ht
  convert h using 1; norm_num; ring

/-- `tsum` evaluation `∑' n, L_n t ^ n = (2 - t) / (1 - t - t ^ 2)` for `|t| < 1 / φ`. -/
theorem tsum_lucas_mul_pow {t : ℝ} (ht : |t| < 1 / Real.goldenRatio) :
    (∑' n : ℕ, (Nat.lucas n : ℝ) * t ^ n) = (2 - t) / (1 - t - t ^ 2) :=
  (hasSum_lucas_mul_pow ht).tsum_eq

/-- Analytic ordinary generating function for `F_{8n}` on `|t| < 1 / φ ^ 8`. -/
theorem hasSum_fib_eight_mul_pow {t : ℝ} (ht : |t| < 1 / Real.goldenRatio ^ 8) :
    HasSum (fun n : ℕ ↦ (Nat.fib (8 * n) : ℝ) * t ^ n) (21 * t / (1 - 47 * t + t ^ 2)) := by
  obtain ⟨hpos, hle, hsum, hmul⟩ := golden_pow_bounds 8
  rw [lucas_eight] at hsum
  have h := hasSum_of_orderTwo_binet isSolution_orderTwo_fib_eight_mul hpos hle
    (by norm_num at hsum ⊢; exact hsum) (by norm_num at hmul ⊢; exact hmul)
    (c₁ := (Real.sqrt 5)⁻¹) (c₂ := -(Real.sqrt 5)⁻¹)
    (fun n ↦ by rw [Int.cast_natCast, Real.coe_fib_eq, pow_mul, pow_mul]; ring) ht
  convert h using 1; rw [mul_zero, mul_one, fib_eight]; norm_num

/-- `tsum` evaluation `∑' n, F_{8n} t ^ n = 21 t / (1 - 47 t + t ^ 2)` for `|t| < 1 / φ ^ 8`. -/
theorem tsum_fib_eight_mul_pow {t : ℝ} (ht : |t| < 1 / Real.goldenRatio ^ 8) :
    (∑' n : ℕ, (Nat.fib (8 * n) : ℝ) * t ^ n) = 21 * t / (1 - 47 * t + t ^ 2) :=
  (hasSum_fib_eight_mul_pow ht).tsum_eq

/-- Analytic ordinary generating function for `L_{8n}` on `|t| < 1 / φ ^ 8`. -/
theorem hasSum_lucas_eight_mul_pow {t : ℝ} (ht : |t| < 1 / Real.goldenRatio ^ 8) :
    HasSum (fun n : ℕ ↦ (Nat.lucas (8 * n) : ℝ) * t ^ n)
      ((2 - 47 * t) / (1 - 47 * t + t ^ 2)) := by
  obtain ⟨hpos, hle, hsum, hmul⟩ := golden_pow_bounds 8
  rw [lucas_eight] at hsum
  have h := hasSum_of_orderTwo_binet isSolution_orderTwo_lucas_eight_mul hpos hle
    (by norm_num at hsum ⊢; exact hsum) (by norm_num at hmul ⊢; exact hmul) (c₁ := 1) (c₂ := 1)
    (fun n ↦ by rw [Int.cast_natCast, coe_lucas_eq, pow_mul, pow_mul]; ring) ht
  convert h using 1; rw [mul_zero, mul_one, Nat.lucas_zero, lucas_eight]; norm_num; ring

/-- `tsum` evaluation `∑' n, L_{8n} t ^ n = (2 - 47 t) / (1 - 47 t + t ^ 2)` for
`|t| < 1 / φ ^ 8`. -/
theorem tsum_lucas_eight_mul_pow {t : ℝ} (ht : |t| < 1 / Real.goldenRatio ^ 8) :
    (∑' n : ℕ, (Nat.lucas (8 * n) : ℝ) * t ^ n) = (2 - 47 * t) / (1 - 47 * t + t ^ 2) :=
  (hasSum_lucas_eight_mul_pow ht).tsum_eq

/-- Analytic ordinary generating function for `F_{15n}` on `|t| < 1 / φ ^ 15`. -/
theorem hasSum_fib_fifteen_mul_pow {t : ℝ} (ht : |t| < 1 / Real.goldenRatio ^ 15) :
    HasSum (fun n : ℕ ↦ (Nat.fib (15 * n) : ℝ) * t ^ n) (610 * t / (1 - 1364 * t - t ^ 2)) := by
  obtain ⟨hpos, hle, hsum, hmul⟩ := golden_pow_bounds 15
  rw [lucas_fifteen] at hsum
  have h := hasSum_of_orderTwo_binet isSolution_orderTwo_fib_fifteen_mul hpos hle
    (by norm_num at hsum ⊢; exact hsum) (by norm_num at hmul ⊢; exact hmul)
    (c₁ := (Real.sqrt 5)⁻¹) (c₂ := -(Real.sqrt 5)⁻¹)
    (fun n ↦ by rw [Int.cast_natCast, Real.coe_fib_eq, pow_mul, pow_mul]; ring) ht
  convert h using 1; rw [mul_zero, mul_one, fib_fifteen]; norm_num; ring

/-- `tsum` evaluation `∑' n, F_{15n} t ^ n = 610 t / (1 - 1364 t - t ^ 2)` for
`|t| < 1 / φ ^ 15`. -/
theorem tsum_fib_fifteen_mul_pow {t : ℝ} (ht : |t| < 1 / Real.goldenRatio ^ 15) :
    (∑' n : ℕ, (Nat.fib (15 * n) : ℝ) * t ^ n) = 610 * t / (1 - 1364 * t - t ^ 2) :=
  (hasSum_fib_fifteen_mul_pow ht).tsum_eq

/-- Analytic ordinary generating function for `L_{15n}` on `|t| < 1 / φ ^ 15`. -/
theorem hasSum_lucas_fifteen_mul_pow {t : ℝ} (ht : |t| < 1 / Real.goldenRatio ^ 15) :
    HasSum (fun n : ℕ ↦ (Nat.lucas (15 * n) : ℝ) * t ^ n)
      ((2 - 1364 * t) / (1 - 1364 * t - t ^ 2)) := by
  obtain ⟨hpos, hle, hsum, hmul⟩ := golden_pow_bounds 15
  rw [lucas_fifteen] at hsum
  have h := hasSum_of_orderTwo_binet isSolution_orderTwo_lucas_fifteen_mul hpos hle
    (by norm_num at hsum ⊢; exact hsum) (by norm_num at hmul ⊢; exact hmul) (c₁ := 1) (c₂ := 1)
    (fun n ↦ by rw [Int.cast_natCast, coe_lucas_eq, pow_mul, pow_mul]; ring) ht
  convert h using 1; rw [mul_zero, mul_one, Nat.lucas_zero, lucas_fifteen]; norm_num; ring

/-- `tsum` evaluation `∑' n, L_{15n} t ^ n = (2 - 1364 t) / (1 - 1364 t - t ^ 2)` for
`|t| < 1 / φ ^ 15`. -/
theorem tsum_lucas_fifteen_mul_pow {t : ℝ} (ht : |t| < 1 / Real.goldenRatio ^ 15) :
    (∑' n : ℕ, (Nat.lucas (15 * n) : ℝ) * t ^ n) = (2 - 1364 * t) / (1 - 1364 * t - t ^ 2) :=
  (hasSum_lucas_fifteen_mul_pow ht).tsum_eq

private lemma zudilin_roots_sum_mul_diff :
    ((5 + 2 * Real.sqrt 6) ^ 2 + (5 - 2 * Real.sqrt 6) ^ 2 = (98 : ℝ)) ∧
      ((5 + 2 * Real.sqrt 6) ^ 2 * (5 - 2 * Real.sqrt 6) ^ 2 = (1 : ℝ)) ∧
      ((5 + 2 * Real.sqrt 6) ^ 2 - (5 - 2 * Real.sqrt 6) ^ 2 = 40 * Real.sqrt 6) := by
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  refine ⟨by linear_combination 8 * h6, ?_, by ring⟩
  calc (5 + 2 * Real.sqrt 6) ^ 2 * (5 - 2 * Real.sqrt 6) ^ 2
      = (25 - 4 * Real.sqrt 6 ^ 2) ^ 2 := by ring
    _ = 1 := by rw [h6]; norm_num

private lemma zudilin_disc_bounds :
    0 < (5 + 2 * Real.sqrt 6) ^ 2 ∧
      |(5 - 2 * Real.sqrt 6) ^ 2| ≤ (5 + 2 * Real.sqrt 6) ^ 2 ∧
      (5 - 2 * Real.sqrt 6) ^ 2 = 1 / (5 + 2 * Real.sqrt 6) ^ 2 := by
  obtain ⟨_, hmul, _⟩ := zudilin_roots_sum_mul_diff
  have hpos : 0 < (5 + 2 * Real.sqrt 6) ^ 2 := by positivity
  have hs6_pos : 0 < Real.sqrt 6 := by positivity
  refine ⟨hpos, ?_, by rw [eq_div_iff hpos.ne', mul_comm]; exact hmul⟩
  rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [sq_nonneg (Real.sqrt 6)]

/-- Analytic ordinary generating function for `U_n` on `|t| < (5 - 2 √6) ^ 2`. -/
theorem hasSum_zudilinU_mul_pow {t : ℝ} (ht : |t| < (5 - 2 * Real.sqrt 6) ^ 2) :
    HasSum (fun n : ℕ ↦ (zudilinU n : ℝ) * t ^ n) (t / (1 - 98 * t + t ^ 2)) := by
  obtain ⟨hsum, hmul, _⟩ := zudilin_roots_sum_mul_diff
  obtain ⟨hpos, hle, hinv⟩ := zudilin_disc_bounds
  rw [hinv] at ht
  have h := hasSum_of_orderTwo_binet isSolution_orderTwo_zudilinU hpos hle
    (by exact_mod_cast hsum) (by exact_mod_cast hmul)
    (c₁ := (40 * Real.sqrt 6)⁻¹) (c₂ := -(40 * Real.sqrt 6)⁻¹)
    (fun n ↦ by rw [coe_zudilinU_eq, pow_mul, pow_mul]; ring) ht
  convert h using 1; simp

/-- `tsum` evaluation `∑' n, U_n t ^ n = t / (1 - 98 t + t ^ 2)` for `|t| < (5 - 2 √6) ^ 2`. -/
theorem tsum_zudilinU_mul_pow {t : ℝ} (ht : |t| < (5 - 2 * Real.sqrt 6) ^ 2) :
    (∑' n : ℕ, (zudilinU n : ℝ) * t ^ n) = t / (1 - 98 * t + t ^ 2) :=
  (hasSum_zudilinU_mul_pow ht).tsum_eq

/-- Analytic ordinary generating function for `V_n` on `|t| < (5 - 2 √6) ^ 2`. -/
theorem hasSum_zudilinV_mul_pow {t : ℝ} (ht : |t| < (5 - 2 * Real.sqrt 6) ^ 2) :
    HasSum (fun n : ℕ ↦ (zudilinV n : ℝ) * t ^ n) ((1 - 49 * t) / (1 - 98 * t + t ^ 2)) := by
  obtain ⟨hsum, hmul, _⟩ := zudilin_roots_sum_mul_diff
  obtain ⟨hpos, hle, hinv⟩ := zudilin_disc_bounds
  rw [hinv] at ht
  have h := hasSum_of_orderTwo_binet isSolution_orderTwo_zudilinV hpos hle
    (by exact_mod_cast hsum) (by exact_mod_cast hmul) (c₁ := 1 / 2) (c₂ := 1 / 2)
    (fun n ↦ by rw [coe_zudilinV_eq, pow_mul, pow_mul]; ring) ht
  convert h using 1; norm_num; ring

/-- `tsum` evaluation `∑' n, V_n t ^ n = (1 - 49 t) / (1 - 98 t + t ^ 2)` for
`|t| < (5 - 2 √6) ^ 2`. -/
theorem tsum_zudilinV_mul_pow {t : ℝ} (ht : |t| < (5 - 2 * Real.sqrt 6) ^ 2) :
    (∑' n : ℕ, (zudilinV n : ℝ) * t ^ n) = (1 - 49 * t) / (1 - 98 * t + t ^ 2) :=
  (hasSum_zudilinV_mul_pow ht).tsum_eq

end AnalyticOGF

end Papers.arxiv_2602_06679
