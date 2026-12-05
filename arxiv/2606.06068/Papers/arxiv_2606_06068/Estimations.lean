module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Cohen Antonir, Asaf Shapira, "An
   Elementary Analysis of the Prime Partition Function", arXiv:2606.06068 (v1),
   https://arxiv.org/abs/2606.06068v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Elementary Estimations for Prime and Power Partition Asymptotics

This module establishes the elementary exponential, geometric-series, power-concavity, Taylor,
harmonic, and zeta-tail inequalities used in Asaf Cohen Antonir and Asaf Shapira,
*An Elementary Analysis of the Prime Partition Function* (`arXiv:2606.06068v1`).

## Main declarations

- **Exponential and hyperbolic rational bounds**:
  - `Papers.arxiv_2606_06068.exp_div_exp_sub_one_sq_le`
  - `Papers.arxiv_2606_06068.exp_neg_div_one_sub_exp_neg_sq_le`
  - `Papers.arxiv_2606_06068.exp_neg_mul_add_one_div_cubed_le`
  - `Papers.arxiv_2606_06068.exp_neg_div_one_sub_exp_neg_pow_four_eq`
  - `Papers.arxiv_2606_06068.exp_neg_div_one_sub_exp_neg_pow_four_le`
  - `Papers.arxiv_2606_06068.one_sub_exp_neg_gt_sub_sq`
- **Weighted geometric series and tails (`0 ≤ t < 1`)**:
  - `Papers.arxiv_2606_06068.summable_nat_pow_mul_pow`
  - `Papers.arxiv_2606_06068.tsum_nat_mul_pow`
  - `Papers.arxiv_2606_06068.tsum_nat_sq_mul_pow`
  - `Papers.arxiv_2606_06068.tsum_nat_cube_mul_pow_le`
  - `Papers.arxiv_2606_06068.tsum_nat_pow_four_mul_pow_le`
  - `Papers.arxiv_2606_06068.tsum_Ici_mul_pow_le`
  - `Papers.arxiv_2606_06068.tsum_Ici_sq_mul_pow_le`
- **Concavity and second-order Taylor bounds for `n ^ α` (`0 < α ≤ 1`)**:
  - `Papers.arxiv_2606_06068.rpow_sub_le_tangent`
  - `Papers.arxiv_2606_06068.rpow_sub_ge_taylor`
- **Harmonic and zeta-tail bounds**:
  - `Papers.arxiv_2606_06068.tsum_Ici_inv_sq_le`
  - `Papers.arxiv_2606_06068.tsum_Ici_inv_rpow_le`

## Source correspondence

- `PrimePartitionsFinal.tex` (`arXiv:2606.06068v1`):
  - Appendix A, `\label{lem:estimations}`:
    `Papers.arxiv_2606_06068.exp_div_exp_sub_one_sq_le`,
    `Papers.arxiv_2606_06068.exp_neg_div_one_sub_exp_neg_sq_le`,
    `Papers.arxiv_2606_06068.exp_neg_mul_add_one_div_cubed_le`,
    `Papers.arxiv_2606_06068.exp_neg_div_one_sub_exp_neg_pow_four_eq`,
    `Papers.arxiv_2606_06068.exp_neg_div_one_sub_exp_neg_pow_four_le`
  - Sections 2–6 elementary inequalities:
    `Papers.arxiv_2606_06068.one_sub_exp_neg_gt_sub_sq`,
    `Papers.arxiv_2606_06068.summable_nat_pow_mul_pow`,
    `Papers.arxiv_2606_06068.tsum_nat_mul_pow`,
    `Papers.arxiv_2606_06068.tsum_nat_sq_mul_pow`,
    `Papers.arxiv_2606_06068.tsum_nat_cube_mul_pow_le`,
    `Papers.arxiv_2606_06068.tsum_nat_pow_four_mul_pow_le`,
    `Papers.arxiv_2606_06068.tsum_Ici_mul_pow_le`,
    `Papers.arxiv_2606_06068.tsum_Ici_sq_mul_pow_le`,
    `Papers.arxiv_2606_06068.rpow_sub_le_tangent`,
    `Papers.arxiv_2606_06068.rpow_sub_ge_taylor`,
    `Papers.arxiv_2606_06068.tsum_Ici_inv_sq_le`,
    `Papers.arxiv_2606_06068.tsum_Ici_inv_rpow_le`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_06068

/-! ### Exponential and Hyperbolic Rational Bounds -/

section ExponentialBounds

/-- For all `x > 0`, `exp x / (exp x - 1) ^ 2 ≤ 1 / x ^ 2`. -/
theorem exp_div_exp_sub_one_sq_le {x : ℝ} (hx : 0 < x) :
    Real.exp x / (Real.exp x - 1) ^ 2 ≤ 1 / x ^ 2 := by
  let f : ℝ → ℝ := fun t ↦ Real.exp t - Real.exp (-t) - 2 * t
  have hderiv : ∀ t : ℝ, HasDerivAt f (Real.exp t + Real.exp (-t) - 2) t := by
    intro t
    have h1 : HasDerivAt Real.exp (Real.exp t) t := Real.hasDerivAt_exp t
    have h2 : HasDerivAt (fun s ↦ Real.exp (-s)) (Real.exp (-t) * (-1)) t :=
      (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    have h3 := (hasDerivAt_id t).const_mul (2 : ℝ)
    convert (h1.sub h2).sub h3 using 1
    · ext s; dsimp [f]
    · ring
  have hmono : Monotone f := by
    refine monotone_of_deriv_nonneg (fun t ↦ (hderiv t).differentiableAt) fun t ↦ ?_
    rw [(hderiv t).deriv]
    have hsq : Real.exp t + Real.exp (-t) - 2 = (Real.exp t - 1) ^ 2 * Real.exp (-t) := by
      rw [Real.exp_neg]
      have hexp : Real.exp t ≠ 0 := Real.exp_ne_zero t
      field_simp
      ring
    rw [hsq]
    positivity
  have hf0 : 0 ≤ f (x / 2) := by
    have h0 := hmono (show (0 : ℝ) ≤ x / 2 by linarith)
    simpa [f] using h0
  have hlin : x ≤ Real.exp (x / 2) - Real.exp (-(x / 2)) := by
    dsimp [f] at hf0
    linarith
  have hsq_le : x ^ 2 ≤ (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 :=
    pow_le_pow_left₀ hx.le hlin 2
  have hsq_eq : (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 2 =
      (Real.exp x - 1) ^ 2 / Real.exp x := by
    have hadd : Real.exp (x / 2) ^ 2 = Real.exp x := by
      rw [sq, ← Real.exp_add, add_halves]
    have hneg_add : Real.exp (-(x / 2)) ^ 2 = Real.exp (-x) := by
      rw [sq, ← Real.exp_add]
      ring_nf
    have hprod : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [sub_sq, hadd, hneg_add, mul_assoc, hprod, Real.exp_neg]
    have hexp : Real.exp x ≠ 0 := Real.exp_ne_zero x
    field_simp
    ring
  rw [hsq_eq] at hsq_le
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have hsub_pos : 0 < Real.exp x - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)
  rw [div_le_div_iff₀ (sq_pos_of_pos hsub_pos) (sq_pos_of_pos hx), one_mul, mul_comm]
  exact (le_div_iff₀ hexp_pos).mp hsq_le

/-- For all `x > 0`, `exp (-x) / (1 - exp (-x)) ^ 2 ≤ 1 / x ^ 2`. -/
theorem exp_neg_div_one_sub_exp_neg_sq_le {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) / (1 - Real.exp (-x)) ^ 2 ≤ 1 / x ^ 2 := by
  have hexp_pos : 0 < Real.exp x := Real.exp_pos x
  have h1 : Real.exp x - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)).ne'
  have h2 : 1 - Real.exp (-x) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))).ne'
  have heq : Real.exp (-x) / (1 - Real.exp (-x)) ^ 2 = Real.exp x / (Real.exp x - 1) ^ 2 := by
    rw [Real.exp_neg]
    field_simp
  rw [heq]
  exact exp_div_exp_sub_one_sq_le hx

/-- For all `x > 0`, `exp (-x) * (exp (-x) + 1) / (1 - exp (-x)) ^ 3 ≤ 2 / x ^ 3`. -/
theorem exp_neg_mul_add_one_div_cubed_le {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) * (Real.exp (-x) + 1) / (1 - Real.exp (-x)) ^ 3 ≤ 2 / x ^ 3 := by
  let φ : ℝ → ℝ := fun t ↦ Real.sinh t * (Real.cosh t) ^ (-(1 / 3 : ℝ)) - t
  have hderiv : ∀ t : ℝ, HasDerivAt φ
      ((Real.cosh t) ^ (-(4 / 3 : ℝ)) * (1 + (2 / 3 : ℝ) * (Real.sinh t) ^ 2) - 1) t := by
    intro t
    have hc : 0 < Real.cosh t := Real.cosh_pos t
    have h1 : HasDerivAt Real.sinh (Real.cosh t) t := Real.hasDerivAt_sinh t
    have h2 := (Real.hasDerivAt_cosh t).rpow_const (p := -(1 / 3 : ℝ)) (Or.inl hc.ne')
    have h3 : HasDerivAt (fun s ↦ s) 1 t := hasDerivAt_id t
    convert (h1.mul h2).sub h3 using 1
    have hpow1 : Real.cosh t * (Real.cosh t) ^ (-(1 / 3 : ℝ)) =
        (Real.cosh t) ^ (-(4 / 3 : ℝ)) * (Real.cosh t) ^ 2 := by
      conv_lhs => lhs; rw [← Real.rpow_one (Real.cosh t)]
      rw [← Real.rpow_natCast (Real.cosh t) 2, ← Real.rpow_add hc, ← Real.rpow_add hc]
      norm_num
    have hpow2 : (Real.cosh t) ^ (-(1 / 3 : ℝ) - 1) = (Real.cosh t) ^ (-(4 / 3 : ℝ)) := by
      norm_num
    have hcs : (Real.cosh t) ^ 2 = 1 + (Real.sinh t) ^ 2 := by
      linarith [Real.cosh_sq_sub_sinh_sq t]
    rw [hpow2]
    symm
    calc
      Real.cosh t * (Real.cosh t) ^ (-(1 / 3 : ℝ)) +
          Real.sinh t * (Real.sinh t * -(1 / 3 : ℝ) * (Real.cosh t) ^ (-(4 / 3 : ℝ))) - 1
        = (Real.cosh t) ^ (-(4 / 3 : ℝ)) * (Real.cosh t) ^ 2 -
            (1 / 3 : ℝ) * (Real.sinh t) ^ 2 * (Real.cosh t) ^ (-(4 / 3 : ℝ)) - 1 := by
          rw [hpow1]; ring
      _ = (Real.cosh t) ^ (-(4 / 3 : ℝ)) * (1 + (2 / 3 : ℝ) * (Real.sinh t) ^ 2) - 1 := by
          rw [hcs]; ring
  have hmono : Monotone φ := by
    refine monotone_of_deriv_nonneg (fun t ↦ (hderiv t).differentiableAt) fun t ↦ ?_
    rw [(hderiv t).deriv]
    have hc : 0 < Real.cosh t := Real.cosh_pos t
    set u : ℝ := (Real.sinh t) ^ 2
    have hu : 0 ≤ u := sq_nonneg (Real.sinh t)
    have hcs : (Real.cosh t) ^ 2 = 1 + u := by linarith [Real.cosh_sq_sub_sinh_sq t]
    have hpow_le : (1 + u) ^ (2 / 3 : ℝ) ≤ 1 + (2 / 3 : ℝ) * u := by
      rw [← pow_le_pow_iff_left₀ (Real.rpow_nonneg (by linarith) _) (by linarith)
        (show 3 ≠ 0 by norm_num)]
      have hlhs : ((1 + u) ^ (2 / 3 : ℝ)) ^ 3 = (1 + u) ^ 2 := by
        rw [← Real.rpow_natCast ((1 + u) ^ (2 / 3 : ℝ)) 3, ← Real.rpow_mul (by linarith)]
        norm_num
      rw [hlhs]
      nlinarith [sq_nonneg u]
    have hc_pow : (Real.cosh t) ^ (4 / 3 : ℝ) = (1 + u) ^ (2 / 3 : ℝ) := by
      rw [← hcs, ← Real.rpow_natCast (Real.cosh t) 2, ← Real.rpow_mul hc.le]
      norm_num
    have hrec : (Real.cosh t) ^ (-(4 / 3 : ℝ)) * (Real.cosh t) ^ (4 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add hc, neg_add_cancel, Real.rpow_zero]
    have hmul : 1 ≤ (Real.cosh t) ^ (-(4 / 3 : ℝ)) * (1 + (2 / 3 : ℝ) * u) := by
      calc
        1 = (Real.cosh t) ^ (-(4 / 3 : ℝ)) * (Real.cosh t) ^ (4 / 3 : ℝ) := hrec.symm
        _ = (Real.cosh t) ^ (-(4 / 3 : ℝ)) * (1 + u) ^ (2 / 3 : ℝ) := by rw [hc_pow]
        _ ≤ (Real.cosh t) ^ (-(4 / 3 : ℝ)) * (1 + (2 / 3 : ℝ) * u) :=
          mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg hc.le _)
    linarith
  have ht_pos : 0 < x / 2 := half_pos hx
  have hφ : 0 ≤ φ (x / 2) := by
    have h0 := hmono ht_pos.le
    simpa [φ] using h0
  have hle : x / 2 ≤ Real.sinh (x / 2) * (Real.cosh (x / 2)) ^ (-(1 / 3 : ℝ)) := by
    dsimp [φ] at hφ
    linarith
  have hcube := pow_le_pow_left₀ ht_pos.le hle 3
  have hc_pos : 0 < Real.cosh (x / 2) := Real.cosh_pos (x / 2)
  have hc_cube : ((Real.cosh (x / 2)) ^ (-(1 / 3 : ℝ))) ^ 3 = (Real.cosh (x / 2))⁻¹ := by
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul hc_pos.le]
    norm_num [Real.rpow_neg_one]
  rw [mul_pow, hc_cube] at hcube
  have h8 : 8 * (x / 2) ^ 3 * Real.cosh (x / 2) ≤ 8 * (Real.sinh (x / 2)) ^ 3 := by
    have hmul := mul_le_mul_of_nonneg_right hcube (by positivity : 0 ≤ 8 * Real.cosh (x / 2))
    calc
      8 * (x / 2) ^ 3 * Real.cosh (x / 2)
        = (x / 2) ^ 3 * (8 * Real.cosh (x / 2)) := by ring
      _ ≤ (Real.sinh (x / 2)) ^ 3 * (Real.cosh (x / 2))⁻¹ * (8 * Real.cosh (x / 2)) := hmul
      _ = 8 * (Real.sinh (x / 2)) ^ 3 * ((Real.cosh (x / 2))⁻¹ * Real.cosh (x / 2)) := by ring
      _ = 8 * (Real.sinh (x / 2)) ^ 3 := by rw [inv_mul_cancel₀ hc_pos.ne', mul_one]
  have hsinh_eq : 2 * Real.sinh (x / 2) = Real.exp (x / 2) - Real.exp (-(x / 2)) := by
    rw [Real.sinh_eq]; ring
  have hcosh_eq : 2 * Real.cosh (x / 2) = Real.exp (x / 2) + Real.exp (-(x / 2)) := by
    rw [Real.cosh_eq]; ring
  have hexp_ineq : x ^ 3 * (Real.exp (x / 2) + Real.exp (-(x / 2))) ≤
      2 * (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 3 := by
    calc
      x ^ 3 * (Real.exp (x / 2) + Real.exp (-(x / 2)))
        = 2 * (8 * (x / 2) ^ 3 * Real.cosh (x / 2)) := by rw [← hcosh_eq]; ring
      _ ≤ 2 * (8 * (Real.sinh (x / 2)) ^ 3) := by linarith
      _ = 2 * (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 3 := by rw [← hsinh_eq]; ring
  have hratio : Real.exp (-x) * (Real.exp (-x) + 1) / (1 - Real.exp (-x)) ^ 3 =
      (Real.exp (x / 2) + Real.exp (-(x / 2))) /
        (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 3 := by
    have hs1 : Real.exp (x / 2) - Real.exp (-(x / 2)) ≠ 0 := by
      rw [← hsinh_eq]
      exact (mul_pos two_pos (Real.sinh_pos_iff.mpr ht_pos)).ne'
    have hs2 : 1 - Real.exp (-x) ≠ 0 :=
      (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))).ne'
    have hhalves : Real.exp (x / 2) * Real.exp (x / 2) = Real.exp x := by
      rw [← Real.exp_add, add_halves]
    have hprod : Real.exp (x / 2) * Real.exp (-(x / 2)) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have hneg_sq : Real.exp (-(x / 2)) * Real.exp (-(x / 2)) = Real.exp (-x) := by
      rw [← Real.exp_add]
      ring_nf
    rw [div_eq_div_iff (pow_ne_zero 3 hs2) (pow_ne_zero 3 hs1)]
    have hexp_mul_sub : (1 - Real.exp (-x)) * Real.exp (x / 2) =
        Real.exp (x / 2) - Real.exp (-(x / 2)) := by
      rw [sub_mul, one_mul, Real.exp_neg]
      calc
        Real.exp (x / 2) - (Real.exp x)⁻¹ * Real.exp (x / 2)
          = Real.exp (x / 2) - (Real.exp (x / 2) * Real.exp (x / 2))⁻¹ * Real.exp (x / 2) := by
            rw [hhalves]
        _ = Real.exp (x / 2) - (Real.exp (x / 2))⁻¹ := by
            field_simp [Real.exp_ne_zero (x / 2)]
        _ = Real.exp (x / 2) - Real.exp (-(x / 2)) := by rw [← Real.exp_neg]
    have hexp_cube : Real.exp (-x) * (Real.exp (-x) + 1) * (Real.exp (x / 2)) ^ 3 =
        Real.exp (x / 2) + Real.exp (-(x / 2)) := by
      calc
        Real.exp (-x) * (Real.exp (-x) + 1) * (Real.exp (x / 2)) ^ 3
          = (Real.exp (-(x / 2)) * Real.exp (-(x / 2))) *
              (Real.exp (-(x / 2)) * Real.exp (-(x / 2)) + 1) * (Real.exp (x / 2)) ^ 3 := by
            rw [hneg_sq]
        _ = (Real.exp (x / 2) * Real.exp (-(x / 2))) ^ 3 * Real.exp (-(x / 2)) +
              (Real.exp (x / 2) * Real.exp (-(x / 2))) ^ 2 * Real.exp (x / 2) := by ring
        _ = Real.exp (x / 2) + Real.exp (-(x / 2)) := by rw [hprod]; ring
    calc
      Real.exp (-x) * (Real.exp (-x) + 1) * (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 3
        = Real.exp (-x) * (Real.exp (-x) + 1) *
            ((1 - Real.exp (-x)) * Real.exp (x / 2)) ^ 3 := by rw [hexp_mul_sub]
      _ = Real.exp (-x) * (Real.exp (-x) + 1) * (Real.exp (x / 2)) ^ 3 *
            (1 - Real.exp (-x)) ^ 3 := by rw [mul_pow]; ring
      _ = (Real.exp (x / 2) + Real.exp (-(x / 2))) * (1 - Real.exp (-x)) ^ 3 := by rw [hexp_cube]
  rw [hratio]
  have hden_pos : 0 < (Real.exp (x / 2) - Real.exp (-(x / 2))) ^ 3 := by
    rw [← hsinh_eq]
    exact pow_pos (mul_pos two_pos (Real.sinh_pos_iff.mpr ht_pos)) 3
  exact (div_le_div_iff₀ hden_pos (pow_pos hx 3)).mpr (by linarith)

/-- For all `x > 0`, `exp (-x) / (1 - exp (-x)) ^ 4 = exp (3 * x) / (exp x - 1) ^ 4`. -/
theorem exp_neg_div_one_sub_exp_neg_pow_four_eq {x : ℝ} (hx : 0 < x) :
    Real.exp (-x) / (1 - Real.exp (-x)) ^ 4 = Real.exp (3 * x) / (Real.exp x - 1) ^ 4 := by
  have h1 : Real.exp x - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)).ne'
  have h2 : 1 - Real.exp (-x) ≠ 0 :=
    (sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hx))).ne'
  have h3x : Real.exp (3 * x) = (Real.exp x) ^ 3 := by
    simpa using Real.exp_nat_mul x 3
  rw [Real.exp_neg, h3x]
  field_simp

/-- For all `0 < x < 1`, `exp (-x) / (1 - exp (-x)) ^ 4 ≤ 3 / x ^ 4`. -/
theorem exp_neg_div_one_sub_exp_neg_pow_four_le {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    Real.exp (-x) / (1 - Real.exp (-x)) ^ 4 ≤ 3 / x ^ 4 := by
  rw [exp_neg_div_one_sub_exp_neg_pow_four_eq hx0]
  have h3x : Real.exp (3 * x) = (Real.exp x) ^ 3 := by
    simpa using Real.exp_nat_mul x 3
  have h1 : Real.exp x - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hx0)).ne'
  have hsplit : Real.exp (3 * x) / (Real.exp x - 1) ^ 4 =
      (Real.exp x / (Real.exp x - 1) ^ 2) ^ 2 * Real.exp x := by
    rw [h3x]
    field_simp
  rw [hsplit]
  have hbase := exp_div_exp_sub_one_sq_le hx0
  have hsq : (Real.exp x / (Real.exp x - 1) ^ 2) ^ 2 ≤ (1 / x ^ 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) hbase 2
  have hexp1 : Real.exp x ≤ 3 := by
    have hlt := Real.exp_le_exp.mpr hx1.le
    linarith [Real.exp_one_lt_d9]
  calc
    (Real.exp x / (Real.exp x - 1) ^ 2) ^ 2 * Real.exp x
      ≤ (1 / x ^ 2) ^ 2 * 3 := mul_le_mul hsq hexp1 (Real.exp_pos x).le (by positivity)
    _ = 3 / x ^ 4 := by ring

/-- For all `0 < x < 1`, `x - x ^ 2 < 1 - exp (-x)`. -/
theorem one_sub_exp_neg_gt_sub_sq {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    x - x ^ 2 < 1 - Real.exp (-x) := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  have hpos : 0 < 1 - x + x ^ 2 := add_pos h1x (sq_pos_of_pos hx0)
  have hmul := mul_le_mul_of_nonneg_left (Real.add_one_le_exp x) hpos.le
  have hid : (1 - x + x ^ 2) * (x + 1) = 1 + x ^ 3 := by ring
  rw [hid] at hmul
  have hlt : 1 < (1 - x + x ^ 2) * Real.exp x :=
    lt_of_lt_of_le (lt_add_of_pos_right 1 (pow_pos hx0 3)) hmul
  have hneg := mul_lt_mul_of_pos_right hlt (Real.exp_pos (-x))
  rw [one_mul, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hneg
  linarith

end ExponentialBounds

/-! ### Weighted Geometric Series and Tail Bounds -/

section WeightedGeometric

private lemma tsum_nat_pow_succ_mul_pow (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (1 - t) * ∑' m : ℕ, (m : ℝ) ^ (k + 1) * t ^ m =
      t * ∑' m : ℕ, (((m : ℝ) + 1) ^ (k + 1) - (m : ℝ) ^ (k + 1)) * t ^ m := by
  have hnorm : ‖t‖ < 1 := by rwa [Real.norm_of_nonneg ht0]
  have hs1 : Summable (fun m : ℕ ↦ (m : ℝ) ^ (k + 1) * t ^ m) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one (k + 1) hnorm
  have hshift : ∑' m : ℕ, (m : ℝ) ^ (k + 1) * t ^ m =
      t * ∑' m : ℕ, ((m : ℝ) + 1) ^ (k + 1) * t ^ m := by
    rw [hs1.tsum_eq_zero_add]
    simp only [Nat.cast_zero, zero_pow (Nat.succ_ne_zero k), zero_mul, zero_add]
    have hterm : (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ (k + 1) * t ^ (m + 1)) =
        fun m : ℕ ↦ t * (((m : ℝ) + 1) ^ (k + 1) * t ^ m) := by
      ext m
      push_cast
      rw [pow_succ']
      ring
    rw [hterm, tsum_mul_left]
  have hs_shift : Summable (fun m : ℕ ↦ ((m : ℝ) + 1) ^ (k + 1) * t ^ m) := by
    have h0 : Summable (fun m : ℕ ↦ ((m + 1 : ℕ) : ℝ) ^ (k + 1) * t ^ (m + 1)) :=
      (summable_nat_add_iff 1).mpr hs1
    rcases eq_or_lt_of_le ht0 with rfl | ht_pos
    · have : (fun m : ℕ ↦ ((m : ℝ) + 1) ^ (k + 1) * (0 : ℝ) ^ m) =
          fun m : ℕ ↦ if m = 0 then 1 else 0 := by
        ext m
        cases m <;> simp
      rw [this]
      exact summable_of_ne_finset_zero (s := {0}) fun m hm ↦ by simp_all
    · have h0' : Summable (fun m : ℕ ↦ t * (((m : ℝ) + 1) ^ (k + 1) * t ^ m)) := by
        convert h0 using 1
        ext m
        push_cast
        rw [pow_succ']
        ring
      exact (summable_mul_left_iff ht_pos.ne').mp h0'
  calc
    (1 - t) * ∑' m : ℕ, (m : ℝ) ^ (k + 1) * t ^ m
      = ∑' m : ℕ, (m : ℝ) ^ (k + 1) * t ^ m - t * ∑' m : ℕ, (m : ℝ) ^ (k + 1) * t ^ m := by
        ring
    _ = t * ∑' m : ℕ, ((m : ℝ) + 1) ^ (k + 1) * t ^ m -
          t * ∑' m : ℕ, (m : ℝ) ^ (k + 1) * t ^ m := by
        conv_lhs => lhs; rw [hshift]
    _ = t * (∑' m : ℕ, ((m : ℝ) + 1) ^ (k + 1) * t ^ m -
          ∑' m : ℕ, (m : ℝ) ^ (k + 1) * t ^ m) := by ring
    _ = t * ∑' m : ℕ, (((m : ℝ) + 1) ^ (k + 1) - (m : ℝ) ^ (k + 1)) * t ^ m := by
        rw [← hs_shift.tsum_sub hs1]
        congr 1
        refine tsum_congr fun m ↦ ?_
        ring

/-- For `k : ℕ` and `0 ≤ t < 1`, the weighted geometric series `∑ m ^ k * t ^ m` is summable. -/
theorem summable_nat_pow_mul_pow (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    Summable (fun m : ℕ ↦ (m : ℝ) ^ k * t ^ m) := by
  have hnorm : ‖t‖ < 1 := by rwa [Real.norm_of_nonneg ht0]
  simpa using summable_pow_mul_geometric_of_norm_lt_one k hnorm

/-- For `0 ≤ t < 1`, `∑' m : ℕ, m * t ^ m = t / (1 - t) ^ 2`. -/
theorem tsum_nat_mul_pow {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∑' m : ℕ, (m : ℝ) * t ^ m = t / (1 - t) ^ 2 := by
  have hnorm : ‖t‖ < 1 := by rwa [Real.norm_of_nonneg ht0]
  exact tsum_coe_mul_geometric_of_norm_lt_one hnorm

/-- For `0 ≤ t < 1`, `∑' m : ℕ, m ^ 2 * t ^ m = t * (t + 1) / (1 - t) ^ 3`. -/
theorem tsum_nat_sq_mul_pow {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∑' m : ℕ, (m : ℝ) ^ 2 * t ^ m = t * (t + 1) / (1 - t) ^ 3 := by
  have hnorm : ‖t‖ < 1 := by rwa [Real.norm_of_nonneg ht0]
  simpa [add_comm] using tsum_sq_mul_geometric_of_norm_lt_one hnorm

private lemma tsum_nat_cube_mul_pow_eq {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∑' m : ℕ, (m : ℝ) ^ 3 * t ^ m = t * (t ^ 2 + 4 * t + 1) / (1 - t) ^ 4 := by
  have hs0 : Summable (fun m : ℕ ↦ t ^ m) := summable_geometric_of_lt_one ht0 ht1
  have hs1 : Summable (fun m : ℕ ↦ (m : ℝ) * t ^ m) := by
    simpa using summable_nat_pow_mul_pow 1 ht0 ht1
  have hs2 : Summable (fun m : ℕ ↦ (m : ℝ) ^ 2 * t ^ m) := summable_nat_pow_mul_pow 2 ht0 ht1
  have hstep := tsum_nat_pow_succ_mul_pow 2 ht0 ht1
  have hdecomp : (fun m : ℕ ↦ (((m : ℝ) + 1) ^ 3 - (m : ℝ) ^ 3) * t ^ m) =
      fun m : ℕ ↦ 3 * ((m : ℝ) ^ 2 * t ^ m) + 3 * ((m : ℝ) * t ^ m) + t ^ m := by
    ext m
    ring
  rw [hdecomp] at hstep
  have hadd := ((hs2.mul_left 3).add (hs1.mul_left 3)).tsum_add hs0
  have hadd1 := (hs2.mul_left 3).tsum_add (hs1.mul_left 3)
  rw [hadd, hadd1, tsum_mul_left, tsum_mul_left, tsum_nat_sq_mul_pow ht0 ht1,
    tsum_nat_mul_pow ht0 ht1, tsum_geometric_of_lt_one ht0 ht1] at hstep
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  rw [eq_div_iff (pow_ne_zero 4 h1t.ne')]
  calc
    (∑' m : ℕ, (m : ℝ) ^ 3 * t ^ m) * (1 - t) ^ 4
      = (1 - t) * (∑' m : ℕ, (m : ℝ) ^ 3 * t ^ m) * (1 - t) ^ 3 := by ring
    _ = t * (3 * (t * (t + 1) / (1 - t) ^ 3) + 3 * (t / (1 - t) ^ 2) + (1 - t)⁻¹) *
          (1 - t) ^ 3 := by rw [hstep]
    _ = t * (t ^ 2 + 4 * t + 1) := by field_simp [h1t.ne']; ring

/-- For `0 ≤ t < 1`, `∑' m : ℕ, m ^ 3 * t ^ m ≤ 6 * t / (1 - t) ^ 4`. -/
theorem tsum_nat_cube_mul_pow_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∑' m : ℕ, (m : ℝ) ^ 3 * t ^ m ≤ 6 * t / (1 - t) ^ 4 := by
  rw [tsum_nat_cube_mul_pow_eq ht0 ht1]
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hpoly : t ^ 2 + 4 * t + 1 ≤ 6 := by nlinarith
  have hmul := mul_le_mul_of_nonneg_right hpoly ht0
  have hmul' : t * (t ^ 2 + 4 * t + 1) ≤ 6 * t := by linarith
  exact div_le_div_of_nonneg_right hmul' (by positivity)

/-- For `0 ≤ t < 1`, `∑' m : ℕ, m ^ 4 * t ^ m ≤ 24 * t / (1 - t) ^ 5`. -/
theorem tsum_nat_pow_four_mul_pow_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∑' m : ℕ, (m : ℝ) ^ 4 * t ^ m ≤ 24 * t / (1 - t) ^ 5 := by
  have hs0 : Summable (fun m : ℕ ↦ t ^ m) := summable_geometric_of_lt_one ht0 ht1
  have hs1 : Summable (fun m : ℕ ↦ (m : ℝ) * t ^ m) := by
    simpa using summable_nat_pow_mul_pow 1 ht0 ht1
  have hs2 : Summable (fun m : ℕ ↦ (m : ℝ) ^ 2 * t ^ m) := summable_nat_pow_mul_pow 2 ht0 ht1
  have hs3 : Summable (fun m : ℕ ↦ (m : ℝ) ^ 3 * t ^ m) := summable_nat_pow_mul_pow 3 ht0 ht1
  have hstep := tsum_nat_pow_succ_mul_pow 3 ht0 ht1
  have hdecomp : (fun m : ℕ ↦ (((m : ℝ) + 1) ^ 4 - (m : ℝ) ^ 4) * t ^ m) =
      fun m : ℕ ↦ 4 * ((m : ℝ) ^ 3 * t ^ m) + 6 * ((m : ℝ) ^ 2 * t ^ m) +
        4 * ((m : ℝ) * t ^ m) + t ^ m := by
    ext m
    ring
  rw [hdecomp] at hstep
  have h12 : Summable (fun m : ℕ ↦ 4 * ((m : ℝ) ^ 3 * t ^ m) + 6 * ((m : ℝ) ^ 2 * t ^ m)) :=
    (hs3.mul_left 4).add (hs2.mul_left 6)
  have h123 : Summable (fun m : ℕ ↦ 4 * ((m : ℝ) ^ 3 * t ^ m) + 6 * ((m : ℝ) ^ 2 * t ^ m) +
      4 * ((m : ℝ) * t ^ m)) := h12.add (hs1.mul_left 4)
  rw [h123.tsum_add hs0, h12.tsum_add (hs1.mul_left 4),
    (hs3.mul_left 4).tsum_add (hs2.mul_left 6), tsum_mul_left, tsum_mul_left, tsum_mul_left,
    tsum_nat_cube_mul_pow_eq ht0 ht1, tsum_nat_sq_mul_pow ht0 ht1,
    tsum_nat_mul_pow ht0 ht1, tsum_geometric_of_lt_one ht0 ht1] at hstep
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have hexact : ∑' m : ℕ, (m : ℝ) ^ 4 * t ^ m =
      t * (t ^ 3 + 11 * t ^ 2 + 11 * t + 1) / (1 - t) ^ 5 := by
    rw [eq_div_iff (pow_ne_zero 5 h1t.ne')]
    calc
      (∑' m : ℕ, (m : ℝ) ^ 4 * t ^ m) * (1 - t) ^ 5
        = (1 - t) * (∑' m : ℕ, (m : ℝ) ^ 4 * t ^ m) * (1 - t) ^ 4 := by ring
      _ = t * (4 * (t * (t ^ 2 + 4 * t + 1) / (1 - t) ^ 4) +
            6 * (t * (t + 1) / (1 - t) ^ 3) + 4 * (t / (1 - t) ^ 2) + (1 - t)⁻¹) *
            (1 - t) ^ 4 := by rw [hstep]
      _ = t * (t ^ 3 + 11 * t ^ 2 + 11 * t + 1) := by field_simp [h1t.ne']; ring
  rw [hexact]
  have hpoly : t ^ 3 + 11 * t ^ 2 + 11 * t + 1 ≤ 24 := by nlinarith [sq_nonneg t]
  have hmul := mul_le_mul_of_nonneg_right hpoly ht0
  have hmul' : t * (t ^ 3 + 11 * t ^ 2 + 11 * t + 1) ≤ 24 * t := by linarith
  exact div_le_div_of_nonneg_right hmul' (by positivity)

/-- For `M : ℕ` and `0 ≤ t < 1`,
`∑' k : ℕ, (k + M) * t ^ (k + M) ≤ (M + 1) * t ^ M / (1 - t) ^ 2`. -/
theorem tsum_Ici_mul_pow_le (M : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∑' k : ℕ, ((k + M : ℕ) : ℝ) * t ^ (k + M) ≤ (M + 1 : ℝ) * t ^ M / (1 - t) ^ 2 := by
  have hs0 : Summable (fun k : ℕ ↦ t ^ k) := summable_geometric_of_lt_one ht0 ht1
  have hs1 : Summable (fun k : ℕ ↦ (k : ℝ) * t ^ k) := by
    simpa using summable_nat_pow_mul_pow 1 ht0 ht1
  have hrew : (fun k : ℕ ↦ ((k + M : ℕ) : ℝ) * t ^ (k + M)) =
      fun k : ℕ ↦ t ^ M * ((k : ℝ) * t ^ k + (M : ℝ) * t ^ k) := by
    ext k
    push_cast
    rw [pow_add]
    ring
  rw [hrew, tsum_mul_left, hs1.tsum_add (hs0.mul_left (M : ℝ)), tsum_mul_left,
    tsum_nat_mul_pow ht0 ht1, tsum_geometric_of_lt_one ht0 ht1]
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have heq : t ^ M * (t / (1 - t) ^ 2 + (M : ℝ) * (1 - t)⁻¹) =
      (t + (M : ℝ) * (1 - t)) * t ^ M / (1 - t) ^ 2 := by
    field_simp [h1t.ne']
  rw [heq]
  have hbound : t + (M : ℝ) * (1 - t) ≤ (M + 1 : ℝ) := by nlinarith [Nat.cast_nonneg (α := ℝ) M]
  have hnonneg : 0 ≤ t ^ M / (1 - t) ^ 2 := by positivity
  calc
    (t + (M : ℝ) * (1 - t)) * t ^ M / (1 - t) ^ 2
      = (t + (M : ℝ) * (1 - t)) * (t ^ M / (1 - t) ^ 2) := by ring
    _ ≤ (M + 1 : ℝ) * (t ^ M / (1 - t) ^ 2) := mul_le_mul_of_nonneg_right hbound hnonneg
    _ = (M + 1 : ℝ) * t ^ M / (1 - t) ^ 2 := by ring

/-- For `M : ℕ` and `0 ≤ t < 1`,
`∑' k : ℕ, (k + M) ^ 2 * t ^ (k + M) ≤ (M + 2) ^ 2 * t ^ M / (1 - t) ^ 3`. -/
theorem tsum_Ici_sq_mul_pow_le (M : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    ∑' k : ℕ, ((k + M : ℕ) : ℝ) ^ 2 * t ^ (k + M) ≤ (M + 2 : ℝ) ^ 2 * t ^ M / (1 - t) ^ 3 := by
  have hs0 : Summable (fun k : ℕ ↦ t ^ k) := summable_geometric_of_lt_one ht0 ht1
  have hs1 : Summable (fun k : ℕ ↦ (k : ℝ) * t ^ k) := by
    simpa using summable_nat_pow_mul_pow 1 ht0 ht1
  have hs2 : Summable (fun k : ℕ ↦ (k : ℝ) ^ 2 * t ^ k) := summable_nat_pow_mul_pow 2 ht0 ht1
  have hrew : (fun k : ℕ ↦ ((k + M : ℕ) : ℝ) ^ 2 * t ^ (k + M)) =
      fun k : ℕ ↦ t ^ M * ((k : ℝ) ^ 2 * t ^ k + 2 * (M : ℝ) * ((k : ℝ) * t ^ k) +
        (M : ℝ) ^ 2 * t ^ k) := by
    ext k
    push_cast
    rw [pow_add]
    ring
  rw [hrew, tsum_mul_left, (hs2.add (hs1.mul_left (2 * (M : ℝ)))).tsum_add (hs0.mul_left _),
    hs2.tsum_add (hs1.mul_left (2 * (M : ℝ))), tsum_mul_left, tsum_mul_left,
    tsum_nat_sq_mul_pow ht0 ht1, tsum_nat_mul_pow ht0 ht1, tsum_geometric_of_lt_one ht0 ht1]
  have h1t : 0 < 1 - t := sub_pos.mpr ht1
  have heq : t ^ M * (t * (t + 1) / (1 - t) ^ 3 + 2 * (M : ℝ) * (t / (1 - t) ^ 2) +
      (M : ℝ) ^ 2 * (1 - t)⁻¹) =
      (t * (t + 1) + 2 * (M : ℝ) * t * (1 - t) + (M : ℝ) ^ 2 * (1 - t) ^ 2) *
        t ^ M / (1 - t) ^ 3 := by
    field_simp [h1t.ne']
  rw [heq]
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have h1 : t * (t + 1) ≤ 4 := by nlinarith
  have h2 : 2 * (M : ℝ) * t * (1 - t) ≤ 4 * (M : ℝ) := by nlinarith
  have h1t_sq : (1 - t) ^ 2 ≤ 1 := by nlinarith
  have h3 : (M : ℝ) ^ 2 * (1 - t) ^ 2 ≤ (M : ℝ) ^ 2 := by
    simpa using mul_le_mul_of_nonneg_left h1t_sq (sq_nonneg (M : ℝ))
  have hbound : t * (t + 1) + 2 * (M : ℝ) * t * (1 - t) + (M : ℝ) ^ 2 * (1 - t) ^ 2 ≤
      (M + 2 : ℝ) ^ 2 := by
    nlinarith
  have hnonneg : 0 ≤ t ^ M / (1 - t) ^ 3 := by positivity
  calc
    (t * (t + 1) + 2 * (M : ℝ) * t * (1 - t) + (M : ℝ) ^ 2 * (1 - t) ^ 2) *
        t ^ M / (1 - t) ^ 3
      = (t * (t + 1) + 2 * (M : ℝ) * t * (1 - t) + (M : ℝ) ^ 2 * (1 - t) ^ 2) *
          (t ^ M / (1 - t) ^ 3) := by ring
    _ ≤ (M + 2 : ℝ) ^ 2 * (t ^ M / (1 - t) ^ 3) :=
      mul_le_mul_of_nonneg_right hbound hnonneg
    _ = (M + 2 : ℝ) ^ 2 * t ^ M / (1 - t) ^ 3 := by ring

end WeightedGeometric

/-! ### Concavity and Second-Order Taylor Bounds for Real Powers -/

section PowerTaylorBounds

/-- First-order concavity bound for `n ^ α` with `0 < α ≤ 1`:
`(n - x) ^ α ≤ n ^ α - α * n ^ (α - 1) * x` for `n > 0` and `0 ≤ x ≤ n`. -/
theorem rpow_sub_le_tangent {α n x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hn : 0 < n) (hx0 : 0 ≤ x)
    (hxn : x ≤ n) : (n - x) ^ α ≤ n ^ α - α * n ^ (α - 1) * x := by
  let f : ℝ → ℝ := fun t ↦ 1 - α * t - (1 - t) ^ α
  have hcont : ContinuousOn f (Set.Icc 0 1) := by
    refine ContinuousOn.sub (Continuous.continuousOn (by fun_prop)) ?_
    exact (Real.continuous_rpow_const hα0.le).comp_continuousOn
      (Continuous.continuousOn (by fun_prop))
  have hderiv : ∀ t ∈ interior (Set.Icc (0 : ℝ) 1),
      HasDerivAt f (α * ((1 - t) ^ (α - 1) - 1)) t := by
    intro t ht
    rw [interior_Icc] at ht
    have h1t : 0 < 1 - t := sub_pos.mpr ht.2
    have hpow := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).rpow_const
      (p := α) (Or.inl h1t.ne')
    have hlin := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul α)
    convert hlin.sub hpow using 1
    · ext s; dsimp [f]
    · dsimp; ring
  have hmono : MonotoneOn f (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) hcont
      (fun t ht ↦ (hderiv t ht).differentiableAt.differentiableWithinAt) fun t ht ↦ ?_
    rw [(hderiv t ht).deriv]
    rw [interior_Icc] at ht
    have h1t_pos : 0 < 1 - t := sub_pos.mpr ht.2
    have h1t_le : 1 - t ≤ 1 := by linarith [ht.1]
    have hpow_ge : 1 ≤ (1 - t) ^ (α - 1) := by
      simpa using Real.rpow_le_rpow_of_nonpos h1t_pos h1t_le (sub_nonpos.mpr hα1)
    exact mul_nonneg hα0.le (sub_nonneg.mpr hpow_ge)
  let u : ℝ := x / n
  have hu0 : 0 ≤ u := div_nonneg hx0 hn.le
  have hu1 : u ≤ 1 := (div_le_one hn).mpr hxn
  have hfu : 0 ≤ f u := by
    have h0 := hmono ⟨le_rfl, zero_le_one⟩ ⟨hu0, hu1⟩ hu0
    simpa [f] using h0
  have hmul : 0 ≤ n ^ α * f u := mul_nonneg (Real.rpow_nonneg hn.le α) hfu
  have hprod : n ^ α * f u = n ^ α - α * n ^ (α - 1) * x - (n - x) ^ α := by
    have h1u : 0 ≤ 1 - u := sub_nonneg.mpr hu1
    have hpow_mul : n ^ α * (1 - u) ^ α = (n - x) ^ α := by
      rw [← Real.mul_rpow hn.le h1u]
      congr 1
      dsimp [u]
      field_simp [hn.ne']
    have hpow_pred : n ^ α * (α * u) = α * n ^ (α - 1) * x := by
      have hsplit : n ^ α = n ^ (α - 1) * n := by
        conv_lhs => rw [show α = (α - 1) + 1 by ring]
        rw [Real.rpow_add hn, Real.rpow_one]
      rw [hsplit]
      dsimp [u]
      field_simp [hn.ne']
    dsimp [f]
    rw [mul_sub, mul_sub, mul_one, hpow_mul, hpow_pred]
  linarith

/-- Second-order Taylor lower bound for `n ^ α` with `0 < α ≤ 1`:
`n ^ α - α * n ^ (α - 1) * x - 2 * α * (1 - α) * n ^ (α - 2) * x ^ 2 ≤ (n - x) ^ α`
for `n > 0` and `0 ≤ x ≤ n / 2`. -/
theorem rpow_sub_ge_taylor {α n x : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hn : 0 < n) (hx0 : 0 ≤ x)
    (hxn : x ≤ n / 2) :
    n ^ α - α * n ^ (α - 1) * x - 2 * α * (1 - α) * n ^ (α - 2) * x ^ 2 ≤ (n - x) ^ α := by
  let g : ℝ → ℝ := fun t ↦ (1 - t) ^ α - (1 - α * t - 2 * α * (1 - α) * t ^ 2)
  let g' : ℝ → ℝ := fun t ↦ -α * (1 - t) ^ (α - 1) + α + 4 * α * (1 - α) * t
  have hderiv1 : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt g (g' t) t := by
    intro t ht
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have hpow := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).rpow_const
      (p := α) (Or.inl h1t.ne')
    have h1 := (hasDerivAt_const t (1 : ℝ)).sub ((hasDerivAt_id t).const_mul α)
    have h2 := (hasDerivAt_pow 2 t).const_mul (2 * α * (1 - α))
    convert hpow.sub (h1.sub h2) using 1
    · ext s; dsimp [g]
    · dsimp [g']; ring
  have hderiv2 : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt g' (α * (1 - α) * (4 - (1 - t) ^ (α - 2))) t := by
    intro t ht
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have hpow := ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).rpow_const
      (p := α - 1) (Or.inl h1t.ne')
    have h1 := (hpow.const_mul (-α)).add_const α
    have h2 := (hasDerivAt_id t).const_mul (4 * α * (1 - α))
    convert h1.add h2 using 1
    · ext s; dsimp [g']
    · dsimp
      have hexp : (α - 1 : ℝ) - 1 = α - 2 := by ring
      rw [hexp]
      ring
  have hmono_g' : MonotoneOn g' (Set.Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (fun t ht ↦ (hderiv2 t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv2 t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have ht_icc := interior_subset ht
    rw [(hderiv2 t ht_icc).deriv]
    have h1t : (1 / 2 : ℝ) ≤ 1 - t := by linarith [ht_icc.2]
    have hpow_le : (1 - t) ^ (α - 2) ≤ (1 / 2 : ℝ) ^ (α - 2) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) h1t (by linarith)
    have hhalf : (1 / 2 : ℝ) ^ (α - 2) = (2 : ℝ) ^ (2 - α) := by
      rw [one_div, Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]
      congr 1
      ring
    have htwo : (2 : ℝ) ^ (2 - α) ≤ (2 : ℝ) ^ (2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
    have hfour : (2 : ℝ) ^ (2 : ℝ) = 4 := by norm_num
    have hdiff : 0 ≤ 4 - (1 - t) ^ (α - 2) := by linarith
    exact mul_nonneg (mul_nonneg hα0.le (sub_nonneg.mpr hα1)) hdiff
  have hmono_g : MonotoneOn g (Set.Icc 0 (1 / 2)) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      (fun t ht ↦ (hderiv1 t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hderiv1 t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ ?_
    have ht_icc := interior_subset ht
    rw [(hderiv1 t ht_icc).deriv]
    have h0 := hmono_g' ⟨le_rfl, by norm_num⟩ ht_icc ht_icc.1
    simpa [g'] using h0
  let u : ℝ := x / n
  have hu0 : 0 ≤ u := div_nonneg hx0 hn.le
  have hu_half : u ≤ 1 / 2 := by
    dsimp [u]
    rw [div_le_div_iff₀ hn two_pos]
    linarith
  have hgu : 0 ≤ g u := by
    have h0 := hmono_g ⟨le_rfl, by norm_num⟩ ⟨hu0, hu_half⟩ hu0
    simpa [g] using h0
  have hmul : 0 ≤ n ^ α * g u := mul_nonneg (Real.rpow_nonneg hn.le α) hgu
  have hprod : n ^ α * g u =
      (n - x) ^ α - (n ^ α - α * n ^ (α - 1) * x - 2 * α * (1 - α) * n ^ (α - 2) * x ^ 2) := by
    have h1u : 0 ≤ 1 - u := by linarith
    have hpow_mul : n ^ α * (1 - u) ^ α = (n - x) ^ α := by
      rw [← Real.mul_rpow hn.le h1u]
      congr 1
      dsimp [u]
      field_simp [hn.ne']
    have hpow_pred1 : n ^ α * (α * u) = α * n ^ (α - 1) * x := by
      have hsplit : n ^ α = n ^ (α - 1) * n := by
        conv_lhs => rw [show α = (α - 1) + 1 by ring]
        rw [Real.rpow_add hn, Real.rpow_one]
      rw [hsplit]
      dsimp [u]
      field_simp [hn.ne']
    have hpow_pred2 : n ^ α * (2 * α * (1 - α) * u ^ 2) =
        2 * α * (1 - α) * n ^ (α - 2) * x ^ 2 := by
      have hsplit : n ^ α = n ^ (α - 2) * n ^ 2 := by
        conv_lhs => rw [show α = (α - 2) + 2 by ring]
        rw [Real.rpow_add hn, Real.rpow_two]
      rw [hsplit]
      dsimp [u]
      field_simp [hn.ne']
    dsimp [g]
    rw [mul_sub, mul_sub, mul_sub, mul_one, hpow_mul, hpow_pred1, hpow_pred2]
  linarith

end PowerTaylorBounds

/-! ### Harmonic and Zeta-Tail Bounds -/

section HarmonicZetaBounds

/-- For `r > 1` and `M ≥ 2`,
`∑' k : ℕ, (1 : ℝ) / ((k + M : ℕ) : ℝ) ^ r ≤ ((M : ℝ) - 1) ^ (1 - r) / (r - 1)`. -/
theorem tsum_Ici_inv_rpow_le {r : ℝ} (hr : 1 < r) (M : ℕ) (hM : 2 ≤ M) :
    ∑' k : ℕ, (1 : ℝ) / ((k + M : ℕ) : ℝ) ^ r ≤ ((M : ℝ) - 1) ^ (1 - r) / (r - 1) := by
  let N : ℕ := M - 1
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  let f : ℝ → ℝ := fun x ↦ x ^ (-r)
  have hanti : AntitoneOn f (Set.Ici (N : ℝ)) := by
    intro x hx y hy hxy
    exact Real.rpow_le_rpow_of_nonpos (hN_pos.trans_le hx) hxy (by linarith)
  have hint : MeasureTheory.IntegrableOn f (Set.Ioi (N : ℝ)) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hN_pos
  have hnonneg : ∀ t ∈ Set.Ioi (N : ℝ), 0 ≤ f t := fun t ht ↦
    Real.rpow_nonneg (hN_pos.trans ht).le (-r)
  have hcmp := hanti.tsum_comp_add_le_integral N hint hnonneg
  have hsum_eq : (∑' k : ℕ, (1 : ℝ) / ((k + M : ℕ) : ℝ) ^ r) =
      ∑' k : ℕ, f (k + N + 1 : ℕ) := by
    refine tsum_congr fun k ↦ ?_
    have hkM : k + N + 1 = k + M := by omega
    rw [hkM]
    dsimp [f]
    rw [Real.rpow_neg (Nat.cast_nonneg _), one_div]
  have hNM : (N : ℝ) = (M : ℝ) - 1 := by
    have : (N : ℝ) + 1 = M := by exact_mod_cast (by omega : N + 1 = M)
    linarith
  have hint_eq : (∫ x in Set.Ioi (N : ℝ), f x) = ((M : ℝ) - 1) ^ (1 - r) / (r - 1) := by
    dsimp [f]
    rw [integral_Ioi_rpow_of_lt (by linarith) hN_pos, hNM]
    have hr1 : r - 1 ≠ 0 := (sub_pos.mpr hr).ne'
    have hexp : (-r + 1 : ℝ) = 1 - r := by ring
    have hr1' : 1 - r = -(r - 1) := by ring
    rw [hexp, hr1']
    field_simp [hr1]
  rw [hsum_eq, ← hint_eq]
  exact hcmp

/-- For `M ≥ 2`, `∑' k : ℕ, (1 : ℝ) / ((k + M : ℕ) : ℝ) ^ 2 ≤ 1 / ((M : ℝ) - 1)`. -/
theorem tsum_Ici_inv_sq_le (M : ℕ) (hM : 2 ≤ M) :
    ∑' k : ℕ, (1 : ℝ) / ((k + M : ℕ) : ℝ) ^ 2 ≤ 1 / ((M : ℝ) - 1) := by
  have hr := tsum_Ici_inv_rpow_le (by norm_num : (1 : ℝ) < 2) M hM
  have hpow : ((M : ℝ) - 1) ^ (1 - (2 : ℝ)) / ((2 : ℝ) - 1) = 1 / ((M : ℝ) - 1) := by
    rw [show (1 - (2 : ℝ)) = -1 by norm_num, Real.rpow_neg_one,
      show (2 : ℝ) - 1 = 1 by norm_num, div_one, one_div]
  have hlhs : (fun k : ℕ ↦ (1 : ℝ) / ((k + M : ℕ) : ℝ) ^ 2) =
      fun k : ℕ ↦ (1 : ℝ) / ((k + M : ℕ) : ℝ) ^ (2 : ℝ) := by
    ext k; rw [Real.rpow_two]
  rw [hlhs, ← hpow]
  exact hr

end HarmonicZetaBounds

end Papers.arxiv_2606_06068
