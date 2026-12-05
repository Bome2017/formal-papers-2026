module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. Kushaeva, S. Nasyrov, "Comparison of
   hyperbolic metric and triangular ratio metric in a square", arXiv:2602.04733,
   https://arxiv.org/abs/2602.04733. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_04733.Constants
public import Papers.arxiv_2602_04733.SquareGeometry
public import Papers.arxiv_2602_04733.SquareMap

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.Conformal.Hyperbolic.ClosedForm
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Main Hyperbolic and Triangular Ratio Metric Estimates on Opposite Segments

This module proves the main comparison inequality
`Real.tanh ((Complex.domainHyperbolicDist openSquare w1 w2).toReal / 2) < Clambda0 *
Metric.triangularRatioDist openSquare w1 w2`
for points `w1 = u1 - I * a` and `w2 = u2 + I * a` on opposite horizontal sides of `[-a, a]^2`
(`0 < a < 1`, `|u1|, |u2| ≤ a`) satisfying the reflection-dominance condition
`|u1 + u2| ≤ a ^ 2 + u1 * u2`.

## Main declarations

* `eq_13d_iff`, `triangularBoundarySum_opposite_sides`, `triangularRatioDist_opposite_sides`,
  `le_triangularRatioDist_opposite_sides`: exact evaluation of `Metric.triangularRatioDist` on
  opposite horizontal segments under reflection dominance and the lower bound `a ≤ s_K(w1, w2)`.
* `lemma_t6`, `corollary_t7`: the disk-diameter comparison estimate in terms of `Ffun (rOfA a)`
  and the large-`a` case `a0 ≤ a < 1`.
* `remark_rem1`, `lemma_t8`: positivity of the perturbed denominator and the Schwarz-Christoffel
  inverse distortion estimate for `0 < a < a0`.
* `lemma_t9`, `lemma_t10`, `lemma_l5`, `strict_2C_of_opposite_sides`: the quadratic reduction for
  `0 < a < a0` and the unified strict upper bound for all `0 < a < 1`.

## Source correspondence

Formalizes Section 2 (eq. (13), Lemma 5, eq. (17), Corollary 2, Lemma 6, Remark 1, eq. (20),
Lemma 7, Lemma 8, Lemma 9, and the proof of eq. (19)) from `arXiv:2602.04733v2`
(`Kushaeva_Nasyrov_25_05_2026arx.tex`). See `README.md` (`## Formalization Notes`) for
details on the proof adjustments in Corollary 2 and Lemma 6.
-/

@[expose] public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Interval

namespace Papers.arxiv_2602_04733

/-! ### 1. Exact `s_K` Formula on Opposite Horizontal Segments -/

/-- Equivalence between the opposite-segment reflection-dominance condition
`|u1 + u2| ≤ a ^ 2 + u1 * u2` and the two product lower bounds
`1 - a ^ 2 ≤ (1 + u1) * (1 + u2)` and `1 - a ^ 2 ≤ (1 - u1) * (1 - u2)`. -/
theorem eq_13d_iff (a u1 u2 : ℝ) :
    |u1 + u2| ≤ a ^ 2 + u1 * u2 ↔
      1 - a ^ 2 ≤ (1 + u1) * (1 + u2) ∧ 1 - a ^ 2 ≤ (1 - u1) * (1 - u2) := by
  rw [abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩

/-- Points `w1 = u1 - I * a` and `w2 = u2 + I * a` with `0 < a < 1` and `|u1|, |u2| ≤ a` lie in
`openSquare`. -/
theorem opposite_sides_mem_openSquare {a u1 u2 : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hu1 : |u1| ≤ a) (hu2 : |u2| ≤ a) :
    (u1 : ℂ) - I * (a : ℂ) ∈ openSquare ∧ (u2 : ℂ) + I * (a : ℂ) ∈ openSquare := by
  rw [mem_openSquare_iff_abs, mem_openSquare_iff_abs]
  have hw1_re : |((u1 : ℂ) - I * (a : ℂ)).re| = |u1| := by simp
  have hw1_im : |((u1 : ℂ) - I * (a : ℂ)).im| = a := by
    simp [abs_neg, abs_of_pos ha0]
  have hw2_re : |((u2 : ℂ) + I * (a : ℂ)).re| = |u2| := by simp
  have hw2_im : |((u2 : ℂ) + I * (a : ℂ)).im| = a := by
    simp [abs_of_pos ha0]
  exact ⟨⟨by rw [hw1_re]; exact hu1.trans_lt ha1, by rw [hw1_im]; exact ha1⟩,
    ⟨by rw [hw2_re]; exact hu2.trans_lt ha1, by rw [hw2_im]; exact ha1⟩⟩

/-- For `0 < a`, the opposite-side points `u1 - I * a` and `u2 + I * a` are distinct. -/
theorem opposite_sides_ne {a u1 u2 : ℝ} (ha0 : 0 < a) :
    (u1 : ℂ) - I * (a : ℂ) ≠ (u2 : ℂ) + I * (a : ℂ) := by
  intro h
  have him := congrArg Complex.im h
  simp at him
  linarith

private lemma norm_eq_sqrt_re_sq_add_im_sq (z : ℂ) : ‖z‖ = √(z.re ^ 2 + z.im ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply, ← sq, ← sq]

/-- Distance between opposite-side points `u1 - I * a` and `u2 + I * a`. -/
theorem dist_opposite_sides (a u1 u2 : ℝ) :
    dist ((u1 : ℂ) - I * (a : ℂ)) ((u2 : ℂ) + I * (a : ℂ)) = √((u1 - u2) ^ 2 + 4 * a ^ 2) := by
  rw [dist_eq_norm, norm_eq_sqrt_re_sq_add_im_sq]
  congr 1
  simp
  ring

/-- Side-reflection distance `D1` on opposite horizontal segments. -/
theorem D1_opposite_sides (a u1 u2 : ℝ) :
    D1 ((u1 : ℂ) - I * (a : ℂ)) ((u2 : ℂ) + I * (a : ℂ)) = √((u1 - u2) ^ 2 + 4) := by
  rw [D1_def, norm_eq_sqrt_re_sq_add_im_sq]
  congr 1
  simp
  ring

/-- Side-reflection distance `D3` on opposite horizontal segments equals `D1`. -/
theorem D3_opposite_sides (a u1 u2 : ℝ) :
    D3 ((u1 : ℂ) - I * (a : ℂ)) ((u2 : ℂ) + I * (a : ℂ)) = √((u1 - u2) ^ 2 + 4) := by
  rw [D3_def, norm_eq_sqrt_re_sq_add_im_sq]
  congr 1
  simp
  ring

/-- Under `|u1 + u2| ≤ a ^ 2 + u1 * u2`, `D1 ≤ D2` on opposite horizontal segments. -/
theorem D1_le_D2_opposite_sides {a u1 u2 : ℝ} (h13 : |u1 + u2| ≤ a ^ 2 + u1 * u2) :
    D1 ((u1 : ℂ) - I * (a : ℂ)) ((u2 : ℂ) + I * (a : ℂ)) ≤
      D2 ((u1 : ℂ) - I * (a : ℂ)) ((u2 : ℂ) + I * (a : ℂ)) := by
  have hprod := ((eq_13d_iff a u1 u2).mp h13).1
  rw [D1_opposite_sides, D2_def, norm_eq_sqrt_re_sq_add_im_sq]
  refine Real.sqrt_le_sqrt ?_
  have hsq : (((u1 : ℂ) - I * (a : ℂ) + conj ((u2 : ℂ) + I * (a : ℂ)) + 2).re) ^ 2 +
      (((u1 : ℂ) - I * (a : ℂ) + conj ((u2 : ℂ) + I * (a : ℂ)) + 2).im) ^ 2 =
      (u1 - u2) ^ 2 + 4 * ((1 + u1) * (1 + u2) + a ^ 2) := by
    simp
    ring
  rw [hsq]
  linarith

/-- Under `|u1 + u2| ≤ a ^ 2 + u1 * u2`, `D1 ≤ D4` on opposite horizontal segments. -/
theorem D1_le_D4_opposite_sides {a u1 u2 : ℝ} (h13 : |u1 + u2| ≤ a ^ 2 + u1 * u2) :
    D1 ((u1 : ℂ) - I * (a : ℂ)) ((u2 : ℂ) + I * (a : ℂ)) ≤
      D4 ((u1 : ℂ) - I * (a : ℂ)) ((u2 : ℂ) + I * (a : ℂ)) := by
  have hprod := ((eq_13d_iff a u1 u2).mp h13).2
  rw [D1_opposite_sides, D4_def, norm_eq_sqrt_re_sq_add_im_sq]
  refine Real.sqrt_le_sqrt ?_
  have hsq : (((u1 : ℂ) - I * (a : ℂ) + conj ((u2 : ℂ) + I * (a : ℂ)) - 2).re) ^ 2 +
      (((u1 : ℂ) - I * (a : ℂ) + conj ((u2 : ℂ) + I * (a : ℂ)) - 2).im) ^ 2 =
      (u1 - u2) ^ 2 + 4 * ((1 - u1) * (1 - u2) + a ^ 2) := by
    simp
    ring
  rw [hsq]
  linarith

/-- Exact formula for `Metric.triangularBoundarySum openSquare` on opposite horizontal segments
under `|u1 + u2| ≤ a ^ 2 + u1 * u2`. -/
theorem triangularBoundarySum_opposite_sides {a u1 u2 : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hu1 : |u1| ≤ a) (hu2 : |u2| ≤ a) (h13 : |u1 + u2| ≤ a ^ 2 + u1 * u2) :
    Metric.triangularBoundarySum openSquare ((u1 : ℂ) - I * (a : ℂ)) ((u2 : ℂ) + I * (a : ℂ)) =
      √((u1 - u2) ^ 2 + 4) := by
  obtain ⟨hw1, hw2⟩ := opposite_sides_mem_openSquare ha0 ha1 hu1 hu2
  rw [triangularBoundarySum_openSquare_eq_min hw1 hw2]
  have h12 : D1 ((u1 : ℂ) - I * (a : ℂ)) ((u2 : ℂ) + I * (a : ℂ)) ≤
      D2 ((u1 : ℂ) - I * (a : ℂ)) ((u2 : ℂ) + I * (a : ℂ)) :=
    D1_le_D2_opposite_sides h13
  have h14 : D1 ((u1 : ℂ) - I * (a : ℂ)) ((u2 : ℂ) + I * (a : ℂ)) ≤
      D4 ((u1 : ℂ) - I * (a : ℂ)) ((u2 : ℂ) + I * (a : ℂ)) :=
    D1_le_D4_opposite_sides h13
  have h13_eq : D1 ((u1 : ℂ) - I * (a : ℂ)) ((u2 : ℂ) + I * (a : ℂ)) =
      D3 ((u1 : ℂ) - I * (a : ℂ)) ((u2 : ℂ) + I * (a : ℂ)) := by
    rw [D1_opposite_sides, D3_opposite_sides]
  rw [min_eq_left h12, ← h13_eq, min_eq_left h14, min_self, D1_opposite_sides]

/-- Exact formula for `Metric.triangularRatioDist openSquare` on opposite horizontal segments under
`|u1 + u2| ≤ a ^ 2 + u1 * u2`. -/
theorem triangularRatioDist_opposite_sides {a u1 u2 : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hu1 : |u1| ≤ a) (hu2 : |u2| ≤ a) (h13 : |u1 + u2| ≤ a ^ 2 + u1 * u2) :
    Metric.triangularRatioDist openSquare ((u1 : ℂ) - I * (a : ℂ)) ((u2 : ℂ) + I * (a : ℂ)) =
      √((u1 - u2) ^ 2 + 4 * a ^ 2) / √((u1 - u2) ^ 2 + 4) := by
  rw [Metric.triangularRatioDist_def, dist_opposite_sides,
    triangularBoundarySum_opposite_sides ha0 ha1 hu1 hu2 h13]

/-- Lower bound `a ≤ s_K(w1, w2)` on opposite horizontal segments under
`|u1 + u2| ≤ a ^ 2 + u1 * u2`. -/
theorem le_triangularRatioDist_opposite_sides {a u1 u2 : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hu1 : |u1| ≤ a) (hu2 : |u2| ≤ a) (h13 : |u1 + u2| ≤ a ^ 2 + u1 * u2) :
    a ≤ Metric.triangularRatioDist openSquare
      ((u1 : ℂ) - I * (a : ℂ)) ((u2 : ℂ) + I * (a : ℂ)) := by
  rw [triangularRatioDist_opposite_sides ha0 ha1 hu1 hu2 h13]
  have hden_pos : 0 < √((u1 - u2) ^ 2 + 4) := Real.sqrt_pos.mpr (by positivity)
  rw [le_div_iff₀ hden_pos]
  have hsq : (a * √((u1 - u2) ^ 2 + 4)) ^ 2 ≤ (√((u1 - u2) ^ 2 + 4 * a ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    have h1a : 0 ≤ 1 - a ^ 2 := by nlinarith
    nlinarith [sq_nonneg (u1 - u2)]
  nlinarith [mul_nonneg ha0.le hden_pos.le, Real.sqrt_nonneg ((u1 - u2) ^ 2 + 4 * a ^ 2)]

/-- Strict positivity of `s_K(w1, w2)` on opposite horizontal segments under
`|u1 + u2| ≤ a ^ 2 + u1 * u2`. -/
theorem triangularRatioDist_opposite_sides_pos {a u1 u2 : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hu1 : |u1| ≤ a) (hu2 : |u2| ≤ a) (h13 : |u1 + u2| ≤ a ^ 2 + u1 * u2) :
    0 < Metric.triangularRatioDist openSquare
      ((u1 : ℂ) - I * (a : ℂ)) ((u2 : ℂ) + I * (a : ℂ)) :=
  ha0.trans_le (le_triangularRatioDist_opposite_sides ha0 ha1 hu1 hu2 h13)

/-! ### 2. Preimage Bounds, Disk Diameter Comparison, and the Large-`a` Case -/

/-- Any point `w` in the closed subsquare `[-a, a]^2` (`0 ≤ a < 1`) has conformal preimage
satisfying `‖squareInv w‖ ≤ rOfA a`. -/
theorem norm_squareInv_le_rOfA {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a < 1) {w : ℂ}
    (hre : |w.re| ≤ a) (him : |w.im| ≤ a) :
    ‖squareInv w‖ ≤ rOfA a := by
  have hr := rOfA_mem_Ico ha0 ha1
  have ha_eq : (∫ t in (0 : ℝ)..rOfA a, (1 - t ^ 4) ^ (-1 / 2 : ℝ)) /
      (Real.sqrt 2 * ∫ t in (0 : ℝ)..1, (1 + t ^ 4) ^ (-1 / 2 : ℝ)) = a := by
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    rw [← Bfun_def, ← Cconst_def, Bfun_rOfA ha0 ha1]
    field_simp [h2, Cconst_pos.ne']
  exact norm_squareInv_le_of_mem_square hr.1 hr.2
    (by rw [ha_eq]; exact hre) (by rw [ha_eq]; exact him)

/-- Preimage disk containment for opposite horizontal segments: `‖squareInv w1‖ ≤ rOfA a` and
`‖squareInv w2‖ ≤ rOfA a`. -/
theorem norm_squareInv_opposite_sides_le {a u1 u2 : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hu1 : |u1| ≤ a) (hu2 : |u2| ≤ a) :
    ‖squareInv ((u1 : ℂ) - I * (a : ℂ))‖ ≤ rOfA a ∧
      ‖squareInv ((u2 : ℂ) + I * (a : ℂ))‖ ≤ rOfA a := by
  have hw1_re : |((u1 : ℂ) - I * (a : ℂ)).re| ≤ a := by simpa using hu1
  have hw1_im : |((u1 : ℂ) - I * (a : ℂ)).im| ≤ a := by
    simp [abs_neg, abs_of_pos ha0]
  have hw2_re : |((u2 : ℂ) + I * (a : ℂ)).re| ≤ a := by simpa using hu2
  have hw2_im : |((u2 : ℂ) + I * (a : ℂ)).im| ≤ a := by
    simp [abs_of_pos ha0]
  exact ⟨norm_squareInv_le_rOfA ha0.le ha1 hw1_re hw1_im,
    norm_squareInv_le_rOfA ha0.le ha1 hw2_re hw2_im⟩

/-- Pseudohyperbolic diameter bound on `‖z‖ ≤ r` (`r < 1`):
`‖z1 - z2‖ / ‖1 - conj z2 * z1‖ ≤ 2 * r / (1 + r ^ 2)`. -/
theorem pseudoHyperbolic_le_of_norm_le {r : ℝ} (hr1 : r < 1) {z1 z2 : ℂ}
    (hz1 : ‖z1‖ ≤ r) (hz2 : ‖z2‖ ≤ r) :
    ‖z1 - z2‖ / ‖1 - conj z2 * z1‖ ≤ 2 * r / (1 + r ^ 2) := by
  set r1 : ℝ := ‖z1‖
  set r2 : ℝ := ‖z2‖
  have hr1_lt : r1 < 1 := hz1.trans_lt hr1
  have hr2_lt : r2 < 1 := hz2.trans_lt hr1
  have h1r1 : 0 < 1 - r1 ^ 2 := by nlinarith [norm_nonneg z1]
  have h1r2 : 0 < 1 - r2 ^ 2 := by nlinarith [norm_nonneg z2]
  have hident : ‖1 - conj z2 * z1‖ ^ 2 - ‖z1 - z2‖ ^ 2 = (1 - r1 ^ 2) * (1 - r2 ^ 2) := by
    simp only [r1, r2, Complex.sq_norm, Complex.normSq_apply, sub_re, sub_im, one_re, one_im,
      mul_re, mul_im, conj_re, conj_im]
    ring
  have hden_le : ‖1 - conj z2 * z1‖ ≤ 1 + r1 * r2 := by
    calc ‖1 - conj z2 * z1‖ ≤ ‖(1 : ℂ)‖ + ‖conj z2 * z1‖ := norm_sub_le _ _
      _ = 1 + r1 * r2 := by simp [r1, r2, mul_comm]
  have hden_pos : 0 < ‖1 - conj z2 * z1‖ := by
    have h1 : 0 < 1 - r1 * r2 := by nlinarith [norm_nonneg z1, norm_nonneg z2]
    have h2 : 1 - r1 * r2 ≤ ‖1 - conj z2 * z1‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (conj z2 * z1)
      simpa [r1, r2, mul_comm] using htri
    exact h1.trans_le h2
  have hsq1 : (‖z1 - z2‖ * (1 + r1 * r2)) ^ 2 ≤ (‖1 - conj z2 * z1‖ * (r1 + r2)) ^ 2 := by
    have hD_le : ‖1 - conj z2 * z1‖ ^ 2 ≤ (1 + r1 * r2) ^ 2 := by
      nlinarith [norm_nonneg (1 - conj z2 * z1), norm_nonneg z1, norm_nonneg z2]
    have hP : 0 < (1 - r1 ^ 2) * (1 - r2 ^ 2) := mul_pos h1r1 h1r2
    have halg : (‖1 - conj z2 * z1‖ * (r1 + r2)) ^ 2 - (‖z1 - z2‖ * (1 + r1 * r2)) ^ 2 =
        (1 - r1 ^ 2) * (1 - r2 ^ 2) * ((1 + r1 * r2) ^ 2 - ‖1 - conj z2 * z1‖ ^ 2) := by
      have hsub : ‖z1 - z2‖ ^ 2 = ‖1 - conj z2 * z1‖ ^ 2 - (1 - r1 ^ 2) * (1 - r2 ^ 2) := by
        linarith
      rw [mul_pow, mul_pow, hsub]
      ring
    nlinarith
  have hstep1 : ‖z1 - z2‖ / ‖1 - conj z2 * z1‖ ≤ (r1 + r2) / (1 + r1 * r2) := by
    have h1r1r2 : 0 < 1 + r1 * r2 := by positivity
    rw [div_le_div_iff₀ hden_pos h1r1r2]
    nlinarith [mul_nonneg (norm_nonneg (z1 - z2)) h1r1r2.le,
      mul_nonneg hden_pos.le (add_nonneg (norm_nonneg z1) (norm_nonneg z2))]
  have hstep2 : (r1 + r2) / (1 + r1 * r2) ≤ 2 * r / (1 + r ^ 2) := by
    have h1r1r2 : 0 < 1 + r1 * r2 := by positivity
    have h1r2' : 0 < 1 + r ^ 2 := by positivity
    rw [div_le_div_iff₀ h1r1r2 h1r2']
    have hdiff : 2 * r * (1 + r1 * r2) - (r1 + r2) * (1 + r ^ 2) =
        (r - r1) * (1 - r * r2) + (r - r2) * (1 - r * r1) := by ring
    have ht1 : 0 ≤ (r - r1) * (1 - r * r2) := mul_nonneg (by linarith) (by nlinarith)
    have ht2 : 0 ≤ (r - r2) * (1 - r * r1) := mul_nonneg (by linarith) (by nlinarith)
    linarith
  exact hstep1.trans hstep2

/-- Disk-diameter hyperbolic distance bound on opposite horizontal segments:
`tanh (ρ_K(w1, w2) / 2) ≤ 2 * rOfA a / (1 + rOfA a ^ 2)`. -/
theorem tanh_half_domainHyperbolicDist_opposite_sides_le {a u1 u2 : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hu1 : |u1| ≤ a) (hu2 : |u2| ≤ a) :
    Real.tanh ((Complex.domainHyperbolicDist openSquare
      ((u1 : ℂ) - I * (a : ℂ)) ((u2 : ℂ) + I * (a : ℂ))).toReal / 2) ≤
      2 * rOfA a / (1 + rOfA a ^ 2) := by
  obtain ⟨hw1, hw2⟩ := opposite_sides_mem_openSquare ha0 ha1 hu1 hu2
  obtain ⟨hz1, hz2⟩ := norm_squareInv_opposite_sides_le ha0 ha1 hu1 hu2
  have hr := rOfA_mem_Ioo ha0 ha1
  rw [tanh_half_domainHyperbolicDist_openSquare hw1 hw2]
  exact pseudoHyperbolic_le_of_norm_le hr.2 hz1 hz2

/-- Upper comparison bound in terms of `Ffun (rOfA a)` for points on opposite horizontal segments
satisfying `|u1 + u2| ≤ a ^ 2 + u1 * u2`. -/
theorem lemma_t6 {a u1 u2 : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hu1 : |u1| ≤ a) (hu2 : |u2| ≤ a)
    (h13 : |u1 + u2| ≤ a ^ 2 + u1 * u2) :
    Real.tanh ((Complex.domainHyperbolicDist openSquare
      ((u1 : ℂ) - I * (a : ℂ)) ((u2 : ℂ) + I * (a : ℂ))).toReal / 2) /
      Metric.triangularRatioDist openSquare ((u1 : ℂ) - I * (a : ℂ)) ((u2 : ℂ) + I * (a : ℂ)) ≤
      Clambda0 * Ffun (rOfA a) := by
  have htanh := tanh_half_domainHyperbolicDist_opposite_sides_le ha0 ha1 hu1 hu2
  have hs_ge := le_triangularRatioDist_opposite_sides ha0 ha1 hu1 hu2 h13
  have hr := rOfA_mem_Ioo ha0 ha1
  have hr_pos : 0 ≤ 2 * rOfA a / (1 + rOfA a ^ 2) := by
    have : 0 < rOfA a := hr.1
    positivity
  have hdiv : Real.tanh ((Complex.domainHyperbolicDist openSquare
        ((u1 : ℂ) - I * (a : ℂ)) ((u2 : ℂ) + I * (a : ℂ))).toReal / 2) /
        Metric.triangularRatioDist openSquare ((u1 : ℂ) - I * (a : ℂ)) ((u2 : ℂ) + I * (a : ℂ)) ≤
      (2 * rOfA a / (1 + rOfA a ^ 2)) / a :=
    div_le_div₀ hr_pos htanh ha0 hs_ge
  have hB : Bfun (rOfA a) = √2 * Cconst * a := Bfun_rOfA ha0.le ha1
  have hB_pos : 0 < Bfun (rOfA a) := Bfun_pos hr.1 hr.2.le
  have h_eq : (2 * rOfA a / (1 + rOfA a ^ 2)) / a = Clambda0 * Ffun (rOfA a) := by
    rw [Clambda0_def, Ffun_def]
    have h2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    have hC : Cconst ≠ 0 := Cconst_pos.ne'
    have h1r : 1 + rOfA a ^ 2 ≠ 0 := by positivity
    calc (2 * rOfA a / (1 + rOfA a ^ 2)) / a
        = (2 * rOfA a / (1 + rOfA a ^ 2)) / (Bfun (rOfA a) / (√2 * Cconst)) := by
          rw [hB]
          field_simp [h2, hC, h1r, ha0.ne']
      _ = 2 * Cconst * (√2 * rOfA a / ((1 + rOfA a ^ 2) * Bfun (rOfA a))) := by
          field_simp [hB_pos.ne', h1r, h2, hC]
  exact hdiv.trans_eq h_eq

/-- Strict comparison inequality on opposite horizontal segments in the large-`a` regime
`a0 ≤ a < 1` under `|u1 + u2| ≤ a ^ 2 + u1 * u2`. -/
theorem corollary_t7 {a u1 u2 : ℝ} (ha0 : a0 ≤ a) (ha1 : a < 1) (hu1 : |u1| ≤ a) (hu2 : |u2| ≤ a)
    (h13 : |u1 + u2| ≤ a ^ 2 + u1 * u2) :
    Real.tanh ((Complex.domainHyperbolicDist openSquare
      ((u1 : ℂ) - I * (a : ℂ)) ((u2 : ℂ) + I * (a : ℂ))).toReal / 2) <
      Clambda0 * Metric.triangularRatioDist openSquare
        ((u1 : ℂ) - I * (a : ℂ)) ((u2 : ℂ) + I * (a : ℂ)) := by
  have ha_pos : 0 < a := lt_of_lt_of_le a0_mem_Ioo.1 ha0
  have hs_pos := triangularRatioDist_opposite_sides_pos ha_pos ha1 hu1 hu2 h13
  have ht6 := lemma_t6 ha_pos ha1 hu1 hu2 h13
  have hr_ge : r0 ≤ rOfA a := by
    rcases eq_or_lt_of_le ha0 with rfl | hlt
    · rw [rOfA_a0]
    · rw [← rOfA_a0]
      exact (rOfA_strictMonoOn ⟨a0_mem_Ioo.1.le, a0_mem_Ioo.2⟩ ⟨ha_pos.le, ha1⟩ hlt).le
  have hr_lt : rOfA a < 1 := (rOfA_mem_Ioo ha_pos ha1).2
  have hF_lt : Ffun (rOfA a) < 1 := Ffun_lt_one_of_ge hr_ge hr_lt
  have hlt_div : Real.tanh ((Complex.domainHyperbolicDist openSquare
        ((u1 : ℂ) - I * (a : ℂ)) ((u2 : ℂ) + I * (a : ℂ))).toReal / 2) /
        Metric.triangularRatioDist openSquare ((u1 : ℂ) - I * (a : ℂ)) ((u2 : ℂ) + I * (a : ℂ)) <
      Clambda0 := by
    have hmul : Clambda0 * Ffun (rOfA a) < Clambda0 := by
      simpa using mul_lt_mul_of_pos_left hF_lt Clambda0_pos
    exact ht6.trans_lt hmul
  exact (div_lt_iff₀ hs_pos).mp hlt_div

/-- Non-strict comparison inequality on opposite horizontal segments for `a0 ≤ a < 1`. -/
theorem corollary_t7_le {a u1 u2 : ℝ} (ha0 : a0 ≤ a) (ha1 : a < 1) (hu1 : |u1| ≤ a)
    (hu2 : |u2| ≤ a) (h13 : |u1 + u2| ≤ a ^ 2 + u1 * u2) :
    Real.tanh ((Complex.domainHyperbolicDist openSquare
      ((u1 : ℂ) - I * (a : ℂ)) ((u2 : ℂ) + I * (a : ℂ))).toReal / 2) ≤
      Clambda0 * Metric.triangularRatioDist openSquare
        ((u1 : ℂ) - I * (a : ℂ)) ((u2 : ℂ) + I * (a : ℂ)) :=
  (corollary_t7 ha0 ha1 hu1 hu2 h13).le

/-! ### 3. Conformal Inverse Distortion and Denominator Positivity for `0 < a < a0` -/

private lemma rOfA_mem_Ioo_r0 {a : ℝ} (ha0 : 0 < a) (ha_lt : a < a0) :
    rOfA a ∈ Ioo 0 r0 := by
  have ha1 : a < 1 := ha_lt.trans a0_mem_Ioo.2
  refine ⟨(rOfA_mem_Ioo ha0 ha1).1, ?_⟩
  rw [← rOfA_a0]
  exact rOfA_strictMonoOn ⟨ha0.le, ha1⟩ ⟨a0_mem_Ioo.1.le, a0_mem_Ioo.2⟩ ha_lt

private lemma rOfA_pow_four_lt_sixth {a : ℝ} (ha0 : 0 < a) (ha_lt : a < a0) :
    rOfA a ^ 4 < 1 / 6 := by
  have hr := rOfA_mem_Ioo_r0 ha0 ha_lt
  have h1 : rOfA a ^ 4 < r0 ^ 4 := pow_lt_pow_left₀ hr.2 hr.1.le (by norm_num)
  have h2 : r0 ^ 4 < 1 / 6 := by norm_num [r0_def]
  exact h1.trans h2

/-- Lipschitz distortion bound `‖squareInv w1 - squareInv w2‖ ≤ Cconst * (1 + Afun r) * ‖w1 - w2‖`
for any `w1, w2 ∈ [-a, a]^2` when `0 < a < a0`. -/
theorem norm_squareInv_sub_squareInv_le {a : ℝ} (ha0 : 0 < a) (ha_lt : a < a0) {w1 w2 : ℂ}
    (hw1_re : |w1.re| ≤ a) (hw1_im : |w1.im| ≤ a) (hw2_re : |w2.re| ≤ a) (hw2_im : |w2.im| ≤ a) :
    ‖squareInv w1 - squareInv w2‖ ≤ Cconst * (1 + Afun (rOfA a)) * ‖w1 - w2‖ := by
  set r : ℝ := rOfA a
  have ha1 : a < 1 := ha_lt.trans a0_mem_Ioo.2
  have hr_mem : r ∈ Ioo 0 r0 := rOfA_mem_Ioo_r0 ha0 ha_lt
  have hr1 : r < 1 := hr_mem.2.trans r0_mem_Ioo.2
  let γ : ℝ → ℂ := fun t => ((1 - t : ℝ) : ℂ) * w1 + (t : ℂ) * w2
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ openSquare ∧ ‖squareInv (γ t)‖ ≤ r := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hre : |(γ t).re| ≤ a := by
      have hre_eq : (γ t).re = (1 - t) * w1.re + t * w2.re := by simp [γ]
      rw [hre_eq]
      calc |(1 - t) * w1.re + t * w2.re|
          ≤ |(1 - t) * w1.re| + |t * w2.re| := abs_add_le _ _
        _ = (1 - t) * |w1.re| + t * |w2.re| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ht1, abs_of_nonneg ht0]
        _ ≤ (1 - t) * a + t * a := by gcongr
        _ = a := by ring
    have him : |(γ t).im| ≤ a := by
      have him_eq : (γ t).im = (1 - t) * w1.im + t * w2.im := by simp [γ]
      rw [him_eq]
      calc |(1 - t) * w1.im + t * w2.im|
          ≤ |(1 - t) * w1.im| + |t * w2.im| := abs_add_le _ _
        _ = (1 - t) * |w1.im| + t * |w2.im| := by
            rw [abs_mul, abs_mul, abs_of_nonneg ht1, abs_of_nonneg ht0]
        _ ≤ (1 - t) * a + t * a := by gcongr
        _ = a := by ring
    exact ⟨mem_openSquare_iff_abs.mpr ⟨hre.trans_lt ha1, him.trans_lt ha1⟩,
      norm_squareInv_le_rOfA ha0.le ha1 hre him⟩
  let g' : ℝ → ℂ := fun t =>
    (w2 - w1) * ((Cconst : ℂ) * (1 + squareInv (γ t) ^ 4) ^ (1 / 2 : ℂ))
  have hderiv : ∀ t ∈ [[(0 : ℝ), 1]],
      HasDerivAt (fun s : ℝ => squareInv (γ s)) (g' t) t := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hγ_d : HasDerivAt γ (w2 - w1) t := by
      have h1 : HasDerivAt (fun s : ℝ => ((1 - s : ℝ) : ℂ) * w1) (((-1 : ℝ) : ℂ) * w1) t := by
        simpa using (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).ofReal_comp).mul_const w1
      have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * w2) w2 t := by
        simpa using (hasDerivAt_id t).ofReal_comp.mul_const w2
      refine (h1.add h2).congr_deriv ?_
      push_cast
      ring
    have hinv_d := hasDerivAt_squareInv (hγ_mem t ht).1
    rw [← Cconst_def] at hinv_d
    exact (hinv_d.scomp t hγ_d).congr_deriv (by rw [smul_eq_mul])
  have hg'_cont : ContinuousOn g' (Icc 0 1) := by
    have hγ_cont : Continuous γ := by fun_prop
    have hinv_cont : ContinuousOn (fun t : ℝ => squareInv (γ t)) (Icc 0 1) :=
      differentiableOn_squareInv.continuousOn.comp hγ_cont.continuousOn
        (fun t ht => (hγ_mem t ht).1)
    have hpow_cont : ContinuousOn (fun t : ℝ => (1 + squareInv (γ t) ^ 4) ^ (1 / 2 : ℂ))
        (Icc 0 1) := by
      refine ContinuousOn.cpow_const (continuousOn_const.add (hinv_cont.pow 4)) fun t ht => ?_
      have hball : squareInv (γ t) ∈ Metric.ball (0 : ℂ) 1 :=
        mem_ball_zero_iff.mpr ((hγ_mem t ht).2.trans_lt hr1)
      exact Complex.mem_slitPlane_iff.mpr (Or.inl (one_add_pow_four_re_pos hball))
    exact continuousOn_const.mul (continuousOn_const.mul hpow_cont)
  have hint_eq : squareInv w2 - squareInv w1 = ∫ t in (0 : ℝ)..1, g' t := by
    have h0 : γ 0 = w1 := by simp [γ]
    have h1 : γ 1 = w2 := by simp [γ]
    rw [← h0, ← h1]
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hg'_cont.intervalIntegrable_of_Icc zero_le_one)).symm
  have hint_norm : ‖squareInv w1 - squareInv w2‖ ≤ ∫ t in (0 : ℝ)..1, ‖g' t‖ := by
    rw [norm_sub_rev, hint_eq]
    exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
  have hbound : ∫ t in (0 : ℝ)..1, ‖g' t‖ ≤ Cconst * (1 + Afun r) * ‖w1 - w2‖ := by
    have hmono : (∫ t in (0 : ℝ)..1, ‖g' t‖) ≤
        ∫ t in (0 : ℝ)..1, Cconst * (1 + Afun r) * ‖w1 - w2‖ := by
      refine intervalIntegral.integral_mono_on zero_le_one
        (hg'_cont.intervalIntegrable_of_Icc zero_le_one).norm
        intervalIntegrable_const fun t ht => ?_
      dsimp only [g']
      rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg Cconst_pos.le,
        norm_sub_rev w2 w1]
      have hcp : ‖(1 + squareInv (γ t) ^ 4) ^ (1 / 2 : ℂ)‖ ≤ 1 + Afun r := by
        have hce : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by push_cast; rfl
        rw [hce, Complex.norm_cpow_real, ← Real.sqrt_eq_rpow, Afun_def, add_sub_cancel]
        refine Real.sqrt_le_sqrt ?_
        calc ‖1 + squareInv (γ t) ^ 4‖ ≤ ‖(1 : ℂ)‖ + ‖squareInv (γ t) ^ 4‖ := norm_add_le _ _
          _ = 1 + ‖squareInv (γ t)‖ ^ 4 := by rw [norm_one, norm_pow]
          _ ≤ 1 + r ^ 4 := by gcongr; exact (hγ_mem t ht).2
      have hC0 : 0 ≤ Cconst := Cconst_pos.le
      calc ‖w1 - w2‖ * (Cconst * ‖(1 + squareInv (γ t) ^ 4) ^ (1 / 2 : ℂ)‖)
          ≤ ‖w1 - w2‖ * (Cconst * (1 + Afun r)) := by gcongr
        _ = Cconst * (1 + Afun r) * ‖w1 - w2‖ := by ring
    simpa using hmono
  exact hint_norm.trans hbound

private lemma rawSquareMap_eq_integral {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    rawSquareMap z = ∫ t in (0 : ℝ)..1, z * squareIntegrand ((t : ℂ) * z) := by
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have hmem_seg : ∀ t ∈ [[(0 : ℝ), 1]], (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := by
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    nlinarith [ht.2, norm_nonneg z]
  have hderiv : ∀ t ∈ [[(0 : ℝ), 1]],
      HasDerivAt (fun s : ℝ => rawSquareMap ((s : ℂ) * z))
        (z * squareIntegrand ((t : ℂ) * z)) t := by
    intro t ht
    have hmul : HasDerivAt (fun s : ℝ => (s : ℂ) * z) z t := by
      simpa using (hasDerivAt_id t).ofReal_comp.mul_const z
    exact ((hasDerivAt_rawSquareMap (hmem_seg t ht)).scomp t hmul).congr_deriv
      (by rw [smul_eq_mul])
  have hint_c : IntervalIntegrable (fun t : ℝ => z * squareIntegrand ((t : ℂ) * z)) volume 0 1 := by
    have hc : ContinuousOn (fun t : ℝ => z * squareIntegrand ((t : ℂ) * z)) (Icc 0 1) :=
      continuousOn_const.mul (differentiableOn_squareIntegrand.continuousOn.comp
        (continuous_ofReal.mul continuous_const).continuousOn
        fun t ht => hmem_seg t (uIcc_of_le (zero_le_one' ℝ) ▸ ht))
    exact hc.intervalIntegrable_of_Icc zero_le_one
  simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_c).symm

/-- Linearization error bound `‖squareInv w - Cconst * w‖ ≤ Afun (rOfA a) * Bfun (rOfA a)` for
any `w ∈ [-a, a]^2` when `0 < a < a0`. -/
theorem norm_squareInv_sub_Cconst_mul_le {a : ℝ} (ha0 : 0 < a) (ha_lt : a < a0) {w : ℂ}
    (hw_re : |w.re| ≤ a) (hw_im : |w.im| ≤ a) :
    ‖squareInv w - (Cconst : ℂ) * w‖ ≤ Afun (rOfA a) * Bfun (rOfA a) := by
  set r : ℝ := rOfA a
  have ha1 : a < 1 := ha_lt.trans a0_mem_Ioo.2
  have hr_mem : r ∈ Ioo 0 r0 := rOfA_mem_Ioo_r0 ha0 ha_lt
  have hr1 : r < 1 := hr_mem.2.trans r0_mem_Ioo.2
  have hr4_lt : r ^ 4 < 1 / 6 := rOfA_pow_four_lt_sixth ha0 ha_lt
  have hw_open : w ∈ openSquare :=
    mem_openSquare_iff_abs.mpr ⟨hw_re.trans_lt ha1, hw_im.trans_lt ha1⟩
  set z : ℂ := squareInv w
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := bijOn_squareInv.mapsTo hw_open
  have hz_norm : ‖z‖ ≤ r := norm_squareInv_le_rOfA ha0.le ha1 hw_re hw_im
  have hmem_seg : ∀ t ∈ Icc (0 : ℝ) 1, (t : ℂ) * z ∈ Metric.ball (0 : ℂ) 1 := fun t ht => by
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
    exact (mul_le_mul ht.2 hz_norm (norm_nonneg z) zero_le_one).trans_lt (by simpa using hr1)
  have hCw : (Cconst : ℂ) * w = rawSquareMap z := by
    have hsm : squareMap z = ((Cconst⁻¹ : ℝ) : ℂ) * rawSquareMap z := by
      rw [squareMap_def, ← Cconst_def]
    rw [← squareMap_squareInv hw_open, hsm, ← mul_assoc, ← ofReal_mul,
      mul_inv_cancel₀ Cconst_pos.ne', ofReal_one, one_mul]
  have hdiff_eq : z - (Cconst : ℂ) * w =
      ∫ t in (0 : ℝ)..1, z * (1 - squareIntegrand ((t : ℂ) * z)) := by
    rw [hCw, rawSquareMap_eq_integral hz_ball]
    have hconst : z = ∫ _t in (0 : ℝ)..1, z := by simp
    have hc_int : IntervalIntegrable (fun t : ℝ => z * squareIntegrand ((t : ℂ) * z))
        volume 0 1 :=
      (continuousOn_const.mul (differentiableOn_squareIntegrand.continuousOn.comp
        (continuous_ofReal.mul continuous_const).continuousOn hmem_seg)).intervalIntegrable_of_Icc
        zero_le_one
    conv_lhs => lhs; rw [hconst]
    rw [← intervalIntegral.integral_sub intervalIntegrable_const hc_int]
    exact intervalIntegral.integral_congr fun t _ => by ring
  have hint_rhs : IntervalIntegrable (fun t : ℝ => z * (1 - squareIntegrand ((t : ℂ) * z)))
      volume 0 1 :=
    (continuousOn_const.mul (continuousOn_const.sub
      (differentiableOn_squareIntegrand.continuousOn.comp
        (continuous_ofReal.mul continuous_const).continuousOn hmem_seg))).intervalIntegrable_of_Icc
      zero_le_one
  have hnorm_le : ‖z - (Cconst : ℂ) * w‖ ≤
      ∫ t in (0 : ℝ)..1, ‖z * (1 - squareIntegrand ((t : ℂ) * z))‖ := by
    rw [hdiff_eq]
    exact intervalIntegral.norm_integral_le_integral_norm zero_le_one
  have h1r4 : 0 < 1 - r ^ 4 := by linarith
  have hpt : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖z * (1 - squareIntegrand ((t : ℂ) * z))‖ ≤ (r ^ 5 / (1 - r ^ 4)) * t ^ 4 := by
    intro t ht
    let ζ : ℂ := (t : ℂ) * z
    have hζ_norm : ‖ζ‖ ≤ t * r := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact mul_le_mul_of_nonneg_left hz_norm ht.1
    have hζ_ball : ζ ∈ Metric.ball (0 : ℂ) 1 := hmem_seg t ht
    have hre_pos : 0 < (1 + ζ ^ 4).re := one_add_pow_four_re_pos hζ_ball
    have hne : 1 + ζ ^ 4 ≠ 0 := by
      intro h0
      rw [h0, zero_re] at hre_pos
      exact lt_irrefl 0 hre_pos
    have hs_re : 0 < (squareIntegrand ζ).re := squareIntegrand_re_pos hζ_ball
    have h1s_norm : 1 ≤ ‖1 + squareIntegrand ζ‖ := by
      have h1 : 1 ≤ (1 + squareIntegrand ζ).re := by rw [add_re, one_re]; linarith
      exact h1.trans (Complex.re_le_norm _)
    have h1s_ne : 1 + squareIntegrand ζ ≠ 0 := by
      intro h0; rw [h0, norm_zero] at h1s_norm; linarith
    have hs_sq : squareIntegrand ζ ^ 2 = (1 + ζ ^ 4)⁻¹ := by
      rw [squareIntegrand_def, Complex.cpow_def_of_ne_zero hne, sq, ← Complex.exp_add,
        show Complex.log (1 + ζ ^ 4) * (-1 / 2 : ℂ) +
          Complex.log (1 + ζ ^ 4) * (-1 / 2 : ℂ) = -Complex.log (1 + ζ ^ 4) by ring,
        Complex.exp_neg, Complex.exp_log hne]
    have h1_sub : 1 - squareIntegrand ζ = ζ ^ 4 / ((1 + ζ ^ 4) * (1 + squareIntegrand ζ)) := by
      have hsq_sub : (1 - squareIntegrand ζ) * (1 + squareIntegrand ζ) = ζ ^ 4 / (1 + ζ ^ 4) := by
        calc (1 - squareIntegrand ζ) * (1 + squareIntegrand ζ)
            = 1 - squareIntegrand ζ ^ 2 := by ring
          _ = 1 - (1 + ζ ^ 4)⁻¹ := by rw [hs_sq]
          _ = ζ ^ 4 / (1 + ζ ^ 4) := by field_simp [hne]; ring
      rw [eq_div_iff (mul_ne_zero hne h1s_ne), mul_left_comm, hsq_sub, mul_div_cancel₀ _ hne]
    have h1ζ4_norm : 1 - r ^ 4 ≤ ‖1 + ζ ^ 4‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (-(ζ ^ 4))
      rw [sub_neg_eq_add, norm_one, norm_neg, norm_pow] at htri
      have hζ4 : ‖ζ‖ ^ 4 ≤ r ^ 4 := by
        have hζ_le_r : ‖ζ‖ ≤ r := hζ_norm.trans (mul_le_of_le_one_left hr_mem.1.le ht.2)
        exact pow_le_pow_left₀ (norm_nonneg ζ) hζ_le_r 4
      linarith
    have h_sub_norm : ‖1 - squareIntegrand ζ‖ ≤ (r ^ 4 / (1 - r ^ 4)) * t ^ 4 := by
      rw [h1_sub, norm_div, norm_mul, norm_pow]
      have hnum : ‖ζ‖ ^ 4 ≤ r ^ 4 * t ^ 4 := by
        calc ‖ζ‖ ^ 4 ≤ (t * r) ^ 4 := pow_le_pow_left₀ (norm_nonneg ζ) hζ_norm 4
          _ = r ^ 4 * t ^ 4 := by ring
      have hden : 1 - r ^ 4 ≤ ‖1 + ζ ^ 4‖ * ‖1 + squareIntegrand ζ‖ :=
        calc 1 - r ^ 4 = (1 - r ^ 4) * 1 := (mul_one _).symm
          _ ≤ ‖1 + ζ ^ 4‖ * ‖1 + squareIntegrand ζ‖ :=
            mul_le_mul h1ζ4_norm h1s_norm zero_le_one (norm_nonneg _)
      calc ‖ζ‖ ^ 4 / (‖1 + ζ ^ 4‖ * ‖1 + squareIntegrand ζ‖)
          ≤ (r ^ 4 * t ^ 4) / (1 - r ^ 4) := div_le_div₀ (by positivity) hnum h1r4 hden
        _ = (r ^ 4 / (1 - r ^ 4)) * t ^ 4 := by ring
    rw [norm_mul]
    calc ‖z‖ * ‖1 - squareIntegrand ζ‖
        ≤ r * ((r ^ 4 / (1 - r ^ 4)) * t ^ 4) :=
          mul_le_mul hz_norm h_sub_norm (norm_nonneg _) hr_mem.1.le
      _ = (r ^ 5 / (1 - r ^ 4)) * t ^ 4 := by ring
  have hint_le : (∫ t in (0 : ℝ)..1, ‖z * (1 - squareIntegrand ((t : ℂ) * z))‖) ≤
      r ^ 5 / (5 * (1 - r ^ 4)) := by
    have hp_int : IntervalIntegrable (fun t : ℝ => (r ^ 5 / (1 - r ^ 4)) * t ^ 4) volume 0 1 :=
      (continuous_const.mul (continuous_id.pow 4)).intervalIntegrable 0 1
    have hm := intervalIntegral.integral_mono_on zero_le_one hint_rhs.norm hp_int hpt
    have heval : ∫ t in (0 : ℝ)..1, (r ^ 5 / (1 - r ^ 4)) * t ^ 4 = r ^ 5 / (5 * (1 - r ^ 4)) := by
      rw [intervalIntegral.integral_const_mul, integral_pow]
      norm_num
      field_simp
    exact hm.trans_eq heval
  have hcomp : r ^ 5 / (5 * (1 - r ^ 4)) ≤ Afun r * Bfun r := by
    have hA_eq : Afun r = r ^ 4 / (√(1 + r ^ 4) + 1) := by
      have hsq : Afun r * (√(1 + r ^ 4) + 1) = r ^ 4 := by
        rw [Afun_def, mul_comm, ← sq_sub_sq, Real.sq_sqrt (by positivity)]
        ring
      have hpos : 0 < √(1 + r ^ 4) + 1 := by positivity
      exact eq_div_of_mul_eq hpos.ne' hsq
    have hsqrt_lt : √(1 + r ^ 4) < 11 / 10 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    have hA_ge : (10 / 21 : ℝ) * r ^ 4 ≤ Afun r := by
      rw [hA_eq]
      have hpos : 0 < √(1 + r ^ 4) + 1 := by positivity
      rw [le_div_iff₀ hpos]
      nlinarith [pow_nonneg hr_mem.1.le 4]
    have hB_ge : r ≤ Bfun r := (Bfun_gt_self ⟨hr_mem.1, hr1⟩).le
    have h_lhs : r ^ 5 / (5 * (1 - r ^ 4)) ≤ (6 / 25 : ℝ) * r ^ 5 := by
      have hden_ge : (25 / 6 : ℝ) ≤ 5 * (1 - r ^ 4) := by linarith
      have hr5 : 0 ≤ r ^ 5 := pow_nonneg hr_mem.1.le 5
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have h_rhs : (10 / 21 : ℝ) * r ^ 5 ≤ Afun r * Bfun r := by
      calc (10 / 21 : ℝ) * r ^ 5 = ((10 / 21 : ℝ) * r ^ 4) * r := by ring
        _ ≤ Afun r * Bfun r := mul_le_mul hA_ge hB_ge hr_mem.1.le (Afun_nonneg r)
    linarith [pow_nonneg hr_mem.1.le 5]
  exact hnorm_le.trans (hint_le.trans hcomp)

/-- Exact identity for `‖1 - Cconst ^ 2 * w1 * conj w2‖` on opposite horizontal segments. -/
theorem norm_one_sub_Cconst_sq_mul_opposite_sides (a u1 u2 : ℝ) :
    ‖1 - (Cconst : ℂ) ^ 2 * ((u1 : ℂ) - I * (a : ℂ)) * conj ((u2 : ℂ) + I * (a : ℂ))‖ =
      √((1 + Cconst ^ 2 * (a ^ 2 - u1 * u2)) ^ 2 + Cconst ^ 4 * a ^ 2 * (u1 + u2) ^ 2) := by
  rw [norm_eq_sqrt_re_sq_add_im_sq]
  congr 1
  simp [← ofReal_pow]
  ring

/-- Positivity of the perturbed denominator in `lemma_t8` for `0 < a < a0`. -/
theorem remark_rem1 {a u1 u2 : ℝ} (ha0 : 0 < a) (ha_lt : a < a0)
    (hu1 : |u1| ≤ a) (hu2 : |u2| ≤ a) :
    0 < ‖1 - (Cconst : ℂ) ^ 2 * ((u1 : ℂ) - I * (a : ℂ)) * conj ((u2 : ℂ) + I * (a : ℂ))‖ -
      2 * Afun (rOfA a) * Bfun (rOfA a) ^ 2 - Afun (rOfA a) ^ 2 * Bfun (rOfA a) ^ 2 := by
  set r : ℝ := rOfA a
  have hr := rOfA_mem_Ioo_r0 ha0 ha_lt
  have hC1 : 1 ≤ ‖1 - (Cconst : ℂ) ^ 2 * ((u1 : ℂ) - I * (a : ℂ)) *
      conj ((u2 : ℂ) + I * (a : ℂ))‖ := by
    rw [norm_one_sub_Cconst_sq_mul_opposite_sides]
    refine Real.le_sqrt_of_sq_le ?_
    have hu12 : u1 * u2 ≤ a ^ 2 := by
      have : |u1 * u2| ≤ a ^ 2 := by
        rw [abs_mul]
        nlinarith [abs_nonneg u1, abs_nonneg u2]
      exact (le_abs_self _).trans this
    have hnonneg : 0 ≤ Cconst ^ 2 * (a ^ 2 - u1 * u2) := by nlinarith [sq_nonneg Cconst]
    have hsq : 1 ≤ (1 + Cconst ^ 2 * (a ^ 2 - u1 * u2)) ^ 2 := by nlinarith
    linarith [show 0 ≤ Cconst ^ 4 * a ^ 2 * (u1 + u2) ^ 2 by positivity]
  have hPhi : 2 * Afun r * Bfun r ^ 2 + Afun r ^ 2 * Bfun r ^ 2 < 1 := by
    have hle_Phi : 2 * Afun r * Bfun r ^ 2 + Afun r ^ 2 * Bfun r ^ 2 ≤ Phifun r := by
      rw [Phifun_def]
      linarith [Afun_nonneg r]
    have hE_le : Efun r ≤ Efun r0 :=
      Efun_monoOn ⟨hr.1, hr.2.le⟩ ⟨r0_mem_Ioo.1, le_rfl⟩ hr.2.le
    have hE_lt : Efun r < 3360 / 10000 := hE_le.trans_lt Efun_r0_bounds.2
    have hr1 : r < 1 := hr.2.trans r0_mem_Ioo.2
    have hB_pos : 0 < Bfun r := Bfun_pos hr.1 hr1.le
    have hB_lt : Bfun r < 1 := by
      have hB_le : Bfun r ≤ Bfun r0 :=
        Bfun_strictMonoOn.monotoneOn ⟨hr.1.le, hr1.le⟩ ⟨r0_mem_Ioo.1.le, r0_mem_Ioo.2.le⟩ hr.2.le
      exact hB_le.trans_lt (Bfun_r0_bounds.2.trans (by norm_num))
    rw [Phifun_eq ⟨hr.1, hr1⟩] at hle_Phi
    have hB2_lt : Bfun r ^ 2 < 1 := by nlinarith
    have hprod_lt : Efun r * Bfun r ^ 2 < (3360 / 10000 : ℝ) * 1 := by
      have hE_pos : 0 < Efun r := by
        rw [Efun_def]
        have hA_pos : 0 < Afun r := Afun_pos hr.1.ne'
        positivity
      exact mul_lt_mul' hE_lt.le hB2_lt (sq_nonneg _) (by positivity)
    linarith
  linarith

/-- Small-`a` Schwarz-Christoffel estimate on opposite horizontal segments (`0 < a < a0`). -/
theorem lemma_t8 {a u1 u2 : ℝ} (ha0 : 0 < a) (ha_lt : a < a0) (hu1 : |u1| ≤ a)
    (hu2 : |u2| ≤ a) :
    let w1 : ℂ := (u1 : ℂ) - I * (a : ℂ)
    let w2 : ℂ := (u2 : ℂ) + I * (a : ℂ)
    let r : ℝ := rOfA a
    Real.tanh ((Complex.domainHyperbolicDist openSquare w1 w2).toReal / 2) ≤
      Cconst * ((1 + Afun r) * ‖w1 - w2‖ /
        (‖1 - (Cconst : ℂ) ^ 2 * w1 * conj w2‖ -
          2 * Afun r * Bfun r ^ 2 - Afun r ^ 2 * Bfun r ^ 2)) := by
  intro w1 w2 r
  have ha1 : a < 1 := ha_lt.trans a0_mem_Ioo.2
  have hw12 := opposite_sides_mem_openSquare ha0 ha1 hu1 hu2
  have hw1_re : |w1.re| ≤ a := by simpa [w1] using hu1
  have hw1_im : |w1.im| ≤ a := by simp [w1, abs_neg, abs_of_pos ha0]
  have hw2_re : |w2.re| ≤ a := by simpa [w2] using hu2
  have hw2_im : |w2.im| ≤ a := by simp [w2, abs_of_pos ha0]
  have hnum : ‖squareInv w1 - squareInv w2‖ ≤ Cconst * (1 + Afun r) * ‖w1 - w2‖ :=
    norm_squareInv_sub_squareInv_le ha0 ha_lt hw1_re hw1_im hw2_re hw2_im
  have he1 : ‖squareInv w1 - (Cconst : ℂ) * w1‖ ≤ Afun r * Bfun r :=
    norm_squareInv_sub_Cconst_mul_le ha0 ha_lt hw1_re hw1_im
  have he2 : ‖squareInv w2 - (Cconst : ℂ) * w2‖ ≤ Afun r * Bfun r :=
    norm_squareInv_sub_Cconst_mul_le ha0 ha_lt hw2_re hw2_im
  have hr_mem : r ∈ Ioo 0 r0 := rOfA_mem_Ioo_r0 ha0 ha_lt
  have hw_bound : ∀ w : ℂ, |w.re| ≤ a → |w.im| ≤ a → Cconst * ‖w‖ ≤ Bfun r := by
    intro w hre him
    have hnorm : ‖w‖ ≤ √2 * a := by
      rw [norm_eq_sqrt_re_sq_add_im_sq]
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      have hre2 : w.re ^ 2 ≤ a ^ 2 := by nlinarith [abs_le.mp hre]
      have him2 : w.im ^ 2 ≤ a ^ 2 := by nlinarith [abs_le.mp him]
      rw [mul_pow, Real.sq_sqrt zero_le_two]
      linarith
    have hB : Bfun r = √2 * Cconst * a := Bfun_rOfA ha0.le ha1
    calc Cconst * ‖w‖ ≤ Cconst * (√2 * a) := mul_le_mul_of_nonneg_left hnorm Cconst_pos.le
      _ = Bfun r := by rw [hB]; ring
  have hCw1 : Cconst * ‖w1‖ ≤ Bfun r := hw_bound w1 hw1_re hw1_im
  have hCw2 : Cconst * ‖w2‖ ≤ Bfun r := hw_bound w2 hw2_re hw2_im
  have hden_lower : ‖1 - (Cconst : ℂ) ^ 2 * w1 * conj w2‖ -
      2 * Afun r * Bfun r ^ 2 - Afun r ^ 2 * Bfun r ^ 2 ≤
      ‖1 - conj (squareInv w2) * squareInv w1‖ := by
    let e1 : ℂ := squareInv w1 - (Cconst : ℂ) * w1
    let e2 : ℂ := squareInv w2 - (Cconst : ℂ) * w2
    have hident : 1 - (Cconst : ℂ) ^ 2 * w1 * conj w2 =
        (1 - conj (squareInv w2) * squareInv w1) +
          (e1 * conj e2 + (Cconst : ℂ) * w1 * conj e2 + (Cconst : ℂ) * conj w2 * e1) := by
      simp only [e1, e2, map_sub, map_mul, conj_ofReal]
      ring
    have htri : ‖1 - (Cconst : ℂ) ^ 2 * w1 * conj w2‖ ≤
        ‖1 - conj (squareInv w2) * squareInv w1‖ +
          (‖e1‖ * ‖e2‖ + Cconst * ‖w1‖ * ‖e2‖ + Cconst * ‖w2‖ * ‖e1‖) := by
      calc ‖1 - (Cconst : ℂ) ^ 2 * w1 * conj w2‖
          ≤ ‖1 - conj (squareInv w2) * squareInv w1‖ +
              ‖e1 * conj e2 + (Cconst : ℂ) * w1 * conj e2 + (Cconst : ℂ) * conj w2 * e1‖ := by
            rw [hident]
            exact norm_add_le _ _
        _ ≤ ‖1 - conj (squareInv w2) * squareInv w1‖ +
              (‖e1 * conj e2 + (Cconst : ℂ) * w1 * conj e2‖ + ‖(Cconst : ℂ) * conj w2 * e1‖) := by
            gcongr; exact norm_add_le _ _
        _ ≤ ‖1 - conj (squareInv w2) * squareInv w1‖ +
              (‖e1 * conj e2‖ + ‖(Cconst : ℂ) * w1 * conj e2‖ + ‖(Cconst : ℂ) * conj w2 * e1‖) := by
            gcongr; exact norm_add_le _ _
        _ = ‖1 - conj (squareInv w2) * squareInv w1‖ +
              (‖e1‖ * ‖e2‖ + Cconst * ‖w1‖ * ‖e2‖ + Cconst * ‖w2‖ * ‖e1‖) := by
            simp only [norm_mul, Complex.norm_conj, Complex.norm_real,
              Real.norm_of_nonneg Cconst_pos.le]
    have hA_nn : 0 ≤ Afun r := Afun_nonneg r
    have hB_nn : 0 ≤ Bfun r := (Bfun_pos hr_mem.1 (hr_mem.2.trans r0_mem_Ioo.2).le).le
    have h12 : ‖e1‖ * ‖e2‖ ≤ Afun r ^ 2 * Bfun r ^ 2 := by
      calc ‖e1‖ * ‖e2‖ ≤ (Afun r * Bfun r) * (Afun r * Bfun r) :=
            mul_le_mul he1 he2 (norm_nonneg _) (mul_nonneg hA_nn hB_nn)
        _ = Afun r ^ 2 * Bfun r ^ 2 := by ring
    have h1w : Cconst * ‖w1‖ * ‖e2‖ ≤ Afun r * Bfun r ^ 2 := by
      calc Cconst * ‖w1‖ * ‖e2‖ ≤ Bfun r * (Afun r * Bfun r) :=
            mul_le_mul hCw1 he2 (norm_nonneg _) hB_nn
        _ = Afun r * Bfun r ^ 2 := by ring
    have h2w : Cconst * ‖w2‖ * ‖e1‖ ≤ Afun r * Bfun r ^ 2 := by
      calc Cconst * ‖w2‖ * ‖e1‖ ≤ Bfun r * (Afun r * Bfun r) :=
            mul_le_mul hCw2 he1 (norm_nonneg _) hB_nn
        _ = Afun r * Bfun r ^ 2 := by ring
    linarith
  have hden_pos : 0 < ‖1 - (Cconst : ℂ) ^ 2 * w1 * conj w2‖ -
      2 * Afun r * Bfun r ^ 2 - Afun r ^ 2 * Bfun r ^ 2 :=
    remark_rem1 ha0 ha_lt hu1 hu2
  have hnum_nn : 0 ≤ Cconst * (1 + Afun r) * ‖w1 - w2‖ :=
    mul_nonneg (mul_nonneg Cconst_pos.le (by linarith [Afun_nonneg r])) (norm_nonneg _)
  rw [tanh_half_domainHyperbolicDist_openSquare hw12.1 hw12.2]
  have hdiv : ‖squareInv w1 - squareInv w2‖ / ‖1 - conj (squareInv w2) * squareInv w1‖ ≤
      (Cconst * (1 + Afun r) * ‖w1 - w2‖) /
        (‖1 - (Cconst : ℂ) ^ 2 * w1 * conj w2‖ -
          2 * Afun r * Bfun r ^ 2 - Afun r ^ 2 * Bfun r ^ 2) :=
    div_le_div₀ hnum_nn hnum hden_pos hden_lower
  refine hdiv.trans_eq ?_
  ring

/-! ### 4. Small-`a` Reduction, Auxiliary Lemmas, and Unified Strict Inequality -/

private lemma eq_12d_strict_implies_strict_2C {a u1 u2 : ℝ} (ha0 : 0 < a) (ha_lt : a < a0)
    (hu1 : |u1| ≤ a) (hu2 : |u2| ≤ a) (h13 : |u1 + u2| ≤ a ^ 2 + u1 * u2)
    (h12d : (1 + Afun (rOfA a)) * √(1 + (u1 - u2) ^ 2 / 4) <
      √((1 + Cconst ^ 2 * (a ^ 2 - u1 * u2)) ^ 2 + Cconst ^ 4 * a ^ 2 * (u1 + u2) ^ 2) -
        2 * Afun (rOfA a) * Bfun (rOfA a) ^ 2 - Afun (rOfA a) ^ 2 * Bfun (rOfA a) ^ 2) :
    Real.tanh ((Complex.domainHyperbolicDist openSquare
      ((u1 : ℂ) - I * (a : ℂ)) ((u2 : ℂ) + I * (a : ℂ))).toReal / 2) <
      Clambda0 * Metric.triangularRatioDist openSquare
        ((u1 : ℂ) - I * (a : ℂ)) ((u2 : ℂ) + I * (a : ℂ)) := by
  set w1 : ℂ := (u1 : ℂ) - I * (a : ℂ)
  set w2 : ℂ := (u2 : ℂ) + I * (a : ℂ)
  set r : ℝ := rOfA a
  have ha1 : a < 1 := ha_lt.trans a0_mem_Ioo.2
  have ht8 := lemma_t8 ha0 ha_lt hu1 hu2
  dsimp only at ht8
  have hden_pos : 0 < ‖1 - (Cconst : ℂ) ^ 2 * w1 * conj w2‖ -
      2 * Afun r * Bfun r ^ 2 - Afun r ^ 2 * Bfun r ^ 2 :=
    remark_rem1 ha0 ha_lt hu1 hu2
  have hs_eq := triangularRatioDist_opposite_sides ha0 ha1 hu1 hu2 h13
  have hs_pos := triangularRatioDist_opposite_sides_pos ha0 ha1 hu1 hu2 h13
  have hdist_eq := dist_opposite_sides a u1 u2
  have hsqrt4 : √((u1 - u2) ^ 2 + 4) = 2 * √(1 + (u1 - u2) ^ 2 / 4) := by
    have h4 : (u1 - u2) ^ 2 + 4 = 2 ^ 2 * (1 + (u1 - u2) ^ 2 / 4) := by ring
    rw [h4, Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two]
  have hw_norm : ‖w1 - w2‖ =
      Metric.triangularRatioDist openSquare w1 w2 * (2 * √(1 + (u1 - u2) ^ 2 / 4)) := by
    rw [← dist_eq_norm, hdist_eq, hs_eq, hsqrt4]
    have hpos : 0 < 2 * √(1 + (u1 - u2) ^ 2 / 4) := by positivity
    field_simp [hpos.ne']
  rw [norm_one_sub_Cconst_sq_mul_opposite_sides a u1 u2] at hden_pos ht8
  have hlt_frac : Cconst * ((1 + Afun r) * ‖w1 - w2‖ /
      (√((1 + Cconst ^ 2 * (a ^ 2 - u1 * u2)) ^ 2 + Cconst ^ 4 * a ^ 2 * (u1 + u2) ^ 2) -
        2 * Afun r * Bfun r ^ 2 - Afun r ^ 2 * Bfun r ^ 2)) <
      Clambda0 * Metric.triangularRatioDist openSquare w1 w2 := by
    rw [hw_norm, Clambda0_def]
    have hfac : Cconst * ((1 + Afun r) *
          (Metric.triangularRatioDist openSquare w1 w2 * (2 * √(1 + (u1 - u2) ^ 2 / 4))) /
          (√((1 + Cconst ^ 2 * (a ^ 2 - u1 * u2)) ^ 2 + Cconst ^ 4 * a ^ 2 * (u1 + u2) ^ 2) -
            2 * Afun r * Bfun r ^ 2 - Afun r ^ 2 * Bfun r ^ 2)) =
        (2 * Cconst * Metric.triangularRatioDist openSquare w1 w2) *
          (((1 + Afun r) * √(1 + (u1 - u2) ^ 2 / 4)) /
            (√((1 + Cconst ^ 2 * (a ^ 2 - u1 * u2)) ^ 2 + Cconst ^ 4 * a ^ 2 * (u1 + u2) ^ 2) -
              2 * Afun r * Bfun r ^ 2 - Afun r ^ 2 * Bfun r ^ 2)) := by
      ring
    rw [hfac]
    have hratio : ((1 + Afun r) * √(1 + (u1 - u2) ^ 2 / 4)) /
        (√((1 + Cconst ^ 2 * (a ^ 2 - u1 * u2)) ^ 2 + Cconst ^ 4 * a ^ 2 * (u1 + u2) ^ 2) -
          2 * Afun r * Bfun r ^ 2 - Afun r ^ 2 * Bfun r ^ 2) < 1 :=
      (div_lt_one hden_pos).mpr h12d
    have hpref : 0 < 2 * Cconst * Metric.triangularRatioDist openSquare w1 w2 :=
      mul_pos (mul_pos two_pos Cconst_pos) hs_pos
    simpa using mul_lt_mul_of_pos_left hratio hpref
  exact ht8.trans_lt hlt_frac

private lemma lemma_t9_aux {a u1 u2 α : ℝ} (ha0 : 0 < a) (ha_lt : a < a0)
    (habc1 : (u1 - u2) ^ 2 ≤ α * (a ^ 2 - u1 * u2)) (hd_nn : 0 ≤ a ^ 2 - u1 * u2) :
    (1 + Afun (rOfA a)) * √(1 + (u1 - u2) ^ 2 / 4) ≤
      (1 + Afun (rOfA a)) * (1 + (u1 - u2) ^ 2 / 8) ∧
      (1 + Afun (rOfA a)) * (u1 - u2) ^ 2 / 8 ≤
        (α / 8 * (1 + Afun r0)) * (a ^ 2 - u1 * u2) ∧
      1 + Cconst ^ 2 * (a ^ 2 - u1 * u2) ≤
        √((1 + Cconst ^ 2 * (a ^ 2 - u1 * u2)) ^ 2 + Cconst ^ 4 * a ^ 2 * (u1 + u2) ^ 2) := by
  set r : ℝ := rOfA a
  have hr := rOfA_mem_Ioo_r0 ha0 ha_lt
  have hA_le : Afun r ≤ Afun r0 :=
    (Afun_strictMonoOn hr.1.le r0_mem_Ioo.1.le hr.2).le
  have h1A_nn : 0 ≤ 1 + Afun r := by linarith [Afun_nonneg r]
  have hsqrt_le : √(1 + (u1 - u2) ^ 2 / 4) ≤ 1 + (u1 - u2) ^ 2 / 8 := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have : (1 + (u1 - u2) ^ 2 / 8) ^ 2 =
        1 + (u1 - u2) ^ 2 / 4 + ((u1 - u2) ^ 2 / 8) ^ 2 := by ring
    linarith [sq_nonneg ((u1 - u2) ^ 2 / 8)]
  refine ⟨mul_le_mul_of_nonneg_left hsqrt_le h1A_nn, ?_, ?_⟩
  · have hmul : (1 + Afun r) * (u1 - u2) ^ 2 ≤ (1 + Afun r0) * (α * (a ^ 2 - u1 * u2)) :=
      mul_le_mul (by linarith) habc1 (sq_nonneg _) (by linarith [Afun_nonneg r0])
    linarith
  · have h_nn : 0 ≤ 1 + Cconst ^ 2 * (a ^ 2 - u1 * u2) := by nlinarith [sq_nonneg Cconst]
    calc 1 + Cconst ^ 2 * (a ^ 2 - u1 * u2)
        = √((1 + Cconst ^ 2 * (a ^ 2 - u1 * u2)) ^ 2) := (Real.sqrt_sq h_nn).symm
      _ ≤ √((1 + Cconst ^ 2 * (a ^ 2 - u1 * u2)) ^ 2 + Cconst ^ 4 * a ^ 2 * (u1 + u2) ^ 2) := by
          refine Real.sqrt_le_sqrt ?_
          linarith [show 0 ≤ Cconst ^ 4 * a ^ 2 * (u1 + u2) ^ 2 by positivity]

/-- Reduction from the normalized small-`a` quadratic bound to the algebraic comparison
inequality. -/
theorem lemma_t9 {a u1 u2 α β : ℝ} (ha0 : 0 < a) (ha_lt : a < a0) (hβ : 0 < β)
    (habc1 : (u1 - u2) ^ 2 ≤ α * (a ^ 2 - u1 * u2)) (habc2 : β * a ^ 2 ≤ a ^ 2 - u1 * u2)
    (h16 : Phifun (rOfA a) ≤ (Cconst ^ 2 - α / 8 * (1 + Afun r0)) * (a ^ 2 - u1 * u2)) :
    (1 + Afun (rOfA a)) * √(1 + (u1 - u2) ^ 2 / 4) ≤
      √((1 + Cconst ^ 2 * (a ^ 2 - u1 * u2)) ^ 2 + Cconst ^ 4 * a ^ 2 * (u1 + u2) ^ 2) -
        2 * Afun (rOfA a) * Bfun (rOfA a) ^ 2 - Afun (rOfA a) ^ 2 * Bfun (rOfA a) ^ 2 := by
  have hd_nn : 0 ≤ a ^ 2 - u1 * u2 := (mul_nonneg hβ.le (sq_nonneg a)).trans habc2
  obtain ⟨h1, h2, h3⟩ := lemma_t9_aux ha0 ha_lt habc1 hd_nn
  rw [Phifun_def] at h16
  linarith

/-- Strict variant of `lemma_t9` used to obtain `< Clambda0 * s_K(w1, w2)` for `0 < a < a0`. -/
theorem lemma_t9_strict {a u1 u2 α β : ℝ} (ha0 : 0 < a) (ha_lt : a < a0) (hβ : 0 < β)
    (habc1 : (u1 - u2) ^ 2 ≤ α * (a ^ 2 - u1 * u2)) (habc2 : β * a ^ 2 ≤ a ^ 2 - u1 * u2)
    (h16 : Phifun (rOfA a) < (Cconst ^ 2 - α / 8 * (1 + Afun r0)) * (a ^ 2 - u1 * u2)) :
    (1 + Afun (rOfA a)) * √(1 + (u1 - u2) ^ 2 / 4) <
      √((1 + Cconst ^ 2 * (a ^ 2 - u1 * u2)) ^ 2 + Cconst ^ 4 * a ^ 2 * (u1 + u2) ^ 2) -
        2 * Afun (rOfA a) * Bfun (rOfA a) ^ 2 - Afun (rOfA a) ^ 2 * Bfun (rOfA a) ^ 2 := by
  have hd_nn : 0 ≤ a ^ 2 - u1 * u2 := (mul_nonneg hβ.le (sq_nonneg a)).trans habc2
  obtain ⟨h1, h2, h3⟩ := lemma_t9_aux ha0 ha_lt habc1 hd_nn
  rw [Phifun_def] at h16
  linarith

private lemma lemma_t10_aux {a u1 u2 α β : ℝ} (ha0 : 0 < a) (ha_lt : a < a0) (hβ : 0 < β)
    (habc2 : β * a ^ 2 ≤ a ^ 2 - u1 * u2)
    (hE : Efun (rOfA a) ≤ β * (Cconst ^ 2 - α / 8 * (1 + Afun r0)) / (2 * Cconst ^ 2)) :
    (β * (Cconst ^ 2 - α / 8 * (1 + Afun r0)) / (2 * Cconst ^ 2)) * Bfun (rOfA a) ^ 2 ≤
      (Cconst ^ 2 - α / 8 * (1 + Afun r0)) * (a ^ 2 - u1 * u2) := by
  set r : ℝ := rOfA a
  have ha1 : a < 1 := ha_lt.trans a0_mem_Ioo.2
  have hr := rOfA_mem_Ioo ha0 ha1
  have hE_pos : 0 < Efun r := by
    rw [Efun_def]
    have hA_pos : 0 < Afun r := Afun_pos hr.1.ne'
    have hB_pos : 0 < Bfun r := Bfun_pos hr.1 hr.2.le
    positivity
  have hcoeff_pos : 0 < Cconst ^ 2 - α / 8 * (1 + Afun r0) := by
    have hden_pos : 0 < 2 * Cconst ^ 2 := mul_pos two_pos (sq_pos_of_pos Cconst_pos)
    have h1 : 0 < β * (Cconst ^ 2 - α / 8 * (1 + Afun r0)) / (2 * Cconst ^ 2) :=
      hE_pos.trans_le hE
    rw [lt_div_iff₀ hden_pos, zero_mul] at h1
    exact (mul_pos_iff_of_pos_left hβ).mp h1
  have hB : Bfun r = √2 * Cconst * a := Bfun_rOfA ha0.le ha1
  have hB2_eq : Bfun r ^ 2 = 2 * Cconst ^ 2 * a ^ 2 := by
    rw [hB, mul_pow, mul_pow, Real.sq_sqrt zero_le_two]
  calc (β * (Cconst ^ 2 - α / 8 * (1 + Afun r0)) / (2 * Cconst ^ 2)) * Bfun r ^ 2
      = (Cconst ^ 2 - α / 8 * (1 + Afun r0)) * (β * a ^ 2) := by
        rw [hB2_eq]
        field_simp [Cconst_pos.ne']
    _ ≤ (Cconst ^ 2 - α / 8 * (1 + Afun r0)) * (a ^ 2 - u1 * u2) :=
        mul_le_mul_of_nonneg_left habc2 hcoeff_pos.le

/-- Reduction from `Efun (rOfA a) ≤ γ` to the `Phifun` upper bound. -/
theorem lemma_t10 {a u1 u2 α β : ℝ} (ha0 : 0 < a) (ha_lt : a < a0) (hβ : 0 < β)
    (habc2 : β * a ^ 2 ≤ a ^ 2 - u1 * u2)
    (hE : Efun (rOfA a) ≤ β * (Cconst ^ 2 - α / 8 * (1 + Afun r0)) / (2 * Cconst ^ 2)) :
    Phifun (rOfA a) ≤ (Cconst ^ 2 - α / 8 * (1 + Afun r0)) * (a ^ 2 - u1 * u2) := by
  have ha1 : a < 1 := ha_lt.trans a0_mem_Ioo.2
  have hr := rOfA_mem_Ioo ha0 ha1
  rw [Phifun_eq hr]
  exact (mul_le_mul_of_nonneg_right hE (sq_nonneg _)).trans
    (lemma_t10_aux ha0 ha_lt hβ habc2 hE)

/-- Strict variant of `lemma_t10`. -/
theorem lemma_t10_strict {a u1 u2 α β : ℝ} (ha0 : 0 < a) (ha_lt : a < a0) (hβ : 0 < β)
    (habc2 : β * a ^ 2 ≤ a ^ 2 - u1 * u2)
    (hE : Efun (rOfA a) < β * (Cconst ^ 2 - α / 8 * (1 + Afun r0)) / (2 * Cconst ^ 2)) :
    Phifun (rOfA a) < (Cconst ^ 2 - α / 8 * (1 + Afun r0)) * (a ^ 2 - u1 * u2) := by
  have ha1 : a < 1 := ha_lt.trans a0_mem_Ioo.2
  have hr := rOfA_mem_Ioo ha0 ha1
  have hB2_pos : 0 < Bfun (rOfA a) ^ 2 := sq_pos_of_pos (Bfun_pos hr.1 hr.2.le)
  rw [Phifun_eq hr]
  exact (mul_lt_mul_of_pos_right hE hB2_pos).trans_le
    (lemma_t10_aux ha0 ha_lt hβ habc2 hE.le)

private lemma prod_le_one_sub_sqrt_sq {a u1 u2 : ℝ} (ha1 : a < 1)
    (hu1_nn : 0 ≤ u1) (hu2_nn : 0 ≤ u2) (hu1 : u1 ≤ a) (hu2 : u2 ≤ a)
    (hprod : 1 - a ^ 2 ≤ (1 - u1) * (1 - u2)) :
    u1 * u2 ≤ (1 - √(1 - a ^ 2)) ^ 2 := by
  have h1u1 : 0 ≤ 1 - u1 := by linarith
  have h1u2 : 0 ≤ 1 - u2 := by linarith
  have h1a2 : 0 ≤ 1 - a ^ 2 := by nlinarith
  let p : ℝ := √((1 - u1) * (1 - u2))
  have hp_ge : √(1 - a ^ 2) ≤ p := Real.sqrt_le_sqrt hprod
  have hp_le : p ≤ 1 := by
    refine Real.sqrt_le_one.mpr ?_
    calc (1 - u1) * (1 - u2) ≤ 1 * 1 := mul_le_mul (by linarith) (by linarith) h1u2 zero_le_one
      _ = 1 := one_mul 1
  have ham_gm : 2 * p ≤ (1 - u1) + (1 - u2) := by
    have hsq : 0 ≤ (√(1 - u1) - √(1 - u2)) ^ 2 := sq_nonneg _
    have hmul : √(1 - u1) * √(1 - u2) = p := (Real.sqrt_mul h1u1 (1 - u2)).symm
    nlinarith [Real.sq_sqrt h1u1, Real.sq_sqrt h1u2]
  have hu12 : u1 * u2 ≤ (1 - p) ^ 2 := by
    have hid : u1 * u2 = (1 - u1) * (1 - u2) - (1 - u1) - (1 - u2) + 1 := by ring
    have hp2 : p ^ 2 = (1 - u1) * (1 - u2) := Real.sq_sqrt (mul_nonneg h1u1 h1u2)
    nlinarith
  have hsub_nn : 0 ≤ 1 - p := sub_nonneg.mpr hp_le
  have hsub_le : 1 - p ≤ 1 - √(1 - a ^ 2) := sub_le_sub_left hp_ge 1
  have hsq_le : (1 - p) ^ 2 ≤ (1 - √(1 - a ^ 2)) ^ 2 := by nlinarith
  exact hu12.trans hsq_le

/-- Case `0 ≤ u1 * u2` of the auxiliary quadratic estimates for `0 < a ≤ a0`. -/
theorem lemma_l5_nonneg {a u1 u2 : ℝ} (ha0 : 0 < a) (ha_le : a ≤ a0)
    (hu1 : |u1| ≤ a) (hu2 : |u2| ≤ a) (h13 : |u1 + u2| ≤ a ^ 2 + u1 * u2) (hnn : 0 ≤ u1 * u2) :
    (u1 - u2) ^ 2 ≤ (235309 / 1000000) * (a ^ 2 - u1 * u2) ∧
      (933029 / 1000000) * a ^ 2 ≤ a ^ 2 - u1 * u2 := by
  have ha1 : a < 1 := ha_le.trans_lt a0_mem_Ioo.2
  have ha_sq_le : a ^ 2 ≤ a0 ^ 2 := pow_le_pow_left₀ ha0.le ha_le 2
  have hprod_le : u1 * u2 ≤ a ^ 2 := by
    have : |u1 * u2| ≤ a ^ 2 := by
      rw [abs_mul]
      nlinarith [abs_nonneg u1, abs_nonneg u2]
    exact (le_abs_self _).trans this
  have hd_nn : 0 ≤ a ^ 2 - u1 * u2 := sub_nonneg.mpr hprod_le
  have hpart1 : (u1 - u2) ^ 2 ≤ (235309 / 1000000) * (a ^ 2 - u1 * u2) := by
    have hsum_nn : 0 ≤ a ^ 2 + u1 * u2 := by positivity
    have hsq_sum : (u1 + u2) ^ 2 ≤ (a ^ 2 + u1 * u2) ^ 2 := by
      have habs : |u1 + u2| ^ 2 ≤ (a ^ 2 + u1 * u2) ^ 2 :=
        pow_le_pow_left₀ (abs_nonneg _) h13 2
      simpa [sq_abs] using habs
    have hsq_diff1 : (u1 - u2) ^ 2 ≤ a ^ 4 - 2 * (2 - a ^ 2) * (u1 * u2) + (u1 * u2) ^ 2 := by
      linarith
    have h2a2 : a ^ 2 ≤ 2 - a ^ 2 := by nlinarith
    have hsq_diff2 : (u1 - u2) ^ 2 ≤ (a ^ 2 - u1 * u2) ^ 2 := by
      have : a ^ 4 - 2 * (2 - a ^ 2) * (u1 * u2) + (u1 * u2) ^ 2 ≤ (a ^ 2 - u1 * u2) ^ 2 := by
        nlinarith
      exact hsq_diff1.trans this
    have hda : a ^ 2 - u1 * u2 ≤ a ^ 2 := by linarith
    have hmul : (a ^ 2 - u1 * u2) ^ 2 ≤ a ^ 2 * (a ^ 2 - u1 * u2) :=
      calc (a ^ 2 - u1 * u2) ^ 2 = (a ^ 2 - u1 * u2) * (a ^ 2 - u1 * u2) := sq _
        _ ≤ a ^ 2 * (a ^ 2 - u1 * u2) := mul_le_mul_of_nonneg_right hda hd_nn
    have ha2_lt : a ^ 2 < 235309 / 1000000 := ha_sq_le.trans_lt a0_sq_lt
    calc (u1 - u2) ^ 2 ≤ a ^ 2 * (a ^ 2 - u1 * u2) := hsq_diff2.trans hmul
      _ ≤ (235309 / 1000000) * (a ^ 2 - u1 * u2) := mul_le_mul_of_nonneg_right ha2_lt.le hd_nn
  have hpart2 : (933029 / 1000000) * a ^ 2 ≤ a ^ 2 - u1 * u2 := by
    have h13p := (eq_13d_iff a u1 u2).mp h13
    rcases abs_le.mp hu1 with ⟨hu1_lo, hu1_hi⟩
    rcases abs_le.mp hu2 with ⟨hu2_lo, hu2_hi⟩
    have hu12_bound : u1 * u2 ≤ (1 - √(1 - a ^ 2)) ^ 2 := by
      rcases le_or_gt 0 u1 with hu1_nn | hu1_neg
      · rcases eq_or_lt_of_le hu1_nn with rfl | hu1_pos
        · simp only [zero_mul]
          positivity
        · have hu2_nn : 0 ≤ u2 := nonneg_of_mul_nonneg_right hnn hu1_pos
          exact prod_le_one_sub_sqrt_sq ha1 hu1_nn hu2_nn hu1_hi hu2_hi h13p.2
      · have hu2_np : u2 ≤ 0 := by nlinarith
        have hneg1 : 0 ≤ -u1 := by linarith
        have hneg2 : 0 ≤ -u2 := by linarith
        have hneg_prod : 1 - a ^ 2 ≤ (1 - -u1) * (1 - -u2) := by
          simpa [sub_neg_eq_add] using h13p.1
        simpa using prod_le_one_sub_sqrt_sq ha1 hneg1 hneg2 (by linarith) (by linarith)
          hneg_prod
    have h1a2 : 0 < 1 - a ^ 2 := by nlinarith
    have h1a02 : 0 < 1 - a0 ^ 2 := by nlinarith [a0_mem_Ioo.2]
    have hden : 0 < 1 + √(1 - a ^ 2) := by positivity
    have hnum_id : 1 - √(1 - a ^ 2) = a ^ 2 / (1 + √(1 - a ^ 2)) := by
      rw [eq_div_iff hden.ne', mul_comm, ← sq_sub_sq, one_pow, Real.sq_sqrt h1a2.le]
      ring
    have h_alg : a ^ 2 - (1 - √(1 - a ^ 2)) ^ 2 =
        (1 - a ^ 2 / (1 + √(1 - a ^ 2)) ^ 2) * a ^ 2 := by
      rw [hnum_id]
      field_simp [hden.ne']
    have hsqrt_le : √(1 - a0 ^ 2) ≤ √(1 - a ^ 2) := Real.sqrt_le_sqrt (by linarith)
    have hden_ge : (1 + √(1 - a0 ^ 2)) ^ 2 ≤ (1 + √(1 - a ^ 2)) ^ 2 := by
      have h1 : 0 ≤ 1 + √(1 - a0 ^ 2) := by positivity
      nlinarith
    have hfrac_le : a ^ 2 / (1 + √(1 - a ^ 2)) ^ 2 ≤ a0 ^ 2 / (1 + √(1 - a0 ^ 2)) ^ 2 :=
      div_le_div₀ (sq_nonneg a0) ha_sq_le (by positivity) hden_ge
    have hgt : (933029 / 1000000 : ℝ) < 1 - a ^ 2 / (1 + √(1 - a ^ 2)) ^ 2 := by
      linarith [one_sub_a0_sq_div_gt]
    calc (933029 / 1000000 : ℝ) * a ^ 2
        ≤ (1 - a ^ 2 / (1 + √(1 - a ^ 2)) ^ 2) * a ^ 2 :=
          mul_le_mul_of_nonneg_right hgt.le (sq_nonneg a)
      _ = a ^ 2 - (1 - √(1 - a ^ 2)) ^ 2 := h_alg.symm
      _ ≤ a ^ 2 - u1 * u2 := by linarith
  exact ⟨hpart1, hpart2⟩

/-- Case `u1 * u2 < 0` of the auxiliary quadratic estimates. -/
theorem lemma_l5_neg {a u1 u2 : ℝ} (hu1 : |u1| ≤ a) (hu2 : |u2| ≤ a) (hneg : u1 * u2 < 0) :
    (u1 - u2) ^ 2 ≤ 2 * (a ^ 2 - u1 * u2) ∧ a ^ 2 ≤ a ^ 2 - u1 * u2 := by
  have hu1_sq : u1 ^ 2 ≤ a ^ 2 := by
    have : |u1| ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hu1 2
    simpa [sq_abs] using this
  have hu2_sq : u2 ^ 2 ≤ a ^ 2 := by
    have : |u2| ^ 2 ≤ a ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hu2 2
    simpa [sq_abs] using this
  constructor <;> linarith

/-- Combined auxiliary quadratic estimates for `0 < a ≤ a0` and `|u1|, |u2| ≤ a` satisfying
`|u1 + u2| ≤ a ^ 2 + u1 * u2`. -/
theorem lemma_l5 {a u1 u2 : ℝ} (ha0 : 0 < a) (ha_le : a ≤ a0)
    (hu1 : |u1| ≤ a) (hu2 : |u2| ≤ a) (h13 : |u1 + u2| ≤ a ^ 2 + u1 * u2) :
    (0 ≤ u1 * u2 →
        (u1 - u2) ^ 2 ≤ (235309 / 1000000) * (a ^ 2 - u1 * u2) ∧
          (933029 / 1000000) * a ^ 2 ≤ a ^ 2 - u1 * u2) ∧
      (u1 * u2 < 0 →
        (u1 - u2) ^ 2 ≤ 2 * (a ^ 2 - u1 * u2) ∧ a ^ 2 ≤ a ^ 2 - u1 * u2) :=
  ⟨fun hnn => lemma_l5_nonneg ha0 ha_le hu1 hu2 h13 hnn,
    fun hneg => lemma_l5_neg hu1 hu2 hneg⟩

/-- Strict comparison inequality on opposite horizontal segments in the small-`a` regime
`0 < a < a0` under `|u1 + u2| ≤ a ^ 2 + u1 * u2`. -/
theorem strict_2C_of_opposite_sides_lt_a0 {a u1 u2 : ℝ} (ha0 : 0 < a) (ha_lt : a < a0)
    (hu1 : |u1| ≤ a) (hu2 : |u2| ≤ a) (h13 : |u1 + u2| ≤ a ^ 2 + u1 * u2) :
    Real.tanh ((Complex.domainHyperbolicDist openSquare
      ((u1 : ℂ) - I * (a : ℂ)) ((u2 : ℂ) + I * (a : ℂ))).toReal / 2) <
      Clambda0 * Metric.triangularRatioDist openSquare
        ((u1 : ℂ) - I * (a : ℂ)) ((u2 : ℂ) + I * (a : ℂ)) := by
  have hr := rOfA_mem_Ioo_r0 ha0 ha_lt
  have hE_lt : Efun (rOfA a) < 3360 / 10000 :=
    (Efun_monoOn ⟨hr.1, hr.2.le⟩ ⟨r0_mem_Ioo.1, le_rfl⟩ hr.2.le).trans_lt Efun_r0_bounds.2
  have h12d : (1 + Afun (rOfA a)) * √(1 + (u1 - u2) ^ 2 / 4) <
      √((1 + Cconst ^ 2 * (a ^ 2 - u1 * u2)) ^ 2 + Cconst ^ 4 * a ^ 2 * (u1 + u2) ^ 2) -
        2 * Afun (rOfA a) * Bfun (rOfA a) ^ 2 - Afun (rOfA a) ^ 2 * Bfun (rOfA a) ^ 2 := by
    rcases le_or_gt 0 (u1 * u2) with hnn | hneg
    · obtain ⟨h1, h2⟩ := lemma_l5_nonneg ha0 ha_lt.le hu1 hu2 h13 hnn
      have hE_gamma := hE_lt.trans gamma1_gt
      have h16 := lemma_t10_strict ha0 ha_lt (by norm_num) h2 hE_gamma
      exact lemma_t9_strict ha0 ha_lt (by norm_num) h1 h2 h16
    · obtain ⟨h1, h2⟩ := lemma_l5_neg hu1 hu2 hneg
      have h2' : 1 * a ^ 2 ≤ a ^ 2 - u1 * u2 := by simpa using h2
      have hE_gamma := hE_lt.trans gamma2_gt
      have h16 := lemma_t10_strict ha0 ha_lt one_pos h2' hE_gamma
      exact lemma_t9_strict ha0 ha_lt one_pos h1 h2' h16
  exact eq_12d_strict_implies_strict_2C ha0 ha_lt hu1 hu2 h13 h12d

/-- **Main opposite-segment strict comparison estimate** for all `0 < a < 1`, `|u1|, |u2| ≤ a`,
and `|u1 + u2| ≤ a ^ 2 + u1 * u2`. -/
theorem strict_2C_of_opposite_sides {a u1 u2 : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hu1 : |u1| ≤ a) (hu2 : |u2| ≤ a) (h13 : |u1 + u2| ≤ a ^ 2 + u1 * u2) :
    Real.tanh ((Complex.domainHyperbolicDist openSquare
      ((u1 : ℂ) - I * (a : ℂ)) ((u2 : ℂ) + I * (a : ℂ))).toReal / 2) <
      Clambda0 * Metric.triangularRatioDist openSquare
        ((u1 : ℂ) - I * (a : ℂ)) ((u2 : ℂ) + I * (a : ℂ)) := by
  rcases lt_or_ge a a0 with ha_lt | ha_ge
  · exact strict_2C_of_opposite_sides_lt_a0 ha0 ha_lt hu1 hu2 h13
  · exact corollary_t7 ha_ge ha1 hu1 hu2 h13

/-- Non-strict comparison inequality on opposite horizontal segments for all `0 < a < 1`,
`|u1|, |u2| ≤ a`, and `|u1 + u2| ≤ a ^ 2 + u1 * u2`. -/
theorem le_2C_of_opposite_sides {a u1 u2 : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hu1 : |u1| ≤ a) (hu2 : |u2| ≤ a) (h13 : |u1 + u2| ≤ a ^ 2 + u1 * u2) :
    Real.tanh ((Complex.domainHyperbolicDist openSquare
      ((u1 : ℂ) - I * (a : ℂ)) ((u2 : ℂ) + I * (a : ℂ))).toReal / 2) ≤
      Clambda0 * Metric.triangularRatioDist openSquare
        ((u1 : ℂ) - I * (a : ℂ)) ((u2 : ℂ) + I * (a : ℂ)) :=
  (strict_2C_of_opposite_sides ha0 ha1 hu1 hu2 h13).le

end Papers.arxiv_2602_04733
