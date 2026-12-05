module

/- Source paper attribution (adapted work):
   Adapted from: Yunjiang Jiang, "A 0.41275 lower bound for the
   three-dimensional Blaschke--Lebesgue problem", arXiv:2610.13964v1,
   https://arxiv.org/abs/2610.13964v1. Copyright (c) 2026 Yunjiang Jiang,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original author is implied.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Edge Spindles and Flank Integral Calculus (`arXiv:2610.13964`)

Formalization of the edge-spindle and face-edge flank integral calculus in Section 5 of
*A 0.41275 lower bound for the three-dimensional Blaschke--Lebesgue problem* by Yunjiang Jiang
(`Blaschke_Lebesgue_ANALYTIC_FINAL.tex`).

## Main declarations

- **Spindle profile and closed-form integral**: `Papers.«arxiv-2610.13964».bEdge`,
  `Papers.«arxiv-2610.13964».tZero`, `Papers.«arxiv-2610.13964».spindleJ`,
  `Papers.«arxiv-2610.13964».spindleJ_eq`,
  `Papers.«arxiv-2610.13964».spindleJ_sqrt_hasDerivAt`,
  `Papers.«arxiv-2610.13964».spindleJ_sqrt_deriv_nonneg`,
  `Papers.«arxiv-2610.13964».spindleJ_sqrt_deriv_monoOn`,
  `Papers.«arxiv-2610.13964».spindleJ_sqrt_deriv_q_monoOn`,
  `Papers.«arxiv-2610.13964».spindleJ_sqrt_deriv_at_one`,
  `Papers.«arxiv-2610.13964».spindleJ_sqrt_deriv_q_at_one`,
  `Papers.«arxiv-2610.13964».spindleJ_one_sub_le`,
  `Papers.«arxiv-2610.13964».spindleJ_one`, `Papers.«arxiv-2610.13964».spindleJ_one_gt`,
  `Papers.«arxiv-2610.13964».spindleJ_one_lt`,
  `Papers.«arxiv-2610.13964».spindleJ_sqrt_deriv_one_lt`.
- **Flank integral and wedge bound**: `Papers.«arxiv-2610.13964».flankJ`,
  `Papers.«arxiv-2610.13964».flankJ_bEdge`,
  `Papers.«arxiv-2610.13964».flankJ_hasDerivAt`, `Papers.«arxiv-2610.13964».flankJ_deriv_le`,
  `Papers.«arxiv-2610.13964».flankJ_sub_spindleJ_ge`,
  `Papers.«arxiv-2610.13964».flankProfileA_mem_Icc`,
  `Papers.«arxiv-2610.13964».flankProfileA_integral`,
  `Papers.«arxiv-2610.13964».flankJ_integral_ge`.
- **Edge-flank simplification**: `Papers.«arxiv-2610.13964».flankLower`,
  `Papers.«arxiv-2610.13964».flankLower_zero_zero`,
  `Papers.«arxiv-2610.13964».flankLower_monoOn_delta`,
  `Papers.«arxiv-2610.13964».flankLower_zero_sub_le`,
  `Papers.«arxiv-2610.13964».flankLower_ge_zero_sub`,
  `Papers.«arxiv-2610.13964».flank_final_lower`,
  `Papers.«arxiv-2610.13964».flankJ_integral_ge_final`.

## Source correspondence

- Section 5.1 (lines 385–402): `bEdge`, `tZero`, `spindleJ`, `spindleJ_eq`.
- Section 5.2 (lines 439–451): `spindleJ_sqrt_hasDerivAt`, `spindleJ_sqrt_deriv_nonneg`,
  `spindleJ_sqrt_deriv_monoOn`, `spindleJ_sqrt_deriv_q_monoOn`, `spindleJ_sqrt_deriv_at_one`,
  `spindleJ_sqrt_deriv_q_at_one`, `spindleJ_one_sub_le`, `spindleJ_one`, `spindleJ_one_gt`,
  `spindleJ_one_lt`, `spindleJ_sqrt_deriv_one_lt`.
- Section 5.3 (lines 477–520): `flankJ`, `flankJ_bEdge`, `flankJ_hasDerivAt`, `flankJ_deriv_le`,
  `flankJ_sub_spindleJ_ge`, `flankProfileA_mem_Icc`, `flankProfileA_integral`, `flankJ_integral_ge`,
  `flankLower`, `flankLower_zero_zero`, `flankLower_monoOn_delta`, `flankLower_zero_sub_le`,
  `flankLower_ge_zero_sub`, `flank_final_lower`, `flankJ_integral_ge_final`.

-/

@[expose] public section

namespace Papers.arxiv_2610_13964

open MeasureTheory Set
open scoped Topology Interval

private lemma sqrt_three_fourths : Real.sqrt (3 / 4 : ℝ) = Real.sqrt 3 / 2 := by
  rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma hasDerivAt_arcsin_comp {f : ℝ → ℝ} {f' x : ℝ}
    (hf : HasDerivAt f f' x) (hm1 : f x ≠ -1) (h1 : f x ≠ 1) :
    HasDerivAt (fun t ↦ Real.arcsin (f t)) (1 / Real.sqrt (1 - f x ^ 2) * f') x := by
  simpa [Function.comp_def] using (Real.hasDerivAt_arcsin hm1 h1).comp x hf

/-! ### 1. Spindle Profile and Closed-Form Integral -/

/-- The distance $b_\ell = \sqrt{1 - \ell^2 / 4}$ from the midpoint of an edge of length $\ell$
to the center of a unit sphere passing through both endpoints. -/
noncomputable def bEdge (ℓ : ℝ) : ℝ := Real.sqrt (1 - ℓ ^ 2 / 4)

/-- Definitional formula for `bEdge`. -/
theorem bEdge_def (ℓ : ℝ) : bEdge ℓ = Real.sqrt (1 - ℓ ^ 2 / 4) := by rfl

/-- `bEdge ℓ` is always nonnegative. -/
@[simp]
theorem bEdge_nonneg (ℓ : ℝ) : 0 ≤ bEdge ℓ := Real.sqrt_nonneg _

/-- Square of `bEdge ℓ` when `ℓ ^ 2 ≤ 4`. -/
theorem bEdge_sq {ℓ : ℝ} (hℓ : ℓ ^ 2 ≤ 4) : bEdge ℓ ^ 2 = 1 - ℓ ^ 2 / 4 :=
  Real.sq_sqrt (by linarith)

/-- `bEdge ℓ` is strictly positive when `ℓ ^ 2 < 4`. -/
theorem bEdge_pos {ℓ : ℝ} (hℓ : ℓ ^ 2 < 4) : 0 < bEdge ℓ :=
  Real.sqrt_pos.mpr (by linarith)

/-- Evaluation `bEdge 1 = √3 / 2`. -/
@[simp]
theorem bEdge_one : bEdge 1 = Real.sqrt 3 / 2 := by
  rw [bEdge_def]
  have h1 : (1 - (1 : ℝ) ^ 2 / 4) = 3 / 4 := by norm_num
  rw [h1, Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Derivative of `bEdge` at `ℓ` when `ℓ ^ 2 < 4`. -/
theorem hasDerivAt_bEdge {ℓ : ℝ} (hℓ : ℓ ^ 2 < 4) :
    HasDerivAt bEdge (-ℓ / (4 * bEdge ℓ)) ℓ := by
  have hpos : 0 < 1 - ℓ ^ 2 / 4 := by linarith
  have hinner : HasDerivAt (fun x : ℝ ↦ 1 - x ^ 2 / 4) (-ℓ / 2) ℓ := by
    have hpow := (hasDerivAt_pow 2 ℓ).div_const 4
    convert (hasDerivAt_const ℓ (1 : ℝ)).fun_sub hpow using 1
    norm_num
    ring
  have hsqrt : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2 / 4))
      ((-ℓ / 2) / (2 * Real.sqrt (1 - ℓ ^ 2 / 4))) ℓ :=
    hinner.sqrt hpos.ne'
  change HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x ^ 2 / 4)) (-ℓ / (4 * bEdge ℓ)) ℓ
  convert hsqrt using 1
  rw [bEdge_def]
  ring

/-- The radial spindle height profile $t_0(z) = \sqrt{1 - z^2} - b_\ell$ along an edge of
length $\ell$. -/
noncomputable def tZero (ℓ z : ℝ) : ℝ := Real.sqrt (1 - z ^ 2) - bEdge ℓ

/-- Definitional formula for `tZero`. -/
theorem tZero_def (ℓ z : ℝ) : tZero ℓ z = Real.sqrt (1 - z ^ 2) - bEdge ℓ := by rfl

/-- Nonnegativity of `tZero ℓ z` for `|z| ≤ ℓ / 2`. -/
theorem tZero_nonneg {ℓ z : ℝ} (hz : |z| ≤ ℓ / 2) : 0 ≤ tZero ℓ z := by
  rw [tZero_def, bEdge_def, sub_nonneg]
  apply Real.sqrt_le_sqrt
  have hz2 : z ^ 2 ≤ (ℓ / 2) ^ 2 := by
    rw [← sq_abs z]
    exact sq_le_sq' (by linarith [abs_nonneg z]) hz
  linarith

/-- The edge spindle integral $J(\ell) = \int_{-\ell/2}^{\ell/2} t_0(z)^2\,\mathrm{d}z$. -/
noncomputable def spindleJ (ℓ : ℝ) : ℝ :=
  ∫ z in (-ℓ / 2)..(ℓ / 2), tZero ℓ z ^ 2

/-- Definitional formula for `spindleJ`. -/
theorem spindleJ_def (ℓ : ℝ) : spindleJ ℓ = ∫ z in (-ℓ / 2)..(ℓ / 2), tZero ℓ z ^ 2 := by rfl

/-- `spindleJ ℓ` is nonnegative for `0 ≤ ℓ`. -/
theorem spindleJ_nonneg {ℓ : ℝ} (hℓ : 0 ≤ ℓ) : 0 ≤ spindleJ ℓ := by
  rw [spindleJ_def]
  refine intervalIntegral.integral_nonneg (by linarith) fun z _ ↦ sq_nonneg _

/-- Closed-form evaluation of the edge spindle integral `spindleJ ℓ` for `0 ≤ ℓ ≤ 2`. -/
theorem spindleJ_eq {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ2 : ℓ ≤ 2) :
    spindleJ ℓ = ℓ - ℓ ^ 3 / 12 - 2 * bEdge ℓ * Real.arcsin (ℓ / 2) := by
  rw [spindleJ_def]
  rcases eq_or_lt_of_le hℓ0 with rfl | hℓpos
  · simp [bEdge_def]
  have hb2 : bEdge ℓ ^ 2 = 1 - ℓ ^ 2 / 4 := bEdge_sq (by nlinarith)
  let G : ℝ → ℝ := fun z ↦
    (2 - ℓ ^ 2 / 4) * z - z ^ 3 / 3 - bEdge ℓ * (z * Real.sqrt (1 - z ^ 2) + Real.arcsin z)
  have hcont : ContinuousOn G (Icc (-ℓ / 2) (ℓ / 2)) := by
    refine Continuous.continuousOn ?_
    fun_prop
  have hderiv : ∀ z ∈ Ioo (-ℓ / 2) (ℓ / 2), HasDerivAt G (tZero ℓ z ^ 2) z := by
    intro z hz
    have hz_lo : -1 < z := by linarith [hz.1]
    have hz_hi : z < 1 := by linarith [hz.2]
    have h1z2_pos : 0 < 1 - z ^ 2 := by nlinarith
    have hsq : Real.sqrt (1 - z ^ 2) ^ 2 = 1 - z ^ 2 := Real.sq_sqrt h1z2_pos.le
    have hsq_ne : Real.sqrt (1 - z ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1z2_pos).ne'
    have h_sqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 - t ^ 2))
        (-z / Real.sqrt (1 - z ^ 2)) z := by
      have hinner : HasDerivAt (fun t : ℝ ↦ 1 - t ^ 2) (-2 * z) z := by
        convert (hasDerivAt_const z (1 : ℝ)).fun_sub (hasDerivAt_pow 2 z) using 1
        norm_num
      convert hinner.sqrt h1z2_pos.ne' using 1
      ring
    have h_arcsin : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - z ^ 2)) z :=
      Real.hasDerivAt_arcsin hz_lo.ne' hz_hi.ne
    have h_prod : HasDerivAt (fun t : ℝ ↦ t * Real.sqrt (1 - t ^ 2))
        (1 * Real.sqrt (1 - z ^ 2) + z * (-z / Real.sqrt (1 - z ^ 2))) z :=
      (hasDerivAt_id z).fun_mul h_sqrt
    have hG : HasDerivAt G
        ((2 - ℓ ^ 2 / 4) - z ^ 2 -
          bEdge ℓ * ((1 * Real.sqrt (1 - z ^ 2) + z * (-z / Real.sqrt (1 - z ^ 2))) +
            1 / Real.sqrt (1 - z ^ 2))) z := by
      have h1 : HasDerivAt (fun t : ℝ ↦ (2 - ℓ ^ 2 / 4) * t - t ^ 3 / 3)
          ((2 - ℓ ^ 2 / 4) - z ^ 2) z := by
        have hp := (hasDerivAt_pow 3 z).div_const 3
        convert ((hasDerivAt_id' z).const_mul (2 - ℓ ^ 2 / 4)).fun_sub hp using 1
        norm_num
      exact h1.fun_sub ((h_prod.fun_add h_arcsin).const_mul (bEdge ℓ))
    refine hG.congr_deriv ?_
    rw [tZero_def]
    have hcalc : (1 * Real.sqrt (1 - z ^ 2) + z * (-z / Real.sqrt (1 - z ^ 2))) +
        1 / Real.sqrt (1 - z ^ 2) = 2 * Real.sqrt (1 - z ^ 2) := by
      field_simp [hsq_ne]
      rw [hsq]
      ring
    rw [hcalc]
    calc
      (2 - ℓ ^ 2 / 4) - z ^ 2 - bEdge ℓ * (2 * Real.sqrt (1 - z ^ 2))
          = (1 - z ^ 2) + (1 - ℓ ^ 2 / 4) - 2 * bEdge ℓ * Real.sqrt (1 - z ^ 2) := by ring
      _ = Real.sqrt (1 - z ^ 2) ^ 2 + bEdge ℓ ^ 2 -
            2 * bEdge ℓ * Real.sqrt (1 - z ^ 2) := by rw [hsq, hb2]
      _ = (Real.sqrt (1 - z ^ 2) - bEdge ℓ) ^ 2 := by ring
  have hint : IntervalIntegrable (fun z ↦ tZero ℓ z ^ 2) volume (-ℓ / 2) (ℓ / 2) := by
    have hcont_int : Continuous (fun z ↦ tZero ℓ z ^ 2) := by
      unfold tZero
      fun_prop
    exact hcont_int.intervalIntegrable _ _
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith) hcont hderiv hint
  rw [hftc]
  have hsqrt_end : Real.sqrt (1 - (ℓ / 2) ^ 2) = bEdge ℓ := by
    rw [bEdge_def]
    ring_nf
  have hsqrt_neg : Real.sqrt (1 - (-ℓ / 2) ^ 2) = bEdge ℓ := by
    rw [bEdge_def]
    ring_nf
  have harcsin_neg : Real.arcsin (-ℓ / 2) = -Real.arcsin (ℓ / 2) := by
    rw [show (-ℓ / 2 : ℝ) = -(ℓ / 2) by ring, Real.arcsin_neg]
  simp only [G, hsqrt_end, hsqrt_neg, harcsin_neg]
  calc
    (2 - ℓ ^ 2 / 4) * (ℓ / 2) - (ℓ / 2) ^ 3 / 3 -
        bEdge ℓ * ((ℓ / 2) * bEdge ℓ + Real.arcsin (ℓ / 2)) -
        ((2 - ℓ ^ 2 / 4) * (-ℓ / 2) - (-ℓ / 2) ^ 3 / 3 -
          bEdge ℓ * ((-ℓ / 2) * bEdge ℓ + -Real.arcsin (ℓ / 2)))
        = (2 - ℓ ^ 2 / 4) * ℓ - ℓ ^ 3 / 12 - ℓ * bEdge ℓ ^ 2 -
            2 * bEdge ℓ * Real.arcsin (ℓ / 2) := by ring
    _ = (2 - ℓ ^ 2 / 4) * ℓ - ℓ ^ 3 / 12 - ℓ * (1 - ℓ ^ 2 / 4) -
          2 * bEdge ℓ * Real.arcsin (ℓ / 2) := by rw [hb2]
    _ = ℓ - ℓ ^ 3 / 12 - 2 * bEdge ℓ * Real.arcsin (ℓ / 2) := by ring

/-- Derivative of `q ↦ spindleJ (Real.sqrt q)` on `(0, 4)`. -/
theorem spindleJ_sqrt_hasDerivAt {q : ℝ} (hq0 : 0 < q) (hq4 : q < 4) :
    HasDerivAt (fun x ↦ spindleJ (Real.sqrt x))
      ((Real.arcsin (Real.sqrt q / 2) - Real.sqrt q * Real.sqrt (1 - q / 4) / 2) /
        (4 * Real.sqrt (1 - q / 4))) q := by
  have hev : (fun x ↦ spindleJ (Real.sqrt x)) =ᶠ[𝓝 q]
      (fun x ↦ Real.sqrt x - Real.sqrt x ^ 3 / 12 -
        2 * Real.sqrt (1 - x / 4) * Real.arcsin (Real.sqrt x / 2)) := by
    filter_upwards [Ioo_mem_nhds hq0 hq4] with x hx
    have hx_le : Real.sqrt x ≤ 2 := by
      calc Real.sqrt x ≤ Real.sqrt 4 := Real.sqrt_le_sqrt hx.2.le
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [spindleJ_eq (Real.sqrt_nonneg x) hx_le, bEdge_def, Real.sq_sqrt hx.1.le]
  have hb_pos : 0 < Real.sqrt (1 - q / 4) := Real.sqrt_pos.mpr (by linarith)
  have hsq_pos : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hsq_lt : Real.sqrt q < 2 := by
    calc Real.sqrt q < Real.sqrt 4 := Real.sqrt_lt_sqrt hq0.le hq4
      _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h_sqrt_q : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt q)) q := by
    simpa [one_div] using (hasDerivAt_id q).sqrt hq0.ne'
  have h_pow3 : HasDerivAt (fun x : ℝ ↦ Real.sqrt x ^ 3 / 12)
      (3 * Real.sqrt q ^ 2 * (1 / (2 * Real.sqrt q)) / 12) q :=
    (h_sqrt_q.pow 3).div_const 12
  have h_b : HasDerivAt (fun x : ℝ ↦ Real.sqrt (1 - x / 4))
      (-(1 / 4) / (2 * Real.sqrt (1 - q / 4))) q := by
    have hlin : HasDerivAt (fun x : ℝ ↦ 1 - x / 4) (-(1 / 4)) q := by
      convert (hasDerivAt_const q (1 : ℝ)).fun_sub ((hasDerivAt_id' q).div_const 4) using 1
      norm_num
    exact hlin.sqrt (by linarith : (1 - q / 4 : ℝ) ≠ 0)
  have h_arg_ne1 : Real.sqrt q / 2 ≠ 1 := by linarith
  have h_arg_nem1 : Real.sqrt q / 2 ≠ -1 := by linarith
  have h_asin : HasDerivAt (fun x : ℝ ↦ Real.arcsin (Real.sqrt x / 2))
      (1 / Real.sqrt (1 - (Real.sqrt q / 2) ^ 2) * (1 / (2 * Real.sqrt q) / 2)) q :=
    hasDerivAt_arcsin_comp (h_sqrt_q.div_const 2) h_arg_nem1 h_arg_ne1
  have h_prod := (h_b.const_mul 2).fun_mul h_asin
  have h_full := (h_sqrt_q.fun_sub h_pow3).fun_sub h_prod
  refine (h_full.congr_of_eventuallyEq hev).congr_deriv ?_
  have h_sq_sub : Real.sqrt (1 - (Real.sqrt q / 2) ^ 2) = Real.sqrt (1 - q / 4) := by
    congr 1
    rw [div_pow, Real.sq_sqrt hq0.le]
    norm_num
  rw [h_sq_sub]
  field_simp [hb_pos.ne', hsq_pos.ne']
  ring_nf

/-- The numerator `ℓ ↦ Real.arcsin (ℓ / 2) - ℓ * bEdge ℓ / 2` is strictly increasing on `[0, 2)`
and hence nonnegative. -/
private lemma arcsin_sub_half_mul_bEdge_strictMonoOn :
    StrictMonoOn (fun ℓ ↦ Real.arcsin (ℓ / 2) - ℓ * bEdge ℓ / 2) (Ico 0 2) := by
  refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Ico 0 2)
    (f' := fun ℓ ↦ ℓ ^ 2 / (4 * bEdge ℓ)) ?_ ?_ ?_
  · unfold bEdge
    fun_prop
  · rw [interior_Ico]
    intro ℓ hℓ
    have hℓ2 : ℓ ^ 2 < 4 := by nlinarith [hℓ.1, hℓ.2]
    have hb_pos : 0 < bEdge ℓ := bEdge_pos hℓ2
    have hasin : HasDerivAt (fun x ↦ Real.arcsin (x / 2))
        (1 / Real.sqrt (1 - (ℓ / 2) ^ 2) * (1 / 2)) ℓ :=
      hasDerivAt_arcsin_comp ((hasDerivAt_id' ℓ).div_const 2)
        (by linarith [hℓ.1]) (by linarith [hℓ.2])
    have hprod := ((hasDerivAt_id' ℓ).fun_mul (hasDerivAt_bEdge hℓ2)).div_const 2
    have hderiv := hasin.fun_sub hprod
    have hsqrt_b : Real.sqrt (1 - (ℓ / 2) ^ 2) = bEdge ℓ := by
      rw [bEdge_def]
      ring_nf
    have hcalc : 1 / Real.sqrt (1 - (ℓ / 2) ^ 2) * (1 / 2) -
        (1 * bEdge ℓ + ℓ * (-ℓ / (4 * bEdge ℓ))) / 2 = ℓ ^ 2 / (4 * bEdge ℓ) := by
      rw [hsqrt_b]
      have hb2 : bEdge ℓ ^ 2 = 1 - ℓ ^ 2 / 4 := bEdge_sq hℓ2.le
      field_simp [hb_pos.ne']
      rw [hb2]
      ring
    rw [hcalc] at hderiv
    exact hderiv.hasDerivWithinAt
  · rw [interior_Ico]
    intro ℓ hℓ
    have hℓpos : 0 < ℓ := hℓ.1
    have hb_pos : 0 < bEdge ℓ := bEdge_pos (by nlinarith [hℓ.1, hℓ.2])
    positivity

/-- Nonnegativity of the derivative `(Real.arcsin (ℓ / 2) - ℓ * bEdge ℓ / 2) / (4 * bEdge ℓ)`
for `0 ≤ ℓ < 2`. -/
theorem spindleJ_sqrt_deriv_nonneg {ℓ : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ2 : ℓ < 2) :
    0 ≤ (Real.arcsin (ℓ / 2) - ℓ * bEdge ℓ / 2) / (4 * bEdge ℓ) := by
  have hnum : 0 ≤ Real.arcsin (ℓ / 2) - ℓ * bEdge ℓ / 2 := by
    rcases eq_or_lt_of_le hℓ0 with rfl | hℓpos
    · simp
    · have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 2 := ⟨le_rfl, by norm_num⟩
      have hmem : ℓ ∈ Ico (0 : ℝ) 2 := ⟨hℓ0, hℓ2⟩
      have hlt := arcsin_sub_half_mul_bEdge_strictMonoOn h0 hmem hℓpos
      simpa using hlt.le
  have hb_pos : 0 < bEdge ℓ := bEdge_pos (by nlinarith)
  exact div_nonneg hnum (by positivity)

/-- Monotonicity of `ℓ ↦ (Real.arcsin (ℓ / 2) - ℓ * bEdge ℓ / 2) / (4 * bEdge ℓ)` on
`Set.Ico 0 2`. -/
theorem spindleJ_sqrt_deriv_monoOn_Ico :
    MonotoneOn (fun ℓ ↦ (Real.arcsin (ℓ / 2) - ℓ * bEdge ℓ / 2) / (4 * bEdge ℓ)) (Ico 0 2) := by
  intro x hx y hy hxy
  have hnum_x : 0 ≤ Real.arcsin (x / 2) - x * bEdge x / 2 := by
    have h0 : (0 : ℝ) ∈ Ico (0 : ℝ) 2 := ⟨le_rfl, by norm_num⟩
    rcases eq_or_lt_of_le hx.1 with rfl | hxpos
    · simp
    · exact le_of_lt (by simpa using arcsin_sub_half_mul_bEdge_strictMonoOn h0 hx hxpos)
  have hnum_xy :
      Real.arcsin (x / 2) - x * bEdge x / 2 ≤ Real.arcsin (y / 2) - y * bEdge y / 2 := by
    rcases eq_or_lt_of_le hxy with rfl | hlt
    · exact le_rfl
    · exact (arcsin_sub_half_mul_bEdge_strictMonoOn hx hy hlt).le
  have hbx : 0 < bEdge x := bEdge_pos (by nlinarith [hx.1, hx.2])
  have hby : 0 < bEdge y := bEdge_pos (by nlinarith [hy.1, hy.2])
  have hby_le : bEdge y ≤ bEdge x := by
    rw [bEdge_def, bEdge_def]
    exact Real.sqrt_le_sqrt (by nlinarith [hx.1, hy.1])
  calc
    (Real.arcsin (x / 2) - x * bEdge x / 2) / (4 * bEdge x)
        ≤ (Real.arcsin (y / 2) - y * bEdge y / 2) / (4 * bEdge x) :=
      div_le_div_of_nonneg_right hnum_xy (by positivity)
    _ ≤ (Real.arcsin (y / 2) - y * bEdge y / 2) / (4 * bEdge y) :=
      div_le_div_of_nonneg_left (hnum_x.trans hnum_xy) (by positivity) (by linarith)

/-- Monotonicity of `ℓ ↦ (Real.arcsin (ℓ / 2) - ℓ * bEdge ℓ / 2) / (4 * bEdge ℓ)` on `(0, 1]`. -/
theorem spindleJ_sqrt_deriv_monoOn :
    MonotoneOn (fun ℓ ↦ (Real.arcsin (ℓ / 2) - ℓ * bEdge ℓ / 2) / (4 * bEdge ℓ)) (Ioc 0 1) :=
  spindleJ_sqrt_deriv_monoOn_Ico.mono fun _ hx ↦ ⟨hx.1.le, by linarith [hx.2]⟩

/-- Monotonicity of the derivative `q ↦ d/dq (spindleJ √q)` on `(0, 1]`. -/
theorem spindleJ_sqrt_deriv_q_monoOn :
    MonotoneOn (fun q ↦ (Real.arcsin (Real.sqrt q / 2) -
      Real.sqrt q * Real.sqrt (1 - q / 4) / 2) / (4 * Real.sqrt (1 - q / 4))) (Ioc 0 1) := by
  intro q₁ hq₁ q₂ hq₂ hq
  have hsq₁ : Real.sqrt q₁ ∈ Ico (0 : ℝ) 2 := ⟨Real.sqrt_nonneg _, by
    calc Real.sqrt q₁ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hq₁.2
      _ = 1 := Real.sqrt_one
      _ < 2 := by norm_num⟩
  have hsq₂ : Real.sqrt q₂ ∈ Ico (0 : ℝ) 2 := ⟨Real.sqrt_nonneg _, by
    calc Real.sqrt q₂ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hq₂.2
      _ = 1 := Real.sqrt_one
      _ < 2 := by norm_num⟩
  have hb₁ : bEdge (Real.sqrt q₁) = Real.sqrt (1 - q₁ / 4) := by
    rw [bEdge_def, Real.sq_sqrt hq₁.1.le]
  have hb₂ : bEdge (Real.sqrt q₂) = Real.sqrt (1 - q₂ / 4) := by
    rw [bEdge_def, Real.sq_sqrt hq₂.1.le]
  simpa only [← hb₁, ← hb₂] using
    spindleJ_sqrt_deriv_monoOn_Ico hsq₁ hsq₂ (Real.sqrt_le_sqrt hq)

/-- Exact value at `ℓ = 1` of the derivative
`(Real.arcsin (ℓ / 2) - ℓ * bEdge ℓ / 2) / (4 * bEdge ℓ)`. -/
theorem spindleJ_sqrt_deriv_at_one :
    (Real.arcsin (1 / 2) - 1 * bEdge 1 / 2) / (4 * bEdge 1) =
      Real.pi / (12 * Real.sqrt 3) - 1 / 8 := by
  have hasin : Real.arcsin (1 / 2) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six, Real.arcsin_sin] <;> linarith [Real.pi_pos]
  rw [hasin, bEdge_one]
  have hsq3 : Real.sqrt 3 ≠ 0 := by positivity
  field_simp [hsq3]
  ring

/-- Exact value at `q = 1` of the derivative of `q ↦ spindleJ (Real.sqrt q)`. -/
theorem spindleJ_sqrt_deriv_q_at_one :
    (Real.arcsin (Real.sqrt 1 / 2) - Real.sqrt 1 * Real.sqrt (1 - 1 / 4) / 2) /
      (4 * Real.sqrt (1 - 1 / 4)) = Real.pi / (12 * Real.sqrt 3) - 1 / 8 := by
  rw [show (1 - (1 : ℝ) / 4) = 3 / 4 by norm_num, Real.sqrt_one, sqrt_three_fourths]
  simpa [bEdge_one] using spindleJ_sqrt_deriv_at_one

/-- Linear upper and lower estimate for `spindleJ 1 - spindleJ (Real.sqrt (1 - δ))` on `[0, 1]`. -/
theorem spindleJ_one_sub_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) :
    0 ≤ spindleJ 1 - spindleJ (Real.sqrt (1 - δ)) ∧
      spindleJ 1 - spindleJ (Real.sqrt (1 - δ)) ≤
        (Real.pi / (12 * Real.sqrt 3) - 1 / 8) * δ := by
  let f : ℝ → ℝ := fun q ↦ spindleJ (Real.sqrt q)
  have hf_cont : ContinuousOn f (Icc 0 1) := by
    have hcont_rhs : ContinuousOn (fun q : ℝ ↦ Real.sqrt q - Real.sqrt q ^ 3 / 12 -
        2 * Real.sqrt (1 - q / 4) * Real.arcsin (Real.sqrt q / 2)) (Icc 0 1) := by
      fun_prop
    refine hcont_rhs.congr fun q hq ↦ ?_
    have hsq_le : Real.sqrt q ≤ 2 := by
      calc Real.sqrt q ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hq.2
        _ = 1 := Real.sqrt_one
        _ ≤ 2 := by norm_num
    rw [show f q = spindleJ (Real.sqrt q) from rfl, spindleJ_eq (Real.sqrt_nonneg q) hsq_le,
      bEdge_def, Real.sq_sqrt hq.1]
  have hf_diff : DifferentiableOn ℝ f (interior (Icc 0 1)) := by
    rw [interior_Icc]
    intro q hq
    exact (spindleJ_sqrt_hasDerivAt hq.1 (by linarith [hq.2])).differentiableAt
      |>.differentiableWithinAt
  have hf_nonneg : ∀ q ∈ interior (Icc 0 1), 0 ≤ deriv f q := by
    rw [interior_Icc]
    intro q hq
    have hd := spindleJ_sqrt_hasDerivAt hq.1 (by linarith [hq.2])
    rw [hd.deriv]
    have hsq_lt : Real.sqrt q < 2 := by
      calc Real.sqrt q < Real.sqrt 4 := Real.sqrt_lt_sqrt hq.1.le (by linarith [hq.2])
        _ = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hb : Real.sqrt (1 - q / 4) = bEdge (Real.sqrt q) := by
      rw [bEdge_def, Real.sq_sqrt hq.1.le]
    simpa only [← hb] using spindleJ_sqrt_deriv_nonneg (Real.sqrt_nonneg q) hsq_lt
  have hf_le : ∀ q ∈ interior (Icc 0 1), deriv f q ≤ Real.pi / (12 * Real.sqrt 3) - 1 / 8 := by
    rw [interior_Icc]
    intro q hq
    have hd := spindleJ_sqrt_hasDerivAt hq.1 (by linarith [hq.2])
    rw [hd.deriv]
    have hmono := spindleJ_sqrt_deriv_q_monoOn ⟨hq.1, hq.2.le⟩ ⟨by norm_num, le_rfl⟩ hq.2.le
    exact hmono.trans_eq spindleJ_sqrt_deriv_q_at_one
  have h1_mem : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
  have h1d_mem : 1 - δ ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h1d_le : 1 - δ ≤ 1 := by linarith
  have hlo := (convex_Icc 0 1).mul_sub_le_image_sub_of_le_deriv hf_cont hf_diff hf_nonneg
    (1 - δ) h1d_mem 1 h1_mem h1d_le
  have hhi := (convex_Icc 0 1).image_sub_le_mul_sub_of_deriv_le hf_cont hf_diff hf_le
    (1 - δ) h1d_mem 1 h1_mem h1d_le
  simp only [f, Real.sqrt_one, zero_mul, sub_sub_cancel] at hlo hhi
  exact ⟨hlo, hhi⟩

/-- Closed form `spindleJ 1 = 11 / 12 - π * √3 / 6`. -/
theorem spindleJ_one : spindleJ 1 = 11 / 12 - Real.pi * Real.sqrt 3 / 6 := by
  rw [spindleJ_eq (by norm_num) (by norm_num), bEdge_one]
  have hasin : Real.arcsin (1 / 2) = Real.pi / 6 := by
    rw [← Real.sin_pi_div_six, Real.arcsin_sin] <;> linarith [Real.pi_pos]
  rw [hasin]
  ring

/-- Lower rational bound `0.0097 < spindleJ 1`. -/
theorem spindleJ_one_gt : (0.0097 : ℝ) < spindleJ 1 := by
  rw [spindleJ_one]
  have hpi : Real.pi < 3.141593 := Real.pi_lt_d6
  have hsq3 : Real.sqrt 3 < 1.732051 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hprod : Real.pi * Real.sqrt 3 < 3.141593 * 1.732051 :=
    mul_lt_mul hpi hsq3.le (Real.sqrt_pos.mpr (by norm_num)) (by norm_num)
  linarith

/-- Upper rational bound `spindleJ 1 < 0.0098`. -/
theorem spindleJ_one_lt : spindleJ 1 < (0.0098 : ℝ) := by
  rw [spindleJ_one]
  have hpi : 3.141592 < Real.pi := Real.pi_gt_d6
  have hsq3 : (1.73205 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hprod : (3.141592 : ℝ) * 1.73205 < Real.pi * Real.sqrt 3 :=
    mul_lt_mul hpi hsq3.le (by norm_num) Real.pi_pos.le
  linarith

/-- Upper rational bound `π / (12 * √3) - 1 / 8 < 0.0262`. -/
theorem spindleJ_sqrt_deriv_one_lt : Real.pi / (12 * Real.sqrt 3) - 1 / 8 < (0.0262 : ℝ) := by
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have hsq3 : (1.732 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hdiv : Real.pi / (12 * Real.sqrt 3) < 3.1416 / (12 * 1.732) :=
    div_lt_div₀ hpi (by linarith) (by positivity) (by norm_num)
  linarith

/-! ### 2. Flank Integral and Volume Bound Along the Normal-Cone Wedge -/

/-- The parametrized flank integral
$J_A(\ell) = \int_{-\ell/2}^{\ell/2} (\sqrt{A^2 + \ell^2/4 - z^2} - A)^2\,\mathrm{d}z$. -/
noncomputable def flankJ (ℓ A : ℝ) : ℝ :=
  ∫ z in (-ℓ / 2)..(ℓ / 2), (Real.sqrt (A ^ 2 + ℓ ^ 2 / 4 - z ^ 2) - A) ^ 2

/-- Definitional formula for `flankJ`. -/
theorem flankJ_def (ℓ A : ℝ) :
    flankJ ℓ A = ∫ z in (-ℓ / 2)..(ℓ / 2), (Real.sqrt (A ^ 2 + ℓ ^ 2 / 4 - z ^ 2) - A) ^ 2 := by
  rfl

/-- At `A = bEdge ℓ`, `flankJ ℓ (bEdge ℓ)` coincides with `spindleJ ℓ` when `ℓ ^ 2 ≤ 4`. -/
theorem flankJ_bEdge {ℓ : ℝ} (hℓ : ℓ ^ 2 ≤ 4) : flankJ ℓ (bEdge ℓ) = spindleJ ℓ := by
  rw [flankJ_def, spindleJ_def]
  refine intervalIntegral.integral_congr fun z _ ↦ ?_
  rw [tZero_def, bEdge_sq hℓ]
  ring_nf

private lemma sq_le_sq_div_four_of_mem_uIcc {ℓ z : ℝ} (hz : z ∈ uIcc (-ℓ / 2) (ℓ / 2)) :
    z ^ 2 ≤ ℓ ^ 2 / 4 := by
  rcases le_total 0 ℓ with hℓ | hℓ
  · rw [uIcc_of_le (by linarith)] at hz
    nlinarith [hz.1, hz.2]
  · rw [uIcc_of_ge (by linarith)] at hz
    nlinarith [hz.1, hz.2]

/-- Differentiation under the integral sign for `A ↦ flankJ ℓ A` on `(0, ∞)`. -/
theorem flankJ_hasDerivAt (ℓ : ℝ) {A : ℝ} (hA : 0 < A) :
    HasDerivAt (flankJ ℓ)
      (∫ z in (-ℓ / 2)..(ℓ / 2),
        -2 * (Real.sqrt (A ^ 2 + ℓ ^ 2 / 4 - z ^ 2) - A) ^ 2 /
          Real.sqrt (A ^ 2 + ℓ ^ 2 / 4 - z ^ 2)) A := by
  let F : ℝ → ℝ → ℝ := fun x z ↦ (Real.sqrt (x ^ 2 + ℓ ^ 2 / 4 - z ^ 2) - x) ^ 2
  let F' : ℝ → ℝ → ℝ := fun x z ↦
    -2 * (Real.sqrt (x ^ 2 + ℓ ^ 2 / 4 - z ^ 2) - x) ^ 2 /
      Real.sqrt (x ^ 2 + ℓ ^ 2 / 4 - z ^ 2)
  let s : Set ℝ := Ioo (A / 2) (A + 1)
  let bound : ℝ → ℝ := fun _ ↦ 2 * ((A + 1) ^ 2 + ℓ ^ 2 / 4) / (A / 2)
  have hs : s ∈ 𝓝 A := Ioo_mem_nhds (by linarith) (by linarith)
  have hF_meas : ∀ᶠ x in 𝓝 A,
      AEStronglyMeasurable (F x) (volume.restrict (Ι (-ℓ / 2) (ℓ / 2))) :=
    Filter.Eventually.of_forall fun x ↦ by
      have hcont : Continuous (F x) := by
        dsimp [F]
        fun_prop
      exact hcont.aestronglyMeasurable
  have hF_int : IntervalIntegrable (F A) volume (-ℓ / 2) (ℓ / 2) := by
    have hcont : Continuous (F A) := by
      dsimp [F]
      fun_prop
    exact hcont.intervalIntegrable _ _
  have hF'_meas : AEStronglyMeasurable (F' A) (volume.restrict (Ι (-ℓ / 2) (ℓ / 2))) := by
    have hmeas : Measurable (F' A) := by
      dsimp [F']
      fun_prop
    exact hmeas.aestronglyMeasurable
  have h_bound : ∀ᵐ z ∂volume, z ∈ Ι (-ℓ / 2) (ℓ / 2) → ∀ x ∈ s, ‖F' x z‖ ≤ bound z := by
    refine ae_of_all _ fun z hz x hx ↦ ?_
    have hz2 : z ^ 2 ≤ ℓ ^ 2 / 4 := sq_le_sq_div_four_of_mem_uIcc (uIoc_subset_uIcc hz)
    have hx_pos : 0 < x := by linarith [hx.1]
    have hrad_ge : (A / 2) ^ 2 ≤ x ^ 2 + ℓ ^ 2 / 4 - z ^ 2 := by
      nlinarith [hx.1, hx_pos]
    have hrad_le : x ^ 2 + ℓ ^ 2 / 4 - z ^ 2 ≤ (A + 1) ^ 2 + ℓ ^ 2 / 4 := by
      have hsqz : 0 ≤ z ^ 2 := sq_nonneg z
      nlinarith [hx.2, hx_pos]
    have hS_ge : A / 2 ≤ Real.sqrt (x ^ 2 + ℓ ^ 2 / 4 - z ^ 2) := by
      rw [← Real.sqrt_sq (by linarith : 0 ≤ A / 2)]
      exact Real.sqrt_le_sqrt hrad_ge
    have hS_pos : 0 < Real.sqrt (x ^ 2 + ℓ ^ 2 / 4 - z ^ 2) := by linarith
    have hS_le : Real.sqrt (x ^ 2 + ℓ ^ 2 / 4 - z ^ 2) ≤ Real.sqrt ((A + 1) ^ 2 + ℓ ^ 2 / 4) :=
      Real.sqrt_le_sqrt hrad_le
    have hdiff_nonneg : 0 ≤ Real.sqrt (x ^ 2 + ℓ ^ 2 / 4 - z ^ 2) - x := by
      rw [sub_nonneg]
      calc x = Real.sqrt (x ^ 2) := (Real.sqrt_sq hx_pos.le).symm
        _ ≤ Real.sqrt (x ^ 2 + ℓ ^ 2 / 4 - z ^ 2) := Real.sqrt_le_sqrt (by linarith)
    have hdiff_sq_le : (Real.sqrt (x ^ 2 + ℓ ^ 2 / 4 - z ^ 2) - x) ^ 2 ≤
        (A + 1) ^ 2 + ℓ ^ 2 / 4 := by
      have h1 : Real.sqrt (x ^ 2 + ℓ ^ 2 / 4 - z ^ 2) - x ≤
          Real.sqrt ((A + 1) ^ 2 + ℓ ^ 2 / 4) := by linarith
      calc (Real.sqrt (x ^ 2 + ℓ ^ 2 / 4 - z ^ 2) - x) ^ 2
          ≤ Real.sqrt ((A + 1) ^ 2 + ℓ ^ 2 / 4) ^ 2 :=
            sq_le_sq' (by linarith) h1
        _ = (A + 1) ^ 2 + ℓ ^ 2 / 4 := Real.sq_sqrt (by positivity)
    rw [Real.norm_eq_abs, abs_div, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_nonneg (sq_nonneg _), abs_of_pos hS_pos]
    exact div_le_div₀ (by positivity) (by linarith) (by positivity) hS_ge
  have bound_integrable : IntervalIntegrable bound volume (-ℓ / 2) (ℓ / 2) :=
    intervalIntegrable_const
  have h_diff : ∀ᵐ z ∂volume, z ∈ Ι (-ℓ / 2) (ℓ / 2) →
      ∀ x ∈ s, HasDerivAt (fun t ↦ F t z) (F' x z) x := by
    refine ae_of_all _ fun z hz x hx ↦ ?_
    have hz2 : z ^ 2 ≤ ℓ ^ 2 / 4 := sq_le_sq_div_four_of_mem_uIcc (uIoc_subset_uIcc hz)
    have hx_pos : 0 < x := by linarith [hx.1]
    have hrad_pos : 0 < x ^ 2 + ℓ ^ 2 / 4 - z ^ 2 := by nlinarith
    have hS_ne : Real.sqrt (x ^ 2 + ℓ ^ 2 / 4 - z ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr hrad_pos).ne'
    have hinner : HasDerivAt (fun t : ℝ ↦ t ^ 2 + ℓ ^ 2 / 4 - z ^ 2) (2 * x) x := by
      have h1 := (hasDerivAt_pow 2 x).add_const (ℓ ^ 2 / 4)
      convert h1.sub_const (z ^ 2) using 1
      norm_num
    have hS : HasDerivAt (fun t : ℝ ↦ Real.sqrt (t ^ 2 + ℓ ^ 2 / 4 - z ^ 2))
        (x / Real.sqrt (x ^ 2 + ℓ ^ 2 / 4 - z ^ 2)) x := by
      convert hinner.sqrt hrad_pos.ne' using 1
      ring
    have hsub := hS.fun_sub (hasDerivAt_id' x)
    have hpow := hsub.pow 2
    refine hpow.congr_deriv ?_
    dsimp [F']
    set S := Real.sqrt (x ^ 2 + ℓ ^ 2 / 4 - z ^ 2)
    have hS_ne' : S ≠ 0 := hS_ne
    change ↑2 * (S - x) ^ (2 - 1) * (x / S - 1) = -2 * (S - x) ^ 2 / S
    norm_num
    field_simp [hS_ne']
    ring
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs hF_meas hF_int
    hF'_meas h_bound bound_integrable h_diff).2

/-- Derivative bound `deriv (flankJ ℓ) A ≤ -2 * spindleJ ℓ` for `0 ≤ ℓ < 2` and `0 < A ≤ bEdge ℓ`.
-/
theorem flankJ_deriv_le {ℓ A : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ2 : ℓ < 2) (hA0 : 0 < A)
    (hAb : A ≤ bEdge ℓ) : deriv (flankJ ℓ) A ≤ -2 * spindleJ ℓ := by
  rw [(flankJ_hasDerivAt ℓ hA0).deriv, spindleJ_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_mono_on (by linarith) ?_ ?_ ?_
  · refine ContinuousOn.intervalIntegrable_of_Icc (by linarith) ?_
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz ↦ ?_
    have hz2 : z ^ 2 ≤ ℓ ^ 2 / 4 := by nlinarith [hz.1, hz.2]
    exact (Real.sqrt_pos.mpr (by nlinarith)).ne'
  · have hcont : Continuous (fun z ↦ -2 * tZero ℓ z ^ 2) := by
      unfold tZero
      fun_prop
    exact hcont.intervalIntegrable _ _
  · intro z hz
    have hℓ2_sq : ℓ ^ 2 ≤ 4 := by nlinarith
    have hb2 : bEdge ℓ ^ 2 = 1 - ℓ ^ 2 / 4 := bEdge_sq hℓ2_sq
    have hz2 : z ^ 2 ≤ ℓ ^ 2 / 4 := by nlinarith [hz.1, hz.2]
    have hS_ge_A : A ≤ Real.sqrt (A ^ 2 + ℓ ^ 2 / 4 - z ^ 2) := by
      calc A = Real.sqrt (A ^ 2) := (Real.sqrt_sq hA0.le).symm
        _ ≤ Real.sqrt (A ^ 2 + ℓ ^ 2 / 4 - z ^ 2) := Real.sqrt_le_sqrt (by linarith)
    have hS_pos : 0 < Real.sqrt (A ^ 2 + ℓ ^ 2 / 4 - z ^ 2) := by linarith
    have hS_le_one : Real.sqrt (A ^ 2 + ℓ ^ 2 / 4 - z ^ 2) ≤ 1 := by
      rw [← Real.sqrt_one]
      apply Real.sqrt_le_sqrt
      have hA2 : A ^ 2 ≤ bEdge ℓ ^ 2 := sq_le_sq' (by linarith) hAb
      linarith [sq_nonneg z]
    have ht0_nonneg : 0 ≤ tZero ℓ z :=
      tZero_nonneg (abs_le.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩)
    have ht0_le : tZero ℓ z ≤ Real.sqrt (A ^ 2 + ℓ ^ 2 / 4 - z ^ 2) - A := by
      rw [tZero_def]
      have hsq_rad : Real.sqrt (A ^ 2 + ℓ ^ 2 / 4 - z ^ 2) ^ 2 = A ^ 2 + ℓ ^ 2 / 4 - z ^ 2 :=
        Real.sq_sqrt (by linarith [sq_nonneg A])
      have hsq_cmp : 1 - z ^ 2 ≤
          (Real.sqrt (A ^ 2 + ℓ ^ 2 / 4 - z ^ 2) + (bEdge ℓ - A)) ^ 2 := by
        nlinarith [hS_ge_A, hAb, hb2, hsq_rad]
      have hle := Real.sqrt_le_sqrt hsq_cmp
      rw [Real.sqrt_sq (by linarith [bEdge_nonneg ℓ])] at hle
      linarith
    have hsq_le : tZero ℓ z ^ 2 ≤ (Real.sqrt (A ^ 2 + ℓ ^ 2 / 4 - z ^ 2) - A) ^ 2 :=
      sq_le_sq' (by linarith) ht0_le
    have hdiv_ge : tZero ℓ z ^ 2 ≤
        (Real.sqrt (A ^ 2 + ℓ ^ 2 / 4 - z ^ 2) - A) ^ 2 /
          Real.sqrt (A ^ 2 + ℓ ^ 2 / 4 - z ^ 2) := by
      calc tZero ℓ z ^ 2 ≤ (Real.sqrt (A ^ 2 + ℓ ^ 2 / 4 - z ^ 2) - A) ^ 2 / 1 := by
            simpa using hsq_le
        _ ≤ (Real.sqrt (A ^ 2 + ℓ ^ 2 / 4 - z ^ 2) - A) ^ 2 /
              Real.sqrt (A ^ 2 + ℓ ^ 2 / 4 - z ^ 2) :=
            div_le_div_of_nonneg_left (sq_nonneg _) hS_pos hS_le_one
    rw [neg_mul, neg_div, mul_div_assoc]
    linarith

/-- Lower bound `2 * spindleJ ℓ * (bEdge ℓ - A) ≤ flankJ ℓ A - spindleJ ℓ` for `0 ≤ ℓ < 2` and
`0 < A ≤ bEdge ℓ`. -/
theorem flankJ_sub_spindleJ_ge {ℓ A : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ2 : ℓ < 2) (hA0 : 0 < A)
    (hAb : A ≤ bEdge ℓ) :
    2 * spindleJ ℓ * (bEdge ℓ - A) ≤ flankJ ℓ A - spindleJ ℓ := by
  have hcont : ContinuousOn (flankJ ℓ) (Icc A (bEdge ℓ)) := fun x hx ↦
    (flankJ_hasDerivAt ℓ (by linarith [hx.1])).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (flankJ ℓ) (interior (Icc A (bEdge ℓ))) := fun x hx ↦
    (flankJ_hasDerivAt ℓ (by linarith [(interior_subset hx).1])).differentiableAt
      |>.differentiableWithinAt
  have hderiv : ∀ x ∈ interior (Icc A (bEdge ℓ)), deriv (flankJ ℓ) x ≤ -2 * spindleJ ℓ := by
    rw [interior_Icc]
    intro x hx
    exact flankJ_deriv_le hℓ0 hℓ2 (by linarith [hx.1]) hx.2.le
  have hmv := (convex_Icc A (bEdge ℓ)).image_sub_le_mul_sub_of_deriv_le hcont hdiff hderiv
    A (left_mem_Icc.mpr hAb) (bEdge ℓ) (right_mem_Icc.mpr hAb) hAb
  rw [flankJ_bEdge (by nlinarith)] at hmv
  linarith

/-- Trigonometric identities for the flank wedge angle `φF = Real.arctan (k / h)` where
`h = √(1 - q)`, `k = √(q - ℓ^2 / 4)`, and `b = bEdge ℓ`. -/
private lemma flank_angle_trig {ℓ q : ℝ} (hℓ2 : ℓ ^ 2 < 4) (hq_lo : ℓ ^ 2 / 4 ≤ q)
    (hq_hi : q < 1) :
    let h := Real.sqrt (1 - q)
    let k := Real.sqrt (q - ℓ ^ 2 / 4)
    let b := bEdge ℓ
    let φF := Real.arctan (k / h)
    0 < h ∧ 0 ≤ k ∧ 0 < b ∧ h ^ 2 + k ^ 2 = b ^ 2 ∧
      0 ≤ φF ∧ φF < Real.pi / 2 ∧ Real.cos φF = h / b ∧ Real.sin φF = k / b := by
  intro h k b φF
  have hh_pos : 0 < h := Real.sqrt_pos.mpr (by linarith)
  have hk_nonneg : 0 ≤ k := Real.sqrt_nonneg _
  have hb_pos : 0 < b := bEdge_pos hℓ2
  have hsq : h ^ 2 + k ^ 2 = b ^ 2 := by
    dsimp [h, k]
    rw [Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith), bEdge_sq hℓ2.le]
    ring
  have hφ_nonneg : 0 ≤ φF := Real.arctan_nonneg.mpr (div_nonneg hk_nonneg hh_pos.le)
  have hφ_lt : φF < Real.pi / 2 := Real.arctan_lt_pi_div_two _
  have hdenom : Real.sqrt (1 + (k / h) ^ 2) = b / h := by
    have h1 : 1 + (k / h) ^ 2 = (b / h) ^ 2 := by
      field_simp [hh_pos.ne']
      linarith
    rw [h1, Real.sqrt_sq (by positivity)]
  have hcos : Real.cos φF = h / b := by
    rw [show φF = Real.arctan (k / h) from rfl, Real.cos_arctan, hdenom]
    field_simp [hh_pos.ne', hb_pos.ne']
  have hsin : Real.sin φF = k / b := by
    rw [show φF = Real.arctan (k / h) from rfl, Real.sin_arctan, hdenom]
    field_simp [hh_pos.ne', hb_pos.ne']
  exact ⟨hh_pos, hk_nonneg, hb_pos, hsq, hφ_nonneg, hφ_lt, hcos, hsin⟩

/-- Monotonicity and range of `A(φ) = √(1 - q) * cos φ + √(q - ℓ^2 / 4) * sin φ` on
`[0, arctan (k / h)]`. -/
theorem flankProfileA_mem_Icc {ℓ q φ : ℝ} (hℓ2 : ℓ ^ 2 < 4) (hq_lo : ℓ ^ 2 / 4 ≤ q)
    (hq_hi : q < 1) (hφ0 : 0 ≤ φ)
    (hφ1 : φ ≤ Real.arctan (Real.sqrt (q - ℓ ^ 2 / 4) / Real.sqrt (1 - q))) :
    let h := Real.sqrt (1 - q)
    let k := Real.sqrt (q - ℓ ^ 2 / 4)
    h ≤ h * Real.cos φ + k * Real.sin φ ∧ h * Real.cos φ + k * Real.sin φ ≤ bEdge ℓ ∧
      0 ≤ -h * Real.sin φ + k * Real.cos φ := by
  intro h k
  obtain ⟨hh_pos, _, hb_pos, _, hφF0, hφF_lt, hcos, hsin⟩ :=
    flank_angle_trig hℓ2 hq_lo hq_hi
  set φF := Real.arctan (k / h)
  have hA_eq : h * Real.cos φ + k * Real.sin φ = bEdge ℓ * Real.cos (φF - φ) := by
    rw [Real.cos_sub, hcos, hsin]
    dsimp only [h, k]
    field_simp [hb_pos.ne']
  have hd_eq : -h * Real.sin φ + k * Real.cos φ = bEdge ℓ * Real.sin (φF - φ) := by
    rw [Real.sin_sub, hsin, hcos]
    dsimp only [h, k]
    field_simp [hb_pos.ne']
    ring
  have hcos_ge : Real.cos φF ≤ Real.cos (φF - φ) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos]) (by linarith)
  have hlo : h ≤ h * Real.cos φ + k * Real.sin φ := by
    rw [hA_eq]
    calc h = bEdge ℓ * (h / bEdge ℓ) := by field_simp [hb_pos.ne']
      _ = bEdge ℓ * Real.cos φF := by rw [hcos]
      _ ≤ bEdge ℓ * Real.cos (φF - φ) := mul_le_mul_of_nonneg_left hcos_ge hb_pos.le
  have hhi : h * Real.cos φ + k * Real.sin φ ≤ bEdge ℓ := by
    rw [hA_eq]
    calc bEdge ℓ * Real.cos (φF - φ) ≤ bEdge ℓ * 1 :=
        mul_le_mul_of_nonneg_left (Real.cos_le_one _) hb_pos.le
      _ = bEdge ℓ := mul_one _
  have hderiv_nonneg : 0 ≤ -h * Real.sin φ + k * Real.cos φ := by
    rw [hd_eq]
    refine mul_nonneg hb_pos.le (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) ?_)
    linarith [Real.pi_pos]
  exact ⟨hlo, hhi, hderiv_nonneg⟩

/-- Exact integral of `bEdge ℓ - (h * cos φ + k * sin φ)` over `0..φF`. -/
theorem flankProfileA_integral {ℓ q : ℝ} (hℓ2 : ℓ ^ 2 < 4) (hq_lo : ℓ ^ 2 / 4 ≤ q)
    (hq_hi : q < 1) :
    let h := Real.sqrt (1 - q)
    let k := Real.sqrt (q - ℓ ^ 2 / 4)
    let b := bEdge ℓ
    let φF := Real.arctan (k / h)
    ∫ φ in (0 : ℝ)..φF, (b - (h * Real.cos φ + k * Real.sin φ)) = b * φF - k := by
  intro h k b φF
  obtain ⟨_, _, hb_pos, _, hφF0, _, hcos, hsin⟩ := flank_angle_trig hℓ2 hq_lo hq_hi
  let G : ℝ → ℝ := fun φ ↦ b * φ - h * Real.sin φ + k * Real.cos φ
  have hderiv : ∀ φ ∈ uIcc (0 : ℝ) φF,
      HasDerivAt G (b - (h * Real.cos φ + k * Real.sin φ)) φ := by
    intro φ _
    have h1 := (hasDerivAt_id' φ).const_mul b
    have h2 := (Real.hasDerivAt_sin φ).const_mul h
    have h3 := (Real.hasDerivAt_cos φ).const_mul k
    convert (h1.fun_sub h2).fun_add h3 using 1
    ring
  have hint : IntervalIntegrable (fun φ ↦ b - (h * Real.cos φ + k * Real.sin φ)) volume 0 φF :=
    (by fun_prop : Continuous fun φ ↦ b - (h * Real.cos φ + k * Real.sin φ)).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [G, Real.sin_zero, Real.cos_zero, mul_zero, mul_one, sub_zero, zero_add]
  dsimp only [φF, h, k, b]
  rw [hsin, hcos]
  field_simp [hb_pos.ne']
  ring

/-- Lower bound for the additional flank volume over the normal-cone wedge `0 ≤ φ ≤ φF`. -/
theorem flankJ_integral_ge {ℓ q : ℝ} (hℓ0 : 0 ≤ ℓ) (hℓ2 : ℓ < 2) (hq_lo : ℓ ^ 2 / 4 ≤ q)
    (hq_hi : q < 1) :
    let h := Real.sqrt (1 - q)
    let k := Real.sqrt (q - ℓ ^ 2 / 4)
    let b := bEdge ℓ
    let φF := Real.arctan (k / h)
    spindleJ ℓ * (b * φF - k) ≤
      (1 / 2) * ∫ φ in (0 : ℝ)..φF,
        (flankJ ℓ (h * Real.cos φ + k * Real.sin φ) - spindleJ ℓ) := by
  intro h k b φF
  have hℓ2_lt : ℓ ^ 2 < 4 := by nlinarith
  obtain ⟨hh_pos, _, _, _, hφF0, _, _, _⟩ := flank_angle_trig hℓ2_lt hq_lo hq_hi
  let A : ℝ → ℝ := fun φ ↦ h * Real.cos φ + k * Real.sin φ
  have h_ptwise : ∀ φ ∈ Icc (0 : ℝ) φF,
      2 * spindleJ ℓ * (b - A φ) ≤ flankJ ℓ (A φ) - spindleJ ℓ := by
    intro φ hφ
    obtain ⟨hA_ge, hA_le, _⟩ := flankProfileA_mem_Icc hℓ2_lt hq_lo hq_hi hφ.1 hφ.2
    exact flankJ_sub_spindleJ_ge hℓ0 hℓ2 (by linarith) hA_le
  have hint_lhs : IntervalIntegrable (fun φ ↦ 2 * spindleJ ℓ * (b - A φ)) volume 0 φF :=
    (by fun_prop : Continuous fun φ ↦ 2 * spindleJ ℓ * (b - A φ)).intervalIntegrable _ _
  have hint_rhs : IntervalIntegrable (fun φ ↦ flankJ ℓ (A φ) - spindleJ ℓ) volume 0 φF := by
    refine ContinuousOn.intervalIntegrable_of_Icc hφF0 ?_
    intro φ hφ
    obtain ⟨hA_ge, _, _⟩ := flankProfileA_mem_Icc hℓ2_lt hq_lo hq_hi hφ.1 hφ.2
    have hf_cont : ContinuousAt (flankJ ℓ) (A φ) :=
      (flankJ_hasDerivAt ℓ (by linarith)).continuousAt
    have hA_cont : ContinuousAt A φ := by fun_prop
    exact ((hf_cont.comp hA_cont).sub continuousAt_const).continuousWithinAt
  have hint_mono := intervalIntegral.integral_mono_on hφF0 hint_lhs hint_rhs h_ptwise
  have hlhs_eval : ∫ φ in (0 : ℝ)..φF, 2 * spindleJ ℓ * (b - A φ) =
      2 * spindleJ ℓ * (b * φF - k) := by
    rw [intervalIntegral.integral_const_mul, flankProfileA_integral hℓ2_lt hq_lo hq_hi]
  rw [hlhs_eval] at hint_mono
  linarith

/-! ### 3. Edge-Flank Simplification and Final Lower Bound -/

/-- The simplified flank lower-bound function
$E(\delta, \tau) = J(\sqrt{1-\delta})\bigl(b \arcsin(k/b) - k\bigr)$ with
$b = \sqrt{3/4 + \delta/4}$ and $k = \sqrt{1/12 - \tau/9 + \delta/4}$. -/
noncomputable def flankLower (δ τ : ℝ) : ℝ :=
  spindleJ (Real.sqrt (1 - δ)) *
    (Real.sqrt (3 / 4 + δ / 4) *
      Real.arcsin (Real.sqrt (1 / 12 - τ / 9 + δ / 4) / Real.sqrt (3 / 4 + δ / 4)) -
      Real.sqrt (1 / 12 - τ / 9 + δ / 4))

/-- Definitional formula for `flankLower`. -/
theorem flankLower_def (δ τ : ℝ) :
    flankLower δ τ =
      spindleJ (Real.sqrt (1 - δ)) *
        (Real.sqrt (3 / 4 + δ / 4) *
          Real.arcsin (Real.sqrt (1 / 12 - τ / 9 + δ / 4) / Real.sqrt (3 / 4 + δ / 4)) -
          Real.sqrt (1 / 12 - τ / 9 + δ / 4)) := by
  rfl

/-- Evaluation of `flankLower 0 0` in terms of `spindleJ 1`, `√3`, and `arcsin (1 / 3)`. -/
theorem flankLower_zero_zero :
    flankLower 0 0 =
      spindleJ 1 * (Real.sqrt 3 / 2 * Real.arcsin (1 / 3) - Real.sqrt 3 / 6) := by
  rw [flankLower_def]
  have h1 : Real.sqrt (1 - (0 : ℝ)) = 1 := by norm_num
  have hb : Real.sqrt (3 / 4 + (0 : ℝ) / 4) = Real.sqrt 3 / 2 := by
    rw [show (3 / 4 + (0 : ℝ) / 4) = 3 / 4 by norm_num, Real.sqrt_div (by norm_num),
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hk : Real.sqrt (1 / 12 - (0 : ℝ) / 9 + (0 : ℝ) / 4) = Real.sqrt 3 / 6 := by
    rw [show (1 / 12 - (0 : ℝ) / 9 + (0 : ℝ) / 4) = 3 / 36 by norm_num,
      Real.sqrt_div (by norm_num), show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hdiv : (Real.sqrt 3 / 6) / (Real.sqrt 3 / 2) = 1 / 3 := by
    have hsq3 : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hsq3]
    norm_num
  rw [h1, hb, hk, hdiv]

/-- Monotonicity of `k ↦ b * Real.arcsin (k / b) - k` on `[0, b]` for `0 < b`. -/
private lemma mul_arcsin_div_sub_monoOn {b : ℝ} (hb : 0 < b) :
    MonotoneOn (fun k : ℝ ↦ b * Real.arcsin (k / b) - k) (Icc 0 b) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 b)
    (f' := fun k ↦ 1 / Real.sqrt (1 - (k / b) ^ 2) - 1) ?_ ?_ ?_
  · fun_prop
  · rw [interior_Icc]
    intro k hk
    have hm1 : k / b ≠ -1 := by
      have : 0 < k / b := div_pos hk.1 hb
      linarith
    have h1 : k / b ≠ 1 := by
      have : k / b < 1 := (div_lt_one hb).mpr hk.2
      linarith
    have hasin : HasDerivAt (fun x : ℝ ↦ Real.arcsin (x / b))
        (1 / Real.sqrt (1 - (k / b) ^ 2) * (1 / b)) k :=
      hasDerivAt_arcsin_comp ((hasDerivAt_id' k).div_const b) hm1 h1
    have hfull := (hasin.const_mul b).fun_sub (hasDerivAt_id' k)
    refine hfull.hasDerivWithinAt.congr_deriv ?_
    field_simp [hb.ne']
  · rw [interior_Icc]
    intro k hk
    have hk_lt : (k / b) ^ 2 < 1 := by
      rw [sq_lt_one_iff_abs_lt_one, abs_of_pos (div_pos hk.1 hb)]
      exact (div_lt_one hb).mpr hk.2
    have hsq_pos : 0 < Real.sqrt (1 - (k / b) ^ 2) := Real.sqrt_pos.mpr (by linarith)
    have hsq_le : Real.sqrt (1 - (k / b) ^ 2) ≤ 1 := by
      calc Real.sqrt (1 - (k / b) ^ 2) ≤ Real.sqrt 1 :=
            Real.sqrt_le_sqrt (by linarith [sq_nonneg (k / b)])
        _ = 1 := Real.sqrt_one
    have h1_le : 1 ≤ 1 / Real.sqrt (1 - (k / b) ^ 2) := (one_le_div hsq_pos).mpr hsq_le
    linarith

private lemma spindleJ_sqrt_one_sub_gt {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : δ ≤ 6 / 100) :
    (0.008 : ℝ) < spindleJ (Real.sqrt (1 - δ)) := by
  have hle := (spindleJ_one_sub_le hδ0 (by linarith)).2
  have hj0 : Real.pi / (12 * Real.sqrt 3) - 1 / 8 < (0.0262 : ℝ) := spindleJ_sqrt_deriv_one_lt
  have hj0_nonneg : 0 ≤ Real.pi / (12 * Real.sqrt 3) - 1 / 8 := by
    have h1 := spindleJ_sqrt_deriv_nonneg (by norm_num : (0 : ℝ) ≤ 1) (by norm_num)
    rwa [spindleJ_sqrt_deriv_at_one] at h1
  have hmul : (Real.pi / (12 * Real.sqrt 3) - 1 / 8) * δ ≤ (0.0262 : ℝ) * (6 / 100) :=
    mul_le_mul hj0.le hδ hδ0 (by norm_num)
  linarith [spindleJ_one_gt]

private lemma flank_phi_lt {δ τ : ℝ} (hδ0 : 0 ≤ δ) (hδτ : δ ≤ τ) (hτ : τ ≤ 6 / 100) :
    Real.arcsin (Real.sqrt (1 / 12 - τ / 9 + δ / 4) / Real.sqrt (3 / 4 + δ / 4)) <
      (36 / 100 : ℝ) := by
  have hnum_pos : 0 < 1 / 12 - τ / 9 + δ / 4 := by linarith
  have hden_pos : 0 < 3 / 4 + δ / 4 := by linarith
  have hnum_le : 1 / 12 - τ / 9 + δ / 4 ≤ 11 / 120 := by linarith
  have hden_ge : 3 / 4 ≤ 3 / 4 + δ / 4 := by linarith
  have hratio_le : (1 / 12 - τ / 9 + δ / 4) / (3 / 4 + δ / 4) ≤ 11 / 90 := by
    calc (1 / 12 - τ / 9 + δ / 4) / (3 / 4 + δ / 4)
        ≤ (11 / 120) / (3 / 4 + δ / 4) := div_le_div_of_nonneg_right hnum_le hden_pos.le
      _ ≤ (11 / 120) / (3 / 4) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_ge
      _ = 11 / 90 := by norm_num
  have hsin_gt : (36 / 100 : ℝ) - (36 / 100 : ℝ) ^ 3 / 6 < Real.sin (36 / 100) :=
    Real.sin_gt_sub_cube (by norm_num)
  have hsq_lt : (11 / 90 : ℝ) < ((36 / 100 : ℝ) - (36 / 100 : ℝ) ^ 3 / 6) ^ 2 := by norm_num
  have harg_lt : Real.sqrt (1 / 12 - τ / 9 + δ / 4) / Real.sqrt (3 / 4 + δ / 4) <
      Real.sin (36 / 100) := by
    rw [← Real.sqrt_div hnum_pos.le]
    have hsqrt_lt : Real.sqrt ((1 / 12 - τ / 9 + δ / 4) / (3 / 4 + δ / 4)) <
        (36 / 100 : ℝ) - (36 / 100 : ℝ) ^ 3 / 6 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith
    exact hsqrt_lt.trans hsin_gt
  rw [Real.arcsin_lt_iff_lt_sin' ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩]
  exact harg_lt

private lemma tan_half_le_zero_five_one {φ : ℝ} (hφ0 : 0 ≤ φ) (hφ1 : φ ≤ 36 / 100) :
    Real.tan (φ / 2) ≤ (51 / 100 : ℝ) * φ := by
  rw [Real.tan_eq_sin_div_cos]
  have hsin : Real.sin (φ / 2) ≤ φ / 2 := Real.sin_le (by linarith)
  have hcos_ge : (9838 / 10000 : ℝ) ≤ Real.cos (φ / 2) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := φ / 2)
    have hsq : (φ / 2) ^ 2 ≤ (18 / 100 : ℝ) ^ 2 := sq_le_sq' (by linarith) (by linarith)
    linarith
  have hdiv : Real.sin (φ / 2) / Real.cos (φ / 2) ≤ (φ / 2) / (9838 / 10000) :=
    div_le_div₀ (by linarith) hsin (by norm_num) hcos_ge
  linarith

private lemma tan_half_eq_one_sub_cos_div_sin {φ : ℝ} (hφ0 : 0 < φ) (hφ1 : φ < Real.pi / 2) :
    Real.tan (φ / 2) = (1 - Real.cos φ) / Real.sin φ := by
  have hsin_half_pos : 0 < Real.sin (φ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
  have hcos_half_pos : 0 < Real.cos (φ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  have hsin_eq : Real.sin φ = 2 * Real.sin (φ / 2) * Real.cos (φ / 2) := by
    simpa [mul_div_cancel₀ _ h2] using Real.sin_two_mul (φ / 2)
  have hcos_eq : 1 - Real.cos φ = 2 * Real.sin (φ / 2) ^ 2 := by
    have hc : Real.cos φ = 2 * Real.cos (φ / 2) ^ 2 - 1 := by
      simpa [mul_div_cancel₀ _ h2] using Real.cos_two_mul (φ / 2)
    have hpyth := Real.sin_sq_add_cos_sq (φ / 2)
    linarith
  rw [Real.tan_eq_sin_div_cos, hsin_eq, hcos_eq]
  field_simp [hsin_half_pos.ne', hcos_half_pos.ne']

/-- Derivative of `δ ↦ flankLower δ τ` at `δ ∈ (0, τ)` for `0 ≤ τ ≤ 6 / 100`. -/
private lemma flankLower_hasDerivAt_delta {τ δ : ℝ} (hτ : τ ≤ 6 / 100) (hδ0 : 0 < δ)
    (hδτ : δ < τ) :
    let q := 1 - δ
    let b := Real.sqrt (3 / 4 + δ / 4)
    let k := Real.sqrt (1 / 12 - τ / 9 + δ / 4)
    let φ := Real.arcsin (k / b)
    let Jq := (Real.arcsin (Real.sqrt q / 2) - Real.sqrt q * Real.sqrt (1 - q / 4) / 2) /
      (4 * Real.sqrt (1 - q / 4))
    HasDerivAt (fun d ↦ flankLower d τ)
      (-Jq * b * (φ - Real.sin φ) +
        spindleJ (Real.sqrt q) / (8 * b) * (φ - Real.tan (φ / 2))) δ := by
  intro q b k φ Jq
  have hq0 : 0 < q := by linarith
  have hq4 : q < 4 := by linarith
  have h_b2 : 0 < 3 / 4 + δ / 4 := by linarith
  have h_k2 : 0 < 1 / 12 - τ / 9 + δ / 4 := by linarith
  have h_h2 : 0 < 2 / 3 + τ / 9 := by linarith
  have hb_pos : 0 < b := Real.sqrt_pos.mpr h_b2
  have hk_pos : 0 < k := Real.sqrt_pos.mpr h_k2
  let h := Real.sqrt (2 / 3 + τ / 9)
  have hh_pos : 0 < h := Real.sqrt_pos.mpr h_h2
  have hb2_eq : b ^ 2 = 3 / 4 + δ / 4 := Real.sq_sqrt h_b2.le
  have hk2_eq : k ^ 2 = 1 / 12 - τ / 9 + δ / 4 := Real.sq_sqrt h_k2.le
  have hh2_eq : h ^ 2 = 2 / 3 + τ / 9 := Real.sq_sqrt h_h2.le
  have hbhk : b ^ 2 - k ^ 2 = h ^ 2 := by linarith
  have hk_lt_b : k < b := by
    have : k ^ 2 < b ^ 2 := by linarith [hh_pos]
    nlinarith
  have hJ_deriv : HasDerivAt (fun d ↦ spindleJ (Real.sqrt (1 - d))) (-Jq) δ := by
    have hq_d := spindleJ_sqrt_hasDerivAt hq0 hq4
    have hlin : HasDerivAt (fun d : ℝ ↦ 1 - d) (-1) δ := by
      convert (hasDerivAt_const δ (1 : ℝ)).fun_sub (hasDerivAt_id' δ) using 1
      norm_num
    have hcomp : HasDerivAt (fun d ↦ spindleJ (Real.sqrt (1 - d))) (Jq * (-1)) δ := by
      simpa [Function.comp_def] using hq_d.comp δ hlin
    exact hcomp.congr_deriv (by ring)
  have hb_deriv : HasDerivAt (fun d : ℝ ↦ Real.sqrt (3 / 4 + d / 4)) (1 / (8 * b)) δ := by
    have hlin : HasDerivAt (fun d : ℝ ↦ 3 / 4 + d / 4) (1 / 4) δ := by
      convert (hasDerivAt_const δ (3 / 4 : ℝ)).fun_add ((hasDerivAt_id' δ).div_const 4) using 1
      norm_num
    convert hlin.sqrt h_b2.ne' using 1
    dsimp [b]
    ring
  have hk_deriv :
      HasDerivAt (fun d : ℝ ↦ Real.sqrt (1 / 12 - τ / 9 + d / 4)) (1 / (8 * k)) δ := by
    have hlin : HasDerivAt (fun d : ℝ ↦ 1 / 12 - τ / 9 + d / 4) (1 / 4) δ := by
      convert (hasDerivAt_const δ (1 / 12 - τ / 9 : ℝ)).fun_add
        ((hasDerivAt_id' δ).div_const 4) using 1
      norm_num
    convert hlin.sqrt h_k2.ne' using 1
    dsimp [k]
    ring
  have hkb_deriv : HasDerivAt (fun d : ℝ ↦ Real.sqrt (1 / 12 - τ / 9 + d / 4) /
      Real.sqrt (3 / 4 + d / 4)) ((1 / (8 * k) * b - k * (1 / (8 * b))) / b ^ 2) δ :=
    hk_deriv.fun_div hb_deriv hb_pos.ne'
  have hsqrt_kb : Real.sqrt (1 - (k / b) ^ 2) = h / b := by
    have h1 : 1 - (k / b) ^ 2 = (h / b) ^ 2 := by
      field_simp [hb_pos.ne']
      linarith
    rw [h1, Real.sqrt_sq (by positivity)]
  have hφ_deriv : HasDerivAt (fun d : ℝ ↦ Real.arcsin
      (Real.sqrt (1 / 12 - τ / 9 + d / 4) / Real.sqrt (3 / 4 + d / 4)))
      (1 / (h / b) * ((1 / (8 * k) * b - k * (1 / (8 * b))) / b ^ 2)) δ := by
    have hm1 : k / b ≠ -1 := by
      have : 0 < k / b := div_pos hk_pos hb_pos
      linarith
    have h1 : k / b ≠ 1 := by
      have : k / b < 1 := (div_lt_one hb_pos).mpr hk_lt_b
      linarith
    convert hasDerivAt_arcsin_comp hkb_deriv hm1 h1 using 2
    rw [hsqrt_kb]
  have hG_deriv : HasDerivAt (fun d : ℝ ↦ Real.sqrt (3 / 4 + d / 4) *
      Real.arcsin (Real.sqrt (1 / 12 - τ / 9 + d / 4) / Real.sqrt (3 / 4 + d / 4)) -
      Real.sqrt (1 / 12 - τ / 9 + d / 4))
      ((1 / (8 * b)) * φ + b * (1 / (h / b) * ((1 / (8 * k) * b - k * (1 / (8 * b))) / b ^ 2)) -
        1 / (8 * k)) δ :=
    (hb_deriv.fun_mul hφ_deriv).fun_sub hk_deriv
  have hφ_pos : 0 < φ := Real.arcsin_pos.mpr (div_pos hk_pos hb_pos)
  have hφ_lt_pi2 : φ < Real.pi / 2 :=
    Real.arcsin_lt_pi_div_two.mpr ((div_lt_one hb_pos).mpr hk_lt_b)
  have hsin_φ : Real.sin φ = k / b :=
    Real.sin_arcsin (by linarith [div_pos hk_pos hb_pos]) ((div_lt_one hb_pos).mpr hk_lt_b).le
  have hcos_φ : Real.cos φ = h / b := by
    rw [show φ = Real.arcsin (k / b) from rfl, Real.cos_arcsin, hsqrt_kb]
  have htan_φ : Real.tan (φ / 2) = (b - h) / k := by
    rw [tan_half_eq_one_sub_cos_div_sin hφ_pos hφ_lt_pi2, hcos_φ, hsin_φ]
    field_simp [hb_pos.ne', hk_pos.ne']
  have hG_simpl :
      (1 / (8 * b)) * φ + b * (1 / (h / b) * ((1 / (8 * k) * b - k * (1 / (8 * b))) / b ^ 2)) -
        1 / (8 * k) = (φ - Real.tan (φ / 2)) / (8 * b) := by
    rw [htan_φ]
    field_simp [hb_pos.ne', hk_pos.ne', hh_pos.ne']
    nlinarith [hbhk]
  have hG_deriv' := hG_deriv.congr_deriv hG_simpl
  have h_prod := hJ_deriv.fun_mul hG_deriv'
  refine (h_prod.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
  have hG_eq : b * φ - k = b * (φ - Real.sin φ) := by
    rw [hsin_φ]
    field_simp [hb_pos.ne']
  dsimp only [q, b, k, φ] at hG_eq ⊢
  rw [hG_eq]
  ring

/-- Monotonicity of `δ ↦ flankLower δ τ` on `[0, τ]` for `τ ≤ 6 / 100`. -/
theorem flankLower_monoOn_delta {τ : ℝ} (hτ : τ ≤ 6 / 100) :
    MonotoneOn (fun δ ↦ flankLower δ τ) (Icc 0 τ) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 τ)
    (f' := fun δ ↦
      -((Real.arcsin (Real.sqrt (1 - δ) / 2) -
          Real.sqrt (1 - δ) * Real.sqrt (1 - (1 - δ) / 4) / 2) /
        (4 * Real.sqrt (1 - (1 - δ) / 4))) *
        Real.sqrt (3 / 4 + δ / 4) *
        (Real.arcsin (Real.sqrt (1 / 12 - τ / 9 + δ / 4) / Real.sqrt (3 / 4 + δ / 4)) -
          Real.sin (Real.arcsin (Real.sqrt (1 / 12 - τ / 9 + δ / 4) / Real.sqrt (3 / 4 + δ / 4)))) +
      spindleJ (Real.sqrt (1 - δ)) / (8 * Real.sqrt (3 / 4 + δ / 4)) *
        (Real.arcsin (Real.sqrt (1 / 12 - τ / 9 + δ / 4) / Real.sqrt (3 / 4 + δ / 4)) -
          Real.tan (Real.arcsin (Real.sqrt (1 / 12 - τ / 9 + δ / 4) /
            Real.sqrt (3 / 4 + δ / 4)) / 2))) ?_ ?_ ?_
  · have hJ_cont : ContinuousOn (fun δ : ℝ ↦ spindleJ (Real.sqrt (1 - δ))) (Icc 0 τ) := by
      intro δ hδ
      have hq0 : 0 < 1 - δ := by linarith [hδ.2]
      have hq4 : 1 - δ < 4 := by linarith [hδ.1]
      have hlin : HasDerivAt (fun d : ℝ ↦ 1 - d) (-1) δ := by
        convert (hasDerivAt_const δ (1 : ℝ)).fun_sub (hasDerivAt_id' δ) using 1
        norm_num
      have hcomp := (spindleJ_sqrt_hasDerivAt hq0 hq4).comp δ hlin
      exact hcomp.continuousAt.continuousWithinAt
    have hR_cont : ContinuousOn (fun δ : ℝ ↦ Real.sqrt (3 / 4 + δ / 4) *
        Real.arcsin (Real.sqrt (1 / 12 - τ / 9 + δ / 4) / Real.sqrt (3 / 4 + δ / 4)) -
        Real.sqrt (1 / 12 - τ / 9 + δ / 4)) (Icc 0 τ) := by
      refine ContinuousOn.sub (ContinuousOn.mul (by fun_prop) ?_) (by fun_prop)
      refine ContinuousOn.arcsin (ContinuousOn.div (by fun_prop) (by fun_prop) fun δ hδ ↦ ?_)
      exact (Real.sqrt_pos.mpr (by linarith [hδ.1])).ne'
    exact hJ_cont.mul hR_cont
  · rw [interior_Icc]
    intro δ hδ
    exact (flankLower_hasDerivAt_delta hτ hδ.1 hδ.2).hasDerivWithinAt
  · rw [interior_Icc]
    intro δ hδ
    set q := 1 - δ
    set b := Real.sqrt (3 / 4 + δ / 4)
    set k := Real.sqrt (1 / 12 - τ / 9 + δ / 4)
    set φ := Real.arcsin (k / b)
    set Jq := (Real.arcsin (Real.sqrt q / 2) - Real.sqrt q * Real.sqrt (1 - q / 4) / 2) /
      (4 * Real.sqrt (1 - q / 4))
    have hδ_le : δ ≤ 6 / 100 := by linarith [hδ.2]
    have hb_pos : 0 < b := Real.sqrt_pos.mpr (by linarith [hδ.1])
    have hk_pos : 0 < k := Real.sqrt_pos.mpr (by linarith [hδ.1])
    have hb_le : b ≤ 7 / 8 := by
      dsimp [b]
      rw [Real.sqrt_le_iff]
      refine ⟨by norm_num, ?_⟩
      linarith
    have hφ_pos : 0 < φ := Real.arcsin_pos.mpr (div_pos hk_pos hb_pos)
    have hφ_lt : φ < 36 / 100 := flank_phi_lt hδ.1.le hδ.2.le hτ
    have hJ_gt : (0.008 : ℝ) < spindleJ (Real.sqrt q) :=
      spindleJ_sqrt_one_sub_gt hδ.1.le hδ_le
    have hJq_nonneg : 0 ≤ Jq := by
      have hsq_lt : Real.sqrt q < 2 := by
        calc Real.sqrt q ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith [hδ.1])
          _ = 1 := Real.sqrt_one
          _ < 2 := by norm_num
      have hb_q : Real.sqrt (1 - q / 4) = bEdge (Real.sqrt q) := by
        rw [bEdge_def, Real.sq_sqrt (by linarith [hδ.2])]
      simpa only [Jq, ← hb_q] using spindleJ_sqrt_deriv_nonneg (Real.sqrt_nonneg q) hsq_lt
    have hJq_lt : Jq < (0.0262 : ℝ) := by
      have hmono := spindleJ_sqrt_deriv_q_monoOn
        (a := q) ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
        (b := 1) ⟨by norm_num, le_rfl⟩ (by linarith [hδ.1])
      exact (hmono.trans_eq spindleJ_sqrt_deriv_q_at_one).trans_lt spindleJ_sqrt_deriv_one_lt
    have hsin_diff : φ - Real.sin φ ≤ φ ^ 3 / 6 := by
      linarith [Real.sin_ge_sub_cube hφ_pos.le]
    have htan_diff : (49 / 100 : ℝ) * φ ≤ φ - Real.tan (φ / 2) := by
      linarith [tan_half_le_zero_five_one hφ_pos.le hφ_lt.le]
    have hterm1 :
        Jq * b * (φ - Real.sin φ) ≤ (0.0262 : ℝ) * (7 / 8) * (φ * (36 / 100) ^ 2 / 6) := by
      have h1 : Jq * b ≤ (0.0262 : ℝ) * (7 / 8) :=
        mul_le_mul hJq_lt.le hb_le hb_pos.le (by norm_num)
      have h2 : φ - Real.sin φ ≤ φ * (36 / 100) ^ 2 / 6 := by
        have hsq : φ ^ 2 ≤ (36 / 100 : ℝ) ^ 2 := sq_le_sq' (by linarith) hφ_lt.le
        have hmul := mul_le_mul_of_nonneg_left hsq hφ_pos.le
        linarith
      have h3 : 0 ≤ φ - Real.sin φ := sub_nonneg.mpr (Real.sin_le hφ_pos.le)
      calc Jq * b * (φ - Real.sin φ)
          ≤ (0.0262 : ℝ) * (7 / 8) * (φ - Real.sin φ) := mul_le_mul_of_nonneg_right h1 h3
        _ ≤ (0.0262 : ℝ) * (7 / 8) * (φ * (36 / 100) ^ 2 / 6) :=
            mul_le_mul_of_nonneg_left h2 (by norm_num)
    have hterm2 : (0.008 : ℝ) / (8 * (7 / 8)) * ((49 / 100 : ℝ) * φ) ≤
        spindleJ (Real.sqrt q) / (8 * b) * (φ - Real.tan (φ / 2)) := by
      have h1 : (0.008 : ℝ) / (8 * (7 / 8)) ≤ spindleJ (Real.sqrt q) / (8 * b) :=
        div_le_div₀ (by positivity) hJ_gt.le (by positivity) (by linarith)
      exact mul_le_mul h1 htan_diff (by positivity) (by positivity)
    have hnum_cmp : (0.0262 : ℝ) * (7 / 8) * (φ * (36 / 100) ^ 2 / 6) ≤
        (0.008 : ℝ) / (8 * (7 / 8)) * ((49 / 100 : ℝ) * φ) := by
      nlinarith
    linarith

/-- Derivative of `t ↦ flankLower 0 t` at `t ∈ (0, 6 / 100)`. -/
private lemma flankLower_zero_hasDerivAt {t : ℝ} (ht0 : 0 < t) (ht : t < 6 / 100) :
    let b₀ := Real.sqrt 3 / 2
    let k := Real.sqrt (1 / 12 - t / 9)
    let h := Real.sqrt (2 / 3 + t / 9)
    HasDerivAt (fun s ↦ flankLower 0 s) (-spindleJ 1 * k / (18 * h * (b₀ + h))) t := by
  intro b₀ k h
  have hk2_pos : 0 < 1 / 12 - t / 9 := by linarith
  have hh2_pos : 0 < 2 / 3 + t / 9 := by linarith
  have hk_pos : 0 < k := Real.sqrt_pos.mpr hk2_pos
  have hh_pos : 0 < h := Real.sqrt_pos.mpr hh2_pos
  have hb₀_pos : 0 < b₀ := by positivity
  have hb₀2 : b₀ ^ 2 = 3 / 4 := by
    dsimp [b₀]
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hk2_eq : k ^ 2 = 1 / 12 - t / 9 := Real.sq_sqrt hk2_pos.le
  have hh2_eq : h ^ 2 = 2 / 3 + t / 9 := Real.sq_sqrt hh2_pos.le
  have hbhk : b₀ ^ 2 - k ^ 2 = h ^ 2 := by linarith
  have hk_lt_b₀ : k < b₀ := by
    have : k ^ 2 < b₀ ^ 2 := by linarith [hh_pos]
    nlinarith
  have hk_deriv : HasDerivAt (fun s : ℝ ↦ Real.sqrt (1 / 12 - s / 9)) (-(1 / 9) / (2 * k)) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ 1 / 12 - s / 9) (-(1 / 9)) t := by
      convert (hasDerivAt_const t (1 / 12 : ℝ)).fun_sub ((hasDerivAt_id' t).div_const 9) using 1
      norm_num
    exact hlin.sqrt hk2_pos.ne'
  have hsqrt_kb : Real.sqrt (1 - (k / b₀) ^ 2) = h / b₀ := by
    have h1 : 1 - (k / b₀) ^ 2 = (h / b₀) ^ 2 := by
      field_simp [hb₀_pos.ne']
      linarith
    rw [h1, Real.sqrt_sq (by positivity)]
  have hasin_deriv : HasDerivAt (fun s : ℝ ↦ Real.arcsin (Real.sqrt (1 / 12 - s / 9) / b₀))
      (1 / (h / b₀) * (-(1 / 9) / (2 * k) / b₀)) t := by
    have hm1 : k / b₀ ≠ -1 := by
      have : 0 < k / b₀ := div_pos hk_pos hb₀_pos
      linarith
    have h1 : k / b₀ ≠ 1 := by
      have : k / b₀ < 1 := (div_lt_one hb₀_pos).mpr hk_lt_b₀
      linarith
    convert hasDerivAt_arcsin_comp (hk_deriv.div_const b₀) hm1 h1 using 2
    rw [hsqrt_kb]
  have hinner_deriv := ((hasin_deriv.const_mul b₀).fun_sub hk_deriv).const_mul (spindleJ 1)
  have hev : (fun s ↦ spindleJ 1 * (b₀ * Real.arcsin (Real.sqrt (1 / 12 - s / 9) / b₀) -
      Real.sqrt (1 / 12 - s / 9))) = fun s ↦ flankLower 0 s := by
    funext s
    have hb : Real.sqrt (3 / 4 : ℝ) = b₀ := by
      rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    simp only [flankLower, sub_zero, zero_div, add_zero, Real.sqrt_one, hb]
  rw [hev] at hinner_deriv
  refine hinner_deriv.congr_deriv ?_
  have hbh_ne : b₀ + h ≠ 0 := by positivity
  have hdiff_bh : (b₀ - h) * (b₀ + h) = k ^ 2 := by linarith [hbhk]
  field_simp [hb₀_pos.ne', hk_pos.ne', hh_pos.ne', hbh_ne]
  rw [show spindleJ 1 * (-b₀ - -h) * 18 * (b₀ + h) =
    -18 * spindleJ 1 * ((b₀ - h) * (b₀ + h)) by ring, hdiff_bh]
  ring

/-- Bound `0 ≤ flankLower 0 0 - flankLower 0 τ ≤ (115 / 1000000) * τ` for `0 ≤ τ ≤ 6 / 100`. -/
theorem flankLower_zero_sub_le {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ ≤ 6 / 100) :
    0 ≤ flankLower 0 0 - flankLower 0 τ ∧
      flankLower 0 0 - flankLower 0 τ ≤ (115 / 1000000 : ℝ) * τ := by
  have hcont : ContinuousOn (flankLower 0) (Icc 0 (6 / 100)) := by
    have hb : Real.sqrt (3 / 4 : ℝ) = Real.sqrt 3 / 2 := by
      rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    have heq : flankLower 0 = fun t ↦ spindleJ 1 * (Real.sqrt 3 / 2 *
        Real.arcsin (Real.sqrt (1 / 12 - t / 9) / (Real.sqrt 3 / 2)) -
        Real.sqrt (1 / 12 - t / 9)) := by
      funext t
      simp only [flankLower, sub_zero, zero_div, add_zero, Real.sqrt_one, hb]
    rw [heq]
    fun_prop
  have hdiff : DifferentiableOn ℝ (flankLower 0) (interior (Icc 0 (6 / 100))) := by
    rw [interior_Icc]
    intro t ht
    exact (flankLower_zero_hasDerivAt ht.1 ht.2).differentiableAt.differentiableWithinAt
  have hle0 : ∀ t ∈ interior (Icc 0 (6 / 100)), deriv (flankLower 0) t ≤ 0 := by
    rw [interior_Icc]
    intro t ht
    rw [(flankLower_zero_hasDerivAt ht.1 ht.2).deriv]
    have hJ : 0 < spindleJ 1 := (by linarith [spindleJ_one_gt])
    have hk : 0 < Real.sqrt (1 / 12 - t / 9) := Real.sqrt_pos.mpr (by linarith [ht.2])
    have hh : 0 < Real.sqrt (2 / 3 + t / 9) := Real.sqrt_pos.mpr (by linarith [ht.1])
    have hden : 0 < 18 * Real.sqrt (2 / 3 + t / 9) *
        (Real.sqrt 3 / 2 + Real.sqrt (2 / 3 + t / 9)) := by positivity
    rw [neg_mul, neg_div]
    exact neg_nonpos.mpr (div_nonneg (mul_nonneg hJ.le hk.le) hden.le)
  have hge_bnd : ∀ t ∈ interior (Icc 0 (6 / 100)),
      -(115 / 1000000 : ℝ) ≤ deriv (flankLower 0) t := by
    rw [interior_Icc]
    intro t ht
    rw [(flankLower_zero_hasDerivAt ht.1 ht.2).deriv]
    have hJ_pos : 0 < spindleJ 1 := by linarith [spindleJ_one_gt]
    have hJ_lt : spindleJ 1 < 0.0098 := spindleJ_one_lt
    have hk_le : Real.sqrt (1 / 12 - t / 9) < 289 / 1000 := by
      rw [Real.sqrt_lt' (by norm_num)]
      linarith [ht.1]
    have hh_gt : (816 / 1000 : ℝ) < Real.sqrt (2 / 3 + t / 9) := by
      rw [Real.lt_sqrt (by norm_num)]
      linarith [ht.1]
    have hb₀_gt : (866 / 1000 : ℝ) < Real.sqrt 3 / 2 := by
      have h1 : Real.sqrt 3 / 2 = Real.sqrt (3 / 4) := by
        rw [Real.sqrt_div (by norm_num), show (4 : ℝ) = 2 ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num)]
      rw [h1, Real.lt_sqrt (by norm_num)]
      norm_num
    have hnum_le : spindleJ 1 * Real.sqrt (1 / 12 - t / 9) ≤ (0.0098 : ℝ) * (289 / 1000) :=
      mul_le_mul hJ_lt.le hk_le.le (Real.sqrt_nonneg _) (by norm_num)
    have hden_ge : 18 * (816 / 1000 : ℝ) * (866 / 1000 + 816 / 1000) ≤
        18 * Real.sqrt (2 / 3 + t / 9) * (Real.sqrt 3 / 2 + Real.sqrt (2 / 3 + t / 9)) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hh_gt.le (by norm_num))
        (add_le_add hb₀_gt.le hh_gt.le) (by norm_num) (by positivity)
    have hdiv_le : spindleJ 1 * Real.sqrt (1 / 12 - t / 9) /
        (18 * Real.sqrt (2 / 3 + t / 9) * (Real.sqrt 3 / 2 + Real.sqrt (2 / 3 + t / 9))) ≤
        ((0.0098 : ℝ) * (289 / 1000)) /
          (18 * (816 / 1000 : ℝ) * (866 / 1000 + 816 / 1000)) :=
      div_le_div₀ (by norm_num) hnum_le (by norm_num) hden_ge
    have hrat : ((0.0098 : ℝ) * (289 / 1000)) /
        (18 * (816 / 1000 : ℝ) * (866 / 1000 + 816 / 1000)) ≤ (115 / 1000000 : ℝ) := by norm_num
    rw [neg_mul, neg_div]
    linarith
  have h0_mem : (0 : ℝ) ∈ Icc (0 : ℝ) (6 / 100) := ⟨le_rfl, by norm_num⟩
  have hτ_mem : τ ∈ Icc (0 : ℝ) (6 / 100) := ⟨hτ0, hτ⟩
  have hhi := (convex_Icc 0 (6 / 100)).image_sub_le_mul_sub_of_deriv_le hcont hdiff hle0
    0 h0_mem τ hτ_mem hτ0
  have hlo := (convex_Icc 0 (6 / 100)).mul_sub_le_image_sub_of_le_deriv hcont hdiff hge_bnd
    0 h0_mem τ hτ_mem hτ0
  simp only [zero_mul, sub_zero] at hhi hlo
  exact ⟨by linarith, by linarith⟩

/-- Combined lower bound `flankLower 0 0 - (115 / 1000000) * τ ≤ flankLower δ τ` for
`0 ≤ δ ≤ τ ≤ 6 / 100`. -/
theorem flankLower_ge_zero_sub {δ τ : ℝ} (hδ0 : 0 ≤ δ) (hδτ : δ ≤ τ) (hτ : τ ≤ 6 / 100) :
    flankLower 0 0 - (115 / 1000000 : ℝ) * τ ≤ flankLower δ τ := by
  have hτ0 : 0 ≤ τ := hδ0.trans hδτ
  have hmono := flankLower_monoOn_delta hτ ⟨le_rfl, hτ0⟩ ⟨hδ0, hδτ⟩ hδ0
  have hzero := (flankLower_zero_sub_le hτ0 hτ).2
  linarith

/-- Lower bound comparing the geometric flank volume `spindleJ (√(1 - δ)) * (bEdge ℓ * φ - k)`
against `flankLower δ τ` and `flankLower 0 0 - (115 / 1000000) * τ` when `q ≥ 1 / 3 - τ / 9`,
`q < 1`, `δ = 1 - ℓ ^ 2`, and `0 ≤ δ ≤ τ ≤ 6 / 100`. -/
theorem flank_final_lower {ℓ q δ τ : ℝ} (hδ_eq : δ = 1 - ℓ ^ 2) (hδ0 : 0 ≤ δ) (hδτ : δ ≤ τ)
    (hτ : τ ≤ 6 / 100) (hq_lo : 1 / 3 - τ / 9 ≤ q) (hq_lt : q < 1) :
    let h := Real.sqrt (1 - q)
    let k := Real.sqrt (q - ℓ ^ 2 / 4)
    let b := bEdge ℓ
    let φ := Real.arctan (k / h)
    flankLower 0 0 - (115 / 1000000 : ℝ) * τ ≤ flankLower δ τ ∧
      flankLower δ τ ≤ spindleJ (Real.sqrt (1 - δ)) * (b * φ - k) := by
  intro h k b φ
  have h1 : flankLower 0 0 - (115 / 1000000 : ℝ) * τ ≤ flankLower δ τ :=
    flankLower_ge_zero_sub hδ0 hδτ hτ
  have hℓ2_lt : ℓ ^ 2 < 4 := by linarith
  have hℓ2_div4 : ℓ ^ 2 / 4 ≤ q := by linarith
  obtain ⟨hh_pos, hk_nonneg, hb_pos, _, hφ0, hφ_lt, _, hsin⟩ :=
    flank_angle_trig hℓ2_lt hℓ2_div4 hq_lt
  have hφ_eq : φ = Real.arcsin (k / b) := by
    rw [← hsin, Real.arcsin_sin (by linarith [Real.pi_pos]) hφ_lt.le]
  have hb_eq : b = Real.sqrt (3 / 4 + δ / 4) := by
    rw [show b = bEdge ℓ from rfl, bEdge_def, hδ_eq]
    ring_nf
  let k₀ := Real.sqrt (1 / 12 - τ / 9 + δ / 4)
  have hk₀_nonneg : 0 ≤ k₀ := Real.sqrt_nonneg _
  have hk₀_le_k : k₀ ≤ k := by
    apply Real.sqrt_le_sqrt
    linarith
  have hk_le_b : k ≤ b := by
    dsimp only [k, b]
    rw [← Real.sqrt_sq hk_nonneg, ← Real.sqrt_sq hb_pos.le]
    apply Real.sqrt_le_sqrt
    rw [Real.sq_sqrt (by linarith), bEdge_sq hℓ2_lt.le]
    linarith
  have hmono_k := mul_arcsin_div_sub_monoOn hb_pos ⟨hk₀_nonneg, hk₀_le_k.trans hk_le_b⟩
    ⟨hk_nonneg, hk_le_b⟩ hk₀_le_k
  have hJ_nonneg : 0 ≤ spindleJ (Real.sqrt (1 - δ)) := spindleJ_nonneg (Real.sqrt_nonneg _)
  have h2 : flankLower δ τ ≤ spindleJ (Real.sqrt (1 - δ)) * (b * φ - k) := by
    rw [flankLower_def, ← hb_eq, hφ_eq]
    exact mul_le_mul_of_nonneg_left hmono_k hJ_nonneg
  exact ⟨h1, h2⟩

/-- Combined integral flank lower bound when `0 ≤ ℓ`:
`flankLower 0 0 - (115 / 1000000) * τ ≤ (1 / 2) * ∫ φ in 0..φF, (flankJ ℓ (A φ) - spindleJ ℓ)`.
-/
theorem flankJ_integral_ge_final {ℓ q δ τ : ℝ} (hℓ0 : 0 ≤ ℓ) (hδ_eq : δ = 1 - ℓ ^ 2)
    (hδ0 : 0 ≤ δ) (hδτ : δ ≤ τ) (hτ : τ ≤ 6 / 100) (hq_lo : 1 / 3 - τ / 9 ≤ q) (hq_lt : q < 1) :
    let h := Real.sqrt (1 - q)
    let k := Real.sqrt (q - ℓ ^ 2 / 4)
    let φF := Real.arctan (k / h)
    flankLower 0 0 - (115 / 1000000 : ℝ) * τ ≤
      (1 / 2) * ∫ φ in (0 : ℝ)..φF,
        (flankJ ℓ (h * Real.cos φ + k * Real.sin φ) - spindleJ ℓ) := by
  intro h k φF
  have hℓ2_lt : ℓ ^ 2 < 4 := by linarith
  have hℓ_lt : ℓ < 2 := by nlinarith
  have hℓ2_div4 : ℓ ^ 2 / 4 ≤ q := by linarith
  have hint := flankJ_integral_ge hℓ0 hℓ_lt hℓ2_div4 hq_lt
  obtain ⟨h1, h2⟩ := flank_final_lower hδ_eq hδ0 hδτ hτ hq_lo hq_lt
  have hsq : Real.sqrt (1 - δ) = ℓ := by
    rw [hδ_eq, show 1 - (1 - ℓ ^ 2) = ℓ ^ 2 by ring, Real.sqrt_sq hℓ0]
  rw [hsq] at h2
  exact (h1.trans h2).trans hint

end Papers.arxiv_2610_13964
