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

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2602_04733.Constants
public import Papers.arxiv_2602_04733.Regions
public import Papers.arxiv_2602_04733.SquareGeometry
public import Papers.arxiv_2602_04733.SquareMap

import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2602_04733.MainEstimates
import Papers.arxiv_2602_04733.RegionSeparation

/-!
# Counterexamples to Compiled-Source Discrepancies

This module constructs compiling counterexamples on the genuine mathematical objects of
`arXiv:2602.04733v2` (`Ffun`, `a0`, `Efun`, `Afun`, `squareMap`, `squareInv`, `openSquare`,
`triangleAOD`, `segSigma5`, `sigmaUnion`, `Metric.triangularRatioDist`, and
`Complex.domainHyperbolicDist`) refuting the false intermediate claims and inaccurate numerical
equalities in `Kushaeva_Nasyrov_25_05_2026arx.tex` (plus historical `v1` `\sup` vs `\inf`
counterexamples). See `README.md` (`## Formalization Notes`) for the full correspondence.
-/

@[expose] public section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate Interval

namespace Papers.arxiv_2602_04733

/-! ### 1. Monotonicity of `Ffun` on `(0, 1)` -/

/-- `Ffun` is strictly decreasing on `(0, 1)`. -/
theorem erratum_Ffun_strictAntiOn : StrictAntiOn Ffun (Set.Ioo (0 : ℝ) 1) :=
  Ffun_strictAntiOn

/-- Explicit counterexample witness for monotonicity of `Ffun`: `Ffun (1 / 2) < Ffun (1 / 4)`. -/
theorem erratum_Ffun_half_lt_quarter : Ffun (1 / 2 : ℝ) < Ffun (1 / 4 : ℝ) :=
  Ffun_strictAntiOn (by norm_num) (by norm_num) (by norm_num)

/-- Explicit counterexample witness at the threshold radius: `Ffun r0 < Ffun (1 / 4)`. -/
theorem erratum_Ffun_r0_lt_quarter : Ffun r0 < Ffun (1 / 4 : ℝ) :=
  Ffun_strictAntiOn (by norm_num) r0_mem_Ioo (by norm_num [r0_def])

/-- `Ffun` is not strictly increasing on `(0, 1)`. -/
theorem erratum_Ffun_not_strictMonoOn : ¬ StrictMonoOn Ffun (Set.Ioo (0 : ℝ) 1) := by
  intro hmono
  have h1 : Ffun (1 / 4 : ℝ) < Ffun (1 / 2 : ℝ) :=
    hmono (by norm_num) (by norm_num) (by norm_num)
  linarith [erratum_Ffun_half_lt_quarter]

/-- `Ffun` is not monotone nondecreasing on `(0, 1)`. -/
theorem erratum_Ffun_not_monotoneOn : ¬ MonotoneOn Ffun (Set.Ioo (0 : ℝ) 1) := by
  intro hmono
  have h1 : Ffun (1 / 4 : ℝ) ≤ Ffun (1 / 2 : ℝ) :=
    hmono (by norm_num) (by norm_num) (by norm_num)
  linarith [erratum_Ffun_half_lt_quarter]

/-! ### 2. Numerical Values of `a0`, `a0 ^ 2`, and `1 - a0 ^ 2 / (1 + √(1 - a0 ^ 2)) ^ 2` -/

/-- `a0` is strictly less than `0.485031`. -/
theorem erratum_a0_lt : a0 < 485031 / 1000000 :=
  a0_bounds.2

/-- `a0` differs from `0.485087` by more than `5e-5`. -/
theorem erratum_a0_dist_gt : 5 / 100000 < |a0 - 485087 / 1000000| := by
  have h := a0_bounds.2
  rw [abs_of_neg (by linarith)]
  linarith

/-- `a0` does not lie in `[0.485087, 0.485088)` and is not equal to `0.485087`. -/
theorem erratum_a0_not_mem_Ico :
    ¬ (485087 / 1000000 ≤ a0 ∧ a0 < 485088 / 1000000) ∧ a0 ≠ 485087 / 1000000 :=
  ⟨fun h ↦ by linarith [a0_bounds.2], by linarith [a0_bounds.2]⟩

/-- Tight upper bound `a0 ^ 2 < 0.235256`. -/
theorem erratum_a0_sq_lt : a0 ^ 2 < 235256 / 1000000 := by
  obtain ⟨ha0_lo, ha0_hi⟩ := a0_bounds
  nlinarith

/-- `a0 ^ 2` differs from `0.235309` by more than `5e-5`. -/
theorem erratum_a0_sq_dist_gt : 5 / 100000 < |a0 ^ 2 - 235309 / 1000000| := by
  have h := erratum_a0_sq_lt
  rw [abs_of_neg (by linarith)]
  linarith

/-- `a0 ^ 2` does not lie in `[0.235309, 0.235310)` and is not equal to `0.235309`. -/
theorem erratum_a0_sq_not_mem_Ico :
    ¬ (235309 / 1000000 ≤ a0 ^ 2 ∧ a0 ^ 2 < 235310 / 1000000) ∧ a0 ^ 2 ≠ 235309 / 1000000 :=
  ⟨fun h ↦ by linarith [erratum_a0_sq_lt], by linarith [erratum_a0_sq_lt]⟩

/-- Tight lower bound `0.93304 < 1 - a0 ^ 2 / (1 + √(1 - a0 ^ 2)) ^ 2`. -/
theorem erratum_one_sub_a0_sq_div_gt :
    93304 / 100000 < 1 - a0 ^ 2 / (1 + √(1 - a0 ^ 2)) ^ 2 := by
  have ha02 : a0 ^ 2 < 235256 / 1000000 := erratum_a0_sq_lt
  have h1a02 : (764744 / 1000000 : ℝ) < 1 - a0 ^ 2 := by linarith
  have hsqrt_gt : (874496 / 1000000 : ℝ) < √(1 - a0 ^ 2) :=
    Real.lt_sqrt_of_sq_lt (lt_trans (by norm_num) h1a02)
  have hden_pos : 0 < (1 + √(1 - a0 ^ 2)) ^ 2 := by positivity
  have hden_gt : (1 + 874496 / 1000000 : ℝ) ^ 2 < (1 + √(1 - a0 ^ 2)) ^ 2 := by nlinarith
  have hfrac : a0 ^ 2 / (1 + √(1 - a0 ^ 2)) ^ 2 <
      (235256 / 1000000 : ℝ) / (1 + 874496 / 1000000) ^ 2 := by
    rw [div_lt_div_iff₀ hden_pos (by positivity)]
    nlinarith
  linarith

/-- `1 - a0 ^ 2 / (1 + √(1 - a0 ^ 2)) ^ 2` differs from `0.933029` by more than `1e-5` and is not
equal to `0.933029`. -/
theorem erratum_one_sub_a0_sq_div_dist_gt :
    1 / 100000 < |1 - a0 ^ 2 / (1 + √(1 - a0 ^ 2)) ^ 2 - 933029 / 1000000| ∧
      1 - a0 ^ 2 / (1 + √(1 - a0 ^ 2)) ^ 2 ≠ 933029 / 1000000 := by
  have h := erratum_one_sub_a0_sq_div_gt
  rw [abs_of_pos (by linarith)]
  exact ⟨by linarith, by linarith⟩

/-! ### 3. Value of `Efun r0` and Insufficiency of `γ > 0.314881` -/

/-- `Efun r0` exceeds `0.314881 + 0.02`. -/
theorem erratum_Efun_r0_gt : 314881 / 1000000 + 2 / 100 < Efun r0 := by
  linarith [Efun_r0_bounds.1]

/-- `Efun r0` is not equal to `0.314881`. -/
theorem erratum_Efun_r0_ne : Efun r0 ≠ 314881 / 1000000 := by
  linarith [erratum_Efun_r0_gt]

/-- Satisfying `γ > 0.314881` does not imply `Efun r ≤ γ` for all `r ∈ (0, r0)`: for `γ = 0.32`,
there exist radii `r ∈ (0, r0)` with `γ < Efun r`. -/
theorem erratum_gamma_gt_paper_threshold_insufficient :
    ∃ γ : ℝ, 314881 / 1000000 < γ ∧ ∃ r ∈ Set.Ioo (0 : ℝ) r0, γ < Efun r := by
  refine ⟨32 / 100, by norm_num, ?_⟩
  have hB_cont : ContinuousAt Bfun r0 := (hasDerivAt_Bfun r0_mem_Ioo).continuousAt
  have hA_cont : ContinuousAt Afun r0 := by
    rw [show Afun = fun r : ℝ ↦ √(1 + r ^ 4) - 1 from rfl]
    fun_prop
  have hB_ne : Bfun r0 ^ 2 ≠ 0 :=
    pow_ne_zero 2 (Bfun_pos r0_mem_Ioo.1 r0_mem_Ioo.2.le).ne'
  have hE_cont : ContinuousAt Efun r0 := by
    rw [show Efun = fun r : ℝ ↦ Afun r / Bfun r ^ 2 + 2 * Afun r + Afun r ^ 2 from rfl]
    exact ((hA_cont.div (hB_cont.pow 2) hB_ne).add (continuousAt_const.mul hA_cont)).add
      (hA_cont.pow 2)
  have hev : ∀ᶠ r in 𝓝[<] r0, (32 / 100 : ℝ) < Efun r :=
    (hE_cont.tendsto.mono_left nhdsWithin_le_nhds).eventually
      (lt_mem_nhds (by linarith [Efun_r0_bounds.1]))
  obtain ⟨r, hr_gt, hr_mem⟩ := (hev.and (Ioo_mem_nhdsLT r0_mem_Ioo.1)).exists
  exact ⟨r, hr_mem, hr_gt⟩

/-- Both actual case bounds `γ₁` and `γ₂` exceed `0.3360` and hence exceed `Efun r0`. -/
theorem erratum_gamma1_gamma2_gt_Efun_r0 :
    Efun r0 < ((933029 / 1000000) * (Cconst ^ 2 - (235309 / 1000000) / 8 * (1 + Afun r0))) /
        (2 * Cconst ^ 2) ∧
      Efun r0 < (1 * (Cconst ^ 2 - 2 / 8 * (1 + Afun r0))) / (2 * Cconst ^ 2) :=
  ⟨Efun_r0_bounds.2.trans gamma1_gt, Efun_r0_bounds.2.trans gamma2_gt⟩

/-! ### 4. Counterexample to the Pointwise Derivative Bound in the Proof of Lemma `t8` -/

private lemma exp_pi_div_four_mul_I_eq :
    Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * I) = (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (1 + I) := by
  rw [Complex.exp_ofReal_mul_I, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have h2 : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
    field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
    rw [Real.sq_sqrt zero_le_two]
  rw [h2]
  push_cast
  ring

private lemma one_sub_sqrt_one_sub_gt_sqrt_one_add_sub_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    √(1 + r ^ 4) - 1 < 1 - √(1 - r ^ 4) := by
  have hr4_pos : 0 < r ^ 4 := pow_pos hr0 4
  have hr4_lt : r ^ 4 < 1 := pow_lt_one₀ hr0.le hr1 (by norm_num)
  have h1p : 0 ≤ 1 + r ^ 4 := by linarith
  have h1m : 0 ≤ 1 - r ^ 4 := by linarith
  have hr8_pos : 0 < r ^ 8 := pow_pos hr0 8
  have hprod : √((1 + r ^ 4) * (1 - r ^ 4)) < 1 := by
    rw [show (1 + r ^ 4) * (1 - r ^ 4) = 1 - r ^ 8 by ring, Real.sqrt_lt' one_pos]
    linarith
  have hsq_lt : (√(1 + r ^ 4) + √(1 - r ^ 4)) ^ 2 < 2 ^ 2 := by
    rw [add_sq, Real.sq_sqrt h1p, Real.sq_sqrt h1m, mul_assoc, ← Real.sqrt_mul h1p]
    linarith
  have hsum_nn : 0 ≤ √(1 + r ^ 4) + √(1 - r ^ 4) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hsum_lt : √(1 + r ^ 4) + √(1 - r ^ 4) < 2 := by nlinarith
  linarith

/-- For every `r ∈ (0, 1)`, at `z = r * exp(I * π / 4)`, we have `‖z‖ = r` and
`Afun r < ‖(1 + z ^ 4) ^ (1 / 2 : ℂ) - 1‖`, refuting the pointwise inequality
`|\sqrt{1 + z^4} - 1| ≤ A(r)` on `|z| ≤ r`. -/
theorem erratum_sqrt_one_add_pow_four_gt_Afun {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    let z : ℂ := (r : ℂ) * Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * I)
    ‖z‖ = r ∧ Afun r < ‖(1 + z ^ 4) ^ (1 / 2 : ℂ) - 1‖ := by
  intro z
  have hz_norm : ‖z‖ = r := by
    dsimp only [z]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hz4 : z ^ 4 = -((r ^ 4 : ℝ) : ℂ) := by
    dsimp only [z]
    rw [mul_pow, ← ofReal_pow, ← Complex.exp_nat_mul]
    have h4 : ((4 : ℕ) : ℂ) * (((Real.pi / 4 : ℝ) : ℂ) * I) = (Real.pi : ℂ) * I := by
      push_cast; ring
    rw [h4, Complex.exp_pi_mul_I]
    ring
  have h1m : 0 < 1 - r ^ 4 := by
    have : r ^ 4 < 1 := pow_lt_one₀ hr.1.le hr.2 (by norm_num)
    linarith
  have hcpow : (1 + z ^ 4) ^ (1 / 2 : ℂ) = ((√(1 - r ^ 4) : ℝ) : ℂ) := by
    rw [hz4, show (1 : ℂ) + -((r ^ 4 : ℝ) : ℂ) = ((1 - r ^ 4 : ℝ) : ℂ) by push_cast; ring,
      show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow h1m.le, ← Real.sqrt_eq_rpow]
  have hsqrt_lt : √(1 - r ^ 4) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    linarith [pow_pos hr.1 4]
  have hnorm_eq : ‖(1 + z ^ 4) ^ (1 / 2 : ℂ) - 1‖ = 1 - √(1 - r ^ 4) := by
    rw [hcpow, show ((√(1 - r ^ 4) : ℝ) : ℂ) - 1 = ((√(1 - r ^ 4) - 1 : ℝ) : ℂ) by
        push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_neg (sub_neg.mpr hsqrt_lt)]
    ring
  refine ⟨hz_norm, ?_⟩
  rw [hnorm_eq, Afun_def]
  exact one_sub_sqrt_one_sub_gt_sqrt_one_add_sub_one hr.1 hr.2

/-- For every `r ∈ (0, 1)`, at `z = r * exp(I * π / 4)` and `w = squareMap z ∈ openSquare`,
the inverse-map derivative violates the pointwise bound `‖g'(w) - C‖ ≤ C * A(r)`. -/
theorem erratum_deriv_squareInv_sub_Cconst_gt {r : ℝ} (hr : r ∈ Set.Ioo (0 : ℝ) 1) :
    let z : ℂ := (r : ℂ) * Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * I)
    let w : ℂ := squareMap z
    w ∈ openSquare ∧ squareInv w = z ∧ ‖z‖ = r ∧
      Cconst * Afun r < ‖deriv squareInv w - (Cconst : ℂ)‖ := by
  intro z w
  obtain ⟨hz_norm, hgt⟩ := erratum_sqrt_one_add_pow_four_gt_Afun hr
  have hz_ball : z ∈ Metric.ball (0 : ℂ) 1 := mem_ball_zero_iff.mpr (hz_norm ▸ hr.2)
  have hw_open : w ∈ openSquare := bijOn_squareMap.mapsTo hz_ball
  have hinv : squareInv w = z := squareInv_squareMap hz_ball
  have hderiv : deriv squareInv w = (Cconst : ℂ) * (1 + z ^ 4) ^ (1 / 2 : ℂ) := by
    have hd := (hasDerivAt_squareInv hw_open).deriv
    rw [← Cconst_def, hinv] at hd
    exact hd
  refine ⟨hw_open, hinv, hz_norm, ?_⟩
  rw [hderiv, show (Cconst : ℂ) * (1 + z ^ 4) ^ (1 / 2 : ℂ) - (Cconst : ℂ) =
      (Cconst : ℂ) * ((1 + z ^ 4) ^ (1 / 2 : ℂ) - 1) by ring,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg Cconst_pos.le]
  exact mul_lt_mul_of_pos_left hgt Cconst_pos

/-- Concrete witness satisfying every hypothesis of the small-`a` distortion setup (`0 < a < a0`,
`u1 = -a`, `u2 = a`, `|u1|, |u2| ≤ a`, `|u1 + u2| ≤ a^2 + u1 * u2`, and `‖squareInv w2‖ = rOfA a`)
for which `Cconst * Afun (rOfA a) < ‖deriv squareInv w2 - Cconst‖`. -/
theorem erratum_lemma_t8_deriv_at_opposite_endpoint :
    let a : ℝ := aOfR (1 / 2)
    let u1 : ℝ := -a
    let u2 : ℝ := a
    let w2 : ℂ := (u2 : ℂ) + I * (a : ℂ)
    0 < a ∧ a < a0 ∧ |u1| ≤ a ∧ |u2| ≤ a ∧ |u1 + u2| ≤ a ^ 2 + u1 * u2 ∧
      w2 ∈ openSquare ∧ ‖squareInv w2‖ = rOfA a ∧
      Cconst * Afun (rOfA a) < ‖deriv squareInv w2 - (Cconst : ℂ)‖ := by
  intro a u1 u2 w2
  have hr_mem : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  have hr0_lt : (1 / 2 : ℝ) < r0 := by norm_num [r0_def]
  have ha0 : 0 < a := by
    rw [show a = aOfR (1 / 2) from rfl, ← aOfR_zero]
    exact aOfR_strictMonoOn ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩ (by norm_num)
  have ha_lt : a < a0 := by
    rw [show a = aOfR (1 / 2) from rfl, a0_eq_aOfR]
    exact aOfR_strictMonoOn ⟨by norm_num, by norm_num⟩ ⟨r0_mem_Ioo.1.le, r0_mem_Ioo.2.le⟩ hr0_lt
  have hu1 : |u1| ≤ a := by simp [u1, abs_of_pos ha0]
  have hu2 : |u2| ≤ a := by simp [u2, abs_of_pos ha0]
  have h13 : |u1 + u2| ≤ a ^ 2 + u1 * u2 := by
    dsimp only [u1, u2]
    rw [neg_add_cancel, abs_zero]
    nlinarith
  let z : ℂ := ((1 / 2 : ℝ) : ℂ) * Complex.exp (((Real.pi / 4 : ℝ) : ℂ) * I)
  have hz_eq : z = (((1 / 2 / Real.sqrt 2 : ℝ) : ℂ) * (1 + I)) := by
    dsimp only [z]
    rw [exp_pi_div_four_mul_I_eq]
    push_cast
    ring
  have hw2_eq : squareMap z = w2 := by
    rw [hz_eq, squareMap_diagonal (by norm_num : (1 / 2 : ℝ) ∈ Set.Ioo (-1) 1)]
    have ha_eq : (∫ t in (0 : ℝ)..(1 / 2 : ℝ), (1 - t ^ 4) ^ (-1 / 2 : ℝ)) /
        (Real.sqrt 2 * ∫ t in (0 : ℝ)..1, (1 + t ^ 4) ^ (-1 / 2 : ℝ)) = a := by
      rw [← Bfun_def, ← Cconst_def, ← aOfR_def]
    rw [ha_eq]
    simp only [w2, u2]
    ring
  obtain ⟨hw_open, hinv, hz_norm, hderiv⟩ := erratum_deriv_squareInv_sub_Cconst_gt hr_mem
  rw [hw2_eq] at hw_open hinv hderiv
  have hr_of_a : rOfA a = 1 / 2 := rOfA_aOfR (by norm_num) (by norm_num)
  rw [hr_of_a]
  exact ⟨ha0, ha_lt, hu1, hu2, h13, hw_open, by rw [hinv, hz_norm], hderiv⟩

/-! ### 5. Non-Attainment at `x = 0` and on `segSigma5`, and Failure of `0 < a < 1` at `(0, 0)` -/

/-- The center `0` lies in `triangleAOD`. -/
theorem erratum_zero_mem_triangleAOD : (0 : ℂ) ∈ triangleAOD :=
  ⟨zero_mem_openSquare, by simp⟩

/-- At `x = 0`, the separating segment `segSigma5 0` degenerates to the singleton `{0}`. -/
theorem erratum_segSigma5_zero : segSigma5 0 = {(0 : ℂ)} := by
  have hp0 : pPoint 0 = 0 := Complex.ext (by simp) (by simp)
  have hq0 : qPoint 0 = 0 := Complex.ext (by simp) (by simp)
  rw [segSigma5_def, hp0, hq0, segment_same]

private lemma mem_segment_zero_vertex_eq {v y : ℂ} (hy_ne : y ≠ 0) (hy_seg : y ∈ segment ℝ v 0) :
    ∃ a : ℝ, 0 < a ∧ y = (a : ℂ) * v := by
  rw [segment_eq_image] at hy_seg
  rcases hy_seg with ⟨t, ⟨ht0, ht1⟩, hyeq⟩
  have hsmul : (1 - t) • v + t • (0 : ℂ) = ((1 - t : ℝ) : ℂ) * v := by
    simp [real_smul]
  have hy_val : y = ((1 - t : ℝ) : ℂ) * v := hyeq.symm.trans hsmul
  refine ⟨1 - t, ?_, hy_val⟩
  refine lt_of_le_of_ne (sub_nonneg.mpr ht1) ?_
  intro h0
  apply hy_ne
  rw [hy_val, ← h0, ofReal_zero, zero_mul]

private lemma sigmaUnion_zero_mem_openSquare_orbit {y : ℂ} (hy_open : y ∈ openSquare)
    (hy_ne : y ≠ 0) (hy_sig : y ∈ sigmaUnion 0) :
    ∃ (u : ℂ) (a : ℝ), (u = 1 ∨ u = -1 ∨ u = I ∨ u = -I) ∧
      0 < a ∧ a < 1 ∧ y = u * ((a : ℂ) * (1 + I)) := by
  have hnot5 : y ∉ segSigma5 0 := by
    rw [erratum_segSigma5_zero, mem_singleton_iff]
    exact hy_ne
  have hp0 : pPoint 0 = 0 := Complex.ext (by simp) (by simp)
  have hq0 : qPoint 0 = 0 := Complex.ext (by simp) (by simp)
  have hvA : vertexA = (-1 : ℂ) * (1 + I) := Complex.ext (by simp) (by simp)
  have hvB : vertexB = I * (1 + I) := Complex.ext (by simp) (by simp)
  have hvC : vertexC = (1 : ℂ) * (1 + I) := Complex.ext (by simp) (by simp)
  have hvD : vertexD = -I * (1 + I) := Complex.ext (by simp) (by simp)
  have hy_abs := mem_openSquare_iff_abs.mp hy_open
  rw [sigmaUnion_def] at hy_sig
  rcases hy_sig with (((h1 | h2) | h3) | h4) | h5
  · rw [segSigma1_def, hp0] at h1
    obtain ⟨a, ha0, hy_eq⟩ := mem_segment_zero_vertex_eq hy_ne h1
    have ha1 : a < 1 := by
      have hre : ((a : ℂ) * vertexA).re = -a := by simp
      have h1' := hy_abs.1
      rw [hy_eq, hre, abs_neg, abs_of_pos ha0] at h1'
      exact h1'
    exact ⟨-1, a, Or.inr (Or.inl rfl), ha0, ha1, by rw [hy_eq, hvA]; ring⟩
  · rw [segSigma2_def, hp0] at h2
    obtain ⟨a, ha0, hy_eq⟩ := mem_segment_zero_vertex_eq hy_ne h2
    have ha1 : a < 1 := by
      have hre : ((a : ℂ) * vertexB).re = -a := by simp
      have h1' := hy_abs.1
      rw [hy_eq, hre, abs_neg, abs_of_pos ha0] at h1'
      exact h1'
    exact ⟨I, a, Or.inr (Or.inr (Or.inl rfl)), ha0, ha1, by rw [hy_eq, hvB]; ring⟩
  · rw [segSigma3_def, hq0] at h3
    obtain ⟨a, ha0, hy_eq⟩ := mem_segment_zero_vertex_eq hy_ne h3
    have ha1 : a < 1 := by
      have hre : ((a : ℂ) * vertexC).re = a := by simp
      have h1' := hy_abs.1
      rw [hy_eq, hre, abs_of_pos ha0] at h1'
      exact h1'
    exact ⟨1, a, Or.inl rfl, ha0, ha1, by rw [hy_eq, hvC]; ring⟩
  · rw [segSigma4_def, hq0] at h4
    obtain ⟨a, ha0, hy_eq⟩ := mem_segment_zero_vertex_eq hy_ne h4
    have ha1 : a < 1 := by
      have hre : ((a : ℂ) * vertexD).re = a := by simp
      have h1' := hy_abs.1
      rw [hy_eq, hre, abs_of_pos ha0] at h1'
      exact h1'
    exact ⟨-I, a, Or.inr (Or.inr (Or.inr rfl)), ha0, ha1, by rw [hy_eq, hvD]; ring⟩
  · exact absurd h5 hnot5

private lemma ratio_zero_diag_eq {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    let y₀ : ℂ := (a : ℂ) * (1 + I)
    let r : ℝ := rOfA a
    y₀ ∈ openSquare ∧
      0 < Metric.triangularRatioDist openSquare 0 y₀ ∧
      Real.tanh ((Complex.domainHyperbolicDist openSquare 0 y₀).toReal / 2) /
        Metric.triangularRatioDist openSquare 0 y₀ =
        Clambda0 * (r / Bfun r) * √((a ^ 2 - 2 * a + 2) / 2) := by
  intro y₀ r
  have hy_open : y₀ ∈ openSquare := by
    rw [mem_openSquare_iff_abs]
    have hre : y₀.re = a := by simp [y₀]
    have him : y₀.im = a := by simp [y₀]
    rw [hre, him, abs_of_pos ha0]
    exact ⟨ha1, ha1⟩
  have hD1 : D1 0 y₀ = √(2 * a ^ 2 + 4 * a + 4) := by
    rw [D1_def, Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp [y₀]
    ring
  have hD2 : D2 0 y₀ = √(2 * a ^ 2 + 4 * a + 4) := by
    rw [D2_def, Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp [y₀]
    ring
  have hD3 : D3 0 y₀ = √(2 * a ^ 2 - 4 * a + 4) := by
    rw [D3_def, Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp [y₀]
    ring
  have hD4 : D4 0 y₀ = √(2 * a ^ 2 - 4 * a + 4) := by
    rw [D4_def, Complex.norm_def, Complex.normSq_apply]
    congr 1
    simp [y₀]
    ring
  have hle_min : 2 * a ^ 2 - 4 * a + 4 ≤ 2 * a ^ 2 + 4 * a + 4 := by linarith
  have hsum_eq : Metric.triangularBoundarySum openSquare 0 y₀ = √(2 * a ^ 2 - 4 * a + 4) := by
    rw [triangularBoundarySum_openSquare_eq_min zero_mem_openSquare hy_open, hD1, hD2, hD3, hD4,
      min_self, min_self, min_eq_right (Real.sqrt_le_sqrt hle_min)]
  have hdist_eq : dist (0 : ℂ) y₀ = √2 * a := by
    rw [dist_eq_norm, show (0 : ℂ) - y₀ = -((a : ℂ) * (1 + I)) by simp [y₀], norm_neg, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg ha0.le]
    have hnorm1I : ‖(1 + I : ℂ)‖ = √2 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      norm_num
    rw [hnorm1I, mul_comm]
  have hpoly_pos : 0 < a ^ 2 - 2 * a + 2 := by nlinarith
  have hsum_fac : √(2 * a ^ 2 - 4 * a + 4) = √2 * √(a ^ 2 - 2 * a + 2) := by
    rw [show 2 * a ^ 2 - 4 * a + 4 = 2 * (a ^ 2 - 2 * a + 2) by ring,
      Real.sqrt_mul zero_le_two]
  have hs_eq : Metric.triangularRatioDist openSquare 0 y₀ = a / √(a ^ 2 - 2 * a + 2) := by
    rw [Metric.triangularRatioDist_def, hdist_eq, hsum_eq, hsum_fac]
    have h2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp [h2]
  have hs_pos : 0 < Metric.triangularRatioDist openSquare 0 y₀ := by
    rw [hs_eq]
    exact div_pos ha0 (Real.sqrt_pos.mpr hpoly_pos)
  have hr_mem := rOfA_mem_Ioo ha0 ha1
  let z₀ : ℂ := (((r / √2 : ℝ) : ℂ) * (1 + I))
  have hz₀_eq : squareMap z₀ = y₀ := by
    rw [show z₀ = (((r / √2 : ℝ) : ℂ) * (1 + I)) from rfl,
      squareMap_diagonal ⟨by linarith [hr_mem.1], hr_mem.2⟩]
    have ha_eq : (∫ t in (0 : ℝ)..r, (1 - t ^ 4) ^ (-1 / 2 : ℝ)) /
        (√2 * ∫ t in (0 : ℝ)..1, (1 + t ^ 4) ^ (-1 / 2 : ℝ)) = a := by
      rw [← Bfun_def, ← Cconst_def, Bfun_rOfA ha0.le ha1]
      have h2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      field_simp [h2, Cconst_pos.ne']
    rw [ha_eq]
  have hz₀_norm : ‖z₀‖ = r := by
    dsimp only [z₀]
    have hnorm1I : ‖(1 + I : ℂ)‖ = √2 := by
      rw [Complex.norm_def, Complex.normSq_apply]
      norm_num
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg hr_mem.1.le (by positivity)),
      hnorm1I, div_mul_cancel₀ _ (Real.sqrt_pos.mpr zero_lt_two).ne']
  have hinv_y₀ : squareInv y₀ = z₀ := by
    rw [← hz₀_eq]
    exact squareInv_squareMap (mem_ball_zero_iff.mpr (hz₀_norm ▸ hr_mem.2))
  have htanh : Real.tanh ((Complex.domainHyperbolicDist openSquare 0 y₀).toReal / 2) = r := by
    rw [tanh_half_domainHyperbolicDist_openSquare zero_mem_openSquare hy_open,
      squareInv_zero, hinv_y₀]
    simp [hz₀_norm]
  have hB : Bfun r = √2 * Cconst * a := Bfun_rOfA ha0.le ha1
  have hB_pos : 0 < Bfun r := Bfun_pos hr_mem.1 hr_mem.2.le
  have hsqrt_div : √(a ^ 2 - 2 * a + 2) = √2 * √((a ^ 2 - 2 * a + 2) / 2) := by
    rw [← Real.sqrt_mul zero_le_two]
    congr 1
    ring
  refine ⟨hy_open, hs_pos, ?_⟩
  rw [htanh, hs_eq, div_div_eq_mul_div, hsqrt_div, Clambda0_def]
  have ha_val : a = Bfun r / (√2 * Cconst) := by
    rw [hB]
    have h2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    field_simp [h2, Cconst_pos.ne']
  conv_lhs => rhs; rw [ha_val]
  have h2 : (√2 : ℝ) ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  field_simp [hB_pos.ne', h2, Cconst_pos.ne']
  rw [Real.sq_sqrt zero_le_two]

/-- For `x = 0` and every `y ∈ sigmaUnion 0 ∩ openSquare` with `y ≠ 0`, the ratio
`tanh(ρ_K(0, y) / 2) / s_K(0, y)` is strictly less than `Clambda0`. -/
theorem erratum_ratio_zero_lt_Clambda0_of_mem_sigmaUnion {y : ℂ}
    (hy_open : y ∈ openSquare) (hy_ne : y ≠ 0) (hy_sig : y ∈ sigmaUnion 0) :
    Real.tanh ((Complex.domainHyperbolicDist openSquare 0 y).toReal / 2) /
      Metric.triangularRatioDist openSquare 0 y < Clambda0 := by
  obtain ⟨u, a, hu, ha0, ha1, rfl⟩ := sigmaUnion_zero_mem_openSquare_orbit hy_open hy_ne hy_sig
  set y₀ : ℂ := (a : ℂ) * (1 + I)
  have hsymm : Real.tanh ((Complex.domainHyperbolicDist openSquare 0 (u * y₀)).toReal / 2) /
      Metric.triangularRatioDist openSquare 0 (u * y₀) =
      Real.tanh ((Complex.domainHyperbolicDist openSquare 0 y₀).toReal / 2) /
      Metric.triangularRatioDist openSquare 0 y₀ := by
    rcases hu with rfl | rfl | rfl | rfl
    · simp
    · simpa [neg_mul] using congrArg₂ (fun p q ↦ Real.tanh (ENNReal.toReal p / 2) / q)
        (domainHyperbolicDist_openSquare_neg 0 y₀)
        (triangularRatioDist_openSquare_neg 0 y₀)
    · simpa using congrArg₂ (fun p q ↦ Real.tanh (ENNReal.toReal p / 2) / q)
        (domainHyperbolicDist_openSquare_I_mul 0 y₀)
        (triangularRatioDist_openSquare_I_mul 0 y₀)
    · simpa using congrArg₂ (fun p q ↦ Real.tanh (ENNReal.toReal p / 2) / q)
        (domainHyperbolicDist_openSquare_neg_I_mul 0 y₀)
        (triangularRatioDist_openSquare_neg_I_mul 0 y₀)
  obtain ⟨_, _, hrat⟩ := ratio_zero_diag_eq ha0 ha1
  rw [hsymm, hrat]
  have hr_mem := rOfA_mem_Ioo ha0 ha1
  have hr_lt_B : rOfA a < Bfun (rOfA a) := Bfun_gt_self hr_mem
  have hB_pos : 0 < Bfun (rOfA a) := Bfun_pos hr_mem.1 hr_mem.2.le
  have hfrac_lt : rOfA a / Bfun (rOfA a) < 1 := (div_lt_one hB_pos).mpr hr_lt_B
  have hfrac_pos : 0 < rOfA a / Bfun (rOfA a) := div_pos hr_mem.1 hB_pos
  have hsqrt_lt : √((a ^ 2 - 2 * a + 2) / 2) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    nlinarith
  have hprod : Clambda0 * (rOfA a / Bfun (rOfA a)) < Clambda0 := by
    simpa using mul_lt_mul_of_pos_left hfrac_lt Clambda0_pos
  have hsqrt_pos : 0 < √((a ^ 2 - 2 * a + 2) / 2) :=
    Real.sqrt_pos.mpr (by nlinarith)
  calc Clambda0 * (rOfA a / Bfun (rOfA a)) * √((a ^ 2 - 2 * a + 2) / 2)
      < Clambda0 * (rOfA a / Bfun (rOfA a)) * 1 :=
        mul_lt_mul_of_pos_left hsqrt_lt (mul_pos Clambda0_pos hfrac_pos)
    _ < Clambda0 := by simpa using hprod

private lemma ratio_zero_squareMap_real_eq {s : ℝ} (hs0 : 0 < s) (hs1 : s < 1) :
    let w : ℂ := squareMap (s : ℂ)
    let G : ℝ := ∫ t in (0 : ℝ)..s, (1 + t ^ 4) ^ (-1 / 2 : ℝ)
    w ∈ openSquare ∧ w ≠ 0 ∧
      Real.tanh ((Complex.domainHyperbolicDist openSquare 0 w).toReal / 2) /
        Metric.triangularRatioDist openSquare 0 w =
        (2 - G / Cconst) * Cconst / (G / s) := by
  intro w G
  have hs_ball : (s : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_of_nonneg hs0.le]
    exact hs1
  have hw_open : w ∈ openSquare := bijOn_squareMap.mapsTo hs_ball
  have hw_eq : w = ((G / Cconst : ℝ) : ℂ) := by
    dsimp only [w, G]
    rw [squareMap_ofReal, Cconst_def]
  have hG_pos : 0 < G := by
    refine intervalIntegral.integral_pos hs0 ?_ (fun t _ ↦ ?_)
      ⟨0, left_mem_Icc.mpr hs0.le, by norm_num⟩
    · exact ((continuous_const.add (continuous_id.pow 4)).rpow_const
        fun t ↦ Or.inl (by positivity : (0 : ℝ) < 1 + t ^ 4).ne').continuousOn
    · exact Real.rpow_nonneg (by positivity : (0 : ℝ) ≤ 1 + t ^ 4) _
  set x : ℝ := G / Cconst
  have hx_pos : 0 < x := div_pos hG_pos Cconst_pos
  have hx_lt1 : x < 1 := by
    have hre := (mem_openSquare_iff_abs.mp hw_open).1
    rw [hw_eq, ofReal_re, abs_of_pos hx_pos] at hre
    exact hre
  have hw_ne : w ≠ 0 := by
    intro h0
    have hre := congrArg Complex.re h0
    rw [hw_eq, ofReal_re, zero_re] at hre
    linarith
  have hD1 : D1 0 w = √(x ^ 2 + 4) := by
    rw [D1_def, hw_eq, Complex.norm_def, Complex.normSq_apply]
    congr 1; simp; ring
  have hD2 : D2 0 w = 2 + x := by
    rw [D2_def, hw_eq, show (0 : ℂ) + conj (x : ℂ) + 2 = ((2 + x : ℝ) : ℂ) by simp; ring,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have hD3 : D3 0 w = √(x ^ 2 + 4) := by
    rw [D3_def, hw_eq, Complex.norm_def, Complex.normSq_apply]
    congr 1; simp; ring
  have hD4 : D4 0 w = 2 - x := by
    rw [D4_def, hw_eq, show (0 : ℂ) + conj (x : ℂ) - 2 = ((-(2 - x) : ℝ) : ℂ) by simp,
      Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by linarith)]
  have h2x_le_sqrt : 2 - x ≤ √(x ^ 2 + 4) := by
    refine Real.le_sqrt_of_sq_le ?_
    nlinarith
  have hsum_eq : Metric.triangularBoundarySum openSquare 0 w = 2 - x := by
    rw [triangularBoundarySum_openSquare_eq_min zero_mem_openSquare hw_open, hD1, hD2, hD3, hD4]
    exact le_antisymm ((min_le_right _ _).trans (min_le_right _ _))
      (le_min (le_min h2x_le_sqrt (by linarith)) (le_min h2x_le_sqrt le_rfl))
  have hdist_eq : dist (0 : ℂ) w = x := by
    rw [dist_eq_norm, hw_eq, zero_sub, norm_neg, Complex.norm_real, Real.norm_of_nonneg hx_pos.le]
  have hs_eq : Metric.triangularRatioDist openSquare 0 w = x / (2 - x) := by
    rw [Metric.triangularRatioDist_def, hdist_eq, hsum_eq]
  have hinv_w : squareInv w = (s : ℂ) := squareInv_squareMap hs_ball
  have htanh : Real.tanh ((Complex.domainHyperbolicDist openSquare 0 w).toReal / 2) = s := by
    rw [tanh_half_domainHyperbolicDist_openSquare zero_mem_openSquare hw_open,
      squareInv_zero, hinv_w]
    simp [Complex.norm_real, Real.norm_of_nonneg hs0.le]
  refine ⟨hw_open, hw_ne, ?_⟩
  rw [htanh, hs_eq]
  have hG_eq : G = x * Cconst := by dsimp only [x]; field_simp [Cconst_pos.ne']
  rw [hG_eq]
  field_simp [hx_pos.ne', Cconst_pos.ne', hs0.ne', (by linarith : 2 - x ≠ 0)]

/-- Along the real ray `w = squareMap (s : ℂ)`, as `s → 0⁺`, the ratio
`tanh(ρ_K(0, w) / 2) / s_K(0, w)` converges to `Clambda0`. -/
theorem erratum_tendsto_ratio_zero_squareMap_real :
    Tendsto (fun s : ℝ ↦
      Real.tanh ((Complex.domainHyperbolicDist openSquare 0 (squareMap (s : ℂ))).toReal / 2) /
        Metric.triangularRatioDist openSquare 0 (squareMap (s : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 Clambda0) := by
  let G : ℝ → ℝ := fun s ↦ ∫ t in (0 : ℝ)..s, (1 + t ^ 4) ^ (-1 / 2 : ℝ)
  have hcont : Continuous fun t : ℝ ↦ (1 + t ^ 4) ^ (-1 / 2 : ℝ) :=
    (continuous_const.add (continuous_id.pow 4)).rpow_const
      fun t ↦ Or.inl (by positivity : (0 : ℝ) < 1 + t ^ 4).ne'
  have hG_deriv : HasDerivAt G 1 0 := by
    have h0 := intervalIntegral.integral_hasDerivAt_right (a := (0 : ℝ)) (b := 0)
      (hcont.intervalIntegrable 0 0) (hcont.stronglyMeasurableAtFilter _ _) hcont.continuousAt
    simpa [G] using h0
  have hslope : Tendsto (fun s : ℝ ↦ G s / s) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have h := hG_deriv.tendsto_slope_zero.mono_left (nhdsGT_le_nhdsNE (0 : ℝ))
    refine h.congr' (Eventually.of_forall fun s ↦ ?_)
    simp [G, smul_eq_mul, div_eq_inv_mul]
  have hG0 : Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have h : Tendsto G (𝓝[>] (0 : ℝ)) (𝓝 (G 0)) :=
      hG_deriv.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    simpa [G] using h
  have hlim : Tendsto (fun s : ℝ ↦ (2 - G s / Cconst) * Cconst / (G s / s))
      (𝓝[>] (0 : ℝ)) (𝓝 ((2 - 0 / Cconst) * Cconst / 1)) :=
    ((tendsto_const_nhds.sub (hG0.div_const Cconst)).mul tendsto_const_nhds).div hslope one_ne_zero
  have htarget : (2 - 0 / Cconst) * Cconst / 1 = Clambda0 := by
    rw [zero_div, sub_zero, div_one, Clambda0_def]
  rw [htarget] at hlim
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with s hs
  exact (ratio_zero_squareMap_real_eq hs.1 hs.2).2.2.symm

/-- For `x = 0 ∈ triangleAOD`, no point `y ∈ sigmaUnion 0 ∩ openSquare` (with `y ≠ 0`, or even
without `y ≠ 0`) attains the maximum of `tanh(ρ_K(0, y) / 2) / s_K(0, y)` on `openSquare \ {0}`. -/
theorem erratum_lemma_t3_x_eq_zero :
    (0 : ℂ) ∈ triangleAOD ∧
      ¬ ∃ y ∈ sigmaUnion 0 ∩ openSquare, y ≠ 0 ∧
        ∀ w ∈ openSquare, w ≠ 0 →
          Real.tanh ((Complex.domainHyperbolicDist openSquare 0 w).toReal / 2) /
            Metric.triangularRatioDist openSquare 0 w ≤
          Real.tanh ((Complex.domainHyperbolicDist openSquare 0 y).toReal / 2) /
            Metric.triangularRatioDist openSquare 0 y := by
  refine ⟨erratum_zero_mem_triangleAOD, ?_⟩
  rintro ⟨y, ⟨hy_sig, hy_open⟩, hy_ne, hmax⟩
  have hlt := erratum_ratio_zero_lt_Clambda0_of_mem_sigmaUnion hy_open hy_ne hy_sig
  have hev : ∀ᶠ (s : ℝ) in 𝓝[>] 0,
      Real.tanh ((Complex.domainHyperbolicDist openSquare 0 y).toReal / 2) /
        Metric.triangularRatioDist openSquare 0 y <
      Real.tanh ((Complex.domainHyperbolicDist openSquare 0 (squareMap (s : ℂ))).toReal / 2) /
        Metric.triangularRatioDist openSquare 0 (squareMap (s : ℂ)) :=
    erratum_tendsto_ratio_zero_squareMap_real.eventually (Ioi_mem_nhds hlt)
  obtain ⟨s, hs_gt, hs_mem⟩ := (hev.and (Ioo_mem_nhdsGT zero_lt_one)).exists
  obtain ⟨hw_open, hw_ne, _⟩ := ratio_zero_squareMap_real_eq hs_mem.1 hs_mem.2
  linarith [hmax (squareMap (s : ℂ)) hw_open hw_ne]

/-- At `x = 0`, even if `y = 0` is included via totalized `0 / 0 = 0`, no
`y ∈ sigmaUnion 0 ∩ openSquare` attains the supremum over `openSquare \ {0}`. -/
theorem erratum_lemma_t3_x_eq_zero_all :
    ¬ ∃ y ∈ sigmaUnion 0 ∩ openSquare,
      ∀ w ∈ openSquare, w ≠ 0 →
        Real.tanh ((Complex.domainHyperbolicDist openSquare 0 w).toReal / 2) /
          Metric.triangularRatioDist openSquare 0 w ≤
        Real.tanh ((Complex.domainHyperbolicDist openSquare 0 y).toReal / 2) /
          Metric.triangularRatioDist openSquare 0 y := by
  rintro ⟨y, ⟨hy_sig, hy_open⟩, hmax⟩
  by_cases hy0 : y = 0
  · subst hy0
    have hw := ratio_zero_squareMap_real_eq (s := 1 / 2) (by norm_num) (by norm_num)
    have hs_pos : 0 < Metric.triangularRatioDist openSquare 0 (squareMap ((1 / 2 : ℝ) : ℂ)) := by
      have hne : (0 : ℂ) ≠ squareMap ((1 / 2 : ℝ) : ℂ) := hw.2.1.symm
      rw [Metric.triangularRatioDist_def]
      exact div_pos (dist_pos.mpr hne)
        (Metric.triangularBoundarySum_pos_of_mem_isOpen isOpen_openSquare
          frontier_openSquare_nonempty zero_mem_openSquare _)
    have htri := triangularRatioDist_le_tanh_hyperbolic_openSquare zero_mem_openSquare hw.1
    have h1_le : 1 ≤ Real.tanh ((Complex.domainHyperbolicDist openSquare 0
        (squareMap ((1 / 2 : ℝ) : ℂ))).toReal / 2) /
        Metric.triangularRatioDist openSquare 0 (squareMap ((1 / 2 : ℝ) : ℂ)) :=
      (one_le_div hs_pos).mpr htri
    have h0_eq : Real.tanh ((Complex.domainHyperbolicDist openSquare 0 0).toReal / 2) /
        Metric.triangularRatioDist openSquare 0 0 = 0 := by simp
    linarith [hmax (squareMap ((1 / 2 : ℝ) : ℂ)) hw.1 hw.2.1]
  · exact erratum_lemma_t3_x_eq_zero.2 ⟨y, ⟨hy_sig, hy_open⟩, hy0, hmax⟩

private lemma segSigma5_params {x y : ℂ} (hx : x ∈ triangleAOD) (hy : y ∈ segSigma5 x)
    (hne : x ≠ y) :
    let a : ℝ := -x.im
    let u1 : ℝ := x.re
    let u2 : ℝ := y.re
    0 < a ∧ a < 1 ∧ |u1| ≤ a ∧ |u2| ≤ a ∧ |u1 + u2| ≤ a ^ 2 + u1 * u2 ∧
      x = (u1 : ℂ) - I * (a : ℂ) ∧ y = (u2 : ℂ) + I * (a : ℂ) := by
  intro a u1 u2
  have ha_mem := neg_im_mem_Ico_of_mem_triangleAOD hx
  have hy_mem := (mem_segSigma5_iff hx).mp hy
  have ha0 : 0 < a := by
    refine lt_of_le_of_ne ha_mem.1 ?_
    intro h0
    have h0' : -x.im = 0 := h0.symm
    have hx_re : x.re = 0 := abs_nonpos_iff.mp (hx.2.trans_eq h0')
    have hx_im : x.im = 0 := by linarith
    have hx0 : x = 0 := Complex.ext hx_re hx_im
    rw [hx0, erratum_segSigma5_zero, mem_singleton_iff] at hy
    exact hne (hx0.trans hy.symm)
  have hu1 : |u1| ≤ a := hx.2
  have h1u1 : 0 < 1 + u1 := one_add_re_pos_of_mem_triangleAOD hx
  have h1su1 : 0 < 1 - u1 := one_sub_re_pos_of_mem_triangleAOD hx
  have hcr := corollary_cr1 hx
  have h13_1 : 1 - a ^ 2 ≤ (1 + u1) * (1 + u2) := by
    have hmul : (1 + u1) * (1 + (pPoint x).re) ≤ (1 + u1) * (1 + u2) :=
      mul_le_mul_of_nonneg_left (by linarith [hy_mem.1]) h1u1.le
    have hp : (1 + u1) * (1 + (pPoint x).re) = 1 - a ^ 2 := hcr.1
    linarith
  have h13_2 : 1 - a ^ 2 ≤ (1 - u1) * (1 - u2) := by
    have hmul : (1 - u1) * (1 - (qPoint x).re) ≤ (1 - u1) * (1 - u2) :=
      mul_le_mul_of_nonneg_left (by linarith [hy_mem.2.1]) h1su1.le
    have hq : (1 - u1) * (1 - (qPoint x).re) = 1 - a ^ 2 := hcr.2
    linarith
  have h13 : |u1 + u2| ≤ a ^ 2 + u1 * u2 := (eq_13d_iff a u1 u2).mpr ⟨h13_1, h13_2⟩
  have hp_ge : -a ≤ (pPoint x).re := by
    rw [← sub_nonneg, sub_neg_eq_add, pPoint_re]
    have h1x : 1 + x.re ≠ 0 := h1u1.ne'
    have halg : -((-x.im) ^ 2 + x.re) / (1 + x.re) + a = (1 - a) * (a - u1) / (1 + u1) := by
      dsimp only [a, u1]; field_simp [h1x]; ring
    rw [halg]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr ha_mem.2.le) (by linarith [abs_le.mp hu1]))
      h1u1.le
  have hq_le : (qPoint x).re ≤ a := by
    rw [← sub_nonneg, qPoint_re]
    have h1sx : 1 - x.re ≠ 0 := h1su1.ne'
    have halg : a - ((-x.im) ^ 2 - x.re) / (1 - x.re) = (1 - a) * (a + u1) / (1 - u1) := by
      dsimp only [a, u1]; field_simp [h1sx]; ring
    rw [halg]
    exact div_nonneg (mul_nonneg (sub_nonneg.mpr ha_mem.2.le) (by linarith [abs_le.mp hu1]))
      h1su1.le
  have hu2 : |u2| ≤ a := abs_le.mpr ⟨hp_ge.trans hy_mem.1, hy_mem.2.1.trans hq_le⟩
  have hx_eq : x = (u1 : ℂ) - I * (a : ℂ) := Complex.ext (by simp [u1]) (by simp [a])
  have hy_eq : y = (u2 : ℂ) + I * (a : ℂ) := Complex.ext (by simp [u2]) (by simp [a, hy_mem.2.2])
  exact ⟨ha0, ha_mem.2, hu1, hu2, h13, hx_eq, hy_eq⟩

/-- Every off-diagonal pair `(x, y)` with `x ∈ triangleAOD` and `y ∈ segSigma5 x` has ratio
strictly less than `Clambda0`. -/
theorem erratum_ratio_lt_Clambda0_of_mem_segSigma5 {x y : ℂ} (hx : x ∈ triangleAOD)
    (hy : y ∈ segSigma5 x) (hne : x ≠ y) :
    Real.tanh ((Complex.domainHyperbolicDist openSquare x y).toReal / 2) /
      Metric.triangularRatioDist openSquare x y < Clambda0 := by
  obtain ⟨ha0, ha1, hu1, hu2, h13, hx_eq, hy_eq⟩ := segSigma5_params hx hy hne
  have hs_pos : 0 < Metric.triangularRatioDist openSquare x y := by
    rw [hx_eq, hy_eq]
    exact triangularRatioDist_opposite_sides_pos ha0 ha1 hu1 hu2 h13
  have hstrict : Real.tanh ((Complex.domainHyperbolicDist openSquare x y).toReal / 2) <
      Clambda0 * Metric.triangularRatioDist openSquare x y := by
    rw [hx_eq, hy_eq]
    exact strict_2C_of_opposite_sides ha0 ha1 hu1 hu2 h13
  exact (div_lt_iff₀ hs_pos).mpr hstrict

/-- No off-diagonal pair `(x, y)` with `x ∈ triangleAOD` and `y ∈ segSigma5 x` attains the
supremum of `tanh(ρ_K(u, v) / 2) / s_K(u, v)` over `{(u, v) ∈ openSquare × openSquare | u ≠ v}`. -/
theorem erratum_lemma_t4_no_offdiag_max :
    ¬ ∃ x ∈ triangleAOD, ∃ y ∈ segSigma5 x, x ≠ y ∧
      ∀ u ∈ openSquare, ∀ v ∈ openSquare, u ≠ v →
        Real.tanh ((Complex.domainHyperbolicDist openSquare u v).toReal / 2) /
          Metric.triangularRatioDist openSquare u v ≤
        Real.tanh ((Complex.domainHyperbolicDist openSquare x y).toReal / 2) /
          Metric.triangularRatioDist openSquare x y := by
  rintro ⟨x, hx, y, hy, hne, hmax⟩
  have hlt := erratum_ratio_lt_Clambda0_of_mem_segSigma5 hx hy hne
  have hev : ∀ᶠ (s : ℝ) in 𝓝[>] 0,
      Real.tanh ((Complex.domainHyperbolicDist openSquare x y).toReal / 2) /
        Metric.triangularRatioDist openSquare x y <
      Real.tanh ((Complex.domainHyperbolicDist openSquare 0 (squareMap (s : ℂ))).toReal / 2) /
        Metric.triangularRatioDist openSquare 0 (squareMap (s : ℂ)) :=
    erratum_tendsto_ratio_zero_squareMap_real.eventually (Ioi_mem_nhds hlt)
  obtain ⟨s, hs_gt, hs_mem⟩ := (hev.and (Ioo_mem_nhdsGT zero_lt_one)).exists
  obtain ⟨hw_open, hw_ne, _⟩ := ratio_zero_squareMap_real_eq hs_mem.1 hs_mem.2
  linarith [hmax 0 zero_mem_openSquare (squareMap (s : ℂ)) hw_open hw_ne.symm]

/-- Even allowing `x = y` via Lean's totalized `0 / 0 = 0`, no pair `(x, y)` with
`x ∈ triangleAOD` and `y ∈ segSigma5 x` attains the off-diagonal supremum. -/
theorem erratum_lemma_t4_no_max_even_diag :
    ¬ ∃ x ∈ triangleAOD, ∃ y ∈ segSigma5 x,
      ∀ u ∈ openSquare, ∀ v ∈ openSquare, u ≠ v →
        Real.tanh ((Complex.domainHyperbolicDist openSquare u v).toReal / 2) /
          Metric.triangularRatioDist openSquare u v ≤
        Real.tanh ((Complex.domainHyperbolicDist openSquare x y).toReal / 2) /
          Metric.triangularRatioDist openSquare x y := by
  rintro ⟨x, hx, y, hy, hmax⟩
  by_cases hne : x = y
  · subst hne
    have hw := ratio_zero_squareMap_real_eq (s := 1 / 2) (by norm_num) (by norm_num)
    have hs_pos : 0 < Metric.triangularRatioDist openSquare 0 (squareMap ((1 / 2 : ℝ) : ℂ)) := by
      rw [Metric.triangularRatioDist_def]
      exact div_pos (dist_pos.mpr hw.2.1.symm)
        (Metric.triangularBoundarySum_pos_of_mem_isOpen isOpen_openSquare
          frontier_openSquare_nonempty zero_mem_openSquare _)
    have h1_le : 1 ≤ Real.tanh ((Complex.domainHyperbolicDist openSquare 0
        (squareMap ((1 / 2 : ℝ) : ℂ))).toReal / 2) /
        Metric.triangularRatioDist openSquare 0 (squareMap ((1 / 2 : ℝ) : ℂ)) :=
      (one_le_div hs_pos).mpr (triangularRatioDist_le_tanh_hyperbolic_openSquare
        zero_mem_openSquare hw.1)
    have h0_eq : Real.tanh ((Complex.domainHyperbolicDist openSquare x x).toReal / 2) /
        Metric.triangularRatioDist openSquare x x = 0 := by simp
    linarith [hmax 0 zero_mem_openSquare (squareMap ((1 / 2 : ℝ) : ℂ)) hw.1 hw.2.1.symm]
  · exact erratum_lemma_t4_no_offdiag_max ⟨x, hx, y, hy, hne, hmax⟩

/-- Under the continuous-extension interpretation, the global maximum `Clambda0` of
`2 * infDist x openSquareᶜ / conformalRadius x openSquare` is attained at `x = 0 ∈ triangleAOD`
with `y = 0 ∈ segSigma5 0`, where the parameter `a = -x.im` equals `0` and violates `0 < a < 1`. -/
theorem erratum_line428_a_eq_zero :
    (0 : ℂ) ∈ triangleAOD ∧ (0 : ℂ) ∈ segSigma5 0 ∧
      2 * Metric.infDist (0 : ℂ) openSquareᶜ / Complex.conformalRadius (0 : ℂ) openSquare =
        Clambda0 ∧
      ¬ (0 < -((0 : ℂ).im) ∧ -((0 : ℂ).im) < 1) := by
  have hd0 : Metric.infDist (0 : ℂ) openSquareᶜ = 1 := by
    rw [dist_openSquare_compl zero_mem_openSquare]
    norm_num
  have hval : 2 * Metric.infDist (0 : ℂ) openSquareᶜ /
      Complex.conformalRadius (0 : ℂ) openSquare = Clambda0 := by
    rw [hd0, conformalRadius_zero_openSquare, ← Cconst_def, Clambda0_def]
    field_simp [Cconst_pos.ne']
  refine ⟨erratum_zero_mem_triangleAOD, ?_, hval, ?_⟩
  · rw [erratum_segSigma5_zero, mem_singleton_iff]
  · simp

/-! ### 6. Printed Supremum-in-Denominator Formula on `openSquare` (Lines 46, 77) -/

/-- Ratio of `dist x y` to `⨆ z : frontier D, (dist x z.1 + dist z.1 y)`. -/
noncomputable def printedSupRatio (D : Set ℂ) (x y : ℂ) : ℝ :=
  dist x y / ⨆ z : frontier D, (dist x z.1 + dist z.1 y)

/-- Definitional formula for `printedSupRatio`. -/
theorem printedSupRatio_def (D : Set ℂ) (x y : ℂ) :
    printedSupRatio D x y = dist x y / ⨆ z : frontier D, (dist x z.1 + dist z.1 y) := rfl

private lemma vertexC_mem_frontier_openSquare : vertexC ∈ frontier openSquare :=
  sideCD_subset_frontier_openSquare (mem_sideCD.mpr ⟨vertexC_re, by norm_num [vertexC_im]⟩)
private lemma dist_zero_vertexC : dist (0 : ℂ) vertexC = √2 := by
  rw [dist_zero_left, vertexC_def, Complex.norm_def, Complex.normSq_apply]; norm_num

/-- The boundary distance sum `dist x z + dist z y` is bounded above on `frontier openSquare`. -/
theorem bddAbove_frontier_openSquare_dist_add (x y : ℂ) :
    BddAbove (Set.range fun z : frontier openSquare ↦ dist x z.1 + dist z.1 y) := by
  refine ⟨‖x‖ + ‖y‖ + 4, fun _ ⟨z, hz⟩ ↦ hz ▸ ?_⟩
  obtain ⟨⟨hre, him⟩, _⟩ := mem_frontier_openSquare.mp z.2
  have h0 : ‖z.1‖ ≤ 2 := (Complex.norm_le_abs_re_add_abs_im z.1).trans (by linarith)
  linarith [dist_eq_norm x z.1 ▸ norm_sub_le x z.1, dist_eq_norm z.1 y ▸ norm_sub_le z.1 y]

/-- At `0`, the supremum of `dist 0 z + dist z 0` on `frontier openSquare` equals `2 * √2`. -/
theorem erratum_iSup_frontier_openSquare_zero :
    (⨆ z : frontier openSquare, dist (0 : ℂ) z.1 + dist z.1 0) = 2 * √2 := by
  have : Nonempty (frontier openSquare) := frontier_openSquare_nonempty.to_subtype
  refine le_antisymm (ciSup_le fun z ↦ ?_) ?_
  · obtain ⟨⟨hre, him⟩, _⟩ := mem_frontier_openSquare.mp z.2
    rw [dist_zero_left, dist_zero_right, Complex.norm_def, Complex.normSq_apply]
    linarith [Real.sqrt_le_sqrt (by nlinarith [abs_le.mp hre, abs_le.mp him] :
      z.1.re * z.1.re + z.1.im * z.1.im ≤ 2)]
  · have hle := le_ciSup (bddAbove_frontier_openSquare_dist_add 0 0)
      ⟨vertexC, vertexC_mem_frontier_openSquare⟩
    dsimp only at hle; rw [dist_comm vertexC 0, dist_zero_vertexC] at hle; linarith

/-- At `x = 0 ∈ triangleAOD` and `y = -(1 / 2 : ℂ) * I ∈ regionG1 0`, `printedSupRatio openSquare
0 y < Metric.triangularRatioDist openSquare 0 y = 1 / 3`. -/
theorem erratum_printedSupRatio_ne_triangularRatioDist :
    let y : ℂ := -(1 / 2 : ℂ) * I
    (0 : ℂ) ∈ triangleAOD ∧ y ∈ regionG1 0 ∧ Metric.triangularRatioDist openSquare 0 y = 1 / 3 ∧
      printedSupRatio openSquare 0 y < 1 / 3 ∧
      printedSupRatio openSquare 0 y ≠ Metric.triangularRatioDist openSquare 0 y := by
  intro y; have hy_eq : y = ((-1 / 2 : ℝ) : ℂ) * I := by dsimp [y]; push_cast; ring
  have hy_re : y.re = 0 := by rw [hy_eq]; simp
  have hy_im : y.im = -1 / 2 := by rw [hy_eq]; simp
  have hy_G1 : y ∈ regionG1 0 := by
    rw [mem_regionG1, mem_openSquare]; simp [det2_def, hy_re, hy_im]; norm_num
  have hdy : dist (0 : ℂ) y = 1 / 2 := by
    rw [dist_zero_left, hy_eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I]
    norm_num
  have hD1 : D1 0 y = 3 / 2 := by
    rw [D1_def, show (0 : ℂ) - conj y + 2 * I = ((3 / 2 : ℝ) : ℂ) * I from
      Complex.ext (by simp [hy_re]) (by simp [hy_im]; norm_num),
      norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_I]; norm_num
  have hsK : Metric.triangularRatioDist openSquare 0 y = 1 / 3 := by
    rw [(lemma_l1_G1 erratum_zero_mem_triangleAOD hy_G1).2.2.2.2.1, hdy, hD1]; norm_num
  have hle := le_ciSup (bddAbove_frontier_openSquare_dist_add 0 y)
    ⟨vertexC, vertexC_mem_frontier_openSquare⟩; dsimp only at hle
  have h1 : 1 ≤ dist (0 : ℂ) vertexC := by
    rw [dist_zero_left]; linarith [Complex.abs_re_le_norm vertexC, show |vertexC.re| = 1 by simp]
  have h2 : 3 / 2 ≤ dist vertexC y := by
    rw [dist_eq_norm]; linarith [Complex.abs_im_le_norm (vertexC - y),
      show |(vertexC - y).im| = 3 / 2 by simp [hy_im]; norm_num]
  have hlt : printedSupRatio openSquare 0 y < 1 / 3 := by
    rw [printedSupRatio_def, hdy, div_lt_iff₀ (by linarith)]; linarith
  exact ⟨erratum_zero_mem_triangleAOD, hy_G1, hsK, hlt, by linarith⟩

/-- There exists `w ∈ openSquare` (`w ≠ 0`) with `Clambda0 * printedSupRatio openSquare 0 w <
Real.tanh ((Complex.domainHyperbolicDist openSquare 0 w).toReal / 2)`. -/
theorem erratum_printedSupRatio_violates_theorem_square :
    ∃ w ∈ openSquare, w ≠ 0 ∧ Clambda0 * printedSupRatio openSquare 0 w <
      Real.tanh ((Complex.domainHyperbolicDist openSquare 0 w).toReal / 2) := by
  let w : ℂ := squareMap ((1 / 4 : ℝ) : ℂ)
  let G : ℝ := ∫ t in (0 : ℝ)..(1 / 4 : ℝ), (1 + t ^ 4) ^ (-1 / 2 : ℝ)
  obtain ⟨hw_open, hw_ne, _⟩ :=
    ratio_zero_squareMap_real_eq (s := 1 / 4) (by norm_num) (by norm_num)
  have hs_ball : ((1 / 4 : ℝ) : ℂ) ∈ Metric.ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]; norm_num
  have htanh : Real.tanh ((Complex.domainHyperbolicDist openSquare 0 w).toReal / 2) = 1 / 4 := by
    rw [tanh_half_domainHyperbolicDist_openSquare zero_mem_openSquare hw_open, squareInv_zero,
      squareInv_squareMap hs_ball]; simp
  have hcont : Continuous fun t : ℝ ↦ (1 + t ^ 4) ^ (-1 / 2 : ℝ) :=
    (continuous_const.add (continuous_id.pow 4)).rpow_const
      fun t ↦ Or.inl (by positivity : (0 : ℝ) < 1 + t ^ 4).ne'
  have hG_nn : 0 ≤ G :=
    intervalIntegral.integral_nonneg (by norm_num) fun _ _ ↦ Real.rpow_nonneg (by positivity) _
  have hG_le : G ≤ 1 / 4 := (intervalIntegral.integral_mono_on (μ := volume) (a := (0 : ℝ))
    (b := 1 / 4) (by norm_num) (hcont.intervalIntegrable 0 (1 / 4)) intervalIntegrable_const
    fun t _ ↦ Real.rpow_le_one_of_one_le_of_nonpos
      (by linarith [pow_nonneg (sq_nonneg t) 2] : (1 : ℝ) ≤ 1 + t ^ 4) (by norm_num)).trans_eq
    (by simp)
  have hdist_w : dist (0 : ℂ) w = G / Cconst := by
    rw [dist_zero_left, show w = ((G / Cconst : ℝ) : ℂ) by dsimp [w, G]; rw [squareMap_ofReal,
      Cconst_def], Complex.norm_real, Real.norm_of_nonneg (div_nonneg hG_nn Cconst_pos.le)]
  have hdist_lt : dist (0 : ℂ) w < 1 / 2 := by
    rw [hdist_w, div_lt_iff₀ Cconst_pos]; linarith [Cconst_bounds.1]
  set S : ℝ := ⨆ z : frontier openSquare, dist (0 : ℂ) z.1 + dist z.1 w
  have hle := le_ciSup (bddAbove_frontier_openSquare_dist_add 0 w)
    ⟨vertexC, vertexC_mem_frontier_openSquare⟩; dsimp only at hle
  have hS_gt : 2 < S := by
    have htri := dist_comm vertexC w ▸ dist_triangle (0 : ℂ) w vertexC
    linarith [dist_zero_vertexC, Real.lt_sqrt_of_sq_lt (by norm_num : ((7 / 5 : ℝ) ^ 2) < 2)]
  refine ⟨w, hw_open, hw_ne, ?_⟩
  rw [htanh, Clambda0_def, printedSupRatio_def, hdist_w,
    show 2 * Cconst * (G / Cconst / S) = 2 * G / S by field_simp [Cconst_pos.ne'],
    div_lt_iff₀ (by linarith)]; linarith

/-! ### 7. Frontier-Segment Index Slip for `openG1` in Lemma `t3` (Lines 336, 340) -/

/-- At `x = -(1 / 2 : ℂ) * I ∈ triangleAOD`, `frontier (openG1 x) ∩ openSquare` contains a point
of `segSigma1 x` outside `segSigma3 x ∪ segSigma4 x ∪ segSigma5 x`. -/
theorem erratum_frontier_openG1_not_subset_sigma345 :
    let x : ℂ := -(1 / 2 : ℂ) * I
    x ∈ triangleAOD ∧ (∃ z ∈ frontier (openG1 x) ∩ openSquare,
      z ∈ segSigma1 x ∧ z ∉ segSigma3 x ∪ segSigma4 x ∪ segSigma5 x) ∧
      ¬ (frontier (openG1 x) ∩ openSquare ⊆ segSigma3 x ∪ segSigma4 x ∪ segSigma5 x) := by
  intro x; have hx_eq : x = ((-1 / 2 : ℝ) : ℂ) * I := by dsimp [x]; push_cast; ring
  have hx_re : x.re = 0 := by rw [hx_eq]; simp
  have hx_im : x.im = -1 / 2 := by rw [hx_eq]; simp
  have hx : x ∈ triangleAOD := by rw [mem_triangleAOD, mem_openSquare, hx_re, hx_im]; norm_num
  let z : ℂ := (1 / 2 : ℝ) • vertexA + (1 / 2 : ℝ) • pPoint x
  have hz_re : z.re = -5 / 8 := by simp [z, hx_re, hx_im, real_smul]; norm_num
  have hz_im : z.im = -1 / 4 := by simp [z, hx_im, real_smul]; norm_num
  have hz_open : z ∈ openSquare := by rw [mem_openSquare, hz_re, hz_im]; norm_num
  have hdetA : det2 vertexA (pPoint x) z = 0 := by
    rw [det2_def, hz_re, hz_im]; simp [hx_re, hx_im]; norm_num
  have hdetD : 0 < det2 vertexD (qPoint x) z := by
    rw [det2_def, hz_re, hz_im]; simp [hx_re, hx_im]; norm_num
  have hz_fr : z ∈ frontier (openG1 x) := by
    rw [frontier, (isOpen_openG1 x).interior_eq, closure_openG1_eq hx]
    exact ⟨⟨subset_closure hz_open, hdetA.le, hdetD.le, by linarith [hz_im, hx_im]⟩,
      fun h ↦ by linarith [h.2.1, hdetA]⟩
  have hz_sig1 : z ∈ segSigma1 x :=
    (mem_segSigma1_iff_of_mem_closure hx (subset_closure hz_open)).2 ⟨hdetA, by linarith⟩
  have hz_not_345 : z ∉ segSigma3 x ∪ segSigma4 x ∪ segSigma5 x := by
    rintro ((h3 | h4) | h5)
    · linarith [((mem_segSigma3_iff_of_mem_closure hx (subset_closure hz_open)).1 h3).2,
        hz_im, hx_im]
    · linarith [((mem_segSigma4_iff_of_mem_closure hx (subset_closure hz_open)).1 h4).1, hdetD]
    · linarith [((mem_segSigma5_iff hx).1 h5).2.2, hz_im, hx_im]
  exact ⟨hx, ⟨z, ⟨hz_fr, hz_open⟩, hz_sig1, hz_not_345⟩,
    fun hsub ↦ hz_not_345 (hsub ⟨hz_fr, hz_open⟩)⟩

end Papers.arxiv_2602_04733
