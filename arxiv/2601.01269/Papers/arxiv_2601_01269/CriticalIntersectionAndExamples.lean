module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valerii Kremnev, "Critical volatility
   threshold for log-normal to power-law transition", arXiv:2601.01269 (v1),
   https://arxiv.org/abs/2601.01269. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.InfinitePi
public import Papers.arxiv_2601_01269.VStarDistribution

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Critical Intersection, Two-Regime Simulation Kernel, Time to Criticality, and Errata Verification

Formalization of Sections 6.7–6.8, Section 7.1, Section 8.3, intended-domain joint non-vacuity,
and source discrepancies verification for Valerii Kremnev's *Critical Volatility Threshold for
Log-Normal
to Power-Law Transition* (`arXiv:2601.01269v1`):

1. **Critical intersection and four constants (Sections 6.7–6.8)**: characterizes the intersection
   `M(z*) = √(2π)` (`1 - Φ(z*) = exp(-z*² / 2)`) where `β_eff(√(2π), z* √(2π)) = 1`. Proves that
   no nonnegative root exists (`z ≥ 0` implies `1 - Φ(z) < exp(-z² / 2)`, refuting the positive
   sign `z* ≈ 0.7286` printed in `main.tex`), establishes existence and uniqueness of a unique
   real root `z* ∈ (-0.75, -0.70)` (`z* ≈ -0.7286`, `k_th^* = z* √(2π) ≈ -1.83`), and proves the
   three-regime classification at `σ = √(2π)`.
2. **Negative-threshold rectified vs linear return (Section 6.4 erratum)**: proves that for
   `k_th < 0`, `𝔼[max(X, 0) / w | X ≥ k_th w] = (σ / √(2π)) / p > β_eff`, clarifying the
   distinction between rectified payoff and linear return exposure in Section 6.4.
3. **Two-regime ATV simulation transition (Section 7.1)**: formalizes the exact two-regime state
   transition (`ATVState`, `atvStep`, `atvRun`) from Section 7.1 (`simulate_atv_model`), proving
   absorption of the safe regime and `P(inHighRisk after T steps) = p^T`.
4. **Time to criticality (Section 8.3)**: defines `T* = 2π / σ²` and `T_th^* = (π / 2) / σ²`,
   proving `σ √(T*) = √(2π)`, `σ √(T_th^*) = √(π / 2)`, and `T* = 4 T_th^*`.
5. **Intended-domain joint non-vacuity**: instantiates all main hypotheses on an i.i.d. standard
   Gaussian process over `Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)` with concrete
   supercritical parameters (`σ = 3`, `k_th = 2.5`, `w = 20000`, `T = 15`).

## Main declarations

* `Papers.arxiv_2601_01269.criticalIntersectionEq`: `1 - Φ(z) = exp(-z² / 2)`.
* `Papers.arxiv_2601_01269.no_nonneg_criticalIntersectionEq`: impossibility of `z ≥ 0` roots.
* `Papers.arxiv_2601_01269.existsUnique_criticalIntersectionZ`: existence & uniqueness of `z*`.
* `Papers.arxiv_2601_01269.criticalIntersectionZ`,
  `Papers.arxiv_2601_01269.criticalIntersectionKTh`: the critical intersection constants.
* `Papers.arxiv_2601_01269.atvStep`, `Papers.arxiv_2601_01269.atvRun`: Section 7.1 dynamics.
* `Papers.arxiv_2601_01269.timeToCritUncond`, `Papers.arxiv_2601_01269.timeToCritThreshold`:
  Section 8.3 critical horizons `T*` and `T_th^*`.
* `Papers.arxiv_2601_01269.vStarProcess_joint_nonvacuity_on_infinitePi`: joint non-vacuity.

## Source correspondence

* `main.tex`:
  - Section 6.7 (`#critical-intersection`): `criticalIntersectionEq`,
    `criticalIntersectionEq_iff_millsRatio`, `betaEff_at_criticalVolatility_eq_one_iff`,
    `no_nonneg_criticalIntersectionEq`, `existsUnique_criticalIntersectionZ`,
    `criticalIntersectionZ`, `criticalIntersectionKTh`, `one_lt_betaEff_criticalVolatility_iff`.
  - Section 6.8 (`#four-constants-of-gaussian-rectification`): `criticalIntersectionZ_spec`,
    `criticalIntersectionZ_neg`, `criticalIntersectionKTh_neg`.
  - Section 6.4 (`#at-the-value-extending-to-negative-thresholds`):
    `errata_negative_threshold_rectified_gt_betaEff`.
  - Section 7.1 (`#simulation-setup`): `ATVState`, `atvStep`, `atvRun`,
    `atvRun_absorbing_safe`, `atvStep_inHighRisk_iff`, `measureReal_atvRun_survive_stages`.
  - Section 8.3 (`#time-to-criticality`): `timeToCritUncond`, `timeToCritThreshold`,
    `sigma_mul_sqrt_timeToCritUncond`, `sigma_mul_sqrt_timeToCritThreshold`,
    `timeToCritUncond_eq_four_mul`.

## Formalization notes

See `Papers/arxiv_2601_01269/README.md` (`## Formalization Notes`) for full details on:
1. `errata_paper_zStar_sign_counterexample` (sign of `z*` in Sections 6.7–6.8).
2. `errata_negative_threshold_rectified_gt_betaEff` (rectified vs linear return for `k_th < 0` in
   Section 6.4).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2601_01269

/-! ### Sections 6.7–6.8: Critical Intersection `1 - Φ(z*) = exp(-z*² / 2)` -/

section CriticalIntersection

/-- **Section 6.7**: the critical intersection equation `1 - Φ(z) = exp(-(z ^ 2 / 2))`
characterizing `M(z) = √(2π)` (equivalently `β_eff(√(2π), z √(2π)) = 1`). -/
def criticalIntersectionEq (z : ℝ) : Prop :=
  1 - cdf (gaussianReal 0 1) z = Real.exp (-(z ^ 2 / 2))

/-- Definitional unfolding of `criticalIntersectionEq`. -/
theorem criticalIntersectionEq_def (z : ℝ) :
    criticalIntersectionEq z ↔ 1 - cdf (gaussianReal 0 1) z = Real.exp (-(z ^ 2 / 2)) := by
  unfold criticalIntersectionEq
  rfl

/-- `criticalIntersectionEq z` is equivalent to `millsRatio z = √(2π)`. -/
theorem criticalIntersectionEq_iff_millsRatio (z : ℝ) :
    criticalIntersectionEq z ↔ millsRatio z = √(2 * π) := by
  rw [criticalIntersectionEq_def, millsRatio_eq_one_sub_cdf_div, gaussianPDFReal_zero_one]
  have hsqrt : √(2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hexp : Real.exp (-(z ^ 2 / 2)) ≠ 0 := (Real.exp_pos _).ne'
  have htail : 1 - cdf (gaussianReal 0 1) z ≠ 0 := (one_sub_cdf_gaussianReal_pos z).ne'
  constructor
  · intro h
    rw [h]
    field_simp [hsqrt, hexp]
  · intro h
    have hden : (√(2 * π))⁻¹ * Real.exp (-(z ^ 2 / 2)) ≠ 0 :=
      mul_ne_zero (inv_ne_zero hsqrt) hexp
    have hmul : 1 - cdf (gaussianReal 0 1) z =
        √(2 * π) * ((√(2 * π))⁻¹ * Real.exp (-(z ^ 2 / 2))) :=
      (div_eq_iff hden).mp h
    rw [hmul]
    field_simp [hsqrt]

/-- At `σ = √(2π)` and `k_th = z * √(2π)`, `β_eff = 1` if and only if `criticalIntersectionEq z`. -/
theorem betaEff_at_criticalVolatility_eq_one_iff (z : ℝ) :
    betaEff criticalVolatility (z * criticalVolatility) = 1 ↔ criticalIntersectionEq z := by
  have hdiv : z * criticalVolatility / criticalVolatility = z :=
    mul_div_cancel_right₀ z criticalVolatility_pos.ne'
  rw [betaEff_def, hdiv, invMillsRatio_eq_inv_millsRatio,
    mul_inv_eq_iff_eq_mul₀ (millsRatio_pos z).ne', one_mul, eq_comm,
    criticalIntersectionEq_iff_millsRatio, criticalVolatility_def]

/-- **Section 6.7–6.8 sign theorem**: no nonnegative real `z ≥ 0` satisfies
`1 - Φ(z) = exp(-(z ^ 2 / 2))`; in fact `1 - Φ(z) < exp(-(z ^ 2 / 2))` for all `z ≥ 0`. -/
theorem no_nonneg_criticalIntersectionEq {z : ℝ} (hz : 0 ≤ z) :
    ¬ criticalIntersectionEq z := by
  rw [criticalIntersectionEq_def]
  intro heq
  rcases le_or_gt z 1 with hz1 | hz1
  · have hcdf : 1 - cdf (gaussianReal 0 1) z ≤ 1 / 2 := by
      have hmono : cdf (gaussianReal 0 1) 0 ≤ cdf (gaussianReal 0 1) z := monotone_cdf _ hz
      rw [cdf_gaussianReal_self 0 one_ne_zero] at hmono
      linarith
    have hexp_half : (1 / 2 : ℝ) < Real.exp (-(1 / 2 : ℝ)) := by
      have h1 : Real.exp (1 : ℝ) < 4 := by
        have := Real.exp_one_lt_d9
        linarith
      have hsq : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 := by
        rw [← Real.exp_nat_mul]
        norm_num
        linarith
      have hlt2 : Real.exp (1 / 2 : ℝ) < 2 := by
        nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      have hinv : (2 : ℝ)⁻¹ < (Real.exp (1 / 2 : ℝ))⁻¹ :=
        inv_strictAnti₀ (Real.exp_pos (1 / 2 : ℝ)) hlt2
      rw [Real.exp_neg]
      linarith
    have hexp_z : Real.exp (-(1 / 2 : ℝ)) ≤ Real.exp (-(z ^ 2 / 2)) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    linarith
  · have hz_pos : 0 < z := zero_lt_one.trans hz1
    have hmills : millsRatio z < 1 := by
      have hmul := mul_millsRatio_lt_one z
      nlinarith [millsRatio_pos z]
    have htail : 1 - cdf (gaussianReal 0 1) z = millsRatio z * gaussianPDFReal 0 1 z := by
      rw [millsRatio_eq_one_sub_cdf_div]
      have hpdf : gaussianPDFReal 0 1 z ≠ 0 := (gaussianPDFReal_pos 0 1 z one_ne_zero).ne'
      field_simp [hpdf]
    have hsqrt_gt : (1 : ℝ) < √(2 * π) := by
      rw [Real.lt_sqrt (by norm_num)]
      nlinarith [Real.pi_gt_three]
    have hpdf_lt : gaussianPDFReal 0 1 z < Real.exp (-(z ^ 2 / 2)) := by
      rw [gaussianPDFReal_zero_one]
      have hinv : (√(2 * π))⁻¹ < 1 := inv_lt_one_of_one_lt₀ hsqrt_gt
      nlinarith [Real.exp_pos (-(z ^ 2 / 2))]
    have hlt : 1 - cdf (gaussianReal 0 1) z < Real.exp (-(z ^ 2 / 2)) := by
      rw [htail]
      nlinarith [millsRatio_pos z, gaussianPDFReal_pos 0 1 z one_ne_zero]
    linarith

/-- **Formalization Note 1 (Section 6.7–6.8)**: the positive value `z = 0.7286` stated in
`main.tex` lines 871 and 958 does not solve `1 - Φ(z) = exp(-z² / 2)`. -/
theorem errata_paper_zStar_sign_counterexample :
    ¬ criticalIntersectionEq (0.7286 : ℝ) :=
  no_nonneg_criticalIntersectionEq (by norm_num)

private def intersectionGap (z : ℝ) : ℝ :=
  (1 - cdf (gaussianReal 0 1) z) - Real.exp (-(z ^ 2 / 2))

private lemma continuous_intersectionGap : Continuous intersectionGap := by
  have hcdf : Continuous (cdf (gaussianReal 0 1)) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
  unfold intersectionGap
  fun_prop

private lemma strictAntiOn_intersectionGap_Iic :
    StrictAntiOn intersectionGap (Set.Iic 0) := by
  intro a _ b hb hab
  unfold intersectionGap
  have hcdf_lt : cdf (gaussianReal 0 1) a < cdf (gaussianReal 0 1) b := by
    exact strictMonoOn_of_deriv_pos (convex_Icc a b)
      (continuous_iff_continuousAt.mpr fun x ↦
        (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt).continuousOn
      (fun x _ ↦ by
        rw [(hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).deriv]
        exact gaussianPDFReal_pos 0 1 x one_ne_zero)
      (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le) hab
  have hexp_lt : Real.exp (-(a ^ 2 / 2)) < Real.exp (-(b ^ 2 / 2)) := by
    apply Real.exp_lt_exp.mpr
    have hb0 : b ≤ 0 := hb
    nlinarith
  linarith

private lemma exp_neg_cube_bound {u : ℝ} (hu : 0 ≤ u) :
    1 - u + u ^ 2 / 2 - u ^ 3 / 6 ≤ Real.exp (-u) := by
  let f2 : ℝ → ℝ := fun t ↦ Real.exp (-t) - (1 - t)
  have hf2_nonneg : ∀ t : ℝ, 0 ≤ f2 t := fun t ↦ by
    dsimp [f2]
    linarith [Real.add_one_le_exp (-t)]
  let f1 : ℝ → ℝ := fun t ↦ 1 - t + t ^ 2 / 2 - Real.exp (-t)
  have hf1_deriv : ∀ t : ℝ, HasDerivAt f1 (f2 t) t := fun t ↦ by
    have hraw : HasDerivAt (fun s : ℝ ↦ (1 - s + s ^ 2 / 2) - Real.exp (-s))
        ((0 - 1 + (2 : ℕ) * t ^ (2 - 1) / 2) - Real.exp (-t) * (-1)) t :=
      (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
        ((hasDerivAt_pow 2 t).div_const 2)).sub
        ((hasDerivAt_id t).neg.exp)
    have hfun : (fun s : ℝ ↦ (1 - s + s ^ 2 / 2) - Real.exp (-s)) = f1 := rfl
    have hval : (0 - 1 + (2 : ℕ) * t ^ (2 - 1) / 2) - Real.exp (-t) * (-1) = f2 t := by
      dsimp [f2]
      norm_num
      ring
    rwa [hfun, hval] at hraw
  have hf1_mono : MonotoneOn f1 (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hf1_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hf1_deriv t).differentiableAt.differentiableWithinAt)
      (fun t _ ↦ by rw [(hf1_deriv t).deriv]; exact hf2_nonneg t)
  have hf1_nonneg : ∀ t : ℝ, 0 ≤ t → 0 ≤ f1 t := fun t ht ↦ by
    have h0 : f1 0 = 0 := by dsimp [f1]; norm_num
    have h0_mem : (0 : ℝ) ∈ Set.Ici 0 := le_rfl
    have hle := hf1_mono h0_mem ht ht
    linarith
  let f0 : ℝ → ℝ := fun t ↦ Real.exp (-t) - (1 - t + t ^ 2 / 2 - t ^ 3 / 6)
  have hf0_deriv : ∀ t : ℝ, HasDerivAt f0 (f1 t) t := fun t ↦ by
    have hraw : HasDerivAt (fun s : ℝ ↦ Real.exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6))
        (Real.exp (-t) * (-1) - ((0 - 1 + (2 : ℕ) * t ^ (2 - 1) / 2) -
          (3 : ℕ) * t ^ (3 - 1) / 6)) t :=
      ((hasDerivAt_id t).neg.exp).sub
        ((((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
          ((hasDerivAt_pow 2 t).div_const 2)).sub
          ((hasDerivAt_pow 3 t).div_const 6))
    have hfun : (fun s : ℝ ↦ Real.exp (-s) - (1 - s + s ^ 2 / 2 - s ^ 3 / 6)) = f0 := rfl
    have hval : Real.exp (-t) * (-1) - ((0 - 1 + (2 : ℕ) * t ^ (2 - 1) / 2) -
        (3 : ℕ) * t ^ (3 - 1) / 6) = f1 t := by
      dsimp [f1]
      norm_num
      ring
    rwa [hfun, hval] at hraw
  have hf0_mono : MonotoneOn f0 (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun t _ ↦ (hf0_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hf0_deriv t).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hf0_deriv t).deriv]
        exact hf1_nonneg t (interior_subset ht))
  have h0 : f0 0 = 0 := by dsimp [f0]; norm_num
  have h0_mem : (0 : ℝ) ∈ Set.Ici 0 := le_rfl
  have hle : f0 0 ≤ f0 u := hf0_mono h0_mem hu hu
  dsimp [f0] at h0 hle
  linarith

private lemma continuous_gaussianPDFReal_zero_one : Continuous (gaussianPDFReal 0 1) := by
  have hfn : gaussianPDFReal 0 1 = fun t : ℝ ↦ (√(2 * π))⁻¹ * Real.exp (-(t ^ 2 / 2)) :=
    funext gaussianPDFReal_zero_one
  rw [hfn]
  fun_prop

private lemma cdf_gaussianReal_zero_one_eq_half_add_integral (x : ℝ) :
    cdf (gaussianReal 0 1) x = 1 / 2 + ∫ t in (0 : ℝ)..x, gaussianPDFReal 0 1 t := by
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) x,
      HasDerivAt (cdf (gaussianReal 0 1)) (gaussianPDFReal 0 1 t) t := fun t _ ↦
    hasDerivAt_cdf_gaussianReal 0 one_ne_zero t
  have hint : IntervalIntegrable (gaussianPDFReal 0 1) volume 0 x :=
    continuous_gaussianPDFReal_zero_one.intervalIntegrable 0 x
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint,
    cdf_gaussianReal_self 0 one_ne_zero]
  ring

private lemma intersectionGap_neg_three_quarters_pos : 0 < intersectionGap (-0.75) := by
  unfold intersectionGap
  have hcdf_neg : 1 - cdf (gaussianReal 0 1) (-0.75) = cdf (gaussianReal 0 1) 0.75 := by
    rw [cdf_gaussianReal_zero_one_neg]
    ring
  rw [hcdf_neg, cdf_gaussianReal_zero_one_eq_half_add_integral 0.75]
  have hint_lb : (87 / 128 : ℝ) * (√(2 * π))⁻¹ ≤
      ∫ t in (0 : ℝ)..0.75, gaussianPDFReal 0 1 t := by
    have hpoly : ∫ t in (0 : ℝ)..0.75, (√(2 * π))⁻¹ * (1 - t ^ 2 / 2) =
        (87 / 128 : ℝ) * (√(2 * π))⁻¹ := by
      rw [intervalIntegral.integral_const_mul]
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 0.75,
          HasDerivAt (fun s : ℝ ↦ s - s ^ 3 / 6) (1 - t ^ 2 / 2) t := fun t _ ↦ by
        have hraw : HasDerivAt (fun s : ℝ ↦ s - s ^ 3 / 6)
            (1 - (3 : ℕ) * t ^ (3 - 1) / 6) t :=
          (hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 6)
        have hval : 1 - (3 : ℕ) * t ^ (3 - 1) / 6 = 1 - t ^ 2 / 2 := by
          norm_num
          ring
        rwa [hval] at hraw
      have hint : IntervalIntegrable (fun t : ℝ ↦ 1 - t ^ 2 / 2) volume 0 0.75 :=
        (by fun_prop : Continuous fun t : ℝ ↦ 1 - t ^ 2 / 2).intervalIntegrable 0 0.75
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
      norm_num
      ring
    rw [← hpoly]
    have hcont_poly : Continuous fun t : ℝ ↦ (√(2 * π))⁻¹ * (1 - t ^ 2 / 2) := by fun_prop
    refine intervalIntegral.integral_mono_on (by norm_num)
      (hcont_poly.intervalIntegrable 0 0.75)
      (continuous_gaussianPDFReal_zero_one.intervalIntegrable 0 0.75) fun t _ ↦ ?_
    rw [gaussianPDFReal_zero_one]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Real.sqrt_nonneg _))
    linarith [Real.add_one_le_exp (-(t ^ 2 / 2))]
  have hsqrt_ub : √(2 * π) < 2.507 := by
    rw [Real.sqrt_lt' (by norm_num)]
    nlinarith [Real.pi_lt_d4]
  have hinv_lb : (1 / 2.507 : ℝ) < (√(2 * π))⁻¹ := by
    rw [one_div]
    exact inv_strictAnti₀ (Real.sqrt_pos.mpr (by positivity)) hsqrt_ub
  have hexp_ub : Real.exp (-((-0.75 : ℝ) ^ 2 / 2)) ≤ 2048 / 2705 := by
    have hsum := Real.sum_le_exp_of_nonneg (show (0 : ℝ) ≤ 9 / 32 by norm_num) 3
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
    norm_num at hsum
    rw [show -((-0.75 : ℝ) ^ 2 / 2) = -(9 / 32 : ℝ) by norm_num, Real.exp_neg]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  nlinarith

private lemma intersectionGap_neg_seven_tenths_neg : intersectionGap (-0.70) < 0 := by
  unfold intersectionGap
  have hcdf_neg : 1 - cdf (gaussianReal 0 1) (-0.70) = cdf (gaussianReal 0 1) 0.70 := by
    rw [cdf_gaussianReal_zero_one_neg]
    ring
  rw [hcdf_neg, cdf_gaussianReal_zero_one_eq_half_add_integral 0.70]
  have hint_ub : ∫ t in (0 : ℝ)..0.70, gaussianPDFReal 0 1 t ≤
      (7 / 10 : ℝ) * (√(2 * π))⁻¹ := by
    have hconst : ∫ _ in (0 : ℝ)..0.70, (√(2 * π))⁻¹ = (7 / 10 : ℝ) * (√(2 * π))⁻¹ := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
      norm_num
    rw [← hconst]
    have hcont_const : Continuous fun _ : ℝ ↦ (√(2 * π))⁻¹ := continuous_const
    refine intervalIntegral.integral_mono_on (by norm_num)
      (continuous_gaussianPDFReal_zero_one.intervalIntegrable 0 0.70)
      (hcont_const.intervalIntegrable 0 0.70) fun t _ ↦ ?_
    rw [gaussianPDFReal_zero_one]
    have hexp1 : Real.exp (-(t ^ 2 / 2)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    nlinarith [inv_nonneg.mpr (Real.sqrt_nonneg (2 * π))]
  have hsqrt_lb : 2.506 < √(2 * π) := by
    rw [Real.lt_sqrt (by norm_num)]
    nlinarith [Real.pi_gt_d4]
  have hinv_ub : (√(2 * π))⁻¹ < 1 / 2.506 := by
    rw [one_div]
    exact inv_strictAnti₀ (by norm_num) hsqrt_lb
  have hexp_lb : (78 / 100 : ℝ) < Real.exp (-((-0.70 : ℝ) ^ 2 / 2)) := by
    have hc := exp_neg_cube_bound (show (0 : ℝ) ≤ 0.245 by norm_num)
    rw [show -((-0.70 : ℝ) ^ 2 / 2) = -(0.245 : ℝ) by norm_num]
    linarith
  nlinarith

/-- **Section 6.7–6.8 existence, uniqueness, and localization**: there exists a unique real
solution `z*` to `1 - Φ(z*) = exp(-z*² / 2)`, and it lies strictly inside `(-0.75, -0.70)`
(`z* ≈ -0.7286`). -/
theorem existsUnique_criticalIntersectionZ :
    ∃! z : ℝ, criticalIntersectionEq z ∧ z ∈ Set.Ioo (-0.75) (-0.70) := by
  have hmem0 : (0 : ℝ) ∈ Set.Icc (intersectionGap (-0.70)) (intersectionGap (-0.75)) :=
    ⟨intersectionGap_neg_seven_tenths_neg.le, intersectionGap_neg_three_quarters_pos.le⟩
  obtain ⟨z, hz_icc, hgap0⟩ := intermediate_value_Icc' (by norm_num : (-0.75 : ℝ) ≤ -0.70)
    continuous_intersectionGap.continuousOn hmem0
  have hz_ne_left : z ≠ -0.75 := by
    intro h
    rw [h] at hgap0
    linarith [intersectionGap_neg_three_quarters_pos]
  have hz_ne_right : z ≠ -0.70 := by
    intro h
    rw [h] at hgap0
    linarith [intersectionGap_neg_seven_tenths_neg]
  have hz_ioo : z ∈ Set.Ioo (-0.75) (-0.70) :=
    ⟨lt_of_le_of_ne hz_icc.1 hz_ne_left.symm, lt_of_le_of_ne hz_icc.2 hz_ne_right⟩
  have heq : criticalIntersectionEq z := by
    rw [criticalIntersectionEq_def]
    unfold intersectionGap at hgap0
    linarith
  refine ⟨z, ⟨heq, hz_ioo⟩, ?_⟩
  intro y ⟨hy_eq, _⟩
  have hy_nonpos : y ≤ 0 := by
    by_contra hgt
    exact no_nonneg_criticalIntersectionEq (le_of_not_ge hgt) hy_eq
  have hz_nonpos : z ≤ 0 := by linarith [hz_ioo.2]
  have hy_gap : intersectionGap y = 0 := by
    unfold intersectionGap
    rw [criticalIntersectionEq_def] at hy_eq
    linarith
  rcases lt_trichotomy y z with hlt | rfl | hgt
  · have := strictAntiOn_intersectionGap_Iic hy_nonpos hz_nonpos hlt
    linarith
  · rfl
  · have := strictAntiOn_intersectionGap_Iic hz_nonpos hy_nonpos hgt
    linarith

/-- **Section 6.7–6.8 constant `z* ≈ -0.7286`**: the unique real root of
`1 - Φ(z*) = exp(-z*² / 2)`. -/
def criticalIntersectionZ : ℝ :=
  Classical.choose existsUnique_criticalIntersectionZ.exists

/-- `criticalIntersectionZ` solves `1 - Φ(z*) = exp(-z*² / 2)` and lies in `(-0.75, -0.70)`. -/
theorem criticalIntersectionZ_spec :
    criticalIntersectionEq criticalIntersectionZ ∧
      criticalIntersectionZ ∈ Set.Ioo (-0.75) (-0.70) :=
  Classical.choose_spec existsUnique_criticalIntersectionZ.exists

/-- `criticalIntersectionZ` is strictly negative (`-0.75 < z* < -0.70 < 0`). -/
theorem criticalIntersectionZ_neg : criticalIntersectionZ < 0 := by
  linarith [criticalIntersectionZ_spec.2.2]

/-- **Section 6.7–6.8 constant `k_th^* = z* √(2π) ≈ -1.83`**: the selection threshold at
`σ = √(2π)` where `β_eff = 1`. -/
def criticalIntersectionKTh : ℝ :=
  criticalIntersectionZ * criticalVolatility

/-- Definitional unfolding of `criticalIntersectionKTh`. -/
theorem criticalIntersectionKTh_def :
    criticalIntersectionKTh = criticalIntersectionZ * criticalVolatility := by
  unfold criticalIntersectionKTh
  rfl

/-- `criticalIntersectionKTh` is strictly negative (`k_th^* < 0`). -/
theorem criticalIntersectionKTh_neg : criticalIntersectionKTh < 0 := by
  rw [criticalIntersectionKTh_def]
  exact mul_neg_of_neg_of_pos criticalIntersectionZ_neg criticalVolatility_pos

/-- At `(√(2π), k_th^*)`, `β_eff(√(2π), k_th^*) = 1` (`Section 6.7` critical row). -/
@[simp]
theorem betaEff_criticalIntersection :
    betaEff criticalVolatility criticalIntersectionKTh = 1 := by
  rw [criticalIntersectionKTh_def, betaEff_at_criticalVolatility_eq_one_iff]
  exact criticalIntersectionZ_spec.1

/-- **Section 6.7 three-regime table at `σ = √(2π)`**:
- `k_th > k_th^* ↔ β_eff(√(2π), k_th) > 1` (power-law V* regime),
- `k_th = k_th^* ↔ β_eff(√(2π), k_th) = 1` (critical regime),
- `k_th < k_th^* ↔ β_eff(√(2π), k_th) < 1` (thin-tailed regime). -/
theorem one_lt_betaEff_criticalVolatility_iff (kTh : ℝ) :
    1 < betaEff criticalVolatility kTh ↔ criticalIntersectionKTh < kTh := by
  rw [← betaEff_criticalIntersection]
  exact (strictMono_betaEff_right criticalVolatility_pos).lt_iff_lt

theorem betaEff_criticalVolatility_eq_one_iff (kTh : ℝ) :
    betaEff criticalVolatility kTh = 1 ↔ kTh = criticalIntersectionKTh := by
  rw [← betaEff_criticalIntersection]
  exact (strictMono_betaEff_right criticalVolatility_pos).injective.eq_iff

theorem betaEff_criticalVolatility_lt_one_iff (kTh : ℝ) :
    betaEff criticalVolatility kTh < 1 ↔ kTh < criticalIntersectionKTh := by
  rw [← betaEff_criticalIntersection]
  exact (strictMono_betaEff_right criticalVolatility_pos).lt_iff_lt

end CriticalIntersection

/-! ### Formalization Note 2: Negative Thresholds in Section 6.4 -/

section NegativeThresholdErratum

/-- **Formalization Note 2 (Section 6.4)**: when `k_th < 0` (`σ > 0`, `w > 0`), the
conditional expectation of the rectified return `max(X, 0) / w` given survival `{X ≥ k_th w}`
equals `(σ / √(2π)) / p`, which is strictly greater than `β_eff = σ φ(k_th / σ) / p = 𝔼[X / w |
X ≥ k_th w]`. -/
theorem errata_negative_threshold_rectified_gt_betaEff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {X : Ω → ℝ} {σ w kTh : ℝ} (hσ : 0 < σ) (hw : 0 < w) (hk : kTh < 0)
    (hX : HasLaw X (gaussianReal 0 ⟨(σ * w) ^ 2, sq_nonneg (σ * w)⟩) P) :
    ∫ ω, max (X ω) 0 / w ∂(P[|{ω | kTh * w ≤ X ω}]) =
        (σ / √(2 * π)) / survivalProb σ kTh ∧
      betaEff σ kTh < ∫ ω, max (X ω) 0 / w ∂(P[|{ω | kTh * w ≤ X ω}]) := by
  have hrew : (fun ω : Ω ↦ max (X ω) 0 / w) = fun ω : Ω ↦ w⁻¹ * max (X ω) 0 := by
    ext ω
    ring
  have hneg : kTh * w < 0 := mul_neg_of_neg_of_pos hk hw
  have hdiv : (kTh * w - 0) / (σ * w) = kTh / σ := by
    field_simp [hσ.ne', hw.ne']
    ring
  have hrect : ∫ ω, max (X ω) 0 / w ∂(P[|{ω | kTh * w ≤ X ω}]) =
      (σ / √(2 * π)) / survivalProb σ kTh := by
    rw [hrew, integral_const_mul,
      condIntegral_max_zero_of_hasLaw_gaussianReal_Ici (mul_pos hσ hw) hX (kTh * w)]
    simp only [not_le.mpr hneg, ↓reduceIte, zero_mul, zero_add, sub_zero,
      gaussianPDFReal_zero_one, survivalProb_def]
    norm_num
    have hsqrt : √(2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hw.ne', hsqrt]
  refine ⟨hrect, ?_⟩
  rw [hrect, betaEff_eq_pdf_div_survival, gaussianPDFReal_zero_one, ← mul_div_assoc]
  have hp : 0 < survivalProb σ kTh := survivalProb_pos σ kTh
  have hz_ne : kTh / σ ≠ 0 := div_ne_zero hk.ne hσ.ne'
  have hexp_lt : Real.exp (-((kTh / σ) ^ 2 / 2)) < 1 := by
    rw [Real.exp_lt_one_iff]
    have hsq : 0 < (kTh / σ) ^ 2 := sq_pos_of_ne_zero hz_ne
    linarith
  have hsqrt_pos : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  have hnum : σ * ((√(2 * π))⁻¹ * Real.exp (-((kTh / σ) ^ 2 / 2))) < σ / √(2 * π) := by
    rw [div_eq_mul_inv]
    exact mul_lt_mul_of_pos_left
      (mul_lt_of_lt_one_right (inv_pos.mpr hsqrt_pos) hexp_lt) hσ
  exact div_lt_div_of_pos_right hnum hp

end NegativeThresholdErratum

/-! ### Section 7.1: Two-Regime ATV Simulation Dynamics -/

section ATVSimulation

/-- **Section 7.1**: state `(wealth, inHighRisk)` of a participant in the two-regime ATV
(At-The-Value) simulation (`simulate_atv_model` in `main.tex` lines 1030–1048). -/
structure ATVState where
  /-- Current wealth `w`. -/
  wealth : ℝ
  /-- Whether the participant remains in the high-risk game (`True`) or has dropped out to the
  safe alternative (`False`). -/
  inHighRisk : Bool

/-- **Section 7.1 single-period transition**: given standardized Gaussian shocks `(zHigh, zLow)`,
high-risk volatility `σ`, safe-alternative volatility `σLow`, and survival multiplier `kTh`,
updates `(wealth, inHighRisk)` identically to `simulate_atv_model`. -/
def atvStep (σ σLow kTh : ℝ) (s : ATVState) (zHigh zLow : ℝ) : ATVState :=
  let payoffHigh := max (zHigh * σ * s.wealth) 0
  let payoffLow := max (s.wealth * (1 + zLow * σLow)) 0
  let dropout := s.inHighRisk && decide (payoffHigh < kTh * s.wealth)
  { wealth := if s.inHighRisk then payoffHigh else payoffLow
    inHighRisk := s.inHighRisk && !dropout }

/-- Multi-period execution of `atvStep` over `T` steps given shock sequences `(zHigh, zLow)`. -/
def atvRun (σ σLow kTh : ℝ) (s₀ : ATVState) (zHigh zLow : ℕ → ℝ) : ℕ → ATVState
  | 0 => s₀
  | n + 1 => atvStep σ σLow kTh (atvRun σ σLow kTh s₀ zHigh zLow n) (zHigh n) (zLow n)

private lemma atvStep_of_inHighRisk_false (σ σLow kTh : ℝ) {s : ATVState}
    (hs : s.inHighRisk = false) (zHigh zLow : ℝ) :
    (atvStep σ σLow kTh s zHigh zLow).inHighRisk = false := by
  unfold atvStep
  simp [hs]

/-- **Section 7.1 absorbing safe regime**: once `inHighRisk = false`, the participant never
re-enters the high-risk game. -/
theorem atvRun_absorbing_safe (σ σLow kTh : ℝ) (s₀ : ATVState) (zHigh zLow : ℕ → ℝ)
    (h0 : s₀.inHighRisk = false) (n : ℕ) :
    (atvRun σ σLow kTh s₀ zHigh zLow n).inHighRisk = false := by
  induction n with
  | zero =>
    unfold atvRun
    exact h0
  | succ k ih =>
    conv_lhs => unfold atvRun
    exact atvStep_of_inHighRisk_false σ σLow kTh ih (zHigh k) (zLow k)

/-- **Section 7.1 single-step survival characterization**: for a participant in the high-risk
regime (`s.inHighRisk = true`) with positive wealth (`s.wealth > 0`), `σ > 0`, and `kTh > 0`,
survival to the next step (`inHighRisk = true`) holds if and only if `kTh / σ ≤ zHigh`. -/
theorem atvStep_inHighRisk_iff {σ σLow kTh : ℝ} (hσ : 0 < σ) (hk : 0 < kTh) {s : ATVState}
    (hs : s.inHighRisk = true) (hw : 0 < s.wealth) (zHigh zLow : ℝ) :
    (atvStep σ σLow kTh s zHigh zLow).inHighRisk = true ↔ kTh / σ ≤ zHigh := by
  unfold atvStep
  simp only [hs, Bool.true_and, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
  constructor
  · intro hmax
    rcases le_max_iff.mp hmax with h1 | h2
    · exact (div_le_iff₀ hσ).mpr (by nlinarith)
    · exfalso
      linarith [mul_pos hk hw]
  · intro hz
    have hmul : kTh * s.wealth ≤ zHigh * σ * s.wealth := by
      have h1 : kTh ≤ zHigh * σ := (div_le_iff₀ hσ).mp hz
      nlinarith
    exact hmul.trans (le_max_left _ _)

private lemma atvRun_wealth_pos_of_inHighRisk {σ σLow kTh w₀ : ℝ}
    (hσ : 0 < σ) (hk : 0 < kTh) (hw₀ : 0 < w₀) (zHigh zLow : ℕ → ℝ) (n : ℕ)
    (hhr : (atvRun σ σLow kTh ⟨w₀, true⟩ zHigh zLow n).inHighRisk = true) :
    0 < (atvRun σ σLow kTh ⟨w₀, true⟩ zHigh zLow n).wealth := by
  induction n with
  | zero =>
    unfold atvRun
    exact hw₀
  | succ k ih =>
    conv_lhs at hhr => unfold atvRun
    have hprev_hr : (atvRun σ σLow kTh ⟨w₀, true⟩ zHigh zLow k).inHighRisk = true := by
      cases h : (atvRun σ σLow kTh ⟨w₀, true⟩ zHigh zLow k).inHighRisk
      · rw [atvStep_of_inHighRisk_false σ σLow kTh h] at hhr
        exact absurd hhr Bool.false_ne_true
      · rfl
    have hprev_w : 0 < (atvRun σ σLow kTh ⟨w₀, true⟩ zHigh zLow k).wealth := ih hprev_hr
    have hk_cond : kTh / σ ≤ zHigh k :=
      (atvStep_inHighRisk_iff hσ hk hprev_hr hprev_w (zHigh k) (zLow k)).mp hhr
    conv_rhs => unfold atvRun
    unfold atvStep
    simp only [hprev_hr, ↓reduceIte]
    have hz_pos : 0 < zHigh k := (div_pos hk hσ).trans_le hk_cond
    exact lt_max_of_lt_left (mul_pos (mul_pos hz_pos hσ) hprev_w)

private lemma atvRun_inHighRisk_and_wealth_pos_iff {σ σLow kTh w₀ : ℝ}
    (hσ : 0 < σ) (hk : 0 < kTh) (hw₀ : 0 < w₀) (zHigh zLow : ℕ → ℝ) (n : ℕ) :
    ((atvRun σ σLow kTh ⟨w₀, true⟩ zHigh zLow n).inHighRisk = true ∧
      0 < (atvRun σ σLow kTh ⟨w₀, true⟩ zHigh zLow n).wealth) ↔
    (∀ i ∈ Finset.range n, kTh / σ ≤ zHigh i) := by
  induction n with
  | zero =>
    unfold atvRun
    simp [hw₀]
  | succ k ih =>
    conv_lhs => unfold atvRun
    constructor
    · rintro ⟨hhr_succ, _⟩
      have hprev_hr : (atvRun σ σLow kTh ⟨w₀, true⟩ zHigh zLow k).inHighRisk = true := by
        cases h : (atvRun σ σLow kTh ⟨w₀, true⟩ zHigh zLow k).inHighRisk
        · rw [atvStep_of_inHighRisk_false σ σLow kTh h] at hhr_succ
          exact absurd hhr_succ Bool.false_ne_true
        · rfl
      have hprev_w : 0 < (atvRun σ σLow kTh ⟨w₀, true⟩ zHigh zLow k).wealth :=
        atvRun_wealth_pos_of_inHighRisk hσ hk hw₀ zHigh zLow k hprev_hr
      have hk_cond : kTh / σ ≤ zHigh k :=
        (atvStep_inHighRisk_iff hσ hk hprev_hr hprev_w (zHigh k) (zLow k)).mp hhr_succ
      have hprev_all := ih.mp ⟨hprev_hr, hprev_w⟩
      intro i hi
      rw [Finset.mem_range_succ_iff] at hi
      rcases lt_or_eq_of_le hi with hlt | rfl
      · exact hprev_all i (Finset.mem_range.mpr hlt)
      · exact hk_cond
    · intro hall
      have hall_k : ∀ i ∈ Finset.range k, kTh / σ ≤ zHigh i := fun i hi ↦
        hall i (Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hi)))
      obtain ⟨hprev_hr, hprev_w⟩ := ih.mpr hall_k
      have hk_cond : kTh / σ ≤ zHigh k := hall k (Finset.self_mem_range_succ k)
      have hhr_succ :=
        (atvStep_inHighRisk_iff (σLow := σLow) hσ hk hprev_hr hprev_w (zHigh k) (zLow k)).mpr
          hk_cond
      refine ⟨hhr_succ, ?_⟩
      unfold atvStep
      simp only [hprev_hr, ↓reduceIte]
      have hz_pos : 0 < zHigh k := (div_pos hk hσ).trans_le hk_cond
      exact lt_max_of_lt_left (mul_pos (mul_pos hz_pos hσ) hprev_w)

/-- **Section 7.1 multi-period survival probability**: starting from `w₀ > 0` in the high-risk
regime with `kTh > 0` and `σ > 0`, under independent standard normal shock sequences `zHigh`,
the probability of staying in the high-risk regime after `T` steps is `(survivalProb σ kTh) ^ T`. -/
theorem measureReal_atvRun_survive_stages {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {zHigh zLow : ℕ → Ω → ℝ}
    (hZ : ∀ i : ℕ, HasLaw (zHigh i) (gaussianReal 0 1) P) (hind : iIndepFun zHigh P)
    {σ σLow kTh w₀ : ℝ} (hσ : 0 < σ) (hk : 0 < kTh) (hw₀ : 0 < w₀) (T : ℕ) :
    P.real {ω | (atvRun σ σLow kTh ⟨w₀, true⟩ (fun i ↦ zHigh i ω) (fun i ↦ zLow i ω) T).inHighRisk =
      true} = (survivalProb σ kTh) ^ T := by
  have hevent : {ω | (atvRun σ σLow kTh ⟨w₀, true⟩
        (fun i ↦ zHigh i ω) (fun i ↦ zLow i ω) T).inHighRisk = true} =
      {ω | ∀ i ∈ Finset.range T, kTh / σ ≤ zHigh i ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro hhr
      exact (atvRun_inHighRisk_and_wealth_pos_iff hσ hk hw₀ _ _ T).mp
        ⟨hhr, atvRun_wealth_pos_of_inHighRisk hσ hk hw₀ _ _ T hhr⟩
    · intro hall
      exact ((atvRun_inHighRisk_and_wealth_pos_iff hσ hk hw₀ _ _ T).mpr hall).1
  rw [hevent, measureReal_survive_stages hZ hind σ kTh T]

end ATVSimulation

/-! ### Section 8.3: Time to Criticality -/

section TimeToCriticality

/-- **Section 8.3**: unconditional time to criticality `T* = 2π / σ²` for annualized volatility
`σ`. -/
def timeToCritUncond (σ : ℝ) : ℝ := 2 * π / σ ^ 2

/-- Definitional unfolding of `timeToCritUncond`. -/
theorem timeToCritUncond_def (σ : ℝ) : timeToCritUncond σ = 2 * π / σ ^ 2 := by
  unfold timeToCritUncond
  rfl

/-- **Section 8.3**: threshold time to criticality `T_th^* = (π / 2) / σ²` for annualized
volatility `σ`. -/
def timeToCritThreshold (σ : ℝ) : ℝ := (π / 2) / σ ^ 2

/-- Definitional unfolding of `timeToCritThreshold`. -/
theorem timeToCritThreshold_def (σ : ℝ) : timeToCritThreshold σ = (π / 2) / σ ^ 2 := by
  unfold timeToCritThreshold
  rfl

/-- For `σ > 0`, `σ * √(T*) = √(2π) = σ*`. -/
theorem sigma_mul_sqrt_timeToCritUncond {σ : ℝ} (hσ : 0 < σ) :
    σ * √(timeToCritUncond σ) = criticalVolatility := by
  rw [timeToCritUncond_def, criticalVolatility_def, Real.sqrt_div (by positivity),
    Real.sqrt_sq hσ.le]
  field_simp [hσ.ne']

/-- For `σ > 0`, `σ * √(T_th^*) = √(π / 2) = σ_th^*`. -/
theorem sigma_mul_sqrt_timeToCritThreshold {σ : ℝ} (hσ : 0 < σ) :
    σ * √(timeToCritThreshold σ) = criticalVolatilityThreshold := by
  rw [timeToCritThreshold_def, criticalVolatilityThreshold_def, Real.sqrt_div (by positivity),
    Real.sqrt_sq hσ.le]
  field_simp [hσ.ne']

/-- **Section 8.3 four-fold acceleration**: `T* = 4 * T_th^*` for every `σ : ℝ`. -/
theorem timeToCritUncond_eq_four_mul (σ : ℝ) :
    timeToCritUncond σ = 4 * timeToCritThreshold σ := by
  rw [timeToCritUncond_def, timeToCritThreshold_def]
  ring

end TimeToCriticality

/-! ### Intended-Domain Joint Non-Vacuity Witness -/

section NonVacuity

/-- **Joint Non-Vacuity Witness**: on the canonical infinite product space of i.i.d. standard
Gaussian shocks `P = Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)` with concrete supercritical
simulation parameters (`σ = 3`, `k_th = 2.5`, `w = 20000`, `T = 15`), all hypotheses of the
multi-stage survival theorem, conditional growth identity, and Pareto tail equivalence hold
jointly and non-trivially. -/
theorem vStarProcess_joint_nonvacuity_on_infinitePi :
    let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ gaussianReal 0 1)
    let Z : ℕ → (ℕ → ℝ) → ℝ := fun i ω ↦ ω i
    let X₀ : (ℕ → ℝ) → ℝ := fun ω ↦ (3 * 20000) * Z 0 ω
    (∀ i : ℕ, HasLaw (Z i) (gaussianReal 0 1) P) ∧
      iIndepFun Z P ∧
      P.real {ω | ∀ i ∈ Finset.range 15, (2.5 : ℝ) / 3 ≤ Z i ω} =
        (survivalProb 3 2.5) ^ 15 ∧
      ∫ ω, max (X₀ ω) 0 / 20000 ∂(P[|{ω | (2.5 : ℝ) * 20000 ≤ X₀ ω}]) =
        betaEff 3 2.5 ∧
      1 < betaEff 3 2.5 ∧
      0 < vStarExponent 3 2.5 ∧
      vStarTailProb 3 2.5 10 = 1 - cdf (paretoMeasure 1 (vStarExponent 3 2.5)) 10 := by
  intro P Z X₀
  have hZ : ∀ i : ℕ, HasLaw (Z i) (gaussianReal 0 1) P := fun i ↦
    { aemeasurable := (measurable_pi_apply i).aemeasurable
      map_eq := Measure.infinitePi_map_eval (fun _ : ℕ ↦ gaussianReal 0 1) i }
  have hind : iIndepFun Z P :=
    iIndepFun_infinitePi (X := fun _ (x : ℝ) ↦ x) (fun _ ↦ measurable_id)
  have hX₀ : HasLaw X₀ (gaussianReal 0 ⟨(3 * 20000 : ℝ) ^ 2, sq_nonneg _⟩) P := by
    have hmap : P.map X₀ =
        ((gaussianReal (0 : ℝ) 1).map (fun x : ℝ ↦ (3 * 20000 : ℝ) * x)) := by
      have hcomp : X₀ = (fun x : ℝ ↦ (3 * 20000 : ℝ) * x) ∘ Z 0 := rfl
      have hm1 : Measurable (fun x : ℝ ↦ (3 * 20000 : ℝ) * x) := by fun_prop
      have hm2 : Measurable (Z 0) := measurable_pi_apply 0
      rw [hcomp, ← Measure.map_map hm1 hm2, (hZ 0).map_eq]
    refine { aemeasurable := (by fun_prop : Measurable X₀).aemeasurable, map_eq := ?_ }
    rw [hmap, gaussianReal_map_const_mul]
    congr 1
    · norm_num
    · exact mul_one _
  have hβ : 1 < betaEff 3 2.5 :=
    one_lt_betaEff_of_one_le_threshold (by norm_num) (by norm_num)
  refine ⟨hZ, hind,
    measureReal_survive_stages hZ hind 3 2.5 15,
    condIntegral_rectified_div_wealth_eq_betaEff_of_nonneg (by norm_num) (by norm_num)
      (by norm_num) hX₀,
    hβ,
    vStarExponent_pos hβ,
    vStarTailProb_eq_pareto_survival hβ (by norm_num)⟩

end NonVacuity

end Papers.arxiv_2601_01269
