module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Sushil Pandit, "On the pre-Schwarzian norm
estimate of special close-to-convex harmonic mappings", arXiv:2606.19022 (v1),
https://arxiv.org/abs/2606.19022. Original paper copyright (c) 2026 Sushil Pandit, licensed under
Creative Commons Attribution 4.0 International (CC BY 4.0,
https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5; see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied. See
Papers/arxiv-2606.19022/README.md. -/

public import Mathlib.Analysis.SpecialFunctions.OrdinaryHypergeometric
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2606_19022.Defs

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.Analysis.Complex.Conformal.Moebius
import TauCeti.Analysis.Complex.Conformal.SchwarzPick.Basic

/-!
# Distortion and Growth Estimates on the Special Harmonic Class $\mathcal{H}_c$

This module formalizes the analytic and co-analytic distortion estimates, finite Schwarz--Pick
dilatation modulus bounds, radial and supremum sharpness witnesses, and sharp co-analytic growth
theorems (in master integral, Gauss hypergeometric, and algebraic closed forms) for the special
close-to-convex harmonic class $\mathcal{H}_c$ (`-1 / 2 ≤ c ≤ 0`) in Section 2 of Sushil Pandit,
*"On the pre-Schwarzian norm estimate of special close-to-convex harmonic mappings"*
(`arXiv:2606.19022v1`).

## Main declarations

* `Papers.arxiv_2606_19022.IsConvexOfOrder.norm_deriv_bounds`,
  `Papers.arxiv_2606_19022.IsConvexOfOrder.le_norm_deriv`,
  `Papers.arxiv_2606_19022.IsConvexOfOrder.norm_deriv_le`: sharp two-sided derivative distortion
  bounds $(1 + |z|)^{-2(1 - c)} \le |h'(z)| \le (1 - |z|)^{-2(1 - c)}$ on $\mathcal{A}_c$.
* `Papers.arxiv_2606_19022.norm_mapsTo_ball_bounds`,
  `Papers.arxiv_2606_19022.le_norm_mapsTo_ball`, `Papers.arxiv_2606_19022.norm_mapsTo_ball_le`,
  `Papers.arxiv_2606_19022.extremalDistortionDilatation`,
  `Papers.arxiv_2606_19022.extremalDistortionHarmonic`,
  `Papers.arxiv_2606_19022.norm_extremalDistortionDilatation_bounds`,
  `Papers.arxiv_2606_19022.isSpecialCloseToConvexHarmonic_extremalDistortionHarmonic`: finite
  Schwarz--Pick modulus bounds and the extremal Möbius harmonic family in $\mathcal{H}_c$.
* `Papers.arxiv_2606_19022.IsSpecialCloseToConvexHarmonic.distortion_bounds`,
  `Papers.arxiv_2606_19022.IsSpecialCloseToConvexHarmonic.le_norm_deriv_analyticPart`,
  `Papers.arxiv_2606_19022.IsSpecialCloseToConvexHarmonic.norm_deriv_analyticPart_le`,
  `IsSpecialCloseToConvexHarmonic.norm_deriv_coanalyticPart_dilatation_bounds`,
  `Papers.arxiv_2606_19022.IsSpecialCloseToConvexHarmonic.norm_deriv_coanalyticPart_lt_one_div`,
  `Papers.arxiv_2606_19022.IsSpecialCloseToConvexHarmonic.norm_deriv_coanalyticPart_le`,
  `Papers.arxiv_2606_19022.norm_deriv_analyticPart_extremalDistortionHarmonic_ofReal`,
  `Papers.arxiv_2606_19022.norm_deriv_analyticPart_extremalDistortionHarmonic_neg_ofReal`,
  `Papers.arxiv_2606_19022.deriv_coanalyticPart_extremalDistortionHarmonic_neg`,
  `Papers.arxiv_2606_19022.sSup_norm_deriv_coanalyticPart_eq`: sharp distortion bounds and
  attainment on $\mathcal{H}_c$.
* `Papers.arxiv_2606_19022.coanalyticGrowthIntegrand`,
  `Papers.arxiv_2606_19022.intervalIntegrable_coanalyticGrowthIntegrand`,
  `Papers.arxiv_2606_19022.IsSpecialCloseToConvexHarmonic.norm_coanalyticPart_le_integral`,
  `Papers.arxiv_2606_19022.norm_coanalyticPart_extremalDistortionHarmonic_ofReal`: master sharp
  integral growth theorem for $|g(z)|$ across all $c \in [-1/2, 0]$ and
  $\alpha = |\omega_f(0)| \in [0, 1)$.
* `Papers.arxiv_2606_19022.mul_deriv_add_ordinaryHypergeometric_one`,
  `Papers.arxiv_2606_19022.integral_coanalyticGrowthIntegrand_eq_hypergeometric`,
  `Papers.arxiv_2606_19022.IsSpecialCloseToConvexHarmonic.norm_coanalyticPart_le_hypergeometric`,
  `IsSpecialCloseToConvexHarmonic.norm_coanalyticPart_le_hypergeometric_of_eq`,
  `Papers.arxiv_2606_19022.norm_coanalyticPart_extremalDistortionHarmonic_eq_hypergeometric`: Gauss
  hypergeometric closed form for $c \in (-1/2, 0)$ and $\omega_f(0) \neq 0$.
* `Papers.arxiv_2606_19022.integral_coanalyticGrowthIntegrand_zero_eq`,
  `IsSpecialCloseToConvexHarmonic.norm_coanalyticPart_le_of_dilatation_zero`,
  `IsSpecialCloseToConvexHarmonic.norm_coanalyticPart_le_norm_of_dilatation_zero`,
  `Papers.arxiv_2606_19022.norm_coanalyticPart_extremalDistortionHarmonic_zero_eq`: repaired
  algebraic closed form for $\omega_f(0) = 0$ and $c \in [-1/2, 0)$.
* `Papers.arxiv_2606_19022.counterexample_unclamped_dilatation_lower_bound`,
  `Papers.arxiv_2606_19022.counterexample_unparenthesized_coanalytic_distortion`,
  `Papers.arxiv_2606_19022.counterexample_general_harmonic_analytic_distortion`,
  `Papers.arxiv_2606_19022.counterexample_printed_growth_dilatation_zero`,
  `Papers.arxiv_2606_19022.exp_sub_norm_coanalyticPart_extremalDistortionHarmonic_zero`,
  `three_tenths_lt_norm_coanalyticPart_extremalDistortionHarmonic_zero_half`,
  `Papers.arxiv_2606_19022.ascPochhammer_two_mul_neg_half_eq_zero`: discrepancy and boundary
  witnesses.

## Source correspondence

In `8th.tex` (Section 2, lines 326--409):
* `\label{p840}` (lines 335--347): `Papers.arxiv_2606_19022.IsConvexOfOrder.norm_deriv_bounds`,
  `Papers.arxiv_2606_19022.IsConvexOfOrder.le_norm_deriv`,
  `Papers.arxiv_2606_19022.IsConvexOfOrder.norm_deriv_le`.
* `\label{p850}` (line 350): `Papers.arxiv_2606_19022.norm_mapsTo_ball_bounds`,
  `Papers.arxiv_2606_19022.le_norm_mapsTo_ball`, `Papers.arxiv_2606_19022.norm_mapsTo_ball_le`,
  `Papers.arxiv_2606_19022.extremalDistortionDilatation`,
  `Papers.arxiv_2606_19022.differentiableOn_extremalDistortionDilatation`,
  `Papers.arxiv_2606_19022.mapsTo_extremalDistortionDilatation`,
  `Papers.arxiv_2606_19022.norm_extremalDistortionDilatation_bounds`,
  `Papers.arxiv_2606_19022.counterexample_unclamped_dilatation_lower_bound`.
* `\label{p870}` (Theorem 2.3, lines 328--365):
  `Papers.arxiv_2606_19022.extremalDistortionHarmonic`,
  `Papers.arxiv_2606_19022.isSpecialCloseToConvexHarmonic_extremalDistortionHarmonic`,
  `Papers.arxiv_2606_19022.IsSpecialCloseToConvexHarmonic.distortion_bounds`,
  `Papers.arxiv_2606_19022.IsSpecialCloseToConvexHarmonic.le_norm_deriv_analyticPart`,
  `Papers.arxiv_2606_19022.IsSpecialCloseToConvexHarmonic.norm_deriv_analyticPart_le`,
  `IsSpecialCloseToConvexHarmonic.norm_deriv_coanalyticPart_dilatation_bounds`,
  `Papers.arxiv_2606_19022.IsSpecialCloseToConvexHarmonic.norm_deriv_coanalyticPart_lt_one_div`,
  `Papers.arxiv_2606_19022.IsSpecialCloseToConvexHarmonic.norm_deriv_coanalyticPart_le`,
  `Papers.arxiv_2606_19022.norm_deriv_analyticPart_extremalDistortionHarmonic_ofReal`,
  `Papers.arxiv_2606_19022.norm_deriv_analyticPart_extremalDistortionHarmonic_neg_ofReal`,
  `Papers.arxiv_2606_19022.deriv_coanalyticPart_extremalDistortionHarmonic_neg`,
  `Papers.arxiv_2606_19022.sSup_norm_deriv_coanalyticPart_eq`,
  `Papers.arxiv_2606_19022.counterexample_unparenthesized_coanalytic_distortion`,
  `Papers.arxiv_2606_19022.counterexample_general_harmonic_analytic_distortion`.
* `\label{p900}` (lines 367--373): `mul_deriv_add_ordinaryHypergeometric_one`,
  `Papers.arxiv_2606_19022.ascPochhammer_two_mul_neg_half_eq_zero`.
* `\label{log-000200}` (Theorem 2.4, lines 377--408):
  `Papers.arxiv_2606_19022.coanalyticGrowthIntegrand`,
  `Papers.arxiv_2606_19022.intervalIntegrable_coanalyticGrowthIntegrand`,
  `Papers.arxiv_2606_19022.IsSpecialCloseToConvexHarmonic.norm_coanalyticPart_le_integral`,
  `Papers.arxiv_2606_19022.norm_coanalyticPart_extremalDistortionHarmonic_ofReal`,
  `Papers.arxiv_2606_19022.integral_coanalyticGrowthIntegrand_eq_hypergeometric`,
  `Papers.arxiv_2606_19022.IsSpecialCloseToConvexHarmonic.norm_coanalyticPart_le_hypergeometric`,
  `IsSpecialCloseToConvexHarmonic.norm_coanalyticPart_le_hypergeometric_of_eq`,
  `Papers.arxiv_2606_19022.norm_coanalyticPart_extremalDistortionHarmonic_eq_hypergeometric`,
  `Papers.arxiv_2606_19022.integral_coanalyticGrowthIntegrand_zero_eq`,
  `IsSpecialCloseToConvexHarmonic.norm_coanalyticPart_le_of_dilatation_zero`,
  `IsSpecialCloseToConvexHarmonic.norm_coanalyticPart_le_norm_of_dilatation_zero`,
  `Papers.arxiv_2606_19022.norm_coanalyticPart_extremalDistortionHarmonic_zero_eq`,
  `Papers.arxiv_2606_19022.counterexample_printed_growth_dilatation_zero`,
  `Papers.arxiv_2606_19022.exp_sub_norm_coanalyticPart_extremalDistortionHarmonic_zero`,
  `three_tenths_lt_norm_coanalyticPart_extremalDistortionHarmonic_zero_half`.
-/

public section

namespace Papers.arxiv_2606_19022

open Complex Filter Finset MeasureTheory Metric Polynomial Set
open scoped ComplexConjugate Topology

/-! ### Analytic distortion bounds on $\mathcal{A}_c$ -/

section AnalyticDistortion

private lemma exists_holomorphic_log_deriv_of_isConvexOfOrder {c : ℝ} {h : ℂ → ℂ}
    (hh : IsConvexOfOrder c h) :
    ∃ L : ℂ → ℂ, L 0 = 0 ∧
      (∀ w ∈ ball (0 : ℂ) 1, HasDerivAt L (deriv (deriv h) w / deriv h w) w) ∧
      ∀ w ∈ ball (0 : ℂ) 1, Complex.exp (L w) = deriv h w := by
  have hh1 : DifferentiableOn ℂ (deriv h) (ball (0 : ℂ) 1) :=
    hh.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball
  have hq : DifferentiableOn ℂ (fun w ↦ deriv (deriv h) w / deriv h w) (ball (0 : ℂ) 1) :=
    (hh1.deriv isOpen_ball).div hh1 fun _ hw ↦ hh.deriv_ne_zero hw
  obtain ⟨L₀, hL₀⟩ := hq.isExactOn_ball
  let L : ℂ → ℂ := fun w ↦ L₀ w - L₀ 0
  have hL0 : L 0 = 0 := sub_self (L₀ 0)
  have hL_deriv : ∀ w ∈ ball (0 : ℂ) 1, HasDerivAt L (deriv (deriv h) w / deriv h w) w :=
    fun w hw ↦ (hL₀ w hw).sub_const (L₀ 0)
  refine ⟨L, hL0, hL_deriv, fun w hw ↦ ?_⟩
  let G : ℂ → ℂ := fun ζ ↦ deriv h ζ * Complex.exp (-L ζ)
  have hG_deriv : ∀ ζ ∈ ball (0 : ℂ) 1, HasDerivAt G 0 ζ := fun ζ hζ ↦ by
    have hd1 := (hh1.differentiableAt (isOpen_ball.mem_nhds hζ)).hasDerivAt
    refine (hd1.mul (hL_deriv ζ hζ).neg.cexp).congr_deriv ?_
    have hne : deriv h ζ ≠ 0 := hh.deriv_ne_zero hζ
    field_simp [hne]; ring
  have hconst : G w = G 0 := isOpen_ball.is_const_of_deriv_eq_zero
    (convex_ball (0 : ℂ) 1).isPreconnected
    (fun ζ hζ ↦ (hG_deriv ζ hζ).differentiableAt.differentiableWithinAt)
    (fun ζ hζ ↦ (hG_deriv ζ hζ).deriv) hw (mem_ball_self one_pos)
  have hmul : deriv h w * Complex.exp (-L w) = 1 :=
    hconst.trans (by simp [G, hL0, hh.isNormalizedAnalytic.deriv_zero])
  calc
    Complex.exp (L w) = (deriv h w * Complex.exp (-L w)) * Complex.exp (L w) := by
      rw [hmul, one_mul]
    _ = deriv h w * Complex.exp (-L w + L w) := by rw [mul_assoc, ← Complex.exp_add]
    _ = deriv h w := by simp

private lemma re_mul_deriv_deriv_div_bounds_of_isConvexOfOrder {c : ℝ} {h : ℂ → ℂ}
    (hh : IsConvexOfOrder c h) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    -2 * (1 - c) * ‖w‖ / (1 + ‖w‖) ≤ (w * deriv (deriv h) w / deriv h w).re ∧
      (w * deriv (deriv h) w / deriv h w).re ≤ 2 * (1 - c) * ‖w‖ / (1 - ‖w‖) := by
  have h1mc : 0 < 1 - c := sub_pos.mpr hh.lt_one
  have hw_norm : ‖w‖ < 1 := mem_ball_zero_iff.mp hw
  have h1pw : 0 < 1 + ‖w‖ := by linarith [norm_nonneg w]
  have h1mw : 0 < 1 - ‖w‖ := sub_pos.mpr hw_norm
  have hh1 : DifferentiableOn ℂ (deriv h) (ball (0 : ℂ) 1) :=
    hh.isNormalizedAnalytic.differentiableOn.deriv isOpen_ball
  have hq : DifferentiableOn ℂ (fun ζ ↦ deriv (deriv h) ζ / deriv h ζ) (ball (0 : ℂ) 1) :=
    (hh1.deriv isOpen_ball).div hh1 fun _ hζ ↦ hh.deriv_ne_zero hζ
  let p : ℂ → ℂ := fun ζ ↦
    (1 + ζ * (deriv (deriv h) ζ / deriv h ζ) - (c : ℂ)) / ((1 - c : ℝ) : ℂ)
  have hp_cara : IsCaratheodoryOnDisc p := by
    rw [isCaratheodoryOnDisc_iff]
    refine ⟨(((differentiableOn_const 1).add (differentiableOn_id.mul hq)).sub
      (differentiableOn_const (c : ℂ))).div_const _, fun ζ hζ ↦ ?_⟩
    have hgt := hh.re_one_add_mul_deriv_div_gt hζ
    rw [mul_div_assoc] at hgt
    dsimp only [p]
    rw [div_ofReal_re, sub_re, ofReal_re]
    exact div_nonneg (sub_nonneg.mpr hgt.le) h1mc.le
  have hp0_re : (p 0).re = 1 := by
    have hne : ((1 - c : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.mpr h1mc.ne'
    have hp0 : p 0 = 1 := by
      dsimp only [p]
      rw [zero_mul, add_zero, show (1 : ℂ) - (c : ℂ) = ((1 - c : ℝ) : ℂ) by push_cast; ring,
        div_self hne]
    rw [hp0, one_re]
  have hlo := hp_cara.re_zero_mul_one_sub_div_one_add_le_re hw
  have hhi := hp_cara.re_le_re_zero_mul_one_add_div_one_sub hw
  rw [hp0_re, one_mul] at hlo hhi
  have hpw_re : (p w).re = (1 + (w * deriv (deriv h) w / deriv h w).re - c) / (1 - c) := by
    dsimp only [p]
    rw [← mul_div_assoc, div_ofReal_re, sub_re, add_re, one_re, ofReal_re]
  rw [hpw_re, le_div_iff₀ h1mc] at hlo
  rw [hpw_re, div_le_iff₀ h1mc] at hhi
  refine ⟨?_, ?_⟩
  · have hid : (1 - ‖w‖) / (1 + ‖w‖) * (1 - c) - (1 - c) = -2 * (1 - c) * ‖w‖ / (1 + ‖w‖) := by
      have hne := h1pw.ne'; field_simp; ring
    linarith
  · have hid : (1 + ‖w‖) / (1 - ‖w‖) * (1 - c) - (1 - c) = 2 * (1 - c) * ‖w‖ / (1 - ‖w‖) := by
      have hne := h1mw.ne'; field_simp; ring
    linarith

private lemma sub_zero_le_of_hasDerivAt_nonneg {ψ ψ' : ℝ → ℝ} {r : ℝ} (hr : 0 ≤ r)
    (h0 : ψ 0 = 0) (hd : ∀ t ∈ Icc (0 : ℝ) r, HasDerivAt ψ (ψ' t) t)
    (hnn : ∀ t ∈ Ioo (0 : ℝ) r, 0 ≤ ψ' t) : 0 ≤ ψ r := by
  have hmono : MonotoneOn ψ (Icc (0 : ℝ) r) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) r)
      (fun t ht ↦ (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    rw [(hd t ⟨ht.1.le, ht.2.le⟩).deriv]
    exact hnn t ht
  simpa [h0] using hmono ⟨le_rfl, hr⟩ ⟨hr, le_rfl⟩ hr

/-- **Sharp analytic derivative distortion bounds on $\mathcal{A}_c$.** For every function `h`
convex of real order `c` (`Complex.IsConvexOfOrder c h`) and every `z ∈ Metric.ball (0 : ℂ) 1`,
$$\frac{1}{(1 + \|z\|)^{2(1 - c)}} \le \|h'(z)\| \le \frac{1}{(1 - \|z\|)^{2(1 - c)}}.$$ -/
theorem IsConvexOfOrder.norm_deriv_bounds {c : ℝ} {h : ℂ → ℂ} (hh : IsConvexOfOrder c h)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 / (1 + ‖z‖) ^ (2 * (1 - c)) ≤ ‖deriv h z‖ ∧
      ‖deriv h z‖ ≤ 1 / (1 - ‖z‖) ^ (2 * (1 - c)) := by
  by_cases hz0 : z = 0
  · subst hz0; simp [hh.isNormalizedAnalytic.deriv_zero]
  obtain ⟨L, hL0, hL_deriv, hL_exp⟩ := exists_holomorphic_log_deriv_of_isConvexOfOrder hh
  let r : ℝ := ‖z‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hz0
  have hr_lt : r < 1 := mem_ball_zero_iff.mp hz
  let u : ℂ := z / (r : ℂ)
  have hr_ne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr_pos.ne'
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_of_nonneg hr_pos.le]; exact div_self hr_pos.ne'
  have hru : (r : ℂ) * u = z := mul_div_cancel₀ z hr_ne
  have htu_mem : ∀ t ∈ Icc (0 : ℝ) r, (t : ℂ) * u ∈ ball (0 : ℂ) 1 := fun t ht ↦ by
    rw [mem_ball_zero_iff, norm_mul, hu_norm, mul_one, Complex.norm_of_nonneg ht.1]
    exact ht.2.trans_lt hr_lt
  let φ : ℝ → ℝ := fun t ↦ (L ((t : ℂ) * u)).re
  let φ' : ℝ → ℝ := fun t ↦ (u * (deriv (deriv h) ((t : ℂ) * u) / deriv h ((t : ℂ) * u))).re
  have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) r, HasDerivAt φ (φ' t) t := fun t ht ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * u) u t := by
      simpa using (ofRealCLM.hasDerivAt (x := t)).mul_const u
    have hcomp : HasDerivAt (fun s : ℝ ↦ L ((s : ℂ) * u))
        (u • (deriv (deriv h) ((t : ℂ) * u) / deriv h ((t : ℂ) * u))) t :=
      (hL_deriv ((t : ℂ) * u) (htu_mem t ht)).scomp t hlin
    exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hcomp).congr_deriv
      (by rw [reCLM_apply, smul_eq_mul])
  let Φ_lo : ℝ → ℝ := fun t ↦ -2 * (1 - c) * Real.log (1 + t)
  let Φ_hi : ℝ → ℝ := fun t ↦ -2 * (1 - c) * Real.log (1 - t)
  have hΦ_lo_deriv : ∀ t ∈ Icc (0 : ℝ) r, HasDerivAt Φ_lo (-2 * (1 - c) / (1 + t)) t := by
    intro t ht
    have h1pt : 0 < 1 + t := by linarith [ht.1]
    exact ((((hasDerivAt_id' t).const_add 1).log h1pt.ne').const_mul (-2 * (1 - c))).congr_deriv
      (by ring)
  have hΦ_hi_deriv : ∀ t ∈ Icc (0 : ℝ) r, HasDerivAt Φ_hi (2 * (1 - c) / (1 - t)) t := by
    intro t ht
    have h1mt : 0 < 1 - t := by linarith [ht.2]
    exact ((((hasDerivAt_id' t).const_sub 1).log h1mt.ne').const_mul (-2 * (1 - c))).congr_deriv
      (by have := h1mt.ne'; field_simp)
  have hφ_bounds_Ioo : ∀ t ∈ Ioo (0 : ℝ) r,
      -2 * (1 - c) / (1 + t) ≤ φ' t ∧ φ' t ≤ 2 * (1 - c) / (1 - t) := by
    intro t ht
    have hw_bounds := re_mul_deriv_deriv_div_bounds_of_isConvexOfOrder hh
      (htu_mem t ⟨ht.1.le, ht.2.le⟩)
    have hnorm_tu : ‖(t : ℂ) * u‖ = t := by
      rw [norm_mul, hu_norm, mul_one, Complex.norm_of_nonneg ht.1.le]
    have hre_scale : (((t : ℂ) * u) * deriv (deriv h) ((t : ℂ) * u) /
        deriv h ((t : ℂ) * u)).re = t * φ' t := by
      dsimp only [φ']
      rw [mul_div_assoc, mul_assoc, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    rw [hnorm_tu, hre_scale] at hw_bounds
    refine ⟨le_of_mul_le_mul_left ?_ ht.1, le_of_mul_le_mul_left ?_ ht.1⟩
    · calc t * (-2 * (1 - c) / (1 + t)) = -2 * (1 - c) * t / (1 + t) := by ring
        _ ≤ t * φ' t := hw_bounds.1
    · calc t * φ' t ≤ 2 * (1 - c) * t / (1 - t) := hw_bounds.2
        _ = t * (2 * (1 - c) / (1 - t)) := by ring
  have hle_lo : 0 ≤ φ r - Φ_lo r :=
    sub_zero_le_of_hasDerivAt_nonneg (ψ := fun t ↦ φ t - Φ_lo t) hr_pos.le
      (by simp [φ, Φ_lo, hL0]) (fun t ht ↦ (hφ_deriv t ht).sub (hΦ_lo_deriv t ht))
      (fun t ht ↦ sub_nonneg.mpr (hφ_bounds_Ioo t ht).1)
  have hle_hi : 0 ≤ Φ_hi r - φ r :=
    sub_zero_le_of_hasDerivAt_nonneg (ψ := fun t ↦ Φ_hi t - φ t) hr_pos.le
      (by simp [φ, Φ_hi, hL0]) (fun t ht ↦ (hΦ_hi_deriv t ht).sub (hφ_deriv t ht))
      (fun t ht ↦ sub_nonneg.mpr (hφ_bounds_Ioo t ht).2)
  have hφr : φ r = (L z).re := by simp [φ, hru]
  rw [← hL_exp z hz, Complex.norm_exp, ← hφr]
  have h1pr_pos : 0 < 1 + r := by linarith
  have h1mr_pos : 0 < 1 - r := sub_pos.mpr hr_lt
  constructor
  · rw [one_div, Real.rpow_def_of_pos h1pr_pos, ← Real.exp_neg,
      show -(Real.log (1 + r) * (2 * (1 - c))) = Φ_lo r by dsimp [Φ_lo]; ring]
    exact Real.exp_le_exp.mpr (by linarith)
  · rw [one_div, Real.rpow_def_of_pos h1mr_pos, ← Real.exp_neg,
      show -(Real.log (1 - r) * (2 * (1 - c))) = Φ_hi r by dsimp [Φ_hi]; ring]
    exact Real.exp_le_exp.mpr (by linarith)

/-- Lower derivative distortion bound on `Complex.IsConvexOfOrder c`. -/
theorem IsConvexOfOrder.le_norm_deriv {c : ℝ} {h : ℂ → ℂ} (hh : IsConvexOfOrder c h)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 / (1 + ‖z‖) ^ (2 * (1 - c)) ≤ ‖deriv h z‖ :=
  (IsConvexOfOrder.norm_deriv_bounds hh hz).1

/-- Upper derivative distortion bound on `Complex.IsConvexOfOrder c`. -/
theorem IsConvexOfOrder.norm_deriv_le {c : ℝ} {h : ℂ → ℂ} (hh : IsConvexOfOrder c h)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv h z‖ ≤ 1 / (1 - ‖z‖) ^ (2 * (1 - c)) :=
  (IsConvexOfOrder.norm_deriv_bounds hh hz).2

end AnalyticDistortion

/-! ### Finite Schwarz--Pick modulus bounds and extremal Möbius dilatation -/

section SchwarzPickBounds

private lemma norm_moebius_add_bounds {ζ a : ℂ} (hζ : ‖ζ‖ < 1) (ha : ‖a‖ < 1) :
    |‖ζ‖ - ‖a‖| / (1 - ‖a‖ * ‖ζ‖) ≤ ‖(ζ + a) / (1 + conj a * ζ)‖ ∧
      ‖(ζ + a) / (1 + conj a * ζ)‖ ≤ (‖ζ‖ + ‖a‖) / (1 + ‖a‖ * ‖ζ‖) := by
  let s : ℝ := ‖ζ‖
  let α : ℝ := ‖a‖
  let u : ℝ := (conj a * ζ).re
  have hs0 : 0 ≤ s := norm_nonneg ζ
  have hα0 : 0 ≤ α := norm_nonneg a
  have h1ms2 : 0 < 1 - s ^ 2 := by nlinarith
  have h1mα2 : 0 < 1 - α ^ 2 := by nlinarith
  have h1mαs : 0 < 1 - α * s := by nlinarith
  have h1pαs : 0 < 1 + α * s := by nlinarith
  have hu_bounds : -(α * s) ≤ u ∧ u ≤ α * s := abs_le.mp <|
    (Complex.abs_re_le_norm (conj a * ζ)).trans_eq (by rw [norm_mul, norm_conj])
  have hnum_sq : ‖ζ + a‖ ^ 2 = s ^ 2 + α ^ 2 + 2 * u := by
    simp only [s, α, u, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      add_re, add_im, mul_re, conj_re, conj_im]
    ring
  have hden_sq : ‖1 + conj a * ζ‖ ^ 2 = 1 + α ^ 2 * s ^ 2 + 2 * u := by
    have hprod_sq : (conj a * ζ).re * (conj a * ζ).re + (conj a * ζ).im * (conj a * ζ).im =
        α ^ 2 * s ^ 2 := by
      rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, norm_mul, norm_conj, mul_pow]
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, add_re, one_re, add_im, one_im,
      zero_add]
    linear_combination hprod_sq
  have hden_pos : 0 < ‖1 + conj a * ζ‖ := by
    by_contra! hle
    nlinarith [norm_nonneg (1 + conj a * ζ), hden_sq, hu_bounds.1]
  rw [norm_div]
  constructor
  · rw [div_le_div_iff₀ h1mαs hden_pos]
    refine le_of_sq_le_sq ?_ (mul_nonneg (norm_nonneg _) h1mαs.le)
    rw [mul_pow, mul_pow, sq_abs, hnum_sq, hden_sq]
    have hdiff : (s ^ 2 + α ^ 2 + 2 * u) * (1 - α * s) ^ 2 -
        (s - α) ^ 2 * (1 + α ^ 2 * s ^ 2 + 2 * u) =
        2 * (α * s + u) * (1 - s ^ 2) * (1 - α ^ 2) := by ring
    have hnn : 0 ≤ 2 * (α * s + u) * (1 - s ^ 2) * (1 - α ^ 2) :=
      mul_nonneg (mul_nonneg (by linarith [hu_bounds.1]) h1ms2.le) h1mα2.le
    dsimp only [s, α] at *
    linarith
  · rw [div_le_div_iff₀ hden_pos h1pαs]
    refine le_of_sq_le_sq ?_ (mul_nonneg (by linarith) hden_pos.le)
    rw [mul_pow, mul_pow, hnum_sq, hden_sq]
    have hdiff : (s + α) ^ 2 * (1 + α ^ 2 * s ^ 2 + 2 * u) -
        (s ^ 2 + α ^ 2 + 2 * u) * (1 + α * s) ^ 2 =
        2 * (α * s - u) * (1 - s ^ 2) * (1 - α ^ 2) := by ring
    have hnn : 0 ≤ 2 * (α * s - u) * (1 - s ^ 2) * (1 - α ^ 2) :=
      mul_nonneg (mul_nonneg (by linarith [hu_bounds.2]) h1ms2.le) h1mα2.le
    dsimp only [s, α] at *
    linarith

/-- **Finite Schwarz--Pick modulus bounds.** For every holomorphic map
`ω : Metric.ball (0 : ℂ) 1 → Metric.ball (0 : ℂ) 1` and every `z ∈ Metric.ball (0 : ℂ) 1`,
$$\max\!\left(0, \frac{\|\omega(0)\| - \|z\|}{1 - \|\omega(0)\|\,\|z\|}\right) \le \|\omega(z)\|
  \le \frac{\|z\| + \|\omega(0)\|}{1 + \|\omega(0)\|\,\|z\|}.$$ -/
theorem norm_mapsTo_ball_bounds {ω : ℂ → ℂ}
    (hω_diff : DifferentiableOn ℂ ω (ball (0 : ℂ) 1))
    (hω_maps : MapsTo ω (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    max 0 ((‖ω 0‖ - ‖z‖) / (1 - ‖ω 0‖ * ‖z‖)) ≤ ‖ω z‖ ∧
      ‖ω z‖ ≤ (‖z‖ + ‖ω 0‖) / (1 + ‖ω 0‖ * ‖z‖) := by
  have h0 : (0 : ℂ) ∈ ball (0 : ℂ) 1 := mem_ball_self one_pos
  let a : ℂ := ω 0
  let w : ℂ := ω z
  have ha : ‖a‖ < 1 := mem_ball_zero_iff.mp (hω_maps h0)
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  let ζ : ℂ := (w - a) / (1 - conj a * w)
  have hsp : ‖ζ‖ ≤ ‖z‖ := by
    have hle := TauCeti.pseudoHyperbolicExpr_map_le hω_diff hω_maps hz h0
    rwa [TauCeti.pseudoHyperbolicExpr_def, TauCeti.pseudoHyperbolicExpr_zero_right] at hle
  have hw_eq : (ζ + a) / (1 + conj a * ζ) = w := by
    have hinv := TauCeti.leftInvOn_unitDiscMoebiusFormula_of_norm_lt_one ha (hω_maps hz)
    simpa only [ζ, map_neg, neg_mul, sub_neg_eq_add] using hinv
  have hmoeb := norm_moebius_add_bounds (hsp.trans_lt hz_lt) ha
  rw [hw_eq] at hmoeb
  have h1mα2 : 0 < 1 - ‖a‖ ^ 2 := by nlinarith [norm_nonneg a]
  have h1pαs : 0 < 1 + ‖a‖ * ‖ζ‖ := by nlinarith [norm_nonneg a, norm_nonneg ζ]
  have h1pαr : 0 < 1 + ‖a‖ * ‖z‖ := by nlinarith [norm_nonneg a, norm_nonneg z]
  have h1mαs : 0 < 1 - ‖a‖ * ‖ζ‖ := by nlinarith [norm_nonneg a, norm_nonneg ζ]
  have h1mαr : 0 < 1 - ‖a‖ * ‖z‖ := by nlinarith [norm_nonneg a, norm_nonneg z]
  constructor
  · refine max_le (norm_nonneg w) ?_
    by_cases hcmp : ‖a‖ - ‖z‖ ≤ 0
    · exact (div_nonpos_of_nonpos_of_nonneg hcmp h1mαr.le).trans (norm_nonneg w)
    · push Not at hcmp
      have hmono_lo : (‖a‖ - ‖z‖) / (1 - ‖a‖ * ‖z‖) ≤ (‖a‖ - ‖ζ‖) / (1 - ‖a‖ * ‖ζ‖) := by
        rw [div_le_div_iff₀ h1mαr h1mαs]
        have hdiff : (‖a‖ - ‖ζ‖) * (1 - ‖a‖ * ‖z‖) - (‖a‖ - ‖z‖) * (1 - ‖a‖ * ‖ζ‖) =
            (‖z‖ - ‖ζ‖) * (1 - ‖a‖ ^ 2) := by ring
        nlinarith
      have habs_eq : |‖ζ‖ - ‖a‖| = ‖a‖ - ‖ζ‖ := by
        rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      have hmoeb1 := hmoeb.1
      rw [habs_eq] at hmoeb1
      exact hmono_lo.trans hmoeb1
  · refine hmoeb.2.trans ?_
    rw [div_le_div_iff₀ h1pαs h1pαr]
    have hdiff : (‖z‖ + ‖a‖) * (1 + ‖a‖ * ‖ζ‖) - (‖ζ‖ + ‖a‖) * (1 + ‖a‖ * ‖z‖) =
        (‖z‖ - ‖ζ‖) * (1 - ‖a‖ ^ 2) := by ring
    nlinarith

/-- Lower finite Schwarz--Pick modulus bound for holomorphic self-maps of `Metric.ball (0 : ℂ) 1`.
-/
theorem le_norm_mapsTo_ball {ω : ℂ → ℂ}
    (hω_diff : DifferentiableOn ℂ ω (ball (0 : ℂ) 1))
    (hω_maps : MapsTo ω (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    max 0 ((‖ω 0‖ - ‖z‖) / (1 - ‖ω 0‖ * ‖z‖)) ≤ ‖ω z‖ :=
  (norm_mapsTo_ball_bounds hω_diff hω_maps hz).1

/-- Upper finite Schwarz--Pick modulus bound for holomorphic self-maps of `Metric.ball (0 : ℂ) 1`.
-/
theorem norm_mapsTo_ball_le {ω : ℂ → ℂ}
    (hω_diff : DifferentiableOn ℂ ω (ball (0 : ℂ) 1))
    (hω_maps : MapsTo ω (ball (0 : ℂ) 1) (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖ω z‖ ≤ (‖z‖ + ‖ω 0‖) / (1 + ‖ω 0‖ * ‖z‖) :=
  (norm_mapsTo_ball_bounds hω_diff hω_maps hz).2

/-- The extremal Möbius dilatation $\omega_\alpha(z) = \frac{z + \alpha}{1 + \alpha z}$ on `ℂ`. -/
noncomputable def extremalDistortionDilatation (α : ℝ) (z : ℂ) : ℂ :=
  (z + (α : ℂ)) / (1 + (α : ℂ) * z)

/-- Function-level unfolding of `Papers.arxiv_2606_19022.extremalDistortionDilatation`. -/
theorem extremalDistortionDilatation_def (α : ℝ) :
    extremalDistortionDilatation α = fun z ↦ (z + (α : ℂ)) / (1 + (α : ℂ) * z) := by
  ext z; rw [extremalDistortionDilatation]

@[simp, grind =]
theorem extremalDistortionDilatation_apply (α : ℝ) (z : ℂ) :
    extremalDistortionDilatation α z = (z + (α : ℂ)) / (1 + (α : ℂ) * z) := by
  rw [extremalDistortionDilatation]

/-- When `|α| < 1`, `extremalDistortionDilatation α` is holomorphic on `Metric.ball (0 : ℂ) 1`. -/
theorem differentiableOn_extremalDistortionDilatation {α : ℝ} (hα : |α| < 1) :
    DifferentiableOn ℂ (extremalDistortionDilatation α) (ball (0 : ℂ) 1) := by
  have hnorm : ‖(-(α : ℂ))‖ < 1 := by simpa [Complex.norm_real] using hα
  exact (TauCeti.differentiableOn_unitDiscMoebiusFormula_of_norm_lt_one hnorm).congr fun z _ ↦ by
    simp [extremalDistortionDilatation_apply, sub_neg_eq_add]

/-- When `|α| < 1`, `extremalDistortionDilatation α` maps `Metric.ball (0 : ℂ) 1` into itself. -/
theorem mapsTo_extremalDistortionDilatation {α : ℝ} (hα : |α| < 1) :
    MapsTo (extremalDistortionDilatation α) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := by
  have hnorm : ‖(-(α : ℂ))‖ < 1 := by simpa [Complex.norm_real] using hα
  intro z hz
  simpa [extremalDistortionDilatation_apply, sub_neg_eq_add] using
    TauCeti.mapsTo_ball_unitDiscMoebiusFormula_of_norm_lt_one hnorm hz

/-- For `α ∈ Set.Ico (0 : ℝ) 1` and `z ∈ Metric.ball (0 : ℂ) 1`, the Möbius automorphism
`extremalDistortionDilatation α` satisfies the full two-sided modulus inequality
$$\frac{|\|z\| - \alpha|}{1 - \alpha \|z\|} \le \|\omega_\alpha(z)\|
  \le \frac{\|z\| + \alpha}{1 + \alpha \|z\|}.$$ -/
theorem norm_extremalDistortionDilatation_bounds {α : ℝ} (hα : α ∈ Ico (0 : ℝ) 1)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    |‖z‖ - α| / (1 - α * ‖z‖) ≤ ‖extremalDistortionDilatation α z‖ ∧
      ‖extremalDistortionDilatation α z‖ ≤ (‖z‖ + α) / (1 + α * ‖z‖) := by
  have ha_norm : ‖(α : ℂ)‖ = α := Complex.norm_of_nonneg hα.1
  have hb := norm_moebius_add_bounds (mem_ball_zero_iff.mp hz) (ha_norm.trans_lt hα.2)
  rw [ha_norm, conj_ofReal] at hb
  rwa [extremalDistortionDilatation_apply]

/-- The extremal harmonic mapping in $\mathcal{H}_c$ constructed from `extremalAnalyticPart c` and
dilatation `extremalDistortionDilatation α`. -/
noncomputable def extremalDistortionHarmonic (c α : ℝ) : ℂ → ℂ :=
  harmonicFromDilatation (extremalAnalyticPart c) (extremalDistortionDilatation α)

/-- Definitional unfolding of `Papers.arxiv_2606_19022.extremalDistortionHarmonic`. -/
theorem extremalDistortionHarmonic_def (c α : ℝ) :
    extremalDistortionHarmonic c α =
      harmonicFromDilatation (extremalAnalyticPart c) (extremalDistortionDilatation α) := by
  rw [extremalDistortionHarmonic]

@[simp, grind =]
theorem extremalDistortionHarmonic_apply (c α : ℝ) (z : ℂ) :
    extremalDistortionHarmonic c α z =
      harmonicFromDilatation (extremalAnalyticPart c) (extremalDistortionDilatation α) z := by
  rw [extremalDistortionHarmonic]

/-- Specification of `Papers.arxiv_2606_19022.extremalDistortionHarmonic c α` for
`c ∈ Set.Icc (-1 / 2) 0` and
`α ∈ Set.Ico 0 1`: it belongs to `IsSpecialCloseToConvexHarmonic c`, its canonical parts agree with
`extremalAnalyticPart c` and `coanalyticFromDilatation ...` on `ball 0 1`, its dilatation equals
`extremalDistortionDilatation α` on `ball 0 1`, and its dilatation norm at `0` equals `α`. -/
theorem isSpecialCloseToConvexHarmonic_extremalDistortionHarmonic {c α : ℝ}
    (hc : c ∈ Icc (-1 / 2 : ℝ) 0) (hα : α ∈ Ico (0 : ℝ) 1) :
    IsSpecialCloseToConvexHarmonic c (extremalDistortionHarmonic c α) ∧
      EqOn (analyticPart (extremalDistortionHarmonic c α))
        (extremalAnalyticPart c) (ball (0 : ℂ) 1) ∧
      EqOn (coanalyticPart (extremalDistortionHarmonic c α))
        (coanalyticFromDilatation (extremalAnalyticPart c) (extremalDistortionDilatation α))
        (ball (0 : ℂ) 1) ∧
      (∀ z ∈ ball (0 : ℂ) 1,
        harmonicDilatation (extremalDistortionHarmonic c α) z =
          extremalDistortionDilatation α z) ∧
      ‖harmonicDilatation (extremalDistortionHarmonic c α) 0‖ = α := by
  have hh : IsConvexOfOrder c (extremalAnalyticPart c) :=
    isConvexOfOrder_extremalAnalyticPart (by linarith [hc.2])
  have hα_abs : |α| < 1 := (abs_of_nonneg hα.1).trans_lt hα.2
  have hω_diff := differentiableOn_extremalDistortionDilatation hα_abs
  have hω_maps := mapsTo_extremalDistortionDilatation hα_abs
  rw [extremalDistortionHarmonic_def]
  obtain ⟨_, heq_h, heq_g, hdil⟩ := isNormalizedSensePreservingHarmonic_harmonicFromDilatation
    hh.isNormalizedAnalytic (fun _ hz ↦ hh.deriv_ne_zero hz) hω_diff hω_maps
  refine ⟨isSpecialCloseToConvexHarmonic_harmonicFromDilatation hc hh hω_diff hω_maps,
    heq_h, heq_g, hdil, ?_⟩
  rw [hdil 0 (mem_ball_self one_pos), extremalDistortionDilatation_apply, zero_add, mul_zero,
    add_zero, div_one, Complex.norm_of_nonneg hα.1]

/-- For every `c ∈ Set.Icc (-1 / 2 : ℝ) 0`, there exist `f ∈ IsSpecialCloseToConvexHarmonic c` and
`z ∈ Metric.ball (0 : ℂ) 1` for which the unclamped lower ratio
`|‖z‖ - ‖harmonicDilatation f 0‖| / (1 - ‖harmonicDilatation f 0‖ * ‖z‖)` strictly exceeds
`‖harmonicDilatation f z‖`. -/
theorem counterexample_unclamped_dilatation_lower_bound {c : ℝ}
    (hc : c ∈ Icc (-1 / 2 : ℝ) 0) :
    ∃ f : ℂ → ℂ, ∃ z ∈ ball (0 : ℂ) 1,
      IsSpecialCloseToConvexHarmonic c f ∧
        ‖harmonicDilatation f z‖ <
          |‖z‖ - ‖harmonicDilatation f 0‖| / (1 - ‖harmonicDilatation f 0‖ * ‖z‖) := by
  have hh : IsConvexOfOrder c (extremalAnalyticPart c) :=
    isConvexOfOrder_extremalAnalyticPart (by linarith [hc.2])
  let ω₀ : ℂ → ℂ := fun _ ↦ 0
  have h0_maps : MapsTo ω₀ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun _ _ ↦ mem_ball_self one_pos
  obtain ⟨_, _, _, hdil⟩ := isNormalizedSensePreservingHarmonic_harmonicFromDilatation
    hh.isNormalizedAnalytic (fun _ hz ↦ hh.deriv_ne_zero hz) (differentiableOn_const 0) h0_maps
  have hz_mem : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  refine ⟨harmonicFromDilatation (extremalAnalyticPart c) ω₀, (1 / 2 : ℂ), hz_mem,
    isSpecialCloseToConvexHarmonic_harmonicFromDilatation hc hh
      (differentiableOn_const 0) h0_maps, ?_⟩
  rw [hdil (1 / 2 : ℂ) hz_mem, hdil 0 (mem_ball_self one_pos)]
  norm_num [ω₀]

end SchwarzPickBounds

/-! ### Distortion theorem on $\mathcal{H}_c$, sharpness, and counterexamples -/

section HarmonicDistortion

private lemma deriv_eqOn_of_eqOn_ball {f₁ f₂ : ℂ → ℂ} (heq : EqOn f₁ f₂ (ball (0 : ℂ) 1)) :
    EqOn (deriv f₁) (deriv f₂) (ball (0 : ℂ) 1) :=
  fun _ hz ↦ (heq.eventuallyEq_of_mem (isOpen_ball.mem_nhds hz)).deriv_eq

/-- Lower derivative distortion bound for `analyticPart f` on `IsSpecialCloseToConvexHarmonic c`. -/
theorem IsSpecialCloseToConvexHarmonic.le_norm_deriv_analyticPart {c : ℝ} {f : ℂ → ℂ}
    (hf : IsSpecialCloseToConvexHarmonic c f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    1 / (1 + ‖z‖) ^ (2 * (1 - c)) ≤ ‖deriv (analyticPart f) z‖ :=
  IsConvexOfOrder.le_norm_deriv hf.isConvexOfOrder_analyticPart hz

/-- Upper derivative distortion bound for `analyticPart f` on `IsSpecialCloseToConvexHarmonic c`. -/
theorem IsSpecialCloseToConvexHarmonic.norm_deriv_analyticPart_le {c : ℝ} {f : ℂ → ℂ}
    (hf : IsSpecialCloseToConvexHarmonic c f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv (analyticPart f) z‖ ≤ 1 / (1 - ‖z‖) ^ (2 * (1 - c)) :=
  IsConvexOfOrder.norm_deriv_le hf.isConvexOfOrder_analyticPart hz

/-- Dilatation-dependent two-sided derivative distortion bounds for `coanalyticPart f` on
`IsSpecialCloseToConvexHarmonic c`. -/
theorem IsSpecialCloseToConvexHarmonic.norm_deriv_coanalyticPart_dilatation_bounds
    {c : ℝ} {f : ℂ → ℂ} (hf : IsSpecialCloseToConvexHarmonic c f)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    max 0 ((‖harmonicDilatation f 0‖ - ‖z‖) / (1 - ‖harmonicDilatation f 0‖ * ‖z‖)) /
        (1 + ‖z‖) ^ (2 * (1 - c)) ≤ ‖deriv (coanalyticPart f) z‖ ∧
      ‖deriv (coanalyticPart f) z‖ ≤
        (‖z‖ + ‖harmonicDilatation f 0‖) / (1 + ‖harmonicDilatation f 0‖ * ‖z‖) /
          (1 - ‖z‖) ^ (2 * (1 - c)) := by
  have hf_norm := hf.isNormalizedSensePreservingHarmonic
  have hg'_eq : deriv (coanalyticPart f) z = harmonicDilatation f z * deriv (analyticPart f) z := by
    rw [harmonicDilatation_eq_deriv_coanalyticPart_div hf_norm.harmonicOnNhd hz,
      div_mul_cancel₀ _ (hf_norm.deriv_analyticPart_ne_zero hz)]
  have hω := norm_mapsTo_ball_bounds hf_norm.differentiableOn_harmonicDilatation
    hf_norm.mapsTo_harmonicDilatation hz
  have hh := IsConvexOfOrder.norm_deriv_bounds hf.isConvexOfOrder_analyticPart hz
  rw [hg'_eq, norm_mul]
  have h1pz_pos : 0 < (1 + ‖z‖) ^ (2 * (1 - c)) :=
    Real.rpow_pos_of_pos (by linarith [norm_nonneg z]) _
  constructor
  · calc
      max 0 ((‖harmonicDilatation f 0‖ - ‖z‖) / (1 - ‖harmonicDilatation f 0‖ * ‖z‖)) /
          (1 + ‖z‖) ^ (2 * (1 - c)) =
        max 0 ((‖harmonicDilatation f 0‖ - ‖z‖) / (1 - ‖harmonicDilatation f 0‖ * ‖z‖)) *
          (1 / (1 + ‖z‖) ^ (2 * (1 - c))) := by ring
      _ ≤ ‖harmonicDilatation f z‖ * ‖deriv (analyticPart f) z‖ :=
        mul_le_mul hω.1 hh.1 (by positivity) (norm_nonneg _)
  · calc
      ‖harmonicDilatation f z‖ * ‖deriv (analyticPart f) z‖ ≤
          (‖z‖ + ‖harmonicDilatation f 0‖) / (1 + ‖harmonicDilatation f 0‖ * ‖z‖) *
            (1 / (1 - ‖z‖) ^ (2 * (1 - c))) :=
        mul_le_mul hω.2 hh.2 (norm_nonneg _) ((norm_nonneg _).trans hω.2)
      _ = (‖z‖ + ‖harmonicDilatation f 0‖) / (1 + ‖harmonicDilatation f 0‖ * ‖z‖) /
            (1 - ‖z‖) ^ (2 * (1 - c)) := by ring

/-- Strict dilatation-free upper bound on `‖deriv (coanalyticPart f) z‖` for every
`f ∈ IsSpecialCloseToConvexHarmonic c` and `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem IsSpecialCloseToConvexHarmonic.norm_deriv_coanalyticPart_lt_one_div
    {c : ℝ} {f : ℂ → ℂ} (hf : IsSpecialCloseToConvexHarmonic c f)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv (coanalyticPart f) z‖ < 1 / (1 - ‖z‖) ^ (2 * (1 - c)) :=
  (hf.isNormalizedSensePreservingHarmonic.norm_deriv_coanalyticPart_lt hz).trans_le
    (hf.norm_deriv_analyticPart_le hz)

/-- Non-strict dilatation-free upper bound on `‖deriv (coanalyticPart f) z‖` for every
`f ∈ IsSpecialCloseToConvexHarmonic c` and `z ∈ Metric.ball (0 : ℂ) 1`. -/
theorem IsSpecialCloseToConvexHarmonic.norm_deriv_coanalyticPart_le
    {c : ℝ} {f : ℂ → ℂ} (hf : IsSpecialCloseToConvexHarmonic c f)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖deriv (coanalyticPart f) z‖ ≤ 1 / (1 - ‖z‖) ^ (2 * (1 - c)) :=
  (hf.norm_deriv_coanalyticPart_lt_one_div hz).le

/-- **Distortion bounds on $\mathcal{H}_c$.** For every `f ∈ IsSpecialCloseToConvexHarmonic c` and
every `z ∈ Metric.ball (0 : ℂ) 1`, both the analytic part derivative bounds, the
dilatation-dependent co-analytic part derivative bounds, and the dilatation-free co-analytic part
derivative bounds hold. -/
theorem IsSpecialCloseToConvexHarmonic.distortion_bounds {c : ℝ} {f : ℂ → ℂ}
    (hf : IsSpecialCloseToConvexHarmonic c f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (1 / (1 + ‖z‖) ^ (2 * (1 - c)) ≤ ‖deriv (analyticPart f) z‖ ∧
        ‖deriv (analyticPart f) z‖ ≤ 1 / (1 - ‖z‖) ^ (2 * (1 - c))) ∧
      (max 0 ((‖harmonicDilatation f 0‖ - ‖z‖) / (1 - ‖harmonicDilatation f 0‖ * ‖z‖)) /
          (1 + ‖z‖) ^ (2 * (1 - c)) ≤ ‖deriv (coanalyticPart f) z‖ ∧
        ‖deriv (coanalyticPart f) z‖ ≤
          (‖z‖ + ‖harmonicDilatation f 0‖) / (1 + ‖harmonicDilatation f 0‖ * ‖z‖) /
            (1 - ‖z‖) ^ (2 * (1 - c))) ∧
      (0 ≤ ‖deriv (coanalyticPart f) z‖ ∧
        ‖deriv (coanalyticPart f) z‖ < 1 / (1 - ‖z‖) ^ (2 * (1 - c))) :=
  ⟨IsConvexOfOrder.norm_deriv_bounds hf.isConvexOfOrder_analyticPart hz,
    hf.norm_deriv_coanalyticPart_dilatation_bounds hz,
    norm_nonneg _, hf.norm_deriv_coanalyticPart_lt_one_div hz⟩

private lemma deriv_extremalAnalyticPart_ofReal {c x : ℝ} (hc : c < 1 / 2) (hx : |x| < 1) :
    deriv (extremalAnalyticPart c) (x : ℂ) = ((1 / (1 - x) ^ (2 * (1 - c)) : ℝ) : ℂ) := by
  have hx_mem : (x : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real]; exact hx
  have h1mx : 0 < 1 - x := by linarith [(abs_lt.mp hx).2]
  have hsub : (1 : ℂ) - (x : ℂ) = ((1 - x : ℝ) : ℂ) := by push_cast; ring
  rw [deriv_extremalAnalyticPart hc hx_mem, hsub, ← Complex.ofReal_cpow h1mx.le (2 * c - 2)]
  congr 1
  rw [show 2 * c - 2 = -(2 * (1 - c)) by ring, Real.rpow_neg h1mx.le, one_div]

/-- Radial attainment of the upper analytic distortion bound by `extremalDistortionHarmonic c α`
at `z = (r : ℂ)` (`r ∈ Set.Ico 0 1`). -/
theorem norm_deriv_analyticPart_extremalDistortionHarmonic_ofReal {c α r : ℝ}
    (hc : c ∈ Icc (-1 / 2 : ℝ) 0) (hα : α ∈ Ico (0 : ℝ) 1) (hr : r ∈ Ico (0 : ℝ) 1) :
    ‖deriv (analyticPart (extremalDistortionHarmonic c α)) (r : ℂ)‖ =
      1 / (1 - r) ^ (2 * (1 - c)) := by
  obtain ⟨_, heq_h, _, _, _⟩ := isSpecialCloseToConvexHarmonic_extremalDistortionHarmonic hc hα
  have hr_abs : |r| < 1 := (abs_of_nonneg hr.1).trans_lt hr.2
  have hr_mem : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real]; exact hr_abs
  have hpos : 0 ≤ 1 / (1 - r) ^ (2 * (1 - c)) := by positivity [sub_pos.mpr hr.2]
  rw [deriv_eqOn_of_eqOn_ball heq_h hr_mem,
    deriv_extremalAnalyticPart_ofReal (by linarith [hc.2]) hr_abs, Complex.norm_of_nonneg hpos]

/-- Radial attainment of the lower analytic distortion bound by `extremalDistortionHarmonic c α`
at `z = -(r : ℂ)` (`r ∈ Set.Ico 0 1`). -/
theorem norm_deriv_analyticPart_extremalDistortionHarmonic_neg_ofReal {c α r : ℝ}
    (hc : c ∈ Icc (-1 / 2 : ℝ) 0) (hα : α ∈ Ico (0 : ℝ) 1) (hr : r ∈ Ico (0 : ℝ) 1) :
    ‖deriv (analyticPart (extremalDistortionHarmonic c α)) (-(r : ℂ))‖ =
      1 / (1 + r) ^ (2 * (1 - c)) := by
  obtain ⟨_, heq_h, _, _, _⟩ := isSpecialCloseToConvexHarmonic_extremalDistortionHarmonic hc hα
  have hnr_abs : |-r| < 1 := by rw [abs_neg, abs_of_nonneg hr.1]; exact hr.2
  have hnr_mem : ((-r : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, Complex.norm_real]; exact hnr_abs
  have h1pr : 0 < 1 + r := by linarith [hr.1]
  have hpos : 0 ≤ 1 / (1 + r) ^ (2 * (1 - c)) := by positivity
  rw [show -(r : ℂ) = ((-r : ℝ) : ℂ) by push_cast; ring, deriv_eqOn_of_eqOn_ball heq_h hnr_mem,
    deriv_extremalAnalyticPart_ofReal (by linarith [hc.2]) hnr_abs, show 1 - -r = 1 + r by ring,
    Complex.norm_of_nonneg hpos]

/-- Attainment of the `0` lower bound on `deriv (coanalyticPart ...)` by
`extremalDistortionHarmonic c α` at `z = -(α : ℂ)` (`α ∈ Set.Ico 0 1`). -/
theorem deriv_coanalyticPart_extremalDistortionHarmonic_neg {c α : ℝ}
    (hc : c ∈ Icc (-1 / 2 : ℝ) 0) (hα : α ∈ Ico (0 : ℝ) 1) :
    deriv (coanalyticPart (extremalDistortionHarmonic c α)) (-(α : ℂ)) = 0 := by
  obtain ⟨_, _, heq_g, _, _⟩ := isSpecialCloseToConvexHarmonic_extremalDistortionHarmonic hc hα
  have hh_diff := (isConvexOfOrder_extremalAnalyticPart (c := c)
    (by linarith [hc.2])).isNormalizedAnalytic.differentiableOn
  have hω_diff := differentiableOn_extremalDistortionDilatation ((abs_of_nonneg hα.1).trans_lt hα.2)
  have hz_mem : -(α : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball_zero_iff, norm_neg, Complex.norm_of_nonneg hα.1]; exact hα.2
  rw [deriv_eqOn_of_eqOn_ball heq_g hz_mem,
    (hasDerivAt_coanalyticFromDilatation hh_diff hω_diff hz_mem).deriv,
    extremalDistortionDilatation_apply]
  simp

private lemma isConvexOfOrder_rotate {c : ℝ} {h : ℂ → ℂ} (hh : IsConvexOfOrder c h)
    {u : ℂ} (hu : ‖u‖ = 1) :
    IsConvexOfOrder c (fun w ↦ u⁻¹ * h (u * w)) := by
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu
  let h_u : ℂ → ℂ := fun w ↦ u⁻¹ * h (u * w)
  have hu_maps : MapsTo (fun w : ℂ ↦ u * w) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun w hw ↦ by
    rw [mem_ball_zero_iff, norm_mul, hu, one_mul]; exact mem_ball_zero_iff.mp hw
  have hh_diff := hh.isNormalizedAnalytic.differentiableOn
  have hh1_diff := hh_diff.deriv isOpen_ball
  have hderiv1 : ∀ w ∈ ball (0 : ℂ) 1, HasDerivAt h_u (deriv h (u * w)) w := fun w hw ↦ by
    have hd_in : HasDerivAt (fun ζ : ℂ ↦ u * ζ) u w := by
      simpa using (hasDerivAt_id' w).const_mul u
    have hd_out := (hh_diff.differentiableAt (isOpen_ball.mem_nhds (hu_maps hw))).hasDerivAt
    exact ((hd_out.comp w hd_in).const_mul u⁻¹).congr_deriv (by field_simp [hu_ne])
  have hderiv1_eq : EqOn (deriv h_u) (fun w ↦ deriv h (u * w)) (ball (0 : ℂ) 1) :=
    fun w hw ↦ (hderiv1 w hw).deriv
  have hderiv2 : ∀ w ∈ ball (0 : ℂ) 1, deriv (deriv h_u) w = u * deriv (deriv h) (u * w) := by
    intro w hw
    have hd_in : HasDerivAt (fun ζ : ℂ ↦ u * ζ) u w := by
      simpa using (hasDerivAt_id' w).const_mul u
    have hd_out := (hh1_diff.differentiableAt (isOpen_ball.mem_nhds (hu_maps hw))).hasDerivAt
    rw [deriv_eqOn_of_eqOn_ball hderiv1_eq hw]
    exact ((hd_out.comp w hd_in).congr_deriv (mul_comm _ _)).deriv
  have hnorm : IsNormalizedAnalytic h_u := by
    rw [isNormalizedAnalytic_iff]
    refine ⟨fun w hw ↦ (hderiv1 w hw).differentiableAt.differentiableWithinAt,
      by simp [h_u, hh.isNormalizedAnalytic.map_zero], ?_⟩
    rw [hderiv1_eq (mem_ball_self one_pos)]
    dsimp only
    rw [mul_zero, hh.isNormalizedAnalytic.deriv_zero]
  rw [isConvexOfOrder_iff]
  refine ⟨hnorm, fun w hw ↦ ?_, fun w hw ↦ ?_⟩
  · rw [hderiv1_eq hw]; exact hh.deriv_ne_zero (hu_maps hw)
  · rw [hderiv1_eq hw, hderiv2 w hw,
      show w * (u * deriv (deriv h) (u * w)) = (u * w) * deriv (deriv h) (u * w) by ring]
    exact hh.re_one_add_mul_deriv_div_gt (hu_maps hw)

/-- **Supremum sharpness of the co-analytic distortion bound on $\mathcal{H}_c$.** For every
`c ∈ Set.Icc (-1 / 2 : ℝ) 0` and every `z ∈ Metric.ball (0 : ℂ) 1`, the image of
`{f : ℂ → ℂ | IsSpecialCloseToConvexHarmonic c f}` under `f ↦ ‖deriv (coanalyticPart f) z‖` is
bounded above and has exact supremum `1 / (1 - ‖z‖) ^ (2 * (1 - c))`. -/
theorem sSup_norm_deriv_coanalyticPart_eq {c : ℝ} (hc : c ∈ Icc (-1 / 2 : ℝ) 0)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    BddAbove ((fun f : ℂ → ℂ ↦ ‖deriv (coanalyticPart f) z‖) ''
        {f : ℂ → ℂ | IsSpecialCloseToConvexHarmonic c f}) ∧
      sSup ((fun f : ℂ → ℂ ↦ ‖deriv (coanalyticPart f) z‖) ''
        {f : ℂ → ℂ | IsSpecialCloseToConvexHarmonic c f}) =
        1 / (1 - ‖z‖) ^ (2 * (1 - c)) := by
  let S : Set ℝ := (fun f : ℂ → ℂ ↦ ‖deriv (coanalyticPart f) z‖) ''
    {f : ℂ → ℂ | IsSpecialCloseToConvexHarmonic c f}
  let M : ℝ := 1 / (1 - ‖z‖) ^ (2 * (1 - c))
  have hz_lt : ‖z‖ < 1 := mem_ball_zero_iff.mp hz
  have h1mz : 0 < 1 - ‖z‖ := sub_pos.mpr hz_lt
  have hM_pos : 0 < M := by dsimp only [M]; positivity
  have hbdd : BddAbove S := ⟨M, by rintro _ ⟨f, hf, rfl⟩; exact hf.norm_deriv_coanalyticPart_le hz⟩
  have hc_lt : c < 1 / 2 := by linarith [hc.2]
  have hh0 := isConvexOfOrder_extremalAnalyticPart hc_lt
  let u : ℂ := if z = 0 then 1 else (‖z‖ : ℂ) / z
  have hu_norm : ‖u‖ = 1 := by
    by_cases hz0 : z = 0
    · simp [u, hz0]
    · have hzn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      simp only [u, hz0, ↓reduceIte]
      rw [norm_div, Complex.norm_of_nonneg hzn.le, div_self hzn.ne']
  have huz : u * z = (‖z‖ : ℂ) := by
    by_cases hz0 : z = 0
    · simp [u, hz0]
    · simp [u, hz0, div_mul_cancel₀ _ hz0]
  let h_u : ℂ → ℂ := fun w ↦ u⁻¹ * extremalAnalyticPart c (u * w)
  have hh_u : IsConvexOfOrder c h_u := isConvexOfOrder_rotate hh0 hu_norm
  have hu_ne : u ≠ 0 := fun h0 ↦ by simp [h0] at hu_norm
  have hderiv_hu_z : ‖deriv h_u z‖ = M := by
    have hd_in : HasDerivAt (fun ζ : ℂ ↦ u * ζ) u z := by
      simpa using (hasDerivAt_id' z).const_mul u
    have huz_mem : u * z ∈ ball (0 : ℂ) 1 := by
      rw [huz, mem_ball_zero_iff, Complex.norm_of_nonneg (norm_nonneg z)]; exact hz_lt
    have hd_out := (hh0.isNormalizedAnalytic.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds huz_mem)).hasDerivAt
    have hd_hu : HasDerivAt h_u (deriv (extremalAnalyticPart c) (u * z)) z :=
      ((hd_out.comp z hd_in).const_mul u⁻¹).congr_deriv (by field_simp [hu_ne])
    have hr_abs : |‖z‖| < 1 := (abs_of_nonneg (norm_nonneg z)).trans_lt hz_lt
    rw [hd_hu.deriv, huz, deriv_extremalAnalyticPart_ofReal hc_lt hr_abs,
      Complex.norm_of_nonneg hM_pos.le]
  have hmem_α : ∀ α ∈ Ioo (0 : ℝ) 1, α * M ∈ S := by
    intro α hα
    let ω_α : ℂ → ℂ := fun _ ↦ (α : ℂ)
    have hω_maps : MapsTo ω_α (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun _ _ ↦ by
      rw [mem_ball_zero_iff]; dsimp only [ω_α]; rw [Complex.norm_of_nonneg hα.1.le]; exact hα.2
    obtain ⟨_, _, heq_g, _⟩ := isNormalizedSensePreservingHarmonic_harmonicFromDilatation
      hh_u.isNormalizedAnalytic (fun _ hw ↦ hh_u.deriv_ne_zero hw)
      (differentiableOn_const _) hω_maps
    refine ⟨harmonicFromDilatation h_u ω_α,
      isSpecialCloseToConvexHarmonic_harmonicFromDilatation hc hh_u
        (differentiableOn_const _) hω_maps, ?_⟩
    dsimp only [ω_α]
    rw [deriv_eqOn_of_eqOn_ball heq_g hz,
      (hasDerivAt_coanalyticFromDilatation hh_u.isNormalizedAnalytic.differentiableOn
        (differentiableOn_const _) hz).deriv, norm_mul, hderiv_hu_z,
      Complex.norm_of_nonneg hα.1.le]
  have hS_ne : S.Nonempty := ⟨(1 / 2 : ℝ) * M, hmem_α (1 / 2) (by norm_num)⟩
  refine ⟨hbdd, le_antisymm (csSup_le hS_ne fun _ ⟨f, hf, hfeq⟩ ↦
    hfeq ▸ hf.norm_deriv_coanalyticPart_le hz) ?_⟩
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  let δ : ℝ := min (1 / 2) (ε / (2 * M))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_eps : δ ≤ ε / (2 * M) := min_le_right _ _
  have hα_le_sup : (1 - δ) * M ≤ sSup S :=
    le_csSup hbdd (hmem_α (1 - δ) ⟨by linarith, by linarith⟩)
  have hδM : δ * M ≤ ε / 2 := by
    have := mul_le_mul_of_nonneg_right hδ_le_eps hM_pos.le
    have hsimpl : ε / (2 * M) * M = ε / 2 := by have := hM_pos.ne'; field_simp
    linarith
  linarith

/-- For every `c ∈ Set.Icc (-1 / 2 : ℝ) 0`, there exist `f ∈ IsSpecialCloseToConvexHarmonic c` and
`z ∈ Metric.ball (0 : ℂ) 1` with `1 / (1 - ‖z‖ ^ (2 * (1 - c))) < ‖deriv (coanalyticPart f) z‖`. -/
theorem counterexample_unparenthesized_coanalytic_distortion {c : ℝ}
    (hc : c ∈ Icc (-1 / 2 : ℝ) 0) :
    ∃ f : ℂ → ℂ, ∃ z ∈ ball (0 : ℂ) 1,
      IsSpecialCloseToConvexHarmonic c f ∧
        1 / (1 - ‖z‖ ^ (2 * (1 - c))) < ‖deriv (coanalyticPart f) z‖ := by
  have hc_lt : c < 1 / 2 := by linarith [hc.2]
  have hh := isConvexOfOrder_extremalAnalyticPart hc_lt
  have hid_maps : MapsTo (id : ℂ → ℂ) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun _ hz ↦ hz
  obtain ⟨_, _, heq_g, _⟩ := isNormalizedSensePreservingHarmonic_harmonicFromDilatation
    hh.isNormalizedAnalytic (fun _ hw ↦ hh.deriv_ne_zero hw) differentiableOn_id hid_maps
  have hz_mem : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  refine ⟨harmonicFromDilatation (extremalAnalyticPart c) id, (1 / 2 : ℂ), hz_mem,
    isSpecialCloseToConvexHarmonic_harmonicFromDilatation hc hh differentiableOn_id hid_maps, ?_⟩
  have hderiv_g : ‖deriv (coanalyticPart
      (harmonicFromDilatation (extremalAnalyticPart c) id)) (1 / 2 : ℂ)‖ =
      (1 / 2 : ℝ) * (1 / (1 / 2 : ℝ) ^ (2 * (1 - c))) := by
    rw [deriv_eqOn_of_eqOn_ball heq_g hz_mem,
      (hasDerivAt_coanalyticFromDilatation hh.isNormalizedAnalytic.differentiableOn
        differentiableOn_id hz_mem).deriv, norm_mul, id_eq]
    have hpos : 0 ≤ 1 / (1 - (1 / 2 : ℝ)) ^ (2 * (1 - c)) := by positivity
    rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      deriv_extremalAnalyticPart_ofReal hc_lt (by norm_num), Complex.norm_of_nonneg hpos]
    norm_num
  have hpow_pos : 0 < (1 / 2 : ℝ) ^ (2 * (1 - c)) := by positivity
  have hpow_le : (1 / 2 : ℝ) ^ (2 * (1 - c)) ≤ 1 / 4 :=
    (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith [hc.2] :
      (2 : ℝ) ≤ 2 * (1 - c))).trans_eq (by norm_num)
  rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, hderiv_g]
  have hlhs : 1 / (1 - (1 / 2 : ℝ) ^ (2 * (1 - c))) ≤ 4 / 3 :=
    (one_div_le_one_div_of_le (by norm_num) (by linarith :
      (3 / 4 : ℝ) ≤ 1 - (1 / 2 : ℝ) ^ (2 * (1 - c)))).trans_eq (by norm_num)
  have hinv : (4 : ℝ) ≤ 1 / (1 / 2 : ℝ) ^ (2 * (1 - c)) :=
    (by norm_num : (4 : ℝ) = 1 / (1 / 4 : ℝ)).trans_le (one_div_le_one_div_of_le hpow_pos hpow_le)
  linarith

/-- For every `c ∈ Set.Icc (-1 / 2 : ℝ) 0`, there exist `f ∈ IsNormalizedSensePreservingHarmonic`
and `z ∈ Metric.ball (0 : ℂ) 1` with `1 / (1 - ‖z‖) ^ (2 * (1 - c)) < ‖deriv (analyticPart f) z‖`,
showing that `IsSpecialCloseToConvexHarmonic c` cannot be relaxed to
`IsNormalizedSensePreservingHarmonic`. -/
theorem counterexample_general_harmonic_analytic_distortion {c : ℝ}
    (hc : c ∈ Icc (-1 / 2 : ℝ) 0) :
    ∃ f : ℂ → ℂ, ∃ z ∈ ball (0 : ℂ) 1,
      IsNormalizedSensePreservingHarmonic f ∧
        1 / (1 - ‖z‖) ^ (2 * (1 - c)) < ‖deriv (analyticPart f) z‖ := by
  have hh := isConvexOfOrder_extremalAnalyticPart (c := -3 / 2) (by norm_num)
  let ω₀ : ℂ → ℂ := fun _ ↦ 0
  have h0_maps : MapsTo ω₀ (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) := fun _ _ ↦ mem_ball_self one_pos
  obtain ⟨hf_norm, heq_h, _, _⟩ := isNormalizedSensePreservingHarmonic_harmonicFromDilatation
    hh.isNormalizedAnalytic (fun _ hw ↦ hh.deriv_ne_zero hw) (differentiableOn_const 0) h0_maps
  have hz_mem : (1 / 2 : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff]; norm_num
  refine ⟨harmonicFromDilatation (extremalAnalyticPart (-3 / 2 : ℝ)) ω₀,
    (1 / 2 : ℂ), hz_mem, hf_norm, ?_⟩
  have hrhs : ‖deriv (analyticPart
      (harmonicFromDilatation (extremalAnalyticPart (-3 / 2 : ℝ)) ω₀)) (1 / 2 : ℂ)‖ = 32 := by
    rw [deriv_eqOn_of_eqOn_ball heq_h hz_mem, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
      deriv_extremalAnalyticPart_ofReal (by norm_num) (by norm_num)]
    norm_num
  have hpow_ge : (1 / 8 : ℝ) ≤ (1 / 2 : ℝ) ^ (2 * (1 - c)) :=
    (by norm_num : (1 / 8 : ℝ) = (1 / 2 : ℝ) ^ (3 : ℝ)).trans_le
      (Real.rpow_le_rpow_of_exponent_ge (by norm_num) (by norm_num) (by linarith [hc.1]))
  have hlhs : 1 / (1 - (1 / 2 : ℝ)) ^ (2 * (1 - c)) ≤ 8 := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    exact (one_div_le_one_div_of_le (by norm_num) hpow_ge).trans_eq (by norm_num)
  rw [show ‖(1 / 2 : ℂ)‖ = 1 / 2 by norm_num, hrhs]
  linarith

end HarmonicDistortion

/-! ### Co-analytic growth theorem: integral, Gauss hypergeometric, and algebraic forms -/

section CoanalyticGrowth

/-- Radial integrand $\frac{\alpha + t}{(1 + \alpha t)(1 - t)^{2(1 - c)}}$ bounding the derivative
of the co-analytic part along a radius for mappings in $\mathcal{H}_c$ with
$\|\omega_f(0)\| = \alpha$. -/
noncomputable def coanalyticGrowthIntegrand (c α t : ℝ) : ℝ :=
  (α + t) / (1 + α * t) / (1 - t) ^ (2 * (1 - c))

/-- Function-level unfolding of `Papers.arxiv_2606_19022.coanalyticGrowthIntegrand`. -/
theorem coanalyticGrowthIntegrand_def (c α : ℝ) :
    coanalyticGrowthIntegrand c α =
      fun t ↦ (α + t) / (1 + α * t) / (1 - t) ^ (2 * (1 - c)) := by
  ext t; rw [coanalyticGrowthIntegrand]

@[simp, grind =]
theorem coanalyticGrowthIntegrand_apply (c α t : ℝ) :
    coanalyticGrowthIntegrand c α t =
      (α + t) / (1 + α * t) / (1 - t) ^ (2 * (1 - c)) := by
  rw [coanalyticGrowthIntegrand]

private lemma continuousOn_coanalyticGrowthIntegrand (c : ℝ) {α r : ℝ}
    (hα : 0 ≤ α) (hr : r ∈ Ico (0 : ℝ) 1) :
    ContinuousOn (coanalyticGrowthIntegrand c α) (uIcc (0 : ℝ) r) := by
  rw [uIcc_of_le hr.1, coanalyticGrowthIntegrand_def]
  refine ((continuousOn_const.add continuousOn_id).div
    (continuousOn_const.add (continuousOn_const.mul continuousOn_id)) fun t ht ↦
      (by nlinarith [ht.1] : 0 < 1 + α * t).ne').div
    ((continuousOn_const.sub continuousOn_id).rpow_const fun t ht ↦
      Or.inl (sub_pos.mpr (ht.2.trans_lt hr.2)).ne') fun t ht ↦
    (Real.rpow_pos_of_pos (sub_pos.mpr (ht.2.trans_lt hr.2)) _).ne'

/-- For any `c : ℝ`, `0 ≤ α`, and `r ∈ Set.Ico (0 : ℝ) 1`, `coanalyticGrowthIntegrand c α` is
interval-integrable on `0..r`. -/
theorem intervalIntegrable_coanalyticGrowthIntegrand (c : ℝ) {α r : ℝ}
    (hα : 0 ≤ α) (hr : r ∈ Ico (0 : ℝ) 1) :
    IntervalIntegrable (coanalyticGrowthIntegrand c α) volume 0 r :=
  (continuousOn_coanalyticGrowthIntegrand c hα hr).intervalIntegrable

/-- **Master sharp integral growth bound for the co-analytic part on $\mathcal{H}_c$.** For every
`f ∈ IsSpecialCloseToConvexHarmonic c` and every `z ∈ Metric.ball (0 : ℂ) 1`, `‖coanalyticPart f z‖`
is bounded above by `∫ t in 0..‖z‖, coanalyticGrowthIntegrand c ‖harmonicDilatation f 0‖ t`. -/
theorem IsSpecialCloseToConvexHarmonic.norm_coanalyticPart_le_integral {c : ℝ} {f : ℂ → ℂ}
    (hf : IsSpecialCloseToConvexHarmonic c f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖coanalyticPart f z‖ ≤
      ∫ t in (0 : ℝ)..‖z‖, coanalyticGrowthIntegrand c ‖harmonicDilatation f 0‖ t := by
  by_cases hz0 : z = 0
  · subst hz0; simp
  let r : ℝ := ‖z‖
  have hr_pos : 0 < r := norm_pos_iff.mpr hz0
  have hr_lt : r < 1 := mem_ball_zero_iff.mp hz
  let u : ℂ := z / (r : ℂ)
  have hr_ne : (r : ℂ) ≠ 0 := ofReal_ne_zero.mpr hr_pos.ne'
  have hu_norm : ‖u‖ = 1 := by
    rw [norm_div, Complex.norm_of_nonneg hr_pos.le]; exact div_self hr_pos.ne'
  have hru : (r : ℂ) * u = z := mul_div_cancel₀ z hr_ne
  have htu_mem : ∀ t ∈ uIcc (0 : ℝ) r, (t : ℂ) * u ∈ ball (0 : ℂ) 1 := by
    rw [uIcc_of_le hr_pos.le]
    intro t ht
    rw [mem_ball_zero_iff, norm_mul, hu_norm, mul_one, Complex.norm_of_nonneg ht.1]
    exact ht.2.trans_lt hr_lt
  have hg_diff := differentiableOn_coanalyticPart
    hf.isNormalizedSensePreservingHarmonic.harmonicOnNhd
  let γ : ℝ → ℂ := fun t ↦ coanalyticPart f ((t : ℂ) * u)
  let γ' : ℝ → ℂ := fun t ↦ u * deriv (coanalyticPart f) ((t : ℂ) * u)
  have hγ_deriv : ∀ t ∈ uIcc (0 : ℝ) r, HasDerivAt γ (γ' t) t := fun t ht ↦ by
    have hlin : HasDerivAt (fun s : ℝ ↦ (s : ℂ) * u) u t := by
      simpa using (ofRealCLM.hasDerivAt (x := t)).mul_const u
    have hd_g := (hg_diff.differentiableAt (isOpen_ball.mem_nhds (htu_mem t ht))).hasDerivAt
    have hcomp : HasDerivAt γ (u • deriv (coanalyticPart f) ((t : ℂ) * u)) t :=
      hd_g.scomp t hlin
    exact hcomp.congr_deriv (smul_eq_mul _ _)
  have hγ'_cont : ContinuousOn γ' (uIcc (0 : ℝ) r) :=
    continuousOn_const.mul ((hg_diff.deriv isOpen_ball).continuousOn.comp
      (Complex.continuous_ofReal.continuousOn.mul continuousOn_const) htu_mem)
  have hftc : ∫ t in (0 : ℝ)..r, γ' t = coanalyticPart f z := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hγ_deriv hγ'_cont.intervalIntegrable]
    simp [γ, hru, coanalyticPart_zero]
  rw [← hftc]
  refine intervalIntegral.norm_integral_le_of_norm_le hr_pos.le (Eventually.of_forall fun t ht ↦ ?_)
    (intervalIntegrable_coanalyticGrowthIntegrand c (norm_nonneg _) ⟨hr_pos.le, hr_lt⟩)
  have ht_uIcc : t ∈ uIcc (0 : ℝ) r := by rw [uIcc_of_le hr_pos.le]; exact ⟨ht.1.le, ht.2⟩
  have hnorm_tu : ‖(t : ℂ) * u‖ = t := by
    rw [norm_mul, hu_norm, mul_one, Complex.norm_of_nonneg ht.1.le]
  have hd_bound := (hf.norm_deriv_coanalyticPart_dilatation_bounds (htu_mem t ht_uIcc)).2
  rw [hnorm_tu] at hd_bound
  simpa [γ', norm_mul, hu_norm, one_mul, coanalyticGrowthIntegrand_apply, add_comm t] using hd_bound

/-- **Radial sharpness of the master integral growth bound.** For `c ∈ Set.Icc (-1 / 2) 0`,
`α ∈ Set.Ico 0 1`, and `r ∈ Set.Ico 0 1`, `extremalDistortionHarmonic c α` belongs to
`IsSpecialCloseToConvexHarmonic c`, has dilatation norm `α` at `0`, and attains the integral bound
at `z = (r : ℂ)`. -/
theorem norm_coanalyticPart_extremalDistortionHarmonic_ofReal {c α r : ℝ}
    (hc : c ∈ Icc (-1 / 2 : ℝ) 0) (hα : α ∈ Ico (0 : ℝ) 1) (hr : r ∈ Ico (0 : ℝ) 1) :
    IsSpecialCloseToConvexHarmonic c (extremalDistortionHarmonic c α) ∧
      ‖harmonicDilatation (extremalDistortionHarmonic c α) 0‖ = α ∧
      ‖coanalyticPart (extremalDistortionHarmonic c α) (r : ℂ)‖ =
        ∫ t in (0 : ℝ)..r, coanalyticGrowthIntegrand c α t := by
  obtain ⟨hf_mem, _, heq_g, _, hdil0⟩ :=
    isSpecialCloseToConvexHarmonic_extremalDistortionHarmonic hc hα
  refine ⟨hf_mem, hdil0, ?_⟩
  let f : ℂ → ℂ := extremalDistortionHarmonic c α
  have hc_lt : c < 1 / 2 := by linarith [hc.2]
  have hh_diff := (isConvexOfOrder_extremalAnalyticPart hc_lt).isNormalizedAnalytic.differentiableOn
  have hω_diff := differentiableOn_extremalDistortionDilatation ((abs_of_nonneg hα.1).trans_lt hα.2)
  have hg_diff := differentiableOn_coanalyticPart
    hf_mem.isNormalizedSensePreservingHarmonic.harmonicOnNhd
  let γ : ℝ → ℂ := fun t ↦ coanalyticPart f (t : ℂ)
  have hγ_deriv : ∀ t ∈ uIcc (0 : ℝ) r,
      HasDerivAt γ ((coanalyticGrowthIntegrand c α t : ℝ) : ℂ) t := by
    rw [uIcc_of_le hr.1]
    intro t ht
    have ht_abs : |t| < 1 := (abs_of_nonneg ht.1).trans_lt (ht.2.trans_lt hr.2)
    have ht_mem : (t : ℂ) ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, Complex.norm_real]; exact ht_abs
    have hd_g := (hg_diff.differentiableAt (isOpen_ball.mem_nhds ht_mem)).hasDerivAt
    have hcomp : HasDerivAt γ ((1 : ℝ) • deriv (coanalyticPart f) (t : ℂ)) t :=
      hd_g.scomp t (ofRealCLM.hasDerivAt (x := t))
    refine hcomp.congr_deriv ?_
    rw [one_smul, deriv_eqOn_of_eqOn_ball heq_g ht_mem,
      (hasDerivAt_coanalyticFromDilatation hh_diff hω_diff ht_mem).deriv,
      extremalDistortionDilatation_apply, deriv_extremalAnalyticPart_ofReal hc_lt ht_abs,
      coanalyticGrowthIntegrand_apply]
    push_cast; ring
  have hint_complex : IntervalIntegrable
      (fun t : ℝ ↦ ((coanalyticGrowthIntegrand c α t : ℝ) : ℂ)) volume 0 r :=
    (Complex.continuous_ofReal.continuousOn.comp
      (continuousOn_coanalyticGrowthIntegrand c hα.1 hr) (mapsTo_univ _ _)).intervalIntegrable
  have hftc : coanalyticPart f (r : ℂ) =
      ((∫ t in (0 : ℝ)..r, coanalyticGrowthIntegrand c α t : ℝ) : ℂ) := by
    have h1 := intervalIntegral.integral_eq_sub_of_hasDerivAt hγ_deriv hint_complex
    rw [intervalIntegral.integral_ofReal] at h1
    simpa [γ, coanalyticPart_zero] using h1.symm
  have hint_nonneg : 0 ≤ ∫ t in (0 : ℝ)..r, coanalyticGrowthIntegrand c α t := by
    refine intervalIntegral.integral_nonneg hr.1 fun t ht ↦ ?_
    rw [coanalyticGrowthIntegrand_apply]
    have h1mt : 0 < 1 - t := sub_pos.mpr (ht.2.trans_lt hr.2)
    exact div_nonneg (div_nonneg (by linarith [hα.1, ht.1]) (by nlinarith [hα.1, ht.1]))
      (Real.rpow_pos_of_pos h1mt _).le
  rw [hftc, Complex.norm_of_nonneg hint_nonneg]

private lemma eval_ascPochhammer_succ_left_real (n : ℕ) (a : ℝ) :
    (ascPochhammer ℝ (n + 1)).eval a = a * (ascPochhammer ℝ n).eval (a + 1) := by
  have h1 : (X + 1 : ℝ[X]) = (X + 1 : ℕ[X]).map (algebraMap ℕ ℝ) := by simp
  rw [ascPochhammer_succ_left, eval_mul, eval_X, h1, ascPochhammer_eval_comp]; simp

private lemma ascPochhammer_eval_ne_zero_real {c : ℝ} (hc : ∀ k : ℕ, c + (k : ℝ) ≠ 0) (n : ℕ) :
    (ascPochhammer ℝ n).eval c ≠ 0 := by
  rw [Ne, ascPochhammer_eval_eq_zero_iff]
  rintro ⟨k, _, hkc⟩
  exact hc k (by linear_combination hkc)

private lemma mul_ordinaryHypergeometricCoefficient_one_eq (b : ℝ)
    (hb_poles : ∀ k : ℕ, b + 1 + (k : ℝ) ≠ 0) (n : ℕ) :
    (b + (n : ℝ)) * ordinaryHypergeometricCoefficient (1 : ℝ) b (b + 1) n = b := by
  have hpoch_eq : (b + (n : ℝ)) * (ascPochhammer ℝ n).eval b =
      b * (ascPochhammer ℝ n).eval (b + 1) := by
    have h1 : (ascPochhammer ℝ (n + 1)).eval b = (ascPochhammer ℝ n).eval b * (b + n) := by
      rw [ascPochhammer_succ_eval]
    have h2 := eval_ascPochhammer_succ_left_real n b
    linarith
  have hn_ne : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n.factorial_ne_zero
  have hc_ne : (ascPochhammer ℝ n).eval (b + 1) ≠ 0 := ascPochhammer_eval_ne_zero_real hb_poles n
  simp only [ordinaryHypergeometricCoefficient, ascPochhammer_eval_one]
  calc
    (b + (n : ℝ)) * ((n.factorial : ℝ)⁻¹ * (n.factorial : ℝ) * (ascPochhammer ℝ n).eval b *
        ((ascPochhammer ℝ n).eval (b + 1))⁻¹) =
        ((n.factorial : ℝ)⁻¹ * (n.factorial : ℝ)) *
          ((b + (n : ℝ)) * (ascPochhammer ℝ n).eval b) *
          ((ascPochhammer ℝ n).eval (b + 1))⁻¹ := by ring
    _ = 1 * (b * (ascPochhammer ℝ n).eval (b + 1)) * ((ascPochhammer ℝ n).eval (b + 1))⁻¹ := by
        rw [inv_mul_cancel₀ hn_ne, hpoch_eq]
    _ = b := by field_simp [hc_ne]

/-- **First-order linear identity for Gauss's hypergeometric function ${}_2F_1(1, b; b + 1; x)$.**
For any `b : ℝ` with `b + 1 + k ≠ 0` (`∀ k : ℕ`) and any `x : ℝ` with `|x| < 1`,
$$x \, \frac{d}{dx}\,{}_2F_1(1, b; b + 1; x) + b \, {}_2F_1(1, b; b + 1; x) = \frac{b}{1 - x}.$$ -/
theorem mul_deriv_add_ordinaryHypergeometric_one {b : ℝ}
    (hb_poles : ∀ k : ℕ, b + 1 + (k : ℝ) ≠ 0) {x : ℝ} (hx : |x| < 1) :
    x * deriv (ordinaryHypergeometric (1 : ℝ) b (b + 1)) x +
      b * ordinaryHypergeometric (1 : ℝ) b (b + 1) x = b / (1 - x) := by
  let d : ℕ → ℝ := ordinaryHypergeometricCoefficient (1 : ℝ) b (b + 1)
  have hx_norm : ‖x‖ < 1 := by simpa [Real.norm_eq_abs] using hx
  have hb1_ne : b + 1 ≠ 0 := by simpa using hb_poles 0
  have hf0 : HasSum (fun n : ℕ ↦ d n * x ^ n) (ordinaryHypergeometric (1 : ℝ) b (b + 1) x) :=
    hasSum_ordinaryHypergeometric (1 : ℝ) b (b + 1) hx_norm
  have hstep : ∀ n : ℕ, ((n : ℝ) + 1) * d (n + 1) =
      1 * b / (b + 1) * ordinaryHypergeometricCoefficient (2 : ℝ) (b + 1) (b + 2) n := by
    intro n
    dsimp only [d]
    simp only [ordinaryHypergeometricCoefficient, eval_ascPochhammer_succ_left_real,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hn1 : ((n : ℝ) + 1) ≠ 0 := by positivity
    rw [show (1 : ℝ) + 1 = 2 by ring, show b + 1 + 1 = b + 2 by ring, mul_inv, mul_inv]
    field_simp [hb1_ne, hn1]
  have hf1 : HasSum (fun n : ℕ ↦ ((n : ℝ) + 1) * d (n + 1) * x ^ n)
      (deriv (ordinaryHypergeometric (1 : ℝ) b (b + 1)) x) := by
    rw [deriv_ordinaryHypergeometric (1 : ℝ) b hb_poles hx_norm,
      show (1 : ℝ) + 1 = 2 by ring, show b + 1 + 1 = b + 2 by ring]
    exact ((hasSum_ordinaryHypergeometric (2 : ℝ) (b + 1) (b + 2) hx_norm).mul_left
      (1 * b / (b + 1))).congr_fun fun n ↦ by rw [hstep n, mul_assoc]
  have hxf1 : HasSum (fun n : ℕ ↦ (n : ℝ) * d n * x ^ n)
      (x * deriv (ordinaryHypergeometric (1 : ℝ) b (b + 1)) x) := by
    rw [← hasSum_nat_add_iff' 1, Finset.sum_range_one]
    simp only [Nat.cast_zero, zero_mul, sub_zero, Nat.cast_add, Nat.cast_one]
    exact (hf1.mul_left x).congr_fun fun n ↦ by rw [pow_succ]; ring
  have hlhs : HasSum (fun n : ℕ ↦ b * x ^ n)
      (x * deriv (ordinaryHypergeometric (1 : ℝ) b (b + 1)) x +
        b * ordinaryHypergeometric (1 : ℝ) b (b + 1) x) :=
    (hxf1.add (hf0.mul_left b)).congr_fun fun n ↦ by
      calc
        b * x ^ n = ((b + (n : ℝ)) * d n) * x ^ n := by
          rw [mul_ordinaryHypergeometricCoefficient_one_eq b hb_poles n]
        _ = (n : ℝ) * d n * x ^ n + b * (d n * x ^ n) := by ring
  have hrhs : HasSum (fun n : ℕ ↦ b * x ^ n) (b / (1 - x)) := by
    simpa [div_eq_mul_inv] using (hasSum_geometric_of_abs_lt_one hx).mul_left b
  exact hlhs.unique hrhs

private lemma hasDerivAt_rpow_mul_ordinaryHypergeometric_one {b : ℝ}
    (hb_poles : ∀ k : ℕ, b + 1 + (k : ℝ) ≠ 0) (γ : ℝ) {t : ℝ}
    (ht : t < 1) (hγt : |γ * (1 - t)| < 1) :
    HasDerivAt
      (fun s : ℝ ↦ (1 - s) ^ b * ordinaryHypergeometric (1 : ℝ) b (b + 1) (γ * (1 - s)))
      (-(1 - t) ^ (b - 1) * (b / (1 - γ * (1 - t)))) t := by
  have h1mt : 0 < 1 - t := sub_pos.mpr ht
  have hd_sub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id' t).const_sub 1
  have hd_pow : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ b) (-b * (1 - t) ^ (b - 1)) t :=
    (hd_sub.rpow_const (p := b) (Or.inl h1mt.ne')).congr_deriv (by ring)
  have hd_lin : HasDerivAt (fun s : ℝ ↦ γ * (1 - s)) (-γ) t := by
    simpa using hd_sub.const_mul γ
  have hnorm_γt : ‖γ * (1 - t)‖ < 1 := by simpa [Real.norm_eq_abs] using hγt
  have hd_F : HasDerivAt (ordinaryHypergeometric (1 : ℝ) b (b + 1))
      (deriv (ordinaryHypergeometric (1 : ℝ) b (b + 1)) (γ * (1 - t))) (γ * (1 - t)) :=
    (hasDerivAt_ordinaryHypergeometric (1 : ℝ) b hb_poles hnorm_γt).congr_deriv
      (deriv_ordinaryHypergeometric (1 : ℝ) b hb_poles hnorm_γt).symm
  have hd_comp : HasDerivAt
      (fun s : ℝ ↦ ordinaryHypergeometric (1 : ℝ) b (b + 1) (γ * (1 - s)))
      (deriv (ordinaryHypergeometric (1 : ℝ) b (b + 1)) (γ * (1 - t)) * (-γ)) t :=
    hd_F.comp t hd_lin
  refine (hd_pow.mul hd_comp).congr_deriv ?_
  have hpow_split : (1 - t) ^ b = (1 - t) ^ (b - 1) * (1 - t) := by
    conv_lhs => rw [show b = b - 1 + 1 by ring, Real.rpow_add h1mt, Real.rpow_one]
  rw [← mul_deriv_add_ordinaryHypergeometric_one hb_poles hγt, hpow_split]
  ring

/-- **Gauss hypergeometric evaluation of the co-analytic growth integral.** For
`c ∈ Set.Ioo (-1 / 2 : ℝ) 0`, `α ∈ Set.Ioo (0 : ℝ) 1`, and `r ∈ Set.Ico (0 : ℝ) 1`, with
`γ = α / (1 + α)`, the integral of `coanalyticGrowthIntegrand c α` on `0..r` equals the Gauss
hypergeometric expression. -/
theorem integral_coanalyticGrowthIntegrand_eq_hypergeometric {c α r : ℝ}
    (hc : c ∈ Ioo (-1 / 2 : ℝ) 0) (hα : α ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Ico (0 : ℝ) 1) :
    (let γ := α / (1 + α)
    ∫ t in (0 : ℝ)..r, coanalyticGrowthIntegrand c α t =
      (1 - (1 - r) ^ (2 * c - 1)) / (α * (2 * c - 1)) +
        (α - 1 / α) *
          (ordinaryHypergeometric (1 : ℝ) (2 * c - 1) (2 * c) γ -
            (1 - r) ^ (2 * c - 1) *
              ordinaryHypergeometric (1 : ℝ) (2 * c - 1) (2 * c) (γ * (1 - r))) /
          ((1 + α) * (2 * c - 1))) := by
  intro γ
  let b : ℝ := 2 * c - 1
  have hb1_eq : b + 1 = 2 * c := by dsimp [b]; ring
  have hb_ne : b ≠ 0 := by dsimp [b]; linarith [hc.2]
  have hα_ne : α ≠ 0 := hα.1.ne'
  have hb_poles : ∀ k : ℕ, b + 1 + (k : ℝ) ≠ 0 := fun k ↦ by
    rw [hb1_eq]
    rcases k with _ | m
    · simp; linarith [hc.2]
    · push_cast; linarith [hc.1, Nat.cast_nonneg (α := ℝ) m]
  have h1pα : 0 < 1 + α := by linarith [hα.1]
  have h1pα_ne : 1 + α ≠ 0 := h1pα.ne'
  have hγ_pos : 0 < γ := div_pos hα.1 h1pα
  have hγ_lt : γ < 1 := (div_lt_one h1pα).mpr (by linarith)
  let Φ : ℝ → ℝ := fun t ↦
    (1 - (1 - t) ^ b) / (α * b) +
      (α - 1 / α) *
        (ordinaryHypergeometric (1 : ℝ) b (b + 1) γ -
          (1 - t) ^ b * ordinaryHypergeometric (1 : ℝ) b (b + 1) (γ * (1 - t))) /
        ((1 + α) * b)
  have hΦ0 : Φ 0 = 0 := by simp [Φ]
  have hΦ_deriv : ∀ t ∈ uIcc (0 : ℝ) r, HasDerivAt Φ (coanalyticGrowthIntegrand c α t) t := by
    rw [uIcc_of_le hr.1]
    intro t ht
    have ht_lt : t < 1 := ht.2.trans_lt hr.2
    have h1mt : 0 < 1 - t := sub_pos.mpr ht_lt
    have hγt_abs : |γ * (1 - t)| < 1 := by
      rw [abs_of_pos (mul_pos hγ_pos h1mt)]
      exact (mul_le_of_le_one_right hγ_pos.le (by linarith [ht.1])).trans_lt hγ_lt
    have hd1 : HasDerivAt (fun s : ℝ ↦ (1 - (1 - s) ^ b) / (α * b))
        ((1 - t) ^ (b - 1) / α) t := by
      have hd_sub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id' t).const_sub 1
      have hd_pow : HasDerivAt (fun s : ℝ ↦ (1 - s) ^ b) (-b * (1 - t) ^ (b - 1)) t :=
        (hd_sub.rpow_const (p := b) (Or.inl h1mt.ne')).congr_deriv (by ring)
      exact ((hd_pow.const_sub 1).div_const (α * b)).congr_deriv (by field_simp)
    have hd_H := hasDerivAt_rpow_mul_ordinaryHypergeometric_one hb_poles γ ht_lt hγt_abs
    have hd2 := (((hd_H.const_sub (ordinaryHypergeometric (1 : ℝ) b (b + 1) γ)).const_mul
      (α - 1 / α)).div_const ((1 + α) * b))
    refine (hd1.add hd2).congr_deriv ?_
    have h1mγt : 1 - γ * (1 - t) = (1 + α * t) / (1 + α) := by
      dsimp only [γ]; field_simp; ring
    have h1pαt_ne : 1 + α * t ≠ 0 := (by nlinarith [hα.1, ht.1] : 0 < 1 + α * t).ne'
    have hrpow_ne : (1 - t) ^ (2 * (1 - c)) ≠ 0 := (Real.rpow_pos_of_pos h1mt _).ne'
    have hpow_eq : (1 - t) ^ (b - 1) = 1 / (1 - t) ^ (2 * (1 - c)) := by
      rw [show b - 1 = -(2 * (1 - c)) by dsimp [b]; ring, Real.rpow_neg h1mt.le, one_div]
    rw [h1mγt, div_div_eq_mul_div, hpow_eq, coanalyticGrowthIntegrand_apply]
    field_simp
    linear_combination -mul_inv_cancel₀ h1pαt_ne
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hΦ_deriv
    (intervalIntegrable_coanalyticGrowthIntegrand c hα.1.le hr), hΦ0, sub_zero]
  dsimp only [Φ]
  rw [hb1_eq]

/-- **Sharp Gauss hypergeometric growth bound on $\mathcal{H}_c$ when $\omega_f(0) \neq 0$ and
$c \in (-1/2, 0)$.** -/
theorem IsSpecialCloseToConvexHarmonic.norm_coanalyticPart_le_hypergeometric
    {c : ℝ} {f : ℂ → ℂ} (hf : IsSpecialCloseToConvexHarmonic c f)
    (hc : c ∈ Ioo (-1 / 2 : ℝ) 0) (hω0 : harmonicDilatation f 0 ≠ 0)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (let α := ‖harmonicDilatation f 0‖
    let γ := α / (1 + α)
    ‖coanalyticPart f z‖ ≤
      (1 - (1 - ‖z‖) ^ (2 * c - 1)) / (α * (2 * c - 1)) +
        (α - 1 / α) *
          (ordinaryHypergeometric (1 : ℝ) (2 * c - 1) (2 * c) γ -
            (1 - ‖z‖) ^ (2 * c - 1) *
              ordinaryHypergeometric (1 : ℝ) (2 * c - 1) (2 * c) (γ * (1 - ‖z‖))) /
          ((1 + α) * (2 * c - 1))) := by
  intro α γ
  have hα_Ioo : α ∈ Ioo (0 : ℝ) 1 :=
    ⟨norm_pos_iff.mpr hω0,
      hf.isNormalizedSensePreservingHarmonic.norm_harmonicDilatation_lt_one
        (mem_ball_self one_pos)⟩
  exact (hf.norm_coanalyticPart_le_integral hz).trans_eq
    (integral_coanalyticGrowthIntegrand_eq_hypergeometric hc hα_Ioo
      ⟨norm_nonneg z, mem_ball_zero_iff.mp hz⟩)

/-- Radius-parameterized form (`‖z‖ = r`) of
`Papers.arxiv_2606_19022.IsSpecialCloseToConvexHarmonic.norm_coanalyticPart_le_hypergeometric`. -/
theorem IsSpecialCloseToConvexHarmonic.norm_coanalyticPart_le_hypergeometric_of_eq
    {c : ℝ} {f : ℂ → ℂ} (hf : IsSpecialCloseToConvexHarmonic c f)
    (hc : c ∈ Ioo (-1 / 2 : ℝ) 0) (hω0 : harmonicDilatation f 0 ≠ 0)
    {z : ℂ} {r : ℝ} (hz : z ∈ ball (0 : ℂ) 1) (hr : ‖z‖ = r) :
    (let α := ‖harmonicDilatation f 0‖
    let γ := α / (1 + α)
    ‖coanalyticPart f z‖ ≤
      (1 - (1 - r) ^ (2 * c - 1)) / (α * (2 * c - 1)) +
        (α - 1 / α) *
          (ordinaryHypergeometric (1 : ℝ) (2 * c - 1) (2 * c) γ -
            (1 - r) ^ (2 * c - 1) *
              ordinaryHypergeometric (1 : ℝ) (2 * c - 1) (2 * c) (γ * (1 - r))) /
          ((1 + α) * (2 * c - 1))) := by
  subst hr
  exact hf.norm_coanalyticPart_le_hypergeometric hc hω0 hz

/-- Radial attainment of the Gauss hypergeometric growth bound by
`extremalDistortionHarmonic c α` (`c ∈ Set.Ioo (-1 / 2) 0`, `α ∈ Set.Ioo 0 1`, `r ∈ Set.Ico 0 1`).
-/
theorem norm_coanalyticPart_extremalDistortionHarmonic_eq_hypergeometric {c α r : ℝ}
    (hc : c ∈ Ioo (-1 / 2 : ℝ) 0) (hα : α ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Ico (0 : ℝ) 1) :
    (let γ := α / (1 + α)
    ‖coanalyticPart (extremalDistortionHarmonic c α) (r : ℂ)‖ =
      (1 - (1 - r) ^ (2 * c - 1)) / (α * (2 * c - 1)) +
        (α - 1 / α) *
          (ordinaryHypergeometric (1 : ℝ) (2 * c - 1) (2 * c) γ -
            (1 - r) ^ (2 * c - 1) *
              ordinaryHypergeometric (1 : ℝ) (2 * c - 1) (2 * c) (γ * (1 - r))) /
          ((1 + α) * (2 * c - 1))) := by
  intro γ
  rw [(norm_coanalyticPart_extremalDistortionHarmonic_ofReal
      ⟨hc.1.le, hc.2.le⟩ ⟨hα.1.le, hα.2⟩ hr).2.2,
    integral_coanalyticGrowthIntegrand_eq_hypergeometric hc hα hr]

/-- **Algebraic evaluation of the co-analytic growth integral when $\alpha = 0$ and
$c \in [-1/2, 0)$.** For `c ∈ Set.Ico (-1 / 2 : ℝ) 0` and `r ∈ Set.Ico (0 : ℝ) 1`,
$$\int_0^r \frac{t}{(1 - t)^{2(1 - c)}}\,dt =
  \frac{1 - (1 - r)^{2c - 1}}{2c - 1} - \frac{1 - (1 - r)^{2c}}{2c}.$$ -/
theorem integral_coanalyticGrowthIntegrand_zero_eq {c r : ℝ}
    (hc : c ∈ Ico (-1 / 2 : ℝ) 0) (hr : r ∈ Ico (0 : ℝ) 1) :
    ∫ t in (0 : ℝ)..r, coanalyticGrowthIntegrand c 0 t =
      (1 - (1 - r) ^ (2 * c - 1)) / (2 * c - 1) - (1 - (1 - r) ^ (2 * c)) / (2 * c) := by
  have hc_ne : c ≠ 0 := hc.2.ne
  have h2c1_ne : 2 * c - 1 ≠ 0 := by linarith [hc.2]
  let Ψ : ℝ → ℝ := fun t ↦
    (1 - (1 - t) ^ (2 * c - 1)) / (2 * c - 1) - (1 - (1 - t) ^ (2 * c)) / (2 * c)
  have hΨ0 : Ψ 0 = 0 := by simp [Ψ]
  have hΨ_deriv : ∀ t ∈ uIcc (0 : ℝ) r, HasDerivAt Ψ (coanalyticGrowthIntegrand c 0 t) t := by
    rw [uIcc_of_le hr.1]
    intro t ht
    have h1mt : 0 < 1 - t := sub_pos.mpr (ht.2.trans_lt hr.2)
    have hd_sub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id' t).const_sub 1
    have hd1 : HasDerivAt (fun s : ℝ ↦ (1 - (1 - s) ^ (2 * c - 1)) / (2 * c - 1))
        ((1 - t) ^ (2 * c - 2)) t := by
      have hp := (hd_sub.rpow_const (p := 2 * c - 1) (Or.inl h1mt.ne')).const_sub 1
      refine (hp.div_const (2 * c - 1)).congr_deriv ?_
      rw [show 2 * c - 1 - 1 = 2 * c - 2 by ring]
      field_simp
    have hd2 : HasDerivAt (fun s : ℝ ↦ (1 - (1 - s) ^ (2 * c)) / (2 * c))
        ((1 - t) ^ (2 * c - 1)) t := by
      have hp := (hd_sub.rpow_const (p := 2 * c) (Or.inl h1mt.ne')).const_sub 1
      exact (hp.div_const (2 * c)).congr_deriv (by field_simp)
    refine (hd1.sub hd2).congr_deriv ?_
    have hsplit : (1 - t) ^ (2 * c - 1) = (1 - t) ^ (2 * c - 2) * (1 - t) := by
      rw [show 2 * c - 1 = (2 * c - 2) + 1 by ring, Real.rpow_add h1mt, Real.rpow_one]
    have hpow_eq : (1 - t) ^ (2 * c - 2) = 1 / (1 - t) ^ (2 * (1 - c)) := by
      rw [show 2 * c - 2 = -(2 * (1 - c)) by ring, Real.rpow_neg h1mt.le, one_div]
    rw [hsplit, hpow_eq, coanalyticGrowthIntegrand_apply]; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hΨ_deriv
    (intervalIntegrable_coanalyticGrowthIntegrand c le_rfl hr), hΨ0, sub_zero]

/-- **Sharp algebraic co-analytic growth bound when $\omega_f(0) = 0$ and $c \neq 0$.** -/
theorem IsSpecialCloseToConvexHarmonic.norm_coanalyticPart_le_norm_of_dilatation_zero
    {c : ℝ} {f : ℂ → ℂ} (hf : IsSpecialCloseToConvexHarmonic c f) (hc : c ≠ 0)
    (hω0 : harmonicDilatation f 0 = 0) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖coanalyticPart f z‖ ≤
      (1 - (1 - ‖z‖) ^ (2 * c - 1)) / (2 * c - 1) - (1 - (1 - ‖z‖) ^ (2 * c)) / (2 * c) := by
  have hc_Ico : c ∈ Ico (-1 / 2 : ℝ) 0 := ⟨hf.mem_Icc.1, lt_of_le_of_ne hf.mem_Icc.2 hc⟩
  have hle := hf.norm_coanalyticPart_le_integral hz
  rw [hω0, norm_zero] at hle
  exact hle.trans_eq (integral_coanalyticGrowthIntegrand_zero_eq hc_Ico
    ⟨norm_nonneg z, mem_ball_zero_iff.mp hz⟩)

/-- Radius-parameterized form (`‖z‖ = r`) of the sharp algebraic co-analytic growth bound when
`harmonicDilatation f 0 = 0` and `c ≠ 0`. -/
theorem IsSpecialCloseToConvexHarmonic.norm_coanalyticPart_le_of_dilatation_zero
    {c : ℝ} {f : ℂ → ℂ} (hf : IsSpecialCloseToConvexHarmonic c f) (hc : c ≠ 0)
    (hω0 : harmonicDilatation f 0 = 0) {z : ℂ} {r : ℝ}
    (hz : z ∈ ball (0 : ℂ) 1) (hr : ‖z‖ = r) :
    ‖coanalyticPart f z‖ ≤
      (1 - (1 - r) ^ (2 * c - 1)) / (2 * c - 1) - (1 - (1 - r) ^ (2 * c)) / (2 * c) := by
  subst hr
  exact hf.norm_coanalyticPart_le_norm_of_dilatation_zero hc hω0 hz

/-- Radial attainment of the algebraic co-analytic growth bound by
`extremalDistortionHarmonic c 0` (`c ∈ Set.Ico (-1 / 2) 0`, `r ∈ Set.Ico 0 1`). -/
theorem norm_coanalyticPart_extremalDistortionHarmonic_zero_eq {c r : ℝ}
    (hc : c ∈ Ico (-1 / 2 : ℝ) 0) (hr : r ∈ Ico (0 : ℝ) 1) :
    ‖coanalyticPart (extremalDistortionHarmonic c 0) (r : ℂ)‖ =
      (1 - (1 - r) ^ (2 * c - 1)) / (2 * c - 1) - (1 - (1 - r) ^ (2 * c)) / (2 * c) := by
  rw [(norm_coanalyticPart_extremalDistortionHarmonic_ofReal
      ⟨hc.1, hc.2.le⟩ ⟨le_rfl, zero_lt_one⟩ hr).2.2,
    integral_coanalyticGrowthIntegrand_zero_eq hc hr]

/-- For every `c ∈ Set.Ico (-1 / 2 : ℝ) 0` and every `r ∈ Set.Ioo (0 : ℝ) 1`, the mapping
`f = extremalDistortionHarmonic c 0` belongs to `IsSpecialCloseToConvexHarmonic c` with
`harmonicDilatation f 0 = 0`, while the expression with repeated exponent `2 * c - 1` is strictly
smaller than `‖coanalyticPart f (r : ℂ)‖`. -/
theorem counterexample_printed_growth_dilatation_zero {c r : ℝ}
    (hc : c ∈ Ico (-1 / 2 : ℝ) 0) (hr : r ∈ Ioo (0 : ℝ) 1) :
    (let f := extremalDistortionHarmonic c 0
    IsSpecialCloseToConvexHarmonic c f ∧
      harmonicDilatation f 0 = 0 ∧
      (r : ℂ) ∈ ball (0 : ℂ) 1 ∧
      ‖(r : ℂ)‖ = r ∧
      (1 - (1 - r) ^ (2 * c - 1)) / (2 * c - 1) -
        (1 - (1 - r) ^ (2 * c - 1)) / (2 * c) < ‖coanalyticPart f (r : ℂ)‖) := by
  intro f
  obtain ⟨hf_mem, _, _, hdil, _⟩ :=
    isSpecialCloseToConvexHarmonic_extremalDistortionHarmonic ⟨hc.1, hc.2.le⟩ ⟨le_rfl, zero_lt_one⟩
  have hr_norm : ‖(r : ℂ)‖ = r := Complex.norm_of_nonneg hr.1.le
  have hr_mem : (r : ℂ) ∈ ball (0 : ℂ) 1 := by rw [mem_ball_zero_iff, hr_norm]; exact hr.2
  have hdil0 : harmonicDilatation f 0 = 0 := by
    rw [hdil 0 (mem_ball_self one_pos), extremalDistortionDilatation_apply]; simp
  refine ⟨hf_mem, hdil0, hr_mem, hr_norm, ?_⟩
  have hc_ne : c ≠ 0 := hc.2.ne
  have h2c1_neg : 2 * c - 1 < 0 := by linarith [hc.2]
  have h2c1_ne : 2 * c - 1 ≠ 0 := h2c1_neg.ne
  have hpow_gt_one : 1 < (1 - r) ^ (2 * c - 1) := by
    simpa using Real.rpow_lt_rpow_of_exponent_gt (sub_pos.mpr hr.2) (by linarith [hr.1]) h2c1_neg
  have hcomb : (1 - (1 - r) ^ (2 * c - 1)) / (2 * c - 1) -
      (1 - (1 - r) ^ (2 * c - 1)) / (2 * c) =
      (1 - (1 - r) ^ (2 * c - 1)) / ((2 * c - 1) * (2 * c)) := by
    field_simp; ring
  have hlhs_neg : (1 - (1 - r) ^ (2 * c - 1)) / (2 * c - 1) -
      (1 - (1 - r) ^ (2 * c - 1)) / (2 * c) < 0 := by
    rw [hcomb]
    exact div_neg_of_neg_of_pos (sub_neg.mpr hpow_gt_one)
      (mul_pos_of_neg_of_neg h2c1_neg (by linarith [hc.2]))
  exact hlhs_neg.trans_le (norm_nonneg _)

/-- At the boundary parameter `c = 0` with `α = 0`, the co-analytic growth integral acquires a
logarithmic term, expressed exponentially without `log` as
`Real.exp (r / (1 - r) - ‖coanalyticPart (extremalDistortionHarmonic 0 0) (r : ℂ)‖) = 1 / (1 - r)`
for every `r ∈ Set.Ico (0 : ℝ) 1`. -/
theorem exp_sub_norm_coanalyticPart_extremalDistortionHarmonic_zero {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) :
    Real.exp (r / (1 - r) - ‖coanalyticPart (extremalDistortionHarmonic 0 0) (r : ℂ)‖) =
      1 / (1 - r) := by
  rw [(norm_coanalyticPart_extremalDistortionHarmonic_ofReal
    (by norm_num) ⟨le_rfl, zero_lt_one⟩ hr).2.2]
  let Λ : ℝ → ℝ := fun t ↦ (1 - t)⁻¹ - 1 + Real.log (1 - t)
  have hΛ0 : Λ 0 = 0 := by simp [Λ]
  have hΛ_deriv : ∀ t ∈ uIcc (0 : ℝ) r, HasDerivAt Λ (coanalyticGrowthIntegrand 0 0 t) t := by
    rw [uIcc_of_le hr.1]
    intro t ht
    have h1mt : 0 < 1 - t := sub_pos.mpr (ht.2.trans_lt hr.2)
    have h1mt_ne : 1 - t ≠ 0 := h1mt.ne'
    have hd_sub : HasDerivAt (fun s : ℝ ↦ 1 - s) (-1) t := (hasDerivAt_id t).const_sub 1
    have hd_inv : HasDerivAt (fun s : ℝ ↦ (1 - s)⁻¹) (((1 - t) ^ 2)⁻¹) t :=
      (hd_sub.inv h1mt_ne).congr_deriv (by ring)
    have hd_log : HasDerivAt (fun s : ℝ ↦ Real.log (1 - s)) (-1 / (1 - t)) t :=
      (hd_sub.log h1mt_ne).congr_deriv (by ring)
    refine ((hd_inv.sub_const 1).add hd_log).congr_deriv ?_
    rw [coanalyticGrowthIntegrand_apply]
    simp only [sub_zero, mul_one, zero_add, zero_mul, add_zero, div_one, Real.rpow_two]
    field_simp; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hΛ_deriv
    (intervalIntegrable_coanalyticGrowthIntegrand 0 le_rfl hr), hΛ0, sub_zero]
  have h1mr : 0 < 1 - r := sub_pos.mpr hr.2
  have h1mr_ne : 1 - r ≠ 0 := h1mr.ne'
  have hdiff : r / (1 - r) - Λ r = -Real.log (1 - r) := by dsimp only [Λ]; field_simp; ring
  rw [hdiff, Real.exp_neg, Real.exp_log h1mr, one_div]

/-- Concrete witness at `c = 0`, `α = 0`, `r = 1 / 2`: `extremalDistortionHarmonic 0 0` belongs to
`IsSpecialCloseToConvexHarmonic 0` with `harmonicDilatation ... 0 = 0` and satisfies
`‖coanalyticPart (extremalDistortionHarmonic 0 0) (1 / 2 : ℂ)‖ ∈ Set.Ioo (3 / 10) (2 / 5)`
(whereas division by `2 * 0 = 0` in the algebraic formula evaluates to `1`). -/
theorem three_tenths_lt_norm_coanalyticPart_extremalDistortionHarmonic_zero_half :
    IsSpecialCloseToConvexHarmonic 0 (extremalDistortionHarmonic 0 0) ∧
      harmonicDilatation (extremalDistortionHarmonic 0 0) 0 = 0 ∧
      ‖coanalyticPart (extremalDistortionHarmonic 0 0) (1 / 2 : ℂ)‖ ∈
        Ioo (3 / 10 : ℝ) (2 / 5 : ℝ) ∧
      (1 - (1 - (1 / 2 : ℝ)) ^ (2 * (0 : ℝ) - 1)) / (2 * (0 : ℝ) - 1) -
        (1 - (1 - (1 / 2 : ℝ)) ^ (2 * (0 : ℝ))) / (2 * (0 : ℝ)) = 1 := by
  obtain ⟨hf_mem, _, _, hdil, _⟩ :=
    isSpecialCloseToConvexHarmonic_extremalDistortionHarmonic (c := 0) (α := 0)
      (by norm_num) ⟨le_rfl, zero_lt_one⟩
  have hdil0 : harmonicDilatation (extremalDistortionHarmonic 0 0) 0 = 0 := by
    rw [hdil 0 (mem_ball_self one_pos), extremalDistortionDilatation_apply]; simp
  have hexp := exp_sub_norm_coanalyticPart_extremalDistortionHarmonic_zero
    (r := 1 / 2) (by norm_num)
  rw [show (1 / 2 : ℝ) / (1 - 1 / 2) = 1 by norm_num,
    show 1 / (1 - (1 / 2 : ℝ)) = (2 : ℝ) by norm_num,
    show ((1 / 2 : ℝ) : ℂ) = (1 / 2 : ℂ) by norm_num] at hexp
  have hexp_gt : (2 : ℝ) < Real.exp (7 / 10) := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 7 / 10) 4
    have hval : (2 : ℝ) < ∑ i ∈ range 4, (7 / 10 : ℝ) ^ i / (i.factorial : ℝ) := by
      norm_num [Finset.sum_range_succ, Nat.factorial]
    exact hval.trans_le hsum
  have hexp_lt : Real.exp (3 / 5) < (2 : ℝ) := by
    have h1 : (4 / 5 : ℝ) ≤ Real.exp (-1 / 5) := by
      linarith [Real.add_one_le_exp (-1 / 5 : ℝ)]
    have h3 : (64 / 125 : ℝ) ≤ Real.exp (-3 / 5) := by
      calc (64 / 125 : ℝ) = (4 / 5 : ℝ) ^ 3 := by norm_num
        _ ≤ (Real.exp (-1 / 5)) ^ 3 := pow_le_pow_left₀ (by norm_num) h1 3
        _ = Real.exp (-3 / 5) := by rw [← Real.exp_nat_mul]; norm_num
    have hmul : (64 / 125 : ℝ) * Real.exp (3 / 5) ≤ 1 := by
      calc (64 / 125 : ℝ) * Real.exp (3 / 5) ≤ Real.exp (-3 / 5) * Real.exp (3 / 5) :=
            mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; norm_num
    linarith
  rw [← hexp, Real.exp_lt_exp] at hexp_gt hexp_lt
  refine ⟨hf_mem, hdil0, ⟨by linarith, by linarith⟩, ?_⟩
  rw [show (2 : ℝ) * 0 - 1 = -1 by norm_num, show (2 : ℝ) * 0 = 0 by norm_num,
    Real.rpow_neg_one, Real.rpow_zero]
  norm_num

/-- At the boundary parameter `c = -1 / 2`, the rising factorial `(2 * c)_n = (-1)_n` vanishes for
every `n ≥ 2`. -/
theorem ascPochhammer_two_mul_neg_half_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    (ascPochhammer ℝ n).eval (2 * (-1 / 2 : ℝ)) = 0 := by
  rw [show 2 * (-1 / 2 : ℝ) = -((1 : ℕ) : ℝ) by norm_num]
  exact ascPochhammer_eval_neg_natCast_of_lt (by omega)

end CoanalyticGrowth

end Papers.arxiv_2606_19022
