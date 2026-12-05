module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Meikle, Adri Olde Daalhuis,
   "Second-Order Linear $q$-Difference Equations", arXiv:2611.12688 (v1),
   https://arxiv.org/abs/2611.12688v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.QCalculus.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2611_12688.AnalyticKummer
public import Papers.arxiv_2611_12688.Defs
public import Papers.arxiv_2611_12688.HypergeometricCauchyHeineHalfPlane
public import Papers.arxiv_2611_12688.HypergeometricCauchyHeineKernel
public import TauCeti.Analysis.SpecialFunctions.QPochhammer

import PaperLib.Analysis.SectorialCalculus.Sector
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Papers.arxiv_2611_12688.CoeffBounds
import Papers.arxiv_2611_12688.ExactSolutions
import Papers.arxiv_2611_12688.HypergeometricCauchyHeineContours
import Papers.arxiv_2611_12688.HypergeometricCauchyHeineStrip
import Papers.arxiv_2611_12688.HypergeometricConnections
import Papers.arxiv_2611_12688.HyperterminantKernels
import Papers.arxiv_2611_12688.StokesMonodromy

/-!
# Cauchy–Heine Integral Representations on $(0, \infty)$ for ${}_2\phi_0$ (§10)

This module formalizes the Cauchy–Heine integral representation `\eqref{UqCauchyHeine}` for
the $q$-Kummer resummations $\mathrm{U}_{q,E}(a, b; x)$ and $\mathrm{U}_{q,\theta}(a, b; x)$
of ${}_2\phi_0(a, b; -; q, x)$ (`main.tex` L968–1010) on the full cut plane
$\mathbb{C} \setminus (-\infty, 0]$:

* `uKumMeromE_eq_cauchyHeine_Ioi`, `uKumE_eq_cauchyHeine_Ioi`,
  `uKumMeromE_eq_cauchyHeine_phi11_Ioi`, `uKumE_eq_cauchyHeine_phi11_Ioi`
* `uKumMeromTheta_eq_cauchyHeine_Ioi`, `uKumTheta_eq_cauchyHeine_Ioi`,
  `uKumMeromTheta_eq_cauchyHeine_phi11_Ioi`, `uKumTheta_eq_cauchyHeine_phi11_Ioi`
-/

public section

namespace Papers.arxiv_2611_12688

open Complex Filter MeasureTheory Metric Set
open TauCeti (qPochhammer qPochhammerInf)
open QCalculus (phi11)
open scoped BigOperators Real Topology

section MainCauchyHeine

private lemma q_ne_zero_hch {q : ℝ} (hq0 : 0 < q) : (q : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr hq0.ne'

private lemma yELog2Phi0_jump_formula {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b : ℂ}
    (ha0 : a ≠ 0) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    ∀ t : ℝ, 0 < t →
      yELog2Phi0 q a b ((Real.log t : ℂ) - Real.pi * Complex.I) -
          yELog2Phi0 q a b ((Real.log t : ℂ) + Real.pi * Complex.I) =
        2 * Real.pi * Complex.I *
          stokesMult (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) *
          kappaE q ((q : ℂ) ^ 2 * (t : ℂ)) * w2FactorHCH a b (q : ℂ) (-(t : ℂ)) := by
  let a_seq := twoPhi0ACoeff a b
  let b_seq := twoPhi0BCoeff a b
  obtain ⟨M, hM, D, hD, hsum⟩ := exists_bound_sum_dCoeff_mul_alphaCoeff hq0 hq1
    (by positivity : 0 < ‖a + b‖ + 1) (by positivity : 0 < ‖a * b‖ + 1)
    (norm_twoPhi0ACoeff_le a b) (norm_twoPhi0BCoeff_le a b)
  have hy_eq : ∀ {w : ℂ}, w.re < Real.log (q / D) →
      yELog2Phi0 q a b w = ySolELog q a_seq b_seq w := by
    let U_re : Set ℂ := {w : ℂ | w.re < Real.log (q / D)}
    have hU_open : IsOpen U_re := isOpen_lt Complex.continuous_re continuous_const
    have hU_conv : Convex ℝ U_re := by
      intro x hx y hy c d hc hd hcd
      simp only [U_re, Set.mem_ofPred_eq] at hx hy ⊢
      rw [Complex.add_re, Complex.real_smul, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      rcases eq_or_lt_of_le hc with rfl | hc_pos
      · rw [zero_add] at hcd; subst hcd; simpa using hy
      · calc c * x.re + d * y.re < c * Real.log (q / D) + d * Real.log (q / D) :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx hc_pos)
              (mul_le_mul_of_nonneg_left hy.le hd)
          _ = (c + d) * Real.log (q / D) := (add_mul _ _ _).symm
          _ = Real.log (q / D) := by rw [hcd, one_mul]
    have han1 : AnalyticOnNhd ℂ (yELog2Phi0 q a b) U_re :=
      ((differentiable_yELog2Phi0 hq0 hq1 ha.le hb).differentiableOn.mono
        (Set.subset_univ _)).analyticOnNhd hU_open
    have han2 : AnalyticOnNhd ℂ (ySolELog q a_seq b_seq) U_re :=
      (analyticOnNhd_ySolELog hq0 hq1 hM.le hD hsum).mono fun w (hw : w ∈ U_re) ↦ by
        change ‖Complex.exp w‖ < q / D
        rw [Complex.norm_exp]
        exact (Real.exp_lt_exp.mpr hw).trans_eq (Real.exp_log (div_pos hq0 hD))
    let w_sm : ℂ := (Real.log (q / D / 2) : ℂ)
    have hw_sm_mem : w_sm ∈ U_re := by
      simp only [U_re, Set.mem_ofPred_eq, w_sm, Complex.ofReal_re]
      exact Real.log_lt_log (by positivity) (by linarith [div_pos hq0 hD])
    have hev : ∀ᶠ w in 𝓝 w_sm, yELog2Phi0 q a b w = ySolELog q a_seq b_seq w := by
      have hstrip_open : IsOpen {w : ℂ | -Real.pi < w.im ∧ w.im < Real.pi} :=
        (isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)
      refine Eventually.mono
        ((hU_open.inter hstrip_open).mem_nhds ⟨hw_sm_mem, by simp [w_sm, Real.pi_pos]⟩)
        fun w hw ↦ ?_
      have hw_abs : |w.im| < Real.pi := abs_lt.mpr hw.2
      have hw_rad : ‖Complex.exp w‖ < q / D := by
        rw [Complex.norm_exp]
        exact (Real.exp_lt_exp.mpr hw.1).trans_eq (Real.exp_log (div_pos hq0 hD))
      have hw_slit : Complex.exp w ∈ Complex.slitPlane :=
        Complex.openSector_subset_slitPlane le_rfl (exp_mem_openSector_of_im_lt_hch hw_abs)
      rw [yELog2Phi0_eq_uKumMeromE hq0 hq1 ha.le hb hw_abs,
        uKumMeromE_eq_ySolE hq0 hq1 hM.le hD a b hsum hw_slit hw_rad,
        ySolELog_eq_ySolE hq0 hq1 hM.le hD hsum hw_abs hw_rad]
    exact fun {w} hw ↦ han1.eqOn_of_preconnected_of_eventuallyEq han2 hU_conv.isPreconnected
      hw_sm_mem hev hw
  let α_rot : ℝ := 3 * Real.pi / 4
  have hα_pos : 0 < α_rot := by dsimp [α_rot]; positivity
  have hα_lt : α_rot < Real.pi := by dsimp [α_rot]; linarith [Real.pi_pos]
  let S_strip : Set ℂ := {w : ℂ | |w.im| < Real.pi}
  have hS_open : IsOpen S_strip := by
    rw [show S_strip = Complex.im ⁻¹' Set.Ioo (-Real.pi) Real.pi by
      ext w; simp [S_strip, abs_lt]]
    exact isOpen_Ioo.preimage Complex.continuous_im
  have hS_conv : Convex ℝ S_strip := by
    intro x hx y hy c d hc hd hcd
    simp only [S_strip, Set.mem_ofPred_eq] at hx hy ⊢
    rw [Complex.add_im, Complex.real_smul, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero]
    have := abs_add_le (c * x.im) (d * y.im)
    rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hd] at this
    have hlt : c * |x.im| + d * |y.im| < Real.pi := by
      rcases eq_or_lt_of_le hc with rfl | hc_pos
      · rw [zero_add] at hcd; subst hcd; simpa using hy
      · calc c * |x.im| + d * |y.im| < c * Real.pi + d * Real.pi :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx hc_pos)
              (mul_le_mul_of_nonneg_left hy.le hd)
          _ = (c + d) * Real.pi := (add_mul _ _ _).symm
          _ = Real.pi := by rw [hcd, one_mul]
    exact this.trans_lt hlt
  have hanL : AnalyticOnNhd ℂ (fun w ↦
      yELog2Phi0 q a b (w - Real.pi * Complex.I) -
        yELog2Phi0 q a b (w + Real.pi * Complex.I)) S_strip :=
    (((differentiable_yELog2Phi0 hq0 hq1 ha.le hb).comp
      (differentiable_id.sub_const _)).sub
      ((differentiable_yELog2Phi0 hq0 hq1 ha.le hb).comp
      (differentiable_id.add_const _))).differentiableOn.analyticOnNhd hS_open
  have hanR : AnalyticOnNhd ℂ (fun w ↦
      2 * Real.pi * Complex.I * stokesMult (q : ℂ) a_seq b_seq *
        kappaE q ((q : ℂ) ^ 2 * Complex.exp w) * w2FactorHCH a b (q : ℂ) (-Complex.exp w))
      S_strip := by
    refine DifferentiableOn.analyticOnNhd ?_ hS_open
    intro w hw
    have hexp_slit : Complex.exp w ∈ Complex.slitPlane :=
      Complex.openSector_subset_slitPlane le_rfl (exp_mem_openSector_of_im_lt_hch hw)
    have hq2_slit : (q : ℂ) ^ 2 * Complex.exp w ∈ Complex.slitPlane :=
      slitPlane_mul_ofReal_pos_hch (pow_pos hq0 2) hexp_slit |> fun h ↦ by
        simpa [Complex.ofReal_pow] using h
    have hdκ : DifferentiableAt ℂ (fun ζ ↦ kappaE q ((q : ℂ) ^ 2 * Complex.exp ζ)) w :=
      ((differentiableOn_kappaE_slitPlane hq0 hq1).differentiableAt
        (Complex.isOpen_slitPlane.mem_nhds hq2_slit)).comp w
        (differentiableAt_id.cexp.const_mul _)
    have hdw2 : DifferentiableAt ℂ (fun ζ ↦ w2FactorHCH a b (q : ℂ) (-Complex.exp ζ)) w :=
      ((differentiable_w2FactorHCH hq0 hq1 a b).differentiableAt).comp w
        differentiableAt_id.cexp.neg
    exact ((hdκ.const_mul _).mul hdw2).differentiableWithinAt
  let r_small : ℝ := min (q / D) ((‖b‖ * q ^ 2 + 1)⁻¹) / 2
  have hr_small_pos : 0 < r_small := by positivity
  let w_pt : ℂ := (Real.log r_small : ℂ) + (Real.pi / 4 : ℝ) * Complex.I
  have hw_pt_mem : w_pt ∈ S_strip := by
    simp only [S_strip, Set.mem_ofPred_eq, w_pt, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero, zero_add, Complex.ofReal_re]
    rw [abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 4)]
    linarith [Real.pi_pos]
  have hev_pt : ∀ᶠ w in 𝓝 w_pt,
      yELog2Phi0 q a b (w - Real.pi * Complex.I) -
          yELog2Phi0 q a b (w + Real.pi * Complex.I) =
        2 * Real.pi * Complex.I * stokesMult (q : ℂ) a_seq b_seq *
          kappaE q ((q : ℂ) ^ 2 * Complex.exp w) * w2FactorHCH a b (q : ℂ) (-Complex.exp w) := by
    let U : Set ℂ := {w : ℂ | 0 < w.im ∧ w.im < Real.pi / 2 ∧
      ‖Complex.exp w‖ < min (q / D) ((‖b‖ * q ^ 2 + 1)⁻¹)}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const Complex.continuous_im).inter
        ((isOpen_lt Complex.continuous_im continuous_const).inter
        (isOpen_lt Complex.continuous_exp.norm continuous_const))
    have hU_mem : w_pt ∈ U := by
      refine ⟨by simp [w_pt, Real.pi_pos], by simp [w_pt]; linarith [Real.pi_pos], ?_⟩
      rw [show ‖Complex.exp w_pt‖ = r_small by
        simp [w_pt, Complex.norm_exp, Real.exp_log hr_small_pos]]
      dsimp [r_small]
      linarith [lt_min (div_pos hq0 hD) (inv_pos.mpr (by positivity : 0 < ‖b‖ * q ^ 2 + 1))]
    refine Eventually.mono (hU_open.mem_nhds hU_mem) fun w hw ↦ ?_
    let w₀ : ℂ := w - Real.pi * Complex.I
    have hw₀_lo : -Real.pi < w₀.im := by simp [w₀]; linarith [hw.1]
    have hw₀_hi : w₀.im < 0 := by simp [w₀]; linarith [hw.2.1, Real.pi_pos]
    have hα_lo : Real.pi + w₀.im < α_rot := by
      simp [w₀, α_rot]; linarith [hw.2.1]
    have hexp_w₀ : Complex.exp w₀ = -Complex.exp w := by
      dsimp [w₀]; rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_neg,
        Complex.exp_pi_mul_I]; ring
    have hw₀_rad : ‖Complex.exp w₀‖ < q / D := by
      rw [hexp_w₀, norm_neg]; exact hw.2.2.trans_le (min_le_left _ _)
    have hw_re_lt : w.re < Real.log (q / D) := by
      rw [← Real.log_exp w.re]
      exact Real.log_lt_log (Real.exp_pos _) (by
        rw [← Complex.norm_exp]; exact hw.2.2.trans_le (min_le_left _ _))
    have hsub := ySolE_sub_ySolRotE hq0 hq1 hM.le hD hα_lt hsum hw₀_lo hw₀_hi hα_lo hw₀_rad
    have hy1 : ySolE q a_seq b_seq (Complex.exp w₀) = yELog2Phi0 q a b w₀ := by
      have hw₀_abs : |w₀.im| < Real.pi := abs_lt.mpr ⟨hw₀_lo, hw₀_hi.trans Real.pi_pos⟩
      have hw₀_re : w₀.re < Real.log (q / D) := by simpa [w₀] using hw_re_lt
      rw [hy_eq hw₀_re, ySolELog_eq_ySolE hq0 hq1 hM.le hD hsum hw₀_abs hw₀_rad]
    have hy2 : ySolRotE q a_seq b_seq α_rot (w₀ + 2 * Real.pi * Complex.I) =
        yELog2Phi0 q a b (w + Real.pi * Complex.I) := by
      have hw2_eq : w₀ + 2 * Real.pi * Complex.I = w + Real.pi * Complex.I := by
        dsimp [w₀]; ring
      rw [hw2_eq]
      have him_lo : α_rot - Real.pi < (w + Real.pi * Complex.I).im := by
        simp [α_rot]; linarith [hw.1, Real.pi_pos]
      have him_hi : (w + Real.pi * Complex.I).im < Real.pi + α_rot := by
        simp [α_rot]; linarith [hw.2.1, Real.pi_pos]
      have hw2_rad : ‖Complex.exp (w + Real.pi * Complex.I)‖ < q / D := by
        rw [Complex.exp_add, Complex.exp_pi_mul_I, mul_neg_one, norm_neg]
        exact hw.2.2.trans_le (min_le_left _ _)
      have hw2_re : (w + Real.pi * Complex.I).re < Real.log (q / D) := by
        simpa using hw_re_lt
      rw [← ySolELog_eq_ySolRotE hq0 hq1 hM.le hD hα_pos hα_lt hsum him_lo him_hi hw2_rad,
        hy_eq hw2_re]
    have hu_eq : uSol (q : ℂ) a_seq b_seq (Complex.exp w₀) =
        w2FactorHCH a b (q : ℂ) (-Complex.exp w) := by
      rw [hexp_w₀]
      refine uSol_twoPhi0_eq_w2FactorHCH_of_small hq0 hq1 ha0 ?_
      rw [norm_neg]
      have hlt : ‖Complex.exp w‖ < (‖b‖ * q ^ 2 + 1)⁻¹ := hw.2.2.trans_le (min_le_right _ _)
      calc ‖b‖ * q ^ 2 * ‖Complex.exp w‖
          ≤ (‖b‖ * q ^ 2) * (‖b‖ * q ^ 2 + 1)⁻¹ :=
            mul_le_mul_of_nonneg_left hlt.le (by positivity)
        _ < (‖b‖ * q ^ 2 + 1) * (‖b‖ * q ^ 2 + 1)⁻¹ := by
            gcongr; linarith [norm_nonneg b, sq_nonneg q]
        _ = 1 := mul_inv_cancel₀ (by positivity)
    have hk_eq : Complex.exp (w₀ + Real.pi * Complex.I) * (q : ℂ) ^ 2 =
        (q : ℂ) ^ 2 * Complex.exp w := by
      dsimp [w₀]; rw [show w - Real.pi * Complex.I + Real.pi * Complex.I = w by ring, mul_comm]
    rw [hy1, hy2, hu_eq, hk_eq] at hsub
    exact hsub
  have heq_on := hanL.eqOn_of_preconnected_of_eventuallyEq hanR hS_conv.isPreconnected hw_pt_mem
    hev_pt
  intro t ht
  have ht_mem : (Real.log t : ℂ) ∈ S_strip := by
    simp [S_strip, Real.pi_pos]
  have h := heq_on ht_mem
  simpa [← Complex.ofReal_exp, Real.exp_log ht] using h

private lemma yRotTheta2Phi0_jump_formula {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b : ℂ}
    (ha0 : a ≠ 0) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    ∀ t : ℝ, 0 < t →
      yRotTheta2Phi0 q a b (-Real.pi / 2) ((Real.log t : ℂ) - Real.pi * Complex.I) -
          yRotTheta2Phi0 q a b (Real.pi / 2) ((Real.log t : ℂ) + Real.pi * Complex.I) =
        2 * Real.pi * Complex.I *
          stokesMult (q : ℂ) (twoPhi0ACoeff a b) (twoPhi0BCoeff a b) *
          kappaTheta q ((q : ℂ) ^ 2 * (t : ℂ)) * w2FactorHCH a b (q : ℂ) (-(t : ℂ)) := by
  let a_seq := twoPhi0ACoeff a b
  let b_seq := twoPhi0BCoeff a b
  obtain ⟨M, hM, D, hD, hsum⟩ := exists_bound_sum_dCoeff_mul_alphaCoeff hq0 hq1
    (by positivity : 0 < ‖a + b‖ + 1) (by positivity : 0 < ‖a * b‖ + 1)
    (norm_twoPhi0ACoeff_le a b) (norm_twoPhi0BCoeff_le a b)
  let α_rot : ℝ := 3 * Real.pi / 4
  have hα_pos : 0 < α_rot := by dsimp [α_rot]; positivity
  have hα_lt : α_rot < Real.pi := by dsimp [α_rot]; linarith [Real.pi_pos]
  have hpi2_abs : |Real.pi / 2| ≤ Real.pi / 2 :=
    (abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2)).le
  have hmpi2_abs : |-Real.pi / 2| ≤ Real.pi / 2 := by
    rw [neg_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2)]
  have hplus_eq_rot : ∀ {w : ℂ}, -Real.pi / 4 < w.im → w.im < 3 * Real.pi / 2 →
      w.re < Real.log (q / D) →
      yRotTheta2Phi0 q a b (Real.pi / 2) w = ySolRotTheta q a_seq b_seq α_rot w := by
    let S₁ : Set ℂ := {w : ℂ | -Real.pi / 4 < w.im ∧ w.im < 3 * Real.pi / 2 ∧
      w.re < Real.log (q / D)}
    have hS₁_open : IsOpen S₁ :=
      (isOpen_lt continuous_const Complex.continuous_im).inter
        ((isOpen_lt Complex.continuous_im continuous_const).inter
        (isOpen_lt Complex.continuous_re continuous_const))
    have hS₁_conv : Convex ℝ S₁ := by
      intro x hx y hy c d hc hd hcd
      simp only [S₁, Set.mem_ofPred_eq, Complex.add_im, Complex.add_re, Complex.real_smul,
        Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        sub_zero] at hx hy ⊢
      refine ⟨?_, ?_, ?_⟩
      · rcases eq_or_lt_of_le hc with rfl | hc_pos
        · rw [zero_add] at hcd; subst hcd; simpa using hy.1
        · calc -Real.pi / 4 = (c + d) * (-Real.pi / 4) := by rw [hcd, one_mul]
            _ = c * (-Real.pi / 4) + d * (-Real.pi / 4) := add_mul _ _ _
            _ < c * x.im + d * y.im := add_lt_add_of_lt_of_le
                (mul_lt_mul_of_pos_left hx.1 hc_pos) (mul_le_mul_of_nonneg_left hy.1.le hd)
      · rcases eq_or_lt_of_le hc with rfl | hc_pos
        · rw [zero_add] at hcd; subst hcd; simpa using hy.2.1
        · calc c * x.im + d * y.im < c * (3 * Real.pi / 2) + d * (3 * Real.pi / 2) :=
              add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx.2.1 hc_pos)
                (mul_le_mul_of_nonneg_left hy.2.1.le hd)
            _ = (c + d) * (3 * Real.pi / 2) := (add_mul _ _ _).symm
            _ = 3 * Real.pi / 2 := by rw [hcd, one_mul]
      · rcases eq_or_lt_of_le hc with rfl | hc_pos
        · rw [zero_add] at hcd; subst hcd; simpa using hy.2.2
        · calc c * x.re + d * y.re < c * Real.log (q / D) + d * Real.log (q / D) :=
              add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx.2.2 hc_pos)
                (mul_le_mul_of_nonneg_left hy.2.2.le hd)
            _ = (c + d) * Real.log (q / D) := (add_mul _ _ _).symm
            _ = Real.log (q / D) := by rw [hcd, one_mul]
    have han1 : AnalyticOnNhd ℂ (yRotTheta2Phi0 q a b (Real.pi / 2)) S₁ :=
      ((yRotTheta2Phi0_differentiableOn hq0 hq1 ha hb hpi2_abs).mono
        fun w hw ↦ ⟨by linarith [hw.1, Real.pi_pos], by linarith [hw.2.1]⟩).analyticOnNhd hS₁_open
    have han2 : AnalyticOnNhd ℂ (ySolRotTheta q a_seq b_seq α_rot) S₁ :=
      ((differentiableOn_ySolRotTheta hq0 hq1 hM.le hD hα_pos hα_lt hsum).mono
        fun w hw ↦ ⟨by dsimp [α_rot]; linarith [hw.1, Real.pi_pos],
          by dsimp [α_rot]; linarith [hw.2.1, Real.pi_pos], by
            rw [Complex.norm_exp]
            exact (Real.exp_lt_exp.mpr hw.2.2).trans_eq
              (Real.exp_log (div_pos hq0 hD))⟩).analyticOnNhd hS₁_open
    let w_pt : ℂ := (Real.log (q / D / 2) : ℂ) + (Real.pi / 4 : ℝ) * Complex.I
    have hw_pt_mem : w_pt ∈ S₁ := by
      refine ⟨by simp [w_pt]; linarith [Real.pi_pos], by simp [w_pt]; linarith [Real.pi_pos], ?_⟩
      simp only [w_pt, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      exact Real.log_lt_log (by positivity) (by linarith [div_pos hq0 hD])
    have hev : ∀ᶠ w in 𝓝 w_pt,
        yRotTheta2Phi0 q a b (Real.pi / 2) w = ySolRotTheta q a_seq b_seq α_rot w := by
      have hU_open : IsOpen {w : ℂ | 0 < w.im ∧ w.im < Real.pi / 2 ∧ ‖Complex.exp w‖ < q / D} :=
        (isOpen_lt continuous_const Complex.continuous_im).inter
          ((isOpen_lt Complex.continuous_im continuous_const).inter
          (isOpen_lt Complex.continuous_exp.norm continuous_const))
      have hU_mem : w_pt ∈ {w : ℂ | 0 < w.im ∧ w.im < Real.pi / 2 ∧ ‖Complex.exp w‖ < q / D} :=
        ⟨by simp [w_pt, Real.pi_pos], by simp [w_pt]; linarith [Real.pi_pos], by
          simp [w_pt, Complex.norm_exp, Real.exp_log (by positivity : 0 < q / D / 2)]
          linarith [div_pos hq0 hD]⟩
      refine Eventually.mono (hU_open.mem_nhds hU_mem) fun w hw ↦ ?_
      have hw_im : |w.im| < Real.pi / 2 := abs_lt.mpr ⟨by linarith [hw.1, Real.pi_pos], hw.2.1⟩
      have hwα : |Real.pi / 2 - w.im| < Real.pi / 2 :=
        abs_lt.mpr ⟨by linarith [hw.2.1], by linarith [hw.1]⟩
      have hw_slit : Complex.exp w ∈ Complex.slitPlane :=
        Complex.openSector_subset_slitPlane le_rfl (exp_mem_openSector_of_im_lt_hch
          (hw_im.trans (by linarith [Real.pi_pos])))
      rw [yRotTheta2Phi0_eq_uKumMeromTheta_strip hq0 hq1 ha hb hpi2_abs hw_im hwα,
        uKumMeromTheta_eq_ySolTheta hq0 hq1 hM.le hD a b hsum hw_slit hw.2.2]
      exact (ySolRotTheta_eq_ySolTheta hq0 hq1 hM.le hD hα_pos hα_lt hsum
        (by linarith [hw.1, Real.pi_pos]) (by linarith [hw.2.1, Real.pi_pos]) hw.2.2).symm
    exact fun {w} hw1 hw2 hw3 ↦
      han1.eqOn_of_preconnected_of_eventuallyEq han2 hS₁_conv.isPreconnected hw_pt_mem hev
        ⟨hw1, hw2, hw3⟩
  have hminus_eq_y : ∀ {w : ℂ}, -Real.pi < w.im → w.im < 0 → w.re < Real.log (q / D) →
      yRotTheta2Phi0 q a b (-Real.pi / 2) w = ySolTheta q a_seq b_seq (Complex.exp w) := by
    let S₂ : Set ℂ := {w : ℂ | -Real.pi < w.im ∧ w.im < 0 ∧ w.re < Real.log (q / D)}
    have hS₂_open : IsOpen S₂ :=
      (isOpen_lt continuous_const Complex.continuous_im).inter
        ((isOpen_lt Complex.continuous_im continuous_const).inter
        (isOpen_lt Complex.continuous_re continuous_const))
    have hS₂_conv : Convex ℝ S₂ := by
      intro x hx y hy c d hc hd hcd
      simp only [S₂, Set.mem_ofPred_eq, Complex.add_im, Complex.add_re, Complex.real_smul,
        Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        sub_zero] at hx hy ⊢
      refine ⟨?_, ?_, ?_⟩
      · rcases eq_or_lt_of_le hc with rfl | hc_pos
        · rw [zero_add] at hcd; subst hcd; simpa using hy.1
        · calc -Real.pi = (c + d) * (-Real.pi) := by rw [hcd, one_mul]
            _ = c * (-Real.pi) + d * (-Real.pi) := add_mul _ _ _
            _ < c * x.im + d * y.im := add_lt_add_of_lt_of_le
                (mul_lt_mul_of_pos_left hx.1 hc_pos) (mul_le_mul_of_nonneg_left hy.1.le hd)
      · rcases eq_or_lt_of_le hc with rfl | hc_pos
        · rw [zero_add] at hcd; subst hcd; simpa using hy.2.1
        · calc c * x.im + d * y.im < c * 0 + d * 0 :=
              add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx.2.1 hc_pos)
                (mul_le_mul_of_nonneg_left hy.2.1.le hd)
            _ = 0 := by ring
      · rcases eq_or_lt_of_le hc with rfl | hc_pos
        · rw [zero_add] at hcd; subst hcd; simpa using hy.2.2
        · calc c * x.re + d * y.re < c * Real.log (q / D) + d * Real.log (q / D) :=
              add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx.2.2 hc_pos)
                (mul_le_mul_of_nonneg_left hy.2.2.le hd)
            _ = (c + d) * Real.log (q / D) := (add_mul _ _ _).symm
            _ = Real.log (q / D) := by rw [hcd, one_mul]
    have han1 : AnalyticOnNhd ℂ (yRotTheta2Phi0 q a b (-Real.pi / 2)) S₂ :=
      ((yRotTheta2Phi0_differentiableOn hq0 hq1 ha hb hmpi2_abs).mono
        fun w hw ↦ ⟨by linarith [hw.1], by linarith [hw.2.1, Real.pi_pos]⟩).analyticOnNhd hS₂_open
    have han2 : AnalyticOnNhd ℂ (fun w ↦ ySolTheta q a_seq b_seq (Complex.exp w)) S₂ := by
      refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) hS₂_open
      have hexp_slit : Complex.exp w ∈ Complex.slitPlane :=
        Complex.openSector_subset_slitPlane le_rfl (exp_mem_openSector_of_im_lt_hch
          (abs_lt.mpr ⟨hw.1, hw.2.1.trans Real.pi_pos⟩))
      have hexp_ball : Complex.exp w ∈ Metric.ball (0 : ℂ) (q / D) := by
        rw [Metric.mem_ball, dist_zero_right, Complex.norm_exp]
        exact (Real.exp_lt_exp.mpr hw.2.2).trans_eq (Real.exp_log (div_pos hq0 hD))
      exact ((differentiableOn_ySolTheta_slitPlane hq0 hq1 hM.le hD hsum).differentiableAt
        ((Complex.isOpen_slitPlane.inter Metric.isOpen_ball).mem_nhds
          ⟨hexp_slit, hexp_ball⟩)).comp w
        differentiableAt_id.cexp |>.differentiableWithinAt
    let w_pt : ℂ := (Real.log (q / D / 2) : ℂ) + (-Real.pi / 4 : ℝ) * Complex.I
    have hw_pt_mem : w_pt ∈ S₂ := by
      refine ⟨by simp [w_pt]; linarith [Real.pi_pos], by simp [w_pt]; linarith [Real.pi_pos], ?_⟩
      simp only [w_pt, Complex.add_re, Complex.ofReal_re, Complex.mul_re,
        Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero]
      exact Real.log_lt_log (by positivity) (by linarith [div_pos hq0 hD])
    have hev : ∀ᶠ w in 𝓝 w_pt,
        yRotTheta2Phi0 q a b (-Real.pi / 2) w = ySolTheta q a_seq b_seq (Complex.exp w) := by
      have hU_open : IsOpen {w : ℂ | -Real.pi / 2 < w.im ∧ w.im < 0 ∧ ‖Complex.exp w‖ < q / D} :=
        (isOpen_lt continuous_const Complex.continuous_im).inter
          ((isOpen_lt Complex.continuous_im continuous_const).inter
          (isOpen_lt Complex.continuous_exp.norm continuous_const))
      have hU_mem : w_pt ∈
          {w : ℂ | -Real.pi / 2 < w.im ∧ w.im < 0 ∧ ‖Complex.exp w‖ < q / D} :=
        ⟨by simp [w_pt]; linarith [Real.pi_pos], by simp [w_pt]; linarith [Real.pi_pos], by
          simp [w_pt, Complex.norm_exp, Real.exp_log (by positivity : 0 < q / D / 2)]
          linarith [div_pos hq0 hD]⟩
      refine Eventually.mono (hU_open.mem_nhds hU_mem) fun w hw ↦ ?_
      have hw_im : |w.im| < Real.pi / 2 :=
        abs_lt.mpr ⟨by linarith [hw.1], hw.2.1.trans (by positivity)⟩
      have hwα : |-Real.pi / 2 - w.im| < Real.pi / 2 :=
        abs_lt.mpr ⟨by linarith [hw.2.1], by linarith [hw.1]⟩
      have hw_slit : Complex.exp w ∈ Complex.slitPlane :=
        Complex.openSector_subset_slitPlane le_rfl (exp_mem_openSector_of_im_lt_hch
          (hw_im.trans (by linarith [Real.pi_pos])))
      rw [yRotTheta2Phi0_eq_uKumMeromTheta_strip hq0 hq1 ha hb hmpi2_abs hw_im hwα,
        uKumMeromTheta_eq_ySolTheta hq0 hq1 hM.le hD a b hsum hw_slit hw.2.2]
    exact fun {w} hw1 hw2 hw3 ↦
      han1.eqOn_of_preconnected_of_eventuallyEq han2 hS₂_conv.isPreconnected hw_pt_mem hev
        ⟨hw1, hw2, hw3⟩
  let S_mid : Set ℂ := {w : ℂ | |w.im| < Real.pi / 2}
  have hS_mid_open : IsOpen S_mid := by
    rw [show S_mid = Complex.im ⁻¹' Set.Ioo (-Real.pi / 2) (Real.pi / 2) by
      ext w; simp [S_mid, abs_lt, neg_div]]
    exact isOpen_Ioo.preimage Complex.continuous_im
  have hS_mid_conv : Convex ℝ S_mid := by
    intro x hx y hy c d hc hd hcd
    simp only [S_mid, Set.mem_ofPred_eq] at hx hy ⊢
    rw [Complex.add_im, Complex.real_smul, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    have := abs_add_le (c * x.im) (d * y.im)
    rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hd] at this
    have hlt : c * |x.im| + d * |y.im| < Real.pi / 2 := by
      rcases eq_or_lt_of_le hc with rfl | hc_pos
      · rw [zero_add] at hcd; subst hcd; simpa using hy
      · calc c * |x.im| + d * |y.im| < c * (Real.pi / 2) + d * (Real.pi / 2) :=
            add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx hc_pos)
              (mul_le_mul_of_nonneg_left hy.le hd)
          _ = (c + d) * (Real.pi / 2) := (add_mul _ _ _).symm
          _ = Real.pi / 2 := by rw [hcd, one_mul]
    exact this.trans_lt hlt
  have hanL : AnalyticOnNhd ℂ (fun w ↦
      yRotTheta2Phi0 q a b (-Real.pi / 2) (w - Real.pi * Complex.I) -
        yRotTheta2Phi0 q a b (Real.pi / 2) (w + Real.pi * Complex.I)) S_mid := by
    refine DifferentiableOn.analyticOnNhd (fun w (hw : w ∈ S_mid) ↦ ?_) hS_mid_open
    have hw_abs := abs_lt.mp (show |w.im| < Real.pi / 2 from hw)
    have hd1 : DifferentiableAt ℂ (fun ζ ↦ yRotTheta2Phi0 q a b (-Real.pi / 2)
        (ζ - Real.pi * Complex.I)) w :=
      ((yRotTheta2Phi0_differentiableOn hq0 hq1 ha hb hmpi2_abs).differentiableAt
        (((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)).mem_nhds
          ⟨by simp; linarith [hw_abs.1], by simp; linarith [hw_abs.2, Real.pi_pos]⟩)).comp w
        (differentiableAt_id.sub_const _)
    have hd2 : DifferentiableAt ℂ (fun ζ ↦ yRotTheta2Phi0 q a b (Real.pi / 2)
        (ζ + Real.pi * Complex.I)) w :=
      ((yRotTheta2Phi0_differentiableOn hq0 hq1 ha hb hpi2_abs).differentiableAt
        (((isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)).mem_nhds
          ⟨by simp; linarith [hw_abs.1, Real.pi_pos], by simp; linarith [hw_abs.2]⟩)).comp w
        (differentiableAt_id.add_const _)
    exact (hd1.sub hd2).differentiableWithinAt
  have hanR : AnalyticOnNhd ℂ (fun w ↦
      2 * Real.pi * Complex.I * stokesMult (q : ℂ) a_seq b_seq *
        kappaTheta q ((q : ℂ) ^ 2 * Complex.exp w) * w2FactorHCH a b (q : ℂ) (-Complex.exp w))
      S_mid := by
    refine DifferentiableOn.analyticOnNhd (fun w (hw : w ∈ S_mid) ↦ ?_) hS_mid_open
    have hexp_slit : Complex.exp w ∈ Complex.slitPlane :=
      Complex.openSector_subset_slitPlane le_rfl (exp_mem_openSector_of_im_lt_hch
        (lt_trans hw (by linarith [Real.pi_pos])))
    have hq2_slit : (q : ℂ) ^ 2 * Complex.exp w ∈ Complex.slitPlane := by
      simpa [Complex.ofReal_pow] using slitPlane_mul_ofReal_pos_hch (pow_pos hq0 2) hexp_slit
    have hdκ : DifferentiableAt ℂ (fun ζ ↦ kappaTheta q ((q : ℂ) ^ 2 * Complex.exp ζ)) w :=
      ((differentiableOn_kappaTheta_slitPlane hq0 hq1).differentiableAt
        (Complex.isOpen_slitPlane.mem_nhds hq2_slit)).comp w
        (differentiableAt_id.cexp.const_mul _)
    have hdw2 : DifferentiableAt ℂ (fun ζ ↦ w2FactorHCH a b (q : ℂ) (-Complex.exp ζ)) w :=
      (differentiable_w2FactorHCH hq0 hq1 a b).differentiableAt.comp w differentiableAt_id.cexp.neg
    exact ((hdκ.const_mul _).mul hdw2).differentiableWithinAt
  let r_small : ℝ := min (q / D) ((‖b‖ * q ^ 2 + 1)⁻¹) / 2
  have hr_small_pos : 0 < r_small := by positivity
  let w_pt : ℂ := (Real.log r_small : ℂ) + (Real.pi / 4 : ℝ) * Complex.I
  have hw_pt_mem : w_pt ∈ S_mid := by
    simp only [S_mid, Set.mem_ofPred_eq, w_pt, Complex.add_im, Complex.ofReal_im, Complex.mul_im,
      Complex.I_re, mul_zero, Complex.I_im, mul_one, add_zero, zero_add, Complex.ofReal_re]
    rw [abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 4)]
    linarith [Real.pi_pos]
  have hev_pt : ∀ᶠ w in 𝓝 w_pt,
      yRotTheta2Phi0 q a b (-Real.pi / 2) (w - Real.pi * Complex.I) -
          yRotTheta2Phi0 q a b (Real.pi / 2) (w + Real.pi * Complex.I) =
        2 * Real.pi * Complex.I * stokesMult (q : ℂ) a_seq b_seq *
          kappaTheta q ((q : ℂ) ^ 2 * Complex.exp w) *
          w2FactorHCH a b (q : ℂ) (-Complex.exp w) := by
    let U : Set ℂ := {w : ℂ | 0 < w.im ∧ w.im < Real.pi / 2 ∧
      ‖Complex.exp w‖ < min (q / D) ((‖b‖ * q ^ 2 + 1)⁻¹)}
    have hU_open : IsOpen U :=
      (isOpen_lt continuous_const Complex.continuous_im).inter
        ((isOpen_lt Complex.continuous_im continuous_const).inter
        (isOpen_lt Complex.continuous_exp.norm continuous_const))
    have hU_mem : w_pt ∈ U := by
      refine ⟨by simp [w_pt, Real.pi_pos], by simp [w_pt]; linarith [Real.pi_pos], ?_⟩
      rw [show ‖Complex.exp w_pt‖ = r_small by
        simp [w_pt, Complex.norm_exp, Real.exp_log hr_small_pos]]
      dsimp [r_small]
      linarith [lt_min (div_pos hq0 hD) (inv_pos.mpr (by positivity : 0 < ‖b‖ * q ^ 2 + 1))]
    refine Eventually.mono (hU_open.mem_nhds hU_mem) fun w hw ↦ ?_
    let w₀ : ℂ := w - Real.pi * Complex.I
    have hw₀_lo : -Real.pi < w₀.im := by simp [w₀]; linarith [hw.1]
    have hw₀_hi : w₀.im < 0 := by simp [w₀]; linarith [hw.2.1, Real.pi_pos]
    have hα_lo : Real.pi + w₀.im < α_rot := by simp [w₀, α_rot]; linarith [hw.2.1]
    have hexp_w₀ : Complex.exp w₀ = -Complex.exp w := by
      dsimp [w₀]; rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_neg,
        Complex.exp_pi_mul_I]; ring
    have hw₀_rad : ‖Complex.exp w₀‖ < q / D := by
      rw [hexp_w₀, norm_neg]; exact hw.2.2.trans_le (min_le_left _ _)
    have hw_re_lt : w.re < Real.log (q / D) := by
      rw [← Real.log_exp w.re]
      exact Real.log_lt_log (Real.exp_pos _) (by
        rw [← Complex.norm_exp]; exact hw.2.2.trans_le (min_le_left _ _))
    have hsub := ySolTheta_sub_ySolRotTheta hq0 hq1 hM.le hD hα_lt hsum hw₀_lo hw₀_hi hα_lo hw₀_rad
    have hy1 : ySolTheta q a_seq b_seq (Complex.exp w₀) =
        yRotTheta2Phi0 q a b (-Real.pi / 2) w₀ :=
      (hminus_eq_y hw₀_lo hw₀_hi (by simpa [w₀] using hw_re_lt)).symm
    have hy2 : ySolRotTheta q a_seq b_seq α_rot (w₀ + 2 * Real.pi * Complex.I) =
        yRotTheta2Phi0 q a b (Real.pi / 2) (w + Real.pi * Complex.I) := by
      rw [show w₀ + 2 * Real.pi * Complex.I = w + Real.pi * Complex.I by dsimp [w₀]; ring]
      exact (hplus_eq_rot (by simp; linarith [hw.1, Real.pi_pos])
        (by simp; linarith [hw.2.1]) (by simpa using hw_re_lt)).symm
    have hu_eq : uSol (q : ℂ) a_seq b_seq (Complex.exp w₀) =
        w2FactorHCH a b (q : ℂ) (-Complex.exp w) := by
      rw [hexp_w₀]
      refine uSol_twoPhi0_eq_w2FactorHCH_of_small hq0 hq1 ha0 ?_
      rw [norm_neg]
      have hlt : ‖Complex.exp w‖ < (‖b‖ * q ^ 2 + 1)⁻¹ := hw.2.2.trans_le (min_le_right _ _)
      calc ‖b‖ * q ^ 2 * ‖Complex.exp w‖
          ≤ (‖b‖ * q ^ 2) * (‖b‖ * q ^ 2 + 1)⁻¹ :=
            mul_le_mul_of_nonneg_left hlt.le (by positivity)
        _ < (‖b‖ * q ^ 2 + 1) * (‖b‖ * q ^ 2 + 1)⁻¹ := by
            gcongr; linarith [norm_nonneg b, sq_nonneg q]
        _ = 1 := mul_inv_cancel₀ (by positivity)
    have hk_eq : Complex.exp (w₀ + Real.pi * Complex.I) * (q : ℂ) ^ 2 =
        (q : ℂ) ^ 2 * Complex.exp w := by
      dsimp [w₀]; rw [show w - Real.pi * Complex.I + Real.pi * Complex.I = w by ring, mul_comm]
    rw [hy1, hy2, hu_eq, hk_eq] at hsub
    exact hsub
  have heq_on := hanL.eqOn_of_preconnected_of_eventuallyEq hanR hS_mid_conv.isPreconnected hw_pt_mem
    hev_pt
  intro t ht
  have ht_mem : (Real.log t : ℂ) ∈ S_mid := by simp [S_mid, Real.pi_pos]
  have h := heq_on ht_mem
  simpa [← Complex.ofReal_exp, Real.exp_log ht] using h


/-- Cauchy–Heine integral representation `\eqref{UqCauchyHeine}` for $\mathrm{U}_{q,E}(a, b; x)$
(`main.tex` L1004–1008) on the cut plane $x \in \mathbb{C} \setminus (-\infty, 0]$, expressed in
terms of the globally entire second-solution factor `w2FactorHCH`. -/
theorem uKumMeromE_eq_cauchyHeine_Ioi {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b : ℂ}
    (ha0 : a ≠ 0) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) {x : ℂ} (hx : x ∈ Complex.slitPlane) :
    uKumMeromE q a b x =
      (qPochhammerInf a (q : ℂ) * qPochhammerInf b (q : ℂ) /
          qPochhammerInf (q : ℂ) (q : ℂ)) *
        ∫ t in Set.Ioi (0 : ℝ),
          w2FactorHCH a b (q : ℂ) (-(t : ℂ) / (q : ℂ)) * kappaE q ((q : ℂ) * (t : ℂ)) /
            ((t : ℂ) + x) := by
  let a_seq := twoPhi0ACoeff a b
  let b_seq := twoPhi0BCoeff a b
  let jump : ℝ → ℂ := fun t ↦ stokesMult (q : ℂ) a_seq b_seq *
    kappaE q ((q : ℂ) ^ 2 * (t : ℂ)) * w2FactorHCH a b (q : ℂ) (-(t : ℂ))
  have hjump_cont : ContinuousOn jump (Set.Ioi 0) := by
    intro t ht
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have hq2t : (q : ℂ) ^ 2 * (t : ℂ) ∈ Complex.slitPlane := by
      simpa [Complex.ofReal_pow] using
        Complex.ofReal_mem_slitPlane.mpr (mul_pos (pow_pos hq0 2) ht0)
    have hc1 : ContinuousAt (fun s : ℝ ↦ kappaE q ((q : ℂ) ^ 2 * (s : ℂ))) t :=
      ContinuousAt.comp (g := kappaE q)
        ((differentiableOn_kappaE_slitPlane hq0 hq1).continuousOn.continuousAt
          (Complex.isOpen_slitPlane.mem_nhds hq2t))
        (ContinuousAt.mul continuousAt_const Complex.continuous_ofReal.continuousAt)
    have hc2 : ContinuousAt (fun s : ℝ ↦ w2FactorHCH a b (q : ℂ) (-(s : ℂ))) t :=
      (differentiable_w2FactorHCH hq0 hq1 a b).differentiableAt.continuousAt.comp
        (Complex.continuous_ofReal.continuousAt (x := t)).neg
    exact ((continuousAt_const.mul hc1).mul hc2).continuousWithinAt
  obtain ⟨C_k, hCk, ε, hε, hkbd⟩ := norm_w2FactorHCH_mul_kappaE_le_rpow hq0 hq1 ha0 ha hb
  have hjump_bd : ∃ C_j ≥ (0 : ℝ), ∃ ε' > (0 : ℝ), ∀ t : ℝ, 0 < t →
      ‖jump t‖ ≤ C_j * (1 + t) ^ (-ε') := by
    refine ⟨‖stokesMult (q : ℂ) a_seq b_seq‖ * (C_k * q ^ (-ε)),
      by positivity, ε, hε, fun t ht ↦ ?_⟩
    have h1 := hkbd (q * t) (mul_pos hq0 ht)
    have heq : -(↑(q * t) : ℂ) / (q : ℂ) = -(t : ℂ) := by
      push_cast; field_simp [q_ne_zero_hch hq0]
    have hqeq : (q : ℂ) * (↑(q * t) : ℂ) = (q : ℂ) ^ 2 * (t : ℂ) := by push_cast; ring
    rw [heq, hqeq] at h1
    have hpow : (1 + q * t) ^ (-ε) ≤ q ^ (-ε) * (1 + t) ^ (-ε) := by
      rw [show q ^ (-ε) * (1 + t) ^ (-ε) = (q * (1 + t)) ^ (-ε) from
        (Real.mul_rpow hq0.le (by positivity)).symm]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [hq1]) (by linarith)
    dsimp [jump]
    rw [norm_mul, norm_mul, mul_assoc ‖stokesMult (q : ℂ) a_seq b_seq‖,
      mul_assoc ‖stokesMult (q : ℂ) a_seq b_seq‖]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ‖kappaE q ((q : ℂ) ^ 2 * (t : ℂ))‖ * ‖w2FactorHCH a b (q : ℂ) (-(t : ℂ))‖
        = ‖w2FactorHCH a b (q : ℂ) (-(t : ℂ)) * kappaE q ((q : ℂ) ^ 2 * (t : ℂ))‖ := by
          rw [norm_mul, mul_comm]
      _ ≤ C_k * (1 + q * t) ^ (-ε) := h1
      _ ≤ C_k * (q ^ (-ε) * (1 + t) ^ (-ε)) := mul_le_mul_of_nonneg_left hpow hCk.le
      _ = (C_k * q ^ (-ε)) * (1 + t) ^ (-ε) := by ring
  obtain ⟨C_bd, hCbd, hsmall⟩ := yELog2Phi0_uniform_bound hq0 hq1 ha hb
  have hdec := yELog2Phi0_uniform_decay hq0 hq1 ha hb
  have hupper : ∀ z₀ : ℂ, 0 < z₀.im →
      uKumMeromE q a b ((q : ℂ) * z₀) =
        ∫ t in Set.Ioi (0 : ℝ), jump t / ((t : ℂ) + z₀) := by
    intro z₀ hz₀
    have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im] at hz₀; exact lt_irrefl 0 hz₀
    have hz₀_norm : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀_ne
    have harg_lo : 0 < z₀.arg := by
      rw [Complex.arg_of_im_pos hz₀, Real.arccos_pos, div_lt_one hz₀_norm]
      have hsq : z₀.re ^ 2 < ‖z₀‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
      exact (abs_lt_of_sq_lt_sq' hsq hz₀_norm.le).2
    have harg_hi : z₀.arg < Real.pi := by
      have := Complex.arg_le_pi z₀
      refine lt_of_le_of_ne this fun heq ↦ ?_
      have him := Complex.arg_eq_pi_iff.mp heq
      linarith [him.2]
    let w₀ : ℂ := (Real.log ‖z₀‖ : ℂ) + (z₀.arg : ℂ) * Complex.I
    have hw₀_exp : Complex.exp w₀ = z₀ := by
      dsimp [w₀]; rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hz₀_norm,
        Complex.norm_mul_exp_arg_mul_I]
    have hw₀_im : w₀.im = z₀.arg := by simp [w₀]
    have hstrip := cauchy_heine_strip_limit (yELog2Phi0 q a b) (yELog2Phi0 q a b) jump
      ((differentiable_yELog2Phi0 hq0 hq1 ha.le hb).differentiableOn)
      ((differentiable_yELog2Phi0 hq0 hq1 ha.le hb).differentiableOn)
      (fun _ ↦ rfl)
      (fun t ht ↦ by rw [yELog2Phi0_jump_formula hq0 hq1 ha0 ha hb t ht]; dsimp [jump]; ring)
      ⟨C_bd, hCbd, fun r hr ↦
        ⟨fun θ hθ ↦ hsmall r hr θ (abs_le.mpr ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩),
         fun θ hθ ↦ hsmall r hr θ (abs_le.mpr ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩)⟩⟩
      (fun δ hδ ↦ by
        obtain ⟨R₁, hR₁, hRbd⟩ := hdec δ hδ
        exact ⟨R₁, hR₁, fun R hR ↦
          ⟨fun θ hθ ↦ hRbd R hR θ (abs_le.mpr ⟨by linarith [hθ.1, Real.pi_pos], hθ.2⟩),
           fun θ hθ ↦ hRbd R hR θ (abs_le.mpr ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩)⟩⟩)
      hjump_cont hjump_bd (hw₀_im ▸ harg_lo) (hw₀_im ▸ harg_hi)
    rw [hw₀_exp, yELog2Phi0_eq_uKumMeromE hq0 hq1 ha.le hb
      (by rw [hw₀_im]; exact abs_lt.mpr ⟨by linarith [harg_lo, Real.pi_pos], harg_hi⟩),
      hw₀_exp] at hstrip
    exact hstrip
  have hchange : ∀ ζ : ℂ,
      (∫ t in Set.Ioi (0 : ℝ), jump t / ((t : ℂ) + ζ)) =
        stokesMult (q : ℂ) a_seq b_seq *
          ∫ s in Set.Ioi (0 : ℝ),
            w2FactorHCH a b (q : ℂ) (-(s : ℂ) / (q : ℂ)) * kappaE q ((q : ℂ) * (s : ℂ)) /
              ((s : ℂ) + (q : ℂ) * ζ) := fun ζ ↦ by
    have hch := integral_Ioi_comp_mul_hch (inv_pos.mpr hq0) (fun t : ℝ ↦ jump t / ((t : ℂ) + ζ))
    rw [hch, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    have hq_ne := q_ne_zero_hch hq0
    dsimp only [jump]
    rw [show -(((q⁻¹ * s : ℝ) : ℂ)) = -(s : ℂ) / (q : ℂ) by push_cast; field_simp [hq_ne],
      show (q : ℂ) ^ 2 * ((q⁻¹ * s : ℝ) : ℂ) = (q : ℂ) * (s : ℂ) by
        push_cast; field_simp [hq_ne]]
    have hden : ((q⁻¹ * s : ℝ) : ℂ) + ζ = ((s : ℂ) + (q : ℂ) * ζ) / (q : ℂ) := by
      push_cast; field_simp [hq_ne]
    rw [hden]; push_cast; field_simp [hq_ne]
  have hRHS_diff : DifferentiableOn ℂ (fun z₀ : ℂ ↦ ∫ t in Set.Ioi (0 : ℝ), jump t / ((t : ℂ) + z₀))
      Complex.slitPlane := by
    have h1 := differentiableOn_cauchyHeine_rhs (q := q) (a := a) (b := b) (κ := kappaE q) hq0 hq1
      hCk.le hε (differentiableOn_kappaE_slitPlane hq0 hq1).continuousOn (fun t ht ↦ hkbd t ht)
    have hcomp : DifferentiableOn ℂ (fun z₀ : ℂ ↦ stokesMult (q : ℂ) a_seq b_seq *
        ∫ s in Set.Ioi (0 : ℝ), w2FactorHCH a b (q : ℂ) (-(s : ℂ) / (q : ℂ)) *
          kappaE q ((q : ℂ) * (s : ℂ)) / ((s : ℂ) + (q : ℂ) * z₀)) Complex.slitPlane := by
      refine (h1.const_mul _).comp (differentiable_id.const_mul (q : ℂ)).differentiableOn
        fun z₀ hz₀ ↦ slitPlane_mul_ofReal_pos_hch hq0 hz₀
    exact hcomp.congr fun ζ _ ↦ hchange ζ
  have hall_slit : ∀ z₀ ∈ Complex.slitPlane,
      uKumMeromE q a b ((q : ℂ) * z₀) =
        ∫ t in Set.Ioi (0 : ℝ), jump t / ((t : ℂ) + z₀) := by
    have hanL : AnalyticOnNhd ℂ (fun z₀ ↦ uKumMeromE q a b ((q : ℂ) * z₀)) Complex.slitPlane :=
      ((differentiableOn_uKumMeromE_slitPlane hq0 hq1 ha.le hb).comp
        (differentiable_id.const_mul (q : ℂ)).differentiableOn
        fun z₀ hz₀ ↦ slitPlane_mul_ofReal_pos_hch hq0 hz₀).analyticOnNhd Complex.isOpen_slitPlane
    have hanR : AnalyticOnNhd ℂ (fun z₀ ↦ ∫ t in Set.Ioi (0 : ℝ), jump t / ((t : ℂ) + z₀))
        Complex.slitPlane :=
      hRHS_diff.analyticOnNhd Complex.isOpen_slitPlane
    have hev : ∀ᶠ z₀ in 𝓝 Complex.I,
        uKumMeromE q a b ((q : ℂ) * z₀) = ∫ t in Set.Ioi (0 : ℝ), jump t / ((t : ℂ) + z₀) :=
      Eventually.mono ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
        (by simp : (0 : ℝ) < Complex.I.im)) hupper
    exact hanL.eqOn_of_preconnected_of_eventuallyEq hanR isPreconnected_slitPlane
      (Complex.mem_slitPlane_iff.mpr (Or.inr (by simp))) hev
  have hq_ne := q_ne_zero_hch hq0
  have hz₀_mem : x / (q : ℂ) ∈ Complex.slitPlane := slitPlane_div_ofReal_pos_hch hq0 hx
  have heq := hall_slit (x / (q : ℂ)) hz₀_mem
  rw [mul_div_cancel₀ x hq_ne, hchange (x / (q : ℂ)), mul_div_cancel₀ x hq_ne,
    stokesMult_twoPhi0 hq0 hq1 a b] at heq
  exact heq

/-- Cauchy–Heine integral representation `\eqref{UqCauchyHeine}` directly for `Defs.lean`'s
`uKumE` (`\mathrm{U}_{q,E}(a, b; x)`, `main.tex` L1004–1008) on the cut plane
$x \in \mathbb{C} \setminus (-\infty, 0]$, expressed in terms of `w2FactorHCH`. -/
theorem uKumE_eq_cauchyHeine_Ioi {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b : ℂ}
    (ha0 : a ≠ 0) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) {x : ℂ} (hx : x ∈ Complex.slitPlane) :
    uKumE q a b x =
      (qPochhammerInf a (q : ℂ) * qPochhammerInf b (q : ℂ) /
          qPochhammerInf (q : ℂ) (q : ℂ)) *
        ∫ t in Set.Ioi (0 : ℝ),
          w2FactorHCH a b (q : ℂ) (-(t : ℂ) / (q : ℂ)) * kappaE q ((q : ℂ) * (t : ℂ)) /
            ((t : ℂ) + x) := by
  rw [← uKumMeromE_eq_uKumE]
  exact uKumMeromE_eq_cauchyHeine_Ioi hq0 hq1 ha0 ha hb hx

/-- Cauchy–Heine integral representation `\eqref{UqCauchyHeine}` for
$\mathrm{U}_{q,E}(a, b; x)$ (`main.tex` L1004–1008) on
$x \in \mathbb{C} \setminus (-\infty, 0]$, written verbatim with
${}_1\phi_1(q/a; -b q t; q; -a q t)$. -/
theorem uKumMeromE_eq_cauchyHeine_phi11_Ioi {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b : ℂ}
    (ha0 : a ≠ 0) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) {x : ℂ} (hx : x ∈ Complex.slitPlane) :
    uKumMeromE q a b x =
      (qPochhammerInf a (q : ℂ) * qPochhammerInf b (q : ℂ) /
          qPochhammerInf (q : ℂ) (q : ℂ)) *
        ∫ t in Set.Ioi (0 : ℝ),
          qPochhammerInf (-b * (q : ℂ) * (t : ℂ)) (q : ℂ) *
            phi11 ((q : ℂ) / a) (-b * (q : ℂ) * (t : ℂ)) (q : ℂ) (-a * (q : ℂ) * (t : ℂ)) /
            ((t : ℂ) + x) * kappaE q ((q : ℂ) * (t : ℂ)) := by
  rw [uKumMeromE_eq_cauchyHeine_Ioi hq0 hq1 ha0 ha hb hx,
    cauchyHeine_rhs_eq_phi11_integral hq0 hq1 (kappaE q) x]

/-- Cauchy–Heine integral representation `\eqref{UqCauchyHeine}` directly for `Defs.lean`'s
`uKumE` (`\mathrm{U}_{q,E}(a, b; x)`, `main.tex` L1004–1008) on
$x \in \mathbb{C} \setminus (-\infty, 0]$, written verbatim with
${}_1\phi_1(q/a; -b q t; q; -a q t)$. -/
theorem uKumE_eq_cauchyHeine_phi11_Ioi {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b : ℂ}
    (ha0 : a ≠ 0) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) {x : ℂ} (hx : x ∈ Complex.slitPlane) :
    uKumE q a b x =
      (qPochhammerInf a (q : ℂ) * qPochhammerInf b (q : ℂ) /
          qPochhammerInf (q : ℂ) (q : ℂ)) *
        ∫ t in Set.Ioi (0 : ℝ),
          qPochhammerInf (-b * (q : ℂ) * (t : ℂ)) (q : ℂ) *
            phi11 ((q : ℂ) / a) (-b * (q : ℂ) * (t : ℂ)) (q : ℂ) (-a * (q : ℂ) * (t : ℂ)) /
            ((t : ℂ) + x) * kappaE q ((q : ℂ) * (t : ℂ)) := by
  rw [← uKumMeromE_eq_uKumE]
  exact uKumMeromE_eq_cauchyHeine_phi11_Ioi hq0 hq1 ha0 ha hb hx

/-- Cauchy–Heine integral representation `\eqref{UqCauchyHeine}` for
$\mathrm{U}_{q,\theta}(a, b; x)$ (`main.tex` L1004–1008) on the cut plane
$x \in \mathbb{C} \setminus (-\infty, 0]$, expressed in terms of the globally entire
second-solution factor `w2FactorHCH`. -/
theorem uKumMeromTheta_eq_cauchyHeine_Ioi {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b : ℂ}
    (ha0 : a ≠ 0) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) {x : ℂ} (hx : x ∈ Complex.slitPlane) :
    uKumMeromTheta q a b x =
      (qPochhammerInf a (q : ℂ) * qPochhammerInf b (q : ℂ) /
          qPochhammerInf (q : ℂ) (q : ℂ)) *
        ∫ t in Set.Ioi (0 : ℝ),
          w2FactorHCH a b (q : ℂ) (-(t : ℂ) / (q : ℂ)) * kappaTheta q ((q : ℂ) * (t : ℂ)) /
            ((t : ℂ) + x) := by
  let a_seq := twoPhi0ACoeff a b
  let b_seq := twoPhi0BCoeff a b
  let jump : ℝ → ℂ := fun t ↦ stokesMult (q : ℂ) a_seq b_seq *
    kappaTheta q ((q : ℂ) ^ 2 * (t : ℂ)) * w2FactorHCH a b (q : ℂ) (-(t : ℂ))
  have hjump_cont : ContinuousOn jump (Set.Ioi 0) := by
    intro t ht
    have ht0 : 0 < t := Set.mem_Ioi.mp ht
    have hq2t : (q : ℂ) ^ 2 * (t : ℂ) ∈ Complex.slitPlane := by
      simpa [Complex.ofReal_pow] using
        Complex.ofReal_mem_slitPlane.mpr (mul_pos (pow_pos hq0 2) ht0)
    have hc1 : ContinuousAt (fun s : ℝ ↦ kappaTheta q ((q : ℂ) ^ 2 * (s : ℂ))) t :=
      ContinuousAt.comp (g := kappaTheta q)
        ((differentiableOn_kappaTheta_slitPlane hq0 hq1).continuousOn.continuousAt
          (Complex.isOpen_slitPlane.mem_nhds hq2t))
        (ContinuousAt.mul continuousAt_const Complex.continuous_ofReal.continuousAt)
    have hc2 : ContinuousAt (fun s : ℝ ↦ w2FactorHCH a b (q : ℂ) (-(s : ℂ))) t :=
      (differentiable_w2FactorHCH hq0 hq1 a b).differentiableAt.continuousAt.comp
        (Complex.continuous_ofReal.continuousAt (x := t)).neg
    exact ((continuousAt_const.mul hc1).mul hc2).continuousWithinAt
  obtain ⟨C_k, hCk, ε, hε, hkbd⟩ := norm_w2FactorHCH_mul_kappaTheta_le_rpow hq0 hq1 ha0 ha hb
  have hjump_bd : ∃ C_j ≥ (0 : ℝ), ∃ ε' > (0 : ℝ), ∀ t : ℝ, 0 < t →
      ‖jump t‖ ≤ C_j * (1 + t) ^ (-ε') := by
    refine ⟨‖stokesMult (q : ℂ) a_seq b_seq‖ * (C_k * q ^ (-ε)),
      by positivity, ε, hε, fun t ht ↦ ?_⟩
    have h1 := hkbd (q * t) (mul_pos hq0 ht)
    have heq : -(↑(q * t) : ℂ) / (q : ℂ) = -(t : ℂ) := by
      push_cast; field_simp [q_ne_zero_hch hq0]
    have hqeq : (q : ℂ) * (↑(q * t) : ℂ) = (q : ℂ) ^ 2 * (t : ℂ) := by push_cast; ring
    rw [heq, hqeq] at h1
    have hpow : (1 + q * t) ^ (-ε) ≤ q ^ (-ε) * (1 + t) ^ (-ε) := by
      rw [show q ^ (-ε) * (1 + t) ^ (-ε) = (q * (1 + t)) ^ (-ε) from
        (Real.mul_rpow hq0.le (by positivity)).symm]
      exact Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [hq1]) (by linarith)
    dsimp [jump]
    rw [norm_mul, norm_mul, mul_assoc ‖stokesMult (q : ℂ) a_seq b_seq‖,
      mul_assoc ‖stokesMult (q : ℂ) a_seq b_seq‖]
    refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
    calc ‖kappaTheta q ((q : ℂ) ^ 2 * (t : ℂ))‖ * ‖w2FactorHCH a b (q : ℂ) (-(t : ℂ))‖
        = ‖w2FactorHCH a b (q : ℂ) (-(t : ℂ)) * kappaTheta q ((q : ℂ) ^ 2 * (t : ℂ))‖ := by
          rw [norm_mul, mul_comm]
      _ ≤ C_k * (1 + q * t) ^ (-ε) := h1
      _ ≤ C_k * (q ^ (-ε) * (1 + t) ^ (-ε)) := mul_le_mul_of_nonneg_left hpow hCk.le
      _ = (C_k * q ^ (-ε)) * (1 + t) ^ (-ε) := by ring
  have hpi2_abs : |Real.pi / 2| ≤ Real.pi / 2 :=
    (abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2)).le
  have hmpi2_abs : |-Real.pi / 2| ≤ Real.pi / 2 := by
    rw [neg_div, abs_neg, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2)]
  obtain ⟨⟨C_bp, hCbp, hsmall_p⟩, hdec_p⟩ :=
    yRotTheta2Phi0_uniform_bound_and_decay hq0 hq1 ha hb hpi2_abs
  obtain ⟨⟨C_bm, hCbm, hsmall_m⟩, hdec_m⟩ :=
    yRotTheta2Phi0_uniform_bound_and_decay hq0 hq1 ha hb hmpi2_abs
  have hplus_eq_u : ∀ {w : ℂ}, -Real.pi / 4 < w.im → w.im < Real.pi →
      yRotTheta2Phi0 q a b (Real.pi / 2) w = uKumMeromTheta q a b ((q : ℂ) * Complex.exp w) := by
    let S_p : Set ℂ := {w : ℂ | -Real.pi / 4 < w.im ∧ w.im < Real.pi}
    have hS_open : IsOpen S_p :=
      (isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)
    have hS_conv : Convex ℝ S_p := by
      intro x hx y hy c d hc hd hcd
      simp only [S_p, Set.mem_ofPred_eq] at hx hy ⊢
      rw [Complex.add_im, Complex.real_smul, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      constructor
      · rcases eq_or_lt_of_le hc with rfl | hc_pos
        · rw [zero_add] at hcd; subst hcd; simpa using hy.1
        · calc -Real.pi / 4 = (c + d) * (-Real.pi / 4) := by rw [hcd, one_mul]
            _ = c * (-Real.pi / 4) + d * (-Real.pi / 4) := add_mul _ _ _
            _ < c * x.im + d * y.im := add_lt_add_of_lt_of_le
                (mul_lt_mul_of_pos_left hx.1 hc_pos) (mul_le_mul_of_nonneg_left hy.1.le hd)
      · rcases eq_or_lt_of_le hc with rfl | hc_pos
        · rw [zero_add] at hcd; subst hcd; simpa using hy.2
        · calc c * x.im + d * y.im < c * Real.pi + d * Real.pi :=
              add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx.2 hc_pos)
                (mul_le_mul_of_nonneg_left hy.2.le hd)
            _ = (c + d) * Real.pi := (add_mul _ _ _).symm
            _ = Real.pi := by rw [hcd, one_mul]
    have han1 : AnalyticOnNhd ℂ (yRotTheta2Phi0 q a b (Real.pi / 2)) S_p :=
      ((yRotTheta2Phi0_differentiableOn hq0 hq1 ha hb hpi2_abs).mono
        fun w hw ↦ ⟨by linarith [hw.1, Real.pi_pos], by linarith [hw.2, Real.pi_pos]⟩).analyticOnNhd
        hS_open
    have han2 : AnalyticOnNhd ℂ (fun w ↦ uKumMeromTheta q a b ((q : ℂ) * Complex.exp w)) S_p := by
      refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) hS_open
      have hexp_slit : Complex.exp w ∈ Complex.slitPlane :=
        Complex.openSector_subset_slitPlane le_rfl (exp_mem_openSector_of_im_lt_hch
          (abs_lt.mpr ⟨by linarith [hw.1, Real.pi_pos], hw.2⟩))
      have hq_slit : (q : ℂ) * Complex.exp w ∈ Complex.slitPlane :=
        slitPlane_mul_ofReal_pos_hch hq0 hexp_slit
      exact (((differentiableOn_uKumMeromTheta_slitPlane hq0 hq1 ha.le hb).differentiableAt
        (Complex.isOpen_slitPlane.mem_nhds hq_slit)).comp w
        (differentiableAt_id.cexp.const_mul _)).differentiableWithinAt
    let w_pt : ℂ := (Real.pi / 4 : ℝ) * Complex.I
    have hw_pt_mem : w_pt ∈ S_p := by simp [S_p, w_pt]; constructor <;> linarith [Real.pi_pos]
    have hev : ∀ᶠ w in 𝓝 w_pt,
        yRotTheta2Phi0 q a b (Real.pi / 2) w = uKumMeromTheta q a b ((q : ℂ) * Complex.exp w) := by
      have hU_open : IsOpen {w : ℂ | 0 < w.im ∧ w.im < Real.pi / 2} :=
        (isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)
      refine Eventually.mono
        (hU_open.mem_nhds (by simp [w_pt, Real.pi_pos]; linarith [Real.pi_pos]))
        fun w hw ↦ ?_
      have hw_im : |w.im| < Real.pi / 2 := abs_lt.mpr ⟨by linarith [hw.1, Real.pi_pos], hw.2⟩
      have hwα : |Real.pi / 2 - w.im| < Real.pi / 2 :=
        abs_lt.mpr ⟨by linarith [hw.2], by linarith [hw.1]⟩
      exact yRotTheta2Phi0_eq_uKumMeromTheta_strip hq0 hq1 ha hb hpi2_abs hw_im hwα
    exact fun {w} hw1 hw2 ↦
      han1.eqOn_of_preconnected_of_eventuallyEq han2 hS_conv.isPreconnected hw_pt_mem hev
        ⟨hw1, hw2⟩
  have hminus_eq_u : ∀ {w : ℂ}, -Real.pi < w.im → w.im < Real.pi / 4 →
      yRotTheta2Phi0 q a b (-Real.pi / 2) w = uKumMeromTheta q a b ((q : ℂ) * Complex.exp w) := by
    let S_m : Set ℂ := {w : ℂ | -Real.pi < w.im ∧ w.im < Real.pi / 4}
    have hS_open : IsOpen S_m :=
      (isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt Complex.continuous_im continuous_const)
    have hS_conv : Convex ℝ S_m := by
      intro x hx y hy c d hc hd hcd
      simp only [S_m, Set.mem_ofPred_eq] at hx hy ⊢
      rw [Complex.add_im, Complex.real_smul, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      constructor
      · rcases eq_or_lt_of_le hc with rfl | hc_pos
        · rw [zero_add] at hcd; subst hcd; simpa using hy.1
        · calc -Real.pi = (c + d) * (-Real.pi) := by rw [hcd, one_mul]
            _ = c * (-Real.pi) + d * (-Real.pi) := add_mul _ _ _
            _ < c * x.im + d * y.im := add_lt_add_of_lt_of_le
                (mul_lt_mul_of_pos_left hx.1 hc_pos) (mul_le_mul_of_nonneg_left hy.1.le hd)
      · rcases eq_or_lt_of_le hc with rfl | hc_pos
        · rw [zero_add] at hcd; subst hcd; simpa using hy.2
        · calc c * x.im + d * y.im < c * (Real.pi / 4) + d * (Real.pi / 4) :=
              add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx.2 hc_pos)
                (mul_le_mul_of_nonneg_left hy.2.le hd)
            _ = (c + d) * (Real.pi / 4) := (add_mul _ _ _).symm
            _ = Real.pi / 4 := by rw [hcd, one_mul]
    have han1 : AnalyticOnNhd ℂ (yRotTheta2Phi0 q a b (-Real.pi / 2)) S_m :=
      ((yRotTheta2Phi0_differentiableOn hq0 hq1 ha hb hmpi2_abs).mono
        fun w hw ↦ ⟨by linarith [hw.1, Real.pi_pos], by linarith [hw.2, Real.pi_pos]⟩).analyticOnNhd
        hS_open
    have han2 : AnalyticOnNhd ℂ (fun w ↦ uKumMeromTheta q a b ((q : ℂ) * Complex.exp w)) S_m := by
      refine DifferentiableOn.analyticOnNhd (fun w hw ↦ ?_) hS_open
      have hexp_slit : Complex.exp w ∈ Complex.slitPlane :=
        Complex.openSector_subset_slitPlane le_rfl (exp_mem_openSector_of_im_lt_hch
          (abs_lt.mpr ⟨hw.1, by linarith [hw.2, Real.pi_pos]⟩))
      have hq_slit : (q : ℂ) * Complex.exp w ∈ Complex.slitPlane :=
        slitPlane_mul_ofReal_pos_hch hq0 hexp_slit
      exact (((differentiableOn_uKumMeromTheta_slitPlane hq0 hq1 ha.le hb).differentiableAt
        (Complex.isOpen_slitPlane.mem_nhds hq_slit)).comp w
        (differentiableAt_id.cexp.const_mul _)).differentiableWithinAt
    let w_pt : ℂ := (-Real.pi / 4 : ℝ) * Complex.I
    have hw_pt_mem : w_pt ∈ S_m := by simp [S_m, w_pt]; constructor <;> linarith [Real.pi_pos]
    have hev : ∀ᶠ w in 𝓝 w_pt,
        yRotTheta2Phi0 q a b (-Real.pi / 2) w =
          uKumMeromTheta q a b ((q : ℂ) * Complex.exp w) := by
      have hU_open : IsOpen {w : ℂ | -Real.pi / 2 < w.im ∧ w.im < 0} :=
        (isOpen_lt continuous_const Complex.continuous_im).inter
          (isOpen_lt Complex.continuous_im continuous_const)
      refine Eventually.mono (hU_open.mem_nhds (by
        simp [w_pt]; constructor <;> linarith [Real.pi_pos])) fun w hw ↦ ?_
      have hw_im : |w.im| < Real.pi / 2 :=
        abs_lt.mpr ⟨by linarith [hw.1], hw.2.trans (by positivity)⟩
      have hwα : |-Real.pi / 2 - w.im| < Real.pi / 2 :=
        abs_lt.mpr ⟨by linarith [hw.2], by linarith [hw.1]⟩
      exact yRotTheta2Phi0_eq_uKumMeromTheta_strip hq0 hq1 ha hb hmpi2_abs hw_im hwα
    exact fun {w} hw1 hw2 ↦
      han1.eqOn_of_preconnected_of_eventuallyEq han2 hS_conv.isPreconnected hw_pt_mem hev
        ⟨hw1, hw2⟩
  have hagree : ∀ x_r : ℝ,
      yRotTheta2Phi0 q a b (Real.pi / 2) (x_r : ℂ) =
        yRotTheta2Phi0 q a b (-Real.pi / 2) (x_r : ℂ) := fun x_r ↦ by
    rw [hplus_eq_u (by simp; linarith [Real.pi_pos]) (by simp [Real.pi_pos]),
      hminus_eq_u (by simp [Real.pi_pos]) (by simp; linarith [Real.pi_pos])]
  have hupper : ∀ z₀ : ℂ, 0 < z₀.im →
      uKumMeromTheta q a b ((q : ℂ) * z₀) =
        ∫ t in Set.Ioi (0 : ℝ), jump t / ((t : ℂ) + z₀) := by
    intro z₀ hz₀
    have hz₀_ne : z₀ ≠ 0 := fun h0 ↦ by rw [h0, Complex.zero_im] at hz₀; exact lt_irrefl 0 hz₀
    have hz₀_norm : 0 < ‖z₀‖ := norm_pos_iff.mpr hz₀_ne
    have harg_lo : 0 < z₀.arg := by
      rw [Complex.arg_of_im_pos hz₀, Real.arccos_pos, div_lt_one hz₀_norm]
      have hsq : z₀.re ^ 2 < ‖z₀‖ ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
      exact (abs_lt_of_sq_lt_sq' hsq hz₀_norm.le).2
    have harg_hi : z₀.arg < Real.pi := by
      have := Complex.arg_le_pi z₀
      refine lt_of_le_of_ne this fun heq ↦ ?_
      have him := Complex.arg_eq_pi_iff.mp heq
      linarith [him.2]
    let w₀ : ℂ := (Real.log ‖z₀‖ : ℂ) + (z₀.arg : ℂ) * Complex.I
    have hw₀_exp : Complex.exp w₀ = z₀ := by
      dsimp [w₀]; rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hz₀_norm,
        Complex.norm_mul_exp_arg_mul_I]
    have hw₀_im : w₀.im = z₀.arg := by simp [w₀]
    have hstrip := cauchy_heine_strip_limit (yRotTheta2Phi0 q a b (Real.pi / 2))
      (yRotTheta2Phi0 q a b (-Real.pi / 2)) jump
      ((yRotTheta2Phi0_differentiableOn hq0 hq1 ha hb hpi2_abs).mono
        fun w hw ↦ ⟨by linarith [hw.1, Real.pi_pos], by linarith [hw.2, Real.pi_pos]⟩)
      ((yRotTheta2Phi0_differentiableOn hq0 hq1 ha hb hmpi2_abs).mono
        fun w hw ↦ ⟨by linarith [hw.1, Real.pi_pos], by linarith [hw.2, Real.pi_pos]⟩)
      hagree
      (fun t ht ↦ by
        rw [yRotTheta2Phi0_jump_formula hq0 hq1 ha0 ha hb t ht]; dsimp [jump]; ring)
      ⟨max C_bp C_bm, le_max_of_le_left hCbp, fun r hr ↦
        ⟨fun θ hθ ↦ (hsmall_p r hr θ (abs_le.mpr ⟨by linarith [hθ.1, Real.pi_pos],
            by linarith [hθ.2]⟩)).trans (le_max_left _ _),
          fun θ hθ ↦ (hsmall_m r hr θ (abs_le.mpr ⟨by linarith [hθ.1, Real.pi_pos],
            by linarith [hθ.2]⟩)).trans (le_max_right _ _)⟩⟩
      (fun δ hδ ↦ by
        obtain ⟨Rp, hRp, hRp_bd⟩ := hdec_p δ hδ
        obtain ⟨Rm, hRm, hRm_bd⟩ := hdec_m δ hδ
        exact ⟨max Rp Rm, le_trans hRp (le_max_left _ _), fun R hR ↦
          ⟨fun θ hθ ↦ hRp_bd R ((le_max_left _ _).trans hR) θ
              (abs_le.mpr ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩),
            fun θ hθ ↦ hRm_bd R ((le_max_right _ _).trans hR) θ
              (abs_le.mpr ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2]⟩)⟩⟩)
      hjump_cont hjump_bd (hw₀_im ▸ harg_lo) (hw₀_im ▸ harg_hi)
    have hf_eq : yRotTheta2Phi0 q a b (Real.pi / 2) w₀ = uKumMeromTheta q a b ((q : ℂ) * z₀) := by
      rw [hplus_eq_u (by rw [hw₀_im]; linarith [harg_lo, Real.pi_pos]) (hw₀_im ▸ harg_hi),
        hw₀_exp]
    rw [hf_eq, hw₀_exp] at hstrip
    exact hstrip
  have hchange : ∀ ζ : ℂ,
      (∫ t in Set.Ioi (0 : ℝ), jump t / ((t : ℂ) + ζ)) =
        stokesMult (q : ℂ) a_seq b_seq *
          ∫ s in Set.Ioi (0 : ℝ),
            w2FactorHCH a b (q : ℂ) (-(s : ℂ) / (q : ℂ)) * kappaTheta q ((q : ℂ) * (s : ℂ)) /
              ((s : ℂ) + (q : ℂ) * ζ) := fun ζ ↦ by
    have hch := integral_Ioi_comp_mul_hch (inv_pos.mpr hq0) (fun t : ℝ ↦ jump t / ((t : ℂ) + ζ))
    rw [hch, ← integral_const_mul, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
    have hq_ne := q_ne_zero_hch hq0
    dsimp only [jump]
    rw [show -(((q⁻¹ * s : ℝ) : ℂ)) = -(s : ℂ) / (q : ℂ) by push_cast; field_simp [hq_ne],
      show (q : ℂ) ^ 2 * ((q⁻¹ * s : ℝ) : ℂ) = (q : ℂ) * (s : ℂ) by
        push_cast; field_simp [hq_ne]]
    have hden : ((q⁻¹ * s : ℝ) : ℂ) + ζ = ((s : ℂ) + (q : ℂ) * ζ) / (q : ℂ) := by
      push_cast; field_simp [hq_ne]
    rw [hden]; push_cast; field_simp [hq_ne]
  have hRHS_diff : DifferentiableOn ℂ (fun z₀ : ℂ ↦ ∫ t in Set.Ioi (0 : ℝ), jump t / ((t : ℂ) + z₀))
      Complex.slitPlane := by
    have h1 := differentiableOn_cauchyHeine_rhs (q := q) (a := a) (b := b) (κ := kappaTheta q) hq0
      hq1 hCk.le hε (differentiableOn_kappaTheta_slitPlane hq0 hq1).continuousOn
      (fun t ht ↦ hkbd t ht)
    have hcomp : DifferentiableOn ℂ (fun z₀ : ℂ ↦ stokesMult (q : ℂ) a_seq b_seq *
        ∫ s in Set.Ioi (0 : ℝ), w2FactorHCH a b (q : ℂ) (-(s : ℂ) / (q : ℂ)) *
          kappaTheta q ((q : ℂ) * (s : ℂ)) / ((s : ℂ) + (q : ℂ) * z₀)) Complex.slitPlane := by
      refine (h1.const_mul _).comp (differentiable_id.const_mul (q : ℂ)).differentiableOn
        fun z₀ hz₀ ↦ slitPlane_mul_ofReal_pos_hch hq0 hz₀
    exact hcomp.congr fun ζ _ ↦ hchange ζ
  have hall_slit : ∀ z₀ ∈ Complex.slitPlane,
      uKumMeromTheta q a b ((q : ℂ) * z₀) =
        ∫ t in Set.Ioi (0 : ℝ), jump t / ((t : ℂ) + z₀) := by
    have hanL : AnalyticOnNhd ℂ (fun z₀ ↦ uKumMeromTheta q a b ((q : ℂ) * z₀)) Complex.slitPlane :=
      ((differentiableOn_uKumMeromTheta_slitPlane hq0 hq1 ha.le hb).comp
        (differentiable_id.const_mul (q : ℂ)).differentiableOn
        fun z₀ hz₀ ↦ slitPlane_mul_ofReal_pos_hch hq0 hz₀).analyticOnNhd Complex.isOpen_slitPlane
    have hanR : AnalyticOnNhd ℂ (fun z₀ ↦ ∫ t in Set.Ioi (0 : ℝ), jump t / ((t : ℂ) + z₀))
        Complex.slitPlane :=
      hRHS_diff.analyticOnNhd Complex.isOpen_slitPlane
    have hev : ∀ᶠ z₀ in 𝓝 Complex.I,
        uKumMeromTheta q a b ((q : ℂ) * z₀) = ∫ t in Set.Ioi (0 : ℝ), jump t / ((t : ℂ) + z₀) :=
      Eventually.mono ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds
        (by simp : (0 : ℝ) < Complex.I.im)) hupper
    exact hanL.eqOn_of_preconnected_of_eventuallyEq hanR isPreconnected_slitPlane
      (Complex.mem_slitPlane_iff.mpr (Or.inr (by simp))) hev
  have hq_ne := q_ne_zero_hch hq0
  have hz₀_mem : x / (q : ℂ) ∈ Complex.slitPlane := slitPlane_div_ofReal_pos_hch hq0 hx
  have heq := hall_slit (x / (q : ℂ)) hz₀_mem
  rw [mul_div_cancel₀ x hq_ne, hchange (x / (q : ℂ)), mul_div_cancel₀ x hq_ne,
    stokesMult_twoPhi0 hq0 hq1 a b] at heq
  exact heq

/-- Cauchy–Heine integral representation `\eqref{UqCauchyHeine}` directly for `Defs.lean`'s
`uKumTheta` (`\mathrm{U}_{q,\theta}(a, b; x)`, `main.tex` L1004–1008) on the cut plane
$x \in \mathbb{C} \setminus (-\infty, 0]$, expressed in terms of `w2FactorHCH`. -/
theorem uKumTheta_eq_cauchyHeine_Ioi {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b : ℂ}
    (ha0 : a ≠ 0) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) {x : ℂ} (hx : x ∈ Complex.slitPlane) :
    uKumTheta q a b x =
      (qPochhammerInf a (q : ℂ) * qPochhammerInf b (q : ℂ) /
          qPochhammerInf (q : ℂ) (q : ℂ)) *
        ∫ t in Set.Ioi (0 : ℝ),
          w2FactorHCH a b (q : ℂ) (-(t : ℂ) / (q : ℂ)) * kappaTheta q ((q : ℂ) * (t : ℂ)) /
            ((t : ℂ) + x) := by
  rw [← uKumMeromTheta_eq_uKumTheta]
  exact uKumMeromTheta_eq_cauchyHeine_Ioi hq0 hq1 ha0 ha hb hx

/-- Cauchy–Heine integral representation `\eqref{UqCauchyHeine}` for
$\mathrm{U}_{q,\theta}(a, b; x)$ (`main.tex` L1004–1008) on
$x \in \mathbb{C} \setminus (-\infty, 0]$, written verbatim with
${}_1\phi_1(q/a; -b q t; q; -a q t)$. -/
theorem uKumMeromTheta_eq_cauchyHeine_phi11_Ioi {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b : ℂ}
    (ha0 : a ≠ 0) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) {x : ℂ} (hx : x ∈ Complex.slitPlane) :
    uKumMeromTheta q a b x =
      (qPochhammerInf a (q : ℂ) * qPochhammerInf b (q : ℂ) /
          qPochhammerInf (q : ℂ) (q : ℂ)) *
        ∫ t in Set.Ioi (0 : ℝ),
          qPochhammerInf (-b * (q : ℂ) * (t : ℂ)) (q : ℂ) *
            phi11 ((q : ℂ) / a) (-b * (q : ℂ) * (t : ℂ)) (q : ℂ) (-a * (q : ℂ) * (t : ℂ)) /
            ((t : ℂ) + x) * kappaTheta q ((q : ℂ) * (t : ℂ)) := by
  rw [uKumMeromTheta_eq_cauchyHeine_Ioi hq0 hq1 ha0 ha hb hx,
    cauchyHeine_rhs_eq_phi11_integral hq0 hq1 (kappaTheta q) x]

/-- Cauchy–Heine integral representation `\eqref{UqCauchyHeine}` directly for `Defs.lean`'s
`uKumTheta` (`\mathrm{U}_{q,\theta}(a, b; x)`, `main.tex` L1004–1008) on
$x \in \mathbb{C} \setminus (-\infty, 0]$, written verbatim with
${}_1\phi_1(q/a; -b q t; q; -a q t)$. -/
theorem uKumTheta_eq_cauchyHeine_phi11_Ioi {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b : ℂ}
    (ha0 : a ≠ 0) (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) {x : ℂ} (hx : x ∈ Complex.slitPlane) :
    uKumTheta q a b x =
      (qPochhammerInf a (q : ℂ) * qPochhammerInf b (q : ℂ) /
          qPochhammerInf (q : ℂ) (q : ℂ)) *
        ∫ t in Set.Ioi (0 : ℝ),
          qPochhammerInf (-b * (q : ℂ) * (t : ℂ)) (q : ℂ) *
            phi11 ((q : ℂ) / a) (-b * (q : ℂ) * (t : ℂ)) (q : ℂ) (-a * (q : ℂ) * (t : ℂ)) /
            ((t : ℂ) + x) * kappaTheta q ((q : ℂ) * (t : ℂ)) := by
  rw [← uKumMeromTheta_eq_uKumTheta]
  exact uKumMeromTheta_eq_cauchyHeine_phi11_Ioi hq0 hq1 ha0 ha hb hx

end MainCauchyHeine

end Papers.arxiv_2611_12688
