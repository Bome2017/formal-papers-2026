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

public import Mathlib.Analysis.Asymptotics.Defs
public import Papers.arxiv_2611_12688.Defs
public import Papers.arxiv_2611_12688.LogCoverE

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Papers.arxiv_2611_12688.CoeffBounds
import Papers.arxiv_2611_12688.ExactSolutions
import Papers.arxiv_2611_12688.HyperterminantKernels
import Papers.arxiv_2611_12688.LaplaceTable
import Papers.arxiv_2611_12688.ResummationAndErrorBounds

/-!
# Uniform Asymptotics of `ySolELog` on All Riemann Sheets (`\eqref{sectors}`)

Proves the uniform asymptotic remainder bound `ySolELog_remainder_bound_strip` and
`ySolELog_isBigO_remainder_strip` for `ySolELog q a b w` on every horizontal strip
$|\mathrm{Im}(w)| \le \theta$ (`main.tex` L98, L176--177).
-/

public section

namespace Papers.arxiv_2611_12688

open Complex Filter MeasureTheory Metric Set
open scoped BigOperators Real Topology

section LogCoverAsymptotics

private lemma qLaplaceELog_pow_integrable {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) (w : ℂ) :
    IntegrableOn (fun t : ℝ ↦ (t : ℂ) ^ n * qExpKernelLog q ((Real.log t : ℂ) - w) / (t : ℂ))
      (Set.Ioi (0 : ℝ)) := by
  have hL_pos : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hq1)
  let a_pos : ℝ := -1 / (2 * Real.log q)
  have ha_pos : 0 < a_pos :=
    div_pos_of_neg_of_neg (by norm_num) (mul_neg_of_pos_of_neg two_pos (Real.log_neg hq0 hq1))
  let C_im : ℝ := Real.exp (w.im ^ 2 / (-2 * Real.log q))
  let r₀ : ℝ := w.re + Real.log q / 2
  have hmeas : AEStronglyMeasurable
      (fun t : ℝ ↦ (t : ℂ) ^ n * qExpKernelLog q ((Real.log t : ℂ) - w) / (t : ℂ))
      (volume.restrict (Set.Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
    have ht_pos : 0 < t := Set.mem_Ioi.mp ht
    exact (((Complex.continuous_ofReal.continuousAt.pow n).mul
      (qExpKernelLog_continuousAt q w ht_pos)).div Complex.continuous_ofReal.continuousAt
      (Complex.ofReal_ne_zero.mpr ht_pos.ne')).continuousWithinAt
  have hker_bd : ∀ {t : ℝ}, 0 < t →
      ‖(t : ℂ) ^ n * qExpKernelLog q ((Real.log t : ℂ) - w) / (t : ℂ)‖ ≤
        C_im * Real.exp (((n : ℝ) - 1) * Real.log t - a_pos * (Real.log t - r₀) ^ 2) := by
    intro t ht
    rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht.le,
      qExpKernelLog_norm_eq hq0 hq1 ht w]
    have ht_pow : t ^ n / t = Real.exp (((n : ℝ) - 1) * Real.log t) := by
      rw [← Real.rpow_natCast t n, ← Real.rpow_sub_one ht.ne', Real.rpow_def_of_pos ht, mul_comm]
    refine le_of_eq ?_
    rw [show t ^ n * (Real.exp (w.im ^ 2 / (-2 * Real.log q)) *
          Real.exp ((Real.log t - w.re - Real.log q / 2) ^ 2 / (2 * Real.log q))) / t =
        Real.exp (w.im ^ 2 / (-2 * Real.log q)) * ((t ^ n / t) *
          Real.exp ((Real.log t - w.re - Real.log q / 2) ^ 2 / (2 * Real.log q))) by ring,
      ht_pow, ← Real.exp_add]
    dsimp [C_im, a_pos, r₀]; congr 3; ring
  let C₁ : ℝ := Real.exp (|(n : ℝ) - 1| * |r₀| + ((n : ℝ) - 1) ^ 2 / (4 * a_pos))
  let C₂ : ℝ := Real.exp (|(n : ℝ) + 1| * |r₀| + ((n : ℝ) + 1) ^ 2 / (4 * a_pos))
  have hint_maj : IntegrableOn (fun t : ℝ ↦ if t ≤ 1 then C_im * C₁ else C_im * C₂ * t ^ (-2 : ℝ))
      (Set.Ioi 0) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact IntegrableOn.union
      ((integrableOn_const (C := C_im * C₁) (hs := measure_Ioc_lt_top.ne)).congr_fun
        (fun t ht ↦ by simp [ht.2]) measurableSet_Ioc)
      (IntegrableOn.congr_fun
        ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul
          (C_im * C₂))
        (fun t ht ↦ by simp [not_le.mpr (Set.mem_Ioi.mp ht)]) measurableSet_Ioi)
  refine hint_maj.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht_pos : 0 < t := Set.mem_Ioi.mp ht
  refine (hker_bd ht_pos).trans ?_
  by_cases hle : t ≤ 1
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]
    have hq := linear_sub_quad_le (k := (n : ℝ) - 1) ha_pos (le_rfl : r₀ ≤ r₀) le_rfl (Real.log t)
    rw [max_self] at hq; gcongr; dsimp [C₁]; exact Real.exp_le_exp.mpr hq
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hle)]
    have hq := linear_sub_quad_le (k := (n : ℝ) + 1) ha_pos (le_rfl : r₀ ≤ r₀) le_rfl (Real.log t)
    rw [max_self] at hq
    have hexp_le :
        Real.exp (((n : ℝ) - 1) * Real.log t - a_pos * (Real.log t - r₀) ^ 2) ≤
          C₂ * t ^ (-2 : ℝ) := by
      rw [Real.rpow_def_of_pos ht_pos]; dsimp [C₂]; rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    exact (mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le).trans_eq (by ring)

private lemma qLaplaceELog_pow {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) (w : ℂ) :
    qLaplaceELog q (fun t : ℂ ↦ t ^ n) w = (q : ℂ) ^ (-(n.choose 2 : ℤ)) * (Complex.exp w) ^ n := by
  have hdiff : Differentiable ℂ (qLaplaceELog q (fun t : ℂ ↦ t ^ n)) := by
    intro w₀
    have hL_pos : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hq1)
    have hlog_sq : Complex.log (Real.sqrt q : ℂ) = ((Real.log q / 2 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_log (Real.sqrt_pos.mpr hq0).le, Real.log_sqrt hq0.le]
    let a_pos : ℝ := -1 / (2 * Real.log q)
    have ha_pos : 0 < a_pos := by
      dsimp [a_pos]; rw [show -1 / (2 * Real.log q) = 1 / (2 * (-Real.log q)) by ring]; positivity
    let c₁ : ℝ := a_pos / 2
    have hc₁ : 0 < c₁ := by positivity
    let B_im : ℝ := |w₀.im| + 1
    let r_lo : ℝ := w₀.re - 1 + Real.log q / 2
    let r_hi : ℝ := w₀.re + 1 + Real.log q / 2
    let C_im : ℝ := Real.exp (B_im ^ 2 / (-2 * Real.log q))
    let C_der : ℝ := (B_im + 1 / (2 * c₁) + 1) / (-Real.log q)
    let C₁ : ℝ := Real.exp (|(n : ℝ) - 1| * max |r_lo| |r_hi| + ((n : ℝ) - 1) ^ 2 / (4 * c₁))
    let C₂ : ℝ := Real.exp (|(n : ℝ) + 1| * max |r_lo| |r_hi| + ((n : ℝ) + 1) ^ 2 / (4 * c₁))
    let g : ℝ → ℝ := fun t ↦ if t ≤ 1 then C_im * C_der * C₁ else C_im * C_der * C₂ * t ^ (-2 : ℝ)
    have hg_int : Integrable g (volume.restrict (Set.Ioi 0)) := by
      change IntegrableOn g (Set.Ioi (0 : ℝ))
      rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
      exact IntegrableOn.union
        ((integrableOn_const (C := C_im * C_der * C₁) (hs := measure_Ioc_lt_top.ne)).congr_fun
          (fun t ht ↦ by simp [g, ht.2]) measurableSet_Ioc)
        (IntegrableOn.congr_fun
          ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul
            (C_im * C_der * C₂))
          (fun t ht ↦ by simp [g, not_le.mpr (Set.mem_Ioi.mp ht)]) measurableSet_Ioi)
    let F : ℂ → ℝ → ℂ := fun w t ↦
      (t : ℂ) ^ n * qExpKernelLog q ((Real.log t : ℂ) - w) / (t : ℂ)
    let F' : ℂ → ℝ → ℂ := fun w t ↦
      (-((Real.log t : ℂ) - w - Complex.log (Real.sqrt q : ℂ)) / (Real.log q : ℂ)) * F w t
    have hmeas : ∀ w ∈ Metric.ball w₀ 1,
        AEStronglyMeasurable (F w) (volume.restrict (Set.Ioi 0)) := fun w _ ↦
      (qLaplaceELog_pow_integrable hq0 hq1 n w).aestronglyMeasurable
    have hF'_meas : AEStronglyMeasurable (F' w₀) (volume.restrict (Set.Ioi 0)) := by
      refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
      have ht_pos : 0 < t := Set.mem_Ioi.mp ht
      have hpre_cont : ContinuousAt (fun s : ℝ ↦
          -((Real.log s : ℂ) - w₀ - Complex.log (Real.sqrt q : ℂ)) / (Real.log q : ℂ)) t :=
        (((Complex.continuous_ofReal.continuousAt.comp (Real.continuousAt_log ht_pos.ne')).sub
          continuousAt_const).sub continuousAt_const).neg.div_const _
      exact (hpre_cont.mul (((Complex.continuous_ofReal.continuousAt.pow n).mul
        (qExpKernelLog_continuousAt q w₀ ht_pos)).div Complex.continuous_ofReal.continuousAt
        (Complex.ofReal_ne_zero.mpr ht_pos.ne'))).continuousWithinAt
    have h_bound : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), ∀ w ∈ Metric.ball w₀ 1,
        ‖F' w t‖ ≤ g t := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht w hw
      have ht_pos : 0 < t := Set.mem_Ioi.mp ht
      have hbox := ball_re_im_box w₀ w hw
      have hpre_bd : ‖-((Real.log t : ℂ) - w - Complex.log (Real.sqrt q : ℂ)) / (Real.log q : ℂ)‖ ≤
          C_der * Real.exp (c₁ * (Real.log t - (w.re + Real.log q / 2)) ^ 2) := by
        rw [hlog_sq, norm_div, norm_neg, Complex.norm_real,
          Real.norm_of_nonpos (Real.log_neg hq0 hq1).le]
        have hsub : (Real.log t : ℂ) - w - ((Real.log q / 2 : ℝ) : ℂ) =
            ((Real.log t - (w.re + Real.log q / 2) : ℝ) : ℂ) - (w.im : ℂ) * Complex.I := by
          apply Complex.ext
          · simp; ring
          · simp
        have htri : ‖(Real.log t : ℂ) - w - ((Real.log q / 2 : ℝ) : ℂ)‖ ≤
            |Real.log t - (w.re + Real.log q / 2)| + B_im := by
          rw [hsub]
          calc ‖((Real.log t - (w.re + Real.log q / 2) : ℝ) : ℂ) - (w.im : ℂ) * Complex.I‖
              ≤ ‖((Real.log t - (w.re + Real.log q / 2) : ℝ) : ℂ)‖ +
                  ‖(w.im : ℂ) * Complex.I‖ := norm_sub_le _ _
            _ = |Real.log t - (w.re + Real.log q / 2)| + |w.im| := by
                rw [Complex.norm_real, Real.norm_eq_abs, norm_mul, Complex.norm_real,
                  Real.norm_eq_abs, Complex.norm_I, mul_one]
            _ ≤ |Real.log t - (w.re + Real.log q / 2)| + B_im := by gcongr; exact hbox.2.2
        have habs := abs_add_le_exp_quad hc₁ (by positivity : (0 : ℝ) ≤ B_im)
          (Real.log t - (w.re + Real.log q / 2))
        calc ‖(Real.log t : ℂ) - w - ((Real.log q / 2 : ℝ) : ℂ)‖ / (-Real.log q)
            ≤ (|Real.log t - (w.re + Real.log q / 2)| + B_im) / (-Real.log q) := by gcongr
          _ ≤ ((B_im + 1 / (2 * c₁) + 1) *
                Real.exp (c₁ * (Real.log t - (w.re + Real.log q / 2)) ^ 2)) / (-Real.log q) := by
              gcongr
          _ = C_der * Real.exp (c₁ * (Real.log t - (w.re + Real.log q / 2)) ^ 2) := by
              dsimp [C_der]; ring
      have hker_eq : ‖F w t‖ = Real.exp (w.im ^ 2 / (-2 * Real.log q)) *
          Real.exp (((n : ℝ) - 1) * Real.log t -
            a_pos * (Real.log t - (w.re + Real.log q / 2)) ^ 2) := by
        dsimp [F]
        rw [norm_div, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
          qExpKernelLog_norm_eq hq0 hq1 ht_pos w]
        have ht_pow : t ^ n / t = Real.exp (((n : ℝ) - 1) * Real.log t) := by
          rw [← Real.rpow_natCast t n, ← Real.rpow_sub_one ht_pos.ne', Real.rpow_def_of_pos ht_pos,
            mul_comm]
        rw [show t ^ n * (Real.exp (w.im ^ 2 / (-2 * Real.log q)) *
              Real.exp ((Real.log t - w.re - Real.log q / 2) ^ 2 / (2 * Real.log q))) / t =
            Real.exp (w.im ^ 2 / (-2 * Real.log q)) * ((t ^ n / t) *
              Real.exp ((Real.log t - w.re - Real.log q / 2) ^ 2 / (2 * Real.log q))) by ring,
          ht_pow, ← Real.exp_add]
        dsimp [a_pos]; congr 3; ring
      have hker_im : Real.exp (w.im ^ 2 / (-2 * Real.log q)) ≤ C_im :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          (sq_le_sq' (by linarith [abs_le.mp hbox.2.2]) (abs_le.mp hbox.2.2).2)
          (by linarith : (0 : ℝ) ≤ -2 * Real.log q))
      have hcomb :
          Real.exp (c₁ * (Real.log t - (w.re + Real.log q / 2)) ^ 2) *
            Real.exp (((n : ℝ) - 1) * Real.log t -
              a_pos * (Real.log t - (w.re + Real.log q / 2)) ^ 2) =
          Real.exp (((n : ℝ) - 1) * Real.log t -
            c₁ * (Real.log t - (w.re + Real.log q / 2)) ^ 2) := by
        rw [← Real.exp_add]; congr 1; dsimp [c₁]; ring
      dsimp only [F', g]; rw [norm_mul, hker_eq]
      have h_core :
          ‖-((Real.log t : ℂ) - w - Complex.log (Real.sqrt q : ℂ)) / (Real.log q : ℂ)‖ *
            (Real.exp (w.im ^ 2 / (-2 * Real.log q)) *
              Real.exp (((n : ℝ) - 1) * Real.log t -
                a_pos * (Real.log t - (w.re + Real.log q / 2)) ^ 2)) ≤
          C_im * C_der *
            Real.exp (((n : ℝ) - 1) * Real.log t -
              c₁ * (Real.log t - (w.re + Real.log q / 2)) ^ 2) :=
        (mul_le_mul hpre_bd (mul_le_mul_of_nonneg_right hker_im (Real.exp_pos _).le)
          (by positivity) (by positivity)).trans_eq (by
          calc C_der * Real.exp (c₁ * (Real.log t - (w.re + Real.log q / 2)) ^ 2) *
                (C_im * Real.exp (((n : ℝ) - 1) * Real.log t -
                  a_pos * (Real.log t - (w.re + Real.log q / 2)) ^ 2))
              = C_im * C_der *
                  (Real.exp (c₁ * (Real.log t - (w.re + Real.log q / 2)) ^ 2) *
                    Real.exp (((n : ℝ) - 1) * Real.log t -
                      a_pos * (Real.log t - (w.re + Real.log q / 2)) ^ 2)) := by ring
            _ = _ := by rw [hcomb])
      refine h_core.trans ?_
      by_cases hle : t ≤ 1
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h)]
        have hq := linear_sub_quad_le (k := (n : ℝ) - 1) hc₁
          (show r_lo ≤ w.re + Real.log q / 2 by dsimp [r_lo]; linarith)
          (show w.re + Real.log q / 2 ≤ r_hi by dsimp [r_hi]; linarith) (Real.log t)
        gcongr; dsimp [C₁]; exact Real.exp_le_exp.mpr hq
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hle)]
        have hq := linear_sub_quad_le (k := (n : ℝ) + 1) hc₁
          (show r_lo ≤ w.re + Real.log q / 2 by dsimp [r_lo]; linarith)
          (show w.re + Real.log q / 2 ≤ r_hi by dsimp [r_hi]; linarith) (Real.log t)
        have hexp_le :
            Real.exp (((n : ℝ) - 1) * Real.log t -
              c₁ * (Real.log t - (w.re + Real.log q / 2)) ^ 2) ≤ C₂ * t ^ (-2 : ℝ) := by
          rw [Real.rpow_def_of_pos ht_pos]; dsimp [C₂]; rw [← Real.exp_add]
          exact Real.exp_le_exp.mpr (by linarith)
        exact (mul_le_mul_of_nonneg_left hexp_le (by positivity)).trans_eq (by ring)
    have h_diff : ∀ᵐ t ∂(volume.restrict (Set.Ioi 0)), ∀ w ∈ Metric.ball w₀ 1,
        HasDerivAt (F · t) (F' w t) w := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _ w _
      exact (((qExpKernelLog_hasDerivAt hq0 hq1 t w).const_mul ((t : ℂ) ^ n)).div_const
        (t : ℂ)).congr_deriv (by dsimp [F, F']; ring)
    have hint_deriv :=
      (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w₀ one_pos)
        (Eventually.mono (Metric.ball_mem_nhds w₀ one_pos) hmeas)
        (qLaplaceELog_pow_integrable hq0 hq1 n w₀) hF'_meas h_bound hg_int h_diff).2
    exact ((hint_deriv.differentiableAt.const_mul (qNormConst q : ℂ)).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ by rw [qLaplaceELog_def]))
  have hf1 : AnalyticOnNhd ℂ (qLaplaceELog q (fun t : ℂ ↦ t ^ n)) Set.univ :=
    hdiff.differentiableOn.analyticOnNhd isOpen_univ
  have hf2 : AnalyticOnNhd ℂ (fun w : ℂ ↦ (q : ℂ) ^ (-(n.choose 2 : ℤ)) * (Complex.exp w) ^ n)
      Set.univ :=
    (Differentiable.const_mul (Complex.differentiable_exp.pow n) _).differentiableOn.analyticOnNhd
      isOpen_univ
  have hev : qLaplaceELog q (fun t : ℂ ↦ t ^ n) =ᶠ[𝓝 (0 : ℂ)]
      fun w : ℂ ↦ (q : ℂ) ^ (-(n.choose 2 : ℤ)) * (Complex.exp w) ^ n := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) (by norm_num : (0 : ℝ) < 1 / 2)] with w hw
    have hw_im : |w.im| < 1 / 2 :=
      (Complex.abs_im_le_norm w).trans_lt (by simpa [Metric.mem_ball, dist_zero_right] using hw)
    have hexp_slit : Complex.exp w ∈ Complex.slitPlane := by
      left; rw [Complex.exp_re]
      exact mul_pos (Real.exp_pos _)
        (Real.cos_pos_of_mem_Ioo (abs_lt.mp (hw_im.trans (by linarith [Real.two_le_pi]))))
    have hker : qLaplaceELog q (fun t : ℂ ↦ t ^ n) w =
        qLaplaceE q (fun t : ℂ ↦ t ^ n) (Complex.exp w) := by
      rw [qLaplaceELog_def, qLaplaceE_def]
      congr 1
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      rw [qExpKernelLog_eq_qExpKernel_of_im_lt_pi hq0 (Set.mem_Ioi.mp ht)
        (hw_im.trans (by linarith [Real.two_le_pi]))]
    rw [hker, qLaplaceE_pow hq0 hq1 n hexp_slit]
  exact hf1.eqOn_of_preconnected_of_eventuallyEq hf2 convex_univ.isPreconnected (Set.mem_univ 0)
    hev (Set.mem_univ w)

private lemma norm_cCoeff_bdd_of_sum_bound {q M D : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hM : 0 ≤ M) (hD : 0 < D) {a b : ℕ → ℂ} (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l) :
    ∃ K_c > (0 : ℝ), ∀ n : ℕ, ‖cCoeff (q : ℂ) a b n‖ ≤ K_c := by
  have hq_ne : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq0.ne'
  have hq_ne_all : ∀ n : ℕ, 1 - (q : ℂ) ^ (n + 1) ≠ 0 := fun n h0 ↦ by
    have h1 : ‖(q : ℂ) ^ (n + 1)‖ = 1 := by rw [← sub_eq_zero.mp h0, norm_one]
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hq0.le] at h1
    exact (pow_lt_one₀ hq0.le hq1 (Nat.succ_ne_zero n)).ne h1
  have h_alpha_sum : Summable fun l : ℕ ↦ M * D ^ l * q ^ (((l : ℤ) * ((l : ℤ) - 5)) / 2) := by
    obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / (2 * D)) hq1
    rw [← summable_nat_add_iff (2 * K + 10)]
    refine ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 / 2 : ℝ) < 1)).mul_left
      M).of_nonneg_of_le (fun _ ↦ by positivity) fun m ↦ ?_
    set l : ℕ := m + (2 * K + 10)
    have hq_bd : q ^ (((l : ℤ) * ((l : ℤ) - 5)) / 2) ≤ q ^ (K * l) := by
      obtain ⟨p, hp⟩ := Int.even_mul_pred_self (l : ℤ)
      have hp_div : (l : ℤ) * ((l : ℤ) - 5) / 2 = p - 2 * (l : ℤ) := by
        rw [show (l : ℤ) * ((l : ℤ) - 5) = 2 * (p - 2 * (l : ℤ)) by linarith,
          Int.mul_ediv_cancel_left _ two_ne_zero]
      have hp_ge : ((K * l : ℕ) : ℤ) ≤ p - 2 * (l : ℤ) := by
        have h1 : (2 * (K : ℤ) + 9) * (l : ℤ) ≤ (l : ℤ) * ((l : ℤ) - 1) := by
          have : (2 * (K : ℤ) + 9) ≤ (l : ℤ) - 1 := by dsimp [l]; omega
          linarith [mul_le_mul_of_nonneg_right this (Int.natCast_nonneg l)]
        have h2 : 2 * ((K : ℤ) * (l : ℤ) + 2 * (l : ℤ)) ≤ (2 * (K : ℤ) + 9) * (l : ℤ) := by
          nlinarith [Int.natCast_nonneg l]
        push_cast; linarith
      rw [hp_div, ← zpow_natCast q (K * l)]
      exact zpow_le_zpow_right_of_le_one₀ hq0 hq1.le hp_ge
    have hDq : D * q ^ K ≤ 1 / 2 :=
      (mul_le_mul_of_nonneg_left hK.le hD.le).trans_eq (by field_simp [hD.ne'])
    calc M * D ^ l * q ^ (((l : ℤ) * ((l : ℤ) - 5)) / 2)
        ≤ M * (D ^ l * q ^ (K * l)) := by rw [mul_assoc]; gcongr
      _ = M * (D * q ^ K) ^ l := by rw [mul_pow, ← pow_mul, mul_comm K l]
      _ ≤ M * (1 / 2 : ℝ) ^ l := by gcongr
      _ ≤ M * (1 / 2 : ℝ) ^ m :=
          mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
            (Nat.le_add_right m _)) hM
  let C_α : ℝ := ∑' l : ℕ, M * D ^ l * q ^ (((l : ℤ) * ((l : ℤ) - 5)) / 2)
  have hCα_nn : 0 ≤ C_α := tsum_nonneg fun _ ↦ by positivity
  obtain ⟨K₀, hK₀⟩ := exists_pow_lt_of_lt_one (by positivity : (0 : ℝ) < 1 / (2 * D)) hq1
  let N₀ : ℕ := 2 * K₀ + 3
  let K_c : ℝ := max 1 (max (2 * M * C_α) (∑ k ∈ Finset.range N₀, ‖cCoeff (q : ℂ) a b k‖))
  refine ⟨K_c, lt_of_lt_of_le zero_lt_one (le_max_left _ _), fun n ↦ ?_⟩
  by_cases hn : n < N₀
  · exact (Finset.single_le_sum (fun _ _ ↦ norm_nonneg _) (Finset.mem_range.mpr hn)).trans
      ((le_max_right _ _).trans (le_max_right _ _))
  · push Not at hn
    have hhalf : D * q ^ ((n - 3) / 2) ≤ 1 / 2 := by
      have hqk : q ^ ((n - 3) / 2) ≤ q ^ K₀ :=
        pow_le_pow_of_le_one hq0.le hq1.le (by dsimp [N₀] at hn; omega)
      calc D * q ^ ((n - 3) / 2) ≤ D * q ^ K₀ := by gcongr
        _ ≤ D * (1 / (2 * D)) := by gcongr
        _ = 1 / 2 := by field_simp [hD.ne']
    rw [cCoeff_eq_sum_dCoeff_alphaCoeff hq_ne hq_ne_all ha0 hb0 n]
    have hstep1 : ‖∑ m ∈ Finset.range (n + 1),
          dCoeff (q : ℂ) a b m * (q : ℂ) ^ (-((m.choose 2 : ℕ) : ℤ) + ((n : ℤ) - 2) * m) *
            ∑ l ∈ Finset.range (n - m + 1),
              alphaCoeff (q : ℂ) a b l * (q : ℂ) ^ (((l : ℤ) * ((l : ℤ) - 5)) / 2) *
                (-1 : ℂ) ^ (l + m)‖ ≤
        ∑ m ∈ Finset.range (n + 1), M * C_α * (D * q ^ ((n - 3) / 2)) ^ m := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
      have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      have hpow_exp : ((m * ((n - 3) / 2) : ℕ) : ℤ) ≤
          -((m.choose 2 : ℕ) : ℤ) + ((n : ℤ) - 2) * m := by
        have hdiv : 2 * ((m.choose 2 : ℕ) : ℤ) = (m : ℤ) * ((m : ℤ) - 1) := by
          rw [Nat.choose_two_right]; cases m with
          | zero => simp
          | succ k =>
            have hk := Nat.div_mul_cancel (Nat.even_mul_succ_self k).two_dvd
            rw [mul_comm k (k + 1)] at hk; simp only [Nat.add_sub_cancel]
            zify at hk; push_cast; linarith
        have h1 : (m : ℤ) * (2 * (((n - 3) / 2 : ℕ) : ℤ)) ≤ (m : ℤ) * ((n : ℤ) - 3) :=
          mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg m)
        have h2 : (m : ℤ) * ((n : ℤ) - 3) ≤ (m : ℤ) * (2 * (n : ℤ) - 3 - m) :=
          mul_le_mul_of_nonneg_left (by linarith [Int.ofNat_le.mpr hmn]) (Int.natCast_nonneg m)
        rw [Int.natCast_mul]; linarith
      have hqpow : q ^ (-((m.choose 2 : ℕ) : ℤ) + ((n : ℤ) - 2) * m) ≤
          q ^ (m * ((n - 3) / 2)) := by
        rw [← zpow_natCast q]; exact zpow_le_zpow_right_of_le_one₀ hq0 hq1.le hpow_exp
      rw [norm_mul, norm_mul, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
      calc _ ≤ (M * D ^ m) * q ^ (m * ((n - 3) / 2)) * C_α := by
            gcongr
            · exact norm_dCoeff_le_of_sum_bound hD.le hsum m
            · exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun l _ ↦ by
                rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, mul_one,
                  norm_zpow, Complex.norm_real, Real.norm_of_nonneg hq0.le]
                gcongr; exact norm_alphaCoeff_le_of_sum_bound hD.le hsum l).trans
                (h_alpha_sum.sum_le_tsum _ fun _ _ ↦ by positivity))
        _ = M * C_α * (D * q ^ ((n - 3) / 2)) ^ m := by
            rw [mul_pow, ← pow_mul, mul_comm ((n - 3) / 2) m]; ring
    have hgeom : ∑ m ∈ Finset.range (n + 1), (D * q ^ ((n - 3) / 2)) ^ m ≤ 2 := by
      calc ∑ m ∈ Finset.range (n + 1), (D * q ^ ((n - 3) / 2)) ^ m
          ≤ ∑ m ∈ Finset.range (n + 1), (1 / 2 : ℝ) ^ m :=
            Finset.sum_le_sum fun m _ ↦ pow_le_pow_left₀ (by positivity) hhalf m
        _ ≤ ∑' m : ℕ, (1 / 2 : ℝ) ^ m :=
            (summable_geometric_of_lt_one (by norm_num) (by norm_num)).sum_le_tsum _
              fun _ _ ↦ by positivity
        _ = 2 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
    calc ‖∑ m ∈ Finset.range (n + 1), _‖
        ≤ M * C_α * ∑ m ∈ Finset.range (n + 1), (D * q ^ ((n - 3) / 2)) ^ m :=
          hstep1.trans_eq (Finset.mul_sum _ _ _).symm
      _ ≤ M * C_α * 2 := by gcongr
      _ = 2 * M * C_α := by ring
      _ ≤ K_c := (le_max_left _ _).trans (le_max_right _ _)

private lemma tail_exponent_le {q D t₀ u₀ ρ t : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hD : 0 < D)
    (ht₀ : 0 < t₀) (ht : t₀ < t) (hu₀ : u₀ = Real.log t₀)
    (hρ : ρ < Real.log (q ^ 2 / D)) (N : ℕ) :
    let a_pos : ℝ := -1 / (2 * Real.log q)
    let B_const : ℝ := (|Real.log D| + |Real.log q| / 2) / (-Real.log q) * |u₀| +
      (Real.log D) ^ 2 / (-2 * Real.log q) + 2 * u₀
    let B_lin : ℝ := (|u₀| + |Real.log q| / 2) / (-Real.log q) + (N : ℝ)
    ((Real.log D + ρ) / (-Real.log q)) * Real.log t + (Real.log D) ^ 2 / (-2 * Real.log q) -
        (ρ + Real.log q / 2) ^ 2 / (-2 * Real.log q) ≤
      (B_const + B_lin ^ 2 / (4 * a_pos)) + (N : ℝ) * ρ + (-2 : ℝ) * Real.log t := by
  intro a_pos B_const B_lin
  have hL_pos : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hq1)
  have hL_ne : Real.log q ≠ 0 := (Real.log_neg hq0 hq1).ne
  have ha_pos : 0 < a_pos :=
    div_pos_of_neg_of_neg (by norm_num) (mul_neg_of_pos_of_neg two_pos (Real.log_neg hq0 hq1))
  have hslope : (Real.log D + ρ) / (-Real.log q) ≤ -2 := by
    have h1 : Real.log D + ρ < 2 * Real.log q := by
      rw [Real.log_div (pow_ne_zero 2 hq0.ne') hD.ne', Real.log_pow] at hρ
      push_cast at hρ; linarith
    calc (Real.log D + ρ) / (-Real.log q)
        ≤ (2 * Real.log q) / (-Real.log q) := div_le_div_of_nonneg_right h1.le hL_pos.le
      _ = -2 := by field_simp [hL_ne]
  have hu_nn : 0 ≤ Real.log t - u₀ := by rw [hu₀]; exact sub_nonneg.mpr (Real.log_le_log ht₀ ht.le)
  have h_u : ((Real.log D + ρ) / (-Real.log q)) * (Real.log t - u₀) ≤ -2 * (Real.log t - u₀) :=
    mul_le_mul_of_nonneg_right hslope hu_nn
  have h_abs_u0 : ((Real.log D + ρ) / (-Real.log q)) * u₀ ≤
      ((|Real.log D| + |Real.log q| / 2) / (-Real.log q)) * |u₀| +
        (|u₀| / (-Real.log q)) * |ρ + Real.log q / 2| := by
    have hdecomp : Real.log D + ρ = (Real.log D - Real.log q / 2) + (ρ + Real.log q / 2) := by ring
    have habs_num : |Real.log D + ρ| ≤ |Real.log D| + |Real.log q| / 2 + |ρ + Real.log q / 2| := by
      rw [hdecomp]
      calc |(Real.log D - Real.log q / 2) + (ρ + Real.log q / 2)|
          ≤ |Real.log D - Real.log q / 2| + |ρ + Real.log q / 2| := abs_add_le _ _
        _ ≤ (|Real.log D| + |Real.log q| / 2) + |ρ + Real.log q / 2| := by
            gcongr
            calc |Real.log D - Real.log q / 2| ≤ |Real.log D| + |Real.log q / 2| := abs_sub _ _
              _ = |Real.log D| + |Real.log q| / 2 := by
                  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc ((Real.log D + ρ) / (-Real.log q)) * u₀
        ≤ |((Real.log D + ρ) / (-Real.log q)) * u₀| := le_abs_self _
      _ = (|Real.log D + ρ| / (-Real.log q)) * |u₀| := by
          rw [abs_mul, abs_div, abs_of_pos hL_pos]
      _ ≤ ((|Real.log D| + |Real.log q| / 2 + |ρ + Real.log q / 2|) / (-Real.log q)) * |u₀| := by
          gcongr
      _ = ((|Real.log D| + |Real.log q| / 2) / (-Real.log q)) * |u₀| +
            (|u₀| / (-Real.log q)) * |ρ + Real.log q / 2| := by ring
  have h_N_ρ : -(N : ℝ) * ρ ≤ (N : ℝ) * |ρ + Real.log q / 2| := by
    have hlog_neg : Real.log q / 2 ≤ 0 :=
      (div_neg_of_neg_of_pos (Real.log_neg hq0 hq1) (by norm_num)).le
    have h1 : -(N : ℝ) * ρ = (N : ℝ) * (-(ρ + Real.log q / 2)) + (N : ℝ) * (Real.log q / 2) := by
      ring
    have h3 : (N : ℝ) * (Real.log q / 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg N) hlog_neg
    have h4 : (N : ℝ) * (-(ρ + Real.log q / 2)) ≤ (N : ℝ) * |ρ + Real.log q / 2| :=
      mul_le_mul_of_nonneg_left (neg_le_abs _) (Nat.cast_nonneg N)
    linarith
  have h_blin : ((|u₀| / (-Real.log q)) + (N : ℝ)) * |ρ + Real.log q / 2| -
      a_pos * (ρ + Real.log q / 2) ^ 2 ≤ B_lin ^ 2 / (4 * a_pos) := by
    have h_sq_id : a_pos * (|ρ + Real.log q / 2| - B_lin / (2 * a_pos)) ^ 2 =
        a_pos * (ρ + Real.log q / 2) ^ 2 - B_lin * |ρ + Real.log q / 2| +
          B_lin ^ 2 / (4 * a_pos) := by
      rw [← sq_abs (ρ + Real.log q / 2)]; field_simp [ha_pos.ne']; ring
    have h_sq_nn : 0 ≤ a_pos * (|ρ + Real.log q / 2| - B_lin / (2 * a_pos)) ^ 2 :=
      mul_nonneg ha_pos.le (sq_nonneg _)
    have h_b_le : (|u₀| / (-Real.log q)) + (N : ℝ) ≤ B_lin := by
      dsimp [B_lin]; have : 0 ≤ (|Real.log q| / 2) / (-Real.log q) := by positivity
      rw [add_div]; linarith
    have h_mul_le := mul_le_mul_of_nonneg_right h_b_le (abs_nonneg (ρ + Real.log q / 2))
    linarith
  have ha_eq : (ρ + Real.log q / 2) ^ 2 / (-2 * Real.log q) = a_pos * (ρ + Real.log q / 2) ^ 2 := by
    dsimp [a_pos]; ring
  have hsplit : ((Real.log D + ρ) / (-Real.log q)) * Real.log t =
      ((Real.log D + ρ) / (-Real.log q)) * (Real.log t - u₀) +
      ((Real.log D + ρ) / (-Real.log q)) * u₀ := by ring
  rw [hsplit, ha_eq]; dsimp [B_const]; linarith

/-- Uniform asymptotic remainder bound on every horizontal strip $|\mathrm{Im}(w)| \le \theta$
(all Riemann sheets, `\eqref{sectors}` of `main.tex` L176--177): for every $\theta > 0$ and every
$N \in \mathbb{N}$, there exist $C > 0$ and $R_0 > 0$ such that for all $w \in \mathbb{C}$ with
$|\mathrm{Im}(w)| \le \theta$ and $\|e^w\| < R_0$,
$$\left\|y_{E,\log}(w) - \sum_{n=0}^{N-1} c_n q^{-\binom{n}{2}} (-q e^w)^n\right\|
  \le C \|e^w\|^N.$$ -/
theorem ySolELog_remainder_bound_strip {q M D θ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M)
    (hD : 0 < D) (_hθ : 0 < θ) {a b : ℕ → ℂ} (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    (N : ℕ) :
    ∃ C > (0 : ℝ), ∃ R₀ > (0 : ℝ), ∀ {w : ℂ}, |w.im| ≤ θ → ‖Complex.exp w‖ < R₀ →
      ‖ySolELog q a b w -
          ∑ n ∈ Finset.range N,
            cCoeff (q : ℂ) a b n * (q : ℂ) ^ (-(n.choose 2 : ℤ)) *
              (-(q : ℂ) * Complex.exp w) ^ n‖ ≤
        C * ‖Complex.exp w‖ ^ N := by
  have hL_pos : 0 < -Real.log q := neg_pos.mpr (Real.log_neg hq0 hq1)
  let a_pos : ℝ := -1 / (2 * Real.log q)
  have ha_pos : 0 < a_pos :=
    div_pos_of_neg_of_neg (by norm_num) (mul_neg_of_pos_of_neg two_pos (Real.log_neg hq0 hq1))
  let t₀ : ℝ := 1 / (2 * q)
  have ht₀ : 0 < t₀ := by positivity
  obtain ⟨K_c, hKc_pos, hKc⟩ := norm_cCoeff_bdd_of_sum_bound hq0 hq1 hM hD ha0 hb0 hsum
  obtain ⟨K_B, hKB_pos, hKB⟩ := qBorelMerom_Ioi_asymptotic_all hq0 hq1 hM hD hsum ht₀
  let C_im : ℝ := Real.exp (θ ^ 2 / (-2 * Real.log q))
  have hqnc_pos : 0 < qNormConst q := by
    rw [qNormConst_def]
    have hpos : 0 < -2 * Real.pi * Real.log q := by nlinarith [Real.pi_pos]
    exact one_div_pos.mpr (Real.sqrt_pos.mpr hpos)
  let P_N : ℂ → ℂ := fun t ↦ ∑ n ∈ Finset.range N, cCoeff (q : ℂ) a b n * (-(q : ℂ) * t) ^ n
  let K_P : ℝ := ∑ n ∈ Finset.range N,
    ‖cCoeff (q : ℂ) a b n‖ * q ^ n * D ^ (-(n : ℤ)) *
      Real.exp ((n : ℝ) ^ 2 / (4 * a_pos)) * t₀ ^ (-(3 / 2 : ℝ))
  have hP_bd : ∀ {t : ℝ}, t₀ ≤ t → ‖P_N (t : ℂ)‖ ≤
      K_P * t ^ (3 / 2 : ℝ) * Real.exp ((Real.log (D * t)) ^ 2 / (-2 * Real.log q)) := by
    intro t ht
    have ht_pos : 0 < t := ht₀.trans_le ht
    have ht_rpow : 1 ≤ t₀ ^ (-(3 / 2 : ℝ)) * t ^ (3 / 2 : ℝ) := by
      calc (1 : ℝ) = t₀ ^ (-(3 / 2 : ℝ)) * t₀ ^ (3 / 2 : ℝ) := by
            rw [← Real.rpow_add ht₀, neg_add_cancel, Real.rpow_zero]
        _ ≤ t₀ ^ (-(3 / 2 : ℝ)) * t ^ (3 / 2 : ℝ) := by
            gcongr
    have h_term : ∀ n : ℕ, t ^ n ≤ D ^ (-(n : ℤ)) * Real.exp ((n : ℝ) ^ 2 / (4 * a_pos)) *
        t₀ ^ (-(3 / 2 : ℝ)) * t ^ (3 / 2 : ℝ) *
          Real.exp ((Real.log (D * t)) ^ 2 / (-2 * Real.log q)) := fun n ↦ by
      have hid : (n : ℝ) * Real.log (D * t) ≤
          (n : ℝ) ^ 2 / (4 * a_pos) + a_pos * (Real.log (D * t)) ^ 2 := by
        have hsq : 0 ≤ a_pos * (Real.log (D * t) - (n : ℝ) / (2 * a_pos)) ^ 2 :=
          mul_nonneg ha_pos.le (sq_nonneg _)
        have h2 : a_pos * (Real.log (D * t) - (n : ℝ) / (2 * a_pos)) ^ 2 =
            a_pos * (Real.log (D * t)) ^ 2 - (n : ℝ) * Real.log (D * t) +
              (n : ℝ) ^ 2 / (4 * a_pos) := by field_simp [ha_pos.ne']; ring
        linarith
      have htn : t ^ n = D ^ (-(n : ℤ)) * Real.exp ((n : ℝ) * Real.log (D * t)) := by
        rw [Real.log_mul hD.ne' ht_pos.ne', mul_add, Real.exp_add, Real.exp_nat_mul,
          Real.exp_nat_mul, Real.exp_log hD, Real.exp_log ht_pos, zpow_neg, zpow_natCast]
        field_simp [pow_ne_zero n hD.ne']
      calc t ^ n = D ^ (-(n : ℤ)) * Real.exp ((n : ℝ) * Real.log (D * t)) := htn
        _ ≤ D ^ (-(n : ℤ)) * Real.exp ((n : ℝ) ^ 2 / (4 * a_pos) +
              a_pos * (Real.log (D * t)) ^ 2) := by gcongr
        _ = D ^ (-(n : ℤ)) * Real.exp ((n : ℝ) ^ 2 / (4 * a_pos)) *
              Real.exp ((Real.log (D * t)) ^ 2 / (-2 * Real.log q)) := by
            rw [Real.exp_add]; dsimp [a_pos]; ring_nf
        _ ≤ (D ^ (-(n : ℤ)) * Real.exp ((n : ℝ) ^ 2 / (4 * a_pos)) *
              Real.exp ((Real.log (D * t)) ^ 2 / (-2 * Real.log q))) *
              (t₀ ^ (-(3 / 2 : ℝ)) * t ^ (3 / 2 : ℝ)) :=
            le_mul_of_one_le_right (by positivity) ht_rpow
        _ = _ := by ring
    refine (norm_sum_le _ _).trans ?_
    calc ∑ n ∈ Finset.range N, ‖cCoeff (q : ℂ) a b n * (-(q : ℂ) * (t : ℂ)) ^ n‖
        = ∑ n ∈ Finset.range N, ‖cCoeff (q : ℂ) a b n‖ * q ^ n * t ^ n := by
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [norm_mul, norm_pow, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg hq0.le, Real.norm_of_nonneg ht_pos.le, mul_pow, mul_assoc]
      _ ≤ ∑ n ∈ Finset.range N,
            (‖cCoeff (q : ℂ) a b n‖ * q ^ n * D ^ (-(n : ℤ)) *
              Real.exp ((n : ℝ) ^ 2 / (4 * a_pos)) * t₀ ^ (-(3 / 2 : ℝ))) *
              (t ^ (3 / 2 : ℝ) * Real.exp ((Real.log (D * t)) ^ 2 / (-2 * Real.log q))) :=
          Finset.sum_le_sum fun n _ ↦ (mul_le_mul_of_nonneg_left (h_term n)
            (mul_nonneg (norm_nonneg _) (pow_nonneg hq0.le n))).trans_eq (by ring)
      _ = K_P * t ^ (3 / 2 : ℝ) * Real.exp ((Real.log (D * t)) ^ 2 / (-2 * Real.log q)) := by
          rw [← Finset.sum_mul]; dsimp [K_P]; ring
  let K_rem : ℝ := K_B + K_P
  let C₁ : ℝ := C_im * (2 * K_c * q ^ N * q ^ (-(((N : ℤ) * ((N : ℤ) - 1)) / 2)))
  let u₀ : ℝ := Real.log t₀
  let B_const : ℝ := (|Real.log D| + |Real.log q| / 2) / (-Real.log q) * |u₀| +
    (Real.log D) ^ 2 / (-2 * Real.log q) + 2 * u₀
  let B_lin : ℝ := (|u₀| + |Real.log q| / 2) / (-Real.log q) + (N : ℝ)
  let C_tail_ρ : ℝ := Real.exp (B_const + B_lin ^ 2 / (4 * a_pos))
  let C₂ : ℝ := qNormConst q * K_rem * C_im * C_tail_ρ / t₀
  let C : ℝ := C₁ + C₂ + 1
  refine ⟨C, by positivity, q ^ 2 / D, by positivity, fun {w} hw_im hw_exp ↦ ?_⟩
  have hw_rad : ‖Complex.exp w‖ < q / D :=
    hw_exp.trans (by rw [div_lt_div_iff_of_pos_right hD]; nlinarith)
  let r : ℝ := ‖Complex.exp w‖
  have hr_pos : 0 < r := by dsimp [r]; rw [Complex.norm_exp]; exact Real.exp_pos _
  have hw_re_eq : w.re = Real.log r := by dsimp [r]; rw [Complex.norm_exp, Real.log_exp]
  have hw_re_lt : w.re < Real.log (q / D) := by
    have h1 : Real.exp w.re < q / D := by simpa [Complex.norm_exp] using hw_rad
    rwa [← Real.exp_log (div_pos hq0 hD), Real.exp_lt_exp] at h1
  obtain ⟨g, hg_int, hg_bd⟩ := qExpKernelLog_integrand_bound_local (B_im := |w.im|)
    hq0 hq1 hM hD le_rfl hw_re_lt (abs_nonneg w.im) hsum
  have hB_int : IntegrableOn (fun t : ℝ ↦
      qBorelMerom (q : ℂ) a b (t : ℂ) * qExpKernelLog q ((Real.log t : ℂ) - w) / (t : ℂ))
      (Set.Ioi 0) := by
    have hmeas : AEStronglyMeasurable (fun t : ℝ ↦
        qBorelMerom (q : ℂ) a b (t : ℂ) * qExpKernelLog q ((Real.log t : ℂ) - w) / (t : ℂ))
        (volume.restrict (Set.Ioi 0)) := by
      refine ContinuousOn.aestronglyMeasurable (fun t ht ↦ ?_) measurableSet_Ioi
      have ht_pos : 0 < t := Set.mem_Ioi.mp ht
      exact (((analyticAt_qBorelMerom_Ioi hq0 hq1 hM hD hsum ht_pos).mul
        (qExpKernelLog_continuousAt q w ht_pos)).div Complex.continuous_ofReal.continuousAt
        (Complex.ofReal_ne_zero.mpr ht_pos.ne')).continuousWithinAt
    refine hg_int.mono' hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have hnn : 0 ≤ ‖-((Real.log t : ℂ) - w - Complex.log (Real.sqrt q : ℂ)) / (Real.log q : ℂ)‖ :=
      norm_nonneg _
    exact (le_mul_of_one_le_left (norm_nonneg _) (by linarith)).trans
      (hg_bd le_rfl le_rfl le_rfl (Set.mem_Ioi.mp ht))
  have hP_int : IntegrableOn (fun t : ℝ ↦
      P_N (t : ℂ) * qExpKernelLog q ((Real.log t : ℂ) - w) / (t : ℂ)) (Set.Ioi 0) := by
    refine IntegrableOn.congr_fun
      (integrable_finsetSum (Finset.range N) fun n _ ↦
        (qLaplaceELog_pow_integrable hq0 hq1 n w).const_mul (cCoeff (q : ℂ) a b n * (-(q : ℂ)) ^ n))
      (fun t _ ↦ ?_) measurableSet_Ioi
    dsimp only [P_N]; rw [Finset.sum_mul, Finset.sum_div]
    exact Finset.sum_congr rfl fun n _ ↦ by rw [mul_pow]; ring
  have hP_eval : (qNormConst q : ℂ) * ∫ t in Set.Ioi (0 : ℝ),
      P_N (t : ℂ) * qExpKernelLog q ((Real.log t : ℂ) - w) / (t : ℂ) =
      ∑ n ∈ Finset.range N,
        cCoeff (q : ℂ) a b n * (q : ℂ) ^ (-(n.choose 2 : ℤ)) *
          (-(q : ℂ) * Complex.exp w) ^ n := by
    have h_eq_fn : (fun t : ℝ ↦ P_N (t : ℂ) * qExpKernelLog q ((Real.log t : ℂ) - w) / (t : ℂ)) =
        fun t : ℝ ↦ ∑ n ∈ Finset.range N,
          (cCoeff (q : ℂ) a b n * (-(q : ℂ)) ^ n) *
            ((t : ℂ) ^ n * qExpKernelLog q ((Real.log t : ℂ) - w) / (t : ℂ)) := by
      ext t; dsimp only [P_N]; rw [Finset.sum_mul, Finset.sum_div]
      exact Finset.sum_congr rfl fun n _ ↦ by rw [mul_pow]; ring
    rw [h_eq_fn, integral_finsetSum _ (fun n _ ↦
        (qLaplaceELog_pow_integrable hq0 hq1 n w).const_mul _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [integral_const_mul]
    have hpow := qLaplaceELog_pow hq0 hq1 n w; rw [qLaplaceELog_def] at hpow
    calc (qNormConst q : ℂ) * ((cCoeff (q : ℂ) a b n * (-(q : ℂ)) ^ n) *
          ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ n * qExpKernelLog q ((Real.log t : ℂ) - w) / (t : ℂ))
        = (cCoeff (q : ℂ) a b n * (-(q : ℂ)) ^ n) *
            ((qNormConst q : ℂ) * ∫ t in Set.Ioi (0 : ℝ),
              (t : ℂ) ^ n * qExpKernelLog q ((Real.log t : ℂ) - w) / (t : ℂ)) := by ring
      _ = _ := by rw [hpow, mul_pow]; ring
  let F_rem : ℝ → ℂ := fun t ↦
    (qBorelMerom (q : ℂ) a b (t : ℂ) - P_N (t : ℂ)) *
      qExpKernelLog q ((Real.log t : ℂ) - w) / (t : ℂ)
  have hF_int : IntegrableOn F_rem (Set.Ioi 0) :=
    (hB_int.sub hP_int).congr_fun (fun t _ ↦ by dsimp [F_rem]; ring) measurableSet_Ioi
  have hrem_eq :
      ySolELog q a b w - ∑ n ∈ Finset.range N,
          cCoeff (q : ℂ) a b n * (q : ℂ) ^ (-(n.choose 2 : ℤ)) *
            (-(q : ℂ) * Complex.exp w) ^ n =
        (qNormConst q : ℂ) * ((∫ t in Set.Ioc (0 : ℝ) t₀, F_rem t) +
          (∫ t in Set.Ioi t₀, F_rem t)) := by
    have hsub_eq : ∫ t in Set.Ioi (0 : ℝ),
        (qBorelMerom (q : ℂ) a b (t : ℂ) * qExpKernelLog q ((Real.log t : ℂ) - w) / (t : ℂ) -
          P_N (t : ℂ) * qExpKernelLog q ((Real.log t : ℂ) - w) / (t : ℂ)) =
        ∫ t in Set.Ioi (0 : ℝ), F_rem t :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by dsimp [F_rem]; ring
    rw [ySolELog_def, qLaplaceELog_def, ← hP_eval, ← mul_sub, ← integral_sub hB_int hP_int,
      hsub_eq, ← Set.Ioc_union_Ioi_eq_Ioi ht₀.le,
      setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
        (hF_int.mono_set Set.Ioc_subset_Ioi_self)
        (hF_int.mono_set (Set.Ioi_subset_Ioi ht₀.le))]
  have hker_im : Real.exp (w.im ^ 2 / (-2 * Real.log q)) ≤ C_im :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
      (sq_le_sq' (by linarith [abs_le.mp hw_im]) (abs_le.mp hw_im).2)
      (by linarith : (0 : ℝ) ≤ -2 * Real.log q))
  have hpiece1 : ‖(qNormConst q : ℂ) * ∫ t in Set.Ioc (0 : ℝ) t₀, F_rem t‖ ≤ C₁ * r ^ N := by
    obtain ⟨hint_kap, heval_kap⟩ := integrableOn_Ioi_zpow_kappaE_scaled hq0 hq1 hr_pos N
    have hhead_rem : ∀ {t : ℝ}, 0 < t → t ≤ t₀ →
        ‖qBorelMerom (q : ℂ) a b (t : ℂ) - P_N (t : ℂ)‖ ≤ 2 * K_c * q ^ N * t ^ N := by
      intro t ht ht_t₀
      have hqt : q * t ≤ 1 / 2 :=
        (mul_le_mul_of_nonneg_left ht_t₀ hq0.le).trans_eq (by dsimp [t₀]; field_simp [hq0.ne'])
      have htq_lt : ‖(t : ℂ) * (q : ℂ)‖ < 1 := by
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg ht.le,
          Real.norm_of_nonneg hq0.le, mul_comm]; linarith
      rw [qBorelMerom_eq_qBorelSeries hq0 hq1 hM hD.le ha0 hb0 hsum htq_lt, qBorelSeries_def]
      have hsum_all : Summable fun n : ℕ ↦ cCoeff (q : ℂ) a b n * (-(q : ℂ) * (t : ℂ)) ^ n := by
        refine ((summable_geometric_of_lt_one (by positivity)
          (by linarith : q * t < 1)).mul_left K_c).of_nonneg_of_le (fun _ ↦ norm_nonneg _)
          (fun n ↦ ?_) |>.of_norm
        rw [norm_mul, norm_pow, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hq0.le, Real.norm_of_nonneg ht.le]
        gcongr; exact hKc n
      rw [← hsum_all.sum_add_tsum_nat_add N]; dsimp only [P_N]; rw [add_sub_cancel_left]
      have hsum_tail : Summable fun m : ℕ ↦
          ‖cCoeff (q : ℂ) a b (m + N) * (-(q : ℂ) * (t : ℂ)) ^ (m + N)‖ :=
        (summable_nat_add_iff N).mpr hsum_all.norm
      have hgeom : Summable fun m : ℕ ↦ K_c * (q * t) ^ N * (1 / 2 : ℝ) ^ m :=
        (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
      refine (norm_tsum_le_tsum_norm hsum_tail).trans
        ((hsum_tail.tsum_le_tsum (fun m ↦ ?_) hgeom).trans_eq ?_)
      · rw [norm_mul, norm_pow, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg hq0.le, Real.norm_of_nonneg ht.le, pow_add, mul_pow, mul_pow]
        have hmt : q ^ m * t ^ m ≤ (1 / 2 : ℝ) ^ m := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hqt m
        exact (mul_le_mul (hKc (m + N))
          (mul_le_mul_of_nonneg_right hmt (by positivity)) (by positivity) hKc_pos.le).trans_eq
          (by ring)
      · rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num), mul_pow]; ring
    have hker_kappa : ∀ {t : ℝ}, 0 < t →
        ‖qExpKernelLog q ((Real.log t : ℂ) - w)‖ ≤
          C_im * (qNormConst q)⁻¹ * (kappaE q ((t / r : ℝ) : ℂ)).re := fun {t} ht ↦ by
      have htr : 0 < t / r := div_pos ht hr_pos
      have h_kap : (kappaE q ((t / r : ℝ) : ℂ)).re =
          qNormConst q * Real.exp ((Real.log (t / r) - Real.log q / 2) ^ 2 / (2 * Real.log q)) := by
        rw [kappaE_def, qExpKernel_ofReal_pos_eq hq0 htr, ← Complex.ofReal_mul, Complex.ofReal_re]
      rw [qExpKernelLog_norm hq0 hq1 ht w, hw_re_eq, Real.exp_log hr_pos,
        qExpKernel_ofReal_pos_eq hq0 htr, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le, h_kap]
      calc _ ≤ C_im * Real.exp ((Real.log (t / r) - Real.log q / 2) ^ 2 / (2 * Real.log q)) := by
            gcongr
        _ = _ := by field_simp [hqnc_pos.ne']
    let C_pre : ℝ := qNormConst q * (2 * K_c * q ^ N * (C_im * (qNormConst q)⁻¹))
    have hF_ioc : ‖∫ t in Set.Ioc (0 : ℝ) t₀, F_rem t‖ ≤
        ∫ t in Set.Ioc (0 : ℝ) t₀,
          (2 * K_c * q ^ N * (C_im * (qNormConst q)⁻¹)) *
            (t ^ ((N : ℤ) - 1) * (kappaE q ((t / r : ℝ) : ℂ)).re) := by
      refine (norm_integral_le_integral_norm _).trans (setIntegral_mono_on
        (hF_int.mono_set Set.Ioc_subset_Ioi_self).norm
        ((hint_kap.mono_set Set.Ioc_subset_Ioi_self).const_mul _) measurableSet_Ioc fun t ht ↦ ?_)
      have ht_pos : 0 < t := ht.1
      have h_pow : t ^ N / t = t ^ ((N : ℤ) - 1) := by
        rw [← zpow_natCast t N, zpow_sub₀ ht_pos.ne', zpow_one]
      have hkap_nn : 0 ≤ (kappaE q ((t / r : ℝ) : ℂ)).re := by
        rw [kappaE_def, qExpKernel_ofReal_pos_eq hq0 (div_pos ht_pos hr_pos),
          ← Complex.ofReal_mul, Complex.ofReal_re]; positivity
      dsimp only [F_rem]
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
      calc _ ≤ (2 * K_c * q ^ N * t ^ N) *
              (C_im * (qNormConst q)⁻¹ * (kappaE q ((t / r : ℝ) : ℂ)).re) / t := by
            gcongr; exacts [hhead_rem ht_pos ht.2, hker_kappa ht_pos]
        _ = (2 * K_c * q ^ N * (C_im * (qNormConst q)⁻¹)) *
              ((t ^ N / t) * (kappaE q ((t / r : ℝ) : ℂ)).re) := by ring
        _ = _ := by rw [h_pow]
    have h_ioc_le_ioi :
        ∫ t in Set.Ioc (0 : ℝ) t₀, t ^ ((N : ℤ) - 1) * (kappaE q ((t / r : ℝ) : ℂ)).re ≤
          ∫ t in Set.Ioi (0 : ℝ), t ^ ((N : ℤ) - 1) * (kappaE q ((t / r : ℝ) : ℂ)).re := by
      refine setIntegral_mono_set hint_kap
        (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
        Set.Ioc_subset_Ioi_self.eventuallySubset
      have ht_pos : 0 < t := Set.mem_Ioi.mp ht
      have hkap_nn : 0 ≤ (kappaE q ((t / r : ℝ) : ℂ)).re := by
        rw [kappaE_def, qExpKernel_ofReal_pos_eq hq0 (div_pos ht_pos hr_pos),
          ← Complex.ofReal_mul, Complex.ofReal_re]; positivity
      exact mul_nonneg (zpow_nonneg ht_pos.le _) hkap_nn
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hqnc_pos.le]
    calc qNormConst q * ‖∫ t in Set.Ioc (0 : ℝ) t₀, F_rem t‖
        ≤ qNormConst q * ∫ t in Set.Ioc (0 : ℝ) t₀,
            (2 * K_c * q ^ N * (C_im * (qNormConst q)⁻¹)) *
              (t ^ ((N : ℤ) - 1) * (kappaE q ((t / r : ℝ) : ℂ)).re) := by
          exact mul_le_mul_of_nonneg_left hF_ioc hqnc_pos.le
      _ = C_pre * ∫ t in Set.Ioc (0 : ℝ) t₀,
            t ^ ((N : ℤ) - 1) * (kappaE q ((t / r : ℝ) : ℂ)).re := by
          rw [integral_const_mul]; dsimp [C_pre]; ring
      _ ≤ C_pre * (r ^ N * q ^ (-(((N : ℤ) * ((N : ℤ) - 1)) / 2))) := by
          rw [← heval_kap]
          exact mul_le_mul_of_nonneg_left h_ioc_le_ioi (by dsimp [C_pre]; positivity)
      _ = C₁ * r ^ N := by
          have hpre_eq : C_pre = C_im * (2 * K_c * q ^ N) := by
            dsimp [C_pre]; field_simp [hqnc_pos.ne']
          rw [hpre_eq]; dsimp [C₁]; ring
  have hpiece2 : ‖(qNormConst q : ℂ) * ∫ t in Set.Ioi t₀, F_rem t‖ ≤ C₂ * r ^ N := by
    have hw_re_lt2 : w.re < Real.log (q ^ 2 / D) := by
      have h1 : Real.exp w.re < q ^ 2 / D := by simpa [Complex.norm_exp] using hw_exp
      rwa [← Real.exp_log (by positivity : 0 < q ^ 2 / D), Real.exp_lt_exp] at h1
    have hF_ioi_bd : ∀ {t : ℝ}, t₀ < t →
        ‖F_rem t‖ ≤ K_rem * C_im * C_tail_ρ * r ^ N * t ^ (-2 : ℝ) := by
      intro t ht
      have ht_pos : 0 < t := ht₀.trans ht
      have hrem_bd : ‖qBorelMerom (q : ℂ) a b (t : ℂ) - P_N (t : ℂ)‖ ≤
          K_rem * t ^ (3 / 2 : ℝ) * Real.exp ((Real.log (D * t)) ^ 2 / (-2 * Real.log q)) :=
        (norm_sub_le _ _).trans ((add_le_add (hKB ht.le) (hP_bd ht.le)).trans_eq (by
          dsimp [K_rem]; ring))
      have ht_pow : t ^ (3 / 2 : ℝ) / t = Real.exp ((1 / 2 : ℝ) * Real.log t) := by
        calc t ^ (3 / 2 : ℝ) / t = t ^ (3 / 2 : ℝ) / t ^ (1 : ℝ) := by rw [Real.rpow_one]
          _ = t ^ ((3 / 2 : ℝ) - 1) := (Real.rpow_sub ht_pos _ _).symm
          _ = Real.exp ((1 / 2 : ℝ) * Real.log t) := by
              rw [Real.rpow_def_of_pos ht_pos]; congr 1; ring
      have hcomb_e :
          t ^ (3 / 2 : ℝ) * Real.exp ((Real.log (D * t)) ^ 2 / (-2 * Real.log q)) *
            Real.exp ((Real.log t - w.re - Real.log q / 2) ^ 2 / (2 * Real.log q)) / t =
          Real.exp (((Real.log D + w.re) / (-Real.log q)) * Real.log t +
            (Real.log D) ^ 2 / (-2 * Real.log q) -
            (w.re + Real.log q / 2) ^ 2 / (-2 * Real.log q)) := by
        rw [show t ^ (3 / 2 : ℝ) * Real.exp ((Real.log (D * t)) ^ 2 / (-2 * Real.log q)) *
              Real.exp ((Real.log t - w.re - Real.log q / 2) ^ 2 / (2 * Real.log q)) / t =
            Real.exp ((Real.log (D * t)) ^ 2 / (-2 * Real.log q)) *
              Real.exp ((Real.log t - w.re - Real.log q / 2) ^ 2 / (2 * Real.log q)) *
              (t ^ (3 / 2 : ℝ) / t) by ring,
          ht_pow, ← Real.exp_add, ← Real.exp_add, borel_kernel_exponent_eq hq0 hq1 hD w.re t ht_pos]
      have hexp_bd :
          t ^ (3 / 2 : ℝ) * Real.exp ((Real.log (D * t)) ^ 2 / (-2 * Real.log q)) *
            Real.exp ((Real.log t - w.re - Real.log q / 2) ^ 2 / (2 * Real.log q)) / t ≤
          C_tail_ρ * r ^ N * t ^ (-2 : ℝ) := by
        rw [hcomb_e, ← Real.rpow_natCast r N, Real.rpow_def_of_pos hr_pos,
          Real.rpow_def_of_pos ht_pos, ← hw_re_eq]
        dsimp [C_tail_ρ]; rw [← Real.exp_add, ← Real.exp_add]
        exact Real.exp_le_exp.mpr ((tail_exponent_le hq0 hq1 hD ht₀ ht rfl hw_re_lt2 N).trans_eq
          (by ring))
      dsimp only [F_rem]
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht_pos.le,
        qExpKernelLog_norm_eq hq0 hq1 ht_pos w]
      calc _ ≤ (K_rem * t ^ (3 / 2 : ℝ) * Real.exp ((Real.log (D * t)) ^ 2 / (-2 * Real.log q))) *
              (C_im * Real.exp ((Real.log t - w.re - Real.log q / 2) ^ 2 / (2 * Real.log q))) /
                t := by gcongr
        _ = K_rem * C_im * (t ^ (3 / 2 : ℝ) *
              Real.exp ((Real.log (D * t)) ^ 2 / (-2 * Real.log q)) *
              Real.exp ((Real.log t - w.re - Real.log q / 2) ^ 2 / (2 * Real.log q)) / t) := by
            ring
        _ ≤ K_rem * C_im * (C_tail_ρ * r ^ N * t ^ (-2 : ℝ)) := by gcongr
        _ = K_rem * C_im * C_tail_ρ * r ^ N * t ^ (-2 : ℝ) := by ring
    have hint_t2 : IntegrableOn (fun t : ℝ ↦ (K_rem * C_im * C_tail_ρ * r ^ N) * t ^ (-2 : ℝ))
        (Set.Ioi t₀) := (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ht₀).const_mul _
    have h_int_t2_val : ∫ t in Set.Ioi t₀, t ^ (-2 : ℝ) = t₀⁻¹ := by
      have h1 := integral_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) ht₀
      rw [h1, show (-2 : ℝ) + 1 = -1 by norm_num, Real.rpow_neg_one]; ring
    have h_ioi_norm : ‖∫ t in Set.Ioi t₀, F_rem t‖ ≤ (K_rem * C_im * C_tail_ρ * r ^ N) / t₀ := by
      refine (norm_integral_le_integral_norm _).trans ?_
      have h_le := setIntegral_mono_on (hF_int.mono_set (Set.Ioi_subset_Ioi ht₀.le)).norm hint_t2
        measurableSet_Ioi fun t ht ↦ hF_ioi_bd (Set.mem_Ioi.mp ht)
      exact h_le.trans_eq (by rw [integral_const_mul, h_int_t2_val, div_eq_mul_inv])
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hqnc_pos.le]
    exact (mul_le_mul_of_nonneg_left h_ioi_norm hqnc_pos.le).trans_eq (by dsimp [C₂]; ring)
  rw [hrem_eq, mul_add]
  have hrN : 0 ≤ r ^ N := pow_nonneg hr_pos.le N
  have htri := (norm_add_le ((qNormConst q : ℂ) * ∫ t in Set.Ioc (0 : ℝ) t₀, F_rem t)
    ((qNormConst q : ℂ) * ∫ t in Set.Ioi t₀, F_rem t)).trans (add_le_add hpiece1 hpiece2)
  dsimp [C]; nlinarith

/-- Big-$O$ asymptotic expansion `\eqref{sectors}` for `ySolELog` on every horizontal strip
$|\mathrm{Im}(w)| \le \theta$ (all Riemann sheets, `main.tex` L176--177):
$$y_{E,\log}(w) - \sum_{n=0}^{N-1} c_n q^{-\binom{n}{2}} (-q e^w)^n = O\bigl((e^w)^N\bigr)$$
as $e^w \to 0$ inside $\{w \in \mathbb{C} : |\mathrm{Im}(w)| \le \theta\}$. -/
theorem ySolELog_isBigO_remainder_strip {q M D θ : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hM : 0 ≤ M)
    (hD : 0 < D) (hθ : 0 < θ) {a b : ℕ → ℂ} (ha0 : a 0 = 1) (hb0 : b 0 = 1)
    (hsum : ∀ l : ℕ,
      ∑ m ∈ Finset.range (l + 1),
        ‖dCoeff (q : ℂ) a b m * alphaCoeff (q : ℂ) a b (l - m)‖ ≤ M * D ^ l)
    (N : ℕ) :
    (fun w : ℂ ↦ ySolELog q a b w -
        ∑ n ∈ Finset.range N,
          cCoeff (q : ℂ) a b n * (q : ℂ) ^ (-(n.choose 2 : ℤ)) *
            (-(q : ℂ) * Complex.exp w) ^ n)
      =O[Filter.comap Complex.exp (𝓝 (0 : ℂ)) ⊓ 𝓟 {w : ℂ | |w.im| ≤ θ}]
      (fun w : ℂ ↦ (Complex.exp w) ^ N) := by
  obtain ⟨C, _, R₀, hR₀, hbd⟩ :=
    ySolELog_remainder_bound_strip hq0 hq1 hM hD hθ ha0 hb0 hsum N
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [Filter.inter_mem_inf
    (Filter.preimage_mem_comap (Metric.ball_mem_nhds 0 hR₀))
    (Filter.mem_principal_self {w : ℂ | |w.im| ≤ θ})] with w hw
  rw [norm_pow]
  exact hbd hw.2 (by simpa [Set.mem_preimage, Metric.mem_ball, dist_zero_right] using hw.1)

end LogCoverAsymptotics

end Papers.arxiv_2611_12688
