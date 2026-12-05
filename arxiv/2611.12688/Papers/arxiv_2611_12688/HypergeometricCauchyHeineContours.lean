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

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2611_12688.AnalyticKummer
public import Papers.arxiv_2611_12688.Defs
public import Papers.arxiv_2611_12688.HypergeometricCauchyHeineHalfPlane
public import Papers.arxiv_2611_12688.HypergeometricConnections

import PaperLib.Analysis.SectorialCalculus.Sector
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Papers.arxiv_2611_12688.HyperterminantKernels
import Papers.arxiv_2611_12688.ThetaLaplaceAnalyticity

/-!
# Rotated Laplace Contours and Uniform Strip Bounds for ${}_2\phi_0$

This module proves uniform strip bounds and large-$R$ decay for `yELog2Phi0` and the rotated
$\theta$-Laplace continuation `yRotTheta2Phi0` used in the unrestricted Cauchy–Heine proof.
-/

public section

namespace Papers.arxiv_2611_12688

open Complex Filter MeasureTheory Metric Set
open TauCeti (qPochhammer qPochhammerInf)
open QCalculus (phi11)
open scoped BigOperators Real Topology

section RotatedThetaAndDecay

private lemma q_ne_zero_hch {q : ℝ} (hq0 : 0 < q) : (q : ℂ) ≠ 0 :=
  Complex.ofReal_ne_zero.mpr hq0.ne'

/-- Auxiliary lemma `integral_Ioi_comp_mul_hch` for the Cauchy–Heine proof. -/
lemma integral_Ioi_comp_mul_hch {R : ℝ} (hR : 0 < R) (f : ℝ → ℂ) :
    (∫ t in Set.Ioi (0 : ℝ), f t) = (R : ℂ) * ∫ u in Set.Ioi (0 : ℝ), f (R * u) := by
  have him : (fun u : ℝ ↦ R * u) '' Set.Ioi 0 = Set.Ioi 0 := by
    ext t; simp only [Set.mem_image, Set.mem_Ioi]
    exact ⟨fun ⟨u, hu, h⟩ ↦ h ▸ mul_pos hR hu,
      fun ht ↦ ⟨t / R, div_pos ht hR, mul_div_cancel₀ t hR.ne'⟩⟩
  have hderiv : ∀ u ∈ Set.Ioi (0 : ℝ), HasDerivWithinAt (fun x : ℝ ↦ R * x) R (Set.Ioi 0) u :=
    fun u _ ↦ by simpa using ((hasDerivAt_id u).const_mul R).hasDerivWithinAt
  have hinj : Set.InjOn (fun u : ℝ ↦ R * u) (Set.Ioi 0) :=
    fun _ _ _ _ h ↦ mul_left_cancel₀ hR.ne' h
  conv_lhs => rw [← him, MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioi hderiv hinj]
  simp only [abs_of_pos hR, Complex.real_smul, MeasureTheory.integral_const_mul]

/-- Auxiliary lemma `intervalIntegral_exp_eq_div_hch` for the Cauchy–Heine proof. -/
lemma intervalIntegral_exp_eq_div_hch {a b : ℝ} (ha : 0 < a) (hab : a ≤ b)
    (h : ℝ → ℂ) (hh : ContinuousOn h (Set.Icc a b)) :
    (∫ x in Real.log a..Real.log b, h (Real.exp x)) = ∫ t in a..b, h t / (t : ℂ) := by
  have hlog : Real.log a ≤ Real.log b := Real.log_le_log ha hab
  have himg : ∀ t ∈ Real.exp '' Set.uIcc (Real.log a) (Real.log b), t ∈ Set.Icc a b := by
    rintro _ ⟨x, hx, rfl⟩
    rw [Set.uIcc_of_le hlog] at hx
    exact ⟨(Real.exp_log ha).symm.trans_le (Real.exp_le_exp.mpr hx.1),
      (Real.exp_le_exp.mpr hx.2).trans (Real.exp_log (ha.trans_le hab)).le⟩
  have hcont_div : ContinuousOn (fun t : ℝ ↦ h t / (t : ℂ)) (Set.Icc a b) := fun t ht ↦
    ((hh t ht).div (Complex.continuous_ofReal.continuousWithinAt)
      (Complex.ofReal_ne_zero.mpr (lt_of_lt_of_le ha ht.1).ne'))
  have hcont_lhs : ContinuousOn (fun x : ℝ ↦ h (Real.exp x)) (Set.Icc (Real.log a) (Real.log b)) :=
    hh.comp Real.continuous_exp.continuousOn fun x hx ↦
      ⟨(Real.exp_log ha).symm.trans_le (Real.exp_le_exp.mpr hx.1),
       (Real.exp_le_exp.mpr hx.2).trans (Real.exp_log (ha.trans_le hab)).le⟩
  have hL_int : IntervalIntegrable (fun x : ℝ ↦ h (Real.exp x)) volume (Real.log a) (Real.log b) :=
    hcont_lhs.intervalIntegrable_of_Icc hlog
  have hR_int : IntervalIntegrable (fun t : ℝ ↦ h t / (t : ℂ)) volume a b :=
    hcont_div.intervalIntegrable_of_Icc hab
  have hcomp := fun (L : ℂ →L[ℝ] ℝ) ↦ intervalIntegral.integral_comp_mul_deriv'
    (f := Real.exp) (f' := Real.exp) (a := Real.log a) (b := Real.log b)
    (g := fun t : ℝ ↦ L (h t / (t : ℂ)))
    (fun x _ ↦ Real.hasDerivAt_exp x) Real.continuous_exp.continuousOn
    ((L.continuous.comp_continuousOn hcont_div).mono himg)
  have hre := hcomp Complex.reCLM
  have him := hcomp Complex.imCLM
  rw [Real.exp_log ha, Real.exp_log (ha.trans_le hab)] at hre him
  have hsimp : ∀ (L : ℂ →L[ℝ] ℝ),
      (fun x : ℝ ↦ ((fun t : ℝ ↦ L (h t / (t : ℂ))) ∘ Real.exp) x * Real.exp x) =
        fun x : ℝ ↦ L (h (Real.exp x)) := fun L ↦ funext fun x ↦ by
    have hexp_ne : (Real.exp x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos x).ne'
    change L (h (Real.exp x) / (Real.exp x : ℂ)) * Real.exp x = L (h (Real.exp x))
    calc L (h (Real.exp x) / (Real.exp x : ℂ)) * Real.exp x
        = (Real.exp x : ℝ) • L (h (Real.exp x) / (Real.exp x : ℂ)) := by
          rw [mul_comm, ← smul_eq_mul]
      _ = L ((Real.exp x : ℝ) • (h (Real.exp x) / (Real.exp x : ℂ))) := (L.map_smul _ _).symm
      _ = L (h (Real.exp x)) := by rw [Complex.real_smul, mul_div_cancel₀ _ hexp_ne]
  apply Complex.ext
  · change Complex.reCLM (∫ x in Real.log a..Real.log b, h (Real.exp x)) =
      Complex.reCLM (∫ t in a..b, h t / (t : ℂ))
    rw [← Complex.reCLM.intervalIntegral_comp_comm hL_int,
      ← Complex.reCLM.intervalIntegral_comp_comm hR_int, ← hre, hsimp Complex.reCLM]
  · change Complex.imCLM (∫ x in Real.log a..Real.log b, h (Real.exp x)) =
      Complex.imCLM (∫ t in a..b, h t / (t : ℂ))
    rw [← Complex.imCLM.intervalIntegral_comp_comm hL_int,
      ← Complex.imCLM.intervalIntegral_comp_comm hR_int, ← him, hsimp Complex.imCLM]

/-- Auxiliary lemma `yELog2Phi0_uniform_decay` for the Cauchy–Heine proof. -/
lemma yELog2Phi0_uniform_decay {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b : ℂ}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    ∀ δ > (0 : ℝ), ∃ R₁ ≥ (1 : ℝ), ∀ R : ℝ, R₁ ≤ R → ∀ θ : ℝ, |θ| ≤ Real.pi →
      ‖yELog2Phi0 q a b ((Real.log R : ℂ) + (θ : ℂ) * Complex.I)‖ ≤ δ := by
  obtain ⟨C₀, hC₀, hC₀_bd⟩ := norm_twoPhi1Merom_le_const_of_nonneg hq0 hq1 ha.le hb
  obtain ⟨C₁, hC₁, ε, hε, hC₁_bd⟩ := norm_twoPhi1Merom_le_rpow hq0 hq1 ha hb
  let L : ℝ := -Real.log q
  have hL : 0 < L := neg_pos.mpr (Real.log_neg hq0 hq1)
  let C_im : ℝ := Real.exp (Real.pi ^ 2 / (2 * L))
  let g_dom : ℝ → ℝ := fun u ↦ C_im * Real.exp (9 * L) * (if u ≤ 1 then 1 else u ^ (-2 : ℝ))
  have hg_int : Integrable g_dom (volume.restrict (Set.Ioi 0)) := by
    change IntegrableOn g_dom (Set.Ioi 0)
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact IntegrableOn.union
      ((integrableOn_const (C := C_im * Real.exp (9 * L)) (hs := measure_Ioc_lt_top.ne)).congr_fun
        (fun u hu ↦ by simp [g_dom, hu.2]) measurableSet_Ioc)
      (IntegrableOn.congr_fun
        ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul
          (C_im * Real.exp (9 * L)))
        (fun u hu ↦ by simp [g_dom, not_le.mpr (Set.mem_Ioi.mp hu)]) measurableSet_Ioi)
  have hdom_ker : ∀ {u θ : ℝ}, 0 < u → |θ| ≤ Real.pi →
      ‖qExpKernelLog q ((Real.log u : ℂ) - (θ : ℂ) * Complex.I)‖ / u ≤
        C_im * Real.exp (-((Real.log u - Real.log q / 2) ^ 2 / (2 * L))) / u := by
    intro u θ hu hθ
    rw [qExpKernelLog_norm_eq hq0 hq1 hu ((θ : ℂ) * Complex.I)]
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
      Complex.I_re, mul_zero, add_zero, Complex.mul_re, sub_zero, sub_self]
    have him : Real.exp (θ ^ 2 / (-2 * Real.log q)) ≤ C_im := by
      refine Real.exp_le_exp.mpr ?_
      rw [show θ ^ 2 / (-2 * Real.log q) = θ ^ 2 / (2 * L) by dsimp [L]; ring]
      exact div_le_div_of_nonneg_right
        (sq_le_sq' (by linarith [abs_le.mp hθ]) (abs_le.mp hθ).2) (by positivity)
    have hre : Real.exp ((Real.log u - Real.log q / 2) ^ 2 / (2 * Real.log q)) =
        Real.exp (-((Real.log u - Real.log q / 2) ^ 2 / (2 * L))) := by
      congr 1; dsimp [L]; ring
    rw [hre]; exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right him (Real.exp_pos _).le)
      hu.le
  have hker_le_g : ∀ {u θ : ℝ}, 0 < u → |θ| ≤ Real.pi →
      C_im * Real.exp (-((Real.log u - Real.log q / 2) ^ 2 / (4 * L))) / u ≤ g_dom u := by
    intro u θ hu _
    set v : ℝ := Real.log u - Real.log q / 2
    have hquad : 0 ≤ (|v| - 4 * L) ^ 2 / (4 * L) := div_nonneg (sq_nonneg _) (by positivity)
    have hv_sq : 2 * |v| - 4 * L ≤ v ^ 2 / (4 * L) := by
      have : v ^ 2 / (4 * L) = 2 * |v| - 4 * L + (|v| - 4 * L) ^ 2 / (4 * L) := by
        rw [← sq_abs v]; field_simp [hL.ne']; ring
      linarith
    have hlog_v : |Real.log u| ≤ |v| + L / 2 := by
      have h1 : Real.log u = v + Real.log q / 2 := by dsimp [v]; ring
      rw [h1]; refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_two, show |Real.log q| = L by exact abs_of_neg (Real.log_neg hq0 hq1)]
    have hexp_le : Real.exp (-(v ^ 2 / (4 * L))) / u ≤
        Real.exp (9 * L) * (if u ≤ 1 then 1 else u ^ (-2 : ℝ)) := by
      have h1 : -(v ^ 2 / (4 * L)) ≤ 9 * L - 2 * |Real.log u| := by linarith
      calc Real.exp (-(v ^ 2 / (4 * L))) / u
          ≤ Real.exp (9 * L - 2 * |Real.log u|) / u :=
            div_le_div_of_nonneg_right (Real.exp_le_exp.mpr h1) hu.le
        _ = Real.exp (9 * L) * (Real.exp (-2 * |Real.log u|) / u) := by
            rw [sub_eq_add_neg, Real.exp_add]; ring
        _ ≤ Real.exp (9 * L) * (if u ≤ 1 then 1 else u ^ (-2 : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            by_cases hle : u ≤ 1
            · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h),
                abs_of_nonpos (Real.log_nonpos hu.le hle), div_le_one hu]
              calc Real.exp (-2 * -Real.log u) = Real.exp (Real.log u * 2) := by ring_nf
                _ = u ^ (2 : ℝ) := (Real.rpow_def_of_pos hu _).symm
                _ ≤ u ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hu hle (by norm_num)
                _ = u := Real.rpow_one u
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hle)]
              push Not at hle
              rw [abs_of_nonneg (Real.log_pos hle).le, Real.rpow_def_of_pos hu]
              conv_lhs => rhs; rw [← Real.exp_log hu]
              rw [← Real.exp_sub, Real.exp_le_exp]; linarith [Real.log_pos hle]
    calc C_im * Real.exp (-(v ^ 2 / (4 * L))) / u
        = C_im * (Real.exp (-(v ^ 2 / (4 * L))) / u) := by ring
      _ ≤ C_im * (Real.exp (9 * L) * (if u ≤ 1 then 1 else u ^ (-2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le
      _ = g_dom u := by dsimp [g_dom]; ring
  let I₀ : ℝ := ∫ u in Set.Ioi (0 : ℝ), g_dom u
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun u ↦ by
    dsimp [g_dom]; refine mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) ?_
    by_cases h : u ≤ 1
    · simp [h]
    · simp only [h, ↓reduceIte]; exact Real.rpow_nonneg (by linarith [not_le.mp h]) _
  have hqnc_pos : 0 < qNormConst q := by
    rw [qNormConst_def]
    exact one_div_pos.mpr (Real.sqrt_pos.mpr
      (by have := Real.log_neg hq0 hq1; nlinarith [Real.pi_pos]))
  let M : ℝ := qNormConst q * (I₀ + 1)
  have hM_pos : 0 < M := mul_pos hqnc_pos (by linarith)
  intro δ hδ
  have htail_lim : Tendsto (fun R : ℝ ↦
      M * (C₀ * Real.exp (-((Real.log R) ^ 2 / (64 * L))) +
        C₁ * (1 + q * R ^ (1 / 2 : ℝ)) ^ (-ε))) atTop (𝓝 0) := by
    have h1 : Tendsto (fun R : ℝ ↦ Real.exp (-((Real.log R) ^ 2 / (64 * L)))) atTop (𝓝 0) := by
      refine Real.tendsto_exp_atBot.comp (tendsto_neg_atBot_iff.mpr ?_)
      exact ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp Real.tendsto_log_atTop).atTop_div_const
        (by positivity)
    have h2 : Tendsto (fun R : ℝ ↦ (1 + q * R ^ (1 / 2 : ℝ)) ^ (-ε)) atTop (𝓝 0) := by
      refine (tendsto_rpow_neg_atTop hε).comp ?_
      refine tendsto_const_nhds.add_atTop (Tendsto.const_mul_atTop hq0 ?_)
      exact tendsto_rpow_atTop (by positivity)
    simpa [mul_zero, add_zero] using
      tendsto_const_nhds.mul ((h1.const_mul C₀).add (h2.const_mul C₁))
  obtain ⟨R₀, hR₀⟩ := (htail_lim.eventually (Metric.ball_mem_nhds 0 hδ)).exists_forall_of_atTop
  let R₁ : ℝ := max (max 1 (Real.exp (2 * L))) R₀
  refine ⟨R₁, le_trans (le_max_left _ _) (le_max_left _ _), fun R hR θ hθ ↦ ?_⟩
  have hR1 : 1 ≤ R := (le_max_left _ _).trans ((le_max_left _ _).trans hR)
  have hR_exp : Real.exp (2 * L) ≤ R := (le_max_right _ _).trans ((le_max_left _ _).trans hR)
  have hR_pos : 0 < R := by linarith
  have hR_R₀ : R₀ ≤ R := (le_max_right _ _).trans hR
  have hlogR_ge : 2 * L ≤ Real.log R := by
    simpa [Real.log_exp] using Real.log_le_log (Real.exp_pos _) hR_exp
  have hqnorm_eq :
      yELog2Phi0 q a b ((Real.log R : ℂ) + (θ : ℂ) * Complex.I) =
        (qNormConst q : ℂ) * ∫ u in Set.Ioi (0 : ℝ),
          twoPhi1Merom a b (q : ℂ) ((q : ℂ) * ((R * u : ℝ) : ℂ)) *
            qExpKernelLog q ((Real.log u : ℂ) - (θ : ℂ) * Complex.I) / (u : ℂ) := by
    rw [yELog2Phi0_def, qLaplaceELog_def]
    congr 1
    calc (∫ t in Set.Ioi (0 : ℝ), twoPhi1Merom a b (q : ℂ) ((q : ℂ) * (t : ℂ)) *
            qExpKernelLog q ((Real.log t : ℂ) - ((Real.log R : ℂ) + (θ : ℂ) * Complex.I)) /
              (t : ℂ))
        = (R : ℂ) * ∫ u in Set.Ioi (0 : ℝ),
            twoPhi1Merom a b (q : ℂ) ((q : ℂ) * ((R * u : ℝ) : ℂ)) *
              qExpKernelLog q ((Real.log (R * u) : ℂ) -
                ((Real.log R : ℂ) + (θ : ℂ) * Complex.I)) / ((R * u : ℝ) : ℂ) :=
          integral_Ioi_comp_mul_hch hR_pos _
      _ = (R : ℂ) * ∫ u in Set.Ioi (0 : ℝ),
            (R : ℂ)⁻¹ * (twoPhi1Merom a b (q : ℂ) ((q : ℂ) * ((R * u : ℝ) : ℂ)) *
              qExpKernelLog q ((Real.log u : ℂ) - (θ : ℂ) * Complex.I) / (u : ℂ)) := by
          congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
          have hu_pos : 0 < u := Set.mem_Ioi.mp hu
          rw [Real.log_mul hR_pos.ne' hu_pos.ne']; push_cast
          have hlog_eq : (Real.log R : ℂ) + (Real.log u : ℂ) -
              ((Real.log R : ℂ) + (θ : ℂ) * Complex.I) =
              (Real.log u : ℂ) - (θ : ℂ) * Complex.I := by ring
          rw [hlog_eq]; field_simp [Complex.ofReal_ne_zero.mpr hR_pos.ne',
            Complex.ofReal_ne_zero.mpr hu_pos.ne']
      _ = (R : ℂ) * ((R : ℂ)⁻¹ * ∫ u in Set.Ioi (0 : ℝ),
            twoPhi1Merom a b (q : ℂ) ((q : ℂ) * ((R * u : ℝ) : ℂ)) *
              qExpKernelLog q ((Real.log u : ℂ) - (θ : ℂ) * Complex.I) / (u : ℂ)) := by
          rw [integral_const_mul]
      _ = _ := by
          rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hR_pos.ne'), one_mul]
  let α_R : ℝ := C₀ * Real.exp (-((Real.log R) ^ 2 / (64 * L))) +
    C₁ * (1 + q * R ^ (1 / 2 : ℝ)) ^ (-ε)
  have hαR_nn : 0 ≤ α_R := by positivity
  have hg_nn : ∀ u : ℝ, 0 ≤ g_dom u := fun u ↦ by
    dsimp [g_dom]; refine mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) ?_
    by_cases h : u ≤ 1
    · simp [h]
    · simp only [h, ↓reduceIte]; exact Real.rpow_nonneg (by linarith [not_le.mp h]) _
  have hint_bd : ∀ u ∈ Set.Ioi (0 : ℝ),
      ‖twoPhi1Merom a b (q : ℂ) ((q : ℂ) * ((R * u : ℝ) : ℂ)) *
          qExpKernelLog q ((Real.log u : ℂ) - (θ : ℂ) * Complex.I) / (u : ℂ)‖ ≤
        α_R * g_dom u := fun u hu ↦ by
    have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu_pos.le, mul_div_assoc]
    have hker := hdom_ker hu_pos hθ
    have hexp2 : Real.exp (-((Real.log u - Real.log q / 2) ^ 2 / (2 * L))) =
        Real.exp (-((Real.log u - Real.log q / 2) ^ 2 / (4 * L))) *
          Real.exp (-((Real.log u - Real.log q / 2) ^ 2 / (4 * L))) := by
      rw [← Real.exp_add]; congr 1; ring
    have hker_split :
        C_im * Real.exp (-((Real.log u - Real.log q / 2) ^ 2 / (2 * L))) / u =
          Real.exp (-((Real.log u - Real.log q / 2) ^ 2 / (4 * L))) *
            (C_im * Real.exp (-((Real.log u - Real.log q / 2) ^ 2 / (4 * L))) / u) := by
      rw [hexp2]; ring
    by_cases hu_sm : u ≤ R ^ (-(1 / 2 : ℝ))
    · have hlog_u : Real.log u ≤ -(1 / 2 : ℝ) * Real.log R := by
        calc Real.log u ≤ Real.log (R ^ (-(1 / 2 : ℝ))) := Real.log_le_log hu_pos hu_sm
          _ = -(1 / 2 : ℝ) * Real.log R := Real.log_rpow hR_pos _
      have hv_bd : (Real.log R) / 4 ≤ -(Real.log u - Real.log q / 2) := by
        have h1 : Real.log q / 2 = -L / 2 := by dsimp [L]; ring
        linarith
      have hv_sq : (Real.log R) ^ 2 / (64 * L) ≤ (Real.log u - Real.log q / 2) ^ 2 / (4 * L) := by
        have hlogR_nn : 0 ≤ Real.log R := by linarith
        have hsq : (Real.log R / 4) ^ 2 ≤ (-(Real.log u - Real.log q / 2)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hv_bd 2
        rw [neg_sq] at hsq
        calc (Real.log R) ^ 2 / (64 * L) = (Real.log R / 4) ^ 2 / (4 * L) := by ring
          _ ≤ (Real.log u - Real.log q / 2) ^ 2 / (4 * L) :=
              div_le_div_of_nonneg_right hsq (by positivity)
      have hphi_bd : ‖twoPhi1Merom a b (q : ℂ) ((q : ℂ) * ((R * u : ℝ) : ℂ))‖ ≤ C₀ := by
        simpa [← Complex.ofReal_mul] using hC₀_bd (q * (R * u)) (by positivity)
      have hexp_le : Real.exp (-((Real.log u - Real.log q / 2) ^ 2 / (4 * L))) ≤
          Real.exp (-((Real.log R) ^ 2 / (64 * L))) := Real.exp_le_exp.mpr (by linarith)
      have hker_g : ‖qExpKernelLog q ((Real.log u : ℂ) - (θ : ℂ) * Complex.I)‖ / u ≤
          Real.exp (-((Real.log R) ^ 2 / (64 * L))) * g_dom u :=
        hker.trans (hker_split.symm ▸ mul_le_mul hexp_le (hker_le_g hu_pos hθ)
          (div_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hu_pos.le)
          (Real.exp_pos _).le)
      calc ‖twoPhi1Merom a b (q : ℂ) ((q : ℂ) * ((R * u : ℝ) : ℂ))‖ *
              (‖qExpKernelLog q ((Real.log u : ℂ) - (θ : ℂ) * Complex.I)‖ / u)
          ≤ C₀ * (Real.exp (-((Real.log R) ^ 2 / (64 * L))) * g_dom u) :=
            mul_le_mul hphi_bd hker_g (by positivity) hC₀.le
        _ ≤ α_R * g_dom u := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right
              (le_add_of_le_of_nonneg le_rfl (by positivity)) (hg_nn u)
    · push Not at hu_sm
      have hru_ge : R ^ (1 / 2 : ℝ) ≤ R * u := by
        calc R ^ (1 / 2 : ℝ) = R ^ (1 : ℝ) * R ^ (-(1 / 2 : ℝ)) := by
              rw [← Real.rpow_add hR_pos]; norm_num
          _ = R * R ^ (-(1 / 2 : ℝ)) := by rw [Real.rpow_one]
          _ ≤ R * u := mul_le_mul_of_nonneg_left hu_sm.le hR_pos.le
      have hphi_bd : ‖twoPhi1Merom a b (q : ℂ) ((q : ℂ) * ((R * u : ℝ) : ℂ))‖ ≤
          C₁ * (1 + q * R ^ (1 / 2 : ℝ)) ^ (-ε) := by
        have h1 := hC₁_bd (q * (R * u)) (Set.mem_Ioi.mpr (mul_pos hq0 (mul_pos hR_pos hu_pos)))
        have h2 : (1 + q * (R * u)) ^ (-ε) ≤ (1 + q * R ^ (1 / 2 : ℝ)) ^ (-ε) :=
          Real.rpow_le_rpow_of_nonpos (by positivity) (by gcongr) (by linarith)
        simpa [← Complex.ofReal_mul] using h1.trans (mul_le_mul_of_nonneg_left h2 hC₁.le)
      have hexp1 : Real.exp (-((Real.log u - Real.log q / 2) ^ 2 / (4 * L))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      have hker_g : ‖qExpKernelLog q ((Real.log u : ℂ) - (θ : ℂ) * Complex.I)‖ / u ≤
          1 * g_dom u :=
        hker.trans (hker_split.symm ▸ mul_le_mul hexp1 (hker_le_g hu_pos hθ)
          (div_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) hu_pos.le) zero_le_one)
      calc ‖twoPhi1Merom a b (q : ℂ) ((q : ℂ) * ((R * u : ℝ) : ℂ))‖ *
              (‖qExpKernelLog q ((Real.log u : ℂ) - (θ : ℂ) * Complex.I)‖ / u)
          ≤ (C₁ * (1 + q * R ^ (1 / 2 : ℝ)) ^ (-ε)) * (1 * g_dom u) :=
            mul_le_mul hphi_bd hker_g (by positivity) (by positivity)
        _ ≤ α_R * g_dom u := by
            rw [one_mul]
            exact mul_le_mul_of_nonneg_right
              (le_add_of_nonneg_of_le (by positivity) le_rfl) (hg_nn u)
  have hint_le : ‖∫ u in Set.Ioi (0 : ℝ),
      twoPhi1Merom a b (q : ℂ) ((q : ℂ) * ((R * u : ℝ) : ℂ)) *
        qExpKernelLog q ((Real.log u : ℂ) - (θ : ℂ) * Complex.I) / (u : ℂ)‖ ≤ α_R * I₀ := by
    calc ‖∫ u in Set.Ioi (0 : ℝ), _‖ ≤ ∫ u in Set.Ioi (0 : ℝ),
          ‖twoPhi1Merom a b (q : ℂ) ((q : ℂ) * ((R * u : ℝ) : ℂ)) *
            qExpKernelLog q ((Real.log u : ℂ) - (θ : ℂ) * Complex.I) / (u : ℂ)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ u in Set.Ioi (0 : ℝ), α_R * g_dom u :=
          integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (hg_int.const_mul α_R)
            (ae_restrict_of_forall_mem measurableSet_Ioi hint_bd)
      _ = α_R * I₀ := integral_const_mul _ _
  have hnorm_le : ‖yELog2Phi0 q a b ((Real.log R : ℂ) + (θ : ℂ) * Complex.I)‖ ≤ M * α_R := by
    rw [hqnorm_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hqnc_pos.le]
    calc qNormConst q * ‖∫ u in Set.Ioi (0 : ℝ), _‖
        ≤ qNormConst q * (α_R * I₀) := mul_le_mul_of_nonneg_left hint_le hqnc_pos.le
      _ ≤ qNormConst q * (α_R * (I₀ + 1)) := by gcongr; linarith
      _ = M * α_R := by dsimp [M]; ring
  have hR₀_bd := hR₀ R hR_R₀
  simp only [dist_zero_right] at hR₀_bd
  rw [Real.norm_of_nonneg (mul_nonneg hM_pos.le hαR_nn)] at hR₀_bd
  exact hnorm_le.trans hR₀_bd.le

private lemma qLaplaceTheta_comp_q_mul_hch {q : ℝ} (hq0 : 0 < q) (f : ℂ → ℂ) (z : ℂ) :
    qLaplaceTheta q (fun t ↦ f ((q : ℂ) * t)) z = qLaplaceTheta q f ((q : ℂ) * z) := by
  have hq_ne := q_ne_zero_hch hq0
  have hch := integral_Ioi_comp_mul_hch (inv_pos.mpr hq0) (fun t : ℝ ↦
    f ((q : ℂ) * (t : ℂ)) / (qThetaFn (q : ℂ) ((t : ℂ) / z) * (t : ℂ)))
  rw [qLaplaceTheta_def, qLaplaceTheta_def, hch, ← integral_const_mul]
  congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
  have hu0 : (u : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Set.mem_Ioi.mp hu).ne'
  push_cast
  have h1 : (q : ℂ) * ((q : ℂ)⁻¹ * (u : ℂ)) = (u : ℂ) := by field_simp [hq_ne]
  have h2 : (q : ℂ)⁻¹ * (u : ℂ) / z = (u : ℂ) / ((q : ℂ) * z) := by field_simp [hq_ne]
  rw [h1, h2]; field_simp [hq_ne, hu0]

/-- Auxiliary rotated-contour transform `yRotTheta2Phi0` for the Cauchy–Heine proof. -/
noncomputable def yRotTheta2Phi0 (q : ℝ) (a b : ℂ) (α : ℝ) (w : ℂ) : ℂ :=
  qLaplaceTheta q
    (fun t : ℂ ↦ twoPhi1Merom a b (q : ℂ) ((q : ℂ) * t * Complex.exp ((α : ℂ) * Complex.I)))
    (Complex.exp (w - (α : ℂ) * Complex.I))

/-- Defining formula for `yRotTheta2Phi0`. -/
theorem yRotTheta2Phi0_def (q : ℝ) (a b : ℂ) (α : ℝ) (w : ℂ) :
    yRotTheta2Phi0 q a b α w =
      qLaplaceTheta q
        (fun t : ℂ ↦
          twoPhi1Merom a b (q : ℂ) ((q : ℂ) * t * Complex.exp ((α : ℂ) * Complex.I)))
        (Complex.exp (w - (α : ℂ) * Complex.I)) := by
  unfold yRotTheta2Phi0; rfl

/-- Auxiliary lemma `yRotTheta2Phi0` for the Cauchy–Heine proof. -/
lemma yRotTheta2Phi0_differentiableOn {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b : ℂ}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) {α : ℝ} (hα : |α| ≤ Real.pi / 2) :
    DifferentiableOn ℂ (yRotTheta2Phi0 q a b α)
      {w : ℂ | α - Real.pi < w.im ∧ w.im < Real.pi + α} := by
  let e : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  have he_re : 0 ≤ e.re := by
    rw [show e = (Complex.cos (α : ℂ)) + (Complex.sin (α : ℂ)) * Complex.I by
      dsimp [e]; exact Complex.exp_mul_I α, Complex.add_re, Complex.mul_re,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re,
      Complex.I_im]
    ring_nf
    exact Real.cos_nonneg_of_mem_Icc (abs_le.mp hα)
  obtain ⟨C_B, hCB, hB_bd⟩ := norm_twoPhi1Merom_le_const_of_re_nonneg hq0 hq1 ha hb
  have hB_meas : AEStronglyMeasurable (fun t : ℝ ↦ twoPhi1Merom a b (q : ℂ) ((t : ℂ) * e))
      (volume.restrict (Set.Ioi 0)) :=
    aestronglyMeasurable_twoPhi1Merom_ray hq0 hq1 a hb he_re
  have hB_bdd : ∀ t : ℝ, 0 < t → ‖twoPhi1Merom a b (q : ℂ) ((t : ℂ) * e)‖ ≤ C_B := fun t ht ↦
    hB_bd (by rw [Complex.re_ofReal_mul]; exact mul_nonneg ht.le he_re)
  have hd := Papers.arxiv_2611_12688.differentiableOn_qLaplaceTheta_of_bdd
    (B := fun t : ℂ ↦ twoPhi1Merom a b (q : ℂ) (t * e)) hq0 hq1 hB_meas hCB.le hB_bdd
  intro w₀ hw₀
  have him : |(w₀ - (α : ℂ) * Complex.I).im| < Real.pi := by
    rw [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one,
      Complex.ofReal_im, Complex.I_re, mul_zero, add_zero]
    exact abs_lt.mpr ⟨by linarith [hw₀.1], by linarith [hw₀.2]⟩
  have hexp_slit : Complex.exp (w₀ - (α : ℂ) * Complex.I) ∈ Complex.slitPlane :=
    Complex.openSector_subset_slitPlane le_rfl (exp_mem_openSector_of_im_lt_hch him)
  have hcomp : DifferentiableAt ℂ (fun w : ℂ ↦
      qLaplaceTheta q (fun t : ℂ ↦ twoPhi1Merom a b (q : ℂ) (t * e))
        ((q : ℂ) * Complex.exp (w - (α : ℂ) * Complex.I))) w₀ :=
    DifferentiableAt.comp (g := fun z : ℂ ↦ qLaplaceTheta q
        (fun t : ℂ ↦ twoPhi1Merom a b (q : ℂ) (t * e)) ((q : ℂ) * z)) w₀
      (hd.differentiableAt (Complex.isOpen_slitPlane.mem_nhds hexp_slit))
      ((differentiableAt_fun_id.sub_const _).cexp)
  refine (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)).differentiableWithinAt
  dsimp only
  rw [yRotTheta2Phi0, ← qLaplaceTheta_comp_q_mul_hch hq0
    (fun t : ℂ ↦ twoPhi1Merom a b (q : ℂ) (t * e))]

/-- Auxiliary lemma `yRotTheta2Phi0` for the Cauchy–Heine proof. -/
lemma yRotTheta2Phi0_eq_uKumMeromTheta_strip {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) {α : ℝ} (hα : |α| ≤ Real.pi / 2)
    {w : ℂ} (hw_im : |w.im| < Real.pi / 2) (hwα : |α - w.im| < Real.pi / 2) :
    yRotTheta2Phi0 q a b α w = uKumMeromTheta q a b ((q : ℂ) * Complex.exp w) := by
  obtain ⟨C₀, hC₀, hC₀_bd⟩ := norm_twoPhi1Merom_le_const_of_re_nonneg hq0 hq1 ha hb
  have hθ0_pos : (0 : ℝ) < Real.pi / 2 := by positivity
  have hθ0_pi : Real.pi / 2 < Real.pi := by linarith [Real.pi_pos]
  obtain ⟨C_m1, hCm1, hκ_m1⟩ := kappaTheta_superpoly_bound hq0 hq1 hθ0_pos hθ0_pi (-1)
  obtain ⟨C_p1, hCp1, hκ_p1⟩ := kappaTheta_superpoly_bound hq0 hq1 hθ0_pos hθ0_pi 1
  have him_uIcc : ∀ {φ : ℝ}, φ ∈ Set.uIcc 0 α → |φ| ≤ Real.pi / 2 ∧ |φ - w.im| < Real.pi / 2 := by
    intro φ hφ
    rcases le_or_gt 0 α with hα0 | hα0
    · rw [Set.uIcc_of_le hα0] at hφ
      exact ⟨abs_le.mpr ⟨by linarith [hφ.1], by linarith [hφ.2, (abs_le.mp hα).2]⟩,
        abs_lt.mpr ⟨by linarith [hφ.1, hφ.2, abs_lt.mp hw_im, abs_lt.mp hwα],
          by linarith [hφ.1, hφ.2, abs_lt.mp hw_im, abs_lt.mp hwα]⟩⟩
    · rw [Set.uIcc_of_ge hα0.le] at hφ
      exact ⟨abs_le.mpr ⟨by linarith [hφ.1, (abs_le.mp hα).1], by linarith [hφ.2]⟩,
        abs_lt.mpr ⟨by linarith [hφ.1, hφ.2, abs_lt.mp hw_im, abs_lt.mp hwα],
          by linarith [hφ.1, hφ.2, abs_lt.mp hw_im, abs_lt.mp hwα]⟩⟩
  have hker_bd : ∀ {u : ℂ}, u.im ∈ Set.uIcc 0 α →
      ‖kappaTheta q (Complex.exp (u - w))‖ ≤
        min (C_m1 * Real.exp (u.re - w.re)) (C_p1 * Real.exp (-(u.re - w.re))) := fun {u} hu ↦ by
    have him : |(u - w).im| < Real.pi / 2 := by
      rw [Complex.sub_im]; exact (him_uIcc hu).2
    have hmem : Complex.exp (u - w) ∈ Complex.openSector (Real.pi / 2) :=
      exp_mem_openSector_of_im_lt_hch him
    have h1 := hκ_m1 (Complex.exp (u - w)) hmem
    have h2 := hκ_p1 (Complex.exp (u - w)) hmem
    have hnorm_e : ‖Complex.exp (u - w)‖ = Real.exp (u.re - w.re) := by
      rw [Complex.norm_exp, Complex.sub_re]
    have hden_ge : (1 : ℝ) ≤ (1 + Real.exp (u.re - w.re)) ^ 2 := by
      have := Real.exp_pos (u.re - w.re); nlinarith
    have h1' : ‖kappaTheta q (Complex.exp (u - w))‖ ≤ C_m1 * Real.exp (u.re - w.re) := by
      rw [zpow_neg_one, norm_mul, norm_inv, hnorm_e, inv_mul_le_iff₀ (Real.exp_pos _),
        mul_comm (Real.exp _)] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (div_le_self hCm1 hden_ge) (Real.exp_pos _).le)
    have h2' : ‖kappaTheta q (Complex.exp (u - w))‖ ≤ C_p1 * Real.exp (-(u.re - w.re)) := by
      rw [zpow_one, norm_mul, hnorm_e] at h2
      have hdiv : ‖kappaTheta q (Complex.exp (u - w))‖ ≤
          (C_p1 / (1 + Real.exp (u.re - w.re)) ^ 2) * Real.exp (-(u.re - w.re)) := by
        rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]; exact h2
      exact hdiv.trans (mul_le_mul_of_nonneg_right (div_le_self hCp1 hden_ge) (Real.exp_pos _).le)
    exact le_min h1' h2'
  let F : ℂ → ℂ := fun u ↦ twoPhi1Merom a b (q : ℂ) ((q : ℂ) * Complex.exp u) *
    kappaTheta q (Complex.exp (u - w))
  have hF_rect : ∀ (ρ R : ℝ), 0 < ρ → ρ ≤ R →
      (∫ x in Real.log ρ..Real.log R, F (x : ℂ)) -
        (∫ x in Real.log ρ..Real.log R, F ((x : ℂ) + (α : ℂ) * Complex.I)) +
        Complex.I * (∫ φ in (0 : ℝ)..α, F ((Real.log R : ℂ) + (φ : ℂ) * Complex.I)) -
        Complex.I * (∫ φ in (0 : ℝ)..α, F ((Real.log ρ : ℂ) + (φ : ℂ) * Complex.I)) = 0 := by
    intro ρ R _ _
    let z₁ : ℂ := Real.log ρ
    let z₂ : ℂ := (Real.log R : ℂ) + (α : ℂ) * Complex.I
    have hz₁_im : z₁.im = 0 := by simp [z₁]
    have hz₂_im : z₂.im = α := by simp [z₂]
    have hcont : ContinuousOn F (Set.uIcc z₁.re z₂.re ×ℂ Set.uIcc z₁.im z₂.im) := by
      have hphi_cont : ContinuousOn (fun u : ℂ ↦ twoPhi1Merom a b (q : ℂ) ((q : ℂ) * Complex.exp u))
          (Set.uIcc z₁.re z₂.re ×ℂ Set.uIcc z₁.im z₂.im) := by
        refine (twoPhi1Merom_continuousOn_re_nonneg hq0 hq1 a hb).comp
          (continuous_const.mul Complex.continuous_exp).continuousOn fun u hu ↦ ?_
        have him_abs := (him_uIcc (by simpa [hz₁_im, hz₂_im] using hu.2)).1
        change 0 ≤ ((q : ℂ) * Complex.exp u).re
        rw [Complex.re_ofReal_mul, Complex.exp_re]
        exact mul_nonneg hq0.le (mul_nonneg (Real.exp_pos _).le
          (Real.cos_nonneg_of_mem_Icc (abs_le.mp him_abs)))
      have hκ_cont : ContinuousOn (fun u : ℂ ↦ kappaTheta q (Complex.exp (u - w)))
          (Set.uIcc z₁.re z₂.re ×ℂ Set.uIcc z₁.im z₂.im) := by
        refine (differentiableOn_kappaTheta_slitPlane hq0 hq1).continuousOn.comp
          (Complex.continuous_exp.comp (continuous_id.sub continuous_const)).continuousOn
          fun u hu ↦ ?_
        have him : |(u - w).im| < Real.pi := by
          rw [Complex.sub_im]
          exact (him_uIcc (by simpa [hz₁_im, hz₂_im] using hu.2)).2.trans
            (by linarith [Real.pi_pos])
        exact Complex.openSector_subset_slitPlane le_rfl (exp_mem_openSector_of_im_lt_hch him)
      exact hphi_cont.mul hκ_cont
    have hdiff : ∀ u ∈ (Set.Ioo (min z₁.re z₂.re) (max z₁.re z₂.re) ×ℂ
          Set.Ioo (min z₁.im z₂.im) (max z₁.im z₂.im)) \ ∅,
        DifferentiableAt ℂ F u := fun u hu ↦ by
      have him_oo : u.im ∈ Set.Ioo (min 0 α) (max 0 α) := by simpa [hz₁_im, hz₂_im] using hu.1.2
      have him_mem : u.im ∈ Set.uIcc 0 α := Set.Ioo_subset_Icc_self him_oo
      have him_lt : |u.im| < Real.pi / 2 := by
        rcases le_or_gt 0 α with hα0 | hα0
        · rw [min_eq_left hα0, max_eq_right hα0] at him_oo
          exact abs_lt.mpr ⟨by linarith [him_oo.1, Real.pi_pos],
            by linarith [him_oo.2, (abs_le.mp hα).2]⟩
        · rw [min_eq_right hα0.le, max_eq_left hα0.le] at him_oo
          exact abs_lt.mpr ⟨by linarith [him_oo.1, (abs_le.mp hα).1],
            by linarith [him_oo.2, Real.pi_pos]⟩
      have hre_pos : 0 < ((q : ℂ) * Complex.exp u).re := by
        rw [Complex.re_ofReal_mul, Complex.exp_re]
        exact mul_pos hq0 (mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo (abs_lt.mp him_lt)))
      have hd1 : DifferentiableAt ℂ
          (fun ζ : ℂ ↦ twoPhi1Merom a b (q : ℂ) ((q : ℂ) * Complex.exp ζ)) u :=
        ((twoPhi1Merom_differentiableOn_re_pos hq0 hq1 a hb).differentiableAt
          ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hre_pos)).comp u
          ((differentiableAt_const _).mul differentiableAt_id.cexp)
      have him_w : |(u - w).im| < Real.pi := by
        rw [Complex.sub_im]
        exact (him_uIcc him_mem).2.trans (by linarith [Real.pi_pos])
      have hexp_slit : Complex.exp (u - w) ∈ Complex.slitPlane :=
        Complex.openSector_subset_slitPlane le_rfl (exp_mem_openSector_of_im_lt_hch him_w)
      have hd2 : DifferentiableAt ℂ (fun ζ : ℂ ↦ kappaTheta q (Complex.exp (ζ - w))) u :=
        ((differentiableOn_kappaTheta_slitPlane hq0 hq1).differentiableAt
          (Complex.isOpen_slitPlane.mem_nhds hexp_slit)).comp u
          ((differentiableAt_id.sub_const w).cexp)
      exact hd1.mul hd2
    have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable F
      z₁ z₂ ∅ Set.countable_empty hcont hdiff
    simpa [z₁, z₂, Complex.ofReal_re, Complex.ofReal_im, Complex.add_re, Complex.add_im,
      Complex.mul_re, Complex.mul_im, smul_eq_mul] using hrect
  have hF_bd_ray : ∀ {φ : ℝ}, φ ∈ Set.uIcc 0 α → ∀ {t : ℝ}, 0 < t →
      ‖F ((Real.log t : ℂ) + (φ : ℂ) * Complex.I)‖ ≤
        min (C₀ * C_m1 * Real.exp (-w.re) * t) (C₀ * C_p1 * Real.exp w.re * t⁻¹) := by
    intro φ hφ t ht
    have him_abs := (him_uIcc hφ).1
    have him_eq : ((Real.log t : ℂ) + (φ : ℂ) * Complex.I).im = φ := by simp
    have hre : ((q : ℂ) * Complex.exp ((Real.log t : ℂ) + (φ : ℂ) * Complex.I)).re ≥ 0 := by
      rw [Complex.re_ofReal_mul, Complex.exp_re, him_eq]
      exact mul_nonneg hq0.le (mul_nonneg (Real.exp_pos _).le
        (Real.cos_nonneg_of_mem_Icc (abs_le.mp him_abs)))
    have h1 := hC₀_bd hre
    have h2 := hker_bd (u := (Real.log t : ℂ) + (φ : ℂ) * Complex.I) (by simpa using hφ)
    have hure : ((Real.log t : ℂ) + (φ : ℂ) * Complex.I).re = Real.log t := by simp
    rw [hure] at h2
    have hm : Real.exp (Real.log t - w.re) = Real.exp (-w.re) * t := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log ht, mul_comm]
    have hp : Real.exp (-(Real.log t - w.re)) = Real.exp w.re * t⁻¹ := by
      rw [neg_sub, sub_eq_add_neg, Real.exp_add, Real.exp_neg, Real.exp_log ht]
    rw [hm, hp] at h2
    dsimp [F]; rw [norm_mul]
    exact le_min
      ((mul_le_mul h1 (h2.trans (min_le_left _ _)) (norm_nonneg _) hC₀.le).trans_eq (by ring))
      ((mul_le_mul h1 (h2.trans (min_le_right _ _)) (norm_nonneg _) hC₀.le).trans_eq (by ring))
  have hvert_lim : Tendsto (fun R : ℝ ↦
      Complex.I * ∫ φ in (0 : ℝ)..α, F ((Real.log (1 / R) : ℂ) + (φ : ℂ) * Complex.I))
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hlim : Tendsto (fun R : ℝ ↦ |α| * (C₀ * C_m1 * Real.exp (-w.re) * (1 / R)))
        atTop (𝓝 0) := by
      simpa only [one_div, mul_zero] using
        (tendsto_const_nhds (x := |α|)).mul
          ((tendsto_const_nhds (x := C₀ * C_m1 * Real.exp (-w.re))).mul tendsto_inv_atTop_zero)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    rw [norm_mul, Complex.norm_I, one_mul]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := C₀ * C_m1 * Real.exp (-w.re) * (1 / R)) fun φ hφ ↦ ?_).trans ?_
    · exact (hF_bd_ray (Set.uIoc_subset_uIcc hφ) (one_div_pos.mpr hR)).trans (min_le_left _ _)
    · rw [sub_zero, mul_comm]
  have hright_lim : Tendsto (fun R : ℝ ↦
      Complex.I * ∫ φ in (0 : ℝ)..α, F ((Real.log R : ℂ) + (φ : ℂ) * Complex.I))
      atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hlim : Tendsto (fun R : ℝ ↦ |α| * (C₀ * C_p1 * Real.exp w.re * R⁻¹)) atTop (𝓝 0) := by
      simpa only [mul_zero] using
        (tendsto_const_nhds (x := |α|)).mul
          ((tendsto_const_nhds (x := C₀ * C_p1 * Real.exp w.re)).mul tendsto_inv_atTop_zero)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [eventually_gt_atTop 0] with R hR
    rw [norm_mul, Complex.norm_I, one_mul]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const
      (C := C₀ * C_p1 * Real.exp w.re * R⁻¹) fun φ hφ ↦ ?_).trans ?_
    · exact (hF_bd_ray (Set.uIoc_subset_uIcc hφ) hR).trans (min_le_right _ _)
    · rw [sub_zero, mul_comm]
  have h_ray_eq : ∀ (φ : ℝ) (hφ : φ ∈ Set.uIcc 0 α) (ρ R : ℝ) (hρ : 0 < ρ) (hρR : ρ ≤ R),
      (∫ x in Real.log ρ..Real.log R, F ((x : ℂ) + (φ : ℂ) * Complex.I)) =
        ∫ t in ρ..R,
          twoPhi1Merom a b (q : ℂ) ((q : ℂ) * (t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) *
            kappaTheta q ((t : ℂ) / Complex.exp (w - (φ : ℂ) * Complex.I)) / (t : ℂ) := by
    intro φ hφ ρ R hρ hρR
    let h_φ : ℝ → ℂ := fun t ↦
      twoPhi1Merom a b (q : ℂ) ((q : ℂ) * (t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) *
        kappaTheta q ((t : ℂ) / Complex.exp (w - (φ : ℂ) * Complex.I))
    have hh_cont : ContinuousOn h_φ (Set.Icc ρ R) := by
      have him_abs := (him_uIcc hφ).1
      have hre_φ : 0 ≤ (Complex.exp ((φ : ℂ) * Complex.I)).re := by
        rw [Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re, Complex.mul_re,
          Complex.sin_ofReal_re, Complex.I_re, Complex.sin_ofReal_im, Complex.I_im]
        linarith [Real.cos_nonneg_of_mem_Icc (abs_le.mp him_abs)]
      have hc1 : ContinuousOn (fun t : ℝ ↦
          twoPhi1Merom a b (q : ℂ) ((q : ℂ) * (t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))
          (Set.Icc ρ R) :=
        (twoPhi1Merom_continuousOn_re_nonneg hq0 hq1 a hb).comp
          ((continuous_const.mul Complex.continuous_ofReal).mul continuous_const).continuousOn
          fun t ht ↦ by
            have ht0 : 0 ≤ t := (hρ.trans_le ht.1).le
            change 0 ≤ ((q : ℂ) * (t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)).re
            rw [show (q : ℂ) * (t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) =
              ((q * t : ℝ) : ℂ) * Complex.exp ((φ : ℂ) * Complex.I) by push_cast; ring,
              Complex.re_ofReal_mul]
            exact mul_nonneg (mul_nonneg hq0.le ht0) hre_φ
      have him_w : |(-(w - (φ : ℂ) * Complex.I)).im| < Real.pi := by
        rw [Complex.neg_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
          mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, neg_sub]
        exact (him_uIcc hφ).2.trans (by linarith [Real.pi_pos])
      have hsec_w : Complex.exp (-(w - (φ : ℂ) * Complex.I)) ∈ Complex.slitPlane :=
        Complex.openSector_subset_slitPlane le_rfl (exp_mem_openSector_of_im_lt_hch him_w)
      have hc2 : ContinuousOn (fun t : ℝ ↦
          kappaTheta q ((t : ℂ) / Complex.exp (w - (φ : ℂ) * Complex.I))) (Set.Icc ρ R) :=
        (differentiableOn_kappaTheta_slitPlane hq0 hq1).continuousOn.comp
          (Complex.continuous_ofReal.div_const (Complex.exp (w - (φ : ℂ) * Complex.I))).continuousOn
          fun t ht ↦ by
            rw [div_eq_mul_inv, ← Complex.exp_neg]
            exact slitPlane_mul_ofReal_pos_hch (lt_of_lt_of_le hρ ht.1) hsec_w
      exact hc1.mul hc2
    rw [← intervalIntegral_exp_eq_div_hch hρ hρR h_φ hh_cont]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    dsimp [F, h_φ]
    rw [Complex.exp_add, Complex.ofReal_exp, mul_assoc (q : ℂ)]
    congr 2; rw [div_eq_mul_inv, ← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring
  have hIoi_int : ∀ (φ : ℝ), φ ∈ Set.uIcc 0 α →
      IntegrableOn (fun t : ℝ ↦
        twoPhi1Merom a b (q : ℂ) ((q : ℂ) * (t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) *
          kappaTheta q ((t : ℂ) / Complex.exp (w - (φ : ℂ) * Complex.I)) / (t : ℂ))
        (Set.Ioi 0) := by
    intro φ hφ
    have hbd : ∀ t ∈ Set.Ioi (0 : ℝ),
        ‖twoPhi1Merom a b (q : ℂ) ((q : ℂ) * (t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) *
            kappaTheta q ((t : ℂ) / Complex.exp (w - (φ : ℂ) * Complex.I)) / (t : ℂ)‖ ≤
          min (C₀ * C_m1 * Real.exp (-w.re)) (C₀ * C_p1 * Real.exp w.re * t ^ (-2 : ℝ)) :=
      fun t ht ↦ by
        have ht0 : 0 < t := Set.mem_Ioi.mp ht
        have h1 := hF_bd_ray hφ ht0
        have heq : F ((Real.log t : ℂ) + (φ : ℂ) * Complex.I) =
            twoPhi1Merom a b (q : ℂ) ((q : ℂ) * (t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) *
              kappaTheta q ((t : ℂ) / Complex.exp (w - (φ : ℂ) * Complex.I)) := by
          dsimp [F]
          rw [Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log ht0, mul_assoc (q : ℂ)]
          congr 1
          rw [show (Real.log t : ℂ) + (φ : ℂ) * Complex.I - w =
            (Real.log t : ℂ) + (-(w - (φ : ℂ) * Complex.I)) by ring,
            Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log ht0, div_eq_mul_inv,
            ← Complex.exp_neg]
        rw [heq] at h1
        rw [norm_div, Complex.norm_real, Real.norm_of_nonneg ht0.le, div_le_iff₀ ht0,
          min_mul_of_nonneg _ _ ht0.le]
        refine le_min ?_ ?_
        · exact (h1.trans (min_le_left _ _)).trans_eq (by ring)
        · have ht2 : t⁻¹ = t ^ (-2 : ℝ) * t := by
            rw [Real.rpow_neg ht0.le, Real.rpow_two]; field_simp [ht0.ne']
          exact (h1.trans (min_le_right _ _)).trans_eq (by rw [ht2]; ring)
    have hm : AEStronglyMeasurable (fun t : ℝ ↦
        twoPhi1Merom a b (q : ℂ) ((q : ℂ) * (t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) *
          kappaTheta q ((t : ℂ) / Complex.exp (w - (φ : ℂ) * Complex.I)) / (t : ℂ))
        (volume.restrict (Set.Ioi 0)) := by
      have him_abs := (him_uIcc hφ).1
      have he_re : 0 ≤ ((q : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)).re := by
        rw [Complex.re_ofReal_mul, Complex.exp_mul_I, Complex.add_re, Complex.cos_ofReal_re,
          Complex.mul_re, Complex.sin_ofReal_re, Complex.I_re, Complex.sin_ofReal_im, Complex.I_im]
        exact mul_nonneg hq0.le (by linarith [Real.cos_nonneg_of_mem_Icc (abs_le.mp him_abs)])
      have hm1 : AEStronglyMeasurable (fun t : ℝ ↦
          twoPhi1Merom a b (q : ℂ) ((q : ℂ) * (t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)))
          (volume.restrict (Set.Ioi 0)) :=
        (aestronglyMeasurable_twoPhi1Merom_ray hq0 hq1 a hb he_re).congr
          (ae_of_all _ fun t ↦ by ring_nf)
      have hc2 : ContinuousOn (fun t : ℝ ↦
          kappaTheta q ((t : ℂ) / Complex.exp (w - (φ : ℂ) * Complex.I)) / (t : ℂ))
          (Set.Ioi 0) := fun t ht ↦ by
        have ht0 : 0 < t := Set.mem_Ioi.mp ht
        have him_w : |(-(w - (φ : ℂ) * Complex.I)).im| < Real.pi := by
          rw [Complex.neg_im, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
            mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, neg_sub]
          exact (him_uIcc hφ).2.trans (by linarith [Real.pi_pos])
        have hsec : Complex.exp (-(w - (φ : ℂ) * Complex.I)) ∈ Complex.slitPlane :=
          Complex.openSector_subset_slitPlane le_rfl (exp_mem_openSector_of_im_lt_hch him_w)
        have hmem : (t : ℂ) / Complex.exp (w - (φ : ℂ) * Complex.I) ∈ Complex.slitPlane := by
          rw [div_eq_mul_inv, ← Complex.exp_neg]
          exact slitPlane_mul_ofReal_pos_hch ht0 hsec
        exact ((ContinuousAt.comp (g := kappaTheta q)
          (f := fun s : ℝ ↦ (s : ℂ) / Complex.exp (w - (φ : ℂ) * Complex.I))
          ((differentiableOn_kappaTheta_slitPlane hq0 hq1).continuousOn.continuousAt
            (Complex.isOpen_slitPlane.mem_nhds hmem))
          (Complex.continuous_ofReal.continuousAt.div_const
            (Complex.exp (w - (φ : ℂ) * Complex.I)))).div
          Complex.continuous_ofReal.continuousAt
          (Complex.ofReal_ne_zero.mpr ht0.ne')).continuousWithinAt
      exact (hm1.mul (hc2.aestronglyMeasurable measurableSet_Ioi)).congr
        (ae_of_all _ fun t ↦ by simp only [Pi.mul_apply]; ring)
    let g_b : ℝ → ℝ := fun t ↦ if t ≤ 1 then C₀ * C_m1 * Real.exp (-w.re)
      else (C₀ * C_p1 * Real.exp w.re) * t ^ (-2 : ℝ)
    have hg_int : IntegrableOn g_b (Set.Ioi 0) := by
      rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
      exact IntegrableOn.union
        ((integrableOn_const (C := C₀ * C_m1 * Real.exp (-w.re))
          (hs := measure_Ioc_lt_top.ne)).congr_fun
          (fun t ht ↦ by simp [g_b, ht.2]) measurableSet_Ioc)
        (IntegrableOn.congr_fun
          ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul
            (C₀ * C_p1 * Real.exp w.re))
          (fun t ht ↦ by simp [g_b, not_le.mpr (Set.mem_Ioi.mp ht)]) measurableSet_Ioi)
    exact hg_int.mono' hm (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ by
      by_cases hle : t ≤ 1
      · simpa [g_b, hle] using (hbd t ht).trans (min_le_left _ _)
      · simpa [g_b, hle] using (hbd t ht).trans (min_le_right _ _))
  have htend_Ioi : ∀ (φ : ℝ) (hφ : φ ∈ Set.uIcc 0 α),
      Tendsto (fun R : ℝ ↦ ∫ t in (1 / R)..R,
        twoPhi1Merom a b (q : ℂ) ((q : ℂ) * (t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) *
          kappaTheta q ((t : ℂ) / Complex.exp (w - (φ : ℂ) * Complex.I)) / (t : ℂ))
        atTop (𝓝 (∫ t in Set.Ioi (0 : ℝ),
          twoPhi1Merom a b (q : ℂ) ((q : ℂ) * (t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) *
            kappaTheta q ((t : ℂ) / Complex.exp (w - (φ : ℂ) * Complex.I)) / (t : ℂ))) := by
    intro φ hφ
    let fn : ℝ → ℂ := fun t ↦
      twoPhi1Merom a b (q : ℂ) ((q : ℂ) * (t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) *
        kappaTheta q ((t : ℂ) / Complex.exp (w - (φ : ℂ) * Complex.I)) / (t : ℂ)
    have hfn_int := hIoi_int φ hφ
    have hdc : Tendsto (fun R : ℝ ↦ ∫ t in Set.Ioi (0 : ℝ), (Set.Ioc (1 / R) R).indicator fn t)
        atTop (𝓝 (∫ t in Set.Ioi (0 : ℝ), fn t)) := by
      refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence (fun t ↦ ‖fn t‖)
        (Eventually.of_forall fun R ↦ hfn_int.1.indicator measurableSet_Ioc)
        (Eventually.of_forall fun R ↦ ae_of_all _ fun t ↦ norm_indicator_le_norm_self fn t)
        hfn_int.norm ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      have hev : ∀ᶠ R : ℝ in atTop, (Set.Ioc (1 / R) R).indicator fn t = fn t := by
        filter_upwards [eventually_gt_atTop (max t (1 / t))] with R hR
        have htR : t ≤ R := (le_trans (le_max_left _ _) hR.le)
        have h1R : 1 / R < t := by
          have : 1 / t < R := lt_of_le_of_lt (le_max_right _ _) hR
          exact (div_lt_iff₀ (lt_trans (by positivity) this)).mpr
            (by rw [mul_comm]; exact (div_lt_iff₀ ht).mp this)
        exact Set.indicator_of_mem (show t ∈ Set.Ioc (1 / R) R from ⟨h1R, htR⟩) fn
      exact tendsto_const_nhds.congr' (EventuallyEq.symm hev)
    refine hdc.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR1
    have hle : 1 / R ≤ R := by
      have : 1 / R ≤ 1 := div_le_self zero_le_one hR1
      linarith
    rw [intervalIntegral.integral_of_le hle]
    conv_lhs =>
      rw [MeasureTheory.setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr (fun t (ht : t ∈ Set.Ioc (1 / R) R) ↦
          lt_of_le_of_lt (one_div_nonneg.mpr (by linarith)) ht.1)]
  have hbot' := htend_Ioi 0 Set.left_mem_uIcc
  have htop' := htend_Ioi α Set.right_mem_uIcc
  have hdiff_zero :
      (∫ t in Set.Ioi (0 : ℝ),
          twoPhi1Merom a b (q : ℂ) ((q : ℂ) * (t : ℂ)) * kappaTheta q ((t : ℂ) / Complex.exp w) /
            (t : ℂ)) -
        (∫ t in Set.Ioi (0 : ℝ),
          twoPhi1Merom a b (q : ℂ) ((q : ℂ) * (t : ℂ) * Complex.exp ((α : ℂ) * Complex.I)) *
            kappaTheta q ((t : ℂ) / Complex.exp (w - (α : ℂ) * Complex.I)) / (t : ℂ)) = 0 := by
    have hbot'' : Tendsto (fun R : ℝ ↦ ∫ t in (1 / R)..R,
        twoPhi1Merom a b (q : ℂ) ((q : ℂ) * (t : ℂ)) * kappaTheta q ((t : ℂ) / Complex.exp w) /
          (t : ℂ)) atTop (𝓝 (∫ t in Set.Ioi (0 : ℝ),
          twoPhi1Merom a b (q : ℂ) ((q : ℂ) * (t : ℂ)) * kappaTheta q ((t : ℂ) / Complex.exp w) /
            (t : ℂ))) := by simpa using hbot'
    have hall''' := (hbot''.sub htop').add (hright_lim.sub hvert_lim)
    rw [sub_self, add_zero] at hall'''
    refine tendsto_nhds_unique hall''' (tendsto_const_nhds.congr' ?_)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with R hR1
    have hR0 : 0 < R := by linarith
    have hle : 1 / R ≤ R := by have := div_le_self zero_le_one hR1; linarith
    have h1 := h_ray_eq 0 Set.left_mem_uIcc (1 / R) R (one_div_pos.mpr hR0) hle
    have h2 := h_ray_eq α Set.right_mem_uIcc (1 / R) R (one_div_pos.mpr hR0) hle
    simp only [Complex.ofReal_zero, zero_mul, add_zero, Complex.exp_zero, mul_one, sub_zero] at h1
    have h3 := hF_rect (1 / R) R (one_div_pos.mpr hR0) hle
    rw [h1, h2] at h3
    exact h3.symm.trans (add_sub_assoc _ _ _)
  have heq_int := sub_eq_zero.mp hdiff_zero
  have hql_eq : ∀ (B : ℂ → ℂ) (z : ℂ), qLaplaceTheta q B z =
      ∫ t in Set.Ioi (0 : ℝ), B (t : ℂ) * kappaTheta q ((t : ℂ) / z) / (t : ℂ) := fun B z ↦ by
    rw [qLaplaceTheta_def, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
    rw [kappaTheta_def]; ring
  rw [yRotTheta2Phi0, uKumMeromTheta_eq_qLaplaceTheta_twoPhi1 hq0 hq1 ha.le hb, hql_eq,
    ← qLaplaceTheta_comp_q_mul_hch hq0 (fun t : ℂ ↦ twoPhi1Merom a b (q : ℂ) t) (Complex.exp w),
    hql_eq, heq_int]


/-- Auxiliary lemma `yELog2Phi0_uniform_bound` for the Cauchy–Heine proof. -/
lemma yELog2Phi0_uniform_bound {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) {a b : ℂ}
    (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) :
    ∃ C_bd ≥ (0 : ℝ), ∀ r : ℝ, 0 < r → ∀ θ : ℝ, |θ| ≤ Real.pi →
      ‖yELog2Phi0 q a b ((Real.log r : ℂ) + (θ : ℂ) * Complex.I)‖ ≤ C_bd := by
  obtain ⟨C₀, hC₀, hC₀_bd⟩ := norm_twoPhi1Merom_le_const_of_re_nonneg hq0 hq1 ha hb
  let L : ℝ := -Real.log q
  have hL : 0 < L := neg_pos.mpr (Real.log_neg hq0 hq1)
  let C_im : ℝ := Real.exp (Real.pi ^ 2 / (2 * L))
  let g_dom : ℝ → ℝ := fun u ↦ C_im * Real.exp (9 * L) * (if u ≤ 1 then 1 else u ^ (-2 : ℝ))
  have hg_int : IntegrableOn g_dom (Set.Ioi 0) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact IntegrableOn.union
      ((integrableOn_const (C := C_im * Real.exp (9 * L)) (hs := measure_Ioc_lt_top.ne)).congr_fun
        (fun u hu ↦ by simp [g_dom, hu.2]) measurableSet_Ioc)
      (IntegrableOn.congr_fun
        ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul
          (C_im * Real.exp (9 * L)))
        (fun u hu ↦ by simp [g_dom, not_le.mpr (Set.mem_Ioi.mp hu)]) measurableSet_Ioi)
  have hdom_ker : ∀ {u : ℝ}, 0 < u → ∀ {θ : ℝ}, |θ| ≤ Real.pi →
      ‖qExpKernelLog q ((Real.log u : ℂ) - (θ : ℂ) * Complex.I)‖ / u ≤ g_dom u := by
    intro u hu θ hθ
    have hnorm : ‖qExpKernelLog q ((Real.log u : ℂ) - (θ : ℂ) * Complex.I)‖ / u ≤
        C_im * Real.exp (-((Real.log u - Real.log q / 2) ^ 2 / (2 * L))) / u := by
      rw [qExpKernelLog_norm_eq hq0 hq1 hu ((θ : ℂ) * Complex.I)]
      simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im,
        Complex.I_re, mul_zero, add_zero, Complex.mul_re, sub_zero, sub_self]
      have him : Real.exp (θ ^ 2 / (-2 * Real.log q)) ≤ C_im := by
        refine Real.exp_le_exp.mpr ?_
        rw [show θ ^ 2 / (-2 * Real.log q) = θ ^ 2 / (2 * L) by dsimp [L]; ring]
        exact div_le_div_of_nonneg_right
          (sq_le_sq' (by linarith [abs_le.mp hθ]) (abs_le.mp hθ).2) (by positivity)
      have hre : Real.exp ((Real.log u - Real.log q / 2) ^ 2 / (2 * Real.log q)) =
          Real.exp (-((Real.log u - Real.log q / 2) ^ 2 / (2 * L))) := by
        congr 1; dsimp [L]; ring
      rw [hre]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right him (Real.exp_pos _).le) hu.le
    refine hnorm.trans ?_
    set v : ℝ := Real.log u - Real.log q / 2
    have hv_sq : 2 * |v| - 2 * L ≤ v ^ 2 / (2 * L) := by
      have : v ^ 2 / (2 * L) = 2 * |v| - 2 * L + (|v| - 2 * L) ^ 2 / (2 * L) := by
        rw [← sq_abs v]; field_simp [hL.ne']; ring
      have hq2 : 0 ≤ (|v| - 2 * L) ^ 2 / (2 * L) := div_nonneg (sq_nonneg _) (by positivity)
      linarith
    have hlog_v : |Real.log u| ≤ |v| + L / 2 := by
      have h1 : Real.log u = v + Real.log q / 2 := by dsimp [v]; ring
      rw [h1]; refine (abs_add_le _ _).trans ?_
      rw [abs_div, abs_two, show |Real.log q| = L by exact abs_of_neg (Real.log_neg hq0 hq1)]
    have hexp_le : Real.exp (-(v ^ 2 / (2 * L))) / u ≤
        Real.exp (9 * L) * (if u ≤ 1 then 1 else u ^ (-2 : ℝ)) := by
      have h1 : -(v ^ 2 / (2 * L)) ≤ 9 * L - 2 * |Real.log u| := by linarith
      calc Real.exp (-(v ^ 2 / (2 * L))) / u
          ≤ Real.exp (9 * L - 2 * |Real.log u|) / u :=
            div_le_div_of_nonneg_right (Real.exp_le_exp.mpr h1) hu.le
        _ = Real.exp (9 * L) * (Real.exp (-2 * |Real.log u|) / u) := by
            rw [sub_eq_add_neg, Real.exp_add]; ring
        _ ≤ Real.exp (9 * L) * (if u ≤ 1 then 1 else u ^ (-2 : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
            by_cases hle : u ≤ 1
            · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h),
                abs_of_nonpos (Real.log_nonpos hu.le hle), div_le_one hu]
              calc Real.exp (-2 * -Real.log u) = Real.exp (Real.log u * 2) := by ring_nf
                _ = u ^ (2 : ℝ) := (Real.rpow_def_of_pos hu _).symm
                _ ≤ u ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hu hle (by norm_num)
                _ = u := Real.rpow_one u
            · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hle)]
              push Not at hle
              have hlog_nn : 0 ≤ Real.log u := (Real.log_pos hle).le
              rw [abs_of_nonneg hlog_nn, Real.rpow_def_of_pos hu]
              conv_lhs => rhs; rw [← Real.exp_log hu]
              rw [← Real.exp_sub]
              exact Real.exp_le_exp.mpr (by linarith)
    calc C_im * Real.exp (-(v ^ 2 / (2 * L))) / u
        = C_im * (Real.exp (-(v ^ 2 / (2 * L))) / u) := by ring
      _ ≤ C_im * (Real.exp (9 * L) * (if u ≤ 1 then 1 else u ^ (-2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hexp_le (Real.exp_pos _).le
      _ = g_dom u := by dsimp [g_dom]; ring
  let I₀ : ℝ := ∫ u in Set.Ioi (0 : ℝ), g_dom u
  have hI₀_nn : 0 ≤ I₀ := integral_nonneg fun u ↦ by
    dsimp [g_dom]; refine mul_nonneg (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le) ?_
    by_cases h : u ≤ 1
    · simp [h]
    · simp only [h, ↓reduceIte]; exact Real.rpow_nonneg (by linarith [not_le.mp h]) _
  have hqnc_pos : 0 < qNormConst q := by
    rw [qNormConst_def]
    exact one_div_pos.mpr (Real.sqrt_pos.mpr
      (by have := Real.log_neg hq0 hq1; nlinarith [Real.pi_pos]))
  refine ⟨qNormConst q * C₀ * I₀, by positivity, fun r hr θ hθ ↦ ?_⟩
  have hqnorm_eq :
      yELog2Phi0 q a b ((Real.log r : ℂ) + (θ : ℂ) * Complex.I) =
        (qNormConst q : ℂ) * ∫ u in Set.Ioi (0 : ℝ),
          twoPhi1Merom a b (q : ℂ) ((q : ℂ) * ((r * u : ℝ) : ℂ)) *
            qExpKernelLog q ((Real.log u : ℂ) - (θ : ℂ) * Complex.I) / (u : ℂ) := by
    rw [yELog2Phi0_def, qLaplaceELog_def]
    congr 1
    calc (∫ t in Set.Ioi (0 : ℝ), twoPhi1Merom a b (q : ℂ) ((q : ℂ) * (t : ℂ)) *
            qExpKernelLog q ((Real.log t : ℂ) - ((Real.log r : ℂ) + (θ : ℂ) * Complex.I)) /
              (t : ℂ))
        = (r : ℂ) * ∫ u in Set.Ioi (0 : ℝ),
            twoPhi1Merom a b (q : ℂ) ((q : ℂ) * ((r * u : ℝ) : ℂ)) *
              qExpKernelLog q ((Real.log (r * u) : ℂ) -
                ((Real.log r : ℂ) + (θ : ℂ) * Complex.I)) / ((r * u : ℝ) : ℂ) :=
          integral_Ioi_comp_mul_hch hr _
      _ = (r : ℂ) * ∫ u in Set.Ioi (0 : ℝ),
            (r : ℂ)⁻¹ * (twoPhi1Merom a b (q : ℂ) ((q : ℂ) * ((r * u : ℝ) : ℂ)) *
              qExpKernelLog q ((Real.log u : ℂ) - (θ : ℂ) * Complex.I) / (u : ℂ)) := by
          congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
          have hu_pos : 0 < u := Set.mem_Ioi.mp hu
          rw [Real.log_mul hr.ne' hu_pos.ne']; push_cast
          have hlog_eq : (Real.log r : ℂ) + (Real.log u : ℂ) -
              ((Real.log r : ℂ) + (θ : ℂ) * Complex.I) =
              (Real.log u : ℂ) - (θ : ℂ) * Complex.I := by ring
          rw [hlog_eq]; field_simp [Complex.ofReal_ne_zero.mpr hr.ne',
            Complex.ofReal_ne_zero.mpr hu_pos.ne']
      _ = (r : ℂ) * ((r : ℂ)⁻¹ * ∫ u in Set.Ioi (0 : ℝ),
            twoPhi1Merom a b (q : ℂ) ((q : ℂ) * ((r * u : ℝ) : ℂ)) *
              qExpKernelLog q ((Real.log u : ℂ) - (θ : ℂ) * Complex.I) / (u : ℂ)) := by
          rw [integral_const_mul]
      _ = _ := by
          rw [← mul_assoc, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hr.ne'), one_mul]
  have hint_bd : ∀ u ∈ Set.Ioi (0 : ℝ),
      ‖twoPhi1Merom a b (q : ℂ) ((q : ℂ) * ((r * u : ℝ) : ℂ)) *
          qExpKernelLog q ((Real.log u : ℂ) - (θ : ℂ) * Complex.I) / (u : ℂ)‖ ≤
        C₀ * g_dom u := fun u hu ↦ by
    have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu_pos.le, mul_div_assoc]
    have hphi := hC₀_bd (t := (q : ℂ) * ((r * u : ℝ) : ℂ)) (by
      rw [← Complex.ofReal_mul, Complex.ofReal_re]
      exact mul_nonneg hq0.le (mul_nonneg hr.le hu_pos.le))
    exact mul_le_mul hphi (hdom_ker hu_pos hθ) (by positivity) hC₀.le
  rw [hqnorm_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg hqnc_pos.le]
  have hint_norm : ‖∫ u in Set.Ioi (0 : ℝ),
      twoPhi1Merom a b (q : ℂ) ((q : ℂ) * ((r * u : ℝ) : ℂ)) *
        qExpKernelLog q ((Real.log u : ℂ) - (θ : ℂ) * Complex.I) / (u : ℂ)‖ ≤ C₀ * I₀ := by
    calc ‖∫ u in Set.Ioi (0 : ℝ),
            twoPhi1Merom a b (q : ℂ) ((q : ℂ) * ((r * u : ℝ) : ℂ)) *
              qExpKernelLog q ((Real.log u : ℂ) - (θ : ℂ) * Complex.I) / (u : ℂ)‖
        ≤ ∫ u in Set.Ioi (0 : ℝ), C₀ * g_dom u :=
          norm_integral_le_of_norm_le (hg_int.const_mul C₀)
            (ae_restrict_of_forall_mem measurableSet_Ioi hint_bd)
      _ = C₀ * I₀ := integral_const_mul C₀ _
  calc qNormConst q * ‖∫ u in Set.Ioi (0 : ℝ), _‖
      ≤ qNormConst q * (C₀ * I₀) := mul_le_mul_of_nonneg_left hint_norm hqnc_pos.le
    _ = qNormConst q * C₀ * I₀ := by ring

/-- Auxiliary lemma `yRotTheta2Phi0_uniform_bound_and_decay` for the Cauchy–Heine proof. -/
lemma yRotTheta2Phi0_uniform_bound_and_decay {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    {a b : ℂ} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) {α : ℝ} (hα : |α| ≤ Real.pi / 2) :
    (∃ C_bd ≥ (0 : ℝ), ∀ r : ℝ, 0 < r → ∀ θ : ℝ, |θ - α| ≤ Real.pi / 2 →
      ‖yRotTheta2Phi0 q a b α ((Real.log r : ℂ) + (θ : ℂ) * Complex.I)‖ ≤ C_bd) ∧
    (∀ δ > (0 : ℝ), ∃ R₁ ≥ (1 : ℝ), ∀ R ≥ R₁, ∀ θ : ℝ, |θ - α| ≤ Real.pi / 2 →
      ‖yRotTheta2Phi0 q a b α ((Real.log R : ℂ) + (θ : ℂ) * Complex.I)‖ ≤ δ) := by
  obtain ⟨C₀, hC₀, hC₀_bd⟩ := norm_twoPhi1Merom_le_const_of_re_nonneg hq0 hq1 ha hb
  obtain ⟨C₁, hC₁, ε, hε, hC₁_bd⟩ := norm_twoPhi1Merom_le_rpow_of_re_nonneg hq0 hq1 ha hb
  have hθ34_pos : (0 : ℝ) < 3 * Real.pi / 4 := by positivity
  have hθ34_pi : 3 * Real.pi / 4 < Real.pi := by linarith [Real.pi_pos]
  obtain ⟨C_m1, hCm1, hκ_m1⟩ := kappaTheta_superpoly_bound hq0 hq1 hθ34_pos hθ34_pi (-1)
  obtain ⟨C_p1, hCp1, hκ_p1⟩ := kappaTheta_superpoly_bound hq0 hq1 hθ34_pos hθ34_pi 1
  let e : ℂ := Complex.exp ((α : ℂ) * Complex.I)
  have he_re : 0 ≤ e.re := by
    rw [show e = Complex.cos (α : ℂ) + Complex.sin (α : ℂ) * Complex.I by
      dsimp [e]; exact Complex.exp_mul_I α, Complex.add_re, Complex.mul_re,
      Complex.cos_ofReal_re, Complex.sin_ofReal_re, Complex.sin_ofReal_im, Complex.I_re,
      Complex.I_im]
    ring_nf; exact Real.cos_nonneg_of_mem_Icc (abs_le.mp hα)
  have he_norm : ‖e‖ = 1 := by
    dsimp [e]; rw [show (α : ℂ) * Complex.I = ((0 : ℝ) : ℂ) + (α : ℂ) * Complex.I by simp,
      Complex.norm_exp]; simp
  let g_θ : ℝ → ℝ := fun u ↦ if u ≤ 1 then C_m1 else C_p1 * u ^ (-2 : ℝ)
  have hg_int : IntegrableOn g_θ (Set.Ioi 0) := by
    rw [← Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
    exact IntegrableOn.union
      ((integrableOn_const (C := C_m1) (hs := measure_Ioc_lt_top.ne)).congr_fun
        (fun u hu ↦ by simp [g_θ, hu.2]) measurableSet_Ioc)
      (IntegrableOn.congr_fun
        ((integrableOn_Ioi_rpow_of_lt (by norm_num : (-2 : ℝ) < -1) zero_lt_one).const_mul C_p1)
        (fun u hu ↦ by simp [g_θ, not_le.mpr (Set.mem_Ioi.mp hu)]) measurableSet_Ioi)
  let I_θ : ℝ := ∫ u in Set.Ioi (0 : ℝ), g_θ u
  have hIθ_nn : 0 ≤ I_θ := integral_nonneg fun u ↦ by
    dsimp [g_θ]; by_cases h : u ≤ 1
    · simp [h, hCm1]
    · simp only [h, ↓reduceIte]
      exact mul_nonneg hCp1 (Real.rpow_nonneg (by linarith [not_le.mp h]) _)
  have hker_bd : ∀ {u : ℝ}, 0 < u → ∀ {θ : ℝ}, |θ - α| ≤ Real.pi / 2 →
      ‖kappaTheta q ((u : ℂ) * Complex.exp (-(((θ - α : ℝ) : ℂ) * Complex.I)))‖ / u ≤ C_m1 ∧
      ‖kappaTheta q ((u : ℂ) * Complex.exp (-(((θ - α : ℝ) : ℂ) * Complex.I)))‖ / u ≤ g_θ u := by
    intro u hu θ hθ
    have hexp_eq : (u : ℂ) * Complex.exp (-(((θ - α : ℝ) : ℂ) * Complex.I)) =
        Complex.exp ((Real.log u : ℂ) - ((θ - α : ℝ) : ℂ) * Complex.I) := by
      conv_lhs => lhs; rw [← Real.exp_log hu, Complex.ofReal_exp]
      rw [← Complex.exp_add, ← sub_eq_add_neg]
    have him : |((Real.log u : ℂ) - ((θ - α : ℝ) : ℂ) * Complex.I).im| < 3 * Real.pi / 4 := by
      rw [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg, Complex.mul_im,
        Complex.ofReal_re, Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero,
        add_zero]
      linarith [Real.pi_pos, abs_le.mp hθ]
    have hsec : (u : ℂ) * Complex.exp (-(((θ - α : ℝ) : ℂ) * Complex.I)) ∈
        Complex.openSector (3 * Real.pi / 4) := by
      rw [hexp_eq]; exact exp_mem_openSector_of_im_lt_hch him
    have hnorm_uz : ‖(u : ℂ) * Complex.exp (-(((θ - α : ℝ) : ℂ) * Complex.I))‖ = u := by
      rw [hexp_eq, Complex.norm_exp]; simp [Real.exp_log hu]
    have h1 := hκ_m1 _ hsec
    have h2 := hκ_p1 _ hsec
    have hden_ge : (1 : ℝ) ≤ (1 + u) ^ 2 := by nlinarith
    rw [zpow_neg_one, norm_mul, norm_inv, hnorm_uz, mul_comm] at h1
    have hm1 : ‖kappaTheta q ((u : ℂ) * Complex.exp (-(((θ - α : ℝ) : ℂ) * Complex.I)))‖ / u ≤
        C_m1 := by
      rw [div_eq_mul_inv]
      exact h1.trans (div_le_self hCm1 hden_ge)
    have hp1 : ‖kappaTheta q ((u : ℂ) * Complex.exp (-(((θ - α : ℝ) : ℂ) * Complex.I)))‖ / u ≤
        C_p1 * u ^ (-2 : ℝ) := by
      rw [zpow_one, norm_mul, hnorm_uz] at h2
      have hdiv : u * ‖kappaTheta q ((u : ℂ) * Complex.exp (-(((θ - α : ℝ) : ℂ) * Complex.I)))‖ ≤
          C_p1 := h2.trans (div_le_self hCp1 hden_ge)
      have h_eq : u ^ (-2 : ℝ) = (u ^ 2)⁻¹ := by rw [Real.rpow_neg hu.le, Real.rpow_two]
      rw [div_le_iff₀ hu, h_eq]
      calc ‖kappaTheta q ((u : ℂ) * Complex.exp (-(((θ - α : ℝ) : ℂ) * Complex.I)))‖
          = u⁻¹ * (u * ‖kappaTheta q ((u : ℂ) * Complex.exp (-(((θ - α : ℝ) : ℂ) * Complex.I)))‖) :=
            by field_simp [hu.ne']
        _ ≤ u⁻¹ * C_p1 := mul_le_mul_of_nonneg_left hdiv (inv_pos.mpr hu).le
        _ = C_p1 * (u ^ 2)⁻¹ * u := by field_simp [hu.ne']
    refine ⟨hm1, ?_⟩
    dsimp [g_θ]
    by_cases h1u : u ≤ 1
    · simp only [h1u, ↓reduceIte]; exact hm1
    · simp only [h1u, ↓reduceIte]; exact hp1
  have hrep : ∀ {r : ℝ} (hr : 0 < r) {θ : ℝ},
      yRotTheta2Phi0 q a b α ((Real.log r : ℂ) + (θ : ℂ) * Complex.I) =
        ∫ u in Set.Ioi (0 : ℝ),
          twoPhi1Merom a b (q : ℂ) ((q : ℂ) * ((r * u : ℝ) : ℂ) * e) *
            kappaTheta q ((u : ℂ) * Complex.exp (-(((θ - α : ℝ) : ℂ) * Complex.I))) / (u : ℂ) := by
    intro r hr θ
    rw [yRotTheta2Phi0, qLaplaceTheta_def, ← integral_const_mul]
    have h1 : (∫ t in Set.Ioi (0 : ℝ),
        (-1 / (Real.log q : ℂ)) * (twoPhi1Merom a b (q : ℂ) ((q : ℂ) * (t : ℂ) * e) /
          (qThetaFn (q : ℂ) ((t : ℂ) /
            Complex.exp ((Real.log r : ℂ) + (θ : ℂ) * Complex.I - (α : ℂ) * Complex.I)) *
            (t : ℂ)))) =
        ∫ t in Set.Ioi (0 : ℝ),
          twoPhi1Merom a b (q : ℂ) ((q : ℂ) * (t : ℂ) * e) *
            kappaTheta q ((t : ℂ) /
              Complex.exp ((Real.log r : ℂ) + (θ : ℂ) * Complex.I - (α : ℂ) * Complex.I)) /
            (t : ℂ) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ ?_
      rw [kappaTheta_def]; ring
    rw [h1]
    have hch := integral_Ioi_comp_mul_hch hr (fun t : ℝ ↦
      twoPhi1Merom a b (q : ℂ) ((q : ℂ) * (t : ℂ) * e) *
        kappaTheta q ((t : ℂ) /
          Complex.exp ((Real.log r : ℂ) + (θ : ℂ) * Complex.I - (α : ℂ) * Complex.I)) /
        (t : ℂ))
    rw [hch, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
    have hu_pos : 0 < u := Set.mem_Ioi.mp hu
    have hexp_d : Complex.exp ((Real.log r : ℂ) + (θ : ℂ) * Complex.I - (α : ℂ) * Complex.I) =
        (r : ℂ) * Complex.exp (((θ - α : ℝ) : ℂ) * Complex.I) := by
      rw [show (Real.log r : ℂ) + (θ : ℂ) * Complex.I - (α : ℂ) * Complex.I =
        (Real.log r : ℂ) + ((θ - α : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.exp_add, ← Complex.ofReal_exp, Real.exp_log hr]
    rw [hexp_d]
    have harg : ((r * u : ℝ) : ℂ) / ((r : ℂ) * Complex.exp (((θ - α : ℝ) : ℂ) * Complex.I)) =
        (u : ℂ) * Complex.exp (-(((θ - α : ℝ) : ℂ) * Complex.I)) := by
      rw [Complex.exp_neg, ← div_eq_mul_inv]
      push_cast; field_simp [Complex.ofReal_ne_zero.mpr hr.ne', Complex.exp_ne_zero _]
    rw [harg]; push_cast
    field_simp [Complex.ofReal_ne_zero.mpr hr.ne', Complex.ofReal_ne_zero.mpr hu_pos.ne']
  constructor
  · refine ⟨C₀ * I_θ, by positivity, fun r hr θ hθ ↦ ?_⟩
    rw [hrep hr]
    calc ‖∫ u in Set.Ioi (0 : ℝ), _‖
        ≤ ∫ u in Set.Ioi (0 : ℝ), C₀ * g_θ u := by
          refine norm_integral_le_of_norm_le (hg_int.const_mul C₀)
            (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ ?_)
          have hu_pos : 0 < u := Set.mem_Ioi.mp hu
          rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu_pos.le, mul_div_assoc]
          have hre : 0 ≤ ((q : ℂ) * ((r * u : ℝ) : ℂ) * e).re := by
            rw [show (q : ℂ) * ((r * u : ℝ) : ℂ) * e = ((q * (r * u) : ℝ) : ℂ) * e by
              push_cast; ring, Complex.re_ofReal_mul]
            exact mul_nonneg (mul_nonneg hq0.le (mul_nonneg hr.le hu_pos.le)) he_re
          exact mul_le_mul (hC₀_bd hre) (hker_bd hu_pos hθ).2 (by positivity) hC₀.le
      _ = C₀ * I_θ := integral_const_mul C₀ _
  · intro δ hδ
    have htail_lim : Tendsto (fun R : ℝ ↦
        C₀ * C_m1 * R ^ (-(1 / 2 : ℝ)) + C₁ * (1 + q * R ^ (1 / 2 : ℝ)) ^ (-ε) * I_θ)
        atTop (𝓝 0) := by
      have h1 : Tendsto (fun R : ℝ ↦ R ^ (-(1 / 2 : ℝ))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)
      have h2 : Tendsto (fun R : ℝ ↦ (1 + q * R ^ (1 / 2 : ℝ)) ^ (-ε)) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop hε).comp
          (tendsto_const_nhds.add_atTop (Tendsto.const_mul_atTop hq0 (tendsto_rpow_atTop
            (by positivity))))
      simpa [mul_zero, zero_mul, add_zero] using
        ((h1.const_mul (C₀ * C_m1)).add ((h2.const_mul C₁).mul_const I_θ))
    obtain ⟨R₀, hR₀⟩ := (htail_lim.eventually (Metric.ball_mem_nhds 0 hδ)).exists_forall_of_atTop
    refine ⟨max 1 R₀, le_max_left _ _, fun R hR θ hθ ↦ ?_⟩
    have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
    have hR_pos : 0 < R := by linarith
    have hR_R₀ : R₀ ≤ R := (le_max_right _ _).trans hR
    let a_R : ℝ := R ^ (-(1 / 2 : ℝ))
    have haR_pos : 0 < a_R := Real.rpow_pos_of_pos hR_pos _
    let g_piece : ℝ → ℝ := fun u ↦
      (Set.Ioc 0 a_R).indicator (fun _ ↦ C₀ * C_m1) u +
        (C₁ * (1 + q * R ^ (1 / 2 : ℝ)) ^ (-ε)) * g_θ u
    have hi_ind : IntegrableOn (fun u ↦ (Set.Ioc 0 a_R).indicator (fun _ ↦ C₀ * C_m1) u)
        (Set.Ioi 0) := by
      rw [IntegrableOn, integrable_indicator_iff measurableSet_Ioc]
      exact (integrableOn_const (C := C₀ * C_m1) (hs := measure_Ioc_lt_top.ne)).mono_measure
        Measure.restrict_le_self
    have hg_piece_int : IntegrableOn g_piece (Set.Ioi 0) :=
      hi_ind.add (hg_int.const_mul _)
    rw [hrep hR_pos]
    have hint_bd : ∀ u ∈ Set.Ioi (0 : ℝ),
        ‖twoPhi1Merom a b (q : ℂ) ((q : ℂ) * ((R * u : ℝ) : ℂ) * e) *
            kappaTheta q ((u : ℂ) * Complex.exp (-(((θ - α : ℝ) : ℂ) * Complex.I))) / (u : ℂ)‖ ≤
          g_piece u := fun u hu ↦ by
      have hu_pos : 0 < u := Set.mem_Ioi.mp hu
      have hre : 0 ≤ ((q : ℂ) * ((R * u : ℝ) : ℂ) * e).re := by
        rw [show (q : ℂ) * ((R * u : ℝ) : ℂ) * e = ((q * (R * u) : ℝ) : ℂ) * e by
          push_cast; ring, Complex.re_ofReal_mul]
        exact mul_nonneg (mul_nonneg hq0.le (mul_nonneg hR_pos.le hu_pos.le)) he_re
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu_pos.le, mul_div_assoc]
      have hgθ_nn : 0 ≤ g_θ u := by
        dsimp [g_θ]; by_cases h : u ≤ 1
        · simp [h, hCm1]
        · simp only [h, ↓reduceIte]; exact mul_nonneg hCp1 (by positivity)
      by_cases hle : u ≤ a_R
      · have h1 := mul_le_mul (hC₀_bd hre) (hker_bd hu_pos hθ).1 (by positivity) hC₀.le
        have hmem : u ∈ Set.Ioc 0 a_R := ⟨hu_pos, hle⟩
        have hadd : C₀ * C_m1 ≤ g_piece u := by
          dsimp [g_piece]
          rw [Set.indicator_of_mem hmem]
          have : 0 ≤ C₁ * (1 + q * R ^ (1 / 2 : ℝ)) ^ (-ε) * g_θ u :=
            mul_nonneg (mul_nonneg hC₁.le (Real.rpow_nonneg (by positivity) _)) hgθ_nn
          linarith
        exact h1.trans hadd
      · have hgt : a_R < u := lt_of_not_ge hle
        have hRu_ge : q * R ^ (1 / 2 : ℝ) ≤ ‖(q : ℂ) * ((R * u : ℝ) : ℂ) * e‖ := by
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hq0.le,
            Complex.norm_real, Real.norm_of_nonneg (mul_nonneg hR_pos.le hu_pos.le),
            he_norm, mul_one]
          have hR_eq : R ^ (1 / 2 : ℝ) = R * a_R := by
            dsimp [a_R]
            conv_rhs => lhs; rw [← Real.rpow_one R]
            rw [← Real.rpow_add hR_pos]; congr 1; norm_num
          rw [hR_eq]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgt.le hR_pos.le) hq0.le
        have hphi1 : ‖twoPhi1Merom a b (q : ℂ) ((q : ℂ) * ((R * u : ℝ) : ℂ) * e)‖ ≤
            C₁ * (1 + q * R ^ (1 / 2 : ℝ)) ^ (-ε) := by
          refine (hC₁_bd _ hre).trans (mul_le_mul_of_nonneg_left ?_ hC₁.le)
          exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.mpr hε.le)
        have h1 := mul_le_mul hphi1 (hker_bd hu_pos hθ).2 (by positivity)
          (mul_nonneg hC₁.le (Real.rpow_nonneg (by positivity) _))
        have hadd : C₁ * (1 + q * R ^ (1 / 2 : ℝ)) ^ (-ε) * g_θ u ≤ g_piece u := by
          dsimp [g_piece]
          have hnn : 0 ≤ (Set.Ioc 0 a_R).indicator (fun _ ↦ C₀ * C_m1) u := by
            by_cases hm : u ∈ Set.Ioc 0 a_R
            · rw [Set.indicator_of_mem hm]; positivity
            · rw [Set.indicator_of_notMem hm]
          linarith
        exact h1.trans hadd
    have hint_g : ∫ u in Set.Ioi (0 : ℝ), g_piece u =
        C₀ * C_m1 * a_R + C₁ * (1 + q * R ^ (1 / 2 : ℝ)) ^ (-ε) * I_θ := by
      rw [integral_add hi_ind (hg_int.const_mul _),
        MeasureTheory.setIntegral_indicator measurableSet_Ioc,
        Set.inter_eq_right.mpr Set.Ioc_subset_Ioi_self,
        setIntegral_const, Real.volume_real_Ioc_of_le haR_pos.le, sub_zero, smul_eq_mul,
        mul_comm a_R _, integral_const_mul]
    have hnorm_le := (norm_integral_le_of_norm_le hg_piece_int
      (ae_restrict_of_forall_mem measurableSet_Ioi hint_bd)).trans_eq hint_g
    have hR₀_bd := hR₀ R hR_R₀
    simp only [dist_zero_right] at hR₀_bd
    rw [Real.norm_of_nonneg (by positivity)] at hR₀_bd
    exact hnorm_le.trans hR₀_bd.le


end RotatedThetaAndDecay

end Papers.arxiv_2611_12688
