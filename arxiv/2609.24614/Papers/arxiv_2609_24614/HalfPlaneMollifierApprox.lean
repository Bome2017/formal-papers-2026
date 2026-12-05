module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guangfu Cao, Li He, Shuqing Zhang,
   "Compactness of Toeplitz Operators on the Bergman Space", arXiv:2609.24614 (2026-09-23),
   https://arxiv.org/abs/2609.24614. Original paper copyright (c) 2026 Guangfu Cao, Li He,
   Shuqing Zhang, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_24614.HalfPlaneMollifier

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Normed.Lp.SmoothApprox
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.Jacobian

/-!
# Derivative Bounds, Fourier Band-Limit, and Local $L^1$ Approximation on $\mathbb{H}$

This module formalizes the quantitative derivative bounds, horizontal Fourier band-limit
reproduction, and local $L^1$ approximation for the two-scale regularization on
$\mathbb{H} = \mathbb{R} \times (0, \infty)$ in Guangfu Cao, Li He, and Shuqing Zhang,
*Compactness of Toeplitz Operators on the Bergman Space* (`arXiv:2609.24614`):

1. **Quantitative derivative bounds**: uniform bounds on $G, G_x, G_{xx}$ and weighted bounds on
   $G_t, G_{xt}, G_{tt}$ on $\mathbb{H}$.
2. **Horizontal Fourier band-limit**: Fourier multiplier reproduction for
   $\partial_x^2 G(\cdot, t)$ at frequency threshold $\Lambda = e^\delta \varepsilon^{-1}$.
3. **Local $L^1$ approximation & uniqueness**: convergence $G \to F_\varepsilon$ as
   $\delta \to 0^+$ and $F_\varepsilon \to F$ as $\varepsilon \to 0^+$ in
   $L^1_{\mathrm{loc}}(\mathbb{H})$, implying $F = 0$ almost everywhere whenever $G \equiv 0$
   for all $\varepsilon, \delta > 0$.

## Source correspondence

* `arXiv:2609.24614`:
  - Section 3.2 (`\label{lem:halfplane-unique}`, `\label{eq:single-derivatives}`,
    `\label{eq:single-second-derivatives}`):
    `halfPlaneMollify_derivative_bounds`, `halfPlaneMollify_bandlimit_reproducing`,
    `tendsto_setIntegral_norm_halfPlaneMollify_sub_horizMollify`,
    `tendsto_setIntegral_norm_horizMollify_sub`, `halfPlaneMollify_eq_zero_imp_ae_eq_zero`.

## Formalization notes

None.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ENNReal NNReal Real FourierTransform SchwartzMap

namespace Papers.arxiv_2609_24614

/-! ### 1. Quantitative Derivative Bounds -/

section DerivativeBounds

private def scaleHorizAvg (F : Lp ℂ ∞ upperHalfPlaneMeasure) (ε : ℝ) (k : ℕ)
    (w : ℝ → ℝ) (x t : ℝ) : ℂ :=
  ∫ s : ℝ, (w s : ℂ) * horizSliceDeriv F ε k (Real.exp s * t) (Real.exp s * x)

private lemma scaleHorizAvg_def (F : Lp ℂ ∞ upperHalfPlaneMeasure) (ε : ℝ) (k : ℕ)
    (w : ℝ → ℝ) (x t : ℝ) : scaleHorizAvg F ε k w x t =
    ∫ s : ℝ, (w s : ℂ) * horizSliceDeriv F ε k (Real.exp s * t) (Real.exp s * x) := rfl

private lemma aestronglyMeasurable_scaleHorizAvg (F : Lp ℂ ∞ upperHalfPlaneMeasure) (ε : ℝ)
    (k : ℕ) {w : ℝ → ℝ} (hw : Continuous w) (x t : ℝ) : AEStronglyMeasurable
    (fun s : ℝ ↦ (w s : ℂ) * horizSliceDeriv F ε k (Real.exp s * t) (Real.exp s * x)) volume := by
  have hsm : StronglyMeasurable (fun sy : ℝ × ℝ ↦ (w sy.1 : ℂ) *
      iteratedDeriv k (horizKernelRescaled ε) (Real.exp sy.1 * x - sy.2) *
        (F : ℝ × ℝ → ℂ) (sy.2, Real.exp sy.1 * t)) :=
    (((Complex.continuous_ofReal.comp hw).stronglyMeasurable.comp_measurable measurable_fst).mul
      ((continuous_iteratedDeriv_horizKernel ε k).stronglyMeasurable.comp_measurable
        (((Real.measurable_exp.comp measurable_fst).mul_const x).sub measurable_snd))).mul
      ((Lp.stronglyMeasurable F).comp_measurable
        (measurable_snd.prodMk ((Real.measurable_exp.comp measurable_fst).mul_const t)))
  have heq : (fun s : ℝ ↦ (w s : ℂ) * horizSliceDeriv F ε k (Real.exp s * t) (Real.exp s * x)) =
      fun s : ℝ ↦ ∫ y : ℝ, (w s : ℂ) * iteratedDeriv k (horizKernelRescaled ε)
        (Real.exp s * x - y) * (F : ℝ × ℝ → ℂ) (y, Real.exp s * t) := by
    ext s; simp only [horizSliceDeriv_def, ← integral_const_mul, mul_assoc]
  rw [heq]; exact hsm.integral_prod_right'.aestronglyMeasurable

private lemma ae_slice_exp_mul (F : Lp ℂ ∞ upperHalfPlaneMeasure) {t : ℝ} (ht : 0 < t) :
    ∀ᵐ s : ℝ, ∀ᵐ u : ℝ, ‖(F : ℝ × ℝ → ℂ) (u, Real.exp s * t)‖ ≤ ‖F‖ := by
  let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | ‖F‖ < ‖(F : ℝ × ℝ → ℂ) p‖}
  have hE : MeasurableSet E :=
    measurableSet_lt measurable_const (Lp.stronglyMeasurable F).norm.measurable
  let g : ℝ → ℝ≥0∞ := fun v ↦ ∫⁻ u : ℝ, E.indicator (1 : ℝ × ℝ → ℝ≥0∞) (u, v)
  have hg_meas : Measurable g :=
    (measurable_const.indicator hE).lintegral_prod_left' (μ := volume)
  have hiff : ∀ v : ℝ, (∀ᵐ u : ℝ, ‖(F : ℝ × ℝ → ℂ) (u, v)‖ ≤ ‖F‖) ↔ g v = 0 := fun v ↦ by
    have hmeas_v : MeasurableSet ((fun u : ℝ ↦ (u, v)) ⁻¹' E) :=
      hE.preimage (measurable_id.prodMk measurable_const)
    have hcomp : (fun u : ℝ ↦ E.indicator (1 : ℝ × ℝ → ℝ≥0∞) (u, v)) =
        ((fun u : ℝ ↦ (u, v)) ⁻¹' E).indicator (1 : ℝ → ℝ≥0∞) := by
      ext u; by_cases h : (u, v) ∈ E <;> simp [h]
    simp only [g, hcomp]; rw [lintegral_indicator hmeas_v]; simp [ae_iff, not_le, E]
  have hae0 := ae_norm_le_of_upperHalfPlane F
  rw [ae_restrict_iff' measurableSet_Ioi, ae_iff] at hae0
  let N : Set ℝ := {v : ℝ | g v ≠ 0}
  have hN_null : volume (N ∩ Ioi (0 : ℝ)) = 0 := measure_mono_null
    (fun v hv ↦ by
      simp only [mem_inter_iff, mem_ofPred_eq, not_imp] at hv ⊢
      exact ⟨hv.2, fun h ↦ hv.1 ((hiff v).mp h)⟩)
    hae0
  have hS_meas : MeasurableSet {s : ℝ | Real.exp s * t ∈ N} :=
    (Real.measurable_exp.mul_const t) (hg_meas (measurableSet_singleton 0).compl)
  rw [ae_iff, show {s : ℝ | ¬ ∀ᵐ u : ℝ, ‖(F : ℝ × ℝ → ℂ) (u, Real.exp s * t)‖ ≤ ‖F‖} =
      {s : ℝ | Real.exp s * t ∈ N} by ext s; simp only [mem_ofPred_eq, hiff, N],
    show {s : ℝ | Real.exp s * t ∈ N} =
      ⋃ n : ℕ, ({s : ℝ | Real.exp s * t ∈ N} ∩ Icc (-(n : ℝ)) n) by
        ext s; simp only [mem_iUnion, mem_inter_iff, mem_Icc]
        refine ⟨fun hs ↦ ?_, fun ⟨_, hs, _⟩ ↦ hs⟩
        obtain ⟨n, hn⟩ := exists_nat_ge |s|; exact ⟨n, hs, abs_le.mp hn⟩,
    measure_iUnion_null_iff]
  intro n
  let Sn := {s : ℝ | Real.exp s * t ∈ N} ∩ Icc (-(n : ℝ)) n
  have himg_null : volume ((fun s : ℝ ↦ Real.exp s * t) '' Sn) = 0 :=
    measure_mono_null (by rintro _ ⟨s, hs, rfl⟩; exact ⟨hs.1, mul_pos (Real.exp_pos s) ht⟩) hN_null
  have hint0 : ∫ s in Sn, Real.exp s * t = 0 := by
    have hSn : MeasurableSet Sn := hS_meas.inter measurableSet_Icc
    have himg_int := MeasureTheory.integral_image_eq_integral_abs_deriv_smul hSn
      (fun s _ ↦ ((Real.hasDerivAt_exp s).mul_const t).hasDerivWithinAt)
      (fun _ _ _ _ h ↦ Real.exp_injective (mul_right_cancel₀ ht.ne' h)) (fun _ : ℝ ↦ (1 : ℝ))
    have hrew : (∫ s in Sn, Real.exp s * t) =
        ∫ s in Sn, |Real.exp s * t| • (fun _ : ℝ ↦ (1 : ℝ)) (Real.exp s * t) :=
      setIntegral_congr_fun hSn fun s _ ↦ by
        rw [abs_of_pos (mul_pos (Real.exp_pos s) ht), smul_eq_mul, mul_one]
    rw [hrew, ← himg_int]; simp [Measure.restrict_eq_zero.mpr himg_null]
  rw [setIntegral_eq_zero_iff_of_nonneg_ae
    (Eventually.of_forall fun s ↦ (mul_pos (Real.exp_pos s) ht).le)
    ((Real.continuous_exp.mul continuous_const).continuousOn.integrableOn_Icc.mono_set
      inter_subset_right)] at hint0
  change ∀ᵐ s ∂volume.restrict Sn, Real.exp s * t = 0 at hint0
  rw [ae_restrict_iff' (hS_meas.inter measurableSet_Icc), ae_iff] at hint0
  have hsub_null : Sn ⊆ {s : ℝ | ¬ (s ∈ Sn → Real.exp s * t = 0)} :=
    fun _ hs h ↦ (mul_pos (Real.exp_pos _) ht).ne' (h hs)
  exact measure_mono_null hsub_null hint0

private lemma norm_scaleHorizAvg_le (F : Lp ℂ ∞ upperHalfPlaneMeasure) {ε : ℝ} (hε : 0 < ε)
    (k : ℕ) {w : ℝ → ℝ} (hw_cont : Continuous w) (hw_supp : HasCompactSupport w)
    (x : ℝ) {t : ℝ} (ht : 0 < t) : ‖scaleHorizAvg F ε k w x t‖ ≤
      (∫ s : ℝ, ‖w s‖) * (‖F‖ * ∫ b : ℝ, ‖iteratedDeriv k (horizKernelRescaled ε) b‖) := by
  let CH := ‖F‖ * ∫ b : ℝ, ‖iteratedDeriv k (horizKernelRescaled ε) b‖
  have hw_int : Integrable (fun s : ℝ ↦ ‖w s‖ * CH) :=
    (hw_cont.integrable_of_hasCompactSupport hw_supp).norm.mul_const CH
  have hae : ∀ᵐ s : ℝ,
      ‖(w s : ℂ) * horizSliceDeriv F ε k (Real.exp s * t) (Real.exp s * x)‖ ≤ ‖w s‖ * CH := by
    filter_upwards [ae_slice_exp_mul F ht] with s hs
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul_of_nonneg_left (norm_horizSliceDeriv_le F hε k hs _) (norm_nonneg _)
  rw [scaleHorizAvg_def]
  refine (norm_integral_le_integral_norm _).trans ((integral_mono_ae (hw_int.mono'
    (aestronglyMeasurable_scaleHorizAvg F ε k hw_cont x t).norm ?_) hw_int hae).trans_eq
    (integral_mul_const CH _))
  filter_upwards [hae] with s hs; rwa [Real.norm_of_nonneg (norm_nonneg _)]

private lemma integrable_Icc_indicator (a b C : ℝ) :
    Integrable ((Icc a b).indicator (fun _ : ℝ ↦ C)) :=
  (integrableOn_const (hs := (isCompact_Icc (a := a) (b := b)).measure_lt_top.ne)
    (C := C)).integrable_indicator measurableSet_Icc

private lemma ae_norm_scaleHorizAvg_le_indicator (F : Lp ℂ ∞ upperHalfPlaneMeasure) {ε a b : ℝ}
    (hε : 0 < ε) (k : ℕ) {w : ℝ → ℝ} (hw_cont : Continuous w) (hw_sub : tsupport w ⊆ Ioo a b)
    (x : ℝ) {t : ℝ} (ht : 0 < t) : ∃ C ≥ 0, ∀ᵐ s : ℝ,
      ‖(w s : ℂ) * horizSliceDeriv F ε k (Real.exp s * t) (Real.exp s * x)‖ ≤
        (Icc a b).indicator (fun _ ↦ C) s := by
  rcases (isCompact_Icc (a := a) (b := b)).exists_bound_of_continuousOn hw_cont.norm.continuousOn
    with ⟨Cw, hCw⟩
  let CH := ‖F‖ * ∫ u : ℝ, ‖iteratedDeriv k (horizKernelRescaled ε) u‖
  refine ⟨max Cw 0 * CH, by positivity, ?_⟩
  filter_upwards [ae_slice_exp_mul F ht] with s hs
  by_cases hsIcc : s ∈ Icc a b
  · rw [indicator_of_mem hsIcc, norm_mul, Complex.norm_real]
    have hCw_s := hCw s hsIcc; rw [norm_norm] at hCw_s
    exact mul_le_mul (hCw_s.trans (le_max_left _ _))
      (norm_horizSliceDeriv_le F hε k hs _) (norm_nonneg _) (le_max_right _ _)
  · have hw0 : w s = 0 :=
      notMem_tsupport_eq_zero hw_sub fun hmem ↦ hsIcc ⟨hmem.1.le, hmem.2.le⟩
    rw [indicator_of_notMem hsIcc, hw0, Complex.ofReal_zero, zero_mul, norm_zero]

private lemma integrable_scaleHorizAvg_of_tsupport (F : Lp ℂ ∞ upperHalfPlaneMeasure) {ε δ : ℝ}
    (hε : 0 < ε) (k : ℕ) {w : ℝ → ℝ} (hw_cont : Continuous w)
    (hw_sub : tsupport w ⊆ Ioo (-δ) δ) (x : ℝ) {t : ℝ} (ht : 0 < t) : Integrable
    (fun s : ℝ ↦ (w s : ℂ) * horizSliceDeriv F ε k (Real.exp s * t) (Real.exp s * x)) := by
  obtain ⟨C, _, hb⟩ := ae_norm_scaleHorizAvg_le_indicator F hε k hw_cont hw_sub x ht
  exact (integrable_Icc_indicator (-δ) δ C).mono'
    (aestronglyMeasurable_scaleHorizAvg F ε k hw_cont x t) hb

private lemma hasDerivAt_scaleHorizAvg_x (F : Lp ℂ ∞ upperHalfPlaneMeasure) {ε δ : ℝ}
    (hε : 0 < ε) (k : ℕ) {w : ℝ → ℝ} (hw_cont : Continuous w)
    (hw_sub : tsupport w ⊆ Ioo (-δ) δ) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun u : ℝ ↦ scaleHorizAvg F ε k w u t)
      (scaleHorizAvg F ε (k + 1) (fun s ↦ w s * Real.exp s) x t) x := by
  rcases (isCompact_Icc (a := -δ) (b := δ)).exists_bound_of_continuousOn hw_cont.norm.continuousOn
    with ⟨Cw, hCw⟩
  let R0 := max Cw 0 * Real.exp δ *
    (‖F‖ * ∫ b : ℝ, ‖iteratedDeriv (k + 1) (horizKernelRescaled ε) b‖)
  have hbound : ∀ᵐ s : ℝ, ∀ u ∈ Ioo (x - 1) (x + 1),
      ‖((w s * Real.exp s : ℝ) : ℂ) *
        horizSliceDeriv F ε (k + 1) (Real.exp s * t) (Real.exp s * u)‖ ≤
          (Icc (-δ) δ).indicator (fun _ ↦ R0) s := by
    filter_upwards [ae_slice_exp_mul F ht] with s hs u _
    by_cases hsIcc : s ∈ Icc (-δ) δ
    · rw [indicator_of_mem hsIcc, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_pos (Real.exp_pos s)]
      have hCw_s := hCw s hsIcc; rw [norm_norm, Real.norm_eq_abs] at hCw_s
      have h1 : |w s| * Real.exp s ≤ max Cw 0 * Real.exp δ :=
        mul_le_mul (hCw_s.trans (le_max_left _ _)) (Real.exp_le_exp.mpr hsIcc.2)
          (Real.exp_pos _).le (le_max_right _ _)
      exact mul_le_mul h1 (norm_horizSliceDeriv_le F hε (k + 1) hs _)
        (norm_nonneg _) (by positivity)
    · have hw0 : w s = 0 :=
        notMem_tsupport_eq_zero hw_sub fun hmem ↦ hsIcc ⟨hmem.1.le, hmem.2.le⟩
      rw [indicator_of_notMem hsIcc, hw0, zero_mul, Complex.ofReal_zero, zero_mul, norm_zero]
  have hdiff : ∀ᵐ s : ℝ, ∀ u ∈ Ioo (x - 1) (x + 1),
      HasDerivAt (fun z : ℝ ↦ (w s : ℂ) * horizSliceDeriv F ε k (Real.exp s * t) (Real.exp s * z))
        (((w s * Real.exp s : ℝ) : ℂ) *
          horizSliceDeriv F ε (k + 1) (Real.exp s * t) (Real.exp s * u)) u := by
    filter_upwards [ae_slice_exp_mul F ht] with s hs u _
    have hd := (hasDerivAt_horizSliceDeriv F hε k hs (Real.exp s * u)).hasFDerivAt.comp_hasDerivAt
      u ((hasDerivAt_id' u).const_mul (Real.exp s))
    simpa [Function.comp_def, Complex.ofReal_mul, Complex.real_smul, mul_assoc,
      mul_left_comm, mul_comm] using hd.const_mul (w s : ℂ)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Ioo_mem_nhds (by linarith) (by linarith))
    (Eventually.of_forall fun u ↦ aestronglyMeasurable_scaleHorizAvg F ε k hw_cont u t)
    (integrable_scaleHorizAvg_of_tsupport F hε k hw_cont hw_sub x ht)
    (aestronglyMeasurable_scaleHorizAvg F ε (k + 1) (hw_cont.mul Real.continuous_exp) x t)
    hbound (integrable_Icc_indicator (-δ) δ R0) hdiff).2

private lemma hasDerivAt_scaleHorizAvg_scale (F : Lp ℂ ∞ upperHalfPlaneMeasure) {ε δ : ℝ}
    (hε : 0 < ε) (k : ℕ) {w : ℝ → ℝ} (hw_cd : ContDiff ℝ (⊤ : ℕ∞) w)
    (hw_sub : tsupport w ⊆ Ioo (-δ) δ) (x : ℝ) {t : ℝ} (ht : 0 < t) :
    HasDerivAt (fun r : ℝ ↦ scaleHorizAvg F ε k w (Real.exp r * x) (Real.exp r * t))
      (-scaleHorizAvg F ε k (deriv w) x t) 0 := by
  have heq_r : ∀ r : ℝ, scaleHorizAvg F ε k w (Real.exp r * x) (Real.exp r * t) =
      ∫ u : ℝ, (w (u - r) : ℂ) * horizSliceDeriv F ε k (Real.exp u * t) (Real.exp u * x) := by
    intro r
    rw [scaleHorizAvg_def, ← integral_sub_right_eq_self
      (fun s : ℝ ↦ (w s : ℂ) * horizSliceDeriv F ε k (Real.exp s * (Real.exp r * t))
        (Real.exp s * (Real.exp r * x))) r]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_); dsimp only
    rw [show Real.exp (u - r) * (Real.exp r * t) = Real.exp u * t by
        rw [← mul_assoc, ← Real.exp_add, sub_add_cancel],
      show Real.exp (u - r) * (Real.exp r * x) = Real.exp u * x by
        rw [← mul_assoc, ← Real.exp_add, sub_add_cancel]]
  rw [funext heq_r]
  have hdw_cont : Continuous (deriv w) := (ContDiff.deriv' (n := (⊤ : ℕ∞)) hw_cd).continuous
  rcases (isCompact_Icc (a := -δ - 4) (b := δ + 4)).exists_bound_of_continuousOn
    hdw_cont.norm.continuousOn with ⟨Cdw, hCdw⟩
  let R0 := max Cdw 0 * (‖F‖ * ∫ b : ℝ, ‖iteratedDeriv k (horizKernelRescaled ε) b‖)
  have hbound : ∀ᵐ u : ℝ, ∀ r ∈ Ioo (-1 : ℝ) 1,
      ‖(-((deriv w (u - r) : ℝ) : ℂ)) * horizSliceDeriv F ε k (Real.exp u * t) (Real.exp u * x)‖ ≤
        (Icc (-δ - 3) (δ + 3)).indicator (fun _ ↦ R0) u := by
    filter_upwards [ae_slice_exp_mul F ht] with u hu r hr
    by_cases huIcc : u ∈ Icc (-δ - 3) (δ + 3)
    · rw [indicator_of_mem huIcc, norm_mul, norm_neg, Complex.norm_real]
      have hCdw_u := hCdw (u - r)
        ⟨by linarith [hr.1, hr.2, huIcc.1, huIcc.2], by linarith [hr.1, hr.2, huIcc.1, huIcc.2]⟩
      rw [norm_norm] at hCdw_u
      exact mul_le_mul (hCdw_u.trans (le_max_left _ _))
        (norm_horizSliceDeriv_le F hε k hu _) (norm_nonneg _) (le_max_right _ _)
    · have hdw0 : deriv w (u - r) = 0 :=
        notMem_tsupport_eq_zero ((tsupport_deriv_subset (f := w)).trans hw_sub) fun hmem ↦
          huIcc ⟨by linarith [hmem.1, hr.1], by linarith [hmem.2, hr.2]⟩
      rw [indicator_of_notMem huIcc, hdw0, Complex.ofReal_zero, neg_zero, zero_mul, norm_zero]
  have hdiff : ∀ᵐ u : ℝ, ∀ r ∈ Ioo (-1 : ℝ) 1,
      HasDerivAt
        (fun ρ : ℝ ↦ (w (u - ρ) : ℂ) * horizSliceDeriv F ε k (Real.exp u * t) (Real.exp u * x))
        ((-((deriv w (u - r) : ℝ) : ℂ)) *
          horizSliceDeriv F ε k (Real.exp u * t) (Real.exp u * x)) r := by
    refine Eventually.of_forall fun u r _ ↦ ?_
    have hd1 := ((hw_cd.differentiable (by simp)).differentiableAt.hasDerivAt).comp r
      ((hasDerivAt_id' r).const_sub u)
    simpa [Function.comp_def] using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt r hd1).mul_const
      (horizSliceDeriv F ε k (Real.exp u * t) (Real.exp u * x))
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall fun r ↦ aestronglyMeasurable_scaleHorizAvg F ε k
      (hw_cd.continuous.comp (continuous_id.sub continuous_const)) x t)
    (by simpa [sub_zero] using
      integrable_scaleHorizAvg_of_tsupport F hε k hw_cd.continuous hw_sub x ht)
    (((aestronglyMeasurable_scaleHorizAvg F ε k hdw_cont x t).neg).congr
      (Eventually.of_forall fun s ↦ by simp [sub_zero])) hbound
    (integrable_Icc_indicator (-δ - 3) (δ + 3) R0) hdiff).2
  convert hmain using 1
  · rfl
  · rw [scaleHorizAvg_def, ← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun a ↦ by simp [sub_zero])

private lemma hasDerivAt_scale_of_contDiffOn {H : ℝ × ℝ → ℂ}
    (hH : ContDiffOn ℝ (⊤ : ℕ∞) H upperHalfPlaneSet) (x : ℝ) {t : ℝ} (ht : 0 < t) (r : ℝ) :
    HasDerivAt (fun ρ : ℝ ↦ H (Real.exp ρ * x, Real.exp ρ * t))
      (((Real.exp r * x : ℝ) : ℂ) *
        deriv (fun z : ℝ ↦ H (z, Real.exp r * t)) (Real.exp r * x) +
        ((Real.exp r * t : ℝ) : ℂ) *
        deriv (fun w : ℝ ↦ H (Real.exp r * x, w)) (Real.exp r * t)) r := by
  let p : ℝ × ℝ := (Real.exp r * x, Real.exp r * t)
  have hp : p ∈ upperHalfPlaneSet := by
    rw [mem_upperHalfPlaneSet_iff]; exact mul_pos (Real.exp_pos r) ht
  have hfd : HasFDerivAt H (fderiv ℝ H p) p :=
    ((hH.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
  have hHx : deriv (fun z : ℝ ↦ H (z, p.2)) p.1 = fderiv ℝ H p (1, 0) := by
    simpa [Function.comp_def] using
      (hfd.comp_hasDerivAt p.1 ((hasDerivAt_id' p.1).hasFDerivAt.prodMk
        (hasDerivAt_const p.1 p.2).hasFDerivAt).hasDerivAt).deriv
  have hHt : deriv (fun w : ℝ ↦ H (p.1, w)) p.2 = fderiv ℝ H p (0, 1) := by
    simpa [Function.comp_def] using
      (hfd.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).hasFDerivAt.prodMk
        (hasDerivAt_id' p.2).hasFDerivAt).hasDerivAt).deriv
  have hγ : HasDerivAt (fun ρ : ℝ ↦ (Real.exp ρ * x, Real.exp ρ * t)) p r := by
    convert (((Real.hasDerivAt_exp r).mul_const x).hasFDerivAt.prodMk
      ((Real.hasDerivAt_exp r).mul_const t).hasFDerivAt).hasDerivAt using 1
    ext <;> simp [p]
  have hlin : fderiv ℝ H p p =
      (p.1 : ℂ) * fderiv ℝ H p (1, 0) + (p.2 : ℂ) * fderiv ℝ H p (0, 1) := by
    calc fderiv ℝ H p p
        = fderiv ℝ H p (p.1 • ((1 : ℝ), (0 : ℝ)) + p.2 • ((0 : ℝ), (1 : ℝ))) := by
          congr 1; ext <;> simp
      _ = (p.1 : ℂ) * fderiv ℝ H p (1, 0) + (p.2 : ℂ) * fderiv ℝ H p (0, 1) := by
          rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
  have hcomp := hfd.comp_hasDerivAt r hγ
  rw [hlin] at hcomp; simpa [Function.comp_def, hHx, hHt, p] using hcomp

private lemma dirDeriv_eq_fderiv {G : ℝ × ℝ → ℂ} (hG : ContDiffOn ℝ (⊤ : ℕ∞) G upperHalfPlaneSet)
    (v : ℝ × ℝ) {p : ℝ × ℝ} (hp : p ∈ upperHalfPlaneSet) :
    deriv (fun s : ℝ ↦ G (p + s • v)) 0 = fderiv ℝ G p v := by
  have hfd : HasFDerivAt G (fderiv ℝ G p) (p + (0 : ℝ) • v) := by
    simpa using ((hG.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds hp)).differentiableAt
      (by simp)).hasFDerivAt
  have hd : HasDerivAt (fun s : ℝ ↦ p + s • v) v 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const v).const_add p
  simpa [Function.comp_def] using (hfd.comp_hasDerivAt 0 hd).deriv

private lemma hasFDerivAt_dirDeriv_upperHalfPlane {G : ℝ × ℝ → ℂ}
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G upperHalfPlaneSet) (v : ℝ × ℝ) {p0 : ℝ × ℝ}
    (hp0 : p0 ∈ upperHalfPlaneSet) :
    HasFDerivAt (fun p : ℝ × ℝ ↦ deriv (fun s : ℝ ↦ G (p + s • v)) 0)
      ((ContinuousLinearMap.apply ℝ ℂ v).comp (fderiv ℝ (fderiv ℝ G) p0)) p0 := by
  have hcd_df := (hG.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds hp0)).fderiv_right
    (m := (⊤ : ℕ∞)) (le_refl _)
  refine ((ContinuousLinearMap.apply ℝ ℂ v).hasFDerivAt.comp p0
    ((hcd_df.differentiableAt (by simp)).hasFDerivAt)).congr_of_eventuallyEq ?_
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hp0] with p hp; exact dirDeriv_eq_fderiv hG v hp

private lemma contDiffOn_dirDeriv_upperHalfPlane {G : ℝ × ℝ → ℂ}
    (hG : ContDiffOn ℝ (⊤ : ℕ∞) G upperHalfPlaneSet) (v : ℝ × ℝ) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ ↦ deriv (fun s : ℝ ↦ G (p + s • v)) 0)
      upperHalfPlaneSet := by
  intro p0 hp0
  have hcd0 := ((ContinuousLinearMap.apply ℝ ℂ v).contDiff.contDiffAt (x := fderiv ℝ G p0)).comp
    p0 ((hG.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds hp0)).fderiv_right
      (m := (⊤ : ℕ∞)) (le_refl _))
  refine (hcd0.congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [isOpen_upperHalfPlaneSet.mem_nhds hp0] with p hp; exact dirDeriv_eq_fderiv hG v hp

private lemma norm_le_one_add_abs_div {z a b : ℂ} {x t B1 B2 C : ℝ} (ht : 0 < t)
    (heq : (x : ℂ) * b + (t : ℂ) * z = a) (ha : ‖a‖ ≤ B1) (hb : ‖b‖ ≤ B2)
    (hB1 : 0 ≤ B1) (hB2 : 0 ≤ B2) (hC : B1 + B2 ≤ C) :
    ‖z‖ ≤ C * (1 + |x|) / t := by
  have htz : (t : ℂ) * z = a - (x : ℂ) * b := by linear_combination heq
  have hnorm : ‖(t : ℂ) * z‖ ≤ C * (1 + |x|) := by
    rw [htz]
    have hsub : ‖a - (x : ℂ) * b‖ ≤ B1 + |x| * B2 := by
      refine (norm_sub_le _ _).trans (add_le_add ha ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left hb (abs_nonneg x)
    nlinarith [abs_nonneg x]
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] at hnorm
  rwa [le_div_iff₀ ht, mul_comm]

/-- Quantitative first- and second-order derivative bounds for `halfPlaneMollify F ε δ` on
`upperHalfPlaneSet`. -/
theorem halfPlaneMollify_derivative_bounds (F : Lp ℂ ∞ upperHalfPlaneMeasure) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ C > 0, ∀ x : ℝ, ∀ t > 0,
      ‖halfPlaneMollify F ε δ (x, t)‖ +
        ‖deriv (fun u : ℝ ↦ halfPlaneMollify F ε δ (u, t)) x‖ +
        ‖iteratedDeriv 2 (fun u : ℝ ↦ halfPlaneMollify F ε δ (u, t)) x‖ ≤ C ∧
      ‖deriv (fun v : ℝ ↦ halfPlaneMollify F ε δ (x, v)) t‖ ≤ C * (1 + |x|) / t ∧
      ‖deriv (fun v : ℝ ↦ deriv (fun u : ℝ ↦ halfPlaneMollify F ε δ (u, v)) x) t‖ ≤
        C * (1 + |x|) / t ∧
      ‖iteratedDeriv 2 (fun v : ℝ ↦ halfPlaneMollify F ε δ (x, v)) t‖ ≤
        C * (1 + x ^ 2) / t ^ 2 := by
  let G := halfPlaneMollify F ε δ
  have hG : ContDiffOn ℝ (⊤ : ℕ∞) G upperHalfPlaneSet := contDiffOn_halfPlaneMollify F hε hδ
  let η := radialMollifierRescaled δ
  have hη_cd : ContDiff ℝ (⊤ : ℕ∞) η := contDiff_radialMollifierRescaled δ
  have hη_supp : HasCompactSupport η := hasCompactSupport_radialMollifierRescaled hδ
  have hη_sub : tsupport η ⊆ Ioo (-δ) δ := tsupport_radialMollifierRescaled_subset hδ
  let w1 : ℝ → ℝ := fun s ↦ η s * Real.exp s
  let w2 : ℝ → ℝ := fun s ↦ η s * Real.exp (2 * s)
  have hw1_cd : ContDiff ℝ (⊤ : ℕ∞) w1 := hη_cd.mul Real.contDiff_exp
  have hw1_sub : tsupport w1 ⊆ Ioo (-δ) δ :=
    (tsupport_mul_subset_left (f := η) (g := Real.exp)).trans hη_sub
  have hw2_cd : ContDiff ℝ (⊤ : ℕ∞) w2 :=
    hη_cd.mul (Real.contDiff_exp.comp (contDiff_const.mul contDiff_id))
  let Iker (k : ℕ) : ℝ := ‖F‖ * ∫ b, ‖iteratedDeriv k (horizKernelRescaled ε) b‖
  let C0 := (∫ s, ‖η s‖) * Iker 0
  let C1 := (∫ s, ‖w1 s‖) * Iker 1
  let C2 := (∫ s, ‖w2 s‖) * Iker 2
  let CD1 := (∫ s, ‖deriv η s‖) * Iker 0
  let CDx := (∫ s, ‖deriv w1 s‖) * Iker 1
  let CD2 := (∫ s, ‖deriv (deriv η) s‖) * Iker 0
  let C := C0 + C1 + C2 + CD1 + CDx + CD2 + 1
  have hC_eq : C = C0 + C1 + C2 + CD1 + CDx + CD2 + 1 := rfl
  have hnn : 0 ≤ C0 ∧ 0 ≤ C1 ∧ 0 ≤ C2 ∧ 0 ≤ CD1 ∧ 0 ≤ CDx ∧ 0 ≤ CD2 := by
    dsimp only [C0, C1, C2, CD1, CDx, CD2, Iker]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity
  rcases hnn with ⟨hC0, hC1, hC2, hCD1, hCDx, hCD2⟩
  refine ⟨C, by rw [hC_eq]; linarith, fun x t ht ↦ ?_⟩
  have hG_eq : ∀ u v : ℝ, G (u, v) = scaleHorizAvg F ε 0 η u v := fun u v ↦ by
    dsimp only [G, η]; rw [scaleHorizAvg_def]
    simp_rw [halfPlaneMollify_apply, horizSliceDeriv_zero_eq]
  have hGx_eq : ∀ u : ℝ, ∀ v > 0,
      deriv (fun z : ℝ ↦ G (z, v)) u = scaleHorizAvg F ε 1 w1 u v := fun u v hv ↦ by
    rw [show (fun z : ℝ ↦ G (z, v)) = fun z : ℝ ↦ scaleHorizAvg F ε 0 η z v from
      funext fun z ↦ hG_eq z v]
    exact (hasDerivAt_scaleHorizAvg_x F hε 0 hη_cd.continuous hη_sub u hv).deriv
  have hGxx_eq : ∀ u : ℝ, ∀ v > 0,
      iteratedDeriv 2 (fun z : ℝ ↦ G (z, v)) u = scaleHorizAvg F ε 2 w2 u v := fun u v hv ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one,
      show deriv (fun z : ℝ ↦ G (z, v)) = fun z : ℝ ↦ scaleHorizAvg F ε 1 w1 z v from
        funext fun z ↦ hGx_eq z v hv]
    have hd := (hasDerivAt_scaleHorizAvg_x F hε 1 hw1_cd.continuous hw1_sub u hv).deriv
    have hw2_eq : (fun s : ℝ ↦ w1 s * Real.exp s) = w2 := by
      ext s; simp [w1, w2, mul_assoc, ← Real.exp_add, two_mul]
    rwa [hw2_eq] at hd
  have hG_le : ‖G (x, t)‖ ≤ C0 := by
    rw [hG_eq]; exact norm_scaleHorizAvg_le F hε 0 hη_cd.continuous hη_supp x ht
  have hGx_le : ‖deriv (fun u : ℝ ↦ G (u, t)) x‖ ≤ C1 := by
    rw [hGx_eq x t ht]; exact norm_scaleHorizAvg_le F hε 1 hw1_cd.continuous hη_supp.mul_right x ht
  have hGxx_le : ‖iteratedDeriv 2 (fun u : ℝ ↦ G (u, t)) x‖ ≤ C2 := by
    rw [hGxx_eq x t ht]; exact norm_scaleHorizAvg_le F hε 2 hw2_cd.continuous hη_supp.mul_right x ht
  let Gx : ℝ × ℝ → ℂ := fun p ↦ deriv (fun z : ℝ ↦ G (z, p.2)) p.1
  let Gt : ℝ × ℝ → ℂ := fun p ↦ deriv (fun w : ℝ ↦ G (p.1, w)) p.2
  have hGx_dir : ∀ p : ℝ × ℝ, Gx p = deriv (fun s : ℝ ↦ G (p + s • ((1 : ℝ), (0 : ℝ)))) 0 :=
    fun p ↦ by
      have hfn : (fun s : ℝ ↦ G (p + s • ((1 : ℝ), (0 : ℝ)))) = fun s : ℝ ↦ G (p.1 + s, p.2) := by
        ext s; simp [Prod.smul_mk, Prod.add_def]
      dsimp only [Gx]; rw [hfn, deriv_comp_const_add (f := fun z ↦ G (z, p.2)) p.1 0, add_zero]
  have hGt_dir : ∀ p : ℝ × ℝ, Gt p = deriv (fun s : ℝ ↦ G (p + s • ((0 : ℝ), (1 : ℝ)))) 0 :=
    fun p ↦ by
      have hfn : (fun s : ℝ ↦ G (p + s • ((0 : ℝ), (1 : ℝ)))) = fun s : ℝ ↦ G (p.1, p.2 + s) := by
        ext s; simp [Prod.smul_mk, Prod.add_def]
      dsimp only [Gt]; rw [hfn, deriv_comp_const_add (f := fun w ↦ G (p.1, w)) p.2 0, add_zero]
  have hGx_cd : ContDiffOn ℝ (⊤ : ℕ∞) Gx upperHalfPlaneSet :=
    (contDiffOn_dirDeriv_upperHalfPlane hG ((1 : ℝ), (0 : ℝ))).congr fun p _ ↦ hGx_dir p
  have hGt_cd : ContDiffOn ℝ (⊤ : ℕ∞) Gt upperHalfPlaneSet :=
    (contDiffOn_dirDeriv_upperHalfPlane hG ((0 : ℝ), (1 : ℝ))).congr fun p _ ↦ hGt_dir p
  have hD1_eq : (x : ℂ) * Gx (x, t) + (t : ℂ) * Gt (x, t) =
      -scaleHorizAvg F ε 0 (deriv η) x t := by
    have hd1 := hasDerivAt_scale_of_contDiffOn hG x ht 0
    rw [show (fun r : ℝ ↦ G (Real.exp r * x, Real.exp r * t)) =
      fun r : ℝ ↦ scaleHorizAvg F ε 0 η (Real.exp r * x) (Real.exp r * t) from
        funext fun r ↦ hG_eq _ _] at hd1
    simpa [Gx, Gt] using hd1.unique (hasDerivAt_scaleHorizAvg_scale F hε 0 hη_cd hη_sub x ht)
  have hD1_le : ‖-scaleHorizAvg F ε 0 (deriv η) x t‖ ≤ CD1 := by
    rw [norm_neg]; exact norm_scaleHorizAvg_le F hε 0
      (ContDiff.deriv' (n := (⊤ : ℕ∞)) hη_cd).continuous hη_supp.deriv x ht
  have hGt_le : ‖Gt (x, t)‖ ≤ C * (1 + |x|) / t :=
    norm_le_one_add_abs_div ht hD1_eq hD1_le hGx_le hCD1 hC1 (by rw [hC_eq]; linarith)
  have hDx_eq : (x : ℂ) * iteratedDeriv 2 (fun u : ℝ ↦ G (u, t)) x +
      (t : ℂ) * deriv (fun v : ℝ ↦ Gx (x, v)) t = -scaleHorizAvg F ε 1 (deriv w1) x t := by
    have hd1 := hasDerivAt_scale_of_contDiffOn hGx_cd x ht 0
    rw [show (fun r : ℝ ↦ Gx (Real.exp r * x, Real.exp r * t)) =
      fun r : ℝ ↦ scaleHorizAvg F ε 1 w1 (Real.exp r * x) (Real.exp r * t) from
        funext fun r ↦ hGx_eq _ _ (mul_pos (Real.exp_pos r) ht)] at hd1
    simpa [Gx, iteratedDeriv_succ, iteratedDeriv_one] using
      hd1.unique (hasDerivAt_scaleHorizAvg_scale F hε 1 hw1_cd hw1_sub x ht)
  have hDx_le : ‖-scaleHorizAvg F ε 1 (deriv w1) x t‖ ≤ CDx := by
    rw [norm_neg]; exact norm_scaleHorizAvg_le F hε 1
      (ContDiff.deriv' (n := (⊤ : ℕ∞)) hw1_cd).continuous hη_supp.mul_right.deriv x ht
  have hGxt_le : ‖deriv (fun v : ℝ ↦ Gx (x, v)) t‖ ≤ C * (1 + |x|) / t :=
    norm_le_one_add_abs_div ht hDx_eq hDx_le hGxx_le hCDx hC2 (by rw [hC_eq]; linarith)
  have hsymm : deriv (fun u : ℝ ↦ Gt (u, t)) x = deriv (fun v : ℝ ↦ Gx (x, v)) t := by
    have hp0 : (x, t) ∈ upperHalfPlaneSet := by rw [mem_upperHalfPlaneSet_iff]; exact ht
    have hfd_Gx : HasFDerivAt Gx
        ((ContinuousLinearMap.apply ℝ ℂ ((1 : ℝ), (0 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ G) (x, t))) (x, t) := by
      rw [funext hGx_dir]; exact hasFDerivAt_dirDeriv_upperHalfPlane hG ((1 : ℝ), (0 : ℝ)) hp0
    have hfd_Gt : HasFDerivAt Gt
        ((ContinuousLinearMap.apply ℝ ℂ ((0 : ℝ), (1 : ℝ))).comp
          (fderiv ℝ (fderiv ℝ G) (x, t))) (x, t) := by
      rw [funext hGt_dir]; exact hasFDerivAt_dirDeriv_upperHalfPlane hG ((0 : ℝ), (1 : ℝ)) hp0
    have h1 := (hfd_Gt.comp_hasDerivAt x ((hasDerivAt_id' x).hasFDerivAt.prodMk
      (hasDerivAt_const x t).hasFDerivAt).hasDerivAt).deriv
    have h2 := (hfd_Gx.comp_hasDerivAt t ((hasDerivAt_const t x).hasFDerivAt.prodMk
      (hasDerivAt_id' t).hasFDerivAt).hasDerivAt).deriv
    simp only [Function.comp_def, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.toSpanSingleton_apply, one_smul] at h1 h2
    rw [h1, h2]
    exact (ContDiffAt.isSymmSndFDerivAt
      (hG.contDiffAt (isOpen_upperHalfPlaneSet.mem_nhds hp0)) (by simp)).eq (1, 0) (0, 1)
  have hD2_eq : ((x : ℂ) * Gx (x, t) + (t : ℂ) * Gt (x, t)) +
      (x : ℂ) * ((x : ℂ) * iteratedDeriv 2 (fun u : ℝ ↦ G (u, t)) x +
        (t : ℂ) * deriv (fun v : ℝ ↦ Gx (x, v)) t) +
      (x : ℂ) * ((t : ℂ) * deriv (fun v : ℝ ↦ Gx (x, v)) t) +
      (t : ℂ) ^ 2 * iteratedDeriv 2 (fun v : ℝ ↦ G (x, v)) t =
        scaleHorizAvg F ε 0 (deriv (deriv η)) x t := by
    let φ : ℝ → ℂ := fun r ↦ deriv (fun ρ ↦ G (Real.exp ρ * x, Real.exp ρ * t)) r
    have hφ_eq : φ = fun r ↦ -scaleHorizAvg F ε 0 (deriv η) (Real.exp r * x) (Real.exp r * t) := by
      ext r
      have hd1 := (hasDerivAt_scale_of_contDiffOn hG (Real.exp r * x)
        (mul_pos (Real.exp_pos r) ht) 0).deriv
      have hd2 := (hasDerivAt_scaleHorizAvg_scale F hε 0 hη_cd hη_sub
        (Real.exp r * x) (mul_pos (Real.exp_pos r) ht)).deriv
      rw [show (fun ρ : ℝ ↦ G (Real.exp ρ * (Real.exp r * x), Real.exp ρ * (Real.exp r * t))) =
        fun ρ : ℝ ↦ scaleHorizAvg F ε 0 η (Real.exp ρ * (Real.exp r * x))
          (Real.exp ρ * (Real.exp r * t)) from funext fun ρ ↦ hG_eq _ _] at hd1
      have huniq := hd1.symm.trans hd2; simp only [Real.exp_zero, one_mul] at huniq
      dsimp only [φ]; rw [(hasDerivAt_scale_of_contDiffOn hG x ht r).deriv]; exact huniq
    have hd_rhs : HasDerivAt φ (scaleHorizAvg F ε 0 (deriv (deriv η)) x t) 0 := by
      rw [hφ_eq]
      simpa only [neg_neg] using
        (hasDerivAt_scaleHorizAvg_scale F hε 0 (ContDiff.deriv' (n := (⊤ : ℕ∞)) hη_cd)
          ((tsupport_deriv_subset (f := η)).trans hη_sub) x ht).fun_neg
    have hφ_prod : φ = fun r ↦ ((Real.exp r * x : ℝ) : ℂ) * Gx (Real.exp r * x, Real.exp r * t) +
        ((Real.exp r * t : ℝ) : ℂ) * Gt (Real.exp r * x, Real.exp r * t) :=
      funext fun r ↦ (hasDerivAt_scale_of_contDiffOn hG x ht r).deriv
    have hd_sc (c : ℝ) : HasDerivAt (fun r : ℝ ↦ ((Real.exp r * c : ℝ) : ℂ)) (c : ℂ) 0 := by
      have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp r * c) c 0 := by
        simpa only [Real.exp_zero, one_mul] using (Real.hasDerivAt_exp 0).mul_const c
      simpa only [Function.comp_def, Complex.ofRealCLM_apply] using
        Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt 0 h1
    have hd_lhs : HasDerivAt φ
        ((x : ℂ) * Gx (x, t) + (x : ℂ) * ((x : ℂ) * deriv (fun u ↦ Gx (u, t)) x +
          (t : ℂ) * deriv (fun v ↦ Gx (x, v)) t) +
         ((t : ℂ) * Gt (x, t) + (t : ℂ) * ((x : ℂ) * deriv (fun u ↦ Gt (u, t)) x +
          (t : ℂ) * deriv (fun v ↦ Gt (x, v)) t))) 0 := by
      rw [hφ_prod]
      convert ((hd_sc x).mul (hasDerivAt_scale_of_contDiffOn hGx_cd x ht 0)).add
        ((hd_sc t).mul (hasDerivAt_scale_of_contDiffOn hGt_cd x ht 0)) using 1
      simp [Gx, Gt]
    have heq := hd_lhs.unique hd_rhs
    have hGxx : iteratedDeriv 2 (fun u : ℝ ↦ G (u, t)) x = deriv (fun u : ℝ ↦ Gx (u, t)) x := by
      simp [Gx, iteratedDeriv_succ]
    have hGtt : iteratedDeriv 2 (fun v : ℝ ↦ G (x, v)) t = deriv (fun v : ℝ ↦ Gt (x, v)) t := by
      simp [Gt, iteratedDeriv_succ]
    rw [hsymm] at heq; rw [hGxx, hGtt]; linear_combination heq
  have hD2_le : ‖scaleHorizAvg F ε 0 (deriv (deriv η)) x t‖ ≤ CD2 := norm_scaleHorizAvg_le F hε 0
    (ContDiff.deriv' (n := (⊤ : ℕ∞)) (ContDiff.deriv' (n := (⊤ : ℕ∞)) hη_cd)).continuous
    hη_supp.deriv.deriv x ht
  have hGtt_le : ‖iteratedDeriv 2 (fun v : ℝ ↦ G (x, v)) t‖ ≤ C * (1 + x ^ 2) / t ^ 2 := by
    let A := scaleHorizAvg F ε 0 (deriv (deriv η)) x t
    let B := -scaleHorizAvg F ε 0 (deriv η) x t
    let D := 2 * (x : ℂ) * (-scaleHorizAvg F ε 1 (deriv w1) x t)
    let E := (x : ℂ) ^ 2 * iteratedDeriv 2 (fun u : ℝ ↦ G (u, t)) x
    have ht2Gtt : (t : ℂ) ^ 2 * iteratedDeriv 2 (fun v : ℝ ↦ G (x, v)) t = A - B - D + E := by
      dsimp only [A, B, D, E]; linear_combination hD2_eq - hD1_eq - 2 * (x : ℂ) * hDx_eq
    have hnorm : ‖(t : ℂ) ^ 2 * iteratedDeriv 2 (fun v : ℝ ↦ G (x, v)) t‖ ≤ C * (1 + x ^ 2) := by
      rw [ht2Gtt]
      have h2x : 2 * |x| ≤ 1 + x ^ 2 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
      have hD_le : ‖D‖ ≤ 2 * |x| * CDx := by
        dsimp only [D]; rw [norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hDx_le (by positivity)
      have hE_le : ‖E‖ ≤ x ^ 2 * C2 := by
        dsimp only [E]; rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
        exact mul_le_mul_of_nonneg_left hGxx_le (sq_nonneg x)
      have htri : ‖A - B - D + E‖ ≤ CD2 + CD1 + 2 * |x| * CDx + x ^ 2 * C2 := by
        linarith [norm_add_le (A - B - D) E, norm_sub_le (A - B) D, norm_sub_le A B]
      rw [hC_eq]; nlinarith [sq_nonneg x]
    rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht] at hnorm
    rwa [le_div_iff₀ (sq_pos_of_pos ht), mul_comm]
  refine ⟨?_, hGt_le, hGxt_le, hGtt_le⟩; rw [hC_eq]; linarith

end DerivativeBounds

/-! ### 2. Horizontal Fourier Band-Limit Reproducing Property -/

section BandlimitMultiplier

private lemma fourierInv_schwartz_apply (f : 𝓢(ℝ, ℂ)) (ξ : ℝ) :
    (𝓕⁻ f) ξ = ∫ y : ℝ, Real.fourierChar (y * ξ) • f y := by
  rw [SchwartzMap.fourierInv_apply_eq]; change 𝓕 (f : ℝ → ℂ) (-ξ) = _
  rw [Real.fourier_real_eq]; simp [mul_neg]

private lemma integral_fourierInv_sub_mul_eq (m φ : 𝓢(ℝ, ℂ)) (x : ℝ) :
    ∫ y : ℝ, (𝓕⁻ m) (x - y) * φ y = 𝓕⁻ (SchwartzMap.smulLeftCLM ℂ m (𝓕 φ)) x := by
  let ψx : 𝓢(ℝ, ℂ) := (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearIsometryEquiv.neg ℝ).toContinuousLinearEquiv) (φ.compSubConstCLM ℂ (-x))
  have hψx : ∀ z : ℝ, ψx z = φ (x - z) := fun z ↦ by change φ (-z - -x) = φ (x - z); congr 1; ring
  have hconv : ∫ y : ℝ, (𝓕⁻ m) (x - y) * φ y = ∫ z : ℝ, (𝓕⁻ m) z * ψx z :=
    (integral_congr_ae (Eventually.of_forall fun y ↦ by rw [hψx, sub_sub_cancel])).trans
      (integral_sub_left_eq_self (fun z : ℝ ↦ (𝓕⁻ m) z * ψx z) volume x)
  rw [hconv, SchwartzMap.integral_fourierInv_mul_eq m ψx, fourierInv_schwartz_apply]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_); dsimp only
  have hf_ψx : (𝓕⁻ ψx) ξ = (Real.fourierChar (x * ξ) : ℂ) * (𝓕 φ) ξ := by
    refine (fourierInv_schwartz_apply ψx ξ).trans ((integral_congr_ae (Eventually.of_forall fun y ↦
      by rw [hψx, sub_sub_cancel])).trans ((integral_sub_left_eq_self
      (fun z : ℝ ↦ Real.fourierChar ((x - z) * ξ) • φ z) volume x).trans ?_))
    change _ = (Real.fourierChar (x * ξ) : ℂ) * 𝓕 (φ : ℝ → ℂ) ξ
    rw [Real.fourier_real_eq, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); dsimp only
    simp only [Circle.smul_def, smul_eq_mul, show (x - y) * ξ = x * ξ + -(y * ξ) by ring,
      AddChar.map_add_eq_mul, Circle.coe_mul, mul_assoc]
  rw [hf_ψx, SchwartzMap.smulLeftCLM_apply_apply (SchwartzMap.hasTemperateGrowth m),
    Circle.smul_def]
  ring_nf

private def horizKernelSliceSchwartz {ε : ℝ} (hε : 0 < ε) (s b : ℝ) : 𝓢(ℝ, ℂ) :=
  ((ε⁻¹ : ℝ) : ℂ) • (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (ContinuousLinearEquiv.equivOfInverse
      ((Real.exp s * ε⁻¹) • ContinuousLinearMap.id ℝ ℝ)
      ((Real.exp (-s) * ε) • ContinuousLinearMap.id ℝ ℝ)
      (fun y ↦ by
        simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
        calc Real.exp (-s) * ε * (Real.exp s * ε⁻¹ * y)
            = (Real.exp (-s) * Real.exp s) * (ε * ε⁻¹) * y := by ring
          _ = y := by
              rw [← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_inv_cancel₀ hε.ne']; ring)
      (fun y ↦ by
        simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
        calc Real.exp s * ε⁻¹ * (Real.exp (-s) * ε * y)
            = (Real.exp s * Real.exp (-s)) * (ε⁻¹ * ε) * y := by ring
          _ = y := by
              rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, inv_mul_cancel₀ hε.ne']; ring)))
    (horizSchwartzKernel.compSubConstCLM ℂ (b * ε⁻¹))

private lemma horizKernelSliceSchwartz_apply {ε : ℝ} (hε : 0 < ε) (s b y : ℝ) :
    horizKernelSliceSchwartz hε s b y = horizKernelRescaled ε (Real.exp s * y - b) := by
  simp only [horizKernelSliceSchwartz, smul_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    ContinuousLinearEquiv.equivOfInverse_apply, ContinuousLinearMap.id_apply, smul_eq_mul,
    SchwartzMap.compSubConstCLM_apply, horizKernelRescaled_apply]
  congr 2; field_simp [hε.ne']

private lemma fourier_horizKernelSliceSchwartz_eq_zero {ε δ : ℝ} (hε : 0 < ε)
    {s : ℝ} (hs : s ∈ Ioo (-δ) δ) (b : ℝ) {ξ : ℝ} (hξ : Real.exp δ * ε⁻¹ < |ξ|) :
    𝓕 (horizKernelSliceSchwartz hε s b : ℝ → ℂ) ξ = 0 := by
  have he : 0 < Real.exp s * ε⁻¹ := mul_pos (Real.exp_pos s) (inv_pos.mpr hε)
  have h1 : (∫ y : ℝ, Real.fourierChar (-(y * ξ)) • horizKernelSliceSchwartz hε s b y) =
      ((ε⁻¹ : ℝ) : ℂ) * ((Real.exp s * ε⁻¹)⁻¹ •
        ∫ u : ℝ, Real.fourierChar (-((u + b * ε⁻¹) * (Real.exp (-s) * ε * ξ))) •
          horizSchwartzKernel u) := by
    have hcomp : (∫ y : ℝ, Real.fourierChar (-(y * ξ)) • horizKernelSliceSchwartz hε s b y) =
        ∫ y : ℝ, ((ε⁻¹ : ℝ) : ℂ) *
          (Real.fourierChar (-((Real.exp s * ε⁻¹ * y) * (Real.exp (-s) * ε * ξ))) •
            horizSchwartzKernel (Real.exp s * ε⁻¹ * y - b * ε⁻¹)) := by
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_); dsimp only
      have harg : -((Real.exp s * ε⁻¹ * y) * (Real.exp (-s) * ε * ξ)) = -(y * ξ) := by
        calc -((Real.exp s * ε⁻¹ * y) * (Real.exp (-s) * ε * ξ))
            = -((Real.exp s * Real.exp (-s)) * (ε⁻¹ * ε) * (y * ξ)) := by ring
          _ = -(y * ξ) := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero,
              inv_mul_cancel₀ hε.ne', one_mul, one_mul]
      rw [horizKernelSliceSchwartz_apply, horizKernelRescaled_apply, harg, Circle.smul_def,
        Circle.smul_def, show (Real.exp s * y - b) / ε = Real.exp s * ε⁻¹ * y - b * ε⁻¹ by
          field_simp [hε.ne']]; ring
    rw [hcomp, integral_const_mul, Measure.integral_comp_mul_left
      (fun w : ℝ ↦ Real.fourierChar (-(w * (Real.exp (-s) * ε * ξ))) •
        horizSchwartzKernel (w - b * ε⁻¹)) (Real.exp s * ε⁻¹), abs_of_pos (inv_pos.mpr he)]
    congr 2; rw [← integral_sub_right_eq_self (fun u : ℝ ↦
      Real.fourierChar (-((u + b * ε⁻¹) * (Real.exp (-s) * ε * ξ))) • horizSchwartzKernel u)
      (b * ε⁻¹)]
    exact integral_congr_ae (Eventually.of_forall fun u ↦ by dsimp only; rw [sub_add_cancel])
  rw [Real.fourier_real_eq, h1]
  have h2 : (∫ u : ℝ, Real.fourierChar (-((u + b * ε⁻¹) * (Real.exp (-s) * ε * ξ))) •
      horizSchwartzKernel u) = (Real.fourierChar (-(b * ε⁻¹ * (Real.exp (-s) * ε * ξ))) : ℂ) *
        𝓕 (horizSchwartzKernel : ℝ → ℂ) (Real.exp (-s) * ε * ξ) := by
    rw [Real.fourier_real_eq, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_); dsimp only
    rw [Circle.smul_def, Circle.smul_def, show -((u + b * ε⁻¹) * (Real.exp (-s) * ε * ξ)) =
      -(b * ε⁻¹ * (Real.exp (-s) * ε * ξ)) + -(u * (Real.exp (-s) * ε * ξ)) by ring,
      AddChar.map_add_eq_mul, Circle.coe_mul]; ring
  rw [h2, fourier_horizSchwartzKernel_eq_zero, mul_zero, smul_zero, mul_zero]
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos (-s)), abs_of_pos hε]
  have hs1 : Real.exp δ < ε * |ξ| := by
    have hmul := mul_lt_mul_of_pos_right hξ hε
    rwa [mul_assoc, inv_mul_cancel₀ hε.ne', mul_one, mul_comm] at hmul
  calc (1 : ℝ) = Real.exp (-δ) * Real.exp δ := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    _ < Real.exp (-s) * (ε * |ξ|) :=
        mul_lt_mul'' (Real.exp_lt_exp.mpr (by linarith [hs.2])) hs1
          (Real.exp_pos _).le (Real.exp_pos _).le
    _ = Real.exp (-s) * ε * |ξ| := by ring

/-- Horizontal Fourier band-limit reproducing property: for `Λ = Real.exp δ * ε⁻¹`, every
smooth compactly supported cutoff `χ` equal to `1` on `[-Λ, Λ]` reproduces
`∂_x^2 (halfPlaneMollify F ε δ (·, t))` via convolution with `𝓕⁻¹ (- (2π ξ)^2 χ(ξ))`. -/
theorem halfPlaneMollify_bandlimit_reproducing (F : Lp ℂ ∞ upperHalfPlaneMeasure) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ Λ > 0, ∀ (χ : ℝ → ℂ) (hχ_cd : ContDiff ℝ (⊤ : ℕ∞) χ) (hχ_supp : HasCompactSupport χ),
      (∀ ξ ∈ Icc (-Λ) Λ, χ ξ = 1) →
      ∀ t > 0, ∀ x : ℝ,
        let m : 𝓢(ℝ, ℂ) := HasCompactSupport.toSchwartzMap
          (f := fun ξ : ℝ ↦ -(((2 : ℂ) * Real.pi * Complex.ofRealCLM ξ) ^ 2) * χ ξ)
          (hχ_supp.mul_left)
          (((contDiff_const.mul Complex.ofRealCLM.contDiff).pow 2).neg.mul hχ_cd)
        ∫ y : ℝ, (𝓕⁻ m) (x - y) * halfPlaneMollify F ε δ (y, t) =
          iteratedDeriv 2 (fun u : ℝ ↦ halfPlaneMollify F ε δ (u, t)) x := by
  refine ⟨Real.exp δ * ε⁻¹, mul_pos (Real.exp_pos δ) (inv_pos.mpr hε), ?_⟩
  intro χ hχ_cd hχ_supp hχ_one t ht x m
  let η := radialMollifierRescaled δ
  let w2 : ℝ → ℝ := fun s ↦ η s * Real.exp (2 * s)
  have hGxx : iteratedDeriv 2 (fun u : ℝ ↦ halfPlaneMollify F ε δ (u, t)) x =
      scaleHorizAvg F ε 2 w2 x t := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hGx : deriv (fun u : ℝ ↦ halfPlaneMollify F ε δ (u, t)) =
        fun u : ℝ ↦ scaleHorizAvg F ε 1 (fun s ↦ η s * Real.exp s) u t := by
      ext u
      rw [show (fun z : ℝ ↦ halfPlaneMollify F ε δ (z, t)) = fun z : ℝ ↦ scaleHorizAvg F ε 0 η z t
        from funext fun z ↦ by
          dsimp only [η]; rw [scaleHorizAvg_def]
          simp_rw [halfPlaneMollify_apply, horizSliceDeriv_zero_eq]]
      exact (hasDerivAt_scaleHorizAvg_x F hε 0 (contDiff_radialMollifierRescaled δ).continuous
        (tsupport_radialMollifierRescaled_subset hδ) u ht).deriv
    rw [hGx]
    have hd := (hasDerivAt_scaleHorizAvg_x F hε 1
      ((contDiff_radialMollifierRescaled δ).mul Real.contDiff_exp).continuous
      ((tsupport_mul_subset_left (f := η) (g := Real.exp)).trans
        (tsupport_radialMollifierRescaled_subset hδ)) x ht).deriv
    rwa [show (fun s : ℝ ↦ (η s * Real.exp s) * Real.exp s) = w2 from
      funext fun s ↦ by simp [w2, mul_assoc, ← Real.exp_add, two_mul]] at hd
  have hslice_repro : ∀ {s : ℝ} (hs : s ∈ Ioo (-δ) δ) (b : ℝ),
      ∫ y : ℝ, (𝓕⁻ m) (x - y) * horizKernelRescaled ε (Real.exp s * y - b) =
        ((Real.exp s : ℂ) ^ 2) * iteratedDeriv 2 (horizKernelRescaled ε) (Real.exp s * x - b) := by
    intro s hs b
    let φ := horizKernelSliceSchwartz hε s b
    simp_rw [fun y ↦ (horizKernelSliceSchwartz_apply hε s b y).symm]
    rw [integral_fourierInv_sub_mul_eq m φ x]
    have hsmul : SchwartzMap.smulLeftCLM ℂ m (𝓕 φ) = 𝓕 ((SchwartzMap.derivCLM ℝ ℂ)^[2] φ) := by
      have hld1 : ∀ ψ : 𝓢(ℝ, ℂ), LineDeriv.lineDerivOp (1 : ℝ) ψ = SchwartzMap.derivCLM ℝ ℂ ψ :=
        fun ψ ↦ by ext z; simp [SchwartzMap.lineDerivOp_apply_eq_fderiv, fderiv_eq_smul_deriv]
      ext ξ
      have h1 : 𝓕 (SchwartzMap.derivCLM ℝ ℂ φ) =
          (2 * Real.pi * Complex.I) • SchwartzMap.smulLeftCLM ℂ (inner ℝ · (1 : ℝ)) (𝓕 φ) := by
        rw [← hld1]; exact SchwartzMap.fourier_lineDerivOp_eq φ (1 : ℝ)
      have h2 : 𝓕 ((SchwartzMap.derivCLM ℝ ℂ)^[2] φ) =
          (2 * Real.pi * Complex.I) •
            SchwartzMap.smulLeftCLM ℂ (inner ℝ · (1 : ℝ)) (𝓕 (SchwartzMap.derivCLM ℝ ℂ φ)) := by
        rw [Function.iterate_succ_apply', Function.iterate_one, ← hld1]
        exact SchwartzMap.fourier_lineDerivOp_eq (SchwartzMap.derivCLM ℝ ℂ φ) (1 : ℝ)
      rw [h2, h1, SchwartzMap.smulLeftCLM_apply_apply (SchwartzMap.hasTemperateGrowth m),
        smul_apply, SchwartzMap.smulLeftCLM_apply_apply (by fun_prop),
        smul_apply, SchwartzMap.smulLeftCLM_apply_apply (by fun_prop)]
      simp only [RCLike.inner_apply, conj_trivial, one_mul, smul_eq_mul, Complex.real_smul]
      have hm_apply : m ξ = -(((2 : ℂ) * Real.pi * (ξ : ℂ)) ^ 2) * χ ξ := rfl
      rw [hm_apply]
      by_cases hξ : |ξ| ≤ Real.exp δ * ε⁻¹
      · rw [hχ_one ξ (abs_le.mp hξ), mul_one]; ring_nf; rw [Complex.I_sq]; ring
      · push Not at hξ
        have h0 := fourier_horizKernelSliceSchwartz_eq_zero hε hs b hξ
        change -(((2 : ℂ) * Real.pi * (ξ : ℂ)) ^ 2) * χ ξ * 𝓕 (⇑φ) ξ =
          2 * Real.pi * Complex.I * (ξ * (2 * Real.pi * Complex.I * (ξ * 𝓕 (⇑φ) ξ)))
        rw [show (⇑φ : ℝ → ℂ) = ⇑(horizKernelSliceSchwartz hε s b) from rfl, h0]; ring
    rw [hsmul, FourierTransform.fourierInv_fourier_eq]
    have hd2 : ((SchwartzMap.derivCLM ℝ ℂ)^[2] φ) x = iteratedDeriv 2 (φ : ℝ → ℂ) x := by
      rw [Function.iterate_succ_apply', Function.iterate_one, SchwartzMap.derivCLM_apply,
        show (⇑(SchwartzMap.derivCLM ℝ ℂ φ)) = deriv φ from
          funext fun y ↦ SchwartzMap.derivCLM_apply ℝ φ y,
        iteratedDeriv_succ, iteratedDeriv_one]
    rw [hd2, show (φ : ℝ → ℂ) = fun y : ℝ ↦ horizKernelRescaled ε (Real.exp s * y - b) from
      funext fun y ↦ horizKernelSliceSchwartz_apply hε s b y]
    have hdiff_k : ∀ k : ℕ, Differentiable ℝ (iteratedDeriv k (horizKernelRescaled ε)) :=
      fun k z ↦ by
        rw [funext (iteratedDeriv_horizKernelRescaled ε k)]
        exact (((horizSchwartzDeriv k).differentiableAt).comp _
          (differentiableAt_id.div_const ε)).const_mul _
    have hd1_fn : deriv (fun y : ℝ ↦ horizKernelRescaled ε (Real.exp s * y - b)) =
        fun y : ℝ ↦ (Real.exp s : ℂ) * deriv (horizKernelRescaled ε) (Real.exp s * y - b) := by
      ext y; have hd0 := (hdiff_k 0 (Real.exp s * y - b)).hasDerivAt
      rw [iteratedDeriv_zero] at hd0
      simpa [Function.comp_def, mul_comm] using (hd0.hasFDerivAt.comp_hasDerivAt y
        (((hasDerivAt_id' y).const_mul (Real.exp s)).sub_const b)).deriv
    rw [iteratedDeriv_succ, iteratedDeriv_one, hd1_fn]
    have hd2_0 := (hdiff_k 1 (Real.exp s * x - b)).hasDerivAt
    rw [iteratedDeriv_one] at hd2_0
    rw [iteratedDeriv_succ, iteratedDeriv_one]
    simpa [Function.comp_def, sq, mul_assoc, mul_left_comm, mul_comm] using
      ((hd2_0.hasFDerivAt.comp_hasDerivAt x
        (((hasDerivAt_id' x).const_mul (Real.exp s)).sub_const b)).const_mul (Real.exp s : ℂ)).deriv
  let K : ℝ → ℂ := fun y ↦ (𝓕⁻ m) (x - y)
  have hK_int : Integrable K := (measurePreserving_sub_left_real x).integrable_comp_emb
    (MeasurableEquiv.subLeft x).measurableEmbedding |>.mpr (𝓕⁻ m).integrable
  have hsmK : StronglyMeasurable K :=
    ((𝓕⁻ m).continuous.comp (continuous_const.sub continuous_id)).stronglyMeasurable
  let Cψ0 := ‖F‖ * ∫ u : ℝ, ‖horizKernelRescaled ε u‖
  have hint_ys : Integrable (fun ys : ℝ × ℝ ↦ K ys.1 * (((η ys.2 : ℝ) : ℂ) *
      horizMollify F ε (Real.exp ys.2 * ys.1, Real.exp ys.2 * t))) (volume.prod volume) := by
    refine integrable_prod_of_ae_bound ((hsmK.comp_measurable measurable_fst).mul
      (((Complex.continuous_ofReal.comp
        (contDiff_radialMollifierRescaled δ).continuous).stronglyMeasurable.comp_measurable
        measurable_snd).mul ((stronglyMeasurable_horizMollify F ε).comp_measurable
          (((Real.measurable_exp.comp measurable_snd).mul measurable_fst).prodMk
            ((Real.measurable_exp.comp measurable_snd).mul_const t)))))
      (hK_int.norm.mul_const Cψ0)
      ((contDiff_radialMollifierRescaled δ).continuous.integrable_of_hasCompactSupport
        (hasCompactSupport_radialMollifierRescaled hδ)).norm (fun _ ↦ by positivity) (fun y ↦ ?_)
    filter_upwards [ae_slice_exp_mul F ht] with s hs
    rw [norm_mul, norm_mul, Complex.norm_real]
    have hle := norm_horizMollify_le_of_slice F ε (Real.exp s * y) (Real.exp s * t) hs
    calc ‖K y‖ * (‖η s‖ * ‖horizMollify F ε (Real.exp s * y, Real.exp s * t)‖)
        ≤ ‖K y‖ * (‖η s‖ * Cψ0) := by gcongr
      _ = ‖K y‖ * Cψ0 * ‖η s‖ := by ring
  have hswap1 : ∫ y : ℝ, K y * halfPlaneMollify F ε δ (y, t) =
      ∫ s : ℝ, ((η s : ℝ) : ℂ) *
        ∫ y : ℝ, K y * horizMollify F ε (Real.exp s * y, Real.exp s * t) := by
    rw [show (fun y : ℝ ↦ K y * halfPlaneMollify F ε δ (y, t)) = fun y : ℝ ↦
      ∫ s : ℝ, K y * (((η s : ℝ) : ℂ) * horizMollify F ε (Real.exp s * y, Real.exp s * t))
      from funext fun y ↦ by simp only [halfPlaneMollify_apply, ← integral_const_mul]; rfl,
      integral_integral_swap hint_ys]
    refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
    dsimp only; rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun y ↦ by ring)
  rw [hswap1, hGxx, scaleHorizAvg_def]; refine integral_congr_ae ?_
  filter_upwards [ae_slice_exp_mul F ht] with s hs
  by_cases hsIoo : s ∈ Ioo (-δ) δ
  · have hswap2 : ∫ y : ℝ, K y * horizMollify F ε (Real.exp s * y, Real.exp s * t) =
        ∫ b : ℝ, (F : ℝ × ℝ → ℂ) (b, Real.exp s * t) *
          ∫ y : ℝ, K y * horizKernelRescaled ε (Real.exp s * y - b) := by
      have heq_y : ∀ y : ℝ, K y * horizMollify F ε (Real.exp s * y, Real.exp s * t) =
          ∫ b : ℝ, K y * (horizKernelRescaled ε (Real.exp s * y - b) *
            (F : ℝ × ℝ → ℂ) (b, Real.exp s * t)) := fun y ↦ by
        rw [← horizSliceDeriv_zero_eq, horizSliceDeriv_def, ← integral_const_mul]
        simp [iteratedDeriv_zero]
      have hsm_prod : StronglyMeasurable (Function.uncurry fun y b : ℝ ↦
          K y * (horizKernelRescaled ε (Real.exp s * y - b) *
            (F : ℝ × ℝ → ℂ) (b, Real.exp s * t))) :=
        (hsmK.comp_measurable measurable_fst).mul
          (((continuous_horizKernelRescaled ε).stronglyMeasurable.comp_measurable
            ((measurable_const.mul measurable_fst).sub measurable_snd)).mul
            ((Lp.stronglyMeasurable F).comp_measurable (measurable_snd.prodMk measurable_const)))
      have hb_dom (y : ℝ) : Integrable
          (fun b : ℝ ↦ ‖K y‖ * ‖F‖ * ‖horizKernelRescaled ε (Real.exp s * y - b)‖) :=
        ((measurePreserving_sub_left_real (Real.exp s * y)).integrable_comp_emb
          (MeasurableEquiv.subLeft (Real.exp s * y)).measurableEmbedding).mpr
          (integrable_horizKernelRescaled ε).norm |>.const_mul (‖K y‖ * ‖F‖)
      have hb_le (y : ℝ) : ∀ᵐ b : ℝ, ‖K y * (horizKernelRescaled ε (Real.exp s * y - b) *
            (F : ℝ × ℝ → ℂ) (b, Real.exp s * t))‖ ≤
            ‖K y‖ * ‖F‖ * ‖horizKernelRescaled ε (Real.exp s * y - b)‖ := by
        filter_upwards [hs] with b hb; rw [norm_mul, norm_mul]
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb (norm_nonneg _))
          (norm_nonneg _)).trans_eq (by ring)
      have hb_int (y : ℝ) : Integrable (fun b : ℝ ↦
          K y * (horizKernelRescaled ε (Real.exp s * y - b) *
            (F : ℝ × ℝ → ℂ) (b, Real.exp s * t))) :=
        (hb_dom y).mono' ((stronglyMeasurable_const.mul
          (((continuous_horizKernelRescaled ε).stronglyMeasurable.comp_measurable
            (measurable_const.sub measurable_id)).mul ((Lp.stronglyMeasurable F).comp_measurable
              (measurable_id.prodMk measurable_const)))).aestronglyMeasurable) (hb_le y)
      rw [funext heq_y, integral_integral_swap]
      · refine integral_congr_ae (Eventually.of_forall fun b ↦ ?_)
        dsimp only; simp_rw [← mul_assoc]; rw [integral_mul_const]; exact mul_comm _ _
      · refine (MeasureTheory.integrable_prod_iff hsm_prod.aestronglyMeasurable).mpr
          ⟨Eventually.of_forall hb_int, ?_⟩
        refine (hK_int.norm.mul_const (‖F‖ * ∫ u : ℝ, ‖horizKernelRescaled ε u‖)).mono'
          (hsm_prod.norm.integral_prod_right'.aestronglyMeasurable)
          (Eventually.of_forall fun y ↦ ?_)
        rw [Real.norm_of_nonneg (integral_nonneg fun _ ↦ norm_nonneg _)]
        refine (integral_mono_ae (hb_int y).norm (hb_dom y) (hb_le y)).trans_eq ?_
        rw [integral_const_mul, (measurePreserving_sub_left_real (Real.exp s * y)).integral_comp
          (MeasurableEquiv.subLeft (Real.exp s * y)).measurableEmbedding
          (fun u : ℝ ↦ ‖horizKernelRescaled ε u‖), mul_assoc]
    rw [hswap2, horizSliceDeriv_def, ← integral_const_mul]
    have hw2_c : ((w2 s : ℝ) : ℂ) = ((η s : ℝ) : ℂ) * ((Real.exp s : ℂ) ^ 2) := by
      simp [w2, two_mul, Real.exp_add, sq, Complex.ofReal_mul]
    rw [hw2_c, mul_assoc, ← integral_const_mul, integral_const_mul]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun b ↦ ?_)
    dsimp only; rw [hslice_repro hsIoo b]; ring
  · have hη0 : η s = 0 := notMem_tsupport_eq_zero (tsupport_radialMollifierRescaled_subset hδ) hsIoo
    have hw20 : w2 s = 0 := by simp [w2, hη0]
    simp [hη0, hw20]

end BandlimitMultiplier

/-! ### 3. Local $L^1$ Approximation -/

section LocalL1Approximation

private lemma integrableOn_K_of_ae_bound {f : ℝ × ℝ → ℝ} (hsm : StronglyMeasurable f)
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) {C : ℝ}
    (hbdd : ∀ᵐ p : ℝ × ℝ ∂volume.restrict K, |f p| ≤ C) : IntegrableOn f K := by
  refine (integrableOn_const (hs := hK.measure_lt_top.ne) (C := max C 0)).mono'
    hsm.aestronglyMeasurable.restrict ?_
  filter_upwards [hbdd] with p hp; rw [Real.norm_eq_abs]; exact hp.trans (le_max_left _ _)

private lemma setIntegral_norm_comp_sub_le_of_l1_approx {K Kpad : Set (ℝ × ℝ)}
    (hK_comp : IsCompact K) (hK_sub_Kpad : K ⊆ Kpad) {h g : ℝ × ℝ → ℂ}
    (hg_cont : Continuous g) {φ : ℝ × ℝ → ℝ × ℝ} (hφ_cont : Continuous φ)
    (hφ_K : ∀ p ∈ K, φ p ∈ Kpad) {c₁ c₂ c₃ : ℝ}
    (hsm1 : IntegrableOn (fun p ↦ ‖Kpad.indicator h (φ p) - g (φ p)‖) K)
    (hsm3 : IntegrableOn (fun p ↦ ‖Kpad.indicator h p - g p‖) K)
    (hsm0 : IntegrableOn (fun p ↦ ‖h (φ p) - h p‖) K)
    (hi1 : ∫ p in K, ‖Kpad.indicator h (φ p) - g (φ p)‖ ≤ c₁)
    (hi2 : ∫ p in K, ‖g (φ p) - g p‖ ≤ c₂)
    (hi3 : ∫ p in K, ‖Kpad.indicator h p - g p‖ ≤ c₃) :
    ∫ p in K, ‖h (φ p) - h p‖ ≤ c₁ + c₂ + c₃ := by
  have hsm2 : IntegrableOn (fun p : ℝ × ℝ ↦ ‖g (φ p) - g p‖) K :=
    ((hg_cont.comp hφ_cont).sub hg_cont).norm.continuousOn.integrableOn_compact hK_comp
  have hi3' : IntegrableOn (fun p : ℝ × ℝ ↦ ‖g p - Kpad.indicator h p‖) K ∧
      ∫ p in K, ‖g p - Kpad.indicator h p‖ ≤ c₃ := by
    simpa only [norm_sub_rev (g _)] using ⟨hsm3, hi3⟩
  have hsm0' : IntegrableOn (fun p : ℝ × ℝ ↦ ‖Kpad.indicator h (φ p) - Kpad.indicator h p‖) K :=
    hsm0.congr_fun (fun p hp ↦ by
      dsimp only; rw [indicator_of_mem (hφ_K p hp), indicator_of_mem (hK_sub_Kpad hp)])
      hK_comp.measurableSet
  calc ∫ p in K, ‖h (φ p) - h p‖
      = ∫ p in K, ‖Kpad.indicator h (φ p) - Kpad.indicator h p‖ :=
        setIntegral_congr_fun hK_comp.measurableSet fun p hp ↦ by
          rw [indicator_of_mem (hφ_K p hp), indicator_of_mem (hK_sub_Kpad hp)]
    _ ≤ ∫ p in K, (‖Kpad.indicator h (φ p) - g (φ p)‖ + ‖g (φ p) - g p‖ +
          ‖g p - Kpad.indicator h p‖) :=
        setIntegral_mono_on hsm0' ((hsm1.add hsm2).add hi3'.1) hK_comp.measurableSet fun p _ ↦ by
          linarith [norm_sub_le_norm_sub_add_norm_sub
            (Kpad.indicator h (φ p)) (g (φ p)) (Kpad.indicator h p),
            norm_sub_le_norm_sub_add_norm_sub (g (φ p)) (g p) (Kpad.indicator h p)]
    _ = (∫ p in K, ‖Kpad.indicator h (φ p) - g (φ p)‖) + (∫ p in K, ‖g (φ p) - g p‖) +
          (∫ p in K, ‖g p - Kpad.indicator h p‖) := by
        have h1 := integral_add (hsm1.add hsm2) hi3'.1
        have h2 := integral_add hsm1 hsm2
        simp only [Pi.add_apply] at h1 h2; rw [h1, h2]
    _ ≤ c₁ + c₂ + c₃ := add_le_add (add_le_add hi1 hi2) hi3'.2

private lemma norm_integral_mul_le {w φ : ℝ → ℂ} (hw_int : Integrable (fun s ↦ ‖w s‖))
    (hw_sm : StronglyMeasurable w) (hφ_sm : StronglyMeasurable φ)
    {M : ℝ} (hbdd : ∀ᵐ s : ℝ, ‖φ s‖ ≤ M) :
    ‖∫ s : ℝ, w s * φ s‖ ≤ ∫ s : ℝ, ‖w s‖ * ‖φ s‖ := by
  have hdom : Integrable (fun s : ℝ ↦ ‖w s‖ * M) := hw_int.mul_const M
  have hmul : ∀ᵐ s : ℝ, ‖w s‖ * ‖φ s‖ ≤ ‖w s‖ * M :=
    hbdd.mono fun s hs ↦ mul_le_mul_of_nonneg_left hs (norm_nonneg _)
  refine (norm_integral_le_integral_norm _).trans (integral_mono_ae ?_ ?_ ?_)
  · refine hdom.mono' (hw_sm.mul hφ_sm).norm.aestronglyMeasurable ?_
    filter_upwards [hmul] with s hs; simpa [Real.norm_of_nonneg (norm_nonneg _), norm_mul] using hs
  · refine hdom.mono' (hw_sm.norm.mul hφ_sm.norm).aestronglyMeasurable ?_
    filter_upwards [hmul] with s hs
    simpa [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using hs
  · exact Eventually.of_forall fun s ↦ (norm_mul _ _).le

private lemma integral_mul_setIntegral_eq {w : ℝ → ℝ} {g : ℝ × ℝ → ℝ → ℝ} {S : Set (ℝ × ℝ)}
    (hint : Integrable (fun ps : (ℝ × ℝ) × ℝ ↦ w ps.2 * g ps.1 ps.2)
      ((volume.restrict S).prod volume)) :
    Integrable (fun s : ℝ ↦ w s * ∫ p in S, g p s) volume ∧
      ∫ p in S, ∫ s : ℝ, w s * g p s = ∫ s : ℝ, w s * ∫ p in S, g p s := by
  refine ⟨?_, ?_⟩
  · convert hint.integral_prod_right using 2 with s; exact (integral_const_mul _ _).symm
  · rw [integral_integral_swap hint]
    exact integral_congr_ae (Eventually.of_forall fun s ↦ integral_const_mul _ _)

private lemma ae_norm_le_restrict_of_upperHalfPlane (F : Lp ℂ ∞ upperHalfPlaneMeasure)
    {S : Set (ℝ × ℝ)} (hS_meas : MeasurableSet S) (hS : S ⊆ upperHalfPlaneSet) :
    ∀ᵐ p : ℝ × ℝ ∂volume.restrict S, ‖(F : ℝ × ℝ → ℂ) p‖ ≤ ‖F‖ := by
  rw [← upperHalfPlaneMeasure_restrict_eq hS_meas hS]
  exact ae_mono Measure.restrict_le_self (Lp.ae_norm_le_norm_top F)

private lemma ae_norm_horizMollify_scale_restrict (F : Lp ℂ ∞ upperHalfPlaneMeasure)
    (ε s : ℝ) {S : Set (ℝ × ℝ)} (hS_meas : MeasurableSet S) (hS : S ⊆ upperHalfPlaneSet) :
    ∀ᵐ p : ℝ × ℝ ∂volume.restrict S,
      ‖horizMollify F ε (Real.exp s * p.1, Real.exp s * p.2)‖ ≤
        ‖F‖ * ∫ b : ℝ, ‖horizKernelRescaled ε b‖ := by
  rw [← upperHalfPlaneMeasure_restrict_eq hS_meas hS]
  exact ae_mono Measure.restrict_le_self (ae_norm_horizMollify_scale_le F ε s)

private lemma ae_norm_horizMollify_restrict (F : Lp ℂ ∞ upperHalfPlaneMeasure) (ε : ℝ)
    {S : Set (ℝ × ℝ)} (hS_meas : MeasurableSet S) (hS : S ⊆ upperHalfPlaneSet) :
    ∀ᵐ p : ℝ × ℝ ∂volume.restrict S,
      ‖horizMollify F ε p‖ ≤ ‖F‖ * ∫ b : ℝ, ‖horizKernelRescaled ε b‖ := by
  simpa only [zero_mul, Real.exp_zero, one_mul] using
    ae_norm_horizMollify_scale_restrict F ε 0 hS_meas hS

private lemma integrableOn_norm_horizMollify_sub (F : Lp ℂ ∞ upperHalfPlaneMeasure) (ε : ℝ)
    {K : Set (ℝ × ℝ)} (hK_comp : IsCompact K) (hK_sub : K ⊆ upperHalfPlaneSet) :
    IntegrableOn (fun p : ℝ × ℝ ↦ ‖horizMollify F ε p - (F : ℝ × ℝ → ℂ) p‖) K := by
  refine integrableOn_K_of_ae_bound
    ((stronglyMeasurable_horizMollify F ε).sub (Lp.stronglyMeasurable F)).norm hK_comp
    (C := (‖F‖ * ∫ b, ‖horizKernelRescaled ε b‖) + ‖F‖) ?_
  filter_upwards [ae_norm_horizMollify_restrict F ε hK_comp.measurableSet hK_sub,
    ae_norm_le_restrict_of_upperHalfPlane F hK_comp.measurableSet hK_sub] with p hp1 hp2
  rw [abs_of_nonneg (norm_nonneg _)]; exact (norm_sub_le _ _).trans (add_le_add hp1 hp2)

private lemma exists_cont_compactSupport_l1_approx {h : ℝ × ℝ → ℂ} (hsm : StronglyMeasurable h)
    {Kpad : Set (ℝ × ℝ)} (hKpad : IsCompact Kpad) {M : ℝ}
    (hbdd : ∀ᵐ p : ℝ × ℝ ∂volume.restrict Kpad, ‖h p‖ ≤ M) {η₀ : ℝ} (hη₀ : 0 < η₀) :
    ∃ g : ℝ × ℝ → ℂ, HasCompactSupport g ∧ Continuous g ∧
      Integrable (fun p : ℝ × ℝ ↦ ‖Kpad.indicator h p - g p‖) ∧
      ∫ p : ℝ × ℝ, ‖Kpad.indicator h p - g p‖ ≤ η₀ := by
  have hmem : MemLp (Kpad.indicator h) 1 volume := by
    refine MemLp.mono'
      (memLp_indicator_const 1 hKpad.measurableSet.nullMeasurableSet M
        (Or.inr hKpad.measure_lt_top.ne))
      (hsm.indicator hKpad.measurableSet).aestronglyMeasurable ?_
    rw [ae_restrict_iff' hKpad.measurableSet] at hbdd
    refine hbdd.mono fun p hp ↦ ?_
    by_cases hpK : p ∈ Kpad <;> simp [hpK, hp]
  obtain ⟨g, hg_supp, hg_cd, hg_le⟩ := hmem.exist_eLpNorm_sub_le ENNReal.one_ne_top le_rfl hη₀
  have hsub_int : Integrable (Kpad.indicator h - g) volume :=
    memLp_one_iff_integrable.mp (hmem.sub (hg_cd.continuous.memLp_of_hasCompactSupport hg_supp))
  refine ⟨g, hg_supp, hg_cd.continuous, hsub_int.norm, ?_⟩
  rw [eLpNorm_one_eq_lintegral_eNorm hsub_int.aestronglyMeasurable,
    ← ofReal_integral_norm_eq_lintegral_eNorm hsub_int] at hg_le
  exact (ENNReal.ofReal_le_ofReal_iff hη₀.le).mp hg_le

private lemma continuous_setIntegral_norm_sub {K : Set (ℝ × ℝ)} (hK : IsCompact K)
    {g : ℝ × ℝ → ℂ} (hg_cont : Continuous g) (hg_supp : HasCompactSupport g)
    {φ : ℝ → ℝ × ℝ → ℝ × ℝ} (hφ : Continuous (Function.uncurry φ)) :
    Continuous (fun s : ℝ ↦ ∫ p in K, ‖g (φ s p) - g p‖) := by
  rcases hg_cont.bounded_above_of_compact_support hg_supp with ⟨Mg, hMg⟩
  refine continuous_iff_continuousAt.mpr fun s₀ ↦
    continuousAt_of_dominated (bound := fun _ ↦ 2 * max Mg 0) ?_ ?_
      (integrableOn_const (hs := hK.measure_lt_top.ne)) ?_
  · exact Filter.Eventually.of_forall fun s ↦
      ((hg_cont.comp (hφ.comp (continuous_const.prodMk continuous_id))).sub
        hg_cont).norm.aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun s ↦ Filter.Eventually.of_forall fun p ↦ ?_
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans ((add_le_add ((hMg _).trans (le_max_left Mg 0))
      ((hMg _).trans (le_max_left Mg 0))).trans_eq (two_mul _).symm)
  · exact Filter.Eventually.of_forall fun p ↦
      (((hg_cont.comp (hφ.comp (continuous_id.prodMk continuous_const))).sub
        continuous_const).norm).continuousAt (x := s₀)

/-- As `δ → 0⁺`, `halfPlaneMollify F ε δ` converges to `horizMollify F ε` in `L^1(K)` for every
compact `K ⊆ upperHalfPlaneSet`. -/
theorem tendsto_setIntegral_norm_halfPlaneMollify_sub_horizMollify
    (F : Lp ℂ ∞ upperHalfPlaneMeasure) {ε : ℝ} (hε : 0 < ε) {K : Set (ℝ × ℝ)}
    (hK_comp : IsCompact K) (hK_sub : K ⊆ upperHalfPlaneSet) : Tendsto
      (fun δ : ℝ ↦ ∫ p in K, ‖halfPlaneMollify F ε δ p - horizMollify F ε p‖ ∂upperHalfPlaneMeasure)
      (𝓝[>] 0) (𝓝 0) := by
  have _ := hε; rw [Metric.tendsto_nhds]; intro η₀ hη₀
  let Kpad : Set (ℝ × ℝ) :=
    (fun ps : (ℝ × ℝ) × ℝ ↦ (Real.exp ps.2 * ps.1.1, Real.exp ps.2 * ps.1.2)) ''
      (K ×ˢ Icc (-1 : ℝ) 1)
  have hKpad_comp : IsCompact Kpad := (hK_comp.prod isCompact_Icc).image (by fun_prop)
  have hK_sub_Kpad : K ⊆ Kpad := fun p hp ↦ ⟨(p, 0), ⟨hp, ⟨by norm_num, by norm_num⟩⟩, by simp⟩
  have hKpad_sub : Kpad ⊆ upperHalfPlaneSet := by
    rintro _ ⟨⟨p, s⟩, ⟨hp, _⟩, rfl⟩
    have hp' := hK_sub hp; rw [mem_upperHalfPlaneSet_iff] at hp' ⊢
    exact mul_pos (Real.exp_pos s) hp'
  let Cψ := ‖F‖ * ∫ b : ℝ, ‖horizKernelRescaled ε b‖
  let α : ℝ := η₀ / (4 * (Real.exp 2 + 1))
  obtain ⟨g, hg_supp, hg_cont, hg_int, hg_l1⟩ := exists_cont_compactSupport_l1_approx
    (stronglyMeasurable_horizMollify F ε) hKpad_comp
    (ae_norm_horizMollify_restrict F ε hKpad_comp.measurableSet hKpad_sub) (η₀ := α) (by positivity)
  have hcont_s : Continuous
      (fun s : ℝ ↦ ∫ p in K, ‖g (Real.exp s * p.1, Real.exp s * p.2) - g p‖) :=
    continuous_setIntegral_norm_sub hK_comp hg_cont hg_supp
      (φ := fun s p ↦ (Real.exp s * p.1, Real.exp s * p.2)) (by fun_prop)
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp (hcont_s.continuousAt (x := 0))
    (η₀ / 4) (by positivity)
  rw [eventually_nhdsWithin_iff]
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hδ₁_pos zero_lt_one)] with δ hδ_ball hδ
  rw [mem_Ioi] at hδ
  rw [mem_ball, dist_zero_right, Real.norm_eq_abs, abs_of_pos hδ, lt_min_iff] at hδ_ball
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg hK_comp.measurableSet
    fun _ _ ↦ norm_nonneg _), upperHalfPlaneMeasure_restrict_eq hK_comp.measurableSet hK_sub]
  have hstep : ∀ s ∈ Ioo (-δ) δ,
      ∫ p in K, ‖horizMollify F ε (Real.exp s * p.1, Real.exp s * p.2) - horizMollify F ε p‖ ≤
        3 * η₀ / 4 := by
    intro s hs
    have hs1 : s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hs.1, hδ_ball.2], by linarith [hs.2, hδ_ball.2]⟩
    have hi1 : ∫ p in K, ‖Kpad.indicator (horizMollify F ε) (Real.exp s * p.1, Real.exp s * p.2) -
        g (Real.exp s * p.1, Real.exp s * p.2)‖ ≤ η₀ / 4 := by
      have hle_univ := setIntegral_le_integral (s := K)
        (integrable_prod_scale hg_int (Real.exp_pos s)) (Eventually.of_forall fun _ ↦ norm_nonneg _)
      rw [integral_prod_scale hg_int (Real.exp_pos s), smul_eq_mul] at hle_univ
      have hexp2 : (Real.exp s)⁻¹ ^ 2 ≤ Real.exp 2 := by
        rw [← Real.exp_neg, ← Real.exp_nat_mul]; push_cast
        exact Real.exp_le_exp.mpr (by linarith [hs1.1])
      refine hle_univ.trans ((mul_le_mul hexp2 hg_l1 (integral_nonneg fun _ ↦ norm_nonneg _)
        (by positivity)).trans ?_)
      dsimp [α]; rw [mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.exp_pos 2]
    have hi2 : ∫ p in K, ‖g (Real.exp s * p.1, Real.exp s * p.2) - g p‖ ≤ η₀ / 4 := by
      have hds := hδ₁ (show dist s 0 < δ₁ by
        rw [dist_zero_right, Real.norm_eq_abs, abs_lt]
        exact ⟨by linarith [hs.1, hδ_ball.1], by linarith [hs.2, hδ_ball.1]⟩)
      rw [Real.dist_eq, show ∫ p in K, ‖g (Real.exp 0 * p.1, Real.exp 0 * p.2) - g p‖ = 0 by simp,
        sub_zero, abs_of_nonneg (setIntegral_nonneg hK_comp.measurableSet fun _ _ ↦ norm_nonneg _)]
        at hds; exact hds.le
    have hi3 : ∫ p in K, ‖Kpad.indicator (horizMollify F ε) p - g p‖ ≤ η₀ / 4 := by
      refine ((setIntegral_le_integral hg_int (Eventually.of_forall fun _ ↦ norm_nonneg _)).trans
        hg_l1).trans ?_
      dsimp [α]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith [Real.exp_pos 2]
    have hsm0 : IntegrableOn (fun p : ℝ × ℝ ↦
        ‖horizMollify F ε (Real.exp s * p.1, Real.exp s * p.2) - horizMollify F ε p‖) K := by
      refine integrableOn_K_of_ae_bound (((stronglyMeasurable_horizMollify F ε).comp_measurable
        ((measurable_const.mul measurable_fst).prodMk (measurable_const.mul measurable_snd))).sub
        (stronglyMeasurable_horizMollify F ε)).norm hK_comp (C := 2 * Cψ) ?_
      filter_upwards [ae_norm_horizMollify_scale_restrict F ε s hK_comp.measurableSet hK_sub,
        ae_norm_horizMollify_restrict F ε hK_comp.measurableSet hK_sub] with p hp1 hp2
      rw [abs_of_nonneg (norm_nonneg _)]
      exact (norm_sub_le _ _).trans ((add_le_add hp1 hp2).trans_eq (by ring))
    exact (setIntegral_norm_comp_sub_le_of_l1_approx hK_comp hK_sub_Kpad hg_cont
      (φ := fun p : ℝ × ℝ ↦ (Real.exp s * p.1, Real.exp s * p.2)) (by fun_prop)
      (fun p hp ↦ ⟨(p, s), ⟨hp, hs1⟩, rfl⟩)
      (integrable_prod_scale hg_int (Real.exp_pos s)).integrableOn
      hg_int.integrableOn hsm0 hi1 hi2 hi3).trans_eq (by ring)
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK_comp.measure_lt_top⟩
  have hint_η : Integrable (radialMollifierRescaled δ) :=
    (contDiff_radialMollifierRescaled δ).continuous.integrable_of_hasCompactSupport
      (hasCompactSupport_radialMollifierRescaled hδ)
  have hsm_ηc : StronglyMeasurable (fun s : ℝ ↦ ((radialMollifierRescaled δ s : ℝ) : ℂ)) :=
    (Complex.continuous_ofReal.comp
      (contDiff_radialMollifierRescaled δ).continuous).stronglyMeasurable
  have hpt : ∀ p ∈ K, ‖halfPlaneMollify F ε δ p - horizMollify F ε p‖ ≤
      ∫ s : ℝ, radialMollifierRescaled δ s *
        ‖horizMollify F ε (Real.exp s * p.1, Real.exp s * p.2) - horizMollify F ε p‖ := by
    intro p hp
    have hp2 : 0 < p.2 := by have := hK_sub hp; rwa [mem_upperHalfPlaneSet_iff] at this
    have hsm_p : StronglyMeasurable
        (fun s : ℝ ↦ horizMollify F ε (Real.exp s * p.1, Real.exp s * p.2)) :=
      (stronglyMeasurable_horizMollify F ε).comp_measurable
        ((Real.measurable_exp.mul_const p.1).prodMk (Real.measurable_exp.mul_const p.2))
    have hb_p : ∀ᵐ s : ℝ, ‖horizMollify F ε (Real.exp s * p.1, Real.exp s * p.2)‖ ≤ Cψ :=
      (ae_slice_exp_mul F hp2).mono fun s hs ↦
        norm_horizMollify_le_of_slice F ε (Real.exp s * p.1) (Real.exp s * p.2) hs
    have hdiff_int : ∫ s : ℝ, ((radialMollifierRescaled δ s : ℝ) : ℂ) *
        (horizMollify F ε (Real.exp s * p.1, Real.exp s * p.2) - horizMollify F ε p) =
        halfPlaneMollify F ε δ p - horizMollify F ε p := by
      simp_rw [mul_sub]
      rw [integral_sub, halfPlaneMollify_def, integral_mul_const,
        show (∫ a : ℝ, ((radialMollifierRescaled δ a : ℝ) : ℂ)) =
          ((∫ a : ℝ, radialMollifierRescaled δ a : ℝ) : ℂ) from integral_ofReal,
        integral_radialMollifierRescaled hδ, Complex.ofReal_one, one_mul]
      · refine (hint_η.norm.mul_const Cψ).mono' (hsm_ηc.mul hsm_p).aestronglyMeasurable ?_
        filter_upwards [hb_p] with s hs
        rw [norm_mul, Complex.norm_real]; exact mul_le_mul_of_nonneg_left hs (norm_nonneg _)
      · exact (Complex.ofRealCLM.integrable_comp hint_η).mul_const _
    rw [← hdiff_int]
    refine (norm_integral_mul_le (by simpa [Complex.norm_real] using hint_η.norm) hsm_ηc
      (hsm_p.sub (continuous_const (y := horizMollify F ε p)).stronglyMeasurable)
      (M := Cψ + ‖horizMollify F ε p‖) (hb_p.mono fun s hs ↦
        (norm_sub_le _ _).trans (add_le_add hs le_rfl))).trans_eq
      (integral_congr_ae (Eventually.of_forall fun s ↦ ?_))
    dsimp only [Function.comp_def, Pi.sub_apply]
    rw [Complex.norm_real, Real.norm_of_nonneg (radialMollifierRescaled_nonneg hδ s)]
  have hint_prod : Integrable (fun ps : (ℝ × ℝ) × ℝ ↦ radialMollifierRescaled δ ps.2 *
      ‖horizMollify F ε (Real.exp ps.2 * ps.1.1, Real.exp ps.2 * ps.1.2) - horizMollify F ε ps.1‖)
      ((volume.restrict K).prod volume) := by
    refine integrable_disk_prod ?_ hint_η (radialMollifierRescaled_nonneg hδ) (C := 2 * Cψ) ?_
    · exact ((contDiff_radialMollifierRescaled δ).continuous.stronglyMeasurable.comp_measurable
        measurable_snd).mul (((stronglyMeasurable_horizMollify F ε).comp_measurable
          (((Real.measurable_exp.comp measurable_snd).mul
            (measurable_fst.comp measurable_fst)).prodMk
            ((Real.measurable_exp.comp measurable_snd).mul
              (measurable_snd.comp measurable_fst)))).sub
          ((stronglyMeasurable_horizMollify F ε).comp_measurable measurable_fst)).norm
    · intro s
      filter_upwards [ae_norm_horizMollify_scale_restrict F ε s hK_comp.measurableSet hK_sub,
        ae_norm_horizMollify_restrict F ε hK_comp.measurableSet hK_sub] with p hp1 hp2
      rw [Real.norm_of_nonneg (mul_nonneg (radialMollifierRescaled_nonneg hδ s) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans ((add_le_add hp1 hp2).trans_eq (by ring)))
        (radialMollifierRescaled_nonneg hδ s)
  have hsm_G : StronglyMeasurable (halfPlaneMollify F ε δ) := by
    rw [funext (halfPlaneMollify_def F ε δ)]
    exact ((hsm_ηc.comp_measurable measurable_fst).mul
      ((stronglyMeasurable_horizMollify F ε).comp_measurable
        (((Real.measurable_exp.comp measurable_fst).mul
          (measurable_fst.comp measurable_snd)).prodMk
          ((Real.measurable_exp.comp measurable_fst).mul
            (measurable_snd.comp measurable_snd))))).integral_prod_left'
  have hint_lhs :
      IntegrableOn (fun p : ℝ × ℝ ↦ ‖halfPlaneMollify F ε δ p - horizMollify F ε p‖) K := by
    refine (hint_prod.integral_prod_left).mono'
      ((hsm_G.sub (stronglyMeasurable_horizMollify F ε)).norm.aestronglyMeasurable.restrict) ?_
    rw [ae_restrict_iff' hK_comp.measurableSet]
    filter_upwards with p hp; rw [Real.norm_of_nonneg (norm_nonneg _)]; exact hpt p hp
  obtain ⟨hint_rhs, hswap_rhs⟩ := integral_mul_setIntegral_eq (S := K)
    (w := radialMollifierRescaled δ)
    (g := fun p s ↦ ‖horizMollify F ε (Real.exp s * p.1, Real.exp s * p.2) - horizMollify F ε p‖)
    hint_prod
  calc ∫ p in K, ‖halfPlaneMollify F ε δ p - horizMollify F ε p‖
      ≤ ∫ p in K, ∫ s : ℝ, radialMollifierRescaled δ s *
          ‖horizMollify F ε (Real.exp s * p.1, Real.exp s * p.2) - horizMollify F ε p‖ :=
        setIntegral_mono_on hint_lhs hint_prod.integral_prod_left hK_comp.measurableSet hpt
    _ = ∫ s : ℝ, radialMollifierRescaled δ s *
          ∫ p in K, ‖horizMollify F ε (Real.exp s * p.1, Real.exp s * p.2) - horizMollify F ε p‖ :=
        hswap_rhs
    _ ≤ ∫ s : ℝ, radialMollifierRescaled δ s * (3 * η₀ / 4) := by
        refine integral_mono_ae hint_rhs (hint_η.mul_const _) (Eventually.of_forall fun s ↦ ?_)
        by_cases hsIoo : s ∈ Ioo (-δ) δ
        · exact mul_le_mul_of_nonneg_left (hstep s hsIoo) (radialMollifierRescaled_nonneg hδ s)
        · have hη0 : radialMollifierRescaled δ s = 0 :=
            notMem_tsupport_eq_zero (tsupport_radialMollifierRescaled_subset hδ) hsIoo
          dsimp only; rw [hη0, zero_mul, zero_mul]
    _ = 3 * η₀ / 4 := by rw [integral_mul_const, integral_radialMollifierRescaled hδ, one_mul]
    _ < η₀ := by linarith

/-- As `ε → 0⁺`, `horizMollify F ε` converges to `F` in `L^1(K)` for every compact
`K ⊆ upperHalfPlaneSet`. -/
theorem tendsto_setIntegral_norm_horizMollify_sub
    (F : Lp ℂ ∞ upperHalfPlaneMeasure) {K : Set (ℝ × ℝ)}
    (hK_comp : IsCompact K) (hK_sub : K ⊆ upperHalfPlaneSet) : Tendsto
      (fun ε : ℝ ↦ ∫ p in K, ‖horizMollify F ε p - (F : ℝ × ℝ → ℂ) p‖ ∂upperHalfPlaneMeasure)
      (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhds]; intro η₀ hη₀
  let Kpad : Set (ℝ × ℝ) :=
    (fun pb : (ℝ × ℝ) × ℝ ↦ (pb.1.1 - pb.2, pb.1.2)) '' (K ×ˢ Icc (-1 : ℝ) 1)
  have hKpad_comp : IsCompact Kpad := (hK_comp.prod isCompact_Icc).image (by fun_prop)
  have hK_sub_Kpad : K ⊆ Kpad := fun p hp ↦ ⟨(p, 0), ⟨hp, ⟨by norm_num, by norm_num⟩⟩, by simp⟩
  have hKpad_sub : Kpad ⊆ upperHalfPlaneSet := by
    rintro _ ⟨pb, hmem, rfl⟩
    have hp := hK_sub hmem.1; rw [mem_upperHalfPlaneSet_iff] at hp ⊢; exact hp
  let Cψ1 : ℝ := (∫ u : ℝ, ‖horizSchwartzKernel u‖) + 1
  have hCψ1 : 0 < Cψ1 := by positivity
  let α : ℝ := η₀ / (6 * Cψ1)
  obtain ⟨g, hg_supp, hg_cont, hg_int, hg_l1⟩ := exists_cont_compactSupport_l1_approx
    (Lp.stronglyMeasurable F) hKpad_comp
    (ae_norm_le_restrict_of_upperHalfPlane F hKpad_comp.measurableSet hKpad_sub)
    (η₀ := α) (by positivity)
  have hcont_b : Continuous (fun b : ℝ ↦ ∫ p in K, ‖g (p.1 - b, p.2) - g p‖) :=
    continuous_setIntegral_norm_sub hK_comp hg_cont hg_supp
      (φ := fun b p ↦ (p.1 - b, p.2)) (by fun_prop)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.continuousAt_iff.mp (hcont_b.continuousAt (x := 0))
    (η₀ / (6 * Cψ1)) (by positivity)
  let r : ℝ := min r₁ 1 / 2
  have hr : 0 < r := by positivity
  have hr_lt1 : r < 1 := by dsimp [r]; linarith [min_le_right r₁ 1]
  have htail : Tendsto (fun ε : ℝ ↦ ∫ u : ℝ, {u : ℝ | r / ε ≤ |u|}.indicator
      (fun w : ℝ ↦ ‖horizSchwartzKernel w‖) u) (𝓝[>] 0) (𝓝 0) := by
    refine (tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (fun u ↦ ‖horizSchwartzKernel u‖)
      (Eventually.of_forall fun _ ↦
        (horizSchwartzKernel.continuous.norm.stronglyMeasurable.indicator
          (measurableSet_le measurable_const continuous_abs.measurable)).aestronglyMeasurable)
      (Eventually.of_forall fun _ ↦ Eventually.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)]
        exact indicator_le_self' (fun _ _ ↦ norm_nonneg _) _)
      horizSchwartzKernel.integrable.norm (Eventually.of_forall fun u ↦ ?_)).trans_eq
      (congr_arg 𝓝 (integral_zero (μ := volume) ℝ ℝ))
    have hlim : Tendsto (fun ε : ℝ ↦ r / ε) (𝓝[>] 0) atTop :=
      Filter.Tendsto.const_mul_atTop hr tendsto_inv_nhdsGT_zero
    refine (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ (0 : ℝ)) (𝓝[>] 0) (𝓝 0)).congr'
      (((tendsto_atTop.mp hlim) (|u| + 1)).mono fun ε hε ↦ ?_)
    exact (indicator_of_notMem (show u ∉ {w : ℝ | r / ε ≤ |w|} by
      simp only [mem_ofPred_eq, not_le]; linarith) (fun w ↦ ‖horizSchwartzKernel w‖)).symm
  have hε₁ := Metric.tendsto_nhds.mp htail
    (η₀ / (4 * (2 * ‖F‖ * volume.real K + 1))) (by positivity)
  rw [eventually_nhdsWithin_iff] at hε₁; rw [eventually_nhdsWithin_iff]
  filter_upwards [hε₁, Ioi_mem_nhds (neg_one_lt_zero : (-1 : ℝ) < 0)] with ε hε_tail _ hε
  rw [mem_Ioi] at hε; have hε_tail' := hε_tail hε
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ ↦
    indicator_nonneg (fun _ _ ↦ norm_nonneg _) _)] at hε_tail'
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (setIntegral_nonneg hK_comp.measurableSet
    fun _ _ ↦ norm_nonneg _), upperHalfPlaneMeasure_restrict_eq hK_comp.measurableSet hK_sub]
  have hnorm_ψ : ∫ b : ℝ, ‖horizKernelRescaled ε b‖ = ∫ u : ℝ, ‖horizSchwartzKernel u‖ := by
    simp_rw [horizKernelRescaled_apply, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_inv,
      abs_of_pos hε, div_eq_inv_mul]
    rw [integral_const_mul, Measure.integral_comp_mul_left (fun u ↦ ‖horizSchwartzKernel u‖) ε⁻¹,
      inv_inv, abs_of_pos hε, smul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hε.ne', one_mul]
  have htail_ε : ∫ b : ℝ, {b : ℝ | r ≤ |b|}.indicator (fun w ↦ ‖horizKernelRescaled ε w‖) b =
      ∫ u : ℝ, {u : ℝ | r / ε ≤ |u|}.indicator (fun w ↦ ‖horizSchwartzKernel w‖) u := by
    have heq : (fun b : ℝ ↦ {b : ℝ | r ≤ |b|}.indicator (fun w ↦ ‖horizKernelRescaled ε w‖) b) =
        fun b : ℝ ↦ ε⁻¹ • ({u : ℝ | r / ε ≤ |u|}.indicator
          (fun w ↦ ‖horizSchwartzKernel w‖) (ε⁻¹ * b)) := by
      ext b; by_cases hb : r ≤ |b|
      · have hu : r / ε ≤ |ε⁻¹ * b| := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hε), div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr hε.le)
        rw [indicator_of_mem hb, indicator_of_mem hu, horizKernelRescaled_apply, norm_mul,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε), smul_eq_mul,
          div_eq_inv_mul]
      · have hu : ¬ r / ε ≤ |ε⁻¹ * b| := by
          rw [abs_mul, abs_of_pos (inv_pos.mpr hε), div_eq_inv_mul]
          exact fun h ↦ hb (le_of_mul_le_mul_left h (inv_pos.mpr hε))
        rw [indicator_of_notMem hb, indicator_of_notMem hu, smul_zero]
    rw [heq, integral_smul, Measure.integral_comp_mul_left
      (fun u ↦ {u : ℝ | r / ε ≤ |u|}.indicator (fun w ↦ ‖horizSchwartzKernel w‖) u) ε⁻¹,
      inv_inv, abs_of_pos hε, smul_smul, inv_mul_cancel₀ hε.ne', one_smul]
  have : IsFiniteMeasure (volume.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact hK_comp.measure_lt_top⟩
  have hshift_emb : ∀ b : ℝ, MeasurableEmbedding (fun p : ℝ × ℝ ↦ (p.1 - b, p.2)) :=
    fun b ↦ ((MeasurableEquiv.subRight b).prodCongr (MeasurableEquiv.refl ℝ)).measurableEmbedding
  have hshift_mp : ∀ b : ℝ, MeasurePreserving (fun p : ℝ × ℝ ↦ (p.1 - b, p.2)) volume volume :=
    fun b ↦ by
      rw [Measure.volume_eq_prod]
      exact (measurePreserving_sub_right volume b).prod (MeasurePreserving.id volume)
  have hae_F : ∀ b : ℝ, ∀ᵐ p : ℝ × ℝ ∂volume.restrict K,
      |‖(F : ℝ × ℝ → ℂ) (p.1 - b, p.2) - (F : ℝ × ℝ → ℂ) p‖| ≤ 2 * ‖F‖ := by
    intro b
    have hae_Kb : ∀ᵐ p : ℝ × ℝ ∂volume.restrict K, ‖(F : ℝ × ℝ → ℂ) (p.1 - b, p.2)‖ ≤ ‖F‖ := by
      have hsub_b : ((fun p : ℝ × ℝ ↦ (p.1 - b, p.2)) '' K) ⊆ upperHalfPlaneSet := by
        rintro _ ⟨p, hp, rfl⟩; have hp' := hK_sub hp; rw [mem_upperHalfPlaneSet_iff] at hp' ⊢
        exact hp'
      have h := ae_norm_le_restrict_of_upperHalfPlane F
        (hK_comp.image (by fun_prop)).measurableSet hsub_b
      rw [ae_restrict_iff' (hK_comp.image (by fun_prop)).measurableSet] at h
      rw [ae_restrict_iff' hK_comp.measurableSet]
      exact ((hshift_mp b).quasiMeasurePreserving.ae h).mono fun p hp hpK ↦ hp ⟨p, hpK, rfl⟩
    filter_upwards [ae_norm_le_restrict_of_upperHalfPlane F hK_comp.measurableSet hK_sub,
      hae_Kb] with p hp2 hp1
    rw [abs_of_nonneg (norm_nonneg _)]
    linarith [norm_sub_le ((F : ℝ × ℝ → ℂ) (p.1 - b, p.2)) ((F : ℝ × ℝ → ℂ) p), hp1, hp2]
  have hsm0 : ∀ b : ℝ, IntegrableOn
      (fun p : ℝ × ℝ ↦ ‖(F : ℝ × ℝ → ℂ) (p.1 - b, p.2) - (F : ℝ × ℝ → ℂ) p‖) K := fun b ↦
    integrableOn_K_of_ae_bound (((Lp.stronglyMeasurable F).comp_measurable
      ((measurable_fst.sub measurable_const).prodMk measurable_snd)).sub
      (Lp.stronglyMeasurable F)).norm hK_comp (hae_F b)
  have hnear : ∀ b : ℝ, |b| < r →
      ∫ p in K, ‖(F : ℝ × ℝ → ℂ) (p.1 - b, p.2) - (F : ℝ × ℝ → ℂ) p‖ ≤ η₀ / (2 * Cψ1) := by
    intro b hb
    have hb1 : b ∈ Icc (-1 : ℝ) 1 := by rw [abs_lt] at hb; exact ⟨by linarith, by linarith⟩
    have hshift_int : Integrable (fun p : ℝ × ℝ ↦
        ‖Kpad.indicator (F : ℝ × ℝ → ℂ) (p.1 - b, p.2) - g (p.1 - b, p.2)‖) :=
      (hshift_mp b).integrable_comp_emb (hshift_emb b) |>.mpr hg_int
    have hi1 : ∫ p in K,
        ‖Kpad.indicator (F : ℝ × ℝ → ℂ) (p.1 - b, p.2) - g (p.1 - b, p.2)‖ ≤ α :=
      (setIntegral_le_integral (s := K) hshift_int
        (Eventually.of_forall fun _ ↦ norm_nonneg _)).trans
        (((hshift_mp b).integral_comp (hshift_emb b)
          (fun q : ℝ × ℝ ↦ ‖Kpad.indicator (F : ℝ × ℝ → ℂ) q - g q‖)).le.trans hg_l1)
    have hi2 : ∫ p in K, ‖g (p.1 - b, p.2) - g p‖ ≤ η₀ / (6 * Cψ1) := by
      have hdb := hr₁ (show dist b 0 < r₁ by
        rw [dist_zero_right, Real.norm_eq_abs]
        have : r < r₁ := by dsimp [r]; linarith [min_le_left r₁ 1]
        linarith)
      rw [Real.dist_eq, show ∫ p in K, ‖g (p.1 - 0, p.2) - g p‖ = 0 by
        simp only [sub_zero, sub_self, norm_zero, integral_zero], sub_zero,
        abs_of_nonneg (setIntegral_nonneg hK_comp.measurableSet fun _ _ ↦ norm_nonneg _)] at hdb
      exact hdb.le
    have hi3 : ∫ p in K, ‖Kpad.indicator (F : ℝ × ℝ → ℂ) p - g p‖ ≤ α :=
      (setIntegral_le_integral hg_int (Eventually.of_forall fun _ ↦ norm_nonneg _)).trans hg_l1
    exact (setIntegral_norm_comp_sub_le_of_l1_approx hK_comp hK_sub_Kpad hg_cont
      (φ := fun p : ℝ × ℝ ↦ (p.1 - b, p.2)) (by fun_prop)
      (fun p hp ↦ ⟨(p, b), ⟨hp, hb1⟩, rfl⟩)
      hshift_int.integrableOn hg_int.integrableOn (hsm0 b) hi1 hi2 hi3).trans_eq
      (by dsimp [α]; field_simp [hCψ1.ne']; ring)
  have hfar : ∀ b : ℝ, ∫ p in K, ‖(F : ℝ × ℝ → ℂ) (p.1 - b, p.2) - (F : ℝ × ℝ → ℂ) p‖ ≤
      2 * ‖F‖ * volume.real K + 1 := fun b ↦ by
    have hle := setIntegral_mono_ae_restrict (hsm0 b)
      (integrableOn_const (hs := hK_comp.measure_lt_top.ne) (C := 2 * ‖F‖))
      ((hae_F b).mono fun p hp ↦ by rwa [abs_of_nonneg (norm_nonneg _)] at hp)
    rw [setIntegral_const, smul_eq_mul, mul_comm] at hle; linarith
  have hint_prod : Integrable (fun pb : (ℝ × ℝ) × ℝ ↦ ‖horizKernelRescaled ε pb.2‖ *
      ‖(F : ℝ × ℝ → ℂ) (pb.1.1 - pb.2, pb.1.2) - (F : ℝ × ℝ → ℂ) pb.1‖)
      ((volume.restrict K).prod volume) := by
    refine integrable_disk_prod ?_ (integrable_horizKernelRescaled ε).norm
      (fun _ ↦ norm_nonneg _) (C := 2 * ‖F‖) ?_
    · exact ((continuous_horizKernelRescaled ε).stronglyMeasurable.comp_measurable
        measurable_snd).norm.mul (((Lp.stronglyMeasurable F).comp_measurable
          (((measurable_fst.comp measurable_fst).sub measurable_snd).prodMk
            (measurable_snd.comp measurable_fst))).sub
          ((Lp.stronglyMeasurable F).comp_measurable measurable_fst)).norm
    · intro b; refine (hae_F b).mono fun p hp ↦ ?_
      rw [abs_of_nonneg (norm_nonneg _)] at hp
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      exact mul_le_mul_of_nonneg_left hp (norm_nonneg _)
  have hpt : ∀ᵐ p : ℝ × ℝ ∂volume.restrict K, ‖horizMollify F ε p - (F : ℝ × ℝ → ℂ) p‖ ≤
      ∫ b : ℝ, ‖horizKernelRescaled ε b‖ *
        ‖(F : ℝ × ℝ → ℂ) (p.1 - b, p.2) - (F : ℝ × ℝ → ℂ) p‖ := by
    have hae_F0 := ae_norm_le_restrict_of_upperHalfPlane F hK_comp.measurableSet hK_sub
    rw [ae_restrict_iff' hK_comp.measurableSet] at hae_F0 ⊢
    have hae_t := ae_norm_le_of_upperHalfPlane F
    rw [ae_restrict_iff' measurableSet_Ioi] at hae_t
    have hprod_t : ∀ᵐ p : ℝ × ℝ ∂volume, 0 < p.2 → ∀ᵐ u : ℝ, ‖(F : ℝ × ℝ → ℂ) (u, p.2)‖ ≤ ‖F‖ := by
      have hmp : QuasiMeasurePreserving Prod.snd (volume : Measure (ℝ × ℝ)) volume := by
        rw [Measure.volume_eq_prod]; exact Measure.quasiMeasurePreserving_snd
      exact hmp.ae hae_t
    filter_upwards [hae_F0, hprod_t] with p hp0 hpt_p hpK
    have hp2 : 0 < p.2 := by have := hK_sub hpK; rwa [mem_upperHalfPlaneSet_iff] at this
    have hp_norm : ‖(F : ℝ × ℝ → ℂ) p‖ ≤ ‖F‖ := hp0 hpK
    have hdiff_int : ∫ b : ℝ, horizKernelRescaled ε b *
        ((F : ℝ × ℝ → ℂ) (p.1 - b, p.2) - (F : ℝ × ℝ → ℂ) p) =
        horizMollify F ε p - (F : ℝ × ℝ → ℂ) p := by
      simp_rw [mul_sub]
      rw [integral_sub (integrable_horizMollify_slice F ε p.1 p.2 (hpt_p hp2))
        ((integrable_horizKernelRescaled ε).mul_const _), horizMollify_def, integral_mul_const,
        integral_horizKernelRescaled hε, one_mul]
    rw [← hdiff_int]
    refine norm_integral_mul_le (integrable_horizKernelRescaled ε).norm
      (continuous_horizKernelRescaled ε).stronglyMeasurable
      (((Lp.stronglyMeasurable F).comp_measurable
        ((measurable_const.sub measurable_id).prodMk measurable_const)).sub
        (continuous_const (y := (F : ℝ × ℝ → ℂ) p)).stronglyMeasurable) (M := 2 * ‖F‖) ?_
    exact ((measurePreserving_sub_left_real p.1).quasiMeasurePreserving.ae (hpt_p hp2)).mono
      fun b hb ↦ (norm_sub_le _ _).trans ((add_le_add hb hp_norm).trans_eq (two_mul _).symm)
  have hint_lhs := integrableOn_norm_horizMollify_sub F ε hK_comp hK_sub
  have hsplit : ∀ b : ℝ, ‖horizKernelRescaled ε b‖ *
      (∫ p in K, ‖(F : ℝ × ℝ → ℂ) (p.1 - b, p.2) - (F : ℝ × ℝ → ℂ) p‖) ≤
      ‖horizKernelRescaled ε b‖ * (η₀ / (2 * Cψ1)) +
        {b : ℝ | r ≤ |b|}.indicator (fun w ↦ ‖horizKernelRescaled ε w‖) b *
          (2 * ‖F‖ * volume.real K + 1) := by
    intro b; by_cases hb : r ≤ |b|
    · rw [indicator_of_mem hb]
      have h1 := mul_le_mul_of_nonneg_left (hfar b) (norm_nonneg (horizKernelRescaled ε b))
      have h2 : 0 ≤ ‖horizKernelRescaled ε b‖ * (η₀ / (2 * Cψ1)) := by positivity
      linarith
    · push Not at hb; rw [indicator_of_notMem (not_le.mpr hb), zero_mul, add_zero]
      exact mul_le_mul_of_nonneg_left (hnear b hb) (norm_nonneg _)
  obtain ⟨hint_rhs, hswap_rhs⟩ := integral_mul_setIntegral_eq (S := K)
    (w := fun b ↦ ‖horizKernelRescaled ε b‖)
    (g := fun p b ↦ ‖(F : ℝ × ℝ → ℂ) (p.1 - b, p.2) - (F : ℝ × ℝ → ℂ) p‖)
    hint_prod
  have hint_ind : Integrable
      (fun b : ℝ ↦ {b : ℝ | r ≤ |b|}.indicator (fun w ↦ ‖horizKernelRescaled ε w‖) b) :=
    (integrable_horizKernelRescaled ε).norm.indicator
      (measurableSet_le measurable_const continuous_abs.measurable)
  calc ∫ p in K, ‖horizMollify F ε p - (F : ℝ × ℝ → ℂ) p‖
      ≤ ∫ p in K, ∫ b : ℝ, ‖horizKernelRescaled ε b‖ *
          ‖(F : ℝ × ℝ → ℂ) (p.1 - b, p.2) - (F : ℝ × ℝ → ℂ) p‖ :=
        setIntegral_mono_ae_restrict hint_lhs hint_prod.integral_prod_left hpt
    _ = ∫ b : ℝ, ‖horizKernelRescaled ε b‖ *
          ∫ p in K, ‖(F : ℝ × ℝ → ℂ) (p.1 - b, p.2) - (F : ℝ × ℝ → ℂ) p‖ := hswap_rhs
    _ ≤ ∫ b : ℝ, (‖horizKernelRescaled ε b‖ * (η₀ / (2 * Cψ1)) +
          {b : ℝ | r ≤ |b|}.indicator (fun w ↦ ‖horizKernelRescaled ε w‖) b *
            (2 * ‖F‖ * volume.real K + 1)) :=
        integral_mono_ae hint_rhs
          (((integrable_horizKernelRescaled ε).norm.mul_const _).add (hint_ind.mul_const _))
          (Eventually.of_forall hsplit)
    _ = (∫ b : ℝ, ‖horizKernelRescaled ε b‖) * (η₀ / (2 * Cψ1)) +
          (∫ b : ℝ, {b : ℝ | r ≤ |b|}.indicator (fun w ↦ ‖horizKernelRescaled ε w‖) b) *
            (2 * ‖F‖ * volume.real K + 1) := by
        rw [integral_add ((integrable_horizKernelRescaled ε).norm.mul_const _)
          (hint_ind.mul_const _), integral_mul_const, integral_mul_const]
    _ ≤ Cψ1 * (η₀ / (2 * Cψ1)) +
          (η₀ / (4 * (2 * ‖F‖ * volume.real K + 1))) * (2 * ‖F‖ * volume.real K + 1) := by
        rw [hnorm_ψ, htail_ε]
        have h1 : (∫ u : ℝ, ‖horizSchwartzKernel u‖) ≤ Cψ1 := by dsimp [Cψ1]; linarith
        exact add_le_add (mul_le_mul_of_nonneg_right h1 (by positivity))
          (mul_le_mul_of_nonneg_right hε_tail'.le (by positivity))
    _ = η₀ / 2 + η₀ / 4 := by
        have hpos1 : (2 * ‖F‖ * volume.real K + 1) ≠ 0 := by positivity
        field_simp [hCψ1.ne', hpos1]
    _ < η₀ := by linarith

/-- If `halfPlaneMollify F ε δ = 0` for all `ε, δ > 0`, then `F = 0` almost everywhere on
`upperHalfPlaneMeasure`. -/
theorem halfPlaneMollify_eq_zero_imp_ae_eq_zero (F : Lp ℂ ∞ upperHalfPlaneMeasure)
    (hG : ∀ ε > 0, ∀ δ > 0, halfPlaneMollify F ε δ = 0) :
    (F : ℝ × ℝ → ℂ) =ᵐ[upperHalfPlaneMeasure] 0 := by
  let K : ℕ → Set (ℝ × ℝ) := fun n ↦ Icc (-(n + 1 : ℝ)) (n + 1) ×ˢ Icc ((n + 1 : ℝ)⁻¹) (n + 1)
  have hK_comp : ∀ n : ℕ, IsCompact (K n) := fun _ ↦ isCompact_Icc.prod isCompact_Icc
  have hK_sub : ∀ n : ℕ, K n ⊆ upperHalfPlaneSet := fun n p hp ↦ by
    rw [mem_upperHalfPlaneSet_iff]; exact lt_of_lt_of_le (inv_pos.mpr (by positivity)) hp.2.1
  have hunion : upperHalfPlaneSet = ⋃ n : ℕ, K n := by
    ext p; rw [mem_upperHalfPlaneSet_iff, mem_iUnion]
    refine ⟨fun hp2 ↦ ?_, fun ⟨n, hn⟩ ↦ lt_of_lt_of_le (inv_pos.mpr (by positivity)) hn.2.1⟩
    obtain ⟨n, hn⟩ := exists_nat_gt (max |p.1| (max p.2 p.2⁻¹))
    have h1 : |p.1| ≤ (n : ℝ) + 1 := by linarith [le_max_left |p.1| (max p.2 p.2⁻¹)]
    have h2 : max p.2 p.2⁻¹ ≤ (n : ℝ) + 1 := by linarith [le_max_right |p.1| (max p.2 p.2⁻¹)]
    refine ⟨n, abs_le.mp h1, ?_, (le_max_left p.2 p.2⁻¹).trans h2⟩
    rw [inv_le_comm₀ (by positivity) hp2]; exact (le_max_right p.2 p.2⁻¹).trans h2
  have hae_n : ∀ n : ℕ, (F : ℝ × ℝ → ℂ) =ᵐ[volume.restrict (K n)] 0 := by
    intro n
    have hsm_F : IntegrableOn (fun p : ℝ × ℝ ↦ ‖(F : ℝ × ℝ → ℂ) p‖) (K n) :=
      integrableOn_K_of_ae_bound (Lp.stronglyMeasurable F).norm (hK_comp n) (C := ‖F‖) (by
        filter_upwards [ae_norm_le_restrict_of_upperHalfPlane F
          (hK_comp n).measurableSet (hK_sub n)] with p hp; rwa [abs_of_nonneg (norm_nonneg _)])
    let I2 (ε : ℝ) : ℝ :=
      ∫ p in K n, ‖horizMollify F ε p - (F : ℝ × ℝ → ℂ) p‖ ∂upperHalfPlaneMeasure
    have hle_ε : ∀ ε > 0, ∫ p in K n, ‖(F : ℝ × ℝ → ℂ) p‖ ≤ I2 ε := by
      intro ε hε
      let I1 (δ : ℝ) : ℝ :=
        ∫ p in K n, ‖halfPlaneMollify F ε δ p - horizMollify F ε p‖ ∂upperHalfPlaneMeasure
      have hle_δ : ∀ δ > 0, ∫ p in K n, ‖(F : ℝ × ℝ → ℂ) p‖ ≤ I1 δ + I2 ε := by
        intro δ hδ; dsimp only [I1, I2]
        rw [upperHalfPlaneMeasure_restrict_eq (hK_comp n).measurableSet (hK_sub n)]
        have hG0 : halfPlaneMollify F ε δ = 0 := hG ε hε δ hδ
        have hsm_1 : IntegrableOn
            (fun p : ℝ × ℝ ↦ ‖halfPlaneMollify F ε δ p - horizMollify F ε p‖) (K n) := by
          simp_rw [hG0, Pi.zero_apply, zero_sub, norm_neg]
          exact integrableOn_K_of_ae_bound (stronglyMeasurable_horizMollify F ε).norm (hK_comp n)
            (C := ‖F‖ * ∫ b, ‖horizKernelRescaled ε b‖) (by
              filter_upwards [ae_norm_horizMollify_restrict F ε
                (hK_comp n).measurableSet (hK_sub n)] with p hp
              rwa [abs_of_nonneg (norm_nonneg _)])
        have hsm_2 := integrableOn_norm_horizMollify_sub F ε (hK_comp n) (hK_sub n)
        refine (setIntegral_mono_on hsm_F (hsm_1.add hsm_2) (hK_comp n).measurableSet
          fun p _ ↦ ?_).trans_eq (integral_add hsm_1 hsm_2)
        simp_rw [hG0, Pi.zero_apply, zero_sub, norm_neg]
        simpa [sub_sub_cancel] using
          norm_sub_le (horizMollify F ε p) (horizMollify F ε p - (F : ℝ × ℝ → ℂ) p)
      have htend := (tendsto_setIntegral_norm_halfPlaneMollify_sub_horizMollify F hε
        (hK_comp n) (hK_sub n)).add_const (I2 ε)
      rw [zero_add] at htend; exact ge_of_tendsto (f := fun δ ↦ I1 δ + I2 ε) htend
        (eventually_nhdsWithin_of_forall hle_δ)
    have hint0 : ∫ p in K n, ‖(F : ℝ × ℝ → ℂ) p‖ = 0 := le_antisymm
      (ge_of_tendsto (f := I2) (tendsto_setIntegral_norm_horizMollify_sub F (hK_comp n) (hK_sub n))
        (eventually_nhdsWithin_of_forall hle_ε))
      (setIntegral_nonneg (hK_comp n).measurableSet fun _ _ ↦ norm_nonneg _)
    rw [setIntegral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ norm_nonneg _) hsm_F]
      at hint0
    filter_upwards [hint0] with p hp; exact norm_eq_zero.mp hp
  let E : Set (ℝ × ℝ) := {p : ℝ × ℝ | ¬ (F : ℝ × ℝ → ℂ) p = 0}
  change upperHalfPlaneMeasure E = 0
  rw [upperHalfPlaneMeasure_def, Measure.restrict_apply' measurableSet_upperHalfPlaneSet,
    show E ∩ upperHalfPlaneSet = ⋃ n : ℕ, (E ∩ K n) by rw [hunion, inter_iUnion],
    measure_iUnion_null_iff]
  intro n; have h := hae_n n
  change ∀ᵐ p : ℝ × ℝ ∂volume.restrict (K n), (F : ℝ × ℝ → ℂ) p = 0 at h
  rwa [ae_iff, Measure.restrict_apply' (hK_comp n).measurableSet] at h

end LocalL1Approximation

end Papers.arxiv_2609_24614
