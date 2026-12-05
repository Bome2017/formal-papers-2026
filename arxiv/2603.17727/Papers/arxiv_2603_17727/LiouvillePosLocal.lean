module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shintaro Akamine, Wonjoo Lee, Seong-Deog
   Yang, "Bernstein-type Theorems for constant mean curvature surfaces in the three-dimensional
   light cone", arXiv:2603.17727, https://arxiv.org/abs/2603.17727. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2603_17727.LiouvillePos

import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Normed.Ring.InfiniteSum

/-!
# Local Hyperbolic Developing Maps for `C²` Curvature `-1` Conformal Metrics

This module establishes the local existence of holomorphic hyperbolic developing maps into the
open unit disk `ball 0 1` for `C²` positive conformal densities `ρ` on open disks `ball z₀ r`
solving the constant-curvature `-1` Liouville PDE `Δ log ρ = 2 ρ`:
1. `C¹` L-path primitive and holomorphicity of the projective stress-energy tensor
   `T = u_{zz} - (1/2) u_z²`.
2. Full-radius Fuchsian ODE power-series solver for `y'' + (1/2) T y = 0`.
3. Lorentzian Cholesky factorization `‖z₁‖² - ‖z₂‖² = 2 h > 0` yielding `f = z₂ / z₁` into
   `ball 0 1` on the entire disk `ball z₀ r`.

## Main declarations

* `exists_local_hyperbolic_dev_map`: local existence of a hyperbolic developing map into `ball 0 1`
  on `ball z₀ r` for any `C²` solution of `Δ log ρ = 2 ρ`.

## Source correspondence

* `BernsteinTypeTheoremsInLightCone.tex` (`arXiv:2603.17727v1`),
  Section 4.2, Fact 4.4 (2) (`\label{Liouville}`, `\eqref{Eq:202507202003}`).

-/

public noncomputable section

open Complex Filter Function Metric OnePoint Set Topology
open scoped Interval Manifold

namespace Papers.arxiv_2603_17727

/-! ### 1. Complex Partial Derivatives and `C¹` L-Path Primitive -/

section LocalHyperbolicLiouville

private lemma hasDerivAt_of_fderiv_I_eq {F : ℂ → ℂ} {z : ℂ}
    (hF : DifferentiableAt ℝ F z) (hCR : fderiv ℝ F z I = I * fderiv ℝ F z 1) :
    HasDerivAt F (fderiv ℝ F z 1) z := by
  rw [hasDerivAt_iff_isLittleO]
  have ho := hF.hasFDerivAt.isLittleO
  refine ho.congr' (Eventually.of_forall fun w ↦ ?_) EventuallyEq.rfl
  have hlin : fderiv ℝ F z (w - z) = (w - z) * fderiv ℝ F z 1 := by
    set v := w - z
    have hv : v = v.re • (1 : ℂ) + v.im • I := by
      simp [Complex.real_smul, Complex.re_add_im]
    conv_lhs => rw [hv]
    rw [map_add, _root_.map_smul, _root_.map_smul, hCR, Complex.real_smul, Complex.real_smul]
    calc (v.re : ℂ) * fderiv ℝ F z 1 + (v.im : ℂ) * (I * fderiv ℝ F z 1)
        = ((v.re : ℂ) + (v.im : ℂ) * I) * fderiv ℝ F z 1 := by ring
      _ = v * fderiv ℝ F z 1 := by rw [Complex.re_add_im]
  dsimp only
  rw [hlin, smul_eq_mul]

private lemma hasDerivAt_star_of_fderiv_I_eq {F : ℂ → ℂ} {z : ℂ}
    (hF : DifferentiableAt ℝ F z) (hAC : fderiv ℝ F z I = -I * fderiv ℝ F z 1) :
    HasDerivAt (fun w ↦ star (F w)) (star (fderiv ℝ F z 1)) z := by
  have hconj : HasFDerivAt (fun w ↦ star (F w))
      (Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ F z)) z :=
    (Complex.conjCLE.hasFDerivAt).comp z hF.hasFDerivAt
  have hfd : fderiv ℝ (fun w ↦ star (F w)) z =
      Complex.conjCLE.toContinuousLinearMap.comp (fderiv ℝ F z) := hconj.fderiv
  have hCR : fderiv ℝ (fun w ↦ star (F w)) z I = I * fderiv ℝ (fun w ↦ star (F w)) z 1 := by
    rw [hfd]
    simp only [ContinuousLinearMap.comp_apply]
    change (starRingEnd ℂ) (fderiv ℝ F z I) = I * (starRingEnd ℂ) (fderiv ℝ F z 1)
    rw [hAC, map_mul, map_neg, Complex.conj_I, neg_neg]
  have hd := hasDerivAt_of_fderiv_I_eq hconj.differentiableAt hCR
  convert hd using 1
  rw [hfd]
  rfl

private lemma lpath_primitive_hasFDerivAt {P Q : ℂ → ℂ} {z₁ : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hP : ContDiffOn ℝ 1 P (ball z₁ (2 * δ))) (hQ : ContDiffOn ℝ 1 Q (ball z₁ (2 * δ)))
    (hcurl : ∀ z ∈ ball z₁ (2 * δ), fderiv ℝ P z I = fderiv ℝ Q z 1) :
    ∃ H : ℂ → ℂ, ∀ z : ℂ, |z.re - z₁.re| < δ → |z.im - z₁.im| < δ →
      HasFDerivAt H
        (Complex.reCLM.smulRight (P z) + Complex.imCLM.smulRight (Q z)) z := by
  let H : ℂ → ℂ := fun z ↦
    (∫ t in z₁.re..z.re, P ((t : ℂ) + (z₁.im : ℂ) * I)) +
      (∫ s in z₁.im..z.im, Q ((z.re : ℂ) + (s : ℂ) * I))
  have hrect_sub : ∀ x y : ℝ, |x - z₁.re| < δ → |y - z₁.im| < δ →
      ((x : ℂ) + (y : ℂ) * I) ∈ ball z₁ (2 * δ) := by
    intro x y hx hy
    rw [Metric.mem_ball, Complex.dist_eq]
    have hdiff : ((x : ℂ) + (y : ℂ) * I) - z₁ =
        ((x - z₁.re : ℝ) : ℂ) + ((y - z₁.im : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp
    rw [hdiff]
    calc ‖((x - z₁.re : ℝ) : ℂ) + ((y - z₁.im : ℝ) : ℂ) * I‖
        ≤ ‖((x - z₁.re : ℝ) : ℂ)‖ + ‖((y - z₁.im : ℝ) : ℂ) * I‖ := norm_add_le _ _
      _ = |x - z₁.re| + |y - z₁.im| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ < δ + δ := add_lt_add hx hy
      _ = 2 * δ := by ring
  have hOpenRe : IsOpen {w : ℂ | |w.re - z₁.re| < δ} :=
    isOpen_lt (continuous_abs.comp (Complex.continuous_re.sub continuous_const)) continuous_const
  have hOpenIm : IsOpen {w : ℂ | |w.im - z₁.im| < δ} :=
    isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const)) continuous_const
  have hOpenRect : IsOpen {w : ℂ | |w.re - z₁.re| < δ ∧ |w.im - z₁.im| < δ} :=
    hOpenRe.inter hOpenIm
  refine ⟨H, fun z hx hy ↦ ?_⟩
  have hH1 : HasFDerivAt (fun w : ℂ ↦ ∫ t in z₁.re..w.re, P ((t : ℂ) + (z₁.im : ℂ) * I))
      (Complex.reCLM.smulRight (P ((z.re : ℂ) + (z₁.im : ℂ) * I))) z := by
    have hcontP : ContinuousOn (fun t : ℝ ↦ P ((t : ℂ) + (z₁.im : ℂ) * I))
        (Ioo (z₁.re - δ) (z₁.re + δ)) := by
      refine hP.continuousOn.comp (by fun_prop) fun t ht ↦ ?_
      exact hrect_sub t z₁.im (abs_sub_lt_iff.mpr ⟨by linarith [ht.2], by linarith [ht.1]⟩)
        (by simpa using hδ)
    have hmem : z.re ∈ Ioo (z₁.re - δ) (z₁.re + δ) :=
      ⟨by linarith [(abs_sub_lt_iff.mp hx).2], by linarith [(abs_sub_lt_iff.mp hx).1]⟩
    have hftc : HasDerivAt (fun x : ℝ ↦ ∫ t in z₁.re..x, P ((t : ℂ) + (z₁.im : ℂ) * I))
        (P ((z.re : ℂ) + (z₁.im : ℂ) * I)) z.re := by
      refine intervalIntegral.integral_hasDerivAt_right ?_ ?_ ?_
      · exact (hcontP.mono (fun t ht ↦ by
          rcases mem_uIcc.mp ht with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;>
            exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩)).intervalIntegrable
      · exact hcontP.stronglyMeasurableAtFilter isOpen_Ioo z.re hmem
      · exact hcontP.continuousAt (isOpen_Ioo.mem_nhds hmem)
    have hcomp := (hftc.hasFDerivAt).comp z Complex.reCLM.hasFDerivAt
    have hlin_eq : ContinuousLinearMap.toSpanSingleton ℝ (P ((z.re : ℂ) + (z₁.im : ℂ) * I)) ∘SL
        Complex.reCLM = Complex.reCLM.smulRight (P ((z.re : ℂ) + (z₁.im : ℂ) * I)) := by
      ext v; simp
    rw [hlin_eq] at hcomp
    exact hcomp
  let A : ℂ → ℂ := fun w ↦ ∫ s in z₁.im..z.im, Q ((w.re : ℂ) + (s : ℂ) * I)
  let B : ℂ → ℂ := fun w ↦ ∫ s in z.im..w.im, Q ((w.re : ℂ) + (s : ℂ) * I)
  have hH2_ev : (fun w : ℂ ↦ ∫ s in z₁.im..w.im, Q ((w.re : ℂ) + (s : ℂ) * I)) =ᶠ[𝓝 z]
      fun w ↦ A w + B w := by
    filter_upwards [hOpenRect.mem_nhds ⟨hx, hy⟩] with w ⟨hwx, hwy⟩
    have hQcont : ContinuousOn (fun s : ℝ ↦ Q ((w.re : ℂ) + (s : ℂ) * I))
        (Ioo (z₁.im - δ) (z₁.im + δ)) := by
      refine hQ.continuousOn.comp (by fun_prop) fun s hs ↦ ?_
      exact hrect_sub w.re s hwx (abs_sub_lt_iff.mpr ⟨by linarith [hs.2], by linarith [hs.1]⟩)
    have hint : ∀ a b : ℝ, |a - z₁.im| < δ → |b - z₁.im| < δ →
        IntervalIntegrable (fun s : ℝ ↦ Q ((w.re : ℂ) + (s : ℂ) * I))
          MeasureTheory.volume a b := fun a b ha hb ↦
      (hQcont.mono fun s hs ↦ by
        rcases mem_uIcc.mp hs with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;>
          exact ⟨by linarith [(abs_sub_lt_iff.mp ha).2, (abs_sub_lt_iff.mp hb).2],
            by linarith [(abs_sub_lt_iff.mp ha).1, (abs_sub_lt_iff.mp hb).1]⟩).intervalIntegrable
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hint z₁.im z.im (by simpa using hδ) hy) (hint z.im w.im hy hwy)).symm
  have hA : HasFDerivAt A
      (Complex.reCLM.smulRight (P z - P ((z.re : ℂ) + (z₁.im : ℂ) * I))) z := by
    let u : Set ℂ := {w : ℂ | |w.re - z₁.re| < δ}
    have hu_nhds : u ∈ 𝓝 z := hOpenRe.mem_nhds hx
    have hF_cd : ContDiffOn ℝ 1
        (Function.uncurry fun (w : ℂ) (s : ℝ) ↦ Q ((w.re : ℂ) + (s : ℂ) * I))
        (u ×ˢ [[z₁.im, z.im]]) := by
      refine hQ.comp ?_ ?_
      · exact ((Complex.ofRealCLM.comp Complex.reCLM).contDiff.comp contDiff_fst).add
          (((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul contDiff_const)) |>.contDiffOn
      · rintro ⟨w, s⟩ ⟨hw, hs⟩
        have hsy : |s - z₁.im| < δ := by
          rcases mem_uIcc.mp hs with ⟨hl, hr⟩ | ⟨hl, hr⟩
          · exact abs_sub_lt_iff.mpr ⟨by linarith [(abs_sub_lt_iff.mp hy).1], by linarith⟩
          · exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith [(abs_sub_lt_iff.mp hy).2]⟩
        exact hrect_sub w.re s hw hsy
    have hfdA := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := MeasureTheory.volume)
      hu_nhds hF_cd
    have h_int_eq : (∫ s in z₁.im..z.im,
        fderiv ℝ (fun w : ℂ ↦ Q ((w.re : ℂ) + (s : ℂ) * I)) z) =
        Complex.reCLM.smulRight (P z - P ((z.re : ℂ) + (z₁.im : ℂ) * I)) := by
      have hpoint : ∀ s ∈ [[z₁.im, z.im]],
          fderiv ℝ (fun w : ℂ ↦ Q ((w.re : ℂ) + (s : ℂ) * I)) z =
            Complex.reCLM.smulRight (fderiv ℝ P ((z.re : ℂ) + (s : ℂ) * I) I) := by
        intro s hs
        have hsy : |s - z₁.im| < δ := by
          rcases mem_uIcc.mp hs with ⟨hl, hr⟩ | ⟨hl, hr⟩
          · exact abs_sub_lt_iff.mpr ⟨by linarith [(abs_sub_lt_iff.mp hy).1], by linarith⟩
          · exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith [(abs_sub_lt_iff.mp hy).2]⟩
        have hmem := hrect_sub z.re s hx hsy
        have hQd : DifferentiableAt ℝ Q ((z.re : ℂ) + (s : ℂ) * I) :=
          (hQ.contDiffAt (isOpen_ball.mem_nhds hmem)).differentiableAt (by simp)
        have hlin : HasFDerivAt (fun w : ℂ ↦ (w.re : ℂ) + (s : ℂ) * I)
            (Complex.ofRealCLM.comp Complex.reCLM) z := by
          simpa using (Complex.ofRealCLM.comp Complex.reCLM).hasFDerivAt.add_const ((s : ℂ) * I)
        change fderiv ℝ (Q ∘ fun w : ℂ ↦ (w.re : ℂ) + (s : ℂ) * I) z = _
        rw [(hQd.hasFDerivAt.comp z hlin).fderiv]
        ext v
        simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply,
          Complex.reCLM_apply, ContinuousLinearMap.smulRight_apply]
        have : ((v.re : ℝ) : ℂ) = v.re • (1 : ℂ) := by simp [Complex.real_smul]
        rw [this, _root_.map_smul, hcurl _ hmem]
      rw [intervalIntegral.integral_congr hpoint]
      have hP_der : ∀ s ∈ [[z₁.im, z.im]],
          HasDerivAt (fun t : ℝ ↦ P ((z.re : ℂ) + (t : ℂ) * I))
            (fderiv ℝ P ((z.re : ℂ) + (s : ℂ) * I) I) s := by
        intro s hs
        have hsy : |s - z₁.im| < δ := by
          rcases mem_uIcc.mp hs with ⟨hl, hr⟩ | ⟨hl, hr⟩
          · exact abs_sub_lt_iff.mpr ⟨by linarith [(abs_sub_lt_iff.mp hy).1], by linarith⟩
          · exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith [(abs_sub_lt_iff.mp hy).2]⟩
        have hmem := hrect_sub z.re s hx hsy
        have hPd : DifferentiableAt ℝ P ((z.re : ℂ) + (s : ℂ) * I) :=
          (hP.contDiffAt (isOpen_ball.mem_nhds hmem)).differentiableAt (by simp)
        have hline : HasDerivAt (fun t : ℝ ↦ (z.re : ℂ) + (t : ℂ) * I) I s := by
          simpa using ((Complex.ofRealCLM.hasFDerivAt.hasDerivAt (x := s)).mul_const I).const_add
            (z.re : ℂ)
        exact hPd.hasFDerivAt.comp_hasDerivAt s hline
      have hP'_cont : ContinuousOn (fun s : ℝ ↦ fderiv ℝ P ((z.re : ℂ) + (s : ℂ) * I) I)
          [[z₁.im, z.im]] := by
        have hfdP : ContinuousOn (fderiv ℝ P) (ball z₁ (2 * δ)) :=
          hP.continuousOn_fderiv_of_isOpen isOpen_ball (by simp)
        refine ((ContinuousLinearMap.apply ℝ ℂ I).continuous.comp_continuousOn hfdP).comp
          (by fun_prop) fun s hs ↦ ?_
        have hsy : |s - z₁.im| < δ := by
          rcases mem_uIcc.mp hs with ⟨hl, hr⟩ | ⟨hl, hr⟩
          · exact abs_sub_lt_iff.mpr ⟨by linarith [(abs_sub_lt_iff.mp hy).1], by linarith⟩
          · exact abs_sub_lt_iff.mpr ⟨by linarith, by linarith [(abs_sub_lt_iff.mp hy).2]⟩
        exact hrect_sub z.re s hx hsy
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hP_der hP'_cont.intervalIntegrable
      have hcomm := (ContinuousLinearMap.smulRightL ℝ ℂ ℂ Complex.reCLM).intervalIntegral_comp_comm
        (μ := MeasureTheory.volume) hP'_cont.intervalIntegrable
      simpa [hftc, Complex.re_add_im] using hcomm
    rwa [h_int_eq] at hfdA
  have hB : HasFDerivAt B (Complex.imCLM.smulRight (Q z)) z := by
    rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have hz_ball : z ∈ ball z₁ (2 * δ) := by
      simpa [Complex.re_add_im] using hrect_sub z.re z.im hx hy
    have hQcont_z : ContinuousAt Q z := hQ.continuousOn.continuousAt (isOpen_ball.mem_nhds hz_ball)
    obtain ⟨η, hη_pos, hη⟩ := Metric.continuousAt_iff.mp hQcont_z ε hε
    filter_upwards [Metric.ball_mem_nhds z (half_pos hη_pos), hOpenRect.mem_nhds ⟨hx, hy⟩]
      with w hw ⟨hwx, hwy⟩
    have hBz : B z = 0 := by simp [B]
    have hsub_eq : B w - B z - (Complex.imCLM.smulRight (Q z)) (w - z) =
        ∫ s in z.im..w.im, (Q ((w.re : ℂ) + (s : ℂ) * I) - Q z) := by
      have hQcont : ContinuousOn (fun s : ℝ ↦ Q ((w.re : ℂ) + (s : ℂ) * I)) [[z.im, w.im]] := by
        refine hQ.continuousOn.comp (by fun_prop) fun s hs ↦ ?_
        have hsy : |s - z₁.im| < δ := by
          rcases mem_uIcc.mp hs with ⟨hl, hr⟩ | ⟨hl, hr⟩ <;>
            exact abs_sub_lt_iff.mpr
              ⟨by linarith [(abs_sub_lt_iff.mp hy).1, (abs_sub_lt_iff.mp hwy).1],
               by linarith [(abs_sub_lt_iff.mp hy).2, (abs_sub_lt_iff.mp hwy).2]⟩
        exact hrect_sub w.re s hwx hsy
      rw [hBz, sub_zero, intervalIntegral.integral_sub hQcont.intervalIntegrable
        intervalIntegrable_const, intervalIntegral.integral_const]
      simp [B, Complex.sub_im]
    rw [hsub_eq]
    have hbound : ∀ s ∈ uIoc z.im w.im, ‖Q ((w.re : ℂ) + (s : ℂ) * I) - Q z‖ ≤ ε := by
      intro s hs
      have hdist : dist ((w.re : ℂ) + (s : ℂ) * I) z < η := by
        rw [Complex.dist_eq]
        have h1 : ((w.re : ℂ) + (s : ℂ) * I) - z =
            ((w.re - z.re : ℝ) : ℂ) + ((s - z.im : ℝ) : ℂ) * I := by
          apply Complex.ext <;> simp
        rw [h1]
        have hre_le : |w.re - z.re| ≤ ‖w - z‖ := by
          simpa [Complex.sub_re] using Complex.abs_re_le_norm (w - z)
        have him_le : |s - z.im| ≤ |w.im - z.im| := by
          rcases mem_uIoc.mp hs with ⟨hl, hr⟩ | ⟨hl, hr⟩
          · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
          · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
        have him_le2 : |w.im - z.im| ≤ ‖w - z‖ := by
          simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - z)
        have hw_lt : ‖w - z‖ < η / 2 := by simpa [Metric.mem_ball, Complex.dist_eq] using hw
        calc ‖((w.re - z.re : ℝ) : ℂ) + ((s - z.im : ℝ) : ℂ) * I‖
            ≤ ‖((w.re - z.re : ℝ) : ℂ)‖ + ‖((s - z.im : ℝ) : ℂ) * I‖ := norm_add_le _ _
          _ = |w.re - z.re| + |s - z.im| := by
              rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs]
          _ ≤ ‖w - z‖ + ‖w - z‖ := by linarith
          _ < η := by linarith
      exact (Complex.dist_eq _ _ ▸ hη hdist).le
    calc ‖∫ s in z.im..w.im, (Q ((w.re : ℂ) + (s : ℂ) * I) - Q z)‖
        ≤ ε * |w.im - z.im| := intervalIntegral.norm_integral_le_of_norm_le_const hbound
      _ ≤ ε * ‖w - z‖ := by
          gcongr; simpa [Complex.sub_im] using Complex.abs_im_le_norm (w - z)
  have hH2 := (hA.add hB).congr_of_eventuallyEq hH2_ev
  have hsum := hH1.add hH2
  have hlin_sum : Complex.reCLM.smulRight (P ((z.re : ℂ) + (z₁.im : ℂ) * I)) +
      (Complex.reCLM.smulRight (P z - P ((z.re : ℂ) + (z₁.im : ℂ) * I)) +
        Complex.imCLM.smulRight (Q z)) =
      Complex.reCLM.smulRight (P z) + Complex.imCLM.smulRight (Q z) := by
    ext v; simp [smul_sub]; ring
  rw [hlin_sum] at hsum
  exact hsum

/-! ### 2. Holomorphic Projective Tensor `T = u_zz - (1/2) u_z²` for `C²` Curvature `-1` -/

private def hypRealDerivZ (u : ℂ → ℝ) (z : ℂ) : ℂ :=
  (1 / 2 : ℂ) * ((fderiv ℝ u z 1 : ℂ) - I * (fderiv ℝ u z I : ℂ))

private lemma fderiv_hypRealDerivZ_cr {u : ℂ → ℝ} {z : ℂ} (hu : ContDiffAt ℝ 2 u z) :
    ContDiffAt ℝ 1 (hypRealDerivZ u) z ∧
    fderiv ℝ (hypRealDerivZ u) z 1 + I * fderiv ℝ (hypRealDerivZ u) z I =
      ((1 / 2 : ℝ) * TauCeti.RiemannSurface.complexLaplacian u z : ℂ) := by
  have hfd : ContDiffAt ℝ 1 (fderiv ℝ u) z := hu.fderiv_right (m := 1) (by norm_num)
  have he (e : ℂ) : ContDiffAt ℝ 1 (fun w ↦ (fderiv ℝ u w e : ℂ)) z :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp z
      ((ContinuousLinearMap.apply ℝ ℝ e).contDiff.contDiffAt.comp z hfd)
  have hcd : ContDiffAt ℝ 1 (hypRealDerivZ u) z :=
    contDiffAt_const.mul ((he 1).sub (contDiffAt_const.mul (he I)))
  have hfd_eval (e v : ℂ) :
      fderiv ℝ (fun w ↦ (fderiv ℝ u w e : ℂ)) z v = (fderiv ℝ (fderiv ℝ u) z v e : ℂ) := by
    have h1 : HasFDerivAt (fun w ↦ fderiv ℝ u w e)
        ((ContinuousLinearMap.apply ℝ ℝ e).comp (fderiv ℝ (fderiv ℝ u) z)) z :=
      (ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp z
        (hfd.differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fun w ↦ (fderiv ℝ u w e : ℂ))
        (Complex.ofRealCLM.comp ((ContinuousLinearMap.apply ℝ ℝ e).comp (fderiv ℝ (fderiv ℝ u) z)))
        z := Complex.ofRealCLM.hasFDerivAt.comp z h1
    rw [h2.fderiv]; rfl
  have hfd_uz (v : ℂ) :
      fderiv ℝ (hypRealDerivZ u) z v =
        (1 / 2 : ℂ) * ((fderiv ℝ (fderiv ℝ u) z v 1 : ℂ) -
          I * (fderiv ℝ (fderiv ℝ u) z v I : ℂ)) := by
    have h1 : HasFDerivAt (fun w ↦ (fderiv ℝ u w 1 : ℂ))
        (fderiv ℝ (fun w ↦ (fderiv ℝ u w 1 : ℂ)) z) z :=
      ((he 1).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fun w ↦ (fderiv ℝ u w I : ℂ))
        (fderiv ℝ (fun w ↦ (fderiv ℝ u w I : ℂ)) z) z :=
      ((he I).differentiableAt (by simp)).hasFDerivAt
    have htot := (h1.sub (h2.const_mul I)).const_mul (1 / 2 : ℂ)
    have heq : fderiv ℝ (hypRealDerivZ u) z = _ := htot.fderiv
    rw [heq]
    simp [smul_eq_mul, hfd_eval]
  have hsymm : fderiv ℝ (fderiv ℝ u) z 1 I = fderiv ℝ (fderiv ℝ u) z I 1 :=
    hu.isSymmSndFDerivAt (by simp) 1 I
  refine ⟨hcd, ?_⟩
  rw [hfd_uz 1, hfd_uz I, TauCeti.RiemannSurface.complexLaplacian_eq_sndFDeriv hu, hsymm]
  push_cast
  linear_combination -(1 / 2 : ℂ) * (fderiv ℝ (fderiv ℝ u) z I I : ℂ) * Complex.I_sq

private lemma differentiableOn_hyperbolicStressTensor {ρ : ℂ → ℝ} {z₀ : ℂ} {r : ℝ}
    (hpos : ∀ z ∈ ball z₀ r, 0 < ρ z)
    (hcd : ∀ z ∈ ball z₀ r, ContDiffAt ℝ 2 (fun w ↦ Real.log (ρ w)) z)
    (hcurv : ∀ z ∈ ball z₀ r,
      TauCeti.RiemannSurface.complexLaplacian (fun w ↦ Real.log (ρ w)) z = 2 * ρ z) :
    DifferentiableOn ℂ
      (fun z ↦ fderiv ℝ (hypRealDerivZ (fun w ↦ Real.log (ρ w))) z 1 +
        (1 / 2 : ℂ) * (-(ρ z : ℂ) - (hypRealDerivZ (fun w ↦ Real.log (ρ w)) z) ^ 2))
      (ball z₀ r) := by
  let u : ℂ → ℝ := fun w ↦ Real.log (ρ w)
  let uz : ℂ → ℂ := hypRealDerivZ u
  let P : ℂ → ℂ := fun z ↦ (1 / 2 : ℂ) * (-(ρ z : ℂ) - (uz z) ^ 2)
  let Q : ℂ → ℂ := fun z ↦ -(I / 2 : ℂ) * (-(ρ z : ℂ) + (uz z) ^ 2)
  let T : ℂ → ℂ := fun z ↦ fderiv ℝ uz z 1 + P z
  have hρ_eq : ∀ z ∈ ball z₀ r, ρ z = Real.exp (u z) := fun z hz ↦
    (Real.exp_log (hpos z hz)).symm
  have hρ_cd : ∀ z ∈ ball z₀ r, ContDiffAt ℝ 2 (fun w ↦ (ρ w : ℂ)) z := fun z hz ↦ by
    have h1 : ContDiffAt ℝ 2 (fun w ↦ (Real.exp (u w) : ℂ)) z :=
      Complex.ofRealCLM.contDiff.contDiffAt.comp z (Real.contDiff_exp.contDiffAt.comp z (hcd z hz))
    refine h1.congr_of_eventuallyEq ?_
    filter_upwards [isOpen_ball.mem_nhds hz] with w hw
    simp [hρ_eq w hw]
  have hρ_fd : ∀ z ∈ ball z₀ r, ∀ v : ℂ,
      fderiv ℝ (fun w ↦ (ρ w : ℂ)) z v = (ρ z : ℂ) * (fderiv ℝ u z v : ℂ) := fun z hz v ↦ by
    have hev : (fun w ↦ (ρ w : ℂ)) =ᶠ[𝓝 z] fun w ↦ (Real.exp (u w) : ℂ) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      simp [hρ_eq w hw]
    have hu_d : DifferentiableAt ℝ u z := (hcd z hz).differentiableAt (by simp)
    have hexp : HasFDerivAt (fun w ↦ (Real.exp (u w) : ℂ))
        (Complex.ofRealCLM.comp ((Real.exp (u z)) • fderiv ℝ u z)) z :=
      Complex.ofRealCLM.hasFDerivAt.comp z
        ((Real.hasDerivAt_exp (u z)).comp_hasFDerivAt z hu_d.hasFDerivAt)
    rw [hev.fderiv_eq, hexp.fderiv]
    simp [hρ_eq z hz]
  have huz_cd : ∀ z ∈ ball z₀ r, ContDiffAt ℝ 1 uz z := fun z hz ↦
    (fderiv_hypRealDerivZ_cr (hcd z hz)).1
  have hP_cd : ContDiffOn ℝ 1 P (ball z₀ r) := fun z hz ↦
    (contDiffAt_const.mul
      (((hρ_cd z hz).of_le (by norm_num)).neg.sub ((huz_cd z hz).pow 2))).contDiffWithinAt
  have hQ_cd : ContDiffOn ℝ 1 Q (ball z₀ r) := fun z hz ↦
    (contDiffAt_const.mul
      (((hρ_cd z hz).of_le (by norm_num)).neg.add ((huz_cd z hz).pow 2))).contDiffWithinAt
  have huz_cr : ∀ z ∈ ball z₀ r, fderiv ℝ uz z 1 + I * fderiv ℝ uz z I = (ρ z : ℂ) := fun z hz ↦ by
    have h := (fderiv_hypRealDerivZ_cr (hcd z hz)).2
    rw [hcurv z hz] at h; push_cast at h ⊢; linear_combination h
  have hcurl : ∀ z ∈ ball z₀ r, fderiv ℝ P z I = fderiv ℝ Q z 1 := fun z hz ↦ by
    have hρd := ((hρ_cd z hz).differentiableAt (by simp)).hasFDerivAt
    have huzd := ((huz_cd z hz).differentiableAt (by simp)).hasFDerivAt
    have hsq : HasFDerivAt (fun w ↦ (uz w) ^ 2) ((2 * uz z) • fderiv ℝ uz z) z := by
      have hmul : HasFDerivAt (fun w ↦ uz w * uz w) ((2 * uz z) • fderiv ℝ uz z) z := by
        convert huzd.mul huzd using 1
        ext v; simp [smul_eq_mul]; ring
      simpa only [sq] using hmul
    have hPfd : fderiv ℝ P z = (1 / 2 : ℂ) • (-fderiv ℝ (fun w ↦ (ρ w : ℂ)) z -
        (2 * uz z) • fderiv ℝ uz z) := ((hρd.neg.sub hsq).const_mul (1 / 2 : ℂ)).fderiv
    have hQfd : fderiv ℝ Q z = (-(I / 2 : ℂ)) • (-fderiv ℝ (fun w ↦ (ρ w : ℂ)) z +
        (2 * uz z) • fderiv ℝ uz z) := ((hρd.neg.add hsq).const_mul (-(I / 2 : ℂ))).fderiv
    rw [hPfd, hQfd]
    simp only [FunLike.coe_smul, FunLike.coe_sub, FunLike.coe_add, FunLike.coe_neg,
      Pi.smul_apply, Pi.sub_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul, hρ_fd z hz]
    have hcr := huz_cr z hz
    have huz_def : uz z = (1 / 2 : ℂ) * ((fderiv ℝ u z 1 : ℂ) - I * (fderiv ℝ u z I : ℂ)) := rfl
    linear_combination I * uz z * hcr + I * (ρ z : ℂ) * huz_def -
      ((1 / 2 : ℂ) * (ρ z : ℂ) * (fderiv ℝ u z I : ℂ) + uz z * fderiv ℝ uz z I) * Complex.I_sq
  intro z₁ hz₁
  obtain ⟨ε, hε, hball_sub⟩ := Metric.isOpen_iff.mp isOpen_ball z₁ hz₁
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have h2δ_sub : ball z₁ (2 * δ) ⊆ ball z₀ r := by
    rwa [show 2 * δ = ε by ring]
  obtain ⟨H, hH⟩ := lpath_primitive_hasFDerivAt hδ (hP_cd.mono h2δ_sub) (hQ_cd.mono h2δ_sub)
    (fun z hz ↦ hcurl z (h2δ_sub hz))
  let R : Set ℂ := {z : ℂ | |z.re - z₁.re| < δ ∧ |z.im - z₁.im| < δ}
  have hRo : IsOpen R :=
    (isOpen_lt (continuous_abs.comp (Complex.continuous_re.sub continuous_const))
      continuous_const).inter
    (isOpen_lt (continuous_abs.comp (Complex.continuous_im.sub continuous_const))
      continuous_const)
  have hz₁R : z₁ ∈ R := ⟨by simpa using hδ, by simpa using hδ⟩
  have hR_sub : R ⊆ ball z₀ r := fun z ⟨hx, hy⟩ ↦ h2δ_sub <| by
    rw [Metric.mem_ball, Complex.dist_eq]
    have h1 : z - z₁ = ((z.re - z₁.re : ℝ) : ℂ) + ((z.im - z₁.im : ℝ) : ℂ) * I := by
      apply Complex.ext <;> simp
    rw [h1]
    calc ‖((z.re - z₁.re : ℝ) : ℂ) + ((z.im - z₁.im : ℝ) : ℂ) * I‖
        ≤ ‖((z.re - z₁.re : ℝ) : ℂ)‖ + ‖((z.im - z₁.im : ℝ) : ℂ) * I‖ := norm_add_le _ _
      _ = |z.re - z₁.re| + |z.im - z₁.im| := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs]
      _ < 2 * δ := by linarith
  let G : ℂ → ℂ := fun z ↦ uz z + H z
  have hG_der : ∀ z ∈ R, HasDerivAt G (T z) z := by
    intro z hzR
    have hzB : z ∈ ball z₀ r := hR_sub hzR
    have huz_d : HasFDerivAt uz (fderiv ℝ uz z) z :=
      ((huz_cd z hzB).differentiableAt (by simp)).hasFDerivAt
    have hG_fd := huz_d.add (hH z hzR.1 hzR.2)
    have hG_eq : G = uz + H := rfl
    have hG1 : fderiv ℝ G z 1 = T z := by
      rw [hG_eq, hG_fd.fderiv]; simp [T]
    have hGI : fderiv ℝ G z I = I * fderiv ℝ G z 1 := by
      rw [hG_eq, hG_fd.fderiv]
      simp only [add_apply, ContinuousLinearMap.smulRight_apply,
        Complex.reCLM_apply, Complex.imCLM_apply, Complex.I_re, Complex.I_im,
        Complex.one_re, Complex.one_im, zero_smul, one_smul, zero_add, add_zero]
      have hcr := huz_cr z hzB
      change fderiv ℝ uz z I + (-(I / 2 : ℂ) * (-(ρ z : ℂ) + (uz z) ^ 2)) =
        I * (fderiv ℝ uz z 1 + (1 / 2 : ℂ) * (-(ρ z : ℂ) - (uz z) ^ 2))
      linear_combination -I * hcr + fderiv ℝ uz z I * Complex.I_sq
    rw [← hG1]
    exact hasDerivAt_of_fderiv_I_eq hG_fd.differentiableAt hGI
  have hG_diff : DifferentiableOn ℂ G R := fun z hz ↦
    (hG_der z hz).differentiableAt.differentiableWithinAt
  have hT_eq : EqOn (deriv G) T R := fun z hz ↦ (hG_der z hz).deriv
  have hT_diff : DifferentiableOn ℂ T R := (hG_diff.deriv hRo).congr (fun z hz ↦ (hT_eq hz).symm)
  exact (hT_diff.differentiableAt (hRo.mem_nhds hz₁R)).differentiableWithinAt

/-! ### 3. Full-Radius Power-Series Solver for `y'' + (1/2) T y = 0` -/

private lemma exists_forall_le_of_tendsto_zero {f : ℕ → ℝ}
    (hf : Tendsto f atTop (𝓝 0)) : ∃ B : ℝ, ∀ n : ℕ, f n ≤ B := by
  have h1 : ∀ᶠ n in atTop, f n < 1 := hf.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨N, hN⟩ := eventually_atTop.mp h1
  let S : Finset ℕ := Finset.range (N + 1)
  have hSne : S.Nonempty := ⟨0, by simp [S]⟩
  refine ⟨max 1 (S.sup' hSne f), fun n ↦ ?_⟩
  by_cases hn : n ≤ N
  · exact le_trans (Finset.le_sup' f (Finset.mem_range.mpr (by omega))) (le_max_right _ _)
  · exact le_trans (hN n (by omega)).le (le_max_left _ _)

private def hypOdeCoeff (t : ℕ → ℂ) (a₀ a₁ : ℂ) : ℕ → ℂ
  | 0 => a₀
  | 1 => a₁
  | n + 2 => -(1 / (2 * ((n + 2 : ℂ) * (n + 1 : ℂ)))) *
      ∑ k ∈ Finset.range (n + 1), t k * hypOdeCoeff t a₀ a₁ (n - k)

private lemma hypOdeCoeff_norm_mul_pow_le {t : ℕ → ℂ} {a₀ a₁ : ℂ} {R R₁ M : ℝ}
    (hR : 0 < R) (hRR₁ : R < R₁) (hM : 0 ≤ M) (ht : ∀ k, ‖t k‖ * R₁ ^ k ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, ‖hypOdeCoeff t a₀ a₁ m‖ * R ^ m ≤ C := by
  have hR₁ : 0 < R₁ := lt_trans hR hRR₁
  let q : ℝ := R / R₁
  have hq0 : 0 < q := div_pos hR hR₁
  have hq1 : q < 1 := (div_lt_one hR₁).mpr hRR₁
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  obtain ⟨N, hN⟩ := exists_nat_gt (M * R ^ 2 / (2 * (1 - q)))
  let S : Finset ℕ := Finset.range (N + 2)
  have hSne : S.Nonempty := ⟨0, by simp [S]⟩
  let C : ℝ := S.sup' hSne (fun m ↦ ‖hypOdeCoeff t a₀ a₁ m‖ * R ^ m)
  have hC0 : 0 ≤ C := le_trans (by positivity)
    (Finset.le_sup' (f := fun m ↦ ‖hypOdeCoeff t a₀ a₁ m‖ * R ^ m) (by simp [S] : 0 ∈ S))
  refine ⟨C, hC0, fun m ↦ ?_⟩
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    by_cases hm : m < N + 2
    · exact Finset.le_sup' (f := fun j ↦ ‖hypOdeCoeff t a₀ a₁ j‖ * R ^ j) (Finset.mem_range.mpr hm)
    · obtain ⟨n, rfl⟩ : ∃ n, m = n + 2 := ⟨m - 2, by omega⟩
      have hnN : N ≤ n := by omega
      have hden_pos : (0 : ℝ) < 2 * (((n : ℝ) + 2) * ((n : ℝ) + 1)) := by positivity
      have hfac : ‖-(1 / (2 * (((n : ℂ) + 2) * ((n : ℂ) + 1))))‖ =
          1 / (2 * (((n : ℝ) + 2) * ((n : ℝ) + 1))) := by
        rw [norm_neg, norm_div, norm_one]
        congr 1
        have hcast : (2 * (((n : ℂ) + 2) * ((n : ℂ) + 1))) =
            ((2 * (((n : ℝ) + 2) * ((n : ℝ) + 1)) : ℝ) : ℂ) := by push_cast; ring
        rw [hcast, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
      have hsum_le : ‖∑ k ∈ Finset.range (n + 1), t k * hypOdeCoeff t a₀ a₁ (n - k)‖ * R ^ n ≤
          M * C / (1 - q) := by
        have h1 : ‖∑ k ∈ Finset.range (n + 1), t k * hypOdeCoeff t a₀ a₁ (n - k)‖ ≤
            ∑ k ∈ Finset.range (n + 1), ‖t k‖ * ‖hypOdeCoeff t a₀ a₁ (n - k)‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by rw [norm_mul])
        calc ‖∑ k ∈ Finset.range (n + 1), t k * hypOdeCoeff t a₀ a₁ (n - k)‖ * R ^ n
            ≤ (∑ k ∈ Finset.range (n + 1), ‖t k‖ * ‖hypOdeCoeff t a₀ a₁ (n - k)‖) * R ^ n := by
              gcongr
          _ = ∑ k ∈ Finset.range (n + 1),
                (‖t k‖ * R ^ k) * (‖hypOdeCoeff t a₀ a₁ (n - k)‖ * R ^ (n - k)) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              have hpow : R ^ k * R ^ (n - k) = R ^ n := by rw [← pow_add, Nat.add_sub_of_le hkn]
              calc ‖t k‖ * ‖hypOdeCoeff t a₀ a₁ (n - k)‖ * R ^ n
                  = ‖t k‖ * ‖hypOdeCoeff t a₀ a₁ (n - k)‖ * (R ^ k * R ^ (n - k)) := by rw [hpow]
                _ = (‖t k‖ * R ^ k) * (‖hypOdeCoeff t a₀ a₁ (n - k)‖ * R ^ (n - k)) := by ring
          _ ≤ ∑ k ∈ Finset.range (n + 1), (M * q ^ k) * C := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              have htk : ‖t k‖ * R ^ k ≤ M * q ^ k := by
                have hRpow : R ^ k = R₁ ^ k * q ^ k := by
                  simp only [q, div_pow]; field_simp [(pow_pos hR₁ k).ne']
                rw [hRpow, ← mul_assoc]
                exact mul_le_mul_of_nonneg_right (ht k) (pow_nonneg hq0.le k)
              have hak : ‖hypOdeCoeff t a₀ a₁ (n - k)‖ * R ^ (n - k) ≤ C := ih (n - k) (by omega)
              exact mul_le_mul htk hak (by positivity) (by positivity)
          _ = M * C * ∑ k ∈ Finset.range (n + 1), q ^ k := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ ≤ M * C * (1 / (1 - q)) := by
              gcongr
              rw [geom_sum_eq hq1.ne, one_div]
              have hsub : 1 - q ^ (n + 1) ≤ 1 := by linarith [pow_nonneg hq0.le (n + 1)]
              rw [show (q ^ (n + 1) - 1) / (q - 1) = (1 - q ^ (n + 1)) / (1 - q) by
                field_simp [h1q.ne', (sub_ne_zero.mpr hq1.ne)]; ring,
                inv_eq_one_div]
              exact div_le_div_of_nonneg_right hsub h1q.le
          _ = M * C / (1 - q) := by ring
      have hcoeff_le : M * R ^ 2 / (2 * (((n : ℝ) + 2) * ((n : ℝ) + 1)) * (1 - q)) ≤ 1 := by
        rw [div_le_one (by positivity)]
        have hN_le : M * R ^ 2 ≤ 2 * (1 - q) * (N : ℝ) := by
          have := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * (1 - q))).mp hN
          linarith
        have h1 : (N : ℝ) ≤ ((n : ℝ) + 2) * ((n : ℝ) + 1) := by
          have hnR : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnN
          nlinarith
        nlinarith [h1q]
      calc ‖hypOdeCoeff t a₀ a₁ (n + 2)‖ * R ^ (n + 2)
          = (1 / (2 * (((n : ℝ) + 2) * ((n : ℝ) + 1)))) *
              (‖∑ k ∈ Finset.range (n + 1), t k * hypOdeCoeff t a₀ a₁ (n - k)‖ * R ^ n) *
              R ^ 2 := by
            simp only [hypOdeCoeff, norm_mul, hfac, pow_add]
            ring
        _ ≤ (1 / (2 * (((n : ℝ) + 2) * ((n : ℝ) + 1)))) * (M * C / (1 - q)) * R ^ 2 := by
            gcongr
        _ = (M * R ^ 2 / (2 * (((n : ℝ) + 2) * ((n : ℝ) + 1)) * (1 - q))) * C := by
            field_simp [hden_pos.ne', h1q.ne']
        _ ≤ 1 * C := mul_le_mul_of_nonneg_right hcoeff_le hC0
        _ = C := one_mul C

private lemma powerSeries_hasDerivAt {a : ℕ → ℂ} {z₀ : ℂ} {r : ℝ}
    (hbound : ∀ R : ℝ, 0 < R → R < r → ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, ‖a m‖ * R ^ m ≤ C) :
    (∀ z ∈ ball z₀ r, Summable (fun m : ℕ ↦ ‖a m * (z - z₀) ^ m‖)) ∧
    (∀ z ∈ ball z₀ r,
      HasDerivAt (fun w : ℂ ↦ ∑' m : ℕ, a m * (w - z₀) ^ m)
        (∑' m : ℕ, ((m + 1 : ℂ) * a (m + 1)) * (z - z₀) ^ m) z) ∧
    (∀ R : ℝ, 0 < R → R < r →
      ∃ C' : ℝ, 0 ≤ C' ∧ ∀ m : ℕ, ‖((m + 1 : ℂ) * a (m + 1))‖ * R ^ m ≤ C') := by
  have hbound' : ∀ R : ℝ, 0 < R → R < r →
      ∃ C' : ℝ, 0 ≤ C' ∧ ∀ m : ℕ, ‖((m + 1 : ℂ) * a (m + 1))‖ * R ^ m ≤ C' := by
    intro R hR hRr
    let R₁ : ℝ := (R + r) / 2
    have hRR₁ : R < R₁ := by dsimp only [R₁]; linarith
    have hR₁r : R₁ < r := by dsimp only [R₁]; linarith
    have hR₁ : 0 < R₁ := lt_trans hR hRR₁
    obtain ⟨C, hC0, hC⟩ := hbound R₁ hR₁ hR₁r
    let q : ℝ := R / R₁
    have hq0 : 0 < q := div_pos hR hR₁
    have hq1 : q < 1 := (div_lt_one hR₁).mpr hRR₁
    have hlim : Tendsto (fun m : ℕ ↦ ((m : ℝ) + 1) * q ^ m) atTop (𝓝 0) := by
      have h1 := tendsto_pow_const_mul_const_pow_of_lt_one 1 hq0.le hq1
      have h2 := tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq1
      simpa [pow_one, add_mul] using h1.add h2
    obtain ⟨B, hB⟩ := exists_forall_le_of_tendsto_zero hlim
    refine ⟨C / R₁ * max B 0, by positivity, fun m ↦ ?_⟩
    have h1 : ((m : ℝ) + 1) * q ^ m ≤ max B 0 := le_trans (hB m) (le_max_left _ _)
    have hpow : R ^ m = R₁ ^ m * q ^ m := by
      simp only [q, div_pow]; field_simp [(pow_pos hR₁ m).ne']
    have hnorm : ‖((m + 1 : ℂ) * a (m + 1))‖ = ((m : ℝ) + 1) * ‖a (m + 1)‖ := by
      rw [norm_mul, show ((m : ℂ) + 1) = (((m : ℝ) + 1 : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hCm := hC (m + 1)
    rw [pow_succ, ← mul_assoc] at hCm
    calc ‖((m + 1 : ℂ) * a (m + 1))‖ * R ^ m
        = ((m : ℝ) + 1) * ‖a (m + 1)‖ * (R₁ ^ m * q ^ m) := by rw [hnorm, hpow]
      _ = (‖a (m + 1)‖ * R₁ ^ m * R₁) / R₁ * (((m : ℝ) + 1) * q ^ m) := by
          field_simp [hR₁.ne']
      _ ≤ (C / R₁) * max B 0 := by gcongr
  have hsum_norm : ∀ z ∈ ball z₀ r, Summable (fun m : ℕ ↦ ‖a m * (z - z₀) ^ m‖) := by
    intro z hz
    have hdist : ‖z - z₀‖ < r := by simpa [Metric.mem_ball, Complex.dist_eq] using hz
    let R : ℝ := (‖z - z₀‖ + r) / 2
    have hR_pos : 0 < R := by dsimp only [R]; linarith [norm_nonneg (z - z₀)]
    have hRr : R < r := by dsimp only [R]; linarith
    obtain ⟨C, hC0, hC⟩ := hbound R hR_pos hRr
    let q : ℝ := ‖z - z₀‖ / R
    have hq0 : 0 ≤ q := by positivity
    have hq1 : q < 1 := (div_lt_one hR_pos).mpr (by dsimp only [R]; linarith)
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
      ((summable_geometric_of_lt_one hq0 hq1).mul_left C)
    rw [norm_mul, norm_pow]
    have hpow : ‖z - z₀‖ ^ m = R ^ m * q ^ m := by
      simp only [q, div_pow]; field_simp [(pow_pos hR_pos m).ne']
    rw [hpow, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hC m) (pow_nonneg hq0 m)
  refine ⟨hsum_norm, fun z hz ↦ ?_, hbound'⟩
  have hdist : ‖z - z₀‖ < r := by simpa [Metric.mem_ball, Complex.dist_eq] using hz
  let R : ℝ := (‖z - z₀‖ + r) / 2
  have hR_pos : 0 < R := by dsimp only [R]; linarith [norm_nonneg (z - z₀)]
  have hRr : R < r := by dsimp only [R]; linarith
  let R₁ : ℝ := (R + r) / 2
  have hRR₁ : R < R₁ := by dsimp only [R₁]; linarith
  have hR₁r : R₁ < r := by dsimp only [R₁]; linarith
  have hR₁_pos : 0 < R₁ := lt_trans hR_pos hRR₁
  obtain ⟨C', hC'0, hC'⟩ := hbound' R₁ hR₁_pos hR₁r
  let q : ℝ := R / R₁
  have hq0 : 0 < q := div_pos hR_pos hR₁_pos
  have hq1 : q < 1 := (div_lt_one hR₁_pos).mpr hRR₁
  let u : ℕ → ℝ := fun m ↦ if m = 0 then 0 else C' * q ^ (m - 1)
  have hu_sum : Summable u := by
    refine Summable.of_nonneg_of_le (fun m ↦ by dsimp [u]; split_ifs <;> positivity) (fun m ↦ ?_)
      ((summable_geometric_of_lt_one hq0.le hq1).mul_left (C' / q))
    dsimp [u]
    split_ifs with hm
    · positivity
    · have h1 : q ^ (m - 1) = q ^ m / q := by
        cases m with
        | zero => exact absurd rfl hm
        | succ k => simp [pow_succ, hq0.ne']
      rw [h1]; ring_nf; rfl
  have hderiv := hasDerivAt_tsum_of_isPreconnected (g := fun m w ↦ a m * (w - z₀) ^ m)
    (g' := fun m w ↦ if m = 0 then 0 else (m : ℂ) * a m * (w - z₀) ^ (m - 1)) (y := z)
    hu_sum isOpen_ball (convex_ball z₀ R).isPreconnected
    (fun m w _ ↦ by
      cases m with
      | zero => simpa using hasDerivAt_const w (a 0)
      | succ k =>
        have hd := (((hasDerivAt_id w).sub_const z₀).pow (k + 1)).const_mul (a (k + 1))
        have hd' : HasDerivAt (fun x : ℂ ↦ a (k + 1) * (x - z₀) ^ (k + 1))
            (a (k + 1) * ((k + 1 : ℂ) * (w - z₀) ^ k * 1)) w := by
          simpa using hd
        simpa [mul_left_comm, mul_comm, mul_assoc] using hd')
    (fun m w hw ↦ by
      cases m with
      | zero => simp [u]
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, u, Nat.cast_add, Nat.cast_one]
        have hwk : ‖w - z₀‖ ≤ R := by
          rw [← Complex.dist_eq]; exact (Metric.mem_ball.mp hw).le
        have hpow : R ^ k = R₁ ^ k * q ^ k := by
          simp only [q, div_pow]; field_simp [(pow_pos hR₁_pos k).ne']
        calc ‖((k : ℂ) + 1) * a (k + 1) * (w - z₀) ^ k‖
            = ‖((k + 1 : ℂ) * a (k + 1))‖ * ‖w - z₀‖ ^ k := by rw [norm_mul, norm_pow]
          _ ≤ ‖((k + 1 : ℂ) * a (k + 1))‖ * R ^ k := by gcongr
          _ = (‖((k + 1 : ℂ) * a (k + 1))‖ * R₁ ^ k) * q ^ k := by rw [hpow, ← mul_assoc]
          _ ≤ C' * q ^ k := mul_le_mul_of_nonneg_right (hC' k) (pow_nonneg hq0.le k))
    (Metric.mem_ball_self hR_pos)
    (by
      refine Summable.of_norm ?_
      exact hsum_norm z₀ (Metric.mem_ball_self (lt_trans hR_pos hRr)))
    (by rw [Metric.mem_ball, Complex.dist_eq]; dsimp only [R]; linarith)
  have hshift : (∑' m : ℕ, if m = 0 then (0 : ℂ) else (m : ℂ) * a m * (z - z₀) ^ (m - 1)) =
      ∑' k : ℕ, ((k + 1 : ℂ) * a (k + 1)) * (z - z₀) ^ k := by
    have hsum1 : Summable (fun m : ℕ ↦
        if m = 0 then (0 : ℂ) else (m : ℂ) * a m * (z - z₀) ^ (m - 1)) := by
      refine Summable.of_norm_bounded hu_sum fun m ↦ ?_
      cases m with
      | zero => simp [u]
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, u, Nat.cast_add, Nat.cast_one]
        have hwk : ‖z - z₀‖ ≤ R := by dsimp only [R]; linarith
        have hpow : R ^ k = R₁ ^ k * q ^ k := by
          simp only [q, div_pow]; field_simp [(pow_pos hR₁_pos k).ne']
        calc ‖((k : ℂ) + 1) * a (k + 1) * (z - z₀) ^ k‖
            = ‖((k + 1 : ℂ) * a (k + 1))‖ * ‖z - z₀‖ ^ k := by rw [norm_mul, norm_pow]
          _ ≤ ‖((k + 1 : ℂ) * a (k + 1))‖ * R ^ k := by gcongr
          _ = (‖((k + 1 : ℂ) * a (k + 1))‖ * R₁ ^ k) * q ^ k := by rw [hpow, ← mul_assoc]
          _ ≤ C' * q ^ k := mul_le_mul_of_nonneg_right (hC' k) (pow_nonneg hq0.le k)
    rw [hsum1.tsum_eq_zero_add]
    simp
  rwa [hshift] at hderiv

private lemma exists_holomorphic_ode_basis {T : ℂ → ℂ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hT : DifferentiableOn ℂ T (ball z₀ r)) :
    ∃ y₁ y₂ : ℂ → ℂ,
      DifferentiableOn ℂ y₁ (ball z₀ r) ∧
      DifferentiableOn ℂ y₂ (ball z₀ r) ∧
      y₁ z₀ = 1 ∧ deriv y₁ z₀ = 0 ∧ y₂ z₀ = 0 ∧ deriv y₂ z₀ = 1 ∧
      (∀ z ∈ ball z₀ r, deriv (deriv y₁) z + (1 / 2 : ℂ) * T z * y₁ z = 0) ∧
      (∀ z ∈ ball z₀ r, deriv (deriv y₂) z + (1 / 2 : ℂ) * T z * y₂ z = 0) ∧
      (∀ z ∈ ball z₀ r, y₁ z * deriv y₂ z - deriv y₁ z * y₂ z = 1) := by
  let t : ℕ → ℂ := fun n ↦ (n.factorial : ℂ)⁻¹ * iteratedDeriv n T z₀
  have ht_bound : ∀ R : ℝ, 0 < R → R < r → ∃ M : ℝ, 0 ≤ M ∧ ∀ k : ℕ, ‖t k‖ * R ^ k ≤ M := by
    intro R hR hRr
    have hzR : z₀ + (R : ℂ) ∈ ball z₀ r := by
      rw [Metric.mem_ball, Complex.dist_eq, add_sub_cancel_left, Complex.norm_real,
        Real.norm_of_nonneg hR.le]
      exact hRr
    have hsum := (Complex.hasSum_taylorSeries_on_ball hT hzR).summable
    have hlim : Tendsto (fun k : ℕ ↦ ‖t k‖ * R ^ k) atTop (𝓝 0) := by
      have h0 := (continuous_norm.tendsto 0).comp hsum.tendsto_cofinite_zero
      rw [norm_zero, Nat.cofinite_eq_atTop] at h0
      refine h0.congr fun k ↦ ?_
      simp only [Function.comp_apply, t, add_sub_cancel_left, smul_eq_mul, norm_mul, norm_pow,
        Complex.norm_real, Real.norm_of_nonneg hR.le]
      ring
    obtain ⟨M, hM⟩ := exists_forall_le_of_tendsto_zero hlim
    exact ⟨max M 0, le_max_right _ _, fun k ↦ le_trans (hM k) (le_max_left _ _)⟩
  have hT_eq : ∀ z ∈ ball z₀ r, T z = ∑' k : ℕ, t k * (z - z₀) ^ k := fun z hz ↦
    (Complex.taylorSeries_eq_on_ball' hz hT).symm
  have hT_sum_norm : ∀ z ∈ ball z₀ r, Summable (fun k : ℕ ↦ ‖t k * (z - z₀) ^ k‖) :=
    (powerSeries_hasDerivAt ht_bound).1
  have hsolve : ∀ a₀ a₁ : ℂ, ∃ y : ℂ → ℂ,
      DifferentiableOn ℂ y (ball z₀ r) ∧ y z₀ = a₀ ∧ deriv y z₀ = a₁ ∧
      ∀ z ∈ ball z₀ r, deriv (deriv y) z + (1 / 2 : ℂ) * T z * y z = 0 := by
    intro a₀ a₁
    let a : ℕ → ℂ := hypOdeCoeff t a₀ a₁
    have ha_bound : ∀ R : ℝ, 0 < R → R < r → ∃ C : ℝ, 0 ≤ C ∧ ∀ m : ℕ, ‖a m‖ * R ^ m ≤ C := by
      intro R hR hRr
      let R₁ : ℝ := (R + r) / 2
      obtain ⟨M, hM0, hM⟩ :=
        ht_bound R₁ (by dsimp only [R₁]; linarith) (by dsimp only [R₁]; linarith)
      exact hypOdeCoeff_norm_mul_pow_le hR (by dsimp only [R₁]; linarith) hM0 hM
    obtain ⟨ha_sum, hy_der, ha1_bound⟩ := powerSeries_hasDerivAt ha_bound
    obtain ⟨_, hy1_der, _⟩ := powerSeries_hasDerivAt ha1_bound
    let y : ℂ → ℂ := fun z ↦ ∑' m : ℕ, a m * (z - z₀) ^ m
    refine ⟨y, fun z hz ↦ (hy_der z hz).differentiableAt.differentiableWithinAt, ?_, ?_, ?_⟩
    · simp only [y, sub_self]
      rw [tsum_eq_single 0 (fun m hm ↦ by simp [zero_pow hm])]
      simp [a, hypOdeCoeff]
    · rw [(hy_der z₀ (Metric.mem_ball_self hr)).deriv]
      simp only [sub_self]
      rw [tsum_eq_single 0 (fun m hm ↦ by simp [zero_pow hm])]
      simp [a, hypOdeCoeff]
    · intro z hz
      have hdy_ev : deriv y =ᶠ[𝓝 z]
          fun w ↦ ∑' m : ℕ, ((m + 1 : ℂ) * a (m + 1)) * (w - z₀) ^ m := by
        filter_upwards [isOpen_ball.mem_nhds hz] with w hw
        exact (hy_der w hw).deriv
      have hddy : deriv (deriv y) z =
          ∑' n : ℕ, ((n + 2 : ℂ) * ((n + 1 : ℂ) * a (n + 2))) * (z - z₀) ^ n := by
        rw [hdy_ev.deriv_eq, (hy1_der z hz).deriv]
        congr 1; ext n; push_cast; ring
      have hTy : T z * y z =
          ∑' n : ℕ, (∑ k ∈ Finset.range (n + 1), t k * a (n - k)) * (z - z₀) ^ n := by
        rw [hT_eq z hz]
        have hcp := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm
          (hT_sum_norm z hz) (ha_sum z hz)
        rw [hcp]
        congr 1; ext n
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        have hpow : (z - z₀) ^ k * (z - z₀) ^ (n - k) = (z - z₀) ^ n := by
          rw [← pow_add, Nat.add_sub_of_le hkn]
        calc t k * (z - z₀) ^ k * (a (n - k) * (z - z₀) ^ (n - k))
            = t k * a (n - k) * ((z - z₀) ^ k * (z - z₀) ^ (n - k)) := by ring
          _ = t k * a (n - k) * (z - z₀) ^ n := by rw [hpow]
      have hterm : ∀ n : ℕ,
          ((n + 2 : ℂ) * ((n + 1 : ℂ) * a (n + 2))) * (z - z₀) ^ n =
            -((1 / 2 : ℂ) * ((∑ k ∈ Finset.range (n + 1), t k * a (n - k)) * (z - z₀) ^ n)) := by
        intro n
        have h1 : (n + 2 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero (n + 1))
        have h2 : (n + 1 : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
        simp only [a, hypOdeCoeff]
        field_simp [h1, h2]
      rw [hddy, mul_assoc, hTy, ← tsum_mul_left]
      simp_rw [hterm, tsum_neg, neg_add_cancel]
  obtain ⟨y₁, hy₁_d, hy₁0, hdy₁0, hy₁_ode⟩ := hsolve 1 0
  obtain ⟨y₂, hy₂_d, hy₂0, hdy₂0, hy₂_ode⟩ := hsolve 0 1
  refine ⟨y₁, y₂, hy₁_d, hy₂_d, hy₁0, hdy₁0, hy₂0, hdy₂0, hy₁_ode, hy₂_ode, ?_⟩
  let W : ℂ → ℂ := fun z ↦ y₁ z * deriv y₂ z - deriv y₁ z * y₂ z
  have hW_const : ∀ z ∈ ball z₀ r, W z = W z₀ := by
    intro z hz
    refine Convex.is_const_of_fderivWithin_eq_zero (𝕜 := ℂ) (convex_ball z₀ r) ?_ ?_
      hz (Metric.mem_ball_self hr)
    · have h1 := hy₁_d.mul (hy₂_d.deriv isOpen_ball)
      have h2 := (hy₁_d.deriv isOpen_ball).mul hy₂_d
      exact h1.sub h2
    · intro w hw
      have hd1 := (hy₁_d.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
      have hd2 := (hy₂_d.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
      have hdd1 := ((hy₁_d.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
      have hdd2 := ((hy₂_d.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
      have hW_der : HasDerivAt W 0 w := by
        refine ((hd1.mul hdd2).sub (hdd1.mul hd2)).congr_deriv ?_
        have hode1 := hy₁_ode w hw
        have hode2 := hy₂_ode w hw
        linear_combination y₁ w * hode2 - y₂ w * hode1
      rw [fderivWithin_of_isOpen isOpen_ball hw, hW_der.hasFDerivAt.fderiv]
      ext; simp
  intro z hz
  change W z = 1
  rw [hW_const z hz]; simp [W, hy₁0, hdy₁0, hy₂0, hdy₂0]

/-! ### 4. Local Hyperbolic Developing Map on `ball z₀ r` -/

/-- Every `C²` positive conformal density `ρ` on `ball z₀ r` solving the constant-curvature `-1`
Liouville equation `Δ log ρ = 2 ρ` admits a holomorphic hyperbolic developing map
`f : ℂ → OnePoint ℂ` into `ball 0 1` on the full disk `ball z₀ r`. -/
theorem exists_local_hyperbolic_dev_map {ρ : ℂ → ℝ} {z₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hpos : ∀ z ∈ ball z₀ r, 0 < ρ z)
    (hcd : ∀ z ∈ ball z₀ r, ContDiffAt ℝ 2 (fun w ↦ Real.log (ρ w)) z)
    (hcurv : ∀ z ∈ ball z₀ r,
      TauCeti.RiemannSurface.complexLaplacian (fun w ↦ Real.log (ρ w)) z = 2 * ρ z) :
    ∃ f : ℂ → OnePoint ℂ,
      IsHyperbolicDevMap ρ f (ball z₀ r) ∧
        ∀ z ∈ ball z₀ r, f z ≠ ∞ ∧ ‖OnePoint.affineChart (f z)‖ < 1 := by
  let u : ℂ → ℝ := fun w ↦ Real.log (ρ w)
  let uz : ℂ → ℂ := hypRealDerivZ u
  let T : ℂ → ℂ := fun z ↦ fderiv ℝ uz z 1 + (1 / 2 : ℂ) * (-(ρ z : ℂ) - (uz z) ^ 2)
  have hT : DifferentiableOn ℂ T (ball z₀ r) :=
    differentiableOn_hyperbolicStressTensor hpos hcd hcurv
  obtain ⟨y₁, y₂, hy₁_d, hy₂_d, hy₁0, hdy₁0, hy₂0, hdy₂0, hy₁_ode, hy₂_ode, hW⟩ :=
    exists_holomorphic_ode_basis hr hT
  let h : ℂ → ℝ := fun z ↦ Real.exp (-(u z) / 2)
  let hC : ℂ → ℂ := fun z ↦ (h z : ℂ)
  let hz : ℂ → ℂ := fun z ↦ -(1 / 2 : ℂ) * uz z * hC z
  have hh_pos : ∀ z, 0 < h z := fun z ↦ Real.exp_pos _
  have hh_sq : ∀ z ∈ ball z₀ r, (h z) ^ 2 * ρ z = 1 := fun z hzB ↦ by
    have : (h z) ^ 2 = Real.exp (-(u z)) := by
      simp only [h, sq, ← Real.exp_add]; congr 1; ring
    rw [this, Real.exp_neg, show Real.exp (u z) = ρ z from Real.exp_log (hpos z hzB),
      inv_mul_cancel₀ (hpos z hzB).ne']
  have hhC_cd : ∀ z ∈ ball z₀ r, ContDiffAt ℝ 2 hC z := fun z hzB ↦
    Complex.ofRealCLM.contDiff.contDiffAt.comp z
      (Real.contDiff_exp.contDiffAt.comp z ((hcd z hzB).neg.div_const 2))
  have hhC_fd : ∀ z ∈ ball z₀ r, ∀ v : ℂ,
      fderiv ℝ hC z v = -(1 / 2 : ℂ) * (fderiv ℝ u z v : ℂ) * hC z := fun z hzB v ↦ by
    have hu_d := (hcd z hzB).differentiableAt (by simp)
    have h1 : HasFDerivAt (fun w ↦ -(u w) / 2) ((-(1 / 2 : ℝ)) • fderiv ℝ u z) z := by
      have h1' := (hu_d.hasFDerivAt.neg).const_smul (1 / 2 : ℝ)
      have hfun : ((1 / 2 : ℝ) • -u) = fun w ↦ -(u w) / 2 :=
        funext fun w ↦ by simp [div_eq_mul_inv, mul_comm]
      change HasFDerivAt ((1 / 2 : ℝ) • -u) _ z at h1'
      rw [hfun, smul_neg, ← _root_.neg_smul] at h1'
      exact h1'
    have h2 := Complex.ofRealCLM.hasFDerivAt.comp z
      ((Real.hasDerivAt_exp (-(u z) / 2)).comp_hasFDerivAt z h1)
    change fderiv ℝ (Complex.ofRealCLM ∘ Real.exp ∘ fun w ↦ -(u w) / 2) z v = _
    rw [h2.fderiv]; simp [hC, h]; ring
  have huz_cd : ∀ z ∈ ball z₀ r, ContDiffAt ℝ 1 uz z := fun z hzB ↦
    (fderiv_hypRealDerivZ_cr (hcd z hzB)).1
  have huz_cr : ∀ z ∈ ball z₀ r, fderiv ℝ uz z 1 + I * fderiv ℝ uz z I = (ρ z : ℂ) :=
    fun z hzB ↦ by
      have h1 := (fderiv_hypRealDerivZ_cr (hcd z hzB)).2
      rw [hcurv z hzB] at h1; push_cast at h1 ⊢; linear_combination h1
  have hhz_cd : ∀ z ∈ ball z₀ r, ContDiffAt ℝ 1 hz z := fun z hzB ↦
    (contDiffAt_const.mul (huz_cd z hzB)).mul ((hhC_cd z hzB).of_le (by norm_num))
  have hhC_dz : ∀ z ∈ ball z₀ r, fderiv ℝ hC z 1 - I * fderiv ℝ hC z I = 2 * hz z :=
    fun z hzB ↦ by
      rw [hhC_fd z hzB 1, hhC_fd z hzB I]; simp only [hz, uz, hypRealDerivZ]; ring
  have hhz_fd : ∀ z ∈ ball z₀ r, ∀ v : ℂ,
      fderiv ℝ hz z v =
        -(1 / 2 : ℂ) * fderiv ℝ uz z v * hC z +
          (1 / 4 : ℂ) * uz z * (fderiv ℝ u z v : ℂ) * hC z := fun z hzB v ↦ by
    have d1 := ((huz_cd z hzB).differentiableAt (by simp)).hasFDerivAt.const_mul (-(1 / 2 : ℂ))
    have d2 := ((hhC_cd z hzB).differentiableAt (by simp)).hasFDerivAt
    change fderiv ℝ ((fun y ↦ -(1 / 2 : ℂ) * uz y) * hC) z v = _
    rw [(d1.mul d2).fderiv]
    simp [smul_eq_mul, hhC_fd z hzB v]
    ring
  have hhz_dz : ∀ z ∈ ball z₀ r, fderiv ℝ hz z 1 - I * fderiv ℝ hz z I = -T z * hC z :=
    fun z hzB ↦ by
      rw [hhz_fd z hzB 1, hhz_fd z hzB I]
      have hcr := huz_cr z hzB
      have huz_def : (fderiv ℝ u z 1 : ℂ) - I * (fderiv ℝ u z I : ℂ) = 2 * uz z := by
        simp only [uz, hypRealDerivZ]; ring
      change _ = -(fderiv ℝ uz z 1 + (1 / 2 : ℂ) * (-(ρ z : ℂ) - uz z ^ 2)) * hC z
      linear_combination (1 / 2 : ℂ) * hC z * hcr + (1 / 4 : ℂ) * uz z * hC z * huz_def
  have hhz_dzbar : ∀ z ∈ ball z₀ r,
      fderiv ℝ hz z 1 + I * fderiv ℝ hz z I =
        (1 / 2 : ℂ) * (-(ρ z : ℂ) + ((‖uz z‖ ^ 2 : ℝ) : ℂ)) * hC z := fun z hzB ↦ by
    rw [hhz_fd z hzB 1, hhz_fd z hzB I]
    have hcr := huz_cr z hzB
    have hprod : uz z * ((fderiv ℝ u z 1 : ℂ) + I * (fderiv ℝ u z I : ℂ)) =
        2 * ((‖uz z‖ ^ 2 : ℝ) : ℂ) := by
      have hconj : (starRingEnd ℂ) (uz z) =
          (1 / 2 : ℂ) * ((fderiv ℝ u z 1 : ℂ) + I * (fderiv ℝ u z I : ℂ)) := by
        simp [uz, hypRealDerivZ, map_ofNat]
      have hmc := Complex.mul_conj (uz z)
      rw [Complex.normSq_eq_norm_sq] at hmc
      change uz z * _ = _
      linear_combination 2 * hmc - 2 * uz z * hconj
    linear_combination -(1 / 2 : ℂ) * hC z * hcr + (1 / 4 : ℂ) * hC z * hprod
  let α : ℂ → ℂ := fun z ↦ hC z * deriv y₂ z - hz z * y₂ z
  let β : ℂ → ℂ := fun z ↦ hz z * y₁ z - hC z * deriv y₁ z
  have hanti : ∀ (y : ℂ → ℂ), DifferentiableOn ℂ y (ball z₀ r) →
      (∀ z ∈ ball z₀ r, deriv (deriv y) z + (1 / 2 : ℂ) * T z * y z = 0) →
      ∀ z ∈ ball z₀ r,
        DifferentiableAt ℝ (fun w ↦ hC w * deriv y w - hz w * y w) z ∧
        fderiv ℝ (fun w ↦ hC w * deriv y w - hz w * y w) z I =
          -I * fderiv ℝ (fun w ↦ hC w * deriv y w - hz w * y w) z 1 := by
    intro y hy_d hy_ode z hzB
    have hy1 := hy_d.differentiableAt (isOpen_ball.mem_nhds hzB)
    have hy2 := (hy_d.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hzB)
    have hh1 := ((hhC_cd z hzB).differentiableAt (by simp)).hasFDerivAt
    have hhz1 := ((hhz_cd z hzB).differentiableAt (by simp)).hasFDerivAt
    have hdy_r := hy1.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have hddy_r := hy2.hasDerivAt.hasFDerivAt.restrictScalars ℝ
    have htot := (hh1.mul hddy_r).sub (hhz1.mul hdy_r)
    refine ⟨htot.differentiableAt, ?_⟩
    have hval (v : ℂ) : fderiv ℝ (fun w ↦ hC w * deriv y w - hz w * y w) z v =
        fderiv ℝ hC z v * deriv y z + hC z * (v * deriv (deriv y) z) -
          (fderiv ℝ hz z v * y z + hz z * (v * deriv y z)) := by
      change fderiv ℝ (hC * deriv y - hz * y) z v = _
      rw [htot.fderiv]; simp [smul_eq_mul]; ring
    rw [hval I, hval 1]
    have h1 := hhC_dz z hzB
    have h2 := hhz_dz z hzB
    have h3 := hy_ode z hzB
    linear_combination I * deriv y z * h1 - I * y z * h2 + 2 * I * hC z * h3 +
      (fderiv ℝ hC z I * deriv y z - fderiv ℝ hz z I * y z) * Complex.I_sq
  let p₁ : ℂ → ℂ := fun z ↦ star (α z)
  let p₂ : ℂ → ℂ := fun z ↦ star (β z)
  have hp₁_d : DifferentiableOn ℂ p₁ (ball z₀ r) := fun z hzB ↦
    (hasDerivAt_star_of_fderiv_I_eq (hanti y₂ hy₂_d hy₂_ode z hzB).1
      (hanti y₂ hy₂_d hy₂_ode z hzB).2).differentiableAt.differentiableWithinAt
  have hp₂_d : DifferentiableOn ℂ p₂ (ball z₀ r) := fun z hzB ↦ by
    have h := hanti y₁ hy₁_d hy₁_ode z hzB
    have hβ_eq : β = fun w ↦ -(hC w * deriv y₁ w - hz w * y₁ w) := funext fun w ↦ by simp [β]
    have hneg : HasFDerivAt β (-(fderiv ℝ (fun w ↦ hC w * deriv y₁ w - hz w * y₁ w) z)) z := by
      rw [hβ_eq]; exact h.1.hasFDerivAt.neg
    have hCR : fderiv ℝ β z I = -I * fderiv ℝ β z 1 := by
      rw [hneg.fderiv]; simp [h.2]
    exact (hasDerivAt_star_of_fderiv_I_eq hneg.differentiableAt hCR).differentiableAt
      |>.differentiableWithinAt
  have hhC_rep : ∀ z ∈ ball z₀ r, hC z = star (y₁ z) * p₁ z + star (y₂ z) * p₂ z := fun z hzB ↦ by
    have h1 : y₁ z * α z + y₂ z * β z = hC z := by
      simp only [α, β]; linear_combination hC z * hW z hzB
    have h2 := congrArg star h1
    rw [star_add, star_mul, star_mul, mul_comm (star (α z)), mul_comm (star (β z))] at h2
    have hreal : star (hC z) = hC z := by simp [hC]
    rw [hreal] at h2
    exact h2.symm
  have hdz_anti_hol : ∀ (y p : ℂ → ℂ), DifferentiableOn ℂ y (ball z₀ r) →
      DifferentiableOn ℂ p (ball z₀ r) → ∀ z ∈ ball z₀ r,
      fderiv ℝ (fun w ↦ star (y w) * p w) z 1 - I * fderiv ℝ (fun w ↦ star (y w) * p w) z I =
        2 * (star (y z) * deriv p z) := by
    intro y p hy hp z hzB
    have hyd := (hy.differentiableAt (isOpen_ball.mem_nhds hzB)).hasDerivAt.hasFDerivAt
      |>.restrictScalars ℝ
    have hst := Complex.conjCLE.hasFDerivAt.comp z hyd
    have hpd := (hp.differentiableAt (isOpen_ball.mem_nhds hzB)).hasDerivAt.hasFDerivAt
      |>.restrictScalars ℝ
    have hval (v : ℂ) : fderiv ℝ (fun w ↦ star (y w) * p w) z v =
        star (y z) * (v * deriv p z) + p z * star (v * deriv y z) := by
      change fderiv ℝ (⇑Complex.conjCLE ∘ y * p) z v = _
      rw [(hst.mul hpd).fderiv]
      simp [smul_eq_mul]
    rw [hval 1, hval I]
    simp only [one_mul, Complex.star_def, map_mul, Complex.conj_I]
    linear_combination (p z * (starRingEnd ℂ) (deriv y z) -
      (starRingEnd ℂ) (y z) * deriv p z) * Complex.I_sq
  have hdzbar_anti_hol : ∀ (y p : ℂ → ℂ), DifferentiableOn ℂ y (ball z₀ r) →
      DifferentiableOn ℂ p (ball z₀ r) → ∀ z ∈ ball z₀ r,
      fderiv ℝ (fun w ↦ star (y w) * p w) z 1 + I * fderiv ℝ (fun w ↦ star (y w) * p w) z I =
        2 * (star (deriv y z) * p z) := by
    intro y p hy hp z hzB
    have hyd := (hy.differentiableAt (isOpen_ball.mem_nhds hzB)).hasDerivAt.hasFDerivAt
      |>.restrictScalars ℝ
    have hst := Complex.conjCLE.hasFDerivAt.comp z hyd
    have hpd := (hp.differentiableAt (isOpen_ball.mem_nhds hzB)).hasDerivAt.hasFDerivAt
      |>.restrictScalars ℝ
    have hval (v : ℂ) : fderiv ℝ (fun w ↦ star (y w) * p w) z v =
        star (y z) * (v * deriv p z) + p z * star (v * deriv y z) := by
      change fderiv ℝ (⇑Complex.conjCLE ∘ y * p) z v = _
      rw [(hst.mul hpd).fderiv]
      simp [smul_eq_mul]
    rw [hval 1, hval I]
    simp only [one_mul, Complex.star_def, map_mul, Complex.conj_I]
    linear_combination ((starRingEnd ℂ) (y z) * deriv p z -
      p z * (starRingEnd ℂ) (deriv y z)) * Complex.I_sq
  have hhz_rep : ∀ z ∈ ball z₀ r, hz z = star (y₁ z) * deriv p₁ z + star (y₂ z) * deriv p₂ z := by
    intro z hzB
    have hev : hC =ᶠ[𝓝 z] fun w ↦ star (y₁ w) * p₁ w + star (y₂ w) * p₂ w := by
      filter_upwards [isOpen_ball.mem_nhds hzB] with w hw
      exact hhC_rep w hw
    have hd1 : DifferentiableAt ℝ (fun w ↦ star (y₁ w) * p₁ w) z :=
      (Complex.conjCLE.differentiableAt.comp z
        ((hy₁_d.differentiableAt (isOpen_ball.mem_nhds hzB)).restrictScalars ℝ)).mul
        ((hp₁_d.differentiableAt (isOpen_ball.mem_nhds hzB)).restrictScalars ℝ)
    have hd2 : DifferentiableAt ℝ (fun w ↦ star (y₂ w) * p₂ w) z :=
      (Complex.conjCLE.differentiableAt.comp z
        ((hy₂_d.differentiableAt (isOpen_ball.mem_nhds hzB)).restrictScalars ℝ)).mul
        ((hp₂_d.differentiableAt (isOpen_ball.mem_nhds hzB)).restrictScalars ℝ)
    have hsum := hev.fderiv_eq.trans (fderiv_add hd1 hd2)
    have h1 := hhC_dz z hzB
    rw [hsum] at h1
    simp only [add_apply] at h1
    have ha1 := hdz_anti_hol y₁ p₁ hy₁_d hp₁_d z hzB
    have ha2 := hdz_anti_hol y₂ p₂ hy₂_d hp₂_d z hzB
    have h2 : 2 * hz z = 2 * (star (y₁ z) * deriv p₁ z + star (y₂ z) * deriv p₂ z) := by
      linear_combination -h1 + ha1 + ha2
    exact mul_left_cancel₀ two_ne_zero h2
  let q₁ : ℂ → ℂ := fun z ↦ deriv (deriv p₁) z + (1 / 2 : ℂ) * T z * p₁ z
  let q₂ : ℂ → ℂ := fun z ↦ deriv (deriv p₂) z + (1 / 2 : ℂ) * T z * p₂ z
  have hq₁_d : DifferentiableOn ℂ q₁ (ball z₀ r) :=
    ((hp₁_d.deriv isOpen_ball).deriv isOpen_ball).add
      (((differentiableOn_const _).mul hT).mul hp₁_d)
  have hq₂_d : DifferentiableOn ℂ q₂ (ball z₀ r) :=
    ((hp₂_d.deriv isOpen_ball).deriv isOpen_ball).add
      (((differentiableOn_const _).mul hT).mul hp₂_d)
  have hlin0 : ∀ z ∈ ball z₀ r, star (y₁ z) * q₁ z + star (y₂ z) * q₂ z = 0 := by
    intro z hzB
    have hev : hz =ᶠ[𝓝 z] fun w ↦ star (y₁ w) * deriv p₁ w + star (y₂ w) * deriv p₂ w := by
      filter_upwards [isOpen_ball.mem_nhds hzB] with w hw
      exact hhz_rep w hw
    have hd1 : DifferentiableAt ℝ (fun w ↦ star (y₁ w) * deriv p₁ w) z :=
      (Complex.conjCLE.differentiableAt.comp z
        ((hy₁_d.differentiableAt (isOpen_ball.mem_nhds hzB)).restrictScalars ℝ)).mul
        (((hp₁_d.deriv isOpen_ball).differentiableAt
          (isOpen_ball.mem_nhds hzB)).restrictScalars ℝ)
    have hd2 : DifferentiableAt ℝ (fun w ↦ star (y₂ w) * deriv p₂ w) z :=
      (Complex.conjCLE.differentiableAt.comp z
        ((hy₂_d.differentiableAt (isOpen_ball.mem_nhds hzB)).restrictScalars ℝ)).mul
        (((hp₂_d.deriv isOpen_ball).differentiableAt
          (isOpen_ball.mem_nhds hzB)).restrictScalars ℝ)
    have hsum := hev.fderiv_eq.trans (fderiv_add hd1 hd2)
    have h1 := hhz_dz z hzB
    rw [hsum] at h1
    simp only [add_apply] at h1
    have ha1 := hdz_anti_hol y₁ (deriv p₁) hy₁_d (hp₁_d.deriv isOpen_ball) z hzB
    have ha2 := hdz_anti_hol y₂ (deriv p₂) hy₂_d (hp₂_d.deriv isOpen_ball) z hzB
    have hrep := hhC_rep z hzB
    have h2 : 2 * (star (y₁ z) * q₁ z + star (y₂ z) * q₂ z) = 0 := by
      simp only [q₁, q₂]; linear_combination -ha1 - ha2 + h1 - T z * hrep
    exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  have hq_zero : ∀ z ∈ ball z₀ r, q₁ z = 0 ∧ q₂ z = 0 := by
    intro z hzB
    have hev : (fun w ↦ star (y₁ w) * q₁ w + star (y₂ w) * q₂ w) =ᶠ[𝓝 z] fun _ ↦ (0 : ℂ) := by
      filter_upwards [isOpen_ball.mem_nhds hzB] with w hw
      exact hlin0 w hw
    have hd1 : DifferentiableAt ℝ (fun w ↦ star (y₁ w) * q₁ w) z :=
      (Complex.conjCLE.differentiableAt.comp z
        ((hy₁_d.differentiableAt (isOpen_ball.mem_nhds hzB)).restrictScalars ℝ)).mul
        ((hq₁_d.differentiableAt (isOpen_ball.mem_nhds hzB)).restrictScalars ℝ)
    have hd2 : DifferentiableAt ℝ (fun w ↦ star (y₂ w) * q₂ w) z :=
      (Complex.conjCLE.differentiableAt.comp z
        ((hy₂_d.differentiableAt (isOpen_ball.mem_nhds hzB)).restrictScalars ℝ)).mul
        ((hq₂_d.differentiableAt (isOpen_ball.mem_nhds hzB)).restrictScalars ℝ)
    have h0 : fderiv ℝ (fun w ↦ star (y₁ w) * q₁ w) z +
        fderiv ℝ (fun w ↦ star (y₂ w) * q₂ w) z = 0 := by
      have hadd : (fun w ↦ star (y₁ w) * q₁ w + star (y₂ w) * q₂ w) =
          (fun w ↦ star (y₁ w) * q₁ w) + fun w ↦ star (y₂ w) * q₂ w := rfl
      rw [← fderiv_add hd1 hd2, ← hadd, hev.fderiv_eq, fderiv_const_apply]
    have h01 : fderiv ℝ (fun w ↦ star (y₁ w) * q₁ w) z 1 +
        fderiv ℝ (fun w ↦ star (y₂ w) * q₂ w) z 1 = 0 := by
      simpa using congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L 1) h0
    have h0I : fderiv ℝ (fun w ↦ star (y₁ w) * q₁ w) z I +
        fderiv ℝ (fun w ↦ star (y₂ w) * q₂ w) z I = 0 := by
      simpa using congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L I) h0
    have hb1 := hdzbar_anti_hol y₁ q₁ hy₁_d hq₁_d z hzB
    have hb2 := hdzbar_anti_hol y₂ q₂ hy₂_d hq₂_d z hzB
    have hlin1 : star (deriv y₁ z) * q₁ z + star (deriv y₂ z) * q₂ z = 0 := by
      have h2 : 2 * (star (deriv y₁ z) * q₁ z + star (deriv y₂ z) * q₂ z) = 0 := by
        linear_combination -hb1 - hb2 + h01 + I * h0I
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    have hWs : star (y₁ z) * star (deriv y₂ z) - star (deriv y₁ z) * star (y₂ z) = 1 := by
      have := congrArg star (hW z hzB); simpa [map_sub, map_mul] using this
    have hlin_z := hlin0 z hzB
    exact ⟨by linear_combination star (deriv y₂ z) * hlin_z - star (y₂ z) * hlin1 - q₁ z * hWs,
      by linear_combination -star (deriv y₁ z) * hlin_z + star (y₁ z) * hlin1 - q₂ z * hWs⟩
  have hspan : ∀ (p : ℂ → ℂ), DifferentiableOn ℂ p (ball z₀ r) →
      (∀ z ∈ ball z₀ r, deriv (deriv p) z + (1 / 2 : ℂ) * T z * p z = 0) →
      ∀ z ∈ ball z₀ r, p z = p z₀ * y₁ z + deriv p z₀ * y₂ z := by
    intro p hp hp_ode z hzB
    have hconst (y : ℂ → ℂ) (hy : DifferentiableOn ℂ y (ball z₀ r))
        (hy_ode : ∀ w ∈ ball z₀ r, deriv (deriv y) w + (1 / 2 : ℂ) * T w * y w = 0) :
        p z * deriv y z - deriv p z * y z = p z₀ * deriv y z₀ - deriv p z₀ * y z₀ := by
      refine Convex.is_const_of_fderivWithin_eq_zero (convex_ball z₀ r)
        ((hp.mul (hy.deriv isOpen_ball)).sub ((hp.deriv isOpen_ball).mul hy))
        (fun w hw ↦ ?_) hzB (Metric.mem_ball_self hr)
      have hdp := (hp.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
      have hddp := ((hp.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
      have hdy := (hy.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
      have hddy := ((hy.deriv isOpen_ball).differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt
      have h0 : HasDerivAt (fun t ↦ p t * deriv y t - deriv p t * y t) 0 w := by
        refine ((hdp.mul hddy).sub (hddp.mul hdy)).congr_deriv ?_
        linear_combination p w * hy_ode w hw - y w * hp_ode w hw
      rw [fderivWithin_of_isOpen isOpen_ball hw]
      change fderiv ℂ (fun t ↦ p t * deriv y t - deriv p t * y t) w = 0
      rw [h0.hasFDerivAt.fderiv]
      ext; simp
    have hc1 := hconst y₂ hy₂_d hy₂_ode
    have hc2 := hconst y₁ hy₁_d hy₁_ode
    rw [hy₂0, hdy₂0] at hc1
    rw [hy₁0, hdy₁0] at hc2
    linear_combination y₁ z * hc1 - y₂ z * hc2 - p z * hW z hzB
  have hp₁_eq : ∀ z ∈ ball z₀ r, p₁ z = p₁ z₀ * y₁ z + deriv p₁ z₀ * y₂ z :=
    hspan p₁ hp₁_d (fun z hz ↦ (hq_zero z hz).1)
  have hp₂_eq : ∀ z ∈ ball z₀ r, p₂ z = p₂ z₀ * y₁ z + deriv p₂ z₀ * y₂ z :=
    hspan p₂ hp₂_d (fun z hz ↦ (hq_zero z hz).2)
  have hz₀B : z₀ ∈ ball z₀ r := Metric.mem_ball_self hr
  have hp₁0 : p₁ z₀ = hC z₀ := by
    have := hhC_rep z₀ hz₀B; rw [hy₁0, hy₂0] at this; simpa using this.symm
  have hdp₁0 : deriv p₁ z₀ = hz z₀ := by
    have := hhz_rep z₀ hz₀B; rw [hy₁0, hy₂0] at this; simpa using this.symm
  have hp₂0 : p₂ z₀ = star (hz z₀) := by
    simp [p₂, β, hy₁0, hdy₁0]
  have hdp₂0 : deriv p₂ z₀ = (1 / 4 : ℂ) * (-(ρ z₀ : ℂ) + ((‖uz z₀‖ ^ 2 : ℝ) : ℂ)) * hC z₀ := by
    have hev : hz =ᶠ[𝓝 z₀] fun w ↦ star (y₁ w) * deriv p₁ w + star (y₂ w) * deriv p₂ w := by
      filter_upwards [isOpen_ball.mem_nhds hz₀B] with w hw
      exact hhz_rep w hw
    have hd1 : DifferentiableAt ℝ (fun w ↦ star (y₁ w) * deriv p₁ w) z₀ :=
      (Complex.conjCLE.differentiableAt.comp z₀
        ((hy₁_d.differentiableAt (isOpen_ball.mem_nhds hz₀B)).restrictScalars ℝ)).mul
        (((hp₁_d.deriv isOpen_ball).differentiableAt
          (isOpen_ball.mem_nhds hz₀B)).restrictScalars ℝ)
    have hd2 : DifferentiableAt ℝ (fun w ↦ star (y₂ w) * deriv p₂ w) z₀ :=
      (Complex.conjCLE.differentiableAt.comp z₀
        ((hy₂_d.differentiableAt (isOpen_ball.mem_nhds hz₀B)).restrictScalars ℝ)).mul
        (((hp₂_d.deriv isOpen_ball).differentiableAt
          (isOpen_ball.mem_nhds hz₀B)).restrictScalars ℝ)
    have hsum := hev.fderiv_eq.trans (fderiv_add hd1 hd2)
    have h1 := hhz_dzbar z₀ hz₀B
    rw [hsum] at h1
    simp only [add_apply] at h1
    have hb1 := hdzbar_anti_hol y₁ (deriv p₁) hy₁_d (hp₁_d.deriv isOpen_ball) z₀ hz₀B
    have hb2 := hdzbar_anti_hol y₂ (deriv p₂) hy₂_d (hp₂_d.deriv isOpen_ball) z₀ hz₀B
    rw [hdy₁0] at hb1
    rw [hdy₂0] at hb2
    simp only [star_zero, zero_mul, star_one, one_mul] at hb1 hb2
    have h2 : 2 * deriv p₂ z₀ =
        (1 / 2 : ℂ) * (-(ρ z₀ : ℂ) + ((‖uz z₀‖ ^ 2 : ℝ) : ℂ)) * hC z₀ := by
      linear_combination -hb1 - hb2 + h1
    linear_combination (1 / 2 : ℂ) * h2
  -- Lorentzian Cholesky factorization: `2 hC z = ‖a y₁ + b y₂‖² - ‖d y₂‖²` with `a d = 1`.
  let A_r : ℝ := h z₀
  have hA_pos : 0 < A_r := hh_pos z₀
  let a_r : ℝ := Real.sqrt (2 * A_r)
  have ha_pos : 0 < a_r := Real.sqrt_pos.mpr (by positivity)
  have ha_sq : a_r ^ 2 = 2 * A_r := Real.sq_sqrt (by positivity)
  let B_c : ℂ := hz z₀
  let b_c : ℂ := 2 * B_c / (a_r : ℂ)
  let d_r : ℝ := 1 / a_r
  have hd_pos : 0 < d_r := one_div_pos.mpr ha_pos
  have had : a_r * d_r = 1 := mul_one_div_cancel ha_pos.ne'
  let D_r : ℝ := (1 / 4 : ℝ) * (-ρ z₀ + ‖uz z₀‖ ^ 2) * A_r
  have hD_eq : deriv p₂ z₀ = (D_r : ℂ) := by
    rw [hdp₂0]; simp only [D_r, hC, A_r]; push_cast; ring
  have hBD : ‖b_c‖ ^ 2 - d_r ^ 2 = 2 * D_r := by
    have hB_norm : ‖B_c‖ ^ 2 = (1 / 4 : ℝ) * ‖uz z₀‖ ^ 2 * A_r ^ 2 := by
      simp only [B_c, hz, hC, A_r, norm_mul, norm_neg, Complex.norm_real,
        Real.norm_of_nonneg hA_pos.le, mul_pow]
      have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
      rw [this]; ring
    have hbc_norm : ‖b_c‖ ^ 2 = 4 * ‖B_c‖ ^ 2 / (2 * A_r) := by
      simp only [b_c, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha_pos.le,
        Complex.norm_ofNat, div_pow, mul_pow, ha_sq]
      norm_num
    have hd_sq : d_r ^ 2 = 1 / (2 * A_r) := by simp only [d_r, div_pow, one_pow, ha_sq]
    have hA_inv : A_r ^ 2 * ρ z₀ = 1 := hh_sq z₀ hz₀B
    rw [hbc_norm, hd_sq, hB_norm]
    simp only [D_r]
    field_simp [hA_pos.ne']
    nlinarith [hA_inv]
  let z₁ : ℂ → ℂ := fun z ↦ (a_r : ℂ) * y₁ z + b_c * y₂ z
  let z₂ : ℂ → ℂ := fun z ↦ (d_r : ℂ) * y₂ z
  have hz₁_d : DifferentiableOn ℂ z₁ (ball z₀ r) :=
    ((differentiableOn_const _).mul hy₁_d).add ((differentiableOn_const _).mul hy₂_d)
  have hz₂_d : DifferentiableOn ℂ z₂ (ball z₀ r) := (differentiableOn_const _).mul hy₂_d
  have hz_W : ∀ z ∈ ball z₀ r, z₁ z * deriv z₂ z - deriv z₁ z * z₂ z = 1 := by
    intro z hzB
    have hdy₁ := (hy₁_d.differentiableAt (isOpen_ball.mem_nhds hzB)).hasDerivAt
    have hdy₂ := (hy₂_d.differentiableAt (isOpen_ball.mem_nhds hzB)).hasDerivAt
    have hdz₁ : deriv z₁ z = (a_r : ℂ) * deriv y₁ z + b_c * deriv y₂ z :=
      ((hdy₁.const_mul (a_r : ℂ)).add (hdy₂.const_mul b_c)).deriv
    have hdz₂ : deriv z₂ z = (d_r : ℂ) * deriv y₂ z := (hdy₂.const_mul (d_r : ℂ)).deriv
    have hadC : (a_r : ℂ) * (d_r : ℂ) = 1 := by exact_mod_cast had
    rw [hdz₁, hdz₂]; simp only [z₁, z₂]
    linear_combination (a_r : ℂ) * (d_r : ℂ) * hW z hzB + hadC
  have hz_norm : ∀ z ∈ ball z₀ r, ‖z₁ z‖ ^ 2 - ‖z₂ z‖ ^ 2 = 2 * h z := by
    intro z hzB
    have hC_eq : ((‖z₁ z‖ ^ 2 - ‖z₂ z‖ ^ 2 : ℝ) : ℂ) = 2 * hC z := by
      have hn1 : ((‖z₁ z‖ ^ 2 : ℝ) : ℂ) = star (z₁ z) * z₁ z := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hn2 : ((‖z₂ z‖ ^ 2 : ℝ) : ℂ) = star (z₂ z) * z₂ z := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have ha_sqC : (a_r : ℂ) * (a_r : ℂ) = 2 * hC z₀ := by
        have : (a_r : ℂ) ^ 2 = 2 * (A_r : ℂ) := by exact_mod_cast ha_sq
        simpa [sq, hC, A_r] using this
      have habC : (a_r : ℂ) * b_c = 2 * hz z₀ := by
        simp only [b_c, B_c]
        field_simp [(by exact_mod_cast ha_pos.ne' : (a_r : ℂ) ≠ 0)]
      have habC' : (a_r : ℂ) * (starRingEnd ℂ) b_c = 2 * (starRingEnd ℂ) (hz z₀) := by
        have := congrArg (starRingEnd ℂ) habC
        simpa [map_mul, map_ofNat] using this
      have hbdC : (starRingEnd ℂ) b_c * b_c - (d_r : ℂ) * (d_r : ℂ) = 2 * (D_r : ℂ) := by
        have h1 : (starRingEnd ℂ) b_c * b_c = ((‖b_c‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [h1]
        have : ((‖b_c‖ ^ 2 - d_r ^ 2 : ℝ) : ℂ) = ((2 * D_r : ℝ) : ℂ) := by exact_mod_cast hBD
        rw [Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_mul] at this
        push_cast at this ⊢; linear_combination this
      rw [Complex.ofReal_sub, hn1, hn2, hhC_rep z hzB, hp₁_eq z hzB, hp₂_eq z hzB,
        hp₁0, hdp₁0, hp₂0, hD_eq]
      simp only [z₁, z₂, map_add, map_mul, Complex.star_def, Complex.conj_ofReal]
      change (((a_r : ℂ) * (starRingEnd ℂ) (y₁ z) +
          (starRingEnd ℂ) b_c * (starRingEnd ℂ) (y₂ z)) *
          ((a_r : ℂ) * y₁ z + b_c * y₂ z)) -
          ((d_r : ℂ) * (starRingEnd ℂ) (y₂ z)) * ((d_r : ℂ) * y₂ z) = _
      linear_combination (starRingEnd ℂ) (y₁ z) * y₁ z * ha_sqC +
        (starRingEnd ℂ) (y₁ z) * y₂ z * habC +
        (starRingEnd ℂ) (y₂ z) * y₁ z * habC' +
        (starRingEnd ℂ) (y₂ z) * y₂ z * hbdC
    exact Complex.ofReal_injective (by simpa [hC] using hC_eq)
  have hz₁_ne : ∀ z ∈ ball z₀ r, z₁ z ≠ 0 := by
    intro z hzB h0
    have hn := hz_norm z hzB
    rw [h0, norm_zero, zero_pow two_ne_zero, zero_sub] at hn
    linarith [hh_pos z, sq_nonneg ‖z₂ z‖]
  have hquot_lt_one : ∀ z ∈ ball z₀ r, ‖z₂ z / z₁ z‖ < 1 := by
    intro z hzB
    have hn := hz_norm z hzB
    have h1_pos : 0 < ‖z₁ z‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hz₁_ne z hzB))
    rw [norm_div]
    have hsq : (‖z₂ z‖ / ‖z₁ z‖) ^ 2 < 1 := by
      rw [div_pow, div_lt_one h1_pos]; linarith [hh_pos z]
    nlinarith [norm_nonneg (z₂ z), norm_nonneg (z₁ z)]
  let f : ℂ → OnePoint ℂ := fun z ↦ ((z₂ z / z₁ z : ℂ) : OnePoint ℂ)
  have haff_eq : OnePoint.affineChart ∘ f = fun z ↦ z₂ z / z₁ z := by
    ext z; simp [f, OnePoint.affineChart_coe]
  have hdiv_diff : DifferentiableOn ℂ (fun z ↦ z₂ z / z₁ z) (ball z₀ r) :=
    hz₂_d.div hz₁_d hz₁_ne
  have hdiv_der : ∀ z ∈ ball z₀ r, deriv (fun w ↦ z₂ w / z₁ w) z = 1 / (z₁ z) ^ 2 := by
    intro z hzB
    have hd1 := (hz₁_d.differentiableAt (isOpen_ball.mem_nhds hzB)).hasDerivAt
    have hd2 := (hz₂_d.differentiableAt (isOpen_ball.mem_nhds hzB)).hasDerivAt
    change deriv (z₂ / z₁) z = _
    rw [(hd2.div hd1 (hz₁_ne z hzB)).deriv]
    congr 1; linear_combination hz_W z hzB
  have hmd : MDifferentiableOn 𝓘(ℂ) 𝓘(ℂ) f (ball z₀ r) := by
    intro z hzB
    have hda := hdiv_diff.differentiableAt (isOpen_ball.mem_nhds hzB)
    have hsymm : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun w : ℂ ↦ (w : OnePoint ℂ)) (z₂ z / z₁ z) :=
      (OnePoint.contMDiff_coe (𝕜 := ℂ) (x := z₂ z / z₁ z)).mdifferentiableAt (by simp)
    exact (hsymm.comp z (mdifferentiableAt_iff_differentiableAt.mpr hda)).mdifferentiableWithinAt
  refine ⟨f, ⟨⟨hmd, ?_, ?_⟩, ?_, ?_, ?_⟩, fun z hzB ↦ ?_⟩
  · intro z hzB _
    rw [haff_eq, hdiv_der z hzB]
    exact div_ne_zero one_ne_zero (pow_ne_zero 2 (hz₁_ne z hzB))
  · intro z _ heq; exact absurd heq (OnePoint.coe_ne_infty _)
  · intro z hzB _
    dsimp only [f]; rw [OnePoint.affineChart_coe]; exact (hquot_lt_one z hzB).ne
  · intro z hzB _
    dsimp only [f]
    rw [OnePoint.affineChart_coe, haff_eq, hdiv_der z hzB, norm_div, norm_div, norm_one, norm_pow,
      div_pow, div_pow, one_pow, ← pow_mul]
    have h1_pos : 0 < ‖z₁ z‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr (hz₁_ne z hzB))
    have h1 : 1 - ‖z₂ z‖ ^ 2 / ‖z₁ z‖ ^ 2 = (2 * h z) / ‖z₁ z‖ ^ 2 := by
      rw [one_sub_div h1_pos.ne', hz_norm z hzB]
    rw [h1, div_pow]
    have h1_4_ne : ‖z₁ z‖ ^ 4 ≠ 0 := pow_ne_zero 4 (norm_ne_zero_iff.mpr (hz₁_ne z hzB))
    have hhp := (hh_pos z).ne'
    have hsq := hh_sq z hzB
    field_simp [h1_4_ne, hhp]
    rw [show (2 : ℕ) * 2 = 4 by norm_num]
    have heq : 2 ^ 2 * h z ^ 2 * ‖z₁ z‖ ^ 4 * ρ z = 4 * ‖z₁ z‖ ^ 4 := by
      linear_combination (4 * ‖z₁ z‖ ^ 4) * hsq
    linarith
  · intro z _ heq; exact absurd heq (OnePoint.coe_ne_infty _)
  · dsimp only [f]
    exact ⟨OnePoint.coe_ne_infty _, by rw [OnePoint.affineChart_coe]; exact hquot_lt_one z hzB⟩

end LocalHyperbolicLiouville

end Papers.arxiv_2603_17727
