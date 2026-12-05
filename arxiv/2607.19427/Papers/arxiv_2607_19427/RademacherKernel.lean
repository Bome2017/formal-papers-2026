module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Shvets, "Integral magneticity of the
   level-two K3 packet: CM theta lifts and a 2-isogeny trace contraction", arXiv:2607.19427,
   https://arxiv.org/abs/2607.19427. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Papers.arxiv_2607_19427.CMLipschitz

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic

/-!
# Vertical-Line Rademacher Kernel Integral

Vertical-line Laplace/Mellin kernel $t^{-7/2} \exp(At + B/t)$ and its exact vertical-line
evaluation via Fourier inversion and the power series of `besselFactor` for `arXiv:2607.19427v1`,
proved under standard Lean axioms.

## Main declarations

* `rademacherKernel`, `rademacherKernel_def`: the vertical-line Rademacher kernel
  $t^{-7/2} \exp(At + B/t)$.
* `integral_rademacherKernel_vertical`: exact evaluation of the vertical-line integral
  $\int_{-\infty}^{\infty} (\sigma + iu)^{-7/2} \exp(A(\sigma + iu) + B/(\sigma + iu))\,du$ in
  terms of `besselFactor`.

## Source correspondence

* `arXiv:2607.19427v1`, Section 6 (vertical-line Hankel/Bessel integral underlying
  `\label{prop:lift-formula}` and `\label{prop:Pexplicit}`).

## Formalization notes

None.
-/

namespace Papers.arxiv_2607_19427

open Complex Filter Finset MeasureTheory Metric Real Set Topology
open scoped FourierTransform

public section

/-- Vertical-line Rademacher kernel `t ^ (-(7 / 2 : ℂ)) * Complex.exp (A * t + B / t)`. -/
@[expose] noncomputable def rademacherKernel (A B t : ℂ) : ℂ :=
  t ^ (-(7 / 2 : ℂ)) * Complex.exp (A * t + B / t)

/-- Explicit formula for `rademacherKernel`. -/
theorem rademacherKernel_def (A B t : ℂ) :
    rademacherKernel A B t = t ^ (-(7 / 2 : ℂ)) * Complex.exp (A * t + B / t) := rfl

private lemma sq_norm_add_mul_I (σ u : ℝ) :
    ‖(σ : ℂ) + (u : ℂ) * Complex.I‖ ^ 2 = σ ^ 2 + u ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]; simp [sq]

private lemma integrableOn_Ioi_rpow_mul_exp_neg {s δ : ℝ} (hs : 0 < s) (hδ : 0 < δ) :
    IntegrableOn (fun t : ℝ ↦ t ^ (s - 1) * Real.exp (-δ * t)) (Set.Ioi 0) := by
  have h1 : Integrable ((Set.Ioi (0 : ℝ)).indicator
      (fun t : ℝ ↦ Real.exp (-(δ * t)) * (δ * t) ^ (s - 1))) volume := by
    refine (((integrable_indicator_iff measurableSet_Ioi).mpr
      (Real.GammaIntegral_convergent hs)).comp_mul_left' hδ.ne').congr
        (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : 0 < t
    · simp [Set.indicator_of_mem (Set.mem_Ioi.mpr ht),
        Set.indicator_of_mem (Set.mem_Ioi.mpr (mul_pos hδ ht))]
    · have hdt : ¬ (0 < δ * t) := not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos hδ.le (not_lt.mp ht))
      simp [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr ht),
        Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hdt)]
  refine (((integrable_indicator_iff measurableSet_Ioi).mp h1).const_mul (δ ^ (1 - s))).congr
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_)
  have ht0 : 0 < t := ht; dsimp only; rw [Real.mul_rpow hδ.le ht0.le]
  calc δ ^ (1 - s) * (Real.exp (-(δ * t)) * (δ ^ (s - 1) * t ^ (s - 1)))
      = (δ ^ (1 - s) * δ ^ (s - 1)) * (t ^ (s - 1) * Real.exp (-(δ * t))) := by ring1
    _ = t ^ (s - 1) * Real.exp (-δ * t) := by
        rw [← Real.rpow_add hδ, sub_add_sub_cancel, sub_self, Real.rpow_zero, one_mul, neg_mul]

private lemma integral_Ioi_cpow_mul_exp_neg_mul {ν : ℝ} (hν : 0 < ν) {z : ℂ} (hz : 0 < z.re) :
    ∫ t in Set.Ioi (0 : ℝ), (t : ℂ) ^ ((ν : ℂ) - 1) * Complex.exp (-z * (t : ℂ)) =
      (Real.Gamma ν : ℂ) * z ^ (-(ν : ℂ)) := by
  let U : Set ℂ := {w : ℂ | 0 < w.re}; let μ : Measure ℝ := volume.restrict (Set.Ioi 0)
  let F : ℂ → ℂ := fun w ↦ ∫ t : ℝ, (t : ℂ) ^ ((ν : ℂ) - 1) * Complex.exp (-w * (t : ℂ)) ∂μ
  let G : ℂ → ℂ := fun w ↦ (Real.Gamma ν : ℂ) * w ^ (-(ν : ℂ))
  have hF_diff : DifferentiableOn ℂ F U := fun z₀ hz₀ ↦ by
    let δ : ℝ := z₀.re / 2; have hδ : 0 < δ := half_pos hz₀
    let f : ℂ → ℝ → ℂ := fun w t ↦ (t : ℂ) ^ ((ν : ℂ) - 1) * Complex.exp (-w * (t : ℂ))
    let f' : ℂ → ℝ → ℂ := fun w t ↦
      -((t : ℂ) ^ ((ν : ℂ) - 1) * (t : ℂ) * Complex.exp (-w * (t : ℂ)))
    have h_meas : ∀ w : ℂ, AEStronglyMeasurable (f w) μ := fun _ ↦
      ContinuousOn.aestronglyMeasurable (fun t ht ↦
        (((continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr ht)).comp
          continuous_ofReal.continuousAt).mul
          ((continuous_const.mul continuous_ofReal).cexp.continuousAt)).continuousWithinAt)
        measurableSet_Ioi
    have hF_int : Integrable (f z₀) μ := by
      refine Integrable.mono' (integrableOn_Ioi_rpow_mul_exp_neg hν hz₀) (h_meas z₀) ?_
      rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with t ht
      rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht, Complex.norm_exp]; simp [Complex.mul_re]
    have h_bound : ∀ᵐ t ∂μ, ∀ w ∈ Metric.ball z₀ δ, ‖f' w t‖ ≤ t ^ ν * Real.exp (-δ * t) := by
      rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with t ht w hw
      have ht0 : 0 < t := ht
      have hw_re : δ ≤ w.re := by
        have hd : |w.re - z₀.re| ≤ dist w z₀ := by
          simpa [Complex.dist_eq] using Complex.abs_re_le_norm (w - z₀)
        have hlt : dist w z₀ < δ := Metric.mem_ball.mp hw
        dsimp only [δ] at hlt ⊢; linarith [abs_le.mp (hd.trans hlt.le)]
      dsimp only [f']
      rw [norm_neg, norm_mul, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht0, Complex.norm_exp]
      have hpow : t ^ (ν - 1) * t = t ^ ν := by
        nth_rw 2 [← Real.rpow_one t]; rw [← Real.rpow_add ht0, sub_add_cancel]
      simp only [Complex.sub_re, Complex.ofReal_re, Complex.neg_re, Complex.mul_re,
        Complex.ofReal_im, mul_zero, sub_zero, one_re]; rw [hpow]; gcongr
    exact ((hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ hδ)
      (Eventually.of_forall h_meas) hF_int
      (ContinuousOn.aestronglyMeasurable (fun t ht ↦
        ((((continuousAt_cpow_const (Complex.ofReal_mem_slitPlane.mpr ht)).comp
          continuous_ofReal.continuousAt).mul continuous_ofReal.continuousAt).mul
          ((continuous_const.mul continuous_ofReal).cexp.continuousAt)).neg.continuousWithinAt)
        measurableSet_Ioi)
      h_bound ((integrableOn_Ioi_rpow_mul_exp_neg (by linarith : 0 < ν + 1) hδ).congr_fun
        (fun t _ ↦ by simp) measurableSet_Ioi)
      (Eventually.of_forall fun t w _ ↦ (((hasDerivAt_id w).neg.mul_const (t : ℂ) |>.cexp).const_mul
        ((t : ℂ) ^ ((ν : ℂ) - 1))).congr_deriv (by simp [f']; ring))).2).differentiableAt
      |>.differentiableWithinAt
  have hreal : ∀ x : ℝ, 0 < x → F (x : ℂ) = G (x : ℂ) := fun x hx ↦ by
    have hcmp := Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := (ν : ℂ)) (by simpa) hx
    have hcp : (1 / (x : ℂ)) ^ (ν : ℂ) = (x : ℂ) ^ (-(ν : ℂ)) := by
      rw [one_div, Complex.inv_cpow_ofReal_nonneg hx.le, ← Complex.cpow_neg]
    dsimp only [F, G, μ]
    have hcongr :
        ∫ t : ℝ in Set.Ioi (0 : ℝ),
          (t : ℂ) ^ ((ν : ℂ) - 1) * Complex.exp (-(x : ℂ) * (t : ℂ)) =
        ∫ t : ℝ in Set.Ioi (0 : ℝ),
          (t : ℂ) ^ ((ν : ℂ) - 1) * Complex.exp (-((x : ℂ) * (t : ℂ))) :=
      setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by rw [neg_mul]
    rw [hcongr, hcmp, hcp, Complex.Gamma_ofReal, mul_comm]
  have hfreq : ∃ᶠ w in 𝓝[≠] (1 : ℂ), F w = G w := by
    have htend : Tendsto (fun n : ℕ ↦ ((1 + ((n : ℝ) + 1)⁻¹ : ℝ) : ℂ)) atTop (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n h ↦ ?_⟩
      · have hlim : Tendsto (fun n : ℕ ↦ (1 : ℝ) + ((n : ℝ) + 1)⁻¹) atTop (𝓝 (1 : ℝ)) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).add
            (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
        convert (Complex.continuous_ofReal.tendsto 1).comp hlim; simp
      · have h' : (1 : ℝ) + ((n : ℝ) + 1)⁻¹ = 1 := Complex.ofReal_injective h
        linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity]
    exact htend.frequently (Frequently.of_forall fun n ↦
      hreal (1 + ((n : ℝ) + 1)⁻¹) (by positivity))
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hG_diff : DifferentiableOn ℂ G U := fun w hw ↦
    ((differentiableAt_id.cpow_const
      (Complex.mem_slitPlane_iff.mpr (Or.inl hw))).const_mul _).differentiableWithinAt
  exact (hF_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_frequently_eq
    (hG_diff.analyticOnNhd hU_open)
    (convex_halfSpace_re_gt 0).isPreconnected (by simp [U] : (1 : ℂ) ∈ U) hfreq hz

private lemma integrable_inv_sq_add_mul_sq {σ c : ℝ} (hσ : 0 < σ) (hc : c ≠ 0) :
    Integrable (fun ξ : ℝ ↦ (σ ^ 2 + (c * ξ) ^ 2)⁻¹) := by
  refine ((integrable_inv_one_add_sq.comp_mul_left' (div_ne_zero hc hσ.ne')).const_mul
    (σ ^ 2)⁻¹).congr (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only; rw [← mul_inv]; congr 1; field_simp [pow_ne_zero 2 hσ.ne']

private lemma integral_add_I_mul_cpow_neg_mul_exp {σ A : ℝ} (hσ : 0 < σ) (hA : 0 < A) (k : ℕ) :
    ∫ u : ℝ, ((σ : ℂ) + (u : ℂ) * Complex.I) ^ (-((k : ℂ) + 7 / 2)) *
        Complex.exp ((A : ℂ) * ((σ : ℂ) + (u : ℂ) * Complex.I)) =
      (2 * Real.pi : ℂ) *
        ((A ^ ((k : ℝ) + 5 / 2) / Real.Gamma ((k : ℝ) + 7 / 2) : ℝ) : ℂ) := by
  let ν : ℝ := (k : ℝ) + 7 / 2; have hν : 0 < ν := by dsimp [ν]; positivity
  have hν1 : (ν : ℂ) - 1 = (k : ℂ) + 5 / 2 := by dsimp [ν]; push_cast; ring
  have hΓ_pos : 0 < Real.Gamma ν := Real.Gamma_pos_of_pos hν
  let g : ℝ → ℂ := fun t ↦
    (((max t 0 ^ ((k : ℝ) + 5 / 2) / Real.Gamma ν * Real.exp (-σ * t) : ℝ) : ℂ))
  have hg_cont : Continuous g := Complex.continuous_ofReal.comp
    ((((continuous_id.max continuous_const).rpow_const fun _ ↦
      Or.inr (by positivity)).div_const _).mul (continuous_const.mul continuous_id).rexp)
  have hg_pos : ∀ t : ℝ, 0 < t →
      g t = ((t ^ (ν - 1) / Real.Gamma ν * Real.exp (-σ * t) : ℝ) : ℂ) := fun t ht ↦ by
    simp [g, max_eq_left ht.le, show (k : ℝ) + 5 / 2 = ν - 1 by dsimp [ν]; ring]
  have hg_nonpos : ∀ t : ℝ, t ≤ 0 → g t = 0 := fun t ht ↦ by
    simp [g, max_eq_right ht, Real.zero_rpow (by positivity : (k : ℝ) + 5 / 2 ≠ 0)]
  have hg_int : Integrable g := by
    rw [show g = (Set.Ioi (0 : ℝ)).indicator g from funext fun t ↦ by
      by_cases ht : 0 < t
      · simp [Set.indicator_of_mem (Set.mem_Ioi.mpr ht)]
      · simp [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr ht), hg_nonpos t (not_lt.mp ht)],
      integrable_indicator_iff measurableSet_Ioi]
    refine Integrable.mono' ((integrableOn_Ioi_rpow_mul_exp_neg hν hσ).const_mul (Real.Gamma ν)⁻¹)
      hg_cont.aestronglyMeasurable.restrict ?_
    rw [ae_restrict_iff' measurableSet_Ioi]; filter_upwards with t ht
    have ht0 : 0 < t := ht
    rw [hg_pos t ht0, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (a := t ^ (ν - 1) / Real.Gamma ν * Real.exp (-σ * t)) (by positivity)]
    exact le_of_eq (by ring)
  have hFg_eq : ∀ ξ : ℝ, 𝓕 g ξ = ((σ : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I) ^ (-(ν : ℂ)) :=
    fun ξ ↦ by
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hind : (fun v : ℝ ↦ Complex.exp (((-2 * Real.pi * v * ξ : ℝ) : ℂ) * Complex.I) • g v) =
        (Set.Ioi (0 : ℝ)).indicator (fun v : ℝ ↦ ((Real.Gamma ν)⁻¹ : ℂ) *
          ((v : ℂ) ^ ((ν : ℂ) - 1) *
            Complex.exp (-((σ : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I) * (v : ℂ)))) := by
      ext v; by_cases hv : 0 < v
      · rw [Set.indicator_of_mem (Set.mem_Ioi.mpr hv), smul_eq_mul, hg_pos v hv,
          Complex.ofReal_mul (v ^ (ν - 1) / Real.Gamma ν),
          Complex.ofReal_div (v ^ (ν - 1)) (Real.Gamma ν),
          Complex.ofReal_cpow hv.le, Complex.ofReal_exp]
        push_cast; rw [hν1, div_eq_mul_inv]
        have hexp : Complex.exp ((-2 * ↑Real.pi * ↑v * ↑ξ) * Complex.I) * Complex.exp (-↑σ * ↑v) =
            Complex.exp (-(↑σ + 2 * ↑Real.pi * ↑ξ * Complex.I) * ↑v) := by
          rw [← Complex.exp_add]; congr 1; ring
        rw [← hexp]; ring
      · rw [Set.indicator_of_notMem (Set.mem_Ioi.not.mpr hv), hg_nonpos v (not_lt.mp hv),
          smul_zero]
    rw [hind, integral_indicator measurableSet_Ioi, integral_const_mul,
      integral_Ioi_cpow_mul_exp_neg_mul hν (by simp [hσ]), ← mul_assoc,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hΓ_pos.ne'), one_mul]
  have hFg_int : Integrable (𝓕 g) := by
    rw [show 𝓕 g = fun ξ : ℝ ↦ ((σ : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I) ^ (-(ν : ℂ)) from
      funext hFg_eq]
    refine Integrable.mono'
      ((integrable_inv_sq_add_mul_sq hσ (by positivity : 2 * Real.pi ≠ 0)).const_mul (σ ^ (2 - ν)))
      (continuous_iff_continuousAt.mpr fun ξ ↦
        (continuousAt_cpow_const (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hσ])))).comp
          (by fun_prop : Continuous fun ξ : ℝ ↦
            (σ : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I).continuousAt).aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ ?_)
    set w : ℂ := (σ : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I
    have hw_re : w.re = σ := by simp [w]
    have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_re; linarith
    have hw_ge : σ ≤ ‖w‖ := hw_re ▸ Complex.re_le_norm w
    have hns : ‖w‖ ^ 2 = σ ^ 2 + (2 * Real.pi * ξ) ^ 2 := sq_norm_add_mul_I σ (2 * Real.pi * ξ)
    rw [Complex.norm_cpow_of_ne_zero hw_ne, Complex.neg_re, Complex.ofReal_re,
      Complex.neg_im, Complex.ofReal_im, neg_zero, mul_zero, Real.exp_zero, div_one,
      show (-ν : ℝ) = (2 - ν) + (-2 : ℝ) by ring, Real.rpow_add (norm_pos_iff.mpr hw_ne)]
    refine mul_le_mul ?_ (le_of_eq ?_) (by positivity) (by positivity)
    · rw [show (2 - ν : ℝ) = -(ν - 2) by ring, Real.rpow_neg (norm_nonneg w), Real.rpow_neg hσ.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hσ _)
        (Real.rpow_le_rpow hσ.le hw_ge (by dsimp [ν]; linarith))
    · rw [← hns, show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (norm_nonneg w),
        Real.rpow_natCast]
  have hinv := hg_int.fourierInv_fourier_eq hFg_int (v := A) hg_cont.continuousAt
  rw [Real.fourierInv_eq'] at hinv
  have hinv' : ∫ ξ : ℝ, Complex.exp (((2 * Real.pi * ξ * A : ℝ) : ℂ) * Complex.I) *
      ((σ : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I) ^ (-(ν : ℂ)) = g A := by
    rw [← hinv]; refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only; rw [hFg_eq, smul_eq_mul, real_inner_eq_re_inner]
    simp only [RCLike.inner_apply, conj_trivial, RCLike.re_to_real]; push_cast; congr 2; ring
  have hmul := congrArg (fun z : ℂ ↦ Complex.exp ((A * σ : ℝ) : ℂ) * z) hinv'
  rw [← integral_const_mul, hg_pos A hA] at hmul
  have hlhs : ∫ ξ : ℝ, Complex.exp ((A * σ : ℝ) : ℂ) *
        (Complex.exp (((2 * Real.pi * ξ * A : ℝ) : ℂ) * Complex.I) *
          ((σ : ℂ) + (2 * Real.pi * ξ : ℝ) * Complex.I) ^ (-(ν : ℂ))) =
      ∫ ξ : ℝ, ((σ : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ^ (-(ν : ℂ)) *
        Complex.exp ((A : ℂ) * ((σ : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)) :=
    integral_congr_ae (Eventually.of_forall fun ξ ↦ by
      dsimp only; rw [mul_left_comm (Complex.exp ((A * σ : ℝ) : ℂ)), ← mul_assoc,
        ← Complex.exp_add, mul_comm]; congr 2; push_cast; ring)
  have hrhs : Complex.exp ((A * σ : ℝ) : ℂ) *
        ((A ^ (ν - 1) / Real.Gamma ν * Real.exp (-σ * A) : ℝ) : ℂ) =
      ((A ^ ((k : ℝ) + 5 / 2) / Real.Gamma ((k : ℝ) + 7 / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_exp, ← Complex.ofReal_mul]; congr 1
    rw [show ν - 1 = (k : ℝ) + 5 / 2 by dsimp [ν]; ring,
      show Real.Gamma ν = Real.Gamma ((k : ℝ) + 7 / 2) from rfl,
      show -σ * A = -(A * σ) by ring, Real.exp_neg]
    field_simp [Real.exp_ne_zero (A * σ)]
  have hscale : ∫ ξ : ℝ, ((σ : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) ^ (-(ν : ℂ)) *
        Complex.exp ((A : ℂ) * ((σ : ℂ) + ((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)) =
      (2 * Real.pi)⁻¹ • ∫ u : ℝ, ((σ : ℂ) + (u : ℂ) * Complex.I) ^ (-(ν : ℂ)) *
        Complex.exp ((A : ℂ) * ((σ : ℂ) + (u : ℂ) * Complex.I)) := by
    simpa [abs_of_pos (inv_pos.mpr (by positivity : 0 < 2 * Real.pi))] using
      Measure.integral_comp_mul_left (fun u : ℝ ↦
        ((σ : ℂ) + (u : ℂ) * Complex.I) ^ (-(ν : ℂ)) *
          Complex.exp ((A : ℂ) * ((σ : ℂ) + (u : ℂ) * Complex.I))) (2 * Real.pi)
  rw [hlhs, hrhs, hscale, real_smul] at hmul
  have hmul' := congrArg (fun z : ℂ ↦ ((2 * Real.pi : ℝ) : ℂ) * z) hmul
  dsimp only [ν] at hmul'
  rw [← mul_assoc, ← Complex.ofReal_mul,
    mul_inv_cancel₀ (by positivity : (2 * Real.pi : ℝ) ≠ 0), Complex.ofReal_one, one_mul] at hmul'
  push_cast at hmul'
  simpa [show (k : ℂ) + 7 / 2 = ((k : ℂ) + (7 : ℂ) / 2) by rfl] using hmul'

private lemma gamma_add_seven_halves_mul_factorial (k : ℕ) :
    Real.Gamma ((k : ℝ) + 7 / 2) * (k.factorial : ℝ) =
      ((2 * k + 5).factorial : ℝ) * Real.sqrt Real.pi /
        (2 ^ (2 * k + 5) * (((k : ℝ) + 1) * ((k : ℝ) + 2))) := by
  have hG := Real.Gamma_nat_add_half_eq_factorial (k + 3)
  have hf1 : ((2 * (k + 3)).factorial : ℝ) =
      (2 * ((k : ℝ) + 3)) * ((2 * k + 5).factorial : ℝ) := by
    rw [show 2 * (k + 3) = (2 * k + 5) + 1 by omega, Nat.factorial_succ]; push_cast; ring
  have hf2 : ((k + 3).factorial : ℝ) =
      ((k : ℝ) + 3) * ((k : ℝ) + 2) * ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [show k + 3 = (k + 2) + 1 by omega, Nat.factorial_succ,
      show k + 2 = (k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]; push_cast; ring
  have hpow4 : (4 : ℝ) ^ (k + 3) = 2 * (2 : ℝ) ^ (2 * k + 5) := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, show 2 * (k + 3) = (2 * k + 5) + 1 by omega,
      pow_succ]; ring
  rw [show ((k + 3 : ℕ) : ℝ) + 1 / 2 = (k : ℝ) + 7 / 2 by push_cast; ring, hf1, hf2, hpow4] at hG
  rw [hG]; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)]

/-- Exact evaluation of the vertical-line Rademacher kernel integral in terms of `besselFactor`. -/
theorem integral_rademacherKernel_vertical {σ A B : ℝ} (hσ : 0 < σ) (hA : 0 < A) (hB : 0 < B) :
    ∫ u : ℝ, rademacherKernel A B ((σ : ℂ) + (u : ℂ) * Complex.I) =
      ((2 * Real.pi * A / (B ^ (3 / 2 : ℝ) * Real.sqrt Real.pi) *
        besselFactor (2 * Real.sqrt (A * B)) : ℝ) : ℂ) := by
  let F : ℕ → ℝ → ℂ := fun k u ↦ ((B : ℂ) ^ k / (k.factorial : ℂ)) *
    ((σ : ℂ) + (u : ℂ) * Complex.I) ^ (-((k : ℂ) + 7 / 2)) *
    Complex.exp ((A : ℂ) * ((σ : ℂ) + (u : ℂ) * Complex.I))
  have hσ2_int : Integrable (fun u : ℝ ↦ (σ ^ 2 + u ^ 2)⁻¹) := by
    simpa using integrable_inv_sq_add_mul_sq hσ one_ne_zero
  have hF_meas : ∀ k : ℕ, Continuous (F k) := fun k ↦
    (continuous_const.mul (continuous_iff_continuousAt.mpr fun u ↦
      (continuousAt_cpow_const (Complex.mem_slitPlane_iff.mpr (Or.inl (by simp [hσ])))).comp
        (by fun_prop))).mul (by fun_prop)
  have hF_norm_le : ∀ k : ℕ, ∀ u : ℝ, ‖F k u‖ ≤
      (B ^ k / (k.factorial : ℝ) * σ ^ (-(k : ℝ) - 3 / 2) * Real.exp (A * σ)) *
        (σ ^ 2 + u ^ 2)⁻¹ := fun k u ↦ by
    set w : ℂ := (σ : ℂ) + (u : ℂ) * Complex.I
    have hw_re : w.re = σ := by simp [w]
    have hw_ne : w ≠ 0 := fun h ↦ by simp [h] at hw_re; linarith
    have hw_ge : σ ≤ ‖w‖ := hw_re ▸ Complex.re_le_norm w
    have hns : ‖w‖ ^ 2 = σ ^ 2 + u ^ 2 := sq_norm_add_mul_I σ u
    have hpow_le : ‖w‖ ^ (-((k : ℝ) + 7 / 2)) ≤ σ ^ (-(k : ℝ) - 3 / 2) * (σ ^ 2 + u ^ 2)⁻¹ := by
      rw [show -((k : ℝ) + 7 / 2) = (-(k : ℝ) - 3 / 2) + (-2 : ℝ) by ring,
        Real.rpow_add (norm_pos_iff.mpr hw_ne)]
      refine mul_le_mul ?_ (le_of_eq ?_) (by positivity) (by positivity)
      · rw [show (-(k : ℝ) - 3 / 2) = -((k : ℝ) + 3 / 2) by ring,
          Real.rpow_neg (norm_nonneg w), Real.rpow_neg hσ.le]
        exact inv_anti₀ (Real.rpow_pos_of_pos hσ _) (Real.rpow_le_rpow hσ.le hw_ge (by positivity))
      · rw [← hns, show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg (norm_nonneg w),
          Real.rpow_natCast]
    have hre : (-((k : ℂ) + 7 / 2)).re = -((k : ℝ) + 7 / 2) := by simp
    have him : (-((k : ℂ) + 7 / 2)).im = 0 := by simp
    have hexp_re : ((A : ℂ) * w).re = A * σ := by simp [w, Complex.mul_re]
    dsimp only [F]
    rw [norm_mul, norm_mul, norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB,
      Complex.norm_natCast, Complex.norm_cpow_of_ne_zero hw_ne, Complex.norm_exp,
      hre, him, mul_zero, Real.exp_zero, div_one, hexp_re]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow_le (by positivity))
      (Real.exp_pos _).le).trans_eq (by ring)
  have hF_int : ∀ k : ℕ, Integrable (F k) := fun k ↦
    (hσ2_int.const_mul _).mono' (hF_meas k).aestronglyMeasurable
      (Eventually.of_forall (hF_norm_le k))
  have hF_sum : Summable (fun k : ℕ ↦ ∫ u : ℝ, ‖F k u‖) := by
    let I0 : ℝ := ∫ u : ℝ, (σ ^ 2 + u ^ 2)⁻¹
    refine ((Real.summable_pow_div_factorial (B / σ)).mul_left
      (Real.exp (A * σ) * σ ^ (-3 / 2 : ℝ) * I0)).of_nonneg_of_le
      (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun k ↦ ?_
    have hint_le : ∫ u : ℝ, ‖F k u‖ ≤
        (B ^ k / (k.factorial : ℝ) * σ ^ (-(k : ℝ) - 3 / 2) * Real.exp (A * σ)) * I0 := by
      simpa [I0, integral_const_mul] using
        integral_mono (hF_int k).norm (hσ2_int.const_mul _) (hF_norm_le k)
    refine hint_le.trans_eq ?_
    rw [show (-(k : ℝ) - 3 / 2) = -(k : ℝ) + (-3 / 2 : ℝ) by ring, Real.rpow_add hσ,
      Real.rpow_neg hσ.le, Real.rpow_natCast, div_pow]; ring
  have hpt : ∀ u : ℝ, HasSum (fun k : ℕ ↦ F k u)
      (rademacherKernel A B ((σ : ℂ) + (u : ℂ) * Complex.I)) := fun u ↦ by
    set w : ℂ := (σ : ℂ) + (u : ℂ) * Complex.I
    have hw_ne : w ≠ 0 := fun h ↦ by have hre := congrArg Complex.re h; simp [w] at hre; linarith
    have hexp_ser : HasSum (fun k : ℕ ↦ ((B : ℂ) / w) ^ k / (k.factorial : ℂ))
        (Complex.exp ((B : ℂ) / w)) := by
      simpa [div_eq_mul_inv] using Complex.exp_eq_exp_ℂ ▸
        NormedSpace.expSeries_div_hasSum_exp ((B : ℂ) / w)
    rw [show rademacherKernel A B w = (w ^ (-(7 / 2 : ℂ)) * Complex.exp ((A : ℂ) * w)) *
        Complex.exp ((B : ℂ) / w) from by rw [rademacherKernel_def, Complex.exp_add]; ring]
    refine (hexp_ser.mul_left _).congr_fun fun k ↦ ?_
    have hpow : (w ^ k)⁻¹ = w ^ (-(k : ℂ)) := by rw [← Complex.cpow_natCast w k, ← Complex.cpow_neg]
    dsimp only [F]
    calc ((B : ℂ) ^ k / (k.factorial : ℂ)) * w ^ (-((k : ℂ) + 7 / 2)) * Complex.exp ((A : ℂ) * w)
        = ((B : ℂ) ^ k / (k.factorial : ℂ)) * (w ^ (-(7 / 2 : ℂ)) * (w ^ k)⁻¹) *
            Complex.exp ((A : ℂ) * w) := by
          rw [hpow, ← Complex.cpow_add _ _ hw_ne, show -(7 / 2 : ℂ) + -(k : ℂ) = -((k : ℂ) + 7 / 2)
            by ring]
      _ = w ^ (-(7 / 2 : ℂ)) * Complex.exp ((A : ℂ) * w) * (((B : ℂ) / w) ^ k / (k.factorial : ℂ))
          := by rw [div_pow, div_eq_mul_inv ((B : ℂ) ^ k)]; ring1
  have htsum := hasSum_integral_of_summable_integral_norm hF_int hF_sum
  rw [show (fun u : ℝ ↦ ∑' k : ℕ, F k u) =
      fun u : ℝ ↦ rademacherKernel A B ((σ : ℂ) + (u : ℂ) * Complex.I) from
      funext fun u ↦ (hpt u).tsum_eq] at htsum
  have hBessel := ((hasSum_besselFactor (2 * Real.sqrt (A * B))).map Complex.ofRealHom
    Complex.continuous_ofReal).mul_left
    (((2 * Real.pi * A / (B ^ (3 / 2 : ℝ) * Real.sqrt Real.pi) : ℝ) : ℂ))
  simp only [Complex.ofRealHom_eq_coe, ← Complex.ofReal_mul] at hBessel
  refine htsum.unique (hBessel.congr_fun fun k ↦ ?_)
  have hterm_int : ∫ u : ℝ, F k u = ((B : ℂ) ^ k / (k.factorial : ℂ)) *
      ∫ u : ℝ, ((σ : ℂ) + (u : ℂ) * Complex.I) ^ (-((k : ℂ) + 7 / 2)) *
        Complex.exp ((A : ℂ) * ((σ : ℂ) + (u : ℂ) * Complex.I)) := by
    dsimp only [F]; simp_rw [mul_assoc, integral_const_mul]
  rw [hterm_int, integral_add_I_mul_cpow_neg_mul_exp hσ hA k]
  simp only [Function.comp_apply, Complex.ofRealHom_eq_coe, ← Complex.ofReal_pow,
    ← Complex.ofReal_div, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, ← Complex.ofReal_ofNat]
  congr 1
  have hsqrt_AB : (2 * Real.sqrt (A * B)) ^ (2 * k + 3) =
      2 ^ (2 * k + 3) * (A ^ ((k : ℝ) + 3 / 2) * B ^ ((k : ℝ) + 3 / 2)) := by
    rw [mul_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast ((A * B) ^ (1 / 2 : ℝ)),
      ← Real.rpow_mul (mul_pos hA hB).le, Real.mul_rpow hA.le hB.le,
      show (1 / 2 : ℝ) * ((2 * k + 3 : ℕ) : ℝ) = (k : ℝ) + 3 / 2 by push_cast; ring]
  have hA_split : A ^ ((k : ℝ) + 5 / 2) = A * A ^ ((k : ℝ) + 3 / 2) := by
    nth_rw 2 [← Real.rpow_one A]; rw [← Real.rpow_add hA]; congr 1; ring
  have hB_split : B ^ k = B ^ ((k : ℝ) + 3 / 2) / B ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_natCast B k, ← Real.rpow_sub hB]; congr 1; ring
  have h2pow : (2 : ℝ) ^ (2 * k + 5) = 4 * 2 ^ (2 * k + 3) := by
    rw [show 2 * k + 5 = 2 + (2 * k + 3) by omega, pow_add]; norm_num
  have hfac_ne : ((2 * k + 5).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hk12 : (((k : ℝ) + 1) * ((k : ℝ) + 2)) ≠ 0 := by positivity
  rw [hsqrt_AB, hA_split, hB_split]
  calc B ^ ((k : ℝ) + 3 / 2) / B ^ (3 / 2 : ℝ) / (k.factorial : ℝ) *
        (2 * Real.pi * (A * A ^ ((k : ℝ) + 3 / 2) / Real.Gamma ((k : ℝ) + 7 / 2)))
      = 2 * Real.pi * A / B ^ (3 / 2 : ℝ) *
          (A ^ ((k : ℝ) + 3 / 2) * B ^ ((k : ℝ) + 3 / 2)) /
          (Real.Gamma ((k : ℝ) + 7 / 2) * (k.factorial : ℝ)) := by ring1
    _ = 2 * Real.pi * A / (B ^ (3 / 2 : ℝ) * Real.sqrt Real.pi) *
          (4 * ((k : ℝ) + 1) * ((k : ℝ) + 2) / ((2 * k + 5).factorial : ℝ) *
            (2 ^ (2 * k + 3) * (A ^ ((k : ℝ) + 3 / 2) * B ^ ((k : ℝ) + 3 / 2)))) := by
        rw [gamma_add_seven_halves_mul_factorial k, h2pow]; field_simp [hfac_ne, hpi_ne, hk12]

end

end Papers.arxiv_2607_19427
