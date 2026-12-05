module

/- Source paper attribution (adapted work):
   Title: The Winding Number at the Critical Hölder Exponent 1/3:
     Failure of Universal Fourier Summation
   Authors: Rupert L. Frank, Paata Ivanisvili
   Source: arXiv:2607.25862 (July 28, 2026), https://arxiv.org/abs/2607.25862
   Copyright © 2026 Rupert L. Frank, Paata Ivanisvili.
   License: CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/ and
     https://creativecommons.org/licenses/by/4.0/legalcode).
   Adaptation & disclaimer: Adapted into Lean 4 as an AI-generated formalization,
     provided without warranties (see Section 5 of CC BY 4.0) and without
     endorsement by the original authors. -/

public import Papers.arxiv_2607_25862.CircleDegreeHolder

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Autocorrelation Functions and Quadratic Fourier Multipliers on $\mathbb{T}$

This module defines the imaginary autocorrelation function
$B_f(t) = \mathrm{Im} \int_{\mathbb{T}} f(x + t) \overline{f(x)}\,\frac{dx}{2\pi}$ and the
quadratic Fourier multiplier form $Q_q(f) = \sum_{n \in \mathbb{Z}} q(n) |\widehat{f}(n)|^2$ on
$\mathbb{T} = \mathrm{AddCircle}(2\pi)$ equipped with normalized Haar measure.

## Main declarations

* `Papers.arxiv_2607_25862.imagAutocorrelation`: imaginary part $B_f(t)$ of the
  autocorrelation function of $f : \mathbb{T} \to \mathbb{C}$.
* `Papers.arxiv_2607_25862.abs_imagAutocorrelation_le_one`,
  `Papers.arxiv_2607_25862.imagAutocorrelation_conj`,
  `Papers.arxiv_2607_25862.imagAutocorrelation_circleExp_neg`,
  `Papers.arxiv_2607_25862.deriv_imagAutocorrelation_circleExp_zero`: uniform bound,
  conjugation symmetry $B_{e^{-i\theta}} = -B_{e^{i\theta}}$, and vanishing derivative at $0$ for
  smooth periodic real phases.
* `Papers.arxiv_2607_25862.fourierCoeff_complexAutocorrelation`,
  `Papers.arxiv_2607_25862.imagAutocorrelation_eq_tsum_int`,
  `Papers.arxiv_2607_25862.imagAutocorrelation_eq_tsum_nat`,
  `Papers.arxiv_2607_25862.two_mul_integral_imagAutocorrelation_mul_sin`: Parseval sine
  expansion of $B_h(t)$ and the Fourier sine projection identity
  $2 \int_{\mathbb{T}} B_h(t) \sin(nt)\,\frac{dt}{2\pi} = |\widehat{h}(n)|^2 - |\widehat{h}(-n)|^2$.
* `Papers.arxiv_2607_25862.quadMultiplier`,
  `Papers.arxiv_2607_25862.quadMultiplier_real_odd`,
  `Papers.arxiv_2607_25862.norm_quadMultiplier_sub_le`,
  `Papers.arxiv_2607_25862.norm_fourierCoeff_conj`: quadratic multiplier functional $Q_q(f)$,
  odd real reduction, $L^2$ continuity bound, and conjugation symmetry of Fourier moduli.

## Source correspondence

* `Brezis_5.6_V4.tex` (`arXiv:2607.25862`, July 28, 2026):
  * Section 2: definition of $B_f(t)$.
  * Section 2.3 (`\label{eq:B-sine-series}`, lines 613, 639–640): Parseval sine series for $B_h$,
    oddness $B_{e^{-i\theta}} = -B_{e^{i\theta}}$, and $B_{e^{i\theta}}'(0) = 0$.
  * Section 3 (`\label{eq:Qq}`, line 775): definition and properties of
    $Q_q(f)$ and the sine orthogonality identity for $B_h$.
  * Section 4.1–4.2 (lines 1044, 1088): conjugation symmetry $|\widehat{\overline{f}}(n)| =
    |\widehat{f}(-n)|$ and $L^2$ continuity of $Q_q$.

## Formalization Notes

None.
-/

@[expose] public section

open Complex Filter MeasureTheory Set Topology
open scoped ComplexConjugate ENNReal NNReal Real

namespace Papers.arxiv_2607_25862

/-! ### 1. Basic Properties of the Imaginary Autocorrelation $B_f(t)$ -/

/-- Complex autocorrelation function
$A_f(t) = \int_{\mathbb{T}} f(x + t) \overline{f(x)}\,\frac{dx}{2\pi}$. -/
noncomputable def complexAutocorrelation (f : Torus → ℂ) (t : Torus) : ℂ :=
  ∫ x : Torus, f (x + t) * starRingEnd ℂ (f x) ∂AddCircle.haarAddCircle

theorem complexAutocorrelation_def (f : Torus → ℂ) (t : Torus) :
    complexAutocorrelation f t =
      ∫ x : Torus, f (x + t) * starRingEnd ℂ (f x) ∂AddCircle.haarAddCircle := rfl

/-- Imaginary part of the autocorrelation function of $f : \mathbb{T} \to \mathbb{C}$:
$B_f(t) := \mathrm{Im} \int_{\mathbb{T}} f(x + t) \overline{f(x)}\,\frac{dx}{2\pi}$. -/
noncomputable def imagAutocorrelation (f : Torus → ℂ) (t : Torus) : ℝ :=
  (complexAutocorrelation f t).im

theorem imagAutocorrelation_def (f : Torus → ℂ) (t : Torus) :
    imagAutocorrelation f t =
      (∫ x : Torus, f (x + t) * starRingEnd ℂ (f x) ∂AddCircle.haarAddCircle).im := rfl

/-- If $|f(x)| = 1$ everywhere on $\mathbb{T}$, then $|B_f(t)| \le 1$ for all $t \in \mathbb{T}$. -/
theorem abs_imagAutocorrelation_le_one {f : Torus → ℂ}
    (hf_meas : AEStronglyMeasurable f AddCircle.haarAddCircle)
    (hf_unit : ∀ x : Torus, ‖f x‖ = 1) (t : Torus) :
    |imagAutocorrelation f t| ≤ 1 := by
  have hint :
      Integrable (fun x : Torus ↦ f (x + t) * starRingEnd ℂ (f x)) AddCircle.haarAddCircle := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun x ↦ ?_)
    · exact ((hf_meas.comp_quasiMeasurePreserving
        (measurePreserving_add_right AddCircle.haarAddCircle t).quasiMeasurePreserving).mul
        hf_meas.star)
    · rw [norm_mul, Complex.norm_conj, hf_unit (x + t), hf_unit x, mul_one]
  calc |imagAutocorrelation f t|
      ≤ ‖complexAutocorrelation f t‖ := Complex.abs_im_le_norm _
    _ ≤ ∫ x : Torus, ‖f (x + t) * starRingEnd ℂ (f x)‖ ∂AddCircle.haarAddCircle :=
        norm_integral_le_integral_norm _
    _ = ∫ _ : Torus, (1 : ℝ) ∂AddCircle.haarAddCircle := by
        refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
        dsimp only
        rw [norm_mul, Complex.norm_conj, hf_unit (x + t), hf_unit x, mul_one]
    _ = 1 := by simp

/-- Complex conjugation negates the imaginary autocorrelation: $B_{\overline{f}}(t) = -B_f(t)$. -/
theorem imagAutocorrelation_conj (f : Torus → ℂ) (t : Torus) :
    imagAutocorrelation (fun x ↦ starRingEnd ℂ (f x)) t = -imagAutocorrelation f t := by
  have hconj : complexAutocorrelation (fun x ↦ starRingEnd ℂ (f x)) t =
      starRingEnd ℂ (complexAutocorrelation f t) := by
    unfold complexAutocorrelation
    rw [← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp
  rw [imagAutocorrelation, hconj, Complex.conj_im, imagAutocorrelation]

/-- For a real phase function $\theta : \mathbb{T} \to \mathbb{R}$,
$B_{e^{-i\theta}}(t) = -B_{e^{i\theta}}(t)$. -/
theorem imagAutocorrelation_circleExp_neg (θ : Torus → ℝ) (t : Torus) :
    imagAutocorrelation (fun x ↦ (Circle.exp (-θ x) : ℂ)) t =
      -imagAutocorrelation (fun x ↦ (Circle.exp (θ x) : ℂ)) t := by
  have hfun : (fun x : Torus ↦ (Circle.exp (-θ x) : ℂ)) =
      fun x : Torus ↦ starRingEnd ℂ (Circle.exp (θ x) : ℂ) := by
    ext x
    rw [Circle.exp_neg, Circle.coe_inv_eq_conj]
  rw [hfun]
  exact imagAutocorrelation_conj _ t

/-- For a $C^1$ $2\pi$-periodic real phase $\theta : \mathbb{R} \to \mathbb{R}$, the derivative at
$t = 0$ of $t \mapsto B_{e^{i\theta}}(t)$ vanishes:
$\frac{d}{dt}\big|_{t=0} B_{e^{i\theta}}((t : \mathbb{T})) = 0$. -/
theorem deriv_imagAutocorrelation_circleExp_zero {θ : ℝ → ℝ} (hθ : ContDiff ℝ 1 θ)
    (hper : Function.Periodic θ (2 * Real.pi)) :
    deriv (fun t : ℝ ↦
      imagAutocorrelation (fun x : Torus ↦
        (Circle.exp (liftPeriodic θ hper hθ.continuous x) : ℂ))
        (t : Torus)) 0 = 0 := by
  set Θ : C(Torus, ℝ) := liftPeriodic θ hper hθ.continuous
  have hΘ_coe (x : ℝ) : Θ (x : Torus) = θ x := liftPeriodic_coe θ hper hθ.continuous x
  have h_eq (t : ℝ) :
      imagAutocorrelation (fun x : Torus ↦ (Circle.exp (Θ x) : ℂ)) (t : Torus) =
        (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), Real.sin (θ (x + t) - θ x) := by
    rw [imagAutocorrelation_def, AddCircle.integral_haarAddCircle]
    have h_int : (∫ x : Torus, (Circle.exp (Θ (x + (t : Torus))) : ℂ) *
        starRingEnd ℂ (Circle.exp (Θ x) : ℂ) ∂volume) =
        ∫ x in (0 : ℝ)..(2 * Real.pi),
          (Circle.exp (θ (x + t)) : ℂ) * starRingEnd ℂ (Circle.exp (θ x) : ℂ) := by
      rw [← AddCircle.intervalIntegral_preimage (2 * Real.pi) 0
        (fun z : Torus ↦ (Circle.exp (Θ (z + (t : Torus))) : ℂ) *
          starRingEnd ℂ (Circle.exp (Θ z) : ℂ)), zero_add]
      refine intervalIntegral.integral_congr fun x _ ↦ ?_
      rw [← AddCircle.coe_add, hΘ_coe (x + t), hΘ_coe x]
    rw [h_int, Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero]
    congr 1
    have him_int :
        (∫ x in (0 : ℝ)..(2 * Real.pi),
          (Circle.exp (θ (x + t)) : ℂ) * starRingEnd ℂ (Circle.exp (θ x) : ℂ)).im =
        ∫ x in (0 : ℝ)..(2 * Real.pi),
          ((Circle.exp (θ (x + t)) : ℂ) * starRingEnd ℂ (Circle.exp (θ x) : ℂ)).im := by
      have hcont : Continuous (fun x : ℝ ↦
          (Circle.exp (θ (x + t)) : ℂ) * starRingEnd ℂ (Circle.exp (θ x) : ℂ)) := by
        simp_rw [Circle.coe_exp]
        have h1 : Continuous (fun x : ℝ ↦ θ (x + t)) :=
          hθ.continuous.comp (continuous_id.add continuous_const)
        have h2 := hθ.continuous
        fun_prop
      exact (Complex.imCLM.intervalIntegral_comp_comm
        (hcont.intervalIntegrable 0 (2 * Real.pi))).symm
    rw [him_int]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    rw [← Circle.coe_inv_eq_conj, ← Circle.exp_neg, ← Circle.coe_mul, ← Circle.exp_add,
      Circle.coe_exp, Complex.exp_ofReal_mul_I_im, sub_eq_add_neg, add_comm]
  have hfun : (fun t : ℝ ↦
      imagAutocorrelation (fun x : Torus ↦ (Circle.exp (Θ x) : ℂ)) (t : Torus)) =
      fun t : ℝ ↦ (2 * Real.pi)⁻¹ *
        ∫ x in (0 : ℝ)..(2 * Real.pi), Real.sin (θ (x + t) - θ x) := funext h_eq
  rw [hfun]
  have hθ_diff : Differentiable ℝ θ := hθ.differentiable one_ne_zero
  have hθ'_cont : Continuous (deriv θ) := hθ.continuous_deriv le_rfl
  have hcomp : IsCompact ((Set.Icc (0 : ℝ) (2 * Real.pi)) ×ˢ (Metric.closedBall (0 : ℝ) 1)) :=
    isCompact_Icc.prod (isCompact_closedBall 0 1)
  obtain ⟨M, hM⟩ := hcomp.bddAbove_image
    (f := fun p : ℝ × ℝ ↦ ‖deriv θ (p.1 + p.2)‖)
    (hθ'_cont.comp (continuous_fst.add continuous_snd)).norm.continuousOn
  have hderiv_int :
      HasDerivAt (fun t : ℝ ↦ ∫ x in (0 : ℝ)..(2 * Real.pi), Real.sin (θ (x + t) - θ x))
        (∫ x in (0 : ℝ)..(2 * Real.pi), deriv θ x) 0 := by
    have hmain := intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume)
      (F := fun t x ↦ Real.sin (θ (x + t) - θ x))
      (F' := fun t x ↦ Real.cos (θ (x + t) - θ x) * deriv θ (x + t))
      (a := 0) (b := 2 * Real.pi) (x₀ := 0)
      (bound := fun _ ↦ |M| + 1)
      (Metric.ball_mem_nhds 0 zero_lt_one) ?_ ?_ ?_ ?_ ?_ ?_
    · have h2 := hmain.2
      have heq0 : (∫ x in (0 : ℝ)..(2 * Real.pi),
          Real.cos (θ (x + 0) - θ x) * deriv θ (x + 0)) =
          ∫ x in (0 : ℝ)..(2 * Real.pi), deriv θ x := by
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        simp
      rwa [heq0] at h2
    · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t _
      have h1 : Continuous (fun x : ℝ ↦ θ (x + t)) :=
        hθ_diff.continuous.comp (continuous_id.add continuous_const)
      exact (Real.continuous_sin.comp (h1.sub hθ_diff.continuous)).aestronglyMeasurable
    · have h1 : Continuous (fun x : ℝ ↦ θ (x + 0)) :=
        hθ_diff.continuous.comp (continuous_id.add continuous_const)
      exact (Real.continuous_sin.comp
        (h1.sub hθ_diff.continuous)).intervalIntegrable 0 (2 * Real.pi)
    · have h1 : Continuous (fun x : ℝ ↦ θ (x + 0)) :=
        hθ_diff.continuous.comp (continuous_id.add continuous_const)
      have h2 : Continuous (fun x : ℝ ↦ deriv θ (x + 0)) :=
        hθ'_cont.comp (continuous_id.add continuous_const)
      exact ((Real.continuous_cos.comp (h1.sub hθ_diff.continuous)).mul h2).aestronglyMeasurable
    · rw [Set.uIoc_of_le Real.two_pi_pos.le]
      refine ae_of_all _ fun x hx t ht ↦ ?_
      have hp : (x, t) ∈ (Set.Icc (0 : ℝ) (2 * Real.pi)) ×ˢ (Metric.closedBall (0 : ℝ) 1) :=
        ⟨Set.Ioc_subset_Icc_self hx, Metric.ball_subset_closedBall ht⟩
      have hle : ‖deriv θ (x + t)‖ ≤ M := hM ⟨(x, t), hp, rfl⟩
      rw [Real.norm_eq_abs, abs_mul]
      calc |Real.cos (θ (x + t) - θ x)| * |deriv θ (x + t)|
          ≤ 1 * ‖deriv θ (x + t)‖ := by
            gcongr
            · exact Real.abs_cos_le_one _
            · exact (Real.norm_eq_abs _).ge
        _ ≤ M := by linarith
        _ ≤ |M| + 1 := by linarith [le_abs_self M]
    · exact intervalIntegrable_const
    · rw [Set.uIoc_of_le Real.two_pi_pos.le]
      refine ae_of_all _ fun x _ t _ ↦ ?_
      have h1 : HasDerivAt (fun s : ℝ ↦ θ (x + s) - θ x) (deriv θ (x + t)) t := by
        simpa using ((hθ_diff.differentiableAt.hasDerivAt.comp t
          ((hasDerivAt_id t).const_add x)).sub_const (θ x))
      simpa [mul_comm] using h1.sin
  have hftc : (∫ x in (0 : ℝ)..(2 * Real.pi), deriv θ x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x _ ↦ hθ_diff.differentiableAt.hasDerivAt) (hθ'_cont.intervalIntegrable 0 (2 * Real.pi))]
    have h0 := hper 0
    rw [zero_add] at h0
    linarith
  rw [hftc] at hderiv_int
  have htot := hderiv_int.const_mul ((2 * Real.pi)⁻¹)
  rw [mul_zero] at htot
  exact htot.deriv

/-! ### 2. Parseval Fourier Sine Expansion of $B_h(t)$ -/

/-- Continuity of the complex autocorrelation $A_h(t)$ for $h \in C(\mathbb{T}, \mathbb{C})$. -/
theorem continuous_complexAutocorrelation (h : C(Torus, ℂ)) :
    Continuous (complexAutocorrelation h) := by
  refine continuous_iff_continuousAt.mpr fun t₀ ↦ ?_
  refine continuousAt_of_dominated (bound := fun _ ↦ ‖h‖ ^ 2) ?_ ?_ (integrable_const _) ?_
  · refine Eventually.of_forall fun t ↦ ?_
    exact ((h.continuous.comp (continuous_id.add continuous_const)).mul
      (continuous_star.comp h.continuous)).aestronglyMeasurable
  · refine Eventually.of_forall fun t ↦ ae_of_all _ fun x ↦ ?_
    rw [norm_mul, Complex.norm_conj, sq]
    exact mul_le_mul (h.norm_coe_le_norm _) (h.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
  · refine ae_of_all _ fun x ↦ ?_
    exact ((h.continuous.continuousAt.comp (continuous_const.add continuous_id).continuousAt).mul
      continuousAt_const)

/-- The $n$-th Fourier coefficient of $A_h(t) = \int_{\mathbb{T}} h(x + t)\overline{h(x)}\,
\frac{dx}{2\pi}$ is $|\widehat{h}(n)|^2$. -/
theorem fourierCoeff_complexAutocorrelation (h : C(Torus, ℂ)) (n : ℤ) :
    fourierCoeff (complexAutocorrelation h) n = (‖fourierCoeff h n‖ ^ 2 : ℂ) := by
  rw [fourierCoeff]
  unfold complexAutocorrelation
  simp_rw [smul_eq_mul]
  have hprod : Integrable (fun p : Torus × Torus ↦
      fourier (-n) p.1 * (h (p.2 + p.1) * starRingEnd ℂ (h p.2)))
      (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) := by
    refine Integrable.of_bound ?_ (‖h‖ ^ 2) (ae_of_all _ fun p ↦ ?_)
    · exact ((map_continuous (fourier (-n))).comp continuous_fst).aestronglyMeasurable.mul
        ((h.continuous.comp (continuous_snd.add continuous_fst)).aestronglyMeasurable.mul
          (continuous_star.comp (h.continuous.comp continuous_snd)).aestronglyMeasurable)
    · rw [norm_mul, norm_mul, fourier_apply, Circle.norm_coe, one_mul, Complex.norm_conj, sq]
      exact mul_le_mul (h.norm_coe_le_norm _) (h.norm_coe_le_norm _) (norm_nonneg _) (norm_nonneg _)
  have hpull : (∫ t : Torus, fourier (-n) t *
      (∫ x : Torus, h (x + t) * starRingEnd ℂ (h x) ∂AddCircle.haarAddCircle)
      ∂AddCircle.haarAddCircle) =
      ∫ t : Torus, ∫ x : Torus,
        fourier (-n) t * (h (x + t) * starRingEnd ℂ (h x)) ∂AddCircle.haarAddCircle
      ∂AddCircle.haarAddCircle := by
    refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
    exact (integral_const_mul _ _).symm
  rw [hpull, integral_integral_swap hprod]
  have hinner (x : Torus) :
      (∫ t : Torus, fourier (-n) t * (h (x + t) * starRingEnd ℂ (h x)) ∂AddCircle.haarAddCircle) =
        (starRingEnd ℂ (h x) * fourier n x) * fourierCoeff h n := by
    have hshift :
        (∫ t : Torus, fourier (-n) t * (h (x + t) * starRingEnd ℂ (h x)) ∂AddCircle.haarAddCircle) =
        ∫ y : Torus, (starRingEnd ℂ (h x) * fourier n x) * (fourier (-n) y * h y)
          ∂AddCircle.haarAddCircle := by
      have htrans := integral_add_left_eq_self
        (μ := AddCircle.haarAddCircle)
        (fun y : Torus ↦ (starRingEnd ℂ (h x) * fourier n x) * (fourier (-n) y * h y)) x
      refine (integral_congr_ae (ae_of_all _ fun t ↦ ?_)).trans htrans
      have hchar : fourier n x * fourier (-n) (x + t) = fourier (-n) t := by
        induction x using QuotientAddGroup.induction_on' with
        | H x =>
          induction t using QuotientAddGroup.induction_on' with
          | H t =>
            rw [← AddCircle.coe_add, fourier_coe_apply, fourier_coe_apply, fourier_coe_apply,
              ← Complex.exp_add]
            congr 1
            push_cast
            ring
      calc fourier (-n) t * (h (x + t) * starRingEnd ℂ (h x))
          = (fourier n x * fourier (-n) (x + t)) * (h (x + t) * starRingEnd ℂ (h x)) := by
            rw [hchar]
        _ = (starRingEnd ℂ (h x) * fourier n x) * (fourier (-n) (x + t) * h (x + t)) := by ring
    rw [hshift, integral_const_mul, fourierCoeff]
    simp [smul_eq_mul]
  simp_rw [hinner]
  rw [integral_mul_const]
  have hconj_coeff :
      (∫ x : Torus, starRingEnd ℂ (h x) * fourier n x ∂AddCircle.haarAddCircle) =
        starRingEnd ℂ (fourierCoeff h n) := by
    rw [fourierCoeff, ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [smul_eq_mul, map_mul, ← fourier_neg, neg_neg, mul_comm]
  rw [hconj_coeff, Complex.conj_mul']

/-- Summability of $|\widehat{h}(n)|^2$ over $n \in \mathbb{Z}$ for
$h \in C(\mathbb{T}, \mathbb{C})$. -/
theorem summable_norm_sq_fourierCoeff (h : C(Torus, ℂ)) :
    Summable (fun n : ℤ ↦ ‖fourierCoeff h n‖ ^ 2) := by
  let hLp := ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ h
  have hsum := hasSum_sq_fourierCoeff hLp
  have heq : (fun i : ℤ ↦ ‖fourierCoeff hLp i‖ ^ 2) = fun i : ℤ ↦ ‖fourierCoeff h i‖ ^ 2 := by
    ext i
    rw [fourierCoeff_toLp]
  rw [heq] at hsum
  exact hsum.summable

/-- Parseval series for the complex autocorrelation $A_h(t)$ at every $t \in \mathbb{T}$. -/
theorem hasSum_complexAutocorrelation (h : C(Torus, ℂ)) (t : Torus) :
    HasSum (fun n : ℤ ↦ (‖fourierCoeff h n‖ ^ 2 : ℂ) * fourier n t)
      (complexAutocorrelation h t) := by
  let A : C(Torus, ℂ) := ⟨complexAutocorrelation h, continuous_complexAutocorrelation h⟩
  have hsum_coeff : Summable (fourierCoeff A) := by
    have h1 : Summable (fun n : ℤ ↦ ((‖fourierCoeff h n‖ ^ 2 : ℝ) : ℂ)) :=
      Complex.ofRealCLM.summable (summable_norm_sq_fourierCoeff h)
    refine h1.congr fun n ↦ ?_
    change ((‖fourierCoeff h n‖ ^ 2 : ℝ) : ℂ) = fourierCoeff (complexAutocorrelation h) n
    rw [fourierCoeff_complexAutocorrelation]
    push_cast
    rfl
  have hpt := has_pointwise_sum_fourier_series_of_summable hsum_coeff t
  refine hpt.congr_fun fun n ↦ ?_
  rw [smul_eq_mul]
  congr 1
  exact (fourierCoeff_complexAutocorrelation h n).symm

/-- Equation (`eq:B-sine-series`): Parseval sine expansion of $B_h((t : \mathbb{T}))$ over
$n \in \mathbb{Z}$. -/
theorem hasSum_imagAutocorrelation_int (h : C(Torus, ℂ)) (t : ℝ) :
    HasSum (fun n : ℤ ↦ ‖fourierCoeff h n‖ ^ 2 * Real.sin ((n : ℝ) * t))
      (imagAutocorrelation h (t : Torus)) := by
  have h1 := Complex.imCLM.hasSum (hasSum_complexAutocorrelation h (t : Torus))
  refine h1.congr_fun fun n ↦ ?_
  rw [Complex.imCLM_apply, ← Complex.ofReal_pow, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero]
  congr 1
  rw [fourier_coe_apply]
  have hpi : (2 * Real.pi : ℂ) ≠ 0 := by
    norm_cast
    exact Real.two_pi_pos.ne'
  have harg : (2 * (Real.pi : ℂ) * Complex.I * (n : ℂ) * (t : ℂ) / ((2 * Real.pi : ℝ) : ℂ)) =
      (((n : ℝ) * t : ℝ) : ℂ) * Complex.I := by
    push_cast
    field_simp
  rw [harg, Complex.exp_ofReal_mul_I_im]

private lemma sum_Icc_neg_nat (g : ℤ → ℝ) (N : ℕ) :
    ∑ z ∈ Finset.Icc (-(N : ℤ)) N, g z =
      g 0 + (∑ n ∈ Finset.range N, g (n + 1 : ℕ)) +
        (∑ n ∈ Finset.range N, g (-((n + 1 : ℕ) : ℤ))) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hsplit : Finset.Icc (-((N + 1 : ℕ) : ℤ)) ((N + 1 : ℕ) : ℤ) =
        insert (-((N + 1 : ℕ) : ℤ))
          (insert ((N + 1 : ℕ) : ℤ) (Finset.Icc (-(N : ℤ)) N)) := by
      ext z
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [hsplit, Finset.sum_insert, Finset.sum_insert, ih, Finset.sum_range_succ,
      Finset.sum_range_succ]
    · push_cast; ring
    · simp only [Finset.mem_Icc]; omega
    · simp only [Finset.mem_insert, Finset.mem_Icc]; omega

private lemma hasSum_nat_of_int {g : ℤ → ℝ} {s : ℝ} (hg : HasSum g s) (hg0 : g 0 = 0) :
    HasSum (fun n : ℕ ↦ g (n + 1 : ℕ) + g (-((n + 1 : ℕ) : ℤ))) s := by
  have hpos : Summable (fun n : ℕ ↦ g (n + 1 : ℕ)) :=
    hg.summable.comp_injective fun i j hij ↦ by omega
  have hneg : Summable (fun n : ℕ ↦ g (-((n + 1 : ℕ) : ℤ))) :=
    hg.summable.comp_injective fun i j hij ↦ by omega
  have htot := hpos.hasSum.add hneg.hasSum
  have hcof : Tendsto (fun N : ℕ ↦ Finset.Icc (-(N : ℤ)) N) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun F ↦ ⟨F.sup Int.natAbs, fun N hN z hz ↦ by
      have hle : z.natAbs ≤ N := (Finset.le_sup (f := Int.natAbs) hz).trans hN
      simp only [Finset.mem_Icc]
      omega⟩
  have hlim1 : Tendsto (fun N : ℕ ↦ ∑ z ∈ Finset.Icc (-(N : ℤ)) N, g z) atTop (𝓝 s) :=
    hg.comp hcof
  have hlim2 : Tendsto (fun N : ℕ ↦ ∑ z ∈ Finset.Icc (-(N : ℤ)) N, g z) atTop
      (𝓝 ((∑' n : ℕ, g (n + 1 : ℕ)) + (∑' n : ℕ, g (-((n + 1 : ℕ) : ℤ))))) := by
    have h12 := hpos.hasSum.tendsto_sum_nat.add hneg.hasSum.tendsto_sum_nat
    refine h12.congr fun N ↦ ?_
    rw [sum_Icc_neg_nat, hg0, zero_add]
  have hs_eq := tendsto_nhds_unique hlim1 hlim2
  rwa [← hs_eq] at htot

/-- Equation (`eq:B-sine-series`) folded onto positive frequencies $n \ge 1$:
$B_h((t : \mathbb{T})) = \sum_{n=0}^\infty \left(|\widehat{h}(n+1)|^2 -
|\widehat{h}(-(n+1))|^2\right) \sin((n+1)t)$. -/
theorem hasSum_imagAutocorrelation_nat (h : C(Torus, ℂ)) (t : ℝ) :
    HasSum (fun n : ℕ ↦
      (‖fourierCoeff h (n + 1 : ℕ)‖ ^ 2 -
          ‖fourierCoeff h (-(n + 1 : ℤ))‖ ^ 2) *
        Real.sin (((n + 1 : ℕ) : ℝ) * t))
      (imagAutocorrelation h (t : Torus)) := by
  have hint := hasSum_nat_of_int (hasSum_imagAutocorrelation_int h t) (by simp)
  refine hint.congr_fun fun n ↦ ?_
  push_cast
  have hsin : Real.sin (-(((n : ℝ) + 1) * t)) = -Real.sin (((n : ℝ) + 1) * t) :=
    Real.sin_neg _
  rw [show (-((n : ℝ) + 1)) * t = -(((n : ℝ) + 1) * t) by ring, hsin]
  ring

/-- Orthogonality of $\sin((n+1)t)$ and $\sin((m+1)t)$ on $\mathbb{T}$ with normalized Haar
measure. -/
theorem integral_sin_mul_sin_torus (n m : ℕ) :
    (∫ t : ℝ in (0 : ℝ)..(2 * Real.pi),
      Real.sin (((n + 1 : ℕ) : ℝ) * t) * Real.sin (((m + 1 : ℕ) : ℝ) * t)) *
      (2 * Real.pi)⁻¹ = if n = m then (1 / 2 : ℝ) else 0 := by
  have hprod (t : ℝ) :
      Real.sin (((n + 1 : ℕ) : ℝ) * t) * Real.sin (((m + 1 : ℕ) : ℝ) * t) =
        (Real.cos ((((n + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) * t) -
          Real.cos ((((n + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ)) * t)) / 2 := by
    have h2sin := Real.two_mul_sin_mul_sin (((n + 1 : ℕ) : ℝ) * t) (((m + 1 : ℕ) : ℝ) * t)
    rw [show (((n + 1 : ℕ) : ℝ) * t - ((m + 1 : ℕ) : ℝ) * t) =
        (((n + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) * t by ring,
      show (((n + 1 : ℕ) : ℝ) * t + ((m + 1 : ℕ) : ℝ) * t) =
        (((n + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ)) * t by ring] at h2sin
    linarith
  have hint_cos_k (k : ℤ) (hk : k ≠ 0) :
      (∫ t : ℝ in (0 : ℝ)..(2 * Real.pi), Real.cos ((k : ℝ) * t)) = 0 := by
    have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hprim (t : ℝ) : HasDerivAt (fun s : ℝ ↦ Real.sin ((k : ℝ) * s) / (k : ℝ))
        (Real.cos ((k : ℝ) * t)) t := by
      have hd : HasDerivAt (fun s : ℝ ↦ (k : ℝ) * s) (k : ℝ) t := by
        simpa using (hasDerivAt_id t).const_mul (k : ℝ)
      simpa [mul_div_cancel_right₀ _ hk'] using (HasDerivAt.sin hd).div_const (k : ℝ)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hprim t)
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
    have hsin0 : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
      rw [show (k : ℝ) * (2 * Real.pi) = (k : ℝ) * (2 * Real.pi) + 0 by ring]
      simpa using Real.sin_add_int_mul_two_pi 0 k
    simp [hsin0]
  simp_rw [hprod, div_eq_mul_inv]
  rw [intervalIntegral.integral_mul_const,
    intervalIntegral.integral_sub
      (f := fun t : ℝ ↦ Real.cos ((((n + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) * t))
      (g := fun t : ℝ ↦ Real.cos ((((n + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ)) * t))
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)
      ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  have hsum_ne : (((n + 1 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ)) ≠ 0 := by omega
  have hcos_plus : (∫ t : ℝ in (0 : ℝ)..(2 * Real.pi),
      Real.cos ((((n + 1 : ℕ) : ℝ) + ((m + 1 : ℕ) : ℝ)) * t)) = 0 := by
    simpa using hint_cos_k (((n + 1 : ℕ) : ℤ) + ((m + 1 : ℕ) : ℤ)) hsum_ne
  rw [hcos_plus, sub_zero]
  split_ifs with hnm
  · subst hnm
    simp only [sub_self, zero_mul, Real.cos_zero, intervalIntegral.integral_const, sub_zero,
      smul_eq_mul]
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    field_simp
  · have hdiff_ne : (((n + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ)) ≠ 0 := by omega
    have hcos_minus : (∫ t : ℝ in (0 : ℝ)..(2 * Real.pi),
        Real.cos ((((n + 1 : ℕ) : ℝ) - ((m + 1 : ℕ) : ℝ)) * t)) = 0 := by
      simpa using hint_cos_k (((n + 1 : ℕ) : ℤ) - ((m + 1 : ℕ) : ℤ)) hdiff_ne
    rw [hcos_minus]
    ring

/-- Line 775 identity: for every $h \in C(\mathbb{T}, \mathbb{C})$ and every $m \ge 0$
(frequency $m + 1 \ge 1$),
$2 \int_{\mathbb{T}} B_h(t) \sin((m+1)t)\,\frac{dt}{2\pi} = |\widehat{h}(m+1)|^2 -
|\widehat{h}(-(m+1))|^2$. -/
theorem two_mul_integral_imagAutocorrelation_mul_sin (h : C(Torus, ℂ)) (m : ℕ) :
    2 * ((2 * Real.pi)⁻¹ * ∫ t : ℝ in (0 : ℝ)..(2 * Real.pi),
      imagAutocorrelation h (t : Torus) * Real.sin (((m + 1 : ℕ) : ℝ) * t)) =
      ‖fourierCoeff h (m + 1 : ℕ)‖ ^ 2 - ‖fourierCoeff h (-(m + 1 : ℤ))‖ ^ 2 := by
  let a : ℕ → ℝ := fun n ↦
    ‖fourierCoeff h (n + 1 : ℕ)‖ ^ 2 - ‖fourierCoeff h (-(n + 1 : ℤ))‖ ^ 2
  have ha_summable : Summable (fun n : ℕ ↦ |a n|) := by
    have hs := summable_norm_sq_fourierCoeff h
    have hpos : Summable (fun n : ℕ ↦ ‖fourierCoeff h (n + 1 : ℕ)‖ ^ 2) :=
      hs.comp_injective fun i j hij ↦ by omega
    have hneg : Summable (fun n : ℕ ↦ ‖fourierCoeff h (-(n + 1 : ℤ))‖ ^ 2) :=
      hs.comp_injective fun i j hij ↦ by omega
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) (hpos.add hneg)
    exact (abs_sub _ _).trans_eq (by
      rw [abs_of_nonneg (sq_nonneg _), abs_of_nonneg (sq_nonneg _)])
  have hhasSum : HasSum (fun n : ℕ ↦
      ∫ t : ℝ in (0 : ℝ)..(2 * Real.pi),
        (a n * Real.sin (((n + 1 : ℕ) : ℝ) * t)) * Real.sin (((m + 1 : ℕ) : ℝ) * t))
      (∫ t : ℝ in (0 : ℝ)..(2 * Real.pi),
        imagAutocorrelation h (t : Torus) * Real.sin (((m + 1 : ℕ) : ℝ) * t)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (bound := fun n _ ↦ |a n|) ?_ ?_ (ae_of_all _ fun _ _ ↦ ha_summable)
      intervalIntegrable_const
      (ae_of_all _ fun t _ ↦ ?_)
    · intro n
      exact ((continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).aestronglyMeasurable
    · intro n
      refine ae_of_all _ fun t _ ↦ ?_
      rw [Real.norm_eq_abs, abs_mul, abs_mul]
      calc |a n| * |Real.sin (((n + 1 : ℕ) : ℝ) * t)| * |Real.sin (((m + 1 : ℕ) : ℝ) * t)|
          ≤ |a n| * 1 * 1 := by
            gcongr
            · exact Real.abs_sin_le_one _
            · exact Real.abs_sin_le_one _
        _ = |a n| := by ring
    · exact (hasSum_imagAutocorrelation_nat h t).mul_right _
  have htsum := hhasSum.tsum_eq
  rw [← htsum]
  have hterm (n : ℕ) :
      (∫ t : ℝ in (0 : ℝ)..(2 * Real.pi),
        (a n * Real.sin (((n + 1 : ℕ) : ℝ) * t)) * Real.sin (((m + 1 : ℕ) : ℝ) * t)) =
      a n * ∫ t : ℝ in (0 : ℝ)..(2 * Real.pi),
        Real.sin (((n + 1 : ℕ) : ℝ) * t) * Real.sin (((m + 1 : ℕ) : ℝ) * t) := by
    simp_rw [mul_assoc]
    exact intervalIntegral.integral_const_mul _ _
  simp_rw [hterm]
  rw [← tsum_mul_left, ← tsum_mul_left]
  have hsingle (n : ℕ) :
      2 * ((2 * Real.pi)⁻¹ * (a n * ∫ t : ℝ in (0 : ℝ)..(2 * Real.pi),
        Real.sin (((n + 1 : ℕ) : ℝ) * t) * Real.sin (((m + 1 : ℕ) : ℝ) * t))) =
      if n = m then a m else 0 := by
    have horth := integral_sin_mul_sin_torus n m
    calc 2 * ((2 * Real.pi)⁻¹ * (a n * ∫ t : ℝ in (0 : ℝ)..(2 * Real.pi),
            Real.sin (((n + 1 : ℕ) : ℝ) * t) * Real.sin (((m + 1 : ℕ) : ℝ) * t)))
        = 2 * a n * ((∫ t : ℝ in (0 : ℝ)..(2 * Real.pi),
            Real.sin (((n + 1 : ℕ) : ℝ) * t) * Real.sin (((m + 1 : ℕ) : ℝ) * t)) *
            (2 * Real.pi)⁻¹) := by ring
      _ = 2 * a n * (if n = m then (1 / 2 : ℝ) else 0) := by rw [horth]
      _ = if n = m then a m else 0 := by
          split_ifs with hnm
          · subst hnm
            simp
            ring
          · simp
  simp_rw [hsingle, tsum_ite_eq]
  dsimp only [a]

/-! ### 3. Quadratic Multiplier Functional $Q_q(f)$ -/

/-- Equation (`eq:Qq`): quadratic Fourier multiplier functional
$Q_q(f) := \sum_{n \in \mathbb{Z}} q(n) |\widehat{f}(n)|^2$. -/
noncomputable def quadMultiplier (q : ℤ → ℂ) (f : Torus → ℂ) : ℂ :=
  ∑' n : ℤ, q n * (‖fourierCoeff f n‖ ^ 2 : ℂ)

theorem quadMultiplier_def (q : ℤ → ℂ) (f : Torus → ℂ) :
    quadMultiplier q f = ∑' n : ℤ, q n * (‖fourierCoeff f n‖ ^ 2 : ℂ) := rfl

/-- Summability of $q(n) |\widehat{f}(n)|^2$ when $q$ is bounded and
$f \in C(\mathbb{T}, \mathbb{C})$. -/
theorem summable_quadMultiplier {q : ℤ → ℂ} {M : ℝ} (hq : ∀ n : ℤ, ‖q n‖ ≤ M)
    (f : C(Torus, ℂ)) :
    Summable (fun n : ℤ ↦ q n * (‖fourierCoeff f n‖ ^ 2 : ℂ)) := by
  have hM0 : 0 ≤ M := (norm_nonneg (q 0)).trans (hq 0)
  refine Summable.of_norm_bounded ((summable_norm_sq_fourierCoeff f).mul_left M) fun n ↦ ?_
  rw [norm_mul, ← Complex.ofReal_pow, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
  exact mul_le_mul_of_nonneg_right (hq n) (sq_nonneg _)

/-- Equation (`eq:Qq-odd`): when $q(n) = s(n) \in \mathbb{R}$ is real-valued and odd
($s(-n) = -s(n)$), $Q_q(f)$ is real and equals
$\sum_{n=0}^\infty s(n+1) (|\widehat{f}(n+1)|^2 - |\widehat{f}(-(n+1))|^2)$. -/
theorem quadMultiplier_real_odd {s : ℤ → ℝ} (hs_odd : ∀ n : ℤ, s (-n) = -s n)
    {M : ℝ} (hs_bdd : ∀ n : ℤ, |s n| ≤ M) (f : C(Torus, ℂ)) :
    quadMultiplier (fun n ↦ (s n : ℂ)) f =
      ((∑' n : ℕ, s (n + 1 : ℕ) *
        (‖fourierCoeff f (n + 1 : ℕ)‖ ^ 2 - ‖fourierCoeff f (-(n + 1 : ℤ))‖ ^ 2) : ℝ) : ℂ) := by
  have hsum_c : Summable (fun n : ℤ ↦ ((s n * ‖fourierCoeff f n‖ ^ 2 : ℝ) : ℂ)) := by
    refine (summable_quadMultiplier (q := fun n ↦ (s n : ℂ)) (M := M) (fun n ↦ ?_) f).congr
      fun n ↦ ?_
    · simpa [Complex.norm_real] using hs_bdd n
    · push_cast; rfl
  have hsum_r : Summable (fun n : ℤ ↦ s n * ‖fourierCoeff f n‖ ^ 2) :=
    Complex.summable_ofReal.mp hsum_c
  rw [quadMultiplier_def]
  have hcast : (∑' n : ℤ, (s n : ℂ) * (‖fourierCoeff f n‖ ^ 2 : ℂ)) =
      ((∑' n : ℤ, s n * ‖fourierCoeff f n‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    congr 1
    ext n
    push_cast
    rfl
  rw [hcast]
  congr 1
  have hs0 : s 0 = 0 := by
    have h0 := hs_odd 0
    simp only [neg_zero] at h0
    linarith
  have hnat := (hasSum_nat_of_int hsum_r.hasSum (by simp [hs0])).tsum_eq
  rw [← hnat]
  congr 1
  ext n
  have hodd : s (-((n + 1 : ℕ) : ℤ)) = -s (n + 1 : ℕ) := hs_odd (n + 1 : ℕ)
  rw [hodd]
  push_cast
  ring

/-- Conjugation symmetry of Fourier coefficient norms:
$|\widehat{\overline{f}}(n)| = |\widehat{f}(-n)|$. -/
theorem norm_fourierCoeff_conj (f : Torus → ℂ) (n : ℤ) :
    ‖fourierCoeff (fun x ↦ starRingEnd ℂ (f x)) n‖ = ‖fourierCoeff f (-n)‖ := by
  have heq : fourierCoeff (fun x ↦ starRingEnd ℂ (f x)) n =
      starRingEnd ℂ (fourierCoeff f (-n)) := by
    rw [fourierCoeff, fourierCoeff, ← integral_conj]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    dsimp only
    rw [smul_eq_mul, smul_eq_mul, map_mul, ← fourier_neg, neg_neg, mul_comm]
  rw [heq, Complex.norm_conj]

/-- Line 1088 $L^2$-continuity bound for $Q_q$: for $f, h \in C(\mathbb{T}, \mathbb{C})$ with
$|f(x)| = |h(x)| = 1$ and $\sup_n \|q(n)\| \le M_q$,
$\|Q_q(f) - Q_q(h)\| \le 2 M_q \|f - h\|_{L^2(\mathbb{T})}$. -/
theorem norm_quadMultiplier_sub_le_of_unit {q : ℤ → ℂ} {Mq : ℝ} (hq : ∀ n : ℤ, ‖q n‖ ≤ Mq)
    (f h : C(Torus, ℂ)) (hf : ∀ x : Torus, ‖f x‖ = 1) (hh : ∀ x : Torus, ‖h x‖ = 1) :
    ‖quadMultiplier q f - quadMultiplier q h‖ ≤
      2 * Mq * (∫ x : Torus, ‖f x - h x‖ ^ 2 ∂AddCircle.haarAddCircle) ^ (1 / 2 : ℝ) := by
  have hMq0 : 0 ≤ Mq := (norm_nonneg (q 0)).trans (hq 0)
  have hsf := summable_quadMultiplier hq f
  have hsh := summable_quadMultiplier hq h
  rw [quadMultiplier_def, quadMultiplier_def, ← hsf.tsum_sub hsh]
  have hterm_summable :
      Summable (fun n : ℤ ↦ Mq * (‖fourierCoeff f n‖ + ‖fourierCoeff h n‖) *
        ‖fourierCoeff (f - h) n‖) := by
    have h1 : Summable (fun n : ℤ ↦ ‖fourierCoeff f n‖ ^ 2 + ‖fourierCoeff h n‖ ^ 2 +
        2 * ‖fourierCoeff (f - h) n‖ ^ 2) :=
      ((summable_norm_sq_fourierCoeff f).add (summable_norm_sq_fourierCoeff h)).add
        ((summable_norm_sq_fourierCoeff (f - h)).mul_left 2)
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_) (h1.mul_left Mq)
    have hamgm : (‖fourierCoeff f n‖ + ‖fourierCoeff h n‖) * ‖fourierCoeff (f - h) n‖ ≤
        ‖fourierCoeff f n‖ ^ 2 + ‖fourierCoeff h n‖ ^ 2 + 2 * ‖fourierCoeff (f - h) n‖ ^ 2 := by
      nlinarith [sq_nonneg (‖fourierCoeff f n‖ - ‖fourierCoeff (f - h) n‖),
        sq_nonneg (‖fourierCoeff h n‖ - ‖fourierCoeff (f - h) n‖)]
    calc Mq * (‖fourierCoeff f n‖ + ‖fourierCoeff h n‖) * ‖fourierCoeff (f - h) n‖
        = Mq * ((‖fourierCoeff f n‖ + ‖fourierCoeff h n‖) * ‖fourierCoeff (f - h) n‖) := by ring
      _ ≤ Mq * (‖fourierCoeff f n‖ ^ 2 + ‖fourierCoeff h n‖ ^ 2 +
            2 * ‖fourierCoeff (f - h) n‖ ^ 2) := mul_le_mul_of_nonneg_left hamgm hMq0
  have hbound (n : ℤ) :
      ‖q n * (‖fourierCoeff f n‖ ^ 2 : ℂ) - q n * (‖fourierCoeff h n‖ ^ 2 : ℂ)‖ ≤
        Mq * (‖fourierCoeff f n‖ + ‖fourierCoeff h n‖) * ‖fourierCoeff (f - h) n‖ := by
    rw [← mul_sub, norm_mul]
    have hdiff : ‖(‖fourierCoeff f n‖ ^ 2 : ℂ) - (‖fourierCoeff h n‖ ^ 2 : ℂ)‖ ≤
        (‖fourierCoeff f n‖ + ‖fourierCoeff h n‖) * ‖fourierCoeff (f - h) n‖ := by
      have hsq : (‖fourierCoeff f n‖ ^ 2 : ℂ) - (‖fourierCoeff h n‖ ^ 2 : ℂ) =
          (((‖fourierCoeff f n‖ + ‖fourierCoeff h n‖) *
            (‖fourierCoeff f n‖ - ‖fourierCoeff h n‖) : ℝ) : ℂ) := by
        push_cast; ring
      rw [hsq, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity)]
      gcongr
      have hf_sub : fourierCoeff f n - fourierCoeff h n = fourierCoeff (f - h) n := by
        rw [fourierCoeff, fourierCoeff, fourierCoeff, ← integral_sub]
        · refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
          dsimp only
          rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, ← mul_sub]
          rfl
        · exact (f.continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).fourier_smul _
        · exact (h.continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)).fourier_smul _
      rw [← hf_sub]
      exact abs_norm_sub_norm_le _ _
    calc ‖q n‖ * ‖(‖fourierCoeff f n‖ ^ 2 : ℂ) - (‖fourierCoeff h n‖ ^ 2 : ℂ)‖
        ≤ Mq * ((‖fourierCoeff f n‖ + ‖fourierCoeff h n‖) * ‖fourierCoeff (f - h) n‖) :=
          mul_le_mul (hq n) hdiff (norm_nonneg _) hMq0
      _ = Mq * (‖fourierCoeff f n‖ + ‖fourierCoeff h n‖) * ‖fourierCoeff (f - h) n‖ := by ring
  have htsum_le :
      ‖∑' n : ℤ, (q n * (‖fourierCoeff f n‖ ^ 2 : ℂ) - q n * (‖fourierCoeff h n‖ ^ 2 : ℂ))‖ ≤
        ∑' n : ℤ, Mq * (‖fourierCoeff f n‖ + ‖fourierCoeff h n‖) * ‖fourierCoeff (f - h) n‖ :=
    (norm_tsum_le_tsum_norm (hterm_summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound)).trans
      (Summable.tsum_le_tsum hbound
        (hterm_summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound) hterm_summable)
  have hparseval (g : C(Torus, ℂ)) :
      ∑' n : ℤ, ‖fourierCoeff g n‖ ^ 2 = ∫ x : Torus, ‖g x‖ ^ 2 ∂AddCircle.haarAddCircle := by
    let gLp : Lp ℂ 2 AddCircle.haarAddCircle := ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ g
    have h := tsum_sq_fourierCoeff gLp
    have heq : (fun i : ℤ ↦ ‖fourierCoeff gLp i‖ ^ 2) =
        fun i : ℤ ↦ ‖fourierCoeff g i‖ ^ 2 := by
      ext i
      rw [fourierCoeff_toLp]
    rw [heq] at h
    have hcoe : (gLp : Torus → ℂ) =ᵐ[AddCircle.haarAddCircle] g :=
      ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) (μ := AddCircle.haarAddCircle) g
    refine h.trans (integral_congr_ae (hcoe.mono fun x hx ↦ ?_))
    dsimp only
    rw [hx]
  have hpf : ∑' n : ℤ, ‖fourierCoeff f n‖ ^ 2 = 1 := by
    rw [hparseval f]
    simp [hf]
  have hph : ∑' n : ℤ, ‖fourierCoeff h n‖ ^ 2 = 1 := by
    rw [hparseval h]
    simp [hh]
  have hcs (g : C(Torus, ℂ)) (hg1 : ∑' n : ℤ, ‖fourierCoeff g n‖ ^ 2 = 1) :
      ∑' n : ℤ, ‖fourierCoeff g n‖ * ‖fourierCoeff (f - h) n‖ ≤
        (∫ x : Torus, ‖f x - h x‖ ^ 2 ∂AddCircle.haarAddCircle) ^ (1 / 2 : ℝ) := by
    set E := ∫ x : Torus, ‖f x - h x‖ ^ 2 ∂AddCircle.haarAddCircle
    have hE0 : 0 ≤ E := integral_nonneg fun _ ↦ sq_nonneg _
    rcases eq_or_lt_of_le hE0 with hEzero | hEpos
    · have hzero : ∀ n : ℤ, ‖fourierCoeff (f - h) n‖ = 0 := by
        have hp := hparseval (f - h)
        change ∑' n : ℤ, ‖fourierCoeff (f - h) n‖ ^ 2 = E at hp
        rw [← hEzero] at hp
        intro n
        have hle := (summable_norm_sq_fourierCoeff (f - h)).le_tsum n fun _ _ ↦ sq_nonneg _
        rw [hp] at hle
        exact sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _))
      have hzero' (n : ℤ) : ‖fourierCoeff ((f : Torus → ℂ) - (h : Torus → ℂ)) n‖ = 0 := hzero n
      simp [← hEzero, hzero']
    · set R := E ^ (1 / 2 : ℝ)
      have hRpos : 0 < R := Real.rpow_pos_of_pos hEpos _
      have hRsq : R ^ 2 = E := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hE0]
        norm_num
      have hpt (n : ℤ) : ‖fourierCoeff g n‖ * ‖fourierCoeff (f - h) n‖ ≤
          (R / 2) * ‖fourierCoeff g n‖ ^ 2 + (1 / (2 * R)) * ‖fourierCoeff (f - h) n‖ ^ 2 := by
        have hsq : 0 ≤ (R * ‖fourierCoeff g n‖ - ‖fourierCoeff (f - h) n‖) ^ 2 := sq_nonneg _
        have h2R : 0 < 2 * R := by positivity
        refine sub_nonneg.mp ?_
        have hid : (R / 2) * ‖fourierCoeff g n‖ ^ 2 + (1 / (2 * R)) * ‖fourierCoeff (f - h) n‖ ^ 2 -
            ‖fourierCoeff g n‖ * ‖fourierCoeff (f - h) n‖ =
            (R * ‖fourierCoeff g n‖ - ‖fourierCoeff (f - h) n‖) ^ 2 / (2 * R) := by
          field_simp
          ring
        rw [hid]
        exact div_nonneg hsq h2R.le
      have hs_rhs : Summable (fun n : ℤ ↦
          (R / 2) * ‖fourierCoeff g n‖ ^ 2 + (1 / (2 * R)) * ‖fourierCoeff (f - h) n‖ ^ 2) :=
        ((summable_norm_sq_fourierCoeff g).mul_left _).add
          ((summable_norm_sq_fourierCoeff (f - h)).mul_left _)
      have hs_lhs : Summable (fun n : ℤ ↦ ‖fourierCoeff g n‖ * ‖fourierCoeff (f - h) n‖) :=
        Summable.of_nonneg_of_le (fun _ ↦ by positivity) hpt hs_rhs
      calc ∑' n : ℤ, ‖fourierCoeff g n‖ * ‖fourierCoeff (f - h) n‖
          ≤ ∑' n : ℤ, ((R / 2) * ‖fourierCoeff g n‖ ^ 2 +
              (1 / (2 * R)) * ‖fourierCoeff (f - h) n‖ ^ 2) :=
            hs_lhs.tsum_le_tsum hpt hs_rhs
        _ = (R / 2) * (∑' n : ℤ, ‖fourierCoeff g n‖ ^ 2) +
              (1 / (2 * R)) * (∑' n : ℤ, ‖fourierCoeff (f - h) n‖ ^ 2) := by
            rw [Summable.tsum_add ((summable_norm_sq_fourierCoeff g).mul_left _)
              ((summable_norm_sq_fourierCoeff (f - h)).mul_left _),
              tsum_mul_left, tsum_mul_left]
        _ = (R / 2) * 1 + (1 / (2 * R)) * R ^ 2 := by
            rw [hg1, hparseval (f - h)]
            change (R / 2) * 1 + (1 / (2 * R)) * E = _
            rw [hRsq]
        _ = R := by
            field_simp
            ring
  have hsplit : (∑' n : ℤ, Mq * (‖fourierCoeff f n‖ + ‖fourierCoeff h n‖) *
      ‖fourierCoeff (f - h) n‖) =
      Mq * ((∑' n : ℤ, ‖fourierCoeff f n‖ * ‖fourierCoeff (f - h) n‖) +
        (∑' n : ℤ, ‖fourierCoeff h n‖ * ‖fourierCoeff (f - h) n‖)) := by
    have hs1 : Summable (fun n : ℤ ↦ ‖fourierCoeff f n‖ * ‖fourierCoeff (f - h) n‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
        ((summable_norm_sq_fourierCoeff f).add (summable_norm_sq_fourierCoeff (f - h)))
      nlinarith [sq_nonneg (‖fourierCoeff f n‖ - ‖fourierCoeff (f - h) n‖)]
    have hs2 : Summable (fun n : ℤ ↦ ‖fourierCoeff h n‖ * ‖fourierCoeff (f - h) n‖) := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
        ((summable_norm_sq_fourierCoeff h).add (summable_norm_sq_fourierCoeff (f - h)))
      nlinarith [sq_nonneg (‖fourierCoeff h n‖ - ‖fourierCoeff (f - h) n‖)]
    have heq : (fun n : ℤ ↦ Mq * (‖fourierCoeff f n‖ + ‖fourierCoeff h n‖) *
        ‖fourierCoeff (f - h) n‖) =
        fun n : ℤ ↦ Mq * (‖fourierCoeff f n‖ * ‖fourierCoeff (f - h) n‖ +
          ‖fourierCoeff h n‖ * ‖fourierCoeff (f - h) n‖) := by
      ext n; ring
    rw [heq, tsum_mul_left, hs1.tsum_add hs2]
  calc ‖∑' n : ℤ, (q n * (‖fourierCoeff f n‖ ^ 2 : ℂ) - q n * (‖fourierCoeff h n‖ ^ 2 : ℂ))‖
      ≤ Mq * ((∑' n : ℤ, ‖fourierCoeff f n‖ * ‖fourierCoeff (f - h) n‖) +
          (∑' n : ℤ, ‖fourierCoeff h n‖ * ‖fourierCoeff (f - h) n‖)) := htsum_le.trans_eq hsplit
    _ ≤ Mq * ((∫ x : Torus, ‖f x - h x‖ ^ 2 ∂AddCircle.haarAddCircle) ^ (1 / 2 : ℝ) +
          (∫ x : Torus, ‖f x - h x‖ ^ 2 ∂AddCircle.haarAddCircle) ^ (1 / 2 : ℝ)) := by
        gcongr
        · exact hcs f hpf
        · exact hcs h hph
    _ = 2 * Mq * (∫ x : Torus, ‖f x - h x‖ ^ 2 ∂AddCircle.haarAddCircle) ^ (1 / 2 : ℝ) := by ring

end Papers.arxiv_2607_25862
