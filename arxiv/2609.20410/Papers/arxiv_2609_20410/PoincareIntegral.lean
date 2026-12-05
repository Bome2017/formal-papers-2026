module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Jacimovic, "Maximum Entropy
   Probability Distributions on Spheres with Fixed Mean Busemann Function and
   Holomorphic-Information-Geometric Model of Cognition", arXiv:2609.20410 (v1),
   https://arxiv.org/abs/2609.20410. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_20410.PoincareSlice

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Hypergeometric Normalizing Integral on Real Spheres

This module evaluates the spherical Busemann exponential normalizing integral
`∫ y, exp (λ β_y(w)) dσ(y) = Z(λ, ‖w‖²)` on `𝕊^{d-1}` (`d ≥ 2`) via holomorphic extension on the
open unit disc, the second-order Euler hypergeometric differential equation, and power-series
coefficient matching (`\label{normalizing_Poincare_sphere}`, Section 2.2.2 of Vladimir Jaćimović,
*Maximum entropy probability distributions on spheres with fixed mean Busemann function and
holomorphic-information-geometric model of cognition*, `arXiv:2609.20410v1`).

## Main declarations

* `Papers.arxiv_2609_20410.integral_exp_poincareBusemann`:
  evaluation of the real spherical normalizing integral
  `∫ y, exp (λ β_y(w)) dσ(y) = poincareNormConst d lam (‖w‖ ^ 2)` for `2 ≤ d`, `lam : ℝ`, and
  `‖w‖ < 1`.
* `Papers.arxiv_2609_20410.poincareNormConst_pos`:
  strict positivity of `poincareNormConst d lam (‖w‖ ^ 2)` for `2 ≤ d`, `lam : ℝ`, and `‖w‖ < 1`.

## Source correspondence

* Section 2.2.2 (`arXiv:2609.20410v1`, lines 325–339):
  `integral_exp_poincareBusemann`, `poincareNormConst_pos`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology Pointwise

namespace Papers.arxiv_2609_20410

/-! ### Holomorphic Extension, Euler ODE, and Spherical Normalizing Integral -/

section PoincareIntegral

private noncomputable def kernelC (lam : ℝ) (z : ℂ) (θ : ℝ) : ℂ :=
  ((1 - z * Complex.exp (Complex.I * θ)) ^ (-lam : ℂ)) *
    ((1 - z * Complex.exp (-Complex.I * θ)) ^ (-lam : ℂ))

private noncomputable def sphSliceC (k : ℕ) (lam : ℝ) (z : ℂ) : ℂ :=
  ∫ θ in (0 : ℝ)..Real.pi, ((Real.sin θ ^ k : ℝ) : ℂ) * kernelC lam z θ

private noncomputable def sphSliceR (k : ℕ) (lam : ℝ) (r : ℝ) : ℝ :=
  (sphSliceC k lam (r : ℂ)).re

private lemma one_sub_mul_cexp_mem_slitPlane {z : ℂ} (hz : ‖z‖ < 1) (θ : ℝ) :
    1 - z * Complex.exp (Complex.I * θ) ∈ Complex.slitPlane := by
  apply Complex.mem_slitPlane_iff.mpr
  left
  have hre : (z * Complex.exp (Complex.I * θ)).re ≤ ‖z‖ := by
    calc
      (z * Complex.exp (Complex.I * θ)).re ≤ ‖z * Complex.exp (Complex.I * θ)‖ :=
        Complex.re_le_norm _
      _ = ‖z‖ := by rw [norm_mul, Complex.norm_exp_I_mul_ofReal, mul_one]
  simp only [Complex.sub_re, Complex.one_re]
  linarith

private lemma one_sub_mul_cexp_neg_mem_slitPlane {z : ℂ} (hz : ‖z‖ < 1) (θ : ℝ) :
    1 - z * Complex.exp (-Complex.I * θ) ∈ Complex.slitPlane := by
  have h := one_sub_mul_cexp_mem_slitPlane hz (-θ)
  convert h using 4
  push_cast
  ring

private lemma mul_star_cpow_of_re_pos' {w : ℂ} (hw : 0 < w.re) (c : ℂ) :
    (w * star w) ^ c = w ^ c * (star w) ^ c := by
  have hw0 : w ≠ 0 := by
    intro h
    simp [h] at hw
  have hsw0 : star w ≠ 0 := star_ne_zero.mpr hw0
  have harg : w.arg + (star w).arg ∈ Set.Ioc (-Real.pi) Real.pi := by
    have hnot : w.arg ≠ Real.pi := by
      intro hpi
      have hre := Complex.cos_arg hw0
      rw [hpi, Real.cos_pi] at hre
      have hnorm : 0 < ‖w‖ := norm_pos_iff.mpr hw0
      have hre' : w.re = -‖w‖ := by
        have hmul := (div_eq_iff hnorm.ne').mp hre.symm
        linarith
      linarith
    have hconj : (star w).arg = -w.arg := by
      change (starRingEnd ℂ w).arg = -w.arg
      rw [Complex.arg_conj]
      by_cases h : w.arg = Real.pi
      · exact absurd h hnot
      · simp [h]
    rw [hconj, add_neg_cancel]
    exact ⟨neg_lt_zero.mpr Real.pi_pos, Real.pi_pos.le⟩
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hw0 hsw0),
    Complex.cpow_def_of_ne_zero hw0, Complex.cpow_def_of_ne_zero hsw0,
    Complex.log_mul hw0 hsw0 harg, add_mul, Complex.exp_add]

private lemma real_quad_pos {r : ℝ} (hr : |r| < 1) (θ : ℝ) :
    0 < 1 - 2 * r * Real.cos θ + r ^ 2 := by
  have h1 : 0 < (1 - |r|) ^ 2 := sq_pos_of_pos (sub_pos.mpr hr)
  have hcos : r * Real.cos θ ≤ |r| := by
    calc
      r * Real.cos θ ≤ |r * Real.cos θ| := le_abs_self _
      _ = |r| * |Real.cos θ| := abs_mul r _
      _ ≤ |r| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg r)
      _ = |r| := mul_one _
  have hsq : |r| ^ 2 = r ^ 2 := sq_abs r
  nlinarith

private lemma kernelC_ofReal_eq {r : ℝ} (hr : |r| < 1) (lam θ : ℝ) :
    kernelC lam (r : ℂ) θ = (((1 - 2 * r * Real.cos θ + r ^ 2) ^ (-lam) : ℝ) : ℂ) := by
  let w : ℂ := 1 - (r : ℂ) * Complex.exp (Complex.I * θ)
  have hsw : star w = 1 - (r : ℂ) * Complex.exp (-Complex.I * θ) := by
    change starRingEnd ℂ (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) = _
    rw [map_sub, map_one, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    simp [neg_mul]
  have hw_re : 0 < w.re := by
    have hre : w.re = 1 - r * Real.cos θ := by
      simp only [w, Complex.sub_re, Complex.one_re, mul_comm Complex.I (θ : ℂ), Complex.exp_mul_I]
      simp [Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    have hcos : r * Real.cos θ ≤ |r| := by
      calc
        r * Real.cos θ ≤ |r * Real.cos θ| := le_abs_self _
        _ = |r| * |Real.cos θ| := abs_mul r _
        _ ≤ |r| * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one θ) (abs_nonneg r)
        _ = |r| := mul_one _
    linarith
  have hprod : w * star w = ((1 - 2 * r * Real.cos θ + r ^ 2 : ℝ) : ℂ) := by
    rw [hsw]
    have hcos : ((Real.cos θ : ℝ) : ℂ) =
        (Complex.exp (Complex.I * θ) + Complex.exp (-Complex.I * θ)) / 2 := by
      rw [Complex.ofReal_cos, Complex.cos]
      congr 1; congr 1 <;> · congr 1; ring
    have hexp : Complex.exp (Complex.I * θ) * Complex.exp (-Complex.I * θ) = 1 := by
      rw [← Complex.exp_add, show Complex.I * (θ : ℂ) + -Complex.I * (θ : ℂ) = 0 by ring,
        Complex.exp_zero]
    push_cast [hcos]
    calc
      (1 - (r : ℂ) * Complex.exp (Complex.I * θ)) *
          (1 - (r : ℂ) * Complex.exp (-Complex.I * θ))
        = 1 - (r : ℂ) * Complex.exp (Complex.I * θ) - (r : ℂ) * Complex.exp (-Complex.I * θ) +
            (r : ℂ) ^ 2 * (Complex.exp (Complex.I * θ) * Complex.exp (-Complex.I * θ)) := by ring
      _ = 1 - 2 * (r : ℂ) *
            ((Complex.exp (Complex.I * θ) + Complex.exp (-Complex.I * θ)) / 2) + (r : ℂ) ^ 2 := by
          rw [hexp]; ring
  dsimp only [kernelC]
  rw [← hsw]
  change w ^ (-(lam : ℂ)) * (star w) ^ (-(lam : ℂ)) = _
  rw [← mul_star_cpow_of_re_pos' hw_re (-(lam : ℂ)), hprod, ← Complex.ofReal_neg,
    Complex.ofReal_cpow (real_quad_pos hr θ).le]

private lemma sphSliceR_eq_integral (k : ℕ) (lam : ℝ) {r : ℝ} (hr : |r| < 1) :
    sphSliceR k lam r =
      ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ k * (1 - 2 * r * Real.cos θ + r ^ 2) ^ (-lam) := by
  dsimp only [sphSliceR, sphSliceC]
  have hpt :
      (fun θ : ℝ ↦ ((Real.sin θ ^ k : ℝ) : ℂ) * kernelC lam (r : ℂ) θ) =
      fun θ : ℝ ↦ ((Real.sin θ ^ k * (1 - 2 * r * Real.cos θ + r ^ 2) ^ (-lam) : ℝ) : ℂ) := by
    ext θ
    rw [kernelC_ofReal_eq hr, Complex.ofReal_mul]
  rw [hpt]
  have hcont : Continuous (fun θ : ℝ ↦
      Real.sin θ ^ k * (1 - 2 * r * Real.cos θ + r ^ 2) ^ (-lam)) := by
    refine (Real.continuous_sin.pow k).mul ?_
    exact (by fun_prop : Continuous fun θ : ℝ ↦ 1 - 2 * r * Real.cos θ + r ^ 2).rpow
      continuous_const fun θ ↦ Or.inl (real_quad_pos hr θ).ne'
  have hcomm := Complex.reCLM.intervalIntegral_comp_comm
    ((Complex.continuous_ofReal.comp hcont).intervalIntegrable (μ := volume) 0 Real.pi)
  simpa only [Function.comp_apply, Complex.reCLM_apply, Complex.ofReal_re] using hcomm.symm

private lemma differentiableOn_sphSliceC (k : ℕ) (lam : ℝ) :
    DifferentiableOn ℂ (sphSliceC k lam) (Metric.ball (0 : ℂ) 1) := by
  intro z₀ hz₀
  let u : Set ℂ := Metric.ball (0 : ℂ) 1
  have hu : u ∈ 𝓝 z₀ := Metric.isOpen_ball.mem_nhds hz₀
  let F : ℂ → ℝ → ℂ := fun z θ ↦ ((Real.sin θ ^ k : ℝ) : ℂ) * kernelC lam z θ
  let F' : ℂ → ℝ → ℂ := fun z θ ↦
    ((Real.sin θ ^ k : ℝ) : ℂ) *
      (((-lam : ℂ) * (1 - z * Complex.exp (Complex.I * θ)) ^ ((-lam : ℂ) - 1) *
          (-Complex.exp (Complex.I * θ))) *
        (1 - z * Complex.exp (-Complex.I * θ)) ^ (-lam : ℂ) +
       (1 - z * Complex.exp (Complex.I * θ)) ^ (-lam : ℂ) *
        ((-lam : ℂ) * (1 - z * Complex.exp (-Complex.I * θ)) ^ ((-lam : ℂ) - 1) *
          (-Complex.exp (-Complex.I * θ))))
  have h_slit1 : ∀ p : ℂ × ℝ, p ∈ u ×ˢ Set.uIcc (0 : ℝ) Real.pi →
      1 - p.1 * Complex.exp (Complex.I * p.2) ∈ Complex.slitPlane := fun p hp ↦
    one_sub_mul_cexp_mem_slitPlane (by simpa [u, Metric.mem_ball, dist_zero_right] using hp.1) p.2
  have h_slit2 : ∀ p : ℂ × ℝ, p ∈ u ×ˢ Set.uIcc (0 : ℝ) Real.pi →
      1 - p.1 * Complex.exp (-Complex.I * p.2) ∈ Complex.slitPlane := fun p hp ↦
    one_sub_mul_cexp_neg_mem_slitPlane
      (by simpa [u, Metric.mem_ball, dist_zero_right] using hp.1) p.2
  have hF₁ : ContinuousOn F.uncurry (u ×ˢ Set.uIcc (0 : ℝ) Real.pi) := by
    have hc_sin : ContinuousOn (fun p : ℂ × ℝ ↦ ((Real.sin p.2 ^ k : ℝ) : ℂ))
        (u ×ˢ Set.uIcc 0 Real.pi) := by fun_prop
    have hc1 : ContinuousOn (fun p : ℂ × ℝ ↦
        (1 - p.1 * Complex.exp (Complex.I * p.2)) ^ (-lam : ℂ)) (u ×ˢ Set.uIcc 0 Real.pi) :=
      ContinuousOn.cpow_const (by fun_prop) h_slit1
    have hc2 : ContinuousOn (fun p : ℂ × ℝ ↦
        (1 - p.1 * Complex.exp (-Complex.I * p.2)) ^ (-lam : ℂ)) (u ×ˢ Set.uIcc 0 Real.pi) :=
      ContinuousOn.cpow_const (by fun_prop) h_slit2
    exact hc_sin.mul (hc1.mul hc2)
  have h_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, ∀ z ∈ u,
      HasDerivAt (fun w : ℂ ↦ F w θ) (F' z θ) z := by
    intro θ hθ z hz
    have hz1 : 1 - z * Complex.exp (Complex.I * θ) ∈ Complex.slitPlane :=
      h_slit1 (z, θ) ⟨hz, hθ⟩
    have hz2 : 1 - z * Complex.exp (-Complex.I * θ) ∈ Complex.slitPlane :=
      h_slit2 (z, θ) ⟨hz, hθ⟩
    have hd1 : HasDerivAt (fun w : ℂ ↦ 1 - w * Complex.exp (Complex.I * θ))
        (-Complex.exp (Complex.I * θ)) z := by
      simpa using ((hasDerivAt_id z).mul_const (Complex.exp (Complex.I * θ))).const_sub 1
    have hd2 : HasDerivAt (fun w : ℂ ↦ 1 - w * Complex.exp (-Complex.I * θ))
        (-Complex.exp (-Complex.I * θ)) z := by
      simpa using ((hasDerivAt_id z).mul_const (Complex.exp (-Complex.I * θ))).const_sub 1
    have hp1 := hd1.cpow_const (c := (-lam : ℂ)) hz1
    have hp2 := hd2.cpow_const (c := (-lam : ℂ)) hz2
    exact (hp1.mul hp2).const_mul ((Real.sin θ ^ k : ℝ) : ℂ)
  have hF₂ : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, DifferentiableOn ℂ (fun w ↦ F w θ) u :=
    fun θ hθ z hz ↦ (h_deriv θ hθ z hz).differentiableAt.differentiableWithinAt
  have hF₃ : ContinuousOn (fun p : ℂ × ℝ ↦ fderiv ℂ (fun w ↦ F w p.2) p.1)
      (u ×ˢ Set.uIcc (0 : ℝ) Real.pi) := by
    have h_eq : Set.EqOn (fun p : ℂ × ℝ ↦ fderiv ℂ (fun w ↦ F w p.2) p.1)
        (fun p : ℂ × ℝ ↦ ContinuousLinearMap.smulRight (1 : ℂ →L[ℂ] ℂ) (F' p.1 p.2))
        (u ×ˢ Set.uIcc (0 : ℝ) Real.pi) := by
      intro p hp
      exact (h_deriv p.2 hp.2 p.1 hp.1).hasFDerivAt.fderiv
    refine ContinuousOn.congr ?_ h_eq
    have hc_sin : ContinuousOn (fun p : ℂ × ℝ ↦ ((Real.sin p.2 ^ k : ℝ) : ℂ))
        (u ×ˢ Set.uIcc 0 Real.pi) := by fun_prop
    have hc1a : ContinuousOn (fun p : ℂ × ℝ ↦
        (1 - p.1 * Complex.exp (Complex.I * p.2)) ^ ((-lam : ℂ) - 1))
        (u ×ˢ Set.uIcc 0 Real.pi) :=
      ContinuousOn.cpow_const (by fun_prop) h_slit1
    have hc1b : ContinuousOn (fun p : ℂ × ℝ ↦
        (1 - p.1 * Complex.exp (Complex.I * p.2)) ^ (-lam : ℂ)) (u ×ˢ Set.uIcc 0 Real.pi) :=
      ContinuousOn.cpow_const (by fun_prop) h_slit1
    have hc2a : ContinuousOn (fun p : ℂ × ℝ ↦
        (1 - p.1 * Complex.exp (-Complex.I * p.2)) ^ ((-lam : ℂ) - 1))
        (u ×ˢ Set.uIcc 0 Real.pi) :=
      ContinuousOn.cpow_const (by fun_prop) h_slit2
    have hc2b : ContinuousOn (fun p : ℂ × ℝ ↦
        (1 - p.1 * Complex.exp (-Complex.I * p.2)) ^ (-lam : ℂ)) (u ×ˢ Set.uIcc 0 Real.pi) :=
      ContinuousOn.cpow_const (by fun_prop) h_slit2
    have hF'_cont : ContinuousOn (fun p : ℂ × ℝ ↦ F' p.1 p.2) (u ×ˢ Set.uIcc 0 Real.pi) := by
      dsimp only [F']
      refine hc_sin.mul (ContinuousOn.add ?_ ?_)
      · exact ((continuousOn_const.mul hc1a).mul (by fun_prop)).mul hc2b
      · exact hc1b.mul ((continuousOn_const.mul hc2a).mul (by fun_prop))
    exact (ContinuousLinearMap.smulRightL ℂ ℂ ℂ (1 : ℂ →L[ℂ] ℂ)).continuous.comp_continuousOn
      hF'_cont
  exact (intervalIntegral.hasFDerivAt_integral_of_continuousOn_fderiv hu hF₁ hF₂
    hF₃).differentiableAt.differentiableWithinAt

private lemma exists_hasFPowerSeriesOnBall_sphSliceR (k : ℕ) (lam : ℝ) :
    ∃ c : ℕ → ℝ, ∀ (R : NNReal), 0 < R → R < 1 →
      HasFPowerSeriesOnBall (sphSliceR k lam) (FormalMultilinearSeries.ofScalars ℝ c) 0 R := by
  let R₀ : NNReal := ⟨1 / 2, by norm_num⟩
  have hR₀_pos : 0 < R₀ := by change (0 : ℝ) < 1 / 2; norm_num
  have hcl₀ : Metric.closedBall (0 : ℂ) R₀ ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball (by change (1 / 2 : ℝ) < 1; norm_num)
  let p₀ := cauchyPowerSeries (sphSliceC k lam) 0 R₀
  have hp₀ : HasFPowerSeriesOnBall (sphSliceC k lam) p₀ 0 R₀ :=
    ((differentiableOn_sphSliceC k lam).mono hcl₀).hasFPowerSeriesOnBall hR₀_pos
  let c : ℕ → ℝ := fun m ↦ (p₀.coeff m).re
  refine ⟨c, fun R hR0 hR1 ↦ ?_⟩
  have hclR : Metric.closedBall (0 : ℂ) R ⊆ Metric.ball (0 : ℂ) 1 :=
    Metric.closedBall_subset_ball (by exact_mod_cast hR1)
  let pR := cauchyPowerSeries (sphSliceC k lam) 0 R
  have hpR : HasFPowerSeriesOnBall (sphSliceC k lam) pR 0 R :=
    ((differentiableOn_sphSliceC k lam).mono hclR).hasFPowerSeriesOnBall hR0
  have hp_eq : pR = p₀ :=
    hpR.hasFPowerSeriesAt.eq_formalMultilinearSeries hp₀.hasFPowerSeriesAt
  rw [hp_eq] at hpR
  have hpR' : HasFPowerSeriesOnBall (sphSliceC k lam) p₀ (Complex.ofRealCLM 0) R := by
    simpa using hpR
  have hnorm_ofReal : ‖Complex.ofRealCLM‖ₑ = 1 := by
    have hn : ‖Complex.ofRealCLM‖ = 1 :=
      le_antisymm (Complex.ofRealCLM.opNorm_le_bound zero_le_one fun x ↦ by simp)
        (by simpa using Complex.ofRealCLM.ratio_le_opNorm 1)
    rw [← ofReal_norm, hn, ENNReal.ofReal_one]
  have hnorm_re : ‖Complex.reCLM‖ₑ = 1 := by
    have hn : ‖Complex.reCLM‖ = 1 :=
      le_antisymm (Complex.reCLM.opNorm_le_bound zero_le_one fun z ↦ by
          simpa using Complex.abs_re_le_norm z)
        (by simpa using Complex.reCLM.ratio_le_opNorm 1)
    rw [← ofReal_norm, hn, ENNReal.ofReal_one]
  have h_res : HasFPowerSeriesOnBall (fun r : ℝ ↦ sphSliceC k lam (r : ℂ))
      ((p₀.restrictScalars (𝕜 := ℝ)).compContinuousLinearMap Complex.ofRealCLM) 0 R := by
    convert (hpR'.restrictScalars (𝕜 := ℝ)).compContinuousLinearMap
      (u := Complex.ofRealCLM) using 1
    · rfl
    · rw [hnorm_ofReal, div_one]
  have h_re := Complex.reCLM.comp_hasFPowerSeriesOnBall h_res
  convert h_re using 1
  · rfl
  · refine FormalMultilinearSeries.ext fun n ↦ ContinuousMultilinearMap.ext fun v ↦ ?_
    simp only [FormalMultilinearSeries.ofScalars,
      ContinuousLinearMap.compFormalMultilinearSeries_apply,
      ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      FormalMultilinearSeries.compContinuousLinearMap_apply, c, FormalMultilinearSeries.coeff,
      Complex.reCLM_apply]
    change (((p₀ n) 1).re • ContinuousMultilinearMap.mkPiAlgebraFin ℝ n ℝ) v =
      ((p₀ n) (fun i : Fin n ↦ Complex.ofRealCLM (v i))).re
    have hv : (fun i : Fin n ↦ Complex.ofRealCLM (v i)) =
        fun i : Fin n ↦ (v i : ℂ) • (1 : ℂ) := by
      ext i
      simp
    rw [hv, ContinuousMultilinearMap.map_smul_univ, smul_apply,
      ContinuousMultilinearMap.mkPiAlgebraFin_apply, List.prod_ofFn, smul_eq_mul, smul_eq_mul,
      ← Complex.ofReal_prod, Complex.re_ofReal_mul, mul_comm]
    rfl

private lemma sphSliceR_even (k : ℕ) (lam : ℝ) {r : ℝ} (hr : |r| < 1) :
    sphSliceR k lam (-r) = sphSliceR k lam r := by
  have hnr : |-r| < 1 := by simpa using hr
  rw [sphSliceR_eq_integral k lam hnr, sphSliceR_eq_integral k lam hr]
  let g : ℝ → ℝ := fun θ ↦ Real.sin θ ^ k * (1 - 2 * r * Real.cos θ + r ^ 2) ^ (-lam)
  have hsub := intervalIntegral.integral_comp_sub_left (a := (0 : ℝ)) (b := Real.pi) g Real.pi
  have hsub_eq :
      (fun θ : ℝ ↦ g (Real.pi - θ)) =
      fun θ : ℝ ↦ Real.sin θ ^ k * (1 - 2 * (-r) * Real.cos θ + (-r) ^ 2) ^ (-lam) := by
    ext θ
    simp only [g, Real.sin_pi_sub, Real.cos_pi_sub]
    congr 2
    ring
  rw [sub_self, sub_zero, hsub_eq] at hsub
  exact hsub

private lemma hasDerivAt_sphSliceR (k : ℕ) (lam : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (sphSliceR k lam)
      (∫ θ in (0 : ℝ)..Real.pi,
        Real.sin θ ^ k * (-2 * lam * (r - Real.cos θ) *
          (1 - 2 * r * Real.cos θ + r ^ 2) ^ (-lam - 1))) r := by
  let u : Set ℝ := Set.Ioo (-1 : ℝ) 1
  have hu : u ∈ 𝓝 r := isOpen_Ioo.mem_nhds hr
  let F : ℝ → ℝ → ℝ := fun s θ ↦
    Real.sin θ ^ k * (1 - 2 * s * Real.cos θ + s ^ 2) ^ (-lam)
  let F' : ℝ → ℝ → ℝ := fun s θ ↦
    Real.sin θ ^ k * (-2 * lam * (s - Real.cos θ) *
      (1 - 2 * s * Real.cos θ + s ^ 2) ^ (-lam - 1))
  have hquad_pos : ∀ p : ℝ × ℝ, p ∈ u ×ˢ Set.uIcc (0 : ℝ) Real.pi →
      0 < 1 - 2 * p.1 * Real.cos p.2 + p.1 ^ 2 := fun p hp ↦
    real_quad_pos (abs_lt.mpr hp.1) p.2
  have hF_cd : ContDiffOn ℝ 1 F.uncurry (u ×ˢ Set.uIcc (0 : ℝ) Real.pi) := by
    have h1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ Real.sin p.2 ^ k) (u ×ˢ Set.uIcc 0 Real.pi) := by
      fun_prop
    have h2 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦
        (1 - 2 * p.1 * Real.cos p.2 + p.1 ^ 2) ^ (-lam)) (u ×ˢ Set.uIcc 0 Real.pi) :=
      ContDiffOn.rpow_const_of_ne (by fun_prop) fun p hp ↦ (hquad_pos p hp).ne'
    exact h1.mul h2
  have h_fd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) hu hF_cd
  rw [hasFDerivAt_iff_hasDerivAt] at h_fd
  have h_congr : (fun s : ℝ ↦ ∫ θ in (0 : ℝ)..Real.pi, F s θ) =ᶠ[𝓝 r] sphSliceR k lam := by
    filter_upwards [hu] with s hs
    exact (sphSliceR_eq_integral k lam (abs_lt.mpr hs)).symm
  have hf_eq : (fun θ : ℝ ↦ fderiv ℝ (fun s ↦ F s θ) r) =
      fun θ : ℝ ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (F' r θ) := by
    ext θ
    have hd_inner : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s * Real.cos θ + s ^ 2)
        (2 * (r - Real.cos θ)) r := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s * Real.cos θ) (-2 * Real.cos θ) r := by
        simpa using ((hasDerivAt_id r).const_mul (2 : ℝ) |>.mul_const (Real.cos θ)).const_sub 1
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by
        convert (hasDerivAt_id r).mul (hasDerivAt_id r) using 1
        · ext s; simp [sq]
        · simp [two_mul]
      convert h1.add h2 using 1
      ring
    have hd_pow := hd_inner.rpow_const
      (Or.inl (real_quad_pos (abs_lt.mpr hr) θ).ne') (p := -lam)
    have hd_F := hd_pow.const_mul (Real.sin θ ^ k)
    change (fderiv ℝ (fun y : ℝ ↦
      Real.sin θ ^ k * (1 - 2 * y * Real.cos θ + y ^ 2) ^ (-lam)) r) 1 = _
    rw [hd_F.hasFDerivAt.fderiv]
    simp only [F', ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.smulRight_apply,
      smul_eq_mul, show (1 : ℝ →L[ℝ] ℝ) 1 = 1 from rfl]
    ring
  refine (h_fd.congr_of_eventuallyEq h_congr.symm).congr_deriv ?_
  rw [hf_eq]
  have hint_smul : IntervalIntegrable
      (fun θ : ℝ ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (F' r θ)) volume 0 Real.pi := by
    refine Continuous.intervalIntegrable ?_ 0 Real.pi
    have hcF' : Continuous (F' r) := by
      dsimp only [F']
      exact (Real.continuous_sin.pow k).mul (Continuous.mul (by fun_prop)
        ((by fun_prop : Continuous fun θ : ℝ ↦ 1 - 2 * r * Real.cos θ + r ^ 2).rpow
          continuous_const fun θ ↦ Or.inl (real_quad_pos (abs_lt.mpr hr) θ).ne'))
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp hcF'
  rw [← ContinuousLinearMap.apply_apply (𝕜 := ℝ) (1 : ℝ)
      (∫ θ in (0 : ℝ)..Real.pi, ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (F' r θ))]
  trans (∫ θ in (0 : ℝ)..Real.pi,
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (F' r θ)))
  · exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm hint_smul).symm
  · refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    change (1 : ℝ) * F' r θ = _
    simp only [F', one_mul]

private lemma hasDerivAt_sphSliceR_deriv (k : ℕ) (lam : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (deriv (sphSliceR k lam))
      (∫ θ in (0 : ℝ)..Real.pi,
        Real.sin θ ^ k * ((-2 * lam * (1 - 2 * r * Real.cos θ + r ^ 2) +
          4 * lam * (lam + 1) * (r - Real.cos θ) ^ 2) *
          (1 - 2 * r * Real.cos θ + r ^ 2) ^ (-lam - 2))) r := by
  let u : Set ℝ := Set.Ioo (-1 : ℝ) 1
  have hu : u ∈ 𝓝 r := isOpen_Ioo.mem_nhds hr
  let G : ℝ → ℝ → ℝ := fun s θ ↦
    Real.sin θ ^ k * (-2 * lam * (s - Real.cos θ) *
      (1 - 2 * s * Real.cos θ + s ^ 2) ^ (-lam - 1))
  let G' : ℝ → ℝ → ℝ := fun s θ ↦
    Real.sin θ ^ k * ((-2 * lam * (1 - 2 * s * Real.cos θ + s ^ 2) +
      4 * lam * (lam + 1) * (s - Real.cos θ) ^ 2) *
      (1 - 2 * s * Real.cos θ + s ^ 2) ^ (-lam - 2))
  have hquad_pos : ∀ p : ℝ × ℝ, p ∈ u ×ˢ Set.uIcc (0 : ℝ) Real.pi →
      0 < 1 - 2 * p.1 * Real.cos p.2 + p.1 ^ 2 := fun p hp ↦
    real_quad_pos (abs_lt.mpr hp.1) p.2
  have hG_cd : ContDiffOn ℝ 1 G.uncurry (u ×ˢ Set.uIcc (0 : ℝ) Real.pi) := by
    have h1a : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ Real.sin p.2 ^ k) (u ×ˢ Set.uIcc 0 Real.pi) := by
      fun_prop
    have h1b : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦
        -2 * lam * (p.1 - Real.cos p.2)) (u ×ˢ Set.uIcc 0 Real.pi) := by
      fun_prop
    have h2 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦
        (1 - 2 * p.1 * Real.cos p.2 + p.1 ^ 2) ^ (-lam - 1)) (u ×ˢ Set.uIcc 0 Real.pi) :=
      ContDiffOn.rpow_const_of_ne (by fun_prop) fun p hp ↦ (hquad_pos p hp).ne'
    exact h1a.mul (h1b.mul h2)
  have h_fd := intervalIntegral.hasFDerivAt_integral_of_contDiffOn (μ := volume) hu hG_cd
  rw [hasFDerivAt_iff_hasDerivAt] at h_fd
  have h_congr : (fun s : ℝ ↦ ∫ θ in (0 : ℝ)..Real.pi, G s θ) =ᶠ[𝓝 r] deriv (sphSliceR k lam) := by
    filter_upwards [hu] with s hs
    exact (hasDerivAt_sphSliceR k lam hs).deriv.symm
  have hg_eq : (fun θ : ℝ ↦ fderiv ℝ (fun s ↦ G s θ) r) =
      fun θ : ℝ ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (G' r θ) := by
    ext θ
    have hD_pos : 0 < 1 - 2 * r * Real.cos θ + r ^ 2 := real_quad_pos (abs_lt.mpr hr) θ
    have hd_lin : HasDerivAt (fun s : ℝ ↦ -2 * lam * (s - Real.cos θ)) (-2 * lam) r := by
      simpa using ((hasDerivAt_id r).sub_const (Real.cos θ)).const_mul (-2 * lam)
    have hd_inner : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s * Real.cos θ + s ^ 2)
        (2 * (r - Real.cos θ)) r := by
      have h1 : HasDerivAt (fun s : ℝ ↦ 1 - 2 * s * Real.cos θ) (-2 * Real.cos θ) r := by
        simpa using ((hasDerivAt_id r).const_mul (2 : ℝ) |>.mul_const (Real.cos θ)).const_sub 1
      have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * r) r := by
        convert (hasDerivAt_id r).mul (hasDerivAt_id r) using 1
        · ext s; simp [sq]
        · simp [two_mul]
      convert h1.add h2 using 1
      ring
    have hd_pow := hd_inner.rpow_const (Or.inl hD_pos.ne') (p := -lam - 1)
    have hd_G : HasDerivAt (fun y : ℝ ↦ Real.sin θ ^ k *
        (-2 * lam * (y - Real.cos θ) * (1 - 2 * y * Real.cos θ + y ^ 2) ^ (-lam - 1))) _ r :=
      (hd_lin.mul hd_pow).const_mul (Real.sin θ ^ k)
    change (fderiv ℝ (fun y : ℝ ↦ Real.sin θ ^ k *
      (-2 * lam * (y - Real.cos θ) * (1 - 2 * y * Real.cos θ + y ^ 2) ^ (-lam - 1))) r) 1 = _
    rw [hd_G.hasFDerivAt.fderiv]
    simp only [G', ContinuousLinearMap.toSpanSingleton_apply, ContinuousLinearMap.smulRight_apply,
      smul_eq_mul, show (1 : ℝ →L[ℝ] ℝ) 1 = 1 from rfl]
    have hpow_rel : (1 - 2 * r * Real.cos θ + r ^ 2) ^ (-lam - 1) =
        (1 - 2 * r * Real.cos θ + r ^ 2) * (1 - 2 * r * Real.cos θ + r ^ 2) ^ (-lam - 2) := by
      have h1 : -lam - 1 = 1 + (-lam - 2) := by ring
      rw [h1, Real.rpow_add hD_pos, Real.rpow_one]
    rw [hpow_rel, show -lam - 1 - 1 = -lam - 2 by ring]
    ring
  refine (h_fd.congr_of_eventuallyEq h_congr.symm).congr_deriv ?_
  rw [hg_eq]
  have hint_smul : IntervalIntegrable
      (fun θ : ℝ ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (G' r θ)) volume 0 Real.pi := by
    refine Continuous.intervalIntegrable ?_ 0 Real.pi
    have hcG' : Continuous (G' r) := by
      dsimp only [G']
      exact (Real.continuous_sin.pow k).mul (Continuous.mul (by fun_prop)
        ((by fun_prop : Continuous fun θ : ℝ ↦ 1 - 2 * r * Real.cos θ + r ^ 2).rpow
          continuous_const fun θ ↦ Or.inl (real_quad_pos (abs_lt.mpr hr) θ).ne'))
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ (1 : ℝ →L[ℝ] ℝ)).continuous.comp hcG'
  rw [← ContinuousLinearMap.apply_apply (𝕜 := ℝ) (1 : ℝ)
      (∫ θ in (0 : ℝ)..Real.pi, ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (G' r θ))]
  trans (∫ θ in (0 : ℝ)..Real.pi,
      (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ))
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (G' r θ)))
  · exact ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).intervalIntegral_comp_comm hint_smul).symm
  · refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    simp only [ContinuousLinearMap.apply_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
    change (1 : ℝ) * G' r θ = _
    simp only [G', one_mul]

private lemma sphSliceR_euler_ode (k : ℕ) (lam : ℝ) {r : ℝ} (hr : r ∈ Set.Ioo (-1 : ℝ) 1) :
    r * (1 - r ^ 2) * deriv (deriv (sphSliceR k lam)) r +
        ((k + 1 : ℝ) - (4 * lam - k + 1) * r ^ 2) * deriv (sphSliceR k lam) r -
        4 * lam * (lam - (k : ℝ) / 2) * r * sphSliceR k lam r =
      0 := by
  have hr_abs : |r| < 1 := abs_lt.mpr hr
  rw [sphSliceR_eq_integral k lam hr_abs, (hasDerivAt_sphSliceR k lam hr).deriv,
    (hasDerivAt_sphSliceR_deriv k lam hr).deriv]
  let f₀ : ℝ → ℝ := fun θ ↦ Real.sin θ ^ k * (1 - 2 * r * Real.cos θ + r ^ 2) ^ (-lam)
  let f₁ : ℝ → ℝ := fun θ ↦ Real.sin θ ^ k * (-2 * lam * (r - Real.cos θ) *
    (1 - 2 * r * Real.cos θ + r ^ 2) ^ (-lam - 1))
  let f₂ : ℝ → ℝ := fun θ ↦ Real.sin θ ^ k * ((-2 * lam * (1 - 2 * r * Real.cos θ + r ^ 2) +
    4 * lam * (lam + 1) * (r - Real.cos θ) ^ 2) *
    (1 - 2 * r * Real.cos θ + r ^ 2) ^ (-lam - 2))
  have hf₀_int : IntervalIntegrable f₀ volume 0 Real.pi := by
    refine Continuous.intervalIntegrable ?_ 0 Real.pi
    exact (Real.continuous_sin.pow k).mul
      ((by fun_prop : Continuous fun θ : ℝ ↦ 1 - 2 * r * Real.cos θ + r ^ 2).rpow
        continuous_const fun θ ↦ Or.inl (real_quad_pos hr_abs θ).ne')
  have hf₁_int : IntervalIntegrable f₁ volume 0 Real.pi := by
    refine Continuous.intervalIntegrable ?_ 0 Real.pi
    exact (Real.continuous_sin.pow k).mul (Continuous.mul (by fun_prop)
      ((by fun_prop : Continuous fun θ : ℝ ↦ 1 - 2 * r * Real.cos θ + r ^ 2).rpow
        continuous_const fun θ ↦ Or.inl (real_quad_pos hr_abs θ).ne'))
  have hf₂_int : IntervalIntegrable f₂ volume 0 Real.pi := by
    refine Continuous.intervalIntegrable ?_ 0 Real.pi
    exact (Real.continuous_sin.pow k).mul (Continuous.mul (by fun_prop)
      ((by fun_prop : Continuous fun θ : ℝ ↦ 1 - 2 * r * Real.cos θ + r ^ 2).rpow
        continuous_const fun θ ↦ Or.inl (real_quad_pos hr_abs θ).ne'))
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add
      (hf₂_int.const_mul _) (hf₁_int.const_mul _),
    ← intervalIntegral.integral_sub
      ((hf₂_int.const_mul _).add (hf₁_int.const_mul _)) (hf₀_int.const_mul _)]
  let u : ℝ → ℝ := fun θ ↦ Real.sin θ ^ (k + 1) * (1 - 2 * r * Real.cos θ + r ^ 2) ^ (-lam - 1)
  let u' : ℝ → ℝ := fun θ ↦
    Real.sin θ ^ k *
      (((k + 1 : ℝ) * Real.cos θ * (1 - 2 * r * Real.cos θ + r ^ 2) -
        2 * r * (lam + 1) * Real.sin θ ^ 2) *
        (1 - 2 * r * Real.cos θ + r ^ 2) ^ (-lam - 2))
  have hu_deriv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt u (u' θ) θ := by
    intro θ _
    have hD_pos : 0 < 1 - 2 * r * Real.cos θ + r ^ 2 := real_quad_pos hr_abs θ
    have hd1 : HasDerivAt (fun t : ℝ ↦ Real.sin t ^ (k + 1))
        (((k + 1 : ℕ) : ℝ) * Real.sin θ ^ k * Real.cos θ) θ := by
      convert (Real.hasDerivAt_sin θ).pow (k + 1) using 1
      simp
    have hd_in : HasDerivAt (fun t : ℝ ↦ 1 - 2 * r * Real.cos t + r ^ 2)
        (2 * r * Real.sin θ) θ := by
      have hcos := (Real.hasDerivAt_cos θ).const_mul (2 * r)
      convert (hcos.const_sub 1).add_const (r ^ 2) using 1
      ring
    have hd2 := hd_in.rpow_const (Or.inl hD_pos.ne') (p := -lam - 1)
    convert hd1.mul hd2 using 1
    dsimp only [u']
    have hpow_rel : (1 - 2 * r * Real.cos θ + r ^ 2) ^ (-lam - 1) =
        (1 - 2 * r * Real.cos θ + r ^ 2) * (1 - 2 * r * Real.cos θ + r ^ 2) ^ (-lam - 2) := by
      have h1 : -lam - 1 = 1 + (-lam - 2) := by ring
      rw [h1, Real.rpow_add hD_pos, Real.rpow_one]
    rw [hpow_rel, show -lam - 1 - 1 = -lam - 2 by ring]
    push_cast
    ring
  have hu'_int : IntervalIntegrable u' volume 0 Real.pi := by
    refine Continuous.intervalIntegrable ?_ 0 Real.pi
    exact (Real.continuous_sin.pow k).mul (Continuous.mul (by fun_prop)
      ((by fun_prop : Continuous fun θ : ℝ ↦ 1 - 2 * r * Real.cos θ + r ^ 2).rpow
        continuous_const fun θ ↦ Or.inl (real_quad_pos hr_abs θ).ne'))
  have hibp := intervalIntegral.integral_eq_sub_of_hasDerivAt hu_deriv hu'_int
  have hu0 : u 0 = 0 := by simp [u]
  have hupi : u Real.pi = 0 := by simp [u]
  rw [hu0, hupi, sub_self] at hibp
  have h_integrand :
      (fun θ : ℝ ↦
        r * (1 - r ^ 2) * f₂ θ + ((k + 1 : ℝ) - (4 * lam - k + 1) * r ^ 2) * f₁ θ -
          4 * lam * (lam - (k : ℝ) / 2) * r * f₀ θ) =
      fun θ : ℝ ↦ (2 * lam * (1 - r ^ 2)) * u' θ := by
    ext θ
    have hD_pos : 0 < 1 - 2 * r * Real.cos θ + r ^ 2 := real_quad_pos hr_abs θ
    have hD_rel1 : (1 - 2 * r * Real.cos θ + r ^ 2) ^ (-lam) =
        (1 - 2 * r * Real.cos θ + r ^ 2) ^ 2 *
          (1 - 2 * r * Real.cos θ + r ^ 2) ^ (-lam - 2) := by
      conv_lhs =>
        rw [show -lam = (2 : ℝ) + (-lam - 2) by ring, Real.rpow_add hD_pos, Real.rpow_two]
    have hD_rel2 : (1 - 2 * r * Real.cos θ + r ^ 2) ^ (-lam - 1) =
        (1 - 2 * r * Real.cos θ + r ^ 2) *
          (1 - 2 * r * Real.cos θ + r ^ 2) ^ (-lam - 2) := by
      have h1 : -lam - 1 = 1 + (-lam - 2) := by ring
      rw [h1, Real.rpow_add hD_pos, Real.rpow_one]
    have hsin2 : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := Real.sin_sq θ
    dsimp only [f₀, f₁, f₂, u']
    rw [hD_rel1, hD_rel2, hsin2]
    ring
  rw [h_integrand, intervalIntegral.integral_const_mul, hibp, mul_zero]

private lemma hasFPowerSeriesAt_ofScalars_const_mul {f : ℝ → ℝ} {c : ℕ → ℝ}
    (hf : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ c) 0) (A : ℝ) :
    HasFPowerSeriesAt (fun r ↦ A * f r)
      (FormalMultilinearSeries.ofScalars ℝ fun m ↦ A * c m) 0 := by
  convert hf.const_smul (c := A) using 1
  ext n
  simp [FormalMultilinearSeries.ofScalars]

private lemma hasFPowerSeriesAt_ofScalars_id_mul {f : ℝ → ℝ} {c : ℕ → ℝ}
    (hf : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ c) 0) :
    HasFPowerSeriesAt (fun r ↦ r * f r)
      (FormalMultilinearSeries.ofScalars ℝ fun m ↦ if m = 0 then 0 else c (m - 1)) 0 := by
  rw [hasFPowerSeriesAt_iff] at hf ⊢
  filter_upwards [hf] with y hy
  have h := hy.mul_left y
  simp only [FormalMultilinearSeries.coeff_ofScalars, zero_add, smul_eq_mul] at h ⊢
  rw [← hasSum_nat_add_iff' 1]
  have h0 : ∑ i ∈ Finset.range 1,
      y ^ i * (if i = 0 then 0 else c (i - 1)) = 0 := by
    simp
  rw [h0, sub_zero]
  refine h.congr_fun fun m ↦ ?_
  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, pow_succ]
  ring

private lemma hasFPowerSeriesAt_ofScalars_add {f₁ f₂ : ℝ → ℝ} {c₁ c₂ : ℕ → ℝ}
    (hf₁ : HasFPowerSeriesAt f₁ (FormalMultilinearSeries.ofScalars ℝ c₁) 0)
    (hf₂ : HasFPowerSeriesAt f₂ (FormalMultilinearSeries.ofScalars ℝ c₂) 0) :
    HasFPowerSeriesAt (fun r ↦ f₁ r + f₂ r)
      (FormalMultilinearSeries.ofScalars ℝ fun m ↦ c₁ m + c₂ m) 0 := by
  convert hf₁.add hf₂ using 1
  ext n
  simp [FormalMultilinearSeries.ofScalars]

private lemma hasFPowerSeriesAt_ofScalars_deriv {f : ℝ → ℝ} {c : ℕ → ℝ}
    (hf : HasFPowerSeriesAt f (FormalMultilinearSeries.ofScalars ℝ c) 0) :
    HasFPowerSeriesAt (deriv f)
      (FormalMultilinearSeries.ofScalars ℝ fun m ↦ ((m + 1 : ℕ) : ℝ) * c (m + 1)) 0 := by
  rcases hf with ⟨r, hr⟩
  have hd :=
    ((ContinuousLinearMap.apply ℝ ℝ 1).comp_hasFPowerSeriesOnBall hr.fderiv).hasFPowerSeriesAt
  convert hd using 1
  · rfl
  · refine FormalMultilinearSeries.ext fun n ↦ ContinuousMultilinearMap.ext fun v ↦ ?_
    have hv : v = fun i : Fin n ↦ v i • (1 : ℝ) := by ext i; simp
    rw [hv, ContinuousMultilinearMap.map_smul_univ, ContinuousMultilinearMap.map_smul_univ]
    congr 1
    have h1 := FormalMultilinearSeries.derivSeries_coeff_one
      (FormalMultilinearSeries.ofScalars ℝ c) n
    simp only [FormalMultilinearSeries.coeff_ofScalars, nsmul_eq_mul] at h1
    change ((FormalMultilinearSeries.ofScalars ℝ
        fun m ↦ ((m + 1 : ℕ) : ℝ) * c (m + 1)).coeff n) =
      (FormalMultilinearSeries.ofScalars ℝ c).derivSeries.coeff n 1
    rw [FormalMultilinearSeries.coeff_ofScalars, h1]

private lemma ofScalars_eq_zero_of_hasFPowerSeriesAt_zero {c : ℕ → ℝ}
    (h : HasFPowerSeriesAt (fun _ : ℝ ↦ (0 : ℝ))
      (FormalMultilinearSeries.ofScalars ℝ c) 0) (m : ℕ) :
    c m = 0 := by
  have h0 : HasFPowerSeriesAt (fun _ : ℝ ↦ (0 : ℝ))
      (FormalMultilinearSeries.ofScalars ℝ (0 : ℕ → ℝ)) 0 := by
    convert (hasFPowerSeriesAt_const (e := (0 : ℝ)) (c := (0 : ℝ))) using 1
    ext n
    cases n <;> simp [FormalMultilinearSeries.ofScalars]
  have heq := h.eq_formalMultilinearSeries h0
  exact congr_fun (FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ heq) m

private lemma sphSliceR_eq_mul_twoF1 (k : ℕ) (lam : ℝ) {r : ℝ} (hr : |r| < 1) :
    sphSliceR k lam r =
      (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ k) *
        ₂F₁ lam (lam - (((k + 2 : ℕ) : ℝ) - 2) / 2) (((k + 2 : ℕ) : ℝ) / 2) (r ^ 2) := by
  obtain ⟨c, hc⟩ := exists_hasFPowerSeriesOnBall_sphSliceR k lam
  let R₀ : NNReal := ⟨1 / 2, by norm_num⟩
  have hR₀_pos : 0 < R₀ := by change (0 : ℝ) < 1 / 2; norm_num
  have hR₀_lt : R₀ < 1 := by change (1 / 2 : ℝ) < 1; norm_num
  have hF0 := hc R₀ hR₀_pos hR₀_lt
  have hF0_at : HasFPowerSeriesAt (sphSliceR k lam) (FormalMultilinearSeries.ofScalars ℝ c) 0 :=
    hF0.hasFPowerSeriesAt
  have h_odd_zero : ∀ n : ℕ, c (2 * n + 1) = 0 := by
    intro n
    have h_neg : HasFPowerSeriesAt (fun s : ℝ ↦ sphSliceR k lam (-s))
        (FormalMultilinearSeries.ofScalars ℝ fun m ↦ (-1 : ℝ) ^ m * c m) 0 := by
      have hF0_at' : HasFPowerSeriesAt (sphSliceR k lam)
          (FormalMultilinearSeries.ofScalars ℝ c) ((-ContinuousLinearMap.id ℝ ℝ) 0) := by
        simpa using hF0_at
      convert hF0_at'.compContinuousLinearMap (u := -ContinuousLinearMap.id ℝ ℝ) (x := 0) using 1
      · ext s; simp
      · rw [FormalMultilinearSeries.ofScalars_comp_neg_id]
    have h_ev : (fun s : ℝ ↦ sphSliceR k lam (-s)) =ᶠ[𝓝 0] sphSliceR k lam := by
      have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds (by norm_num)
      filter_upwards [hmem] with s hs
      exact sphSliceR_even k lam (abs_lt.mpr hs)
    have heq := h_neg.eq_formalMultilinearSeries_of_eventually hF0_at h_ev
    have hm := congr_fun (FormalMultilinearSeries.ofScalars_series_injective ℝ ℝ heq) (2 * n + 1)
    have hpow : (-1 : ℝ) ^ (2 * n + 1) = -1 := by
      rw [pow_add, pow_mul]
      norm_num
    rw [hpow] at hm
    linarith
  have hF1 := hasFPowerSeriesAt_ofScalars_deriv hF0_at
  have hF2 := hasFPowerSeriesAt_ofScalars_deriv hF1
  let s_rF2 := hasFPowerSeriesAt_ofScalars_id_mul hF2
  let s_r3F2 := hasFPowerSeriesAt_ofScalars_const_mul
    (hasFPowerSeriesAt_ofScalars_id_mul (hasFPowerSeriesAt_ofScalars_id_mul s_rF2)) (-1 : ℝ)
  let s_kF1 := hasFPowerSeriesAt_ofScalars_const_mul hF1 ((k : ℝ) + 1)
  let s_r2F1 := hasFPowerSeriesAt_ofScalars_const_mul
    (hasFPowerSeriesAt_ofScalars_id_mul (hasFPowerSeriesAt_ofScalars_id_mul hF1))
    (-(4 * lam - (k : ℝ) + 1))
  let s_rF := hasFPowerSeriesAt_ofScalars_const_mul
    (hasFPowerSeriesAt_ofScalars_id_mul hF0_at) (-4 * lam * (lam - (k : ℝ) / 2))
  have s_ode := hasFPowerSeriesAt_ofScalars_add
    (hasFPowerSeriesAt_ofScalars_add
      (hasFPowerSeriesAt_ofScalars_add s_rF2 s_r3F2)
      (hasFPowerSeriesAt_ofScalars_add s_kF1 s_r2F1))
    s_rF
  have s_ode_zero := s_ode.congr (g := fun _ : ℝ ↦ (0 : ℝ)) (by
    have hmem : Set.Ioo (-1 : ℝ) 1 ∈ 𝓝 (0 : ℝ) := isOpen_Ioo.mem_nhds (by norm_num)
    filter_upwards [hmem] with s hs
    have hode := sphSliceR_euler_ode k lam hs
    linarith)
  have h_rec : ∀ n : ℕ,
      ((n : ℝ) + 1) * (((k + 2 : ℕ) : ℝ) / 2 + (n : ℝ)) * c (2 * (n + 1)) =
        (lam + (n : ℝ)) * (lam - (((k + 2 : ℕ) : ℝ) - 2) / 2 + (n : ℝ)) * c (2 * n) := by
    intro n
    have hd := ofScalars_eq_zero_of_hasFPowerSeriesAt_zero s_ode_zero (2 * n + 1)
    have h_idx1 : 2 * n + 1 ≠ 0 := by omega
    have h_idx2 : 2 * n + 1 - 1 = 2 * n := by omega
    have h_idx6 : 2 * (n + 1) = 2 * n + 1 + 1 := by omega
    simp only [h_idx1, h_idx2, ↓reduceIte] at hd
    have h_term_r3 :
        (if 2 * n = 0 then (0 : ℝ) else
          if 2 * n - 1 = 0 then 0 else
            (((2 * n - 1 - 1 + 1 : ℕ) : ℝ) *
              (((2 * n - 1 - 1 + 1 + 1 : ℕ) : ℝ) * c (2 * n - 1 - 1 + 1 + 1)))) =
        (2 * (n : ℝ) - 1) * (2 * (n : ℝ)) * c (2 * n) := by
      rcases n with _ | m
      · simp
      · have h1 : 2 * (m + 1) ≠ 0 := by omega
        have h2 : 2 * (m + 1) - 1 ≠ 0 := by omega
        have h4 : 2 * (m + 1) - 1 - 1 = 2 * m := by omega
        simp only [h1, h2, h4, ↓reduceIte]
        have h3 : 2 * m + 1 + 1 = 2 * (m + 1) := by omega
        rw [h3]
        push_cast
        ring
    have h_term_r2 :
        (if 2 * n = 0 then (0 : ℝ) else
          (((2 * n - 1 + 1 : ℕ) : ℝ) * c (2 * n - 1 + 1))) =
        (2 * (n : ℝ)) * c (2 * n) := by
      rcases n with _ | m
      · simp
      · have h1 : 2 * (m + 1) ≠ 0 := by omega
        have h2 : 2 * (m + 1) - 1 + 1 = 2 * (m + 1) := by omega
        simp only [h1, h2, ↓reduceIte]
        push_cast
        ring
    rw [h_term_r3, h_term_r2, ← h_idx6] at hd
    push_cast at hd ⊢
    linarith [show
      4 * (((n : ℝ) + 1) * (((k : ℝ) + 2) / 2 + (n : ℝ)) * c (2 * (n + 1)) -
        (lam + (n : ℝ)) * (lam - ((k : ℝ) + 2 - 2) / 2 + (n : ℝ)) * c (2 * n)) =
      (((2 * (n : ℝ) + 1) * ((2 * (n : ℝ) + 1 + 1) * c (2 * (n + 1))) +
        -1 * ((2 * (n : ℝ) - 1) * (2 * (n : ℝ)) * c (2 * n))) +
        (((k : ℝ) + 1) * ((2 * (n : ℝ) + 1 + 1) * c (2 * (n + 1))) +
          -(4 * lam - (k : ℝ) + 1) * ((2 * (n : ℝ)) * c (2 * n)))) +
        -4 * lam * (lam - (k : ℝ) / 2) * c (2 * n) by ring]
  have hc0 : c 0 = ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ k := by
    have h0 := hF0.coeff_zero 1
    simp only [sphSliceR_eq_integral k lam (by simp : |(0 : ℝ)| < 1)] at h0
    simpa using h0
  let a : ℝ := lam
  let b : ℝ := lam - (((k + 2 : ℕ) : ℝ) - 2) / 2
  let c₀ : ℝ := ((k + 2 : ℕ) : ℝ) / 2
  have hc₀_pos : 0 < c₀ := by
    dsimp only [c₀]
    positivity
  have h_even_coeff : ∀ n : ℕ,
      c (2 * n) = c 0 *
        ((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b *
          ((ascPochhammer ℝ n).eval c₀)⁻¹) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hn1_ne : ((n : ℝ) + 1) ≠ 0 := by positivity
      have hc₀n_ne : c₀ + (n : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hpoch_c_ne : (ascPochhammer ℝ n).eval c₀ ≠ 0 :=
        (ascPochhammer_pos n c₀ hc₀_pos).ne'
      have hstep := h_rec n
      change ((n : ℝ) + 1) * (c₀ + (n : ℝ)) * c (2 * (n + 1)) =
        (a + (n : ℝ)) * (b + (n : ℝ)) * c (2 * n) at hstep
      rw [ih] at hstep
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add_one,
        ascPochhammer_succ_eval, ascPochhammer_succ_eval, ascPochhammer_succ_eval]
      calc
        c (2 * (n + 1))
          = (((n : ℝ) + 1) * (c₀ + (n : ℝ)))⁻¹ *
              (((n : ℝ) + 1) * (c₀ + (n : ℝ)) * c (2 * (n + 1))) := by
            field_simp [hn1_ne, hc₀n_ne]
        _ = (((n : ℝ) + 1) * (c₀ + (n : ℝ)))⁻¹ *
              ((a + (n : ℝ)) * (b + (n : ℝ)) * (c 0 * ((n.factorial : ℝ)⁻¹ *
                (ascPochhammer ℝ n).eval a * (ascPochhammer ℝ n).eval b *
                ((ascPochhammer ℝ n).eval c₀)⁻¹))) := by
            rw [hstep]
        _ = c 0 * ((((n : ℝ) + 1) * (n.factorial : ℝ))⁻¹ *
              ((ascPochhammer ℝ n).eval a * (a + (n : ℝ))) *
              ((ascPochhammer ℝ n).eval b * (b + (n : ℝ))) *
              ((ascPochhammer ℝ n).eval c₀ * (c₀ + (n : ℝ)))⁻¹) := by
            field_simp [hn1_ne, hc₀n_ne, hpoch_c_ne]
  let R : NNReal := ⟨(|r| + 1) / 2, by positivity⟩
  have hR_pos : 0 < R := by
    change 0 < (|r| + 1) / 2
    positivity
  have hR_lt : R < 1 := by
    change (|r| + 1) / 2 < 1
    linarith
  have hr_eball : r ∈ Metric.eball (0 : ℝ) R := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_coe_nnreal]
    exact (ENNReal.ofReal_lt_ofReal_iff hR_pos).mpr (by change |r| < (|r| + 1) / 2; linarith)
  have hsum_all := (hc R hR_pos hR_lt).hasSum hr_eball
  simp only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] at hsum_all
  have hsum_odd : HasSum (fun n : ℕ ↦ c (2 * n + 1) * r ^ (2 * n + 1)) 0 := by
    convert hasSum_zero using 1
    ext n
    rw [h_odd_zero n, zero_mul]
  have hsum_even : HasSum (fun n : ℕ ↦ c (2 * n) * r ^ (2 * n))
      (c 0 * ₂F₁ a b c₀ (r ^ 2)) := by
    have hev : (fun n : ℕ ↦ c (2 * n) * r ^ (2 * n)) =
        fun n : ℕ ↦ c 0 * (((n.factorial : ℝ)⁻¹ * (ascPochhammer ℝ n).eval a *
          (ascPochhammer ℝ n).eval b * ((ascPochhammer ℝ n).eval c₀)⁻¹) * (r ^ 2) ^ n) := by
      ext n
      rw [h_even_coeff n, pow_mul]
      ring
    have hsum_even_tsum : HasSum (fun n : ℕ ↦ c (2 * n) * r ^ (2 * n))
        (∑' n : ℕ, c (2 * n) * r ^ (2 * n)) :=
      (hsum_all.summable.comp_injective (mul_right_injective₀ (two_ne_zero' ℕ))).hasSum
    rw [hev, tsum_mul_left, ← twoF1_apply_eq_tsum] at hsum_even_tsum
    rw [← hev] at hsum_even_tsum
    exact hsum_even_tsum
  have h_tot := hsum_all.unique (hsum_even.even_add_odd hsum_odd)
  rw [h_tot, add_zero, hc0]

/-- Real spherical normalizing integral on `Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1`
(equation `\label{normalizing_Poincare_sphere}`):
`∫ y, exp (λ β_y(w)) dσ(y) = Z(λ, ‖w‖²) = (1 - ‖w‖²) ^ λ * ₂F₁ λ (λ - (d - 2)/2) (d/2) (‖w‖²)`
for every `2 ≤ d`, `λ ∈ ℝ`, and `‖w‖ < 1`. -/
theorem integral_exp_poincareBusemann (d : ℕ) (hd : 2 ≤ d) (lam : ℝ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ < 1) :
    ∫ y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        Real.exp (lam * poincareBusemann y.1 w) ∂(realSphereProbMeasure d) =
      poincareNormConst d lam (‖w‖ ^ 2) := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  have hd1 : 1 ≤ k + 2 := by omega
  rw [integral_exp_poincareBusemann_eq_radial hd1 lam hw]
  set r : ℝ := ‖w‖
  have hr0 : 0 ≤ r := norm_nonneg w
  have hr_abs : |r| < 1 := by
    rw [abs_of_nonneg hr0]
    exact hw
  let clamp : ℝ → ℝ := fun t ↦ max (-1) (min 1 t)
  have hclamp_abs : ∀ t : ℝ, |clamp t| ≤ 1 := fun t ↦
    abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hclamp_of_abs : ∀ {t : ℝ}, |t| ≤ 1 → clamp t = t := fun ht ↦ by
    dsimp only [clamp]
    rw [min_eq_right (abs_le.mp ht).2, max_eq_right (abs_le.mp ht).1]
  let g : ℝ → ℝ := fun t ↦ (1 - r ^ 2) ^ lam * (1 - 2 * r * clamp t + r ^ 2) ^ (-lam)
  have hg_cont : Continuous g := by
    refine continuous_const.mul ?_
    refine (by fun_prop : Continuous fun t : ℝ ↦ 1 - 2 * r * clamp t + r ^ 2).rpow
      continuous_const fun t ↦ Or.inl ?_
    have hcos : r * clamp t ≤ |r| := by
      calc
        r * clamp t ≤ |r * clamp t| := le_abs_self _
        _ = |r| * |clamp t| := abs_mul r _
        _ ≤ |r| * 1 := mul_le_mul_of_nonneg_left (hclamp_abs t) (abs_nonneg r)
        _ = |r| := mul_one _
    have h1 : 0 < (1 - |r|) ^ 2 := sq_pos_of_pos (sub_pos.mpr hr_abs)
    have hsq : |r| ^ 2 = r ^ 2 := sq_abs r
    nlinarith
  have h_pt :
      (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1 ↦
        Real.exp (lam * poincareBusemann y.1
          (r • EuclideanSpace.single ⟨0, hd1⟩ (1 : ℝ)))) =
      fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin (k + 2))) 1 ↦ g (y.1 0) := by
    ext y
    have hy1 : ‖y.1‖ = 1 := by simp
    have hy0_abs : |y.1 0| ≤ 1 := by
      have hcomp : |y.1 0| ≤ ‖y.1‖ := PiLp.norm_apply_le y.1 0
      simpa [hy1] using hcomp
    rw [exp_mul_poincareBusemann_radial hd1 lam hr0 hw y]
    dsimp only [g]
    rw [hclamp_of_abs hy0_abs]
    rfl
  rw [h_pt, integral_realSphereProbMeasure_coord_zero k hg_cont]
  have h_cos_eq :
      (∫ θ in (0 : ℝ)..Real.pi, g (Real.cos θ) * Real.sin θ ^ k) =
        (1 - r ^ 2) ^ lam * sphSliceR k lam r := by
    rw [sphSliceR_eq_integral k lam hr_abs, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    dsimp only [g]
    rw [hclamp_of_abs (Real.abs_cos_le_one θ)]
    ring
  have h_sin_ne : (∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ k) ≠ 0 := by
    have h_sin_pos : 0 < ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ ^ k := by
      refine intervalIntegral.integral_pos Real.pi_pos (Real.continuous_sin.pow k).continuousOn
        (fun θ hθ ↦ pow_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hθ.1.le, hθ.2⟩) k) ?_
      exact ⟨Real.pi / 2, ⟨by positivity, by linarith [Real.pi_pos]⟩, by simp⟩
    exact h_sin_pos.ne'
  rw [h_cos_eq, sphSliceR_eq_mul_twoF1 k lam hr_abs, poincareNormConst_def]
  field_simp [h_sin_ne]

/-- Positivity of `poincareNormConst d lam (‖w‖ ^ 2)` for `2 ≤ d`, `lam : ℝ`, and `‖w‖ < 1`. -/
lemma poincareNormConst_pos (d : ℕ) (hd : 2 ≤ d) (lam : ℝ)
    {w : EuclideanSpace ℝ (Fin d)} (hw : ‖w‖ < 1) :
    0 < poincareNormConst d lam (‖w‖ ^ 2) := by
  have : NeZero d := ⟨by omega⟩
  have hint : Integrable
      (fun y : Metric.sphere (0 : EuclideanSpace ℝ (Fin d)) 1 ↦
        Real.exp (lam * poincareBusemann y.1 w)) (realSphereProbMeasure d) :=
    (Real.continuous_exp.comp
      (continuous_const.mul (continuous_poincareBusemann hw))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_exp_poincareBusemann d hd lam hw]
  exact integral_exp_pos hint

end PoincareIntegral

end Papers.arxiv_2609_20410
