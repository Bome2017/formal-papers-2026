module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Askin Altinoklu, Leila Musavian,
   "Amplitude-Tunable Pinching Antenna Systems: Single-Mode Phase-Mismatch Radiation and
   Multiuser Beamforming", arXiv:2605.26714 (v1), https://arxiv.org/abs/2605.26714v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Topology.Order.IntermediateValue

/-!
# Single-Antenna Coupled-Mode Radiation Model for Amplitude-Tunable PASS

This module formalizes Section I-A (Normalized sinc convention) and Section II-A
(Single-Antenna Radiation Model with Phase-Mismatch-Induced Amplitude Control, Equations (1)–(6))
of *Amplitude-Tunable Pinching Antenna Systems: Single-Mode Phase-Mismatch Radiation and
Multiuser Beamforming* (`arXiv:2605.26714v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_26714.normSinc`: normalized cardinal sine function
  $\mathrm{sinc}(x) = \sin(\pi x)/(\pi x)$ (with $\mathrm{sinc}(0) = 1$), together with its
  continuity, positivity on $(0, 1)$, and strict antitonicity on $[0, 1]$.
* `Papers.arxiv_2605_26714.coupledModeEigenvalue`,
  `Papers.arxiv_2605_26714.coupledModeSol₁`,
  `Papers.arxiv_2605_26714.coupledModeSol₂`: exact analytical modal amplitudes solving the
  directional-coupler coupled-mode differential equations with initial conditions $A_1(0) = 1$,
  $A_2(0) = 0$.
* `Papers.arxiv_2605_26714.guidedPower₁`,
  `Papers.arxiv_2605_26714.guidedPower₂`,
  `Papers.arxiv_2605_26714.guidedPower₁_add_guidedPower₂`: guided wave powers along the main
  waveguide and pinching antenna and symmetric power conservation.
* `Papers.arxiv_2605_26714.coupledModeTheta`,
  `Papers.arxiv_2605_26714.transmissionCoeff₁₁`,
  `Papers.arxiv_2605_26714.transmissionCoeff₂₁`,
  `Papers.arxiv_2605_26714.powerTransfer`,
  `Papers.arxiv_2605_26714.normSq_transmissionCoeff₁₁_deactivated`: two-port transmission
  parameters $T_{11}, T_{21}$ at transfer length $L_0 = \pi / (2\kappa)$, lossless unitary
  identity $|T_{11}|^2 + |T_{21}|^2 = 1$, and normalized power transfer function
  $\mathcal{T}(\Delta\beta)$ mapping $[0, \pi\sqrt{3}/L_0]$ bijectively onto $[0, 1]$ with
  complete radiation suppression at $\Delta\beta = \pi\sqrt{3}/L_0$.
-/

@[expose] public section

namespace Papers.arxiv_2605_26714

open scoped Real Topology

/-! ### Normalized Cardinal Sine Function -/

/-- Normalized cardinal sine function $\mathrm{sinc}(x) = \sin(\pi x) / (\pi x)$, extended
continuously by $\mathrm{sinc}(0) = 1$. -/
noncomputable def normSinc (x : ℝ) : ℝ :=
  if x = 0 then 1 else Real.sin (Real.pi * x) / (Real.pi * x)

@[simp]
lemma normSinc_zero : normSinc 0 = 1 := by
  simp [normSinc]

lemma normSinc_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    normSinc x = Real.sin (Real.pi * x) / (Real.pi * x) := by
  simp [normSinc, hx]

@[simp]
lemma normSinc_neg (x : ℝ) : normSinc (-x) = normSinc x := by
  by_cases hx : x = 0
  · subst hx
    simp
  · have hnx : -x ≠ 0 := neg_ne_zero.mpr hx
    rw [normSinc_of_ne_zero hnx, normSinc_of_ne_zero hx]
    simp only [mul_neg, Real.sin_neg, div_neg]
    ring

@[simp]
lemma normSinc_half : normSinc 2⁻¹ = 2 / Real.pi := by
  rw [normSinc_of_ne_zero (by norm_num)]
  have hpi : Real.pi * (2⁻¹ : ℝ) = Real.pi / 2 := by ring
  rw [hpi, Real.sin_pi_div_two]
  field_simp [Real.pi_ne_zero]

@[simp]
lemma normSinc_one : normSinc 1 = 0 := by
  rw [normSinc_of_ne_zero one_ne_zero]
  simp

lemma normSinc_pos_of_mem_Ioo {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) : 0 < normSinc x := by
  rw [normSinc_of_ne_zero hx0.ne']
  have hpx0 : 0 < Real.pi * x := mul_pos Real.pi_pos hx0
  have hpx1 : Real.pi * x < Real.pi := by
    calc
      Real.pi * x < Real.pi * 1 := mul_lt_mul_of_pos_left hx1 Real.pi_pos
      _ = Real.pi := mul_one _
  exact div_pos (Real.sin_pos_of_pos_of_lt_pi hpx0 hpx1) hpx0

lemma normSinc_nonneg_of_mem_Icc {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : 0 ≤ normSinc x := by
  rcases eq_or_lt_of_le hx0 with rfl | h0
  · simp
  · rcases eq_or_lt_of_le hx1 with rfl | h1
    · simp
    · exact (normSinc_pos_of_mem_Ioo h0 h1).le

lemma continuous_normSinc : Continuous normSinc := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x = 0
  · subst hx
    have hderiv : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * t)) Real.pi 0 := by
      have h1 : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_mul Real.pi
      simpa [Function.comp_def] using (Real.hasDerivAt_sin (Real.pi * (0 : ℝ))).comp (0 : ℝ) h1
    have htend :
        Filter.Tendsto (fun t : ℝ ↦ Real.sin (Real.pi * t) / (Real.pi * t)) (𝓝[≠] 0) (𝓝 1) := by
      have hsl := hderiv.tendsto_slope_zero
      have hsl' :
          Filter.Tendsto (fun t : ℝ ↦ Real.sin (Real.pi * t) / t) (𝓝[≠] 0) (𝓝 Real.pi) := by
        refine hsl.congr (fun t ↦ ?_)
        simp [div_eq_inv_mul]
      have hdiv := hsl'.div_const Real.pi
      have hdiv' :
          Filter.Tendsto (fun t : ℝ ↦ Real.sin (Real.pi * t) / t / Real.pi)
            (𝓝[≠] 0) (𝓝 1) := by
        simpa [div_self Real.pi_ne_zero] using hdiv
      refine hdiv'.congr (fun t ↦ ?_)
      rw [div_div, mul_comm t Real.pi]
    rw [ContinuousAt, normSinc_zero, Metric.tendsto_nhds]
    intro ε hε
    have htend' : Filter.Tendsto normSinc (𝓝[≠] 0) (𝓝 1) := by
      refine htend.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with t ht
      exact (normSinc_of_ne_zero ht).symm
    have hev := Metric.tendsto_nhds.mp htend' ε hε
    rw [eventually_nhdsWithin_iff] at hev
    filter_upwards [hev] with t ht
    by_cases ht0 : t = 0
    · subst ht0
      simpa using hε
    · exact ht ht0
  · have hcont : ContinuousAt (fun t : ℝ ↦ Real.sin (Real.pi * t) / (Real.pi * t)) x := by
      refine (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt.div
        (continuous_const.mul continuous_id).continuousAt ?_
      exact mul_ne_zero Real.pi_ne_zero hx
    refine hcont.congr ?_
    filter_upwards [eventually_ne_nhds hx] with t ht
    exact (normSinc_of_ne_zero ht).symm

private lemma hasDerivAt_normSinc_of_ne_zero {x : ℝ} (hx : x ≠ 0) :
    HasDerivAt normSinc
      ((Real.pi * x * Real.cos (Real.pi * x) - Real.sin (Real.pi * x)) / (Real.pi * x ^ 2)) x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ Real.pi * t) Real.pi x := by
    simpa using (hasDerivAt_id x).const_mul Real.pi
  have h2 : HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi * t))
      (Real.cos (Real.pi * x) * Real.pi) x := by
    simpa [Function.comp_def] using (Real.hasDerivAt_sin (Real.pi * x)).comp x h1
  have hne : Real.pi * x ≠ 0 := mul_ne_zero Real.pi_ne_zero hx
  have h3 := h2.div h1 hne
  have heq :
      (Real.cos (Real.pi * x) * Real.pi * (Real.pi * x) - Real.sin (Real.pi * x) * Real.pi) /
        (Real.pi * x) ^ 2 =
      (Real.pi * x * Real.cos (Real.pi * x) - Real.sin (Real.pi * x)) / (Real.pi * x ^ 2) := by
    field_simp [Real.pi_ne_zero, hx]
  rw [heq] at h3
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [eventually_ne_nhds hx] with t ht
  exact normSinc_of_ne_zero ht

private lemma u_cos_sub_sin_neg {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ Real.pi) :
    u * Real.cos u - Real.sin u < 0 := by
  let g : ℝ → ℝ := fun t ↦ t * Real.cos t - Real.sin t
  have hg_cont : ContinuousOn g (Set.Icc 0 Real.pi) := by
    fun_prop
  have hg_deriv : ∀ t ∈ interior (Set.Icc (0 : ℝ) Real.pi), HasDerivAt g (-t * Real.sin t) t := by
    intro t _
    have hd1 : HasDerivAt (fun s : ℝ ↦ s * Real.cos s)
        (1 * Real.cos t + t * (-Real.sin t)) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_cos t)
    have hd2 := hd1.sub (Real.hasDerivAt_sin t)
    convert hd2 using 1
    ring
  have hg_anti : StrictAntiOn g (Set.Icc 0 Real.pi) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 Real.pi) hg_cont ?_
    intro t ht
    rw [(hg_deriv t ht).deriv]
    rw [interior_Icc] at ht
    have hsin : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht.1 ht.2
    nlinarith [ht.1]
  have h0 : g 0 = 0 := by simp [g]
  rw [← h0]
  exact hg_anti ⟨le_rfl, Real.pi_pos.le⟩ ⟨hu0.le, hu1⟩ hu0

/-- `normSinc` is strictly decreasing on $[0, 1]$. -/
lemma strictAntiOn_normSinc : StrictAntiOn normSinc (Set.Icc 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc 0 1) continuous_normSinc.continuousOn ?_
  intro x hx
  rw [(hasDerivAt_normSinc_of_ne_zero (by rw [interior_Icc] at hx; exact hx.1.ne')).deriv]
  rw [interior_Icc] at hx
  have hnum : Real.pi * x * Real.cos (Real.pi * x) - Real.sin (Real.pi * x) < 0 := by
    refine u_cos_sub_sin_neg (mul_pos Real.pi_pos hx.1) ?_
    calc
      Real.pi * x ≤ Real.pi * 1 := mul_le_mul_of_nonneg_left hx.2.le Real.pi_pos.le
      _ = Real.pi := mul_one _
  have hden : 0 < Real.pi * x ^ 2 := mul_pos Real.pi_pos (sq_pos_of_pos hx.1)
  exact div_neg_of_neg_of_pos hnum hden

lemma normSinc_injOn : Set.InjOn normSinc (Set.Icc 0 1) :=
  strictAntiOn_normSinc.injOn

lemma normSinc_surjOn_half_one :
    Set.SurjOn normSinc (Set.Icc (1 / 2) 1) (Set.Icc 0 (2 / Real.pi)) := by
  have hconn : IsConnected (Set.Icc (1 / 2 : ℝ) 1) := isConnected_Icc (by norm_num)
  have himg := hconn.image normSinc continuous_normSinc.continuousOn
  have hmin : (0 : ℝ) ∈ normSinc '' Set.Icc (1 / 2) 1 := ⟨1, ⟨by norm_num, le_rfl⟩, normSinc_one⟩
  have hmax : (2 / Real.pi : ℝ) ∈ normSinc '' Set.Icc (1 / 2) 1 :=
    ⟨2⁻¹, ⟨by norm_num, by norm_num⟩, normSinc_half⟩
  have hmem := himg.2.ordConnected.out hmin hmax
  intro y hy
  exact hmem hy

private lemma normSq_exp_I_mul_ofReal (x : ℝ) :
    Complex.normSq (Complex.exp (Complex.I * (x : ℂ))) = 1 := by
  have h1 : Complex.I * (x : ℂ) = (x : ℂ) * Complex.I := mul_comm _ _
  rw [h1, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]

/-! ### Coupled-Mode Differential Equations and Analytical Solution -/

/-- Eigenvalue $\gamma = \sqrt{\kappa_{12}\kappa_{21} + (\Delta\beta / 2)^2}$ of the coupled-mode
two-waveguide system. -/
noncomputable def coupledModeEigenvalue (κ₁₂ κ₂₁ Δβ : ℝ) : ℝ :=
  Real.sqrt (κ₁₂ * κ₂₁ + (Δβ / 2) ^ 2)

lemma coupledModeEigenvalue_pos {κ₁₂ κ₂₁ Δβ : ℝ} (h : 0 < κ₁₂ * κ₂₁ + (Δβ / 2) ^ 2) :
    0 < coupledModeEigenvalue κ₁₂ κ₂₁ Δβ :=
  Real.sqrt_pos.mpr h

lemma coupledModeEigenvalue_sq {κ₁₂ κ₂₁ Δβ : ℝ} (h : 0 ≤ κ₁₂ * κ₂₁ + (Δβ / 2) ^ 2) :
    coupledModeEigenvalue κ₁₂ κ₂₁ Δβ ^ 2 = κ₁₂ * κ₂₁ + (Δβ / 2) ^ 2 :=
  Real.sq_sqrt h

/-- Analytical complex modal amplitude $A_1(z)$ in the main source waveguide solving the
coupled-mode ODE system with initial condition $A_1(0) = 1, A_2(0) = 0$. -/
noncomputable def coupledModeSol₁ (κ₁₂ κ₂₁ Δβ z : ℝ) : ℂ :=
  let γ := coupledModeEigenvalue κ₁₂ κ₂₁ Δβ
  Complex.exp (Complex.I * (Δβ * z / 2 : ℝ)) *
    (Complex.cos (γ * z) - Complex.I * ((Δβ / (2 * γ) : ℝ) * Complex.sin (γ * z)))

/-- Analytical complex modal amplitude $A_2(z)$ in the coupled pinching antenna solving the
coupled-mode ODE system with initial condition $A_1(0) = 1, A_2(0) = 0$. -/
noncomputable def coupledModeSol₂ (κ₁₂ κ₂₁ Δβ z : ℝ) : ℂ :=
  let γ := coupledModeEigenvalue κ₁₂ κ₂₁ Δβ
  (-Complex.I) * ((κ₁₂ / γ : ℝ) * Complex.exp (-Complex.I * (Δβ * z / 2 : ℝ)) * Complex.sin (γ * z))

@[simp]
lemma coupledModeSol₁_zero (κ₁₂ κ₂₁ Δβ : ℝ) : coupledModeSol₁ κ₁₂ κ₂₁ Δβ 0 = 1 := by
  simp [coupledModeSol₁]

@[simp]
lemma coupledModeSol₂_zero (κ₁₂ κ₂₁ Δβ : ℝ) : coupledModeSol₂ κ₁₂ κ₂₁ Δβ 0 = 0 := by
  simp [coupledModeSol₂]

/-- First coupled-mode differential equation
$\frac{dA_1}{dz}(z) = -j \kappa_{21} e^{j \Delta\beta z} A_2(z)$. -/
theorem hasDerivAt_coupledModeSol₁ {κ₁₂ κ₂₁ Δβ : ℝ} (h : 0 < κ₁₂ * κ₂₁ + (Δβ / 2) ^ 2)
    (z : ℝ) :
    HasDerivAt (coupledModeSol₁ κ₁₂ κ₂₁ Δβ)
      (-Complex.I * (κ₂₁ : ℂ) * Complex.exp (Complex.I * (Δβ * z : ℝ)) *
        coupledModeSol₂ κ₁₂ κ₂₁ Δβ z) z := by
  set γ : ℝ := coupledModeEigenvalue κ₁₂ κ₂₁ Δβ
  have hγ_ne : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (coupledModeEigenvalue_pos h).ne'
  have hγ_sq : (γ : ℂ) ^ 2 = (κ₁₂ : ℂ) * (κ₂₁ : ℂ) + ((Δβ : ℂ) / 2) ^ 2 := by
    exact_mod_cast coupledModeEigenvalue_sq h.le
  have hexp_d : HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (Δβ * t / 2 : ℝ)))
      (Complex.exp (Complex.I * (Δβ * z / 2 : ℝ)) * (Complex.I * ((Δβ / 2 : ℝ) : ℂ))) z := by
    have ha : HasDerivAt (fun t : ℝ ↦ Complex.I * ((Δβ * t / 2 : ℝ) : ℂ))
        (Complex.I * ((Δβ / 2 : ℝ) : ℂ)) z := by
      have hb : HasDerivAt (fun t : ℝ ↦ ((Δβ * t / 2 : ℝ) : ℂ)) ((Δβ / 2 : ℝ) : ℂ) z := by
        have hb0 : HasDerivAt (fun t : ℝ ↦ ((Δβ / 2 : ℝ) : ℂ) * (t : ℂ))
            ((Δβ / 2 : ℝ) : ℂ) z := by
          simpa using (hasDerivAt_id z).ofReal_comp.const_mul ((Δβ / 2 : ℝ) : ℂ)
        convert hb0 using 1
        ext t
        push_cast
        ring
      simpa using hb.const_mul Complex.I
    simpa [Function.comp_def] using (Complex.hasDerivAt_exp _).comp z ha
  have hcos_d : HasDerivAt (fun t : ℝ ↦ Complex.cos (γ * t))
      (-Complex.sin (γ * z) * (γ : ℂ)) z := by
    have ha : HasDerivAt (fun t : ℝ ↦ ((γ * t : ℝ) : ℂ)) (γ : ℂ) z := by
      simpa using (hasDerivAt_id z).ofReal_comp.const_mul (γ : ℂ)
    simpa [Function.comp_def] using (Complex.hasDerivAt_cos _).comp z ha
  have hsin_d : HasDerivAt (fun t : ℝ ↦ Complex.sin (γ * t))
      (Complex.cos (γ * z) * (γ : ℂ)) z := by
    have ha : HasDerivAt (fun t : ℝ ↦ ((γ * t : ℝ) : ℂ)) (γ : ℂ) z := by
      simpa using (hasDerivAt_id z).ofReal_comp.const_mul (γ : ℂ)
    simpa [Function.comp_def] using (Complex.hasDerivAt_sin _).comp z ha
  have hbr_d :
      HasDerivAt
        (fun t : ℝ ↦ Complex.cos (γ * t) - Complex.I * ((Δβ / (2 * γ) : ℝ) * Complex.sin (γ * t)))
        (-Complex.sin (γ * z) * (γ : ℂ) -
          Complex.I * ((Δβ / (2 * γ) : ℝ) * (Complex.cos (γ * z) * (γ : ℂ)))) z := by
    have hmul :
        HasDerivAt (fun t : ℝ ↦ (Complex.I * ((Δβ / (2 * γ) : ℝ) : ℂ)) * Complex.sin (γ * t))
          ((Complex.I * ((Δβ / (2 * γ) : ℝ) : ℂ)) * (Complex.cos (γ * z) * (γ : ℂ))) z :=
      hsin_d.const_mul (Complex.I * ((Δβ / (2 * γ) : ℝ) : ℂ))
    have hsub := hcos_d.sub hmul
    convert hsub using 1
    · ext t
      simp [mul_assoc]
    · ring
  have hprod :
      HasDerivAt (coupledModeSol₁ κ₁₂ κ₂₁ Δβ)
        (Complex.exp (Complex.I * (Δβ * z / 2 : ℝ)) * (Complex.I * ((Δβ / 2 : ℝ) : ℂ)) *
            (Complex.cos (γ * z) - Complex.I * ((Δβ / (2 * γ) : ℝ) * Complex.sin (γ * z))) +
          Complex.exp (Complex.I * (Δβ * z / 2 : ℝ)) *
            (-Complex.sin (γ * z) * (γ : ℂ) -
              Complex.I * ((Δβ / (2 * γ) : ℝ) * (Complex.cos (γ * z) * (γ : ℂ))))) z :=
    hexp_d.mul hbr_d
  convert hprod using 1
  simp only [coupledModeSol₂, γ]
  have hexp_split :
      Complex.exp (Complex.I * (Δβ * z : ℝ)) * Complex.exp (-Complex.I * (Δβ * z / 2 : ℝ)) =
      Complex.exp (Complex.I * (Δβ * z / 2 : ℝ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  calc
    -Complex.I * (κ₂₁ : ℂ) * Complex.exp (Complex.I * (Δβ * z : ℝ)) *
        ((-Complex.I) * ((κ₁₂ / coupledModeEigenvalue κ₁₂ κ₂₁ Δβ : ℝ) *
          Complex.exp (-Complex.I * (Δβ * z / 2 : ℝ)) *
          Complex.sin (coupledModeEigenvalue κ₁₂ κ₂₁ Δβ * z)))
      = (Complex.I * Complex.I) * ((κ₁₂ : ℂ) * (κ₂₁ : ℂ) / (γ : ℂ)) *
          (Complex.exp (Complex.I * (Δβ * z : ℝ)) * Complex.exp (-Complex.I * (Δβ * z / 2 : ℝ))) *
          Complex.sin (γ * z) := by
        simp only [γ, Complex.ofReal_div]
        ring
    _ = Complex.exp (Complex.I * (Δβ * z / 2 : ℝ)) * (Complex.I * ((Δβ / 2 : ℝ) : ℂ)) *
          (Complex.cos (γ * z) - Complex.I * ((Δβ / (2 * γ) : ℝ) * Complex.sin (γ * z))) +
        Complex.exp (Complex.I * (Δβ * z / 2 : ℝ)) *
          (-Complex.sin (γ * z) * (γ : ℂ) -
            Complex.I * ((Δβ / (2 * γ) : ℝ) * (Complex.cos (γ * z) * (γ : ℂ)))) := by
        rw [hI, hexp_split]
        push_cast
        field_simp [hγ_ne]
        linear_combination
          Complex.sin ((γ : ℂ) * z) * (4 * hγ_sq + (Δβ : ℂ) ^ 2 * Complex.I_sq)

/-- Second coupled-mode differential equation
$\frac{dA_2}{dz}(z) = -j \kappa_{12} e^{-j \Delta\beta z} A_1(z)$. -/
theorem hasDerivAt_coupledModeSol₂ {κ₁₂ κ₂₁ Δβ : ℝ} (h : 0 < κ₁₂ * κ₂₁ + (Δβ / 2) ^ 2)
    (z : ℝ) :
    HasDerivAt (coupledModeSol₂ κ₁₂ κ₂₁ Δβ)
      (-Complex.I * (κ₁₂ : ℂ) * Complex.exp (-Complex.I * (Δβ * z : ℝ)) *
        coupledModeSol₁ κ₁₂ κ₂₁ Δβ z) z := by
  set γ : ℝ := coupledModeEigenvalue κ₁₂ κ₂₁ Δβ
  have hγ_ne : (γ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (coupledModeEigenvalue_pos h).ne'
  have hexp_d : HasDerivAt (fun t : ℝ ↦ Complex.exp (-Complex.I * (Δβ * t / 2 : ℝ)))
      (Complex.exp (-Complex.I * (Δβ * z / 2 : ℝ)) * (-Complex.I * ((Δβ / 2 : ℝ) : ℂ))) z := by
    have ha : HasDerivAt (fun t : ℝ ↦ -Complex.I * ((Δβ * t / 2 : ℝ) : ℂ))
        (-Complex.I * ((Δβ / 2 : ℝ) : ℂ)) z := by
      have hb : HasDerivAt (fun t : ℝ ↦ ((Δβ * t / 2 : ℝ) : ℂ)) ((Δβ / 2 : ℝ) : ℂ) z := by
        have hb0 : HasDerivAt (fun t : ℝ ↦ ((Δβ / 2 : ℝ) : ℂ) * (t : ℂ))
            ((Δβ / 2 : ℝ) : ℂ) z := by
          simpa using (hasDerivAt_id z).ofReal_comp.const_mul ((Δβ / 2 : ℝ) : ℂ)
        convert hb0 using 1
        ext t
        push_cast
        ring
      simpa using hb.const_mul (-Complex.I)
    simpa [Function.comp_def] using (Complex.hasDerivAt_exp _).comp z ha
  have hsin_d : HasDerivAt (fun t : ℝ ↦ Complex.sin (γ * t))
      (Complex.cos (γ * z) * (γ : ℂ)) z := by
    have ha : HasDerivAt (fun t : ℝ ↦ ((γ * t : ℝ) : ℂ)) (γ : ℂ) z := by
      simpa using (hasDerivAt_id z).ofReal_comp.const_mul (γ : ℂ)
    simpa [Function.comp_def] using (Complex.hasDerivAt_sin _).comp z ha
  have hprod0 := (hexp_d.mul hsin_d).const_mul ((-Complex.I) * ((κ₁₂ / γ : ℝ) : ℂ))
  have hprod :
      HasDerivAt (coupledModeSol₂ κ₁₂ κ₂₁ Δβ)
        ((-Complex.I) * ((κ₁₂ / γ : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * (Δβ * z / 2 : ℝ)) * (-Complex.I * ((Δβ / 2 : ℝ) : ℂ)) *
            Complex.sin (γ * z) +
          Complex.exp (-Complex.I * (Δβ * z / 2 : ℝ)) * (Complex.cos (γ * z) * (γ : ℂ)))) z := by
    convert hprod0 using 1
    ext t
    simp only [coupledModeSol₂, γ, Pi.mul_apply]
    ring
  convert hprod using 1
  simp only [coupledModeSol₁, γ]
  have hexp_split :
      Complex.exp (-Complex.I * (Δβ * z : ℝ)) * Complex.exp (Complex.I * (Δβ * z / 2 : ℝ)) =
      Complex.exp (-Complex.I * (Δβ * z / 2 : ℝ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    -Complex.I * (κ₁₂ : ℂ) * Complex.exp (-Complex.I * (Δβ * z : ℝ)) *
        (Complex.exp (Complex.I * (Δβ * z / 2 : ℝ)) *
          (Complex.cos (coupledModeEigenvalue κ₁₂ κ₂₁ Δβ * z) -
            Complex.I * ((Δβ / (2 * coupledModeEigenvalue κ₁₂ κ₂₁ Δβ) : ℝ) *
              Complex.sin (coupledModeEigenvalue κ₁₂ κ₂₁ Δβ * z))))
      = -Complex.I * (κ₁₂ : ℂ) *
          (Complex.exp (-Complex.I * (Δβ * z : ℝ)) * Complex.exp (Complex.I * (Δβ * z / 2 : ℝ))) *
          (Complex.cos (γ * z) - Complex.I * ((Δβ / (2 * γ) : ℝ) * Complex.sin (γ * z))) := by
        simp only [γ]
        ring
    _ = (-Complex.I) * ((κ₁₂ / γ : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * (Δβ * z / 2 : ℝ)) * (-Complex.I * ((Δβ / 2 : ℝ) : ℂ)) *
            Complex.sin (γ * z) +
          Complex.exp (-Complex.I * (Δβ * z / 2 : ℝ)) * (Complex.cos (γ * z) * (γ : ℂ))) := by
        rw [hexp_split]
        push_cast
        field_simp [hγ_ne]
        ring

/-- Guided wave power $P_1(z) = P_0 |A_1(z)|^2$ in the main waveguide. -/
noncomputable def guidedPower₁ (P₀ κ₁₂ κ₂₁ Δβ z : ℝ) : ℝ :=
  P₀ * Complex.normSq (coupledModeSol₁ κ₁₂ κ₂₁ Δβ z)

/-- Guided wave power $P_2(z) = P_0 |A_2(z)|^2$ in the pinching antenna. -/
noncomputable def guidedPower₂ (P₀ κ₁₂ κ₂₁ Δβ z : ℝ) : ℝ :=
  P₀ * Complex.normSq (coupledModeSol₂ κ₁₂ κ₂₁ Δβ z)

lemma normSq_coupledModeSol₁ (κ₁₂ κ₂₁ Δβ z : ℝ) :
    Complex.normSq (coupledModeSol₁ κ₁₂ κ₂₁ Δβ z) =
      Real.cos (coupledModeEigenvalue κ₁₂ κ₂₁ Δβ * z) ^ 2 +
        (Δβ / (2 * coupledModeEigenvalue κ₁₂ κ₂₁ Δβ)) ^ 2 *
          Real.sin (coupledModeEigenvalue κ₁₂ κ₂₁ Δβ * z) ^ 2 := by
  unfold coupledModeSol₁
  dsimp only
  rw [map_mul, normSq_exp_I_mul_ofReal, one_mul, ← Complex.ofReal_mul, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin]
  set γ : ℝ := coupledModeEigenvalue κ₁₂ κ₂₁ Δβ
  have hsplit :
      (↑(Real.cos (γ * z)) - Complex.I * (↑(Δβ / (2 * γ)) * ↑(Real.sin (γ * z))) : ℂ) =
        ((Real.cos (γ * z) : ℝ) : ℂ) +
          ((-(Δβ / (2 * γ) * Real.sin (γ * z)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [hsplit, Complex.normSq_add_mul_I]
  ring

lemma normSq_coupledModeSol₂ (κ₁₂ κ₂₁ Δβ z : ℝ) :
    Complex.normSq (coupledModeSol₂ κ₁₂ κ₂₁ Δβ z) =
      (κ₁₂ / coupledModeEigenvalue κ₁₂ κ₂₁ Δβ) ^ 2 *
        Real.sin (coupledModeEigenvalue κ₁₂ κ₂₁ Δβ * z) ^ 2 := by
  unfold coupledModeSol₂
  dsimp only
  rw [map_mul, map_mul, map_mul]
  have hexp : Complex.normSq (Complex.exp (-Complex.I * (Δβ * z / 2 : ℝ))) = 1 := by
    have h1 : -Complex.I * ((Δβ * z / 2 : ℝ) : ℂ) = Complex.I * ((-(Δβ * z / 2) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h1, normSq_exp_I_mul_ofReal]
  rw [Complex.normSq_neg, Complex.normSq_I, hexp, ← Complex.ofReal_mul, ← Complex.ofReal_sin,
    Complex.normSq_ofReal, Complex.normSq_ofReal]
  ring

/-- Total guided-wave power conservation $P_1(z) + P_2(z) = P_0$ for a symmetric directional
coupler ($\kappa_{12} = \kappa_{21} = \kappa \ne 0$). -/
theorem guidedPower₁_add_guidedPower₂ (P₀ : ℝ) {κ : ℝ} (hκ : κ ≠ 0) (Δβ z : ℝ) :
    guidedPower₁ P₀ κ κ Δβ z + guidedPower₂ P₀ κ κ Δβ z = P₀ := by
  have hpos : 0 < κ * κ + (Δβ / 2) ^ 2 := by
    have : 0 < κ * κ := mul_self_pos.mpr hκ
    positivity
  have hγ_ne : coupledModeEigenvalue κ κ Δβ ≠ 0 := (coupledModeEigenvalue_pos hpos).ne'
  have hγ_sq : coupledModeEigenvalue κ κ Δβ ^ 2 = κ * κ + (Δβ / 2) ^ 2 :=
    coupledModeEigenvalue_sq hpos.le
  unfold guidedPower₁ guidedPower₂
  rw [normSq_coupledModeSol₁, normSq_coupledModeSol₂, ← mul_add]
  have hsum :
      Real.cos (coupledModeEigenvalue κ κ Δβ * z) ^ 2 +
        (Δβ / (2 * coupledModeEigenvalue κ κ Δβ)) ^ 2 *
          Real.sin (coupledModeEigenvalue κ κ Δβ * z) ^ 2 +
        (κ / coupledModeEigenvalue κ κ Δβ) ^ 2 *
          Real.sin (coupledModeEigenvalue κ κ Δβ * z) ^ 2 = 1 := by
    have hcoeff :
        (Δβ / (2 * coupledModeEigenvalue κ κ Δβ)) ^ 2 +
          (κ / coupledModeEigenvalue κ κ Δβ) ^ 2 = 1 := by
      field_simp [hγ_ne]
      linarith [hγ_sq]
    calc
      Real.cos (coupledModeEigenvalue κ κ Δβ * z) ^ 2 +
          (Δβ / (2 * coupledModeEigenvalue κ κ Δβ)) ^ 2 *
            Real.sin (coupledModeEigenvalue κ κ Δβ * z) ^ 2 +
          (κ / coupledModeEigenvalue κ κ Δβ) ^ 2 *
            Real.sin (coupledModeEigenvalue κ κ Δβ * z) ^ 2
        = Real.cos (coupledModeEigenvalue κ κ Δβ * z) ^ 2 +
            ((Δβ / (2 * coupledModeEigenvalue κ κ Δβ)) ^ 2 +
              (κ / coupledModeEigenvalue κ κ Δβ) ^ 2) *
              Real.sin (coupledModeEigenvalue κ κ Δβ * z) ^ 2 := by ring
      _ = Real.cos (coupledModeEigenvalue κ κ Δβ * z) ^ 2 +
            Real.sin (coupledModeEigenvalue κ κ Δβ * z) ^ 2 := by rw [hcoeff, one_mul]
      _ = 1 := Real.cos_sq_add_sin_sq _
  rw [hsum, mul_one]

/-! ### Two-Port Transmission Coefficients and Power Transfer Function -/

/-- Normalized coupling parameter $\theta = \sqrt{1 + (\Delta\beta L_0 / \pi)^2}$. -/
noncomputable def coupledModeTheta (Δβ L₀ : ℝ) : ℝ :=
  Real.sqrt (1 + (Δβ * L₀ / Real.pi) ^ 2)

lemma coupledModeTheta_def (Δβ L₀ : ℝ) :
    coupledModeTheta Δβ L₀ = Real.sqrt (1 + (Δβ * L₀ / Real.pi) ^ 2) := rfl

lemma coupledModeTheta_ge_one (Δβ L₀ : ℝ) : 1 ≤ coupledModeTheta Δβ L₀ := by
  unfold coupledModeTheta
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [sq_nonneg (Δβ * L₀ / Real.pi)]

lemma coupledModeTheta_pos (Δβ L₀ : ℝ) : 0 < coupledModeTheta Δβ L₀ :=
  lt_of_lt_of_le zero_lt_one (coupledModeTheta_ge_one Δβ L₀)

lemma coupledModeTheta_sq (Δβ L₀ : ℝ) :
    coupledModeTheta Δβ L₀ ^ 2 = 1 + (Δβ * L₀ / Real.pi) ^ 2 := by
  unfold coupledModeTheta
  exact Real.sq_sqrt (by positivity)

/-- Two-port through transmission coefficient $T_{11}(\Delta\beta, L_0)$ of the main waveguide
at transfer length $L_0 = \pi / (2\kappa)$. -/
noncomputable def transmissionCoeff₁₁ (Δβ L₀ : ℝ) : ℂ :=
  let θ := coupledModeTheta Δβ L₀
  Complex.exp (Complex.I * (Δβ * L₀ / 2 : ℝ)) *
    (Complex.cos (Real.pi / 2 * θ) - Complex.I * ((Δβ * L₀ / 2 : ℝ) * normSinc (θ / 2)))

lemma transmissionCoeff₁₁_def (Δβ L₀ : ℝ) :
    transmissionCoeff₁₁ Δβ L₀ =
      Complex.exp (Complex.I * (Δβ * L₀ / 2 : ℝ)) *
        (Complex.cos (Real.pi / 2 * coupledModeTheta Δβ L₀) -
          Complex.I * ((Δβ * L₀ / 2 : ℝ) * normSinc (coupledModeTheta Δβ L₀ / 2))) := rfl

/-- Two-port cross transmission coefficient $T_{21}(\Delta\beta, L_0)$ coupling the main
waveguide into the pinching antenna at transfer length $L_0 = \pi / (2\kappa)$. -/
noncomputable def transmissionCoeff₂₁ (Δβ L₀ : ℝ) : ℂ :=
  let θ := coupledModeTheta Δβ L₀
  (Real.pi / 2 : ℝ) * Complex.exp (-Complex.I * (Real.pi / 2 : ℝ)) *
    Complex.exp (-Complex.I * (Δβ * L₀ / 2 : ℝ)) * normSinc (θ / 2)

lemma transmissionCoeff₂₁_def (Δβ L₀ : ℝ) :
    transmissionCoeff₂₁ Δβ L₀ =
      (Real.pi / 2 : ℝ) * Complex.exp (-Complex.I * (Real.pi / 2 : ℝ)) *
        Complex.exp (-Complex.I * (Δβ * L₀ / 2 : ℝ)) * normSinc (coupledModeTheta Δβ L₀ / 2) := rfl

lemma transmissionCoeff₂₁_polar_eq (Δβ L₀ : ℝ) :
    transmissionCoeff₂₁ Δβ L₀ =
      ((Real.pi / 2 * normSinc (coupledModeTheta Δβ L₀ / 2) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((Real.pi / 2 + Δβ * L₀ / 2 : ℝ) : ℂ)) := by
  rw [transmissionCoeff₂₁_def]
  have hexp :
      Complex.exp (-Complex.I * (Real.pi / 2 : ℝ)) *
          Complex.exp (-Complex.I * (Δβ * L₀ / 2 : ℝ)) =
        Complex.exp (-Complex.I * ((Real.pi / 2 + Δβ * L₀ / 2 : ℝ) : ℂ)) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc
    (Real.pi / 2 : ℝ) * Complex.exp (-Complex.I * (Real.pi / 2 : ℝ)) *
        Complex.exp (-Complex.I * (Δβ * L₀ / 2 : ℝ)) * normSinc (coupledModeTheta Δβ L₀ / 2)
      = ((Real.pi / 2 : ℝ) : ℂ) * ((normSinc (coupledModeTheta Δβ L₀ / 2) : ℝ) : ℂ) *
          (Complex.exp (-Complex.I * (Real.pi / 2 : ℝ)) *
            Complex.exp (-Complex.I * (Δβ * L₀ / 2 : ℝ))) := by ring
    _ = ((Real.pi / 2 * normSinc (coupledModeTheta Δβ L₀ / 2) : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((Real.pi / 2 + Δβ * L₀ / 2 : ℝ) : ℂ)) := by
        rw [Complex.ofReal_mul, hexp]

private lemma eigenvalue_mul_transferLength {κ Δβ L₀ : ℝ} (hκ : 0 < κ)
    (hL : L₀ = Real.pi / (2 * κ)) :
    coupledModeEigenvalue κ κ Δβ * L₀ = Real.pi / 2 * coupledModeTheta Δβ L₀ := by
  have h2κ : 0 < 2 * κ := by positivity
  have hL_pos : 0 < L₀ := by rw [hL]; exact div_pos Real.pi_pos h2κ
  have hκL : κ * L₀ = Real.pi / 2 := by
    rw [hL]
    field_simp [hκ.ne']
  unfold coupledModeEigenvalue coupledModeTheta
  calc
    Real.sqrt (κ * κ + (Δβ / 2) ^ 2) * L₀
      = Real.sqrt (κ * κ + (Δβ / 2) ^ 2) * Real.sqrt (L₀ ^ 2) := by
        rw [Real.sqrt_sq hL_pos.le]
    _ = Real.sqrt ((κ * κ + (Δβ / 2) ^ 2) * L₀ ^ 2) := by
        rw [← Real.sqrt_mul (by positivity)]
    _ = Real.sqrt ((Real.pi / 2) ^ 2 * (1 + (Δβ * L₀ / Real.pi) ^ 2)) := by
        congr 1
        have h1 : (κ * κ + (Δβ / 2) ^ 2) * L₀ ^ 2 = (κ * L₀) ^ 2 + (Δβ * L₀ / 2) ^ 2 := by ring
        rw [h1, hκL]
        field_simp [Real.pi_ne_zero]
    _ = Real.sqrt ((Real.pi / 2) ^ 2) * Real.sqrt (1 + (Δβ * L₀ / Real.pi) ^ 2) := by
        rw [Real.sqrt_mul (by positivity)]
    _ = Real.pi / 2 * Real.sqrt (1 + (Δβ * L₀ / Real.pi) ^ 2) := by
        rw [Real.sqrt_sq (by positivity)]

private lemma normSinc_half_coupledModeTheta (Δβ L₀ : ℝ) :
    normSinc (coupledModeTheta Δβ L₀ / 2) =
      Real.sin (Real.pi / 2 * coupledModeTheta Δβ L₀) /
        (Real.pi / 2 * coupledModeTheta Δβ L₀) := by
  have hθ_ne : coupledModeTheta Δβ L₀ ≠ 0 := (coupledModeTheta_pos Δβ L₀).ne'
  rw [normSinc_of_ne_zero (div_ne_zero hθ_ne two_ne_zero)]
  have hpi : Real.pi * (coupledModeTheta Δβ L₀ / 2) = Real.pi / 2 * coupledModeTheta Δβ L₀ := by
    ring
  rw [hpi]

/-- Evaluating `coupledModeSol₁` at the transfer length $z = L_0 = \pi / (2\kappa)$ yields
$T_{11}(\Delta\beta, L_0)$. -/
theorem coupledModeSol₁_transferLength_eq {κ Δβ L₀ : ℝ} (hκ : 0 < κ)
    (hL : L₀ = Real.pi / (2 * κ)) :
    coupledModeSol₁ κ κ Δβ L₀ = transmissionCoeff₁₁ Δβ L₀ := by
  have hγL : coupledModeEigenvalue κ κ Δβ * L₀ = Real.pi / 2 * coupledModeTheta Δβ L₀ :=
    eigenvalue_mul_transferLength hκ hL
  have hθ_ne : coupledModeTheta Δβ L₀ ≠ 0 := (coupledModeTheta_pos Δβ L₀).ne'
  have hγ_ne : coupledModeEigenvalue κ κ Δβ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hγL
    have : Real.pi / 2 * coupledModeTheta Δβ L₀ ≠ 0 :=
      mul_ne_zero (by positivity) hθ_ne
    exact this hγL.symm
  have hsinc := normSinc_half_coupledModeTheta Δβ L₀
  have hL_pos : 0 < L₀ := by
    rw [hL]
    exact div_pos Real.pi_pos (by positivity)
  have hcoeff :
      (Δβ / (2 * coupledModeEigenvalue κ κ Δβ)) * Real.sin (Real.pi / 2 * coupledModeTheta Δβ L₀) =
        (Δβ * L₀ / 2) * normSinc (coupledModeTheta Δβ L₀ / 2) := by
    rw [← hγL, hsinc, ← hγL]
    field_simp [hγ_ne, hL_pos.ne']
  have hγL_C :
      (coupledModeEigenvalue κ κ Δβ : ℂ) * (L₀ : ℂ) =
        ((Real.pi : ℂ) / 2) * (coupledModeTheta Δβ L₀ : ℂ) := by
    exact_mod_cast hγL
  unfold coupledModeSol₁ transmissionCoeff₁₁
  dsimp only
  rw [hγL_C]
  congr 3
  exact_mod_cast hcoeff

/-- Evaluating `coupledModeSol₂` at the transfer length $z = L_0 = \pi / (2\kappa)$ yields
$T_{21}(\Delta\beta, L_0)$. -/
theorem coupledModeSol₂_transferLength_eq {κ Δβ L₀ : ℝ} (hκ : 0 < κ)
    (hL : L₀ = Real.pi / (2 * κ)) :
    coupledModeSol₂ κ κ Δβ L₀ = transmissionCoeff₂₁ Δβ L₀ := by
  have hγL : coupledModeEigenvalue κ κ Δβ * L₀ = Real.pi / 2 * coupledModeTheta Δβ L₀ :=
    eigenvalue_mul_transferLength hκ hL
  have hθ_ne : coupledModeTheta Δβ L₀ ≠ 0 := (coupledModeTheta_pos Δβ L₀).ne'
  have hγ_ne : coupledModeEigenvalue κ κ Δβ ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hγL
    exact (mul_ne_zero (by positivity) hθ_ne) hγL.symm
  have hκL : κ * L₀ = Real.pi / 2 := by
    rw [hL]
    field_simp [hκ.ne']
  have hsinc := normSinc_half_coupledModeTheta Δβ L₀
  have hcoeff :
      (κ / coupledModeEigenvalue κ κ Δβ) * Real.sin (coupledModeEigenvalue κ κ Δβ * L₀) =
        (Real.pi / 2) * normSinc (coupledModeTheta Δβ L₀ / 2) := by
    rw [hsinc, ← hγL]
    have hL_pos : 0 < L₀ := by rw [hL]; exact div_pos Real.pi_pos (by positivity)
    calc
      (κ / coupledModeEigenvalue κ κ Δβ) * Real.sin (coupledModeEigenvalue κ κ Δβ * L₀)
        = (κ * L₀) *
            (Real.sin (coupledModeEigenvalue κ κ Δβ * L₀) /
              (coupledModeEigenvalue κ κ Δβ * L₀)) := by
          field_simp [hγ_ne, hL_pos.ne']
      _ = (Real.pi / 2) *
            (Real.sin (coupledModeEigenvalue κ κ Δβ * L₀) /
              (coupledModeEigenvalue κ κ Δβ * L₀)) := by rw [hκL]
  have hexp_negI : Complex.exp (-Complex.I * (Real.pi / 2 : ℝ)) = -Complex.I := by
    have h1 : -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = (((-(Real.pi / 2) : ℝ) : ℂ) * Complex.I) := by
      push_cast
      ring
    rw [h1, Complex.exp_mul_I]
    simp [Complex.cos_neg, Complex.sin_neg]
  unfold coupledModeSol₂ transmissionCoeff₂₁
  dsimp only
  rw [hexp_negI]
  have hcoeffC :
      ((κ / coupledModeEigenvalue κ κ Δβ : ℝ) : ℂ) *
          Complex.sin ((coupledModeEigenvalue κ κ Δβ : ℂ) * (L₀ : ℂ)) =
        ((Real.pi / 2 : ℝ) : ℂ) * ((normSinc (coupledModeTheta Δβ L₀ / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_sin]
    exact_mod_cast hcoeff
  calc
    (-Complex.I) *
        (((κ / coupledModeEigenvalue κ κ Δβ : ℝ) : ℂ) *
          Complex.exp (-Complex.I * ((Δβ * L₀ / 2 : ℝ) : ℂ)) *
          Complex.sin ((coupledModeEigenvalue κ κ Δβ : ℂ) * (L₀ : ℂ)))
      = (-Complex.I) * Complex.exp (-Complex.I * ((Δβ * L₀ / 2 : ℝ) : ℂ)) *
          (((κ / coupledModeEigenvalue κ κ Δβ : ℝ) : ℂ) *
            Complex.sin ((coupledModeEigenvalue κ κ Δβ : ℂ) * (L₀ : ℂ))) := by ring
    _ = (-Complex.I) * Complex.exp (-Complex.I * ((Δβ * L₀ / 2 : ℝ) : ℂ)) *
          (((Real.pi / 2 : ℝ) : ℂ) * ((normSinc (coupledModeTheta Δβ L₀ / 2) : ℝ) : ℂ)) := by
        rw [hcoeffC]
    _ = ((Real.pi / 2 : ℝ) : ℂ) * -Complex.I *
          Complex.exp (-Complex.I * ((Δβ * L₀ / 2 : ℝ) : ℂ)) *
          ((normSinc (coupledModeTheta Δβ L₀ / 2) : ℝ) : ℂ) := by ring

/-- Normalized power transfer function $\mathcal{T}(\Delta\beta, L_0) =
\frac{\pi^2}{4}\mathrm{sinc}^2(\theta / 2)$ from the main waveguide into the pinching antenna. -/
noncomputable def powerTransfer (Δβ L₀ : ℝ) : ℝ :=
  Real.pi ^ 2 / 4 * normSinc (coupledModeTheta Δβ L₀ / 2) ^ 2

lemma powerTransfer_def (Δβ L₀ : ℝ) :
    powerTransfer Δβ L₀ = Real.pi ^ 2 / 4 * normSinc (coupledModeTheta Δβ L₀ / 2) ^ 2 := rfl

theorem powerTransfer_eq_normSq_transmissionCoeff₂₁ (Δβ L₀ : ℝ) :
    powerTransfer Δβ L₀ = Complex.normSq (transmissionCoeff₂₁ Δβ L₀) := by
  unfold powerTransfer transmissionCoeff₂₁
  dsimp only
  rw [map_mul, map_mul, map_mul]
  have hexp1 : Complex.normSq (Complex.exp (-Complex.I * (Real.pi / 2 : ℝ))) = 1 := by
    have h1 : -Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = Complex.I * ((-(Real.pi / 2) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h1, normSq_exp_I_mul_ofReal]
  have hexp2 : Complex.normSq (Complex.exp (-Complex.I * (Δβ * L₀ / 2 : ℝ))) = 1 := by
    have h1 : -Complex.I * ((Δβ * L₀ / 2 : ℝ) : ℂ) = Complex.I * ((-(Δβ * L₀ / 2) : ℝ) : ℂ) := by
      push_cast
      ring
    rw [h1, normSq_exp_I_mul_ofReal]
  rw [hexp1, hexp2, Complex.normSq_ofReal, Complex.normSq_ofReal]
  ring

/-- Lossless two-port power conservation $|T_{11}(\Delta\beta, L_0)|^2 +
|T_{21}(\Delta\beta, L_0)|^2 = 1$. -/
theorem normSq_transmissionCoeff₁₁_add_normSq_transmissionCoeff₂₁ (Δβ L₀ : ℝ) :
    Complex.normSq (transmissionCoeff₁₁ Δβ L₀) +
      Complex.normSq (transmissionCoeff₂₁ Δβ L₀) = 1 := by
  have hθ_ne : coupledModeTheta Δβ L₀ ≠ 0 := (coupledModeTheta_pos Δβ L₀).ne'
  have hθ_sq : coupledModeTheta Δβ L₀ ^ 2 = 1 + (Δβ * L₀ / Real.pi) ^ 2 :=
    coupledModeTheta_sq Δβ L₀
  have hsinc := normSinc_half_coupledModeTheta Δβ L₀
  have hT11 :
      Complex.normSq (transmissionCoeff₁₁ Δβ L₀) =
        Real.cos (Real.pi / 2 * coupledModeTheta Δβ L₀) ^ 2 +
          ((Δβ * L₀ / 2) * normSinc (coupledModeTheta Δβ L₀ / 2)) ^ 2 := by
    unfold transmissionCoeff₁₁
    dsimp only
    rw [map_mul, normSq_exp_I_mul_ofReal, one_mul]
    have hcos_eq : Complex.cos (((Real.pi : ℂ) / 2) * (coupledModeTheta Δβ L₀ : ℂ)) =
        ((Real.cos (Real.pi / 2 * coupledModeTheta Δβ L₀) : ℝ) : ℂ) := by
      have harg :
          ((Real.pi : ℂ) / 2) * (coupledModeTheta Δβ L₀ : ℂ) =
            ((Real.pi / 2 * coupledModeTheta Δβ L₀ : ℝ) : ℂ) := by
        push_cast
        ring
      rw [harg, Complex.ofReal_cos]
    rw [hcos_eq]
    set θ : ℝ := coupledModeTheta Δβ L₀
    have hsplit :
        (↑(Real.cos (Real.pi / 2 * θ)) -
          Complex.I * (↑(Δβ * L₀ / 2) * ↑(normSinc (θ / 2))) : ℂ) =
          ((Real.cos (Real.pi / 2 * θ) : ℝ) : ℂ) +
            ((-(Δβ * L₀ / 2 * normSinc (θ / 2)) : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hsplit, Complex.normSq_add_mul_I]
    ring
  rw [hT11, ← powerTransfer_eq_normSq_transmissionCoeff₂₁]
  unfold powerTransfer
  rw [hsinc]
  set θ : ℝ := coupledModeTheta Δβ L₀
  have hθ_pi : Real.pi ^ 2 * θ ^ 2 = Real.pi ^ 2 + Δβ ^ 2 * L₀ ^ 2 := by
    rw [hθ_sq]
    field_simp [Real.pi_ne_zero]
  have hcoeff :
      ((Δβ * L₀ / 2) * (Real.sin (Real.pi / 2 * θ) / (Real.pi / 2 * θ))) ^ 2 +
        Real.pi ^ 2 / 4 * (Real.sin (Real.pi / 2 * θ) / (Real.pi / 2 * θ)) ^ 2 =
      Real.sin (Real.pi / 2 * θ) ^ 2 := by
    field_simp [Real.pi_ne_zero, hθ_ne]
    nlinarith [hθ_pi]
  linarith [Real.cos_sq_add_sin_sq (Real.pi / 2 * θ), hcoeff]

theorem normSq_transmissionCoeff₁₁_eq (Δβ L₀ : ℝ) :
    Complex.normSq (transmissionCoeff₁₁ Δβ L₀) = 1 - powerTransfer Δβ L₀ := by
  have h := normSq_transmissionCoeff₁₁_add_normSq_transmissionCoeff₂₁ Δβ L₀
  rw [← powerTransfer_eq_normSq_transmissionCoeff₂₁] at h
  linarith

lemma powerTransfer_nonneg (Δβ L₀ : ℝ) : 0 ≤ powerTransfer Δβ L₀ := by
  rw [powerTransfer_eq_normSq_transmissionCoeff₂₁]
  exact Complex.normSq_nonneg _

lemma powerTransfer_le_one (Δβ L₀ : ℝ) : powerTransfer Δβ L₀ ≤ 1 := by
  have h := normSq_transmissionCoeff₁₁_eq Δβ L₀
  have hnn : 0 ≤ Complex.normSq (transmissionCoeff₁₁ Δβ L₀) := Complex.normSq_nonneg _
  linarith

/-- Under phase-matched propagation ($\Delta\beta = 0$), complete power transfer
$\mathcal{T}(0, L_0) = 1$ occurs. -/
@[simp]
theorem powerTransfer_zero (L₀ : ℝ) : powerTransfer 0 L₀ = 1 := by
  unfold powerTransfer coupledModeTheta
  have hsq : Real.sqrt (1 + (0 * L₀ / Real.pi) ^ 2) = 1 := by simp
  rw [hsq, one_div, normSinc_half]
  field_simp [Real.pi_ne_zero]
  norm_num

/-- At the critical phase mismatch $\Delta\beta = \pi \sqrt{3} / L_0$, radiation is completely
suppressed ($\mathcal{T} = 0$). -/
theorem powerTransfer_deactivated {L₀ : ℝ} (hL : L₀ ≠ 0) :
    powerTransfer (Real.pi * Real.sqrt 3 / L₀) L₀ = 0 := by
  unfold powerTransfer coupledModeTheta
  have harg : (Real.pi * Real.sqrt 3 / L₀ * L₀ / Real.pi) ^ 2 = 3 := by
    have h1 : Real.pi * Real.sqrt 3 / L₀ * L₀ / Real.pi = Real.sqrt 3 := by
      field_simp [hL, Real.pi_ne_zero]
    rw [h1, Real.sq_sqrt (by norm_num)]
  have hfour : (1 : ℝ) + 3 = 2 ^ 2 := by norm_num
  rw [harg, hfour, Real.sqrt_sq (by norm_num)]
  norm_num

theorem transmissionCoeff₂₁_deactivated {L₀ : ℝ} (hL : L₀ ≠ 0) :
    transmissionCoeff₂₁ (Real.pi * Real.sqrt 3 / L₀) L₀ = 0 := by
  rw [← Complex.normSq_eq_zero, ← powerTransfer_eq_normSq_transmissionCoeff₂₁,
    powerTransfer_deactivated hL]

theorem normSq_transmissionCoeff₁₁_deactivated {L₀ : ℝ} (hL : L₀ ≠ 0) :
    Complex.normSq (transmissionCoeff₁₁ (Real.pi * Real.sqrt 3 / L₀) L₀) = 1 := by
  rw [normSq_transmissionCoeff₁₁_eq, powerTransfer_deactivated hL, sub_zero]

/-- Feasible interval $\mathcal{B} = \{ \Delta\beta \in \mathbb{R} \mid 0 \le \Delta\beta L_0 \le
\pi\sqrt{3} \}$ providing full continuous control over $\mathcal{T} \in [0, 1]$. -/
noncomputable def feasiblePhaseMismatchSet (L₀ : ℝ) : Set ℝ :=
  Set.Icc 0 (Real.pi * Real.sqrt 3 / L₀)

lemma mem_feasiblePhaseMismatchSet_iff {L₀ Δβ : ℝ} (hL : 0 < L₀) :
    Δβ ∈ feasiblePhaseMismatchSet L₀ ↔ 0 ≤ Δβ * L₀ ∧ Δβ * L₀ ≤ Real.pi * Real.sqrt 3 := by
  simp only [feasiblePhaseMismatchSet, Set.mem_Icc]
  constructor
  · rintro ⟨h0, h1⟩
    exact ⟨mul_nonneg h0 hL.le, (le_div_iff₀ hL).mp h1⟩
  · rintro ⟨h0, h1⟩
    exact ⟨nonneg_of_mul_nonneg_left h0 hL, (le_div_iff₀ hL).mpr h1⟩

lemma coupledModeTheta_div_two_mem_Icc {L₀ Δβ : ℝ} (hL : 0 < L₀)
    (hmem : Δβ ∈ feasiblePhaseMismatchSet L₀) :
    coupledModeTheta Δβ L₀ / 2 ∈ Set.Icc (1 / 2) 1 := by
  rcases (mem_feasiblePhaseMismatchSet_iff hL).mp hmem with ⟨h0, h1⟩
  have hge := coupledModeTheta_ge_one Δβ L₀
  refine ⟨by linarith, ?_⟩
  have hle2 : coupledModeTheta Δβ L₀ ≤ 2 := by
    unfold coupledModeTheta
    refine Real.sqrt_le_iff.mpr ⟨by norm_num, ?_⟩
    have hdiv : Δβ * L₀ / Real.pi ≤ Real.sqrt 3 := by
      rw [div_le_iff₀ Real.pi_pos]
      linarith [mul_comm Real.pi (Real.sqrt 3)]
    have hdiv0 : 0 ≤ Δβ * L₀ / Real.pi := div_nonneg h0 Real.pi_pos.le
    have hsq : (Δβ * L₀ / Real.pi) ^ 2 ≤ 3 := by
      calc
        (Δβ * L₀ / Real.pi) ^ 2 ≤ Real.sqrt 3 ^ 2 := by nlinarith
        _ = 3 := Real.sq_sqrt (by norm_num)
    linarith
  linarith

/-- On the feasible phase-mismatch set $\mathcal{B}$, the normalized power transfer function
$\mathcal{T}(\cdot, L_0)$ is strictly decreasing. -/
theorem strictAntiOn_powerTransfer {L₀ : ℝ} (hL : 0 < L₀) :
    StrictAntiOn (fun Δβ ↦ powerTransfer Δβ L₀) (feasiblePhaseMismatchSet L₀) := by
  intro x hx y hy hxy
  rcases (mem_feasiblePhaseMismatchSet_iff hL).mp hx with ⟨hx0, hx1⟩
  rcases (mem_feasiblePhaseMismatchSet_iff hL).mp hy with ⟨hy0, hy1⟩
  have hθlt : coupledModeTheta x L₀ / 2 < coupledModeTheta y L₀ / 2 := by
    suffices h : coupledModeTheta x L₀ < coupledModeTheta y L₀ by linarith
    unfold coupledModeTheta
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    have h1 : x * L₀ / Real.pi < y * L₀ / Real.pi :=
      div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hxy hL) Real.pi_pos
    have h0 : 0 ≤ x * L₀ / Real.pi := div_nonneg hx0 Real.pi_pos.le
    nlinarith
  have hxmem := coupledModeTheta_div_two_mem_Icc hL hx
  have hymem := coupledModeTheta_div_two_mem_Icc hL hy
  have hsub : Set.Icc (1 / 2 : ℝ) 1 ⊆ Set.Icc 0 1 :=
    Set.Icc_subset_Icc (by norm_num) le_rfl
  have hsinc_lt :
      normSinc (coupledModeTheta y L₀ / 2) < normSinc (coupledModeTheta x L₀ / 2) :=
    strictAntiOn_normSinc (hsub hxmem) (hsub hymem) hθlt
  have hnonneg : 0 ≤ normSinc (coupledModeTheta y L₀ / 2) :=
    normSinc_nonneg_of_mem_Icc (hsub hymem).1 (hsub hymem).2
  unfold powerTransfer
  have hsq_lt :
      normSinc (coupledModeTheta y L₀ / 2) ^ 2 < normSinc (coupledModeTheta x L₀ / 2) ^ 2 := by
    nlinarith
  exact mul_lt_mul_of_pos_left hsq_lt (by positivity)

/-- Every target power transfer $\eta \in [0, 1]$ is achieved by a unique phase mismatch
$\Delta\beta \in \mathcal{B}$. -/
theorem bijOn_powerTransfer {L₀ : ℝ} (hL : 0 < L₀) :
    Set.BijOn (fun Δβ ↦ powerTransfer Δβ L₀) (feasiblePhaseMismatchSet L₀) (Set.Icc 0 1) := by
  refine ⟨fun Δβ _ ↦ ⟨powerTransfer_nonneg Δβ L₀, powerTransfer_le_one Δβ L₀⟩,
    (strictAntiOn_powerTransfer hL).injOn, ?_⟩
  have hcont : Continuous (fun Δβ ↦ powerTransfer Δβ L₀) := by
    unfold powerTransfer coupledModeTheta
    refine continuous_const.mul ((continuous_normSinc.comp ?_).pow 2)
    have hpoly : Continuous (fun Δβ : ℝ ↦ 1 + (Δβ * L₀ / Real.pi) ^ 2) :=
      continuous_const.add (((continuous_id.mul continuous_const).div_const Real.pi).pow 2)
    exact hpoly.sqrt.div_const 2
  have hconn : IsConnected (feasiblePhaseMismatchSet L₀) :=
    isConnected_Icc (div_nonneg (by positivity) hL.le)
  have himg := hconn.image (fun Δβ ↦ powerTransfer Δβ L₀) hcont.continuousOn
  have h1 : (1 : ℝ) ∈ (fun Δβ ↦ powerTransfer Δβ L₀) '' feasiblePhaseMismatchSet L₀ :=
    ⟨0, ⟨le_rfl, div_nonneg (by positivity) hL.le⟩, powerTransfer_zero L₀⟩
  have h0 : (0 : ℝ) ∈ (fun Δβ ↦ powerTransfer Δβ L₀) '' feasiblePhaseMismatchSet L₀ :=
    ⟨Real.pi * Real.sqrt 3 / L₀, ⟨div_nonneg (by positivity) hL.le, le_rfl⟩,
      powerTransfer_deactivated hL.ne'⟩
  have hord := himg.2.ordConnected.out h0 h1
  intro y hy
  exact hord hy

end Papers.arxiv_2605_26714
