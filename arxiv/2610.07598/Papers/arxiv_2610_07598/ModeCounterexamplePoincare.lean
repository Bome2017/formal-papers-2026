module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nangao Zhang, "Stability threshold of the
   Poiseuille flow in 2D Navier-Stokes Boussinesq equations", arXiv:2610.07598,
   https://arxiv.org/abs/2610.07598. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2610.07598/README.md.
-/

public import Papers.arxiv_2610_07598.FunctionalInequalities

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Papers.arxiv_2610_07598.SobolevBounds

/-!
# Channel Dirichlet Resolvent and Spectral Poincaré Inequality

Principal Dirichlet eigenmode `e₀(y) = cos(π y / 2)`, exact Dirichlet resolvent `(d²/dy² - 1)⁻¹`
on `[-1, 1]`, and the `AddCircle 4` odd-reflected Parseval spectral Poincaré inequality for even
`C¹` functions orthogonal to `e₀`, for Nangao Zhang, *Stability threshold of the Poiseuille flow
in 2D Navier-Stokes Boussinesq equations* (`arXiv:2610.07598`, `arXiv:2610.07598v1`), under
standard Lean axioms.

## Main declarations

* `e0Real`, `e0`, `resolventR`, `resolventRDeriv`: principal Dirichlet mode `cos(π y / 2)` and
  exact variation-of-parameters resolvent `(d²/dy² - 1)⁻¹` on `[-1, 1]`.
* `modeLap_one_resolventR`, `modeProfileRegular_resolventR`, `resolventR_e0`,
  `resolventR_even`, `yInner_resolventR_e0`: regularity, parity, and `e₀`-orthogonality of `R`.
* `yNormSq_channel_le_even_orth`, `yNorm_resolventR_le_of_even_orth`,
  `ySupNorm_resolventR_le_of_even_orth`: spectral Poincaré inequality
  `‖v‖²_{L²[-1,1]} ≤ (4 / (9π²)) ‖∂_y v‖²_{L²[-1,1]}` and `L^∞` resolvent contraction on `e₀^⊥`.

## Source correspondence

Corresponds to `arXiv:2610.07598` (`arXiv:2610.07598v1`):
* Section 4, spectral resolvent and elliptic Poincaré estimates on `[-1, 1]` for `\eqref{4.1}` and
  Lemma 4.2 `\eqref{4.48}`.
-/

public section

namespace Papers.arxiv_2610_07598

open MeasureTheory Set Complex Filter
open scoped Topology Interval

/-! ### 1. Channel Measure Scaffolding and Principal Dirichlet Mode `e₀(y) = cos(π y / 2)` -/

theorem memLp_channel_of_continuous {F : Type*} [NormedAddCommGroup F] {g : ℝ → F}
    (hg : Continuous g) (p : ENNReal) : MemLp g p VerticalDomain.channel.measure := by
  rw [VerticalDomain.measure_def, VerticalDomain.domainSet_channel]
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg.continuousOn
  exact MemLp.of_bound hg.aestronglyMeasurable C
    ((ae_restrict_iff' measurableSet_Icc).mpr (.of_forall hC))

theorem modeProfileRegular_channel_of_cont {g : ℝ → ℂ}
    (hg : Differentiable ℝ g) (hdg : Differentiable ℝ (dyFun g))
    (hddg : Continuous (dyyFun g)) (hbdry : ∀ y ∈ VerticalDomain.channel.boundarySet, g y = 0) :
    ModeProfileRegular .channel g where
  memLp_g := memLp_channel_of_continuous hg.continuous 2
  memLp_dy := memLp_channel_of_continuous hdg.continuous 2
  memLp_dyy := memLp_channel_of_continuous hddg 2
  memLp_y_g := memLp_channel_of_continuous (by have := hg.continuous; fun_prop) 2
  memLp_y_dy := memLp_channel_of_continuous (by have := hdg.continuous; fun_prop) 2
  memLp_y2_g := memLp_channel_of_continuous (by have := hg.continuous; fun_prop) 2
  diff_g := hg
  diff_dy := hdg
  bdry_zero := hbdry

theorem yInner_channel_eq_intervalIntegral (f g : ℝ → ℂ) :
    yInner .channel f g = ∫ y in (-1)..1, f y * starRingEnd ℂ (g y) := by
  rw [yInner_def, VerticalDomain.measure_def, VerticalDomain.domainSet_channel,
    integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

theorem yNormSq_channel_eq_intervalIntegral {F : Type*} [NormedAddCommGroup F] (f : ℝ → F) :
    yNormSq .channel f = ∫ y in (-1)..1, ‖f y‖ ^ 2 := by
  rw [yNormSq_def, VerticalDomain.measure_def, VerticalDomain.domainSet_channel,
    integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1)]

private lemma dyFun_eq_deriv {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : ℝ → F) : dyFun h = deriv h := by
  ext y; exact dyFun_apply h y

/-- Real principal Dirichlet mode `cos(π y / 2)` on `[-1, 1]`. -/
noncomputable def e0Real (y : ℝ) : ℝ :=
  Real.cos (Real.pi / 2 * y)

theorem e0Real_def (y : ℝ) : e0Real y = Real.cos (Real.pi / 2 * y) := by rfl

/-- Complex principal Dirichlet mode `e₀(y) = cos(π y / 2)` on `[-1, 1]`. -/
noncomputable def e0 (y : ℝ) : ℂ :=
  (e0Real y : ℂ)

theorem e0_def (y : ℝ) : e0 y = (e0Real y : ℂ) := by rfl

theorem continuous_e0Real : Continuous e0Real := by
  unfold e0Real; fun_prop

theorem continuous_e0 : Continuous e0 := by
  unfold e0; exact Complex.continuous_ofReal.comp continuous_e0Real

theorem e0Real_neg (y : ℝ) : e0Real (-y) = e0Real y := by
  simp [e0Real, mul_neg]

theorem e0_neg (y : ℝ) : e0 (-y) = e0 y := by
  simp [e0, e0Real_neg]

theorem e0Real_one : e0Real 1 = 0 := by
  simp [e0Real, Real.cos_pi_div_two]

theorem e0Real_neg_one : e0Real (-1) = 0 := by
  rw [e0Real_neg, e0Real_one]

theorem e0_bdry (y : ℝ) (hy : y ∈ VerticalDomain.channel.boundarySet) : e0 y = 0 := by
  rw [VerticalDomain.boundarySet_channel] at hy
  rcases hy with rfl | rfl <;> simp [e0, e0Real_neg_one, e0Real_one]

theorem hasDerivAt_e0Real (y : ℝ) :
    HasDerivAt e0Real (-(Real.pi / 2) * Real.sin (Real.pi / 2 * y)) y := by
  have hd := ((hasDerivAt_id y).const_mul (Real.pi / 2)).cos
  refine hd.congr_deriv ?_
  dsimp only [id]; ring

theorem hasDerivAt_e0 (y : ℝ) :
    HasDerivAt e0 ((-(Real.pi / 2) * Real.sin (Real.pi / 2 * y) : ℝ) : ℂ) y :=
  Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y (hasDerivAt_e0Real y)

theorem dyFun_e0 :
    dyFun e0 = fun y ↦ ((-(Real.pi / 2) * Real.sin (Real.pi / 2 * y) : ℝ) : ℂ) := by
  ext y; rw [dyFun_apply]; exact (hasDerivAt_e0 y).deriv

theorem dyyFun_e0 :
    dyyFun e0 = fun y ↦ -(((Real.pi / 2) ^ 2 : ℝ) : ℂ) * e0 y := by
  ext y
  rw [dyyFun_apply, ← dyFun_eq_deriv e0, dyFun_e0]
  have hd1 : HasDerivAt (fun z : ℝ ↦ -(Real.pi / 2) * Real.sin (Real.pi / 2 * z))
      (-((Real.pi / 2) ^ 2) * e0Real y) y := by
    have hs := ((hasDerivAt_id y).const_mul (Real.pi / 2)).sin.const_mul (-(Real.pi / 2))
    refine hs.congr_deriv ?_
    dsimp only [id, e0Real]; ring
  have hd2 := Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hd1
  change deriv (⇑Complex.ofRealCLM ∘ fun z : ℝ ↦ -(Real.pi / 2) * Real.sin (Real.pi / 2 * z)) y = _
  rw [hd2.deriv, Complex.ofRealCLM_apply, e0]
  push_cast; ring

theorem yNormSq_e0 : yNormSq .channel e0 = 1 := by
  rw [yNormSq_channel_eq_intervalIntegral]
  have hprim : ∀ y : ℝ, HasDerivAt
      (fun z : ℝ ↦ z / 2 + Real.sin (Real.pi * z) / (2 * Real.pi)) (‖e0 y‖ ^ 2) y := fun y ↦ by
    have h1 : HasDerivAt (fun z : ℝ ↦ z / 2) (1 / 2 : ℝ) y := by
      simpa using (hasDerivAt_id y).div_const (2 : ℝ)
    have h2 : HasDerivAt (fun z : ℝ ↦ Real.sin (Real.pi * z) / (2 * Real.pi))
        (Real.cos (Real.pi * y) / 2) y := by
      have hd := (((hasDerivAt_id y).const_mul Real.pi).sin).div_const (2 * Real.pi)
      refine hd.congr_deriv ?_
      dsimp only [id]
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      field_simp
    refine (h1.add h2).congr_deriv ?_
    rw [e0, Complex.norm_real, Real.norm_eq_abs, sq_abs, e0Real,
      show Real.pi * y = 2 * (Real.pi / 2 * y) by ring, Real.cos_two_mul]
    ring
  have hcont : Continuous (fun y : ℝ ↦ ‖e0 y‖ ^ 2) :=
    (continuous_e0.norm.pow 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun y _ ↦ hprim y)
    (hcont.intervalIntegrable (-1) 1)]
  have hs1 : Real.sin (Real.pi * 1) = 0 := by simp [Real.sin_pi]
  have hs2 : Real.sin (Real.pi * (-1 : ℝ)) = 0 := by
    rw [mul_neg_one, Real.sin_neg, Real.sin_pi, neg_zero]
  rw [hs1, hs2]; ring

theorem yInner_e0_self : yInner .channel e0 e0 = 1 := by
  rw [yInner_self_eq_yNormSq, yNormSq_e0, Complex.ofReal_one]

theorem yNorm_e0 : yNorm .channel e0 = 1 := by
  rw [yNorm_def, yNormSq_e0, Real.sqrt_one]

/-! ### 2. Exact Dirichlet Green's Operator `R` for `v'' - v = h` on `[-1, 1]` -/

/-- Exact Dirichlet resolvent `(d²/dy² - 1)⁻¹` on `[-1, 1]`, constructed via hyperbolic variation
of parameters `v(y) = -(sinh(y+1)/sinh 2) ∫_{-1}^1 sinh(1-s) h(s) ds + ∫_{-1}^y sinh(y-s) h(s) ds`.
Using `sinh(y-s) = sinh y cosh s - cosh y sinh s`, this decouples into two scalar primitives. -/
noncomputable def resolventR (h : ℝ → ℂ) (y : ℝ) : ℂ :=
  ((Real.sinh y : ℂ) * (∫ s in (-1)..y, (Real.cosh s : ℂ) * h s) -
      (Real.cosh y : ℂ) * (∫ s in (-1)..y, (Real.sinh s : ℂ) * h s)) -
    ((Real.sinh (y + 1) / Real.sinh 2 : ℝ) : ℂ) *
      (∫ s in (-1)..1, (Real.sinh (1 - s) : ℂ) * h s)

private lemma sinh_two_pos : 0 < Real.sinh 2 :=
  Real.sinh_pos_iff.mpr (by norm_num)

theorem resolventR_neg_one (h : ℝ → ℂ) : resolventR h (-1) = 0 := by
  simp [resolventR, Real.sinh_zero]

theorem resolventR_one (h : ℝ → ℂ) (hh : Continuous h) : resolventR h 1 = 0 := by
  unfold resolventR
  have hsh2 : Real.sinh 2 ≠ 0 := sinh_two_pos.ne'
  rw [show (1 : ℝ) + 1 = 2 by norm_num, div_self hsh2, Complex.ofReal_one, one_mul]
  have hint1 : IntervalIntegrable (fun s ↦ (Real.cosh s : ℂ) * h s) volume (-1) 1 :=
    (Complex.continuous_ofReal.comp Real.continuous_cosh |>.mul hh).intervalIntegrable _ _
  have hint2 : IntervalIntegrable (fun s ↦ (Real.sinh s : ℂ) * h s) volume (-1) 1 :=
    (Complex.continuous_ofReal.comp Real.continuous_sinh |>.mul hh).intervalIntegrable _ _
  have hcm1 := intervalIntegral.integral_const_mul (μ := volume) (Real.sinh 1 : ℂ)
    (fun s ↦ (Real.cosh s : ℂ) * h s) (a := -1) (b := 1)
  have hcm2 := intervalIntegral.integral_const_mul (μ := volume) (Real.cosh 1 : ℂ)
    (fun s ↦ (Real.sinh s : ℂ) * h s) (a := -1) (b := 1)
  rw [← hcm1, ← hcm2, ← intervalIntegral.integral_sub (hint1.const_mul _) (hint2.const_mul _)]
  have heq : (fun s : ℝ ↦ (Real.sinh 1 : ℂ) * ((Real.cosh s : ℂ) * h s) -
      (Real.cosh 1 : ℂ) * ((Real.sinh s : ℂ) * h s)) =
      fun s ↦ (Real.sinh (1 - s) : ℂ) * h s := by
    ext s
    rw [Real.sinh_sub]
    push_cast; ring
  rw [heq, sub_self]

theorem resolventR_bdry {h : ℝ → ℂ} (hh : Continuous h)
    {y : ℝ} (hy : y ∈ VerticalDomain.channel.boundarySet) : resolventR h y = 0 := by
  rw [VerticalDomain.boundarySet_channel] at hy
  rcases hy with rfl | rfl
  · exact resolventR_neg_one h
  · exact resolventR_one h hh

/-- First derivative of the Dirichlet resolvent `resolventR h`. -/
noncomputable def resolventRDeriv (h : ℝ → ℂ) (y : ℝ) : ℂ :=
  ((Real.cosh y : ℂ) * (∫ s in (-1)..y, (Real.cosh s : ℂ) * h s) -
      (Real.sinh y : ℂ) * (∫ s in (-1)..y, (Real.sinh s : ℂ) * h s)) -
    ((Real.cosh (y + 1) / Real.sinh 2 : ℝ) : ℂ) *
      (∫ s in (-1)..1, (Real.sinh (1 - s) : ℂ) * h s)

theorem hasDerivAt_resolventR {h : ℝ → ℂ} (hh : Continuous h) (y : ℝ) :
    HasDerivAt (resolventR h) (resolventRDeriv h y) y := by
  have hc1 : Continuous fun s : ℝ ↦ (Real.cosh s : ℂ) * h s :=
    (Complex.continuous_ofReal.comp Real.continuous_cosh).mul hh
  have hc2 : Continuous fun s : ℝ ↦ (Real.sinh s : ℂ) * h s :=
    (Complex.continuous_ofReal.comp Real.continuous_sinh).mul hh
  have hsh_deriv : ∀ z : ℝ, HasDerivAt (fun w : ℝ ↦ (Real.sinh w : ℂ)) (Real.cosh z : ℂ) z :=
    fun z ↦ Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z (Real.hasDerivAt_sinh z)
  have hch_deriv : ∀ z : ℝ, HasDerivAt (fun w : ℝ ↦ (Real.cosh w : ℂ)) (Real.sinh z : ℂ) z :=
    fun z ↦ Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z (Real.hasDerivAt_cosh z)
  have hfront_real : HasDerivAt (fun w : ℝ ↦ Real.sinh (w + 1) / Real.sinh 2)
      (Real.cosh (y + 1) / Real.sinh 2) y := by
    simpa using ((Real.hasDerivAt_sinh (y + 1)).comp y ((hasDerivAt_id y).add_const 1)).div_const
      (Real.sinh 2)
  have hfront : HasDerivAt
      (fun w : ℝ ↦ ((Real.sinh (w + 1) / Real.sinh 2 : ℝ) : ℂ) *
        (∫ s in (-1)..1, (Real.sinh (1 - s) : ℂ) * h s))
      (((Real.cosh (y + 1) / Real.sinh 2 : ℝ) : ℂ) *
        (∫ s in (-1)..1, (Real.sinh (1 - s) : ℂ) * h s)) y :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hfront_real).mul_const _
  have hI1 : HasDerivAt (fun w : ℝ ↦ ∫ s in (-1)..w, (Real.cosh s : ℂ) * h s)
      ((Real.cosh y : ℂ) * h y) y :=
    intervalIntegral.integral_hasDerivAt_right (hc1.intervalIntegrable (-1) y)
      (hc1.stronglyMeasurableAtFilter _ _) hc1.continuousAt
  have hI2 : HasDerivAt (fun w : ℝ ↦ ∫ s in (-1)..w, (Real.sinh s : ℂ) * h s)
      ((Real.sinh y : ℂ) * h y) y :=
    intervalIntegral.integral_hasDerivAt_right (hc2.intervalIntegrable (-1) y)
      (hc2.stronglyMeasurableAtFilter _ _) hc2.continuousAt
  have hcomb := (((hsh_deriv y).mul hI1).sub ((hch_deriv y).mul hI2)).sub hfront
  refine hcomb.congr_deriv ?_
  unfold resolventRDeriv
  ring

theorem dyFun_resolventR {h : ℝ → ℂ} (hh : Continuous h) :
    dyFun (resolventR h) = resolventRDeriv h := by
  ext y; rw [dyFun_apply]; exact (hasDerivAt_resolventR hh y).deriv

theorem hasDerivAt_resolventRDeriv {h : ℝ → ℂ} (hh : Continuous h) (y : ℝ) :
    HasDerivAt (resolventRDeriv h) (resolventR h y + h y) y := by
  have hc1 : Continuous fun s : ℝ ↦ (Real.cosh s : ℂ) * h s :=
    (Complex.continuous_ofReal.comp Real.continuous_cosh).mul hh
  have hc2 : Continuous fun s : ℝ ↦ (Real.sinh s : ℂ) * h s :=
    (Complex.continuous_ofReal.comp Real.continuous_sinh).mul hh
  have hsh_deriv : ∀ z : ℝ, HasDerivAt (fun w : ℝ ↦ (Real.sinh w : ℂ)) (Real.cosh z : ℂ) z :=
    fun z ↦ Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z (Real.hasDerivAt_sinh z)
  have hch_deriv : ∀ z : ℝ, HasDerivAt (fun w : ℝ ↦ (Real.cosh w : ℂ)) (Real.sinh z : ℂ) z :=
    fun z ↦ Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z (Real.hasDerivAt_cosh z)
  have hfront_real : HasDerivAt (fun w : ℝ ↦ Real.cosh (w + 1) / Real.sinh 2)
      (Real.sinh (y + 1) / Real.sinh 2) y := by
    simpa using ((Real.hasDerivAt_cosh (y + 1)).comp y ((hasDerivAt_id y).add_const 1)).div_const
      (Real.sinh 2)
  have hfront : HasDerivAt
      (fun w : ℝ ↦ ((Real.cosh (w + 1) / Real.sinh 2 : ℝ) : ℂ) *
        (∫ s in (-1)..1, (Real.sinh (1 - s) : ℂ) * h s))
      (((Real.sinh (y + 1) / Real.sinh 2 : ℝ) : ℂ) *
        (∫ s in (-1)..1, (Real.sinh (1 - s) : ℂ) * h s)) y :=
    (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt y hfront_real).mul_const _
  have hI1 : HasDerivAt (fun w : ℝ ↦ ∫ s in (-1)..w, (Real.cosh s : ℂ) * h s)
      ((Real.cosh y : ℂ) * h y) y :=
    intervalIntegral.integral_hasDerivAt_right (hc1.intervalIntegrable (-1) y)
      (hc1.stronglyMeasurableAtFilter _ _) hc1.continuousAt
  have hI2 : HasDerivAt (fun w : ℝ ↦ ∫ s in (-1)..w, (Real.sinh s : ℂ) * h s)
      ((Real.sinh y : ℂ) * h y) y :=
    intervalIntegral.integral_hasDerivAt_right (hc2.intervalIntegrable (-1) y)
      (hc2.stronglyMeasurableAtFilter _ _) hc2.continuousAt
  have hcomb := (((hch_deriv y).mul hI1).sub ((hsh_deriv y).mul hI2)).sub hfront
  refine hcomb.congr_deriv ?_
  have hsq : (Real.cosh y : ℂ) ^ 2 - (Real.sinh y : ℂ) ^ 2 = 1 := by
    exact_mod_cast Real.cosh_sq_sub_sinh_sq y
  unfold resolventR
  calc
    (Real.sinh y : ℂ) * (∫ s in (-1)..y, (Real.cosh s : ℂ) * h s) +
        (Real.cosh y : ℂ) * ((Real.cosh y : ℂ) * h y) -
        ((Real.cosh y : ℂ) * (∫ s in (-1)..y, (Real.sinh s : ℂ) * h s) +
          (Real.sinh y : ℂ) * ((Real.sinh y : ℂ) * h y)) -
        ((Real.sinh (y + 1) / Real.sinh 2 : ℝ) : ℂ) *
          (∫ s in (-1)..1, (Real.sinh (1 - s) : ℂ) * h s)
        = ((Real.sinh y : ℂ) * (∫ s in (-1)..y, (Real.cosh s : ℂ) * h s) -
              (Real.cosh y : ℂ) * (∫ s in (-1)..y, (Real.sinh s : ℂ) * h s)) -
            ((Real.sinh (y + 1) / Real.sinh 2 : ℝ) : ℂ) *
              (∫ s in (-1)..1, (Real.sinh (1 - s) : ℂ) * h s) +
            ((Real.cosh y : ℂ) ^ 2 - (Real.sinh y : ℂ) ^ 2) * h y := by ring
    _ = ((Real.sinh y : ℂ) * (∫ s in (-1)..y, (Real.cosh s : ℂ) * h s) -
            (Real.cosh y : ℂ) * (∫ s in (-1)..y, (Real.sinh s : ℂ) * h s)) -
          ((Real.sinh (y + 1) / Real.sinh 2 : ℝ) : ℂ) *
            (∫ s in (-1)..1, (Real.sinh (1 - s) : ℂ) * h s) + h y := by
          rw [hsq, one_mul]

theorem modeLap_one_resolventR {h : ℝ → ℂ} (hh : Continuous h) (y : ℝ) :
    modeLap 1 (resolventR h) y = h y := by
  rw [modeLap_apply, dyyFun_apply, ← dyFun_eq_deriv (resolventR h), dyFun_resolventR hh,
    (hasDerivAt_resolventRDeriv hh y).deriv]
  simp

theorem modeProfileRegular_resolventR {h : ℝ → ℂ} (hh : Continuous h) :
    ModeProfileRegular .channel (resolventR h) := by
  have hd : Differentiable ℝ (resolventR h) := fun y ↦ (hasDerivAt_resolventR hh y).differentiableAt
  have hdd : Differentiable ℝ (dyFun (resolventR h)) := by
    rw [dyFun_resolventR hh]
    exact fun y ↦ (hasDerivAt_resolventRDeriv hh y).differentiableAt
  have hcdd : Continuous (dyyFun (resolventR h)) := by
    have heq : dyyFun (resolventR h) = fun y ↦ resolventR h y + h y := by
      ext y
      rw [dyyFun_apply, ← dyFun_eq_deriv (resolventR h), dyFun_resolventR hh,
        (hasDerivAt_resolventRDeriv hh y).deriv]
    rw [heq]
    exact hd.continuous.add hh
  exact modeProfileRegular_channel_of_cont hd hdd hcdd (fun _ hy ↦ resolventR_bdry hh hy)

theorem resolventR_sub {h₁ h₂ : ℝ → ℂ} (hh₁ : Continuous h₁) (hh₂ : Continuous h₂)
    (y : ℝ) : resolventR (fun s ↦ h₁ s - h₂ s) y = resolventR h₁ y - resolventR h₂ y := by
  unfold resolventR
  have hc1 : ∀ a b : ℝ, IntervalIntegrable (fun s ↦ (Real.cosh s : ℂ) * h₁ s) volume a b :=
    fun a b ↦ ((Complex.continuous_ofReal.comp Real.continuous_cosh).mul hh₁).intervalIntegrable a b
  have hc2 : ∀ a b : ℝ, IntervalIntegrable (fun s ↦ (Real.cosh s : ℂ) * h₂ s) volume a b :=
    fun a b ↦ ((Complex.continuous_ofReal.comp Real.continuous_cosh).mul hh₂).intervalIntegrable a b
  have hs1 : ∀ a b : ℝ, IntervalIntegrable (fun s ↦ (Real.sinh s : ℂ) * h₁ s) volume a b :=
    fun a b ↦ ((Complex.continuous_ofReal.comp Real.continuous_sinh).mul hh₁).intervalIntegrable a b
  have hs2 : ∀ a b : ℝ, IntervalIntegrable (fun s ↦ (Real.sinh s : ℂ) * h₂ s) volume a b :=
    fun a b ↦ ((Complex.continuous_ofReal.comp Real.continuous_sinh).mul hh₂).intervalIntegrable a b
  have h1s1 : IntervalIntegrable (fun s ↦ (Real.sinh (1 - s) : ℂ) * h₁ s) volume (-1) 1 :=
    ((Complex.continuous_ofReal.comp
      (Real.continuous_sinh.comp (continuous_const.sub continuous_id))).mul
      hh₁).intervalIntegrable _ _
  have h1s2 : IntervalIntegrable (fun s ↦ (Real.sinh (1 - s) : ℂ) * h₂ s) volume (-1) 1 :=
    ((Complex.continuous_ofReal.comp
      (Real.continuous_sinh.comp (continuous_const.sub continuous_id))).mul
      hh₂).intervalIntegrable _ _
  simp_rw [mul_sub]
  rw [intervalIntegral.integral_sub (hc1 (-1) y) (hc2 (-1) y),
    intervalIntegral.integral_sub (hs1 (-1) y) (hs2 (-1) y),
    intervalIntegral.integral_sub h1s1 h1s2]
  ring

theorem resolventR_add {h₁ h₂ : ℝ → ℂ} (hh₁ : Continuous h₁) (hh₂ : Continuous h₂)
    (y : ℝ) : resolventR (fun s ↦ h₁ s + h₂ s) y = resolventR h₁ y + resolventR h₂ y := by
  unfold resolventR
  have hc1 : ∀ a b : ℝ, IntervalIntegrable (fun s ↦ (Real.cosh s : ℂ) * h₁ s) volume a b :=
    fun a b ↦ ((Complex.continuous_ofReal.comp Real.continuous_cosh).mul hh₁).intervalIntegrable a b
  have hc2 : ∀ a b : ℝ, IntervalIntegrable (fun s ↦ (Real.cosh s : ℂ) * h₂ s) volume a b :=
    fun a b ↦ ((Complex.continuous_ofReal.comp Real.continuous_cosh).mul hh₂).intervalIntegrable a b
  have hs1 : ∀ a b : ℝ, IntervalIntegrable (fun s ↦ (Real.sinh s : ℂ) * h₁ s) volume a b :=
    fun a b ↦ ((Complex.continuous_ofReal.comp Real.continuous_sinh).mul hh₁).intervalIntegrable a b
  have hs2 : ∀ a b : ℝ, IntervalIntegrable (fun s ↦ (Real.sinh s : ℂ) * h₂ s) volume a b :=
    fun a b ↦ ((Complex.continuous_ofReal.comp Real.continuous_sinh).mul hh₂).intervalIntegrable a b
  have h1s1 : IntervalIntegrable (fun s ↦ (Real.sinh (1 - s) : ℂ) * h₁ s) volume (-1) 1 :=
    ((Complex.continuous_ofReal.comp
      (Real.continuous_sinh.comp (continuous_const.sub continuous_id))).mul
      hh₁).intervalIntegrable _ _
  have h1s2 : IntervalIntegrable (fun s ↦ (Real.sinh (1 - s) : ℂ) * h₂ s) volume (-1) 1 :=
    ((Complex.continuous_ofReal.comp
      (Real.continuous_sinh.comp (continuous_const.sub continuous_id))).mul
      hh₂).intervalIntegrable _ _
  simp_rw [mul_add]
  rw [intervalIntegral.integral_add (hc1 (-1) y) (hc2 (-1) y),
    intervalIntegral.integral_add (hs1 (-1) y) (hs2 (-1) y),
    intervalIntegral.integral_add h1s1 h1s2]
  ring

theorem resolventR_congr_Icc {h₁ h₂ : ℝ → ℂ} (h : ∀ s ∈ Icc (-1 : ℝ) 1, h₁ s = h₂ s)
    {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    resolventR h₁ y = resolventR h₂ y := by
  unfold resolventR
  have hsub_uIcc : uIcc (-1 : ℝ) y ⊆ Icc (-1 : ℝ) 1 := by
    rw [uIcc_of_le hy.1]
    intro s hs
    exact ⟨hs.1, hs.2.trans hy.2⟩
  have hc1 : ∫ s in (-1)..y, (Real.cosh s : ℂ) * h₁ s =
      ∫ s in (-1)..y, (Real.cosh s : ℂ) * h₂ s :=
    intervalIntegral.integral_congr fun s hs ↦ by rw [h s (hsub_uIcc hs)]
  have hc2 : ∫ s in (-1)..y, (Real.sinh s : ℂ) * h₁ s =
      ∫ s in (-1)..y, (Real.sinh s : ℂ) * h₂ s :=
    intervalIntegral.integral_congr fun s hs ↦ by rw [h s (hsub_uIcc hs)]
  have hc3 : ∫ s in (-1)..1, (Real.sinh (1 - s) : ℂ) * h₁ s =
      ∫ s in (-1)..1, (Real.sinh (1 - s) : ℂ) * h₂ s :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le (by norm_num : (-1 : ℝ) ≤ 1)] at hs
      rw [h s hs]
  rw [hc1, hc2, hc3]

theorem resolventRDeriv_one_congr_Icc {h₁ h₂ : ℝ → ℂ}
    (h : ∀ s ∈ Icc (-1 : ℝ) 1, h₁ s = h₂ s) :
    resolventRDeriv h₁ 1 = resolventRDeriv h₂ 1 := by
  unfold resolventRDeriv
  have huIcc : uIcc (-1 : ℝ) 1 = Icc (-1 : ℝ) 1 := uIcc_of_le (by norm_num)
  have hc1 : ∫ s in (-1)..1, (Real.cosh s : ℂ) * h₁ s =
      ∫ s in (-1)..1, (Real.cosh s : ℂ) * h₂ s :=
    intervalIntegral.integral_congr fun s hs ↦ by rw [huIcc] at hs; rw [h s hs]
  have hc2 : ∫ s in (-1)..1, (Real.sinh s : ℂ) * h₁ s =
      ∫ s in (-1)..1, (Real.sinh s : ℂ) * h₂ s :=
    intervalIntegral.integral_congr fun s hs ↦ by rw [huIcc] at hs; rw [h s hs]
  have hc3 : ∫ s in (-1)..1, (Real.sinh (1 - s) : ℂ) * h₁ s =
      ∫ s in (-1)..1, (Real.sinh (1 - s) : ℂ) * h₂ s :=
    intervalIntegral.integral_congr fun s hs ↦ by rw [huIcc] at hs; rw [h s hs]
  rw [hc1, hc2, hc3]

theorem eq_zero_of_modeLap_one_eq_zero_of_bdry {d : ℝ → ℂ}
    (hd_diff : Differentiable ℝ d) (hdd_diff : Differentiable ℝ (dyFun d))
    (hlap : ∀ y : ℝ, dyyFun d y - d y = 0)
    (hbdry : ∀ y ∈ VerticalDomain.channel.boundarySet, d y = 0) :
    ∀ y : ℝ, d y = 0 := by
  have hcdd : Continuous (dyyFun d) := by
    have heq : dyyFun d = d := funext fun y ↦ sub_eq_zero.mp (hlap y)
    rw [heq]; exact hd_diff.continuous
  have hreg := modeProfileRegular_channel_of_cont hd_diff hdd_diff hcdd hbdry
  have hgreen := yInnerRe_modeLap_self (k := 1) hd_diff hdd_diff hreg.memLp_g hreg.memLp_dy
    hreg.memLp_dyy hbdry
  have hml : modeLap 1 d = 0 := by
    ext y; rw [modeLap_apply, Pi.zero_apply]; simpa using hlap y
  rw [hml] at hgreen
  change yInnerRe VerticalDomain.channel d (fun _ ↦ 0) = _ at hgreen
  rw [yInnerRe_zero_right, modeGradSq_def] at hgreen
  simp only [Int.cast_one, one_pow, one_mul] at hgreen
  have hy_d : yNormSq .channel d = 0 := by
    have h1 := yNormSq_nonneg .channel (dyFun d)
    have h2 := yNormSq_nonneg .channel d
    nlinarith
  have hd_icc : ∀ z ∈ Icc (-1 : ℝ) 1, d z = 0 := by
    by_contra hne
    push Not at hne
    obtain ⟨z₀, hz₀, hdz₀⟩ := hne
    have hcont_d : Continuous d := hd_diff.continuous
    have hpos : 0 < ‖d z₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hdz₀)
    have hopen : IsOpen {z : ℝ | 0 < ‖d z‖ ^ 2} :=
      isOpen_lt continuous_const (hcont_d.norm.pow 2)
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen z₀ hpos
    have hsub : ∃ a b : ℝ, a < b ∧ Icc a b ⊆ Icc (-1) 1 ∧ ∀ z ∈ Icc a b, 0 < ‖d z‖ ^ 2 := by
      rcases lt_or_ge z₀ 1 with hlt | hge
      · refine ⟨max z₀ (-1), min (z₀ + δ / 2) 1, ?_, ?_, ?_⟩
        · simp only [lt_min_iff, max_lt_iff]
          exact ⟨⟨by linarith, by linarith [hz₀.1]⟩, ⟨hlt, by norm_num⟩⟩
        · intro z hz; exact ⟨le_trans (le_max_right _ _) hz.1, le_trans hz.2 (min_le_right _ _)⟩
        · intro z hz
          apply hball
          rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
          constructor <;> linarith [hz.1, hz.2, le_max_left z₀ (-1), min_le_left (z₀ + δ / 2) 1]
      · refine ⟨max (1 - δ / 2) (-1), 1, ?_, ?_, ?_⟩
        · simp only [max_lt_iff]; exact ⟨by linarith, by norm_num⟩
        · intro z hz; exact ⟨le_trans (le_max_right _ _) hz.1, hz.2⟩
        · intro z hz
          apply hball
          have : z₀ = 1 := le_antisymm hz₀.2 hge
          subst this
          rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
          constructor <;> linarith [hz.1, hz.2, le_max_left (1 - δ / 2) (-1)]
    obtain ⟨a, b, hab, hsub_icc, hpos_icc⟩ := hsub
    have hsub1 : ∫ z in a..b, ‖d z‖ ^ 2 ≤ ∫ z in (-1)..1, ‖d z‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le hab.le, intervalIntegral.integral_of_le (by norm_num)]
      exact setIntegral_mono_set (hcont_d.norm.pow 2).integrableOn_Ioc
        (Eventually.of_forall fun _ ↦ sq_nonneg _)
        ((Ioc_subset_Ioc (hsub_icc (left_mem_Icc.mpr hab.le)).1
          (hsub_icc (right_mem_Icc.mpr hab.le)).2).eventuallySubset)
    have hpos_ab : 0 < ∫ z in a..b, ‖d z‖ ^ 2 :=
      intervalIntegral.integral_pos hab (hcont_d.norm.pow 2).continuousOn
        (fun _ _ ↦ sq_nonneg _) ⟨a, left_mem_Icc.mpr hab.le, hpos_icc a (left_mem_Icc.mpr hab.le)⟩
    rw [yNormSq_channel_eq_intervalIntegral] at hy_d
    linarith
  have hd0 : d 0 = 0 := hd_icc 0 (by norm_num)
  have hdd0 : dyFun d 0 = 0 := by
    have hev : d =ᶠ[𝓝 (0 : ℝ)] 0 := by
      filter_upwards
        [Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1)] with z hz
      exact hd_icc z (Ioo_subset_Icc_self hz)
    rw [dyFun_apply, hev.deriv_eq]
    simp
  let w₁ : ℝ → ℂ := fun z ↦ Complex.exp (-z : ℂ) * (dyFun d z + d z)
  have hw₁_deriv : ∀ z : ℝ, HasDerivAt w₁ 0 z := fun z ↦ by
    have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp (-x : ℂ)) (-Complex.exp (-z : ℂ)) z := by
      have hlin : HasDerivAt (fun x : ℝ ↦ (-x : ℂ)) (-1 : ℂ) z := by
        refine ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z
          (hasDerivAt_id z)).neg).congr_deriv ?_
        simp
      refine hlin.cexp.congr_deriv ?_
      ring
    have hsum : HasDerivAt (fun x : ℝ ↦ dyFun d x + d x) (dyyFun d z + dyFun d z) z := by
      have h1 : HasDerivAt (dyFun d) (dyyFun d z) z := by
        rw [dyyFun_apply, ← dyFun_eq_deriv d]; exact (hdd_diff z).hasDerivAt
      have h2 : HasDerivAt d (dyFun d z) z := by
        rw [dyFun_apply]; exact (hd_diff z).hasDerivAt
      exact h1.add h2
    refine (hexp.mul hsum).congr_deriv ?_
    have hdd := sub_eq_zero.mp (hlap z)
    rw [hdd]
    ring
  have hw₁_const : ∀ z : ℝ, w₁ z = w₁ 0 := fun z ↦
    is_const_of_deriv_eq_zero (fun x ↦ (hw₁_deriv x).differentiableAt)
      (fun x ↦ (hw₁_deriv x).deriv) z 0
  have hw₁_zero : ∀ z : ℝ, dyFun d z + d z = 0 := fun z ↦ by
    have h := hw₁_const z
    have hw0 : w₁ 0 = 0 := by dsimp [w₁]; rw [hd0, hdd0, add_zero, mul_zero]
    rw [hw0] at h
    exact (mul_eq_zero.mp h).resolve_left (Complex.exp_ne_zero _)
  let w₂ : ℝ → ℂ := fun z ↦ Complex.exp (z : ℂ) * d z
  have hw₂_deriv : ∀ z : ℝ, HasDerivAt w₂ 0 z := fun z ↦ by
    have hexp : HasDerivAt (fun x : ℝ ↦ Complex.exp (x : ℂ)) (Complex.exp (z : ℂ)) z := by
      simpa using (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt z (hasDerivAt_id z)).cexp
    have hd_at : HasDerivAt d (dyFun d z) z := by
      rw [dyFun_apply]; exact (hd_diff z).hasDerivAt
    refine (hexp.mul hd_at).congr_deriv ?_
    have hsum := hw₁_zero z
    calc
      Complex.exp (z : ℂ) * d z + Complex.exp (z : ℂ) * dyFun d z
          = Complex.exp (z : ℂ) * (dyFun d z + d z) := by ring
      _ = 0 := by rw [hsum, mul_zero]
  have hw₂_const : ∀ z : ℝ, w₂ z = w₂ 0 := fun z ↦
    is_const_of_deriv_eq_zero (fun x ↦ (hw₂_deriv x).differentiableAt)
      (fun x ↦ (hw₂_deriv x).deriv) z 0
  intro y
  have h := hw₂_const y
  have hw20 : w₂ 0 = 0 := by simp [w₂, hd0]
  rw [hw20] at h
  exact (mul_eq_zero.mp h).resolve_left (Complex.exp_ne_zero _)

theorem resolventR_e0 (y : ℝ) :
    resolventR e0 y = (-((1 + (Real.pi / 2) ^ 2)⁻¹ : ℝ) : ℂ) * e0 y := by
  let c : ℂ := (-((1 + (Real.pi / 2) ^ 2)⁻¹ : ℝ) : ℂ)
  let d : ℝ → ℂ := fun z ↦ resolventR e0 z - c * e0 z
  have hd_diff : Differentiable ℝ d := fun z ↦
    (hasDerivAt_resolventR continuous_e0 z).differentiableAt.sub
      ((hasDerivAt_e0 z).differentiableAt.const_mul c)
  have hdy_d : dyFun d = fun z ↦ dyFun (resolventR e0) z - c * dyFun e0 z := by
    ext z
    rw [dyFun_apply, dyFun_apply, dyFun_apply]
    have h1 := (hasDerivAt_resolventR continuous_e0 z).congr_deriv
      ((hasDerivAt_resolventR continuous_e0 z).deriv.symm)
    have h2 := ((hasDerivAt_e0 z).congr_deriv ((hasDerivAt_e0 z).deriv.symm)).const_mul c
    exact (h1.sub h2).deriv
  have hdy_diff : Differentiable ℝ (dyFun d) := by
    rw [hdy_d]
    intro z
    have h1 : DifferentiableAt ℝ (dyFun (resolventR e0)) z := by
      rw [dyFun_resolventR continuous_e0]
      exact (hasDerivAt_resolventRDeriv continuous_e0 z).differentiableAt
    have h2 : DifferentiableAt ℝ (fun w ↦ c * dyFun e0 w) z := by
      have he : Differentiable ℝ (dyFun e0) := by rw [dyFun_e0]; fun_prop
      exact (he z).const_mul c
    exact h1.sub h2
  have hdd_d : ∀ z : ℝ, dyyFun d z = dyyFun (resolventR e0) z - c * dyyFun e0 z := fun z ↦ by
    rw [dyyFun_apply, ← dyFun_eq_deriv d, hdy_d]
    have h1 : HasDerivAt (dyFun (resolventR e0)) (dyyFun (resolventR e0) z) z := by
      have hd_at : DifferentiableAt ℝ (dyFun (resolventR e0)) z := by
        rw [dyFun_resolventR continuous_e0]
        exact (hasDerivAt_resolventRDeriv continuous_e0 z).differentiableAt
      rw [dyyFun_apply, ← dyFun_eq_deriv (resolventR e0)]
      exact hd_at.hasDerivAt
    have h2 : HasDerivAt (dyFun e0) (dyyFun e0 z) z := by
      have he : Differentiable ℝ (dyFun e0) := by rw [dyFun_e0]; fun_prop
      rw [dyyFun_apply, ← dyFun_eq_deriv e0]
      exact (he z).hasDerivAt
    change deriv (dyFun (resolventR e0) - fun w ↦ c * dyFun e0 w) z = _
    exact (h1.sub (h2.const_mul c)).deriv
  have hlap : ∀ z : ℝ, dyyFun d z - d z = 0 := fun z ↦ by
    rw [hdd_d z]
    have h1 := modeLap_one_resolventR continuous_e0 z
    rw [modeLap_apply] at h1
    have h2 : dyyFun e0 z = -(((Real.pi / 2) ^ 2 : ℝ) : ℂ) * e0 z := congrFun dyyFun_e0 z
    have hpi : (1 + (Real.pi / 2) ^ 2 : ℝ) ≠ 0 := by positivity
    have hc_eq : c * (-(((Real.pi / 2) ^ 2 : ℝ) : ℂ) - 1) = 1 := by
      dsimp [c]
      have hr : (-(1 + (Real.pi / 2) ^ 2)⁻¹) * (-((Real.pi / 2) ^ 2) - 1) = (1 : ℝ) := by
        field_simp; ring
      exact_mod_cast hr
    have h1' : dyyFun (resolventR e0) z - resolventR e0 z = e0 z := by
      simpa using h1
    calc
      (dyyFun (resolventR e0) z - c * dyyFun e0 z) - (resolventR e0 z - c * e0 z)
          = (dyyFun (resolventR e0) z - resolventR e0 z) - c * (dyyFun e0 z - e0 z) := by ring
      _ = e0 z - c * ((-(((Real.pi / 2) ^ 2 : ℝ) : ℂ) - 1) * e0 z) := by
          rw [h1', h2]; ring
      _ = (1 - c * (-(((Real.pi / 2) ^ 2 : ℝ) : ℂ) - 1)) * e0 z := by ring
      _ = 0 := by rw [hc_eq, sub_self, zero_mul]
  have hbdry : ∀ z ∈ VerticalDomain.channel.boundarySet, d z = 0 := fun z hz ↦ by
    simp [d, resolventR_bdry continuous_e0 hz, e0_bdry z hz]
  exact sub_eq_zero.mp (eq_zero_of_modeLap_one_eq_zero_of_bdry hd_diff hdy_diff hlap hbdry y)

theorem resolventR_even {h : ℝ → ℂ} (hh : Continuous h) (heven : ∀ y : ℝ, h (-y) = h y) :
    ∀ y : ℝ, resolventR h (-y) = resolventR h y := by
  intro y
  let d : ℝ → ℂ := fun z ↦ resolventR h (-z) - resolventR h z
  have hd_diff : Differentiable ℝ d := fun z ↦ by
    have h1 := ((hasDerivAt_resolventR hh (-z)).scomp z (hasDerivAt_neg z)).differentiableAt
    have h2 := (hasDerivAt_resolventR hh z).differentiableAt
    exact h1.sub h2
  have hdy_d : dyFun d = fun z ↦ -dyFun (resolventR h) (-z) - dyFun (resolventR h) z := by
    ext z
    rw [dyFun_apply, dyFun_apply, dyFun_apply]
    have h1 : HasDerivAt (fun w : ℝ ↦ resolventR h (-w)) (-deriv (resolventR h) (-z)) z := by
      have hd := (hasDerivAt_resolventR hh (-z)).congr_deriv
        ((hasDerivAt_resolventR hh (-z)).deriv.symm)
      refine (hd.scomp z (hasDerivAt_neg z)).congr_deriv ?_
      simp
    have h2 := (hasDerivAt_resolventR hh z).congr_deriv
      ((hasDerivAt_resolventR hh z).deriv.symm)
    change deriv ((fun w : ℝ ↦ resolventR h (-w)) - resolventR h) z = _
    exact (h1.sub h2).deriv
  have hdy_diff : Differentiable ℝ (dyFun d) := by
    rw [hdy_d]
    intro z
    have h1 : DifferentiableAt ℝ (fun w ↦ -dyFun (resolventR h) (-w)) z := by
      rw [dyFun_resolventR hh]
      exact (((hasDerivAt_resolventRDeriv hh (-z)).scomp z
        (hasDerivAt_neg z)).neg).differentiableAt
    have h2 : DifferentiableAt ℝ (dyFun (resolventR h)) z := by
      rw [dyFun_resolventR hh]
      exact (hasDerivAt_resolventRDeriv hh z).differentiableAt
    exact h1.sub h2
  have hdd_d : ∀ z : ℝ,
      dyyFun d z = dyyFun (resolventR h) (-z) - dyyFun (resolventR h) z := fun z ↦ by
    rw [dyyFun_apply, ← dyFun_eq_deriv d, hdy_d]
    have hneg : HasDerivAt (fun w ↦ -dyFun (resolventR h) (-w))
        (dyyFun (resolventR h) (-z)) z := by
      rw [dyFun_resolventR hh, dyyFun_apply, ← dyFun_eq_deriv (resolventR h), dyFun_resolventR hh]
      have hd := (hasDerivAt_resolventRDeriv hh (-z)).congr_deriv
        ((hasDerivAt_resolventRDeriv hh (-z)).deriv.symm)
      refine ((hd.scomp z (hasDerivAt_neg z)).neg).congr_deriv ?_
      simp
    have hpos : HasDerivAt (dyFun (resolventR h)) (dyyFun (resolventR h) z) z := by
      rw [dyFun_resolventR hh, dyyFun_apply, ← dyFun_eq_deriv (resolventR h), dyFun_resolventR hh]
      exact (hasDerivAt_resolventRDeriv hh z).congr_deriv
        ((hasDerivAt_resolventRDeriv hh z).deriv.symm)
    change deriv ((fun w ↦ -dyFun (resolventR h) (-w)) - dyFun (resolventR h)) z = _
    exact (hneg.sub hpos).deriv
  have hlap : ∀ z : ℝ, dyyFun d z - d z = 0 := fun z ↦ by
    rw [hdd_d z]
    have h1 := modeLap_one_resolventR hh (-z)
    have h2 := modeLap_one_resolventR hh z
    rw [modeLap_apply] at h1 h2
    simp only [Int.cast_one, one_pow, Complex.ofReal_one, one_mul] at h1 h2
    calc
      (dyyFun (resolventR h) (-z) - dyyFun (resolventR h) z) -
          (resolventR h (-z) - resolventR h z)
          = (dyyFun (resolventR h) (-z) - resolventR h (-z)) -
              (dyyFun (resolventR h) z - resolventR h z) := by ring
      _ = h (-z) - h z := by rw [h1, h2]
      _ = 0 := by rw [heven z, sub_self]
  have hbdry : ∀ z ∈ VerticalDomain.channel.boundarySet, d z = 0 := fun z hz ↦ by
    rw [VerticalDomain.boundarySet_channel] at hz
    rcases hz with rfl | rfl <;> simp [d, resolventR_neg_one, resolventR_one h hh]
  exact sub_eq_zero.mp (eq_zero_of_modeLap_one_eq_zero_of_bdry hd_diff hdy_diff hlap hbdry y)

theorem yInner_resolventR_e0 {h : ℝ → ℂ} (hh : Continuous h)
    (horth : yInner .channel h e0 = 0) :
    yInner .channel (resolventR h) e0 = 0 := by
  let v := resolventR h
  have hreg_v := modeProfileRegular_resolventR hh
  have hreg_e0 : ModeProfileRegular .channel e0 := by
    refine modeProfileRegular_channel_of_cont (fun z ↦ (hasDerivAt_e0 z).differentiableAt) ?_ ?_
      e0_bdry
    · rw [dyFun_e0]; fun_prop
    · rw [dyyFun_e0]; exact continuous_const.mul continuous_e0
  have h1 : yInner .channel (dyyFun v) e0 = yInner .channel v (dyyFun e0) := by
    rw [← dyFun_dyFun v, ← dyFun_dyFun e0,
      yInner_dyFun_left hreg_v.diff_dy hreg_e0.diff_g hreg_v.memLp_dy hreg_e0.memLp_g
        (dyFun_dyFun v ▸ hreg_v.memLp_dyy) hreg_e0.memLp_dy
        (fun z hz ↦ Or.inr (hreg_e0.bdry_zero z hz)),
      yInner_dyFun_left hreg_v.diff_g hreg_e0.diff_dy hreg_v.memLp_g hreg_e0.memLp_dy
        hreg_v.memLp_dy (dyFun_dyFun e0 ▸ hreg_e0.memLp_dyy)
        (fun z hz ↦ Or.inl (hreg_v.bdry_zero z hz)),
      neg_neg]
  have heq_h : yInner .channel (fun z ↦ dyyFun v z - v z) e0 =
      yInner .channel v (fun z ↦ dyyFun e0 z - e0 z) := by
    rw [yInner_sub_left hreg_v.memLp_dyy hreg_v.memLp_g hreg_e0.memLp_g,
      yInner_sub_right hreg_v.memLp_g hreg_e0.memLp_dyy hreg_e0.memLp_g, h1]
  have hleft : (fun z ↦ dyyFun v z - v z) = h := funext fun z ↦ by
    simpa [v] using modeLap_one_resolventR hh z
  have hright : (fun z ↦ dyyFun e0 z - e0 z) =
      fun z ↦ (((-(1 + (Real.pi / 2) ^ 2) : ℝ) : ℂ) * e0 z) := funext fun z ↦ by
    rw [congrFun dyyFun_e0 z]; push_cast; ring
  rw [hleft, hright, horth, yInner_const_mul_right, Complex.conj_ofReal] at heq_h
  have hc : ((-(1 + (Real.pi / 2) ^ 2) : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by linarith [sq_nonneg (Real.pi / 2)] : -(1 + (Real.pi / 2) ^ 2) ≠ 0)
  exact (mul_eq_zero.mp heq_h.symm).resolve_left hc

/-! ### 3. Odd-Reflected Period-4 Spectral Poincaré Inequality and Resolvent Contraction -/

local instance instFactFourPosMode : Fact (0 < (4 : ℝ)) := ⟨by norm_num⟩

private noncomputable def ext4₀ (v : ℝ → ℂ) (z : ℝ) : ℂ :=
  if z < -1 then -v (-2 - z) else if z ≤ 1 then v z else -v (2 - z)

private noncomputable def ext4D₀ (v : ℝ → ℂ) (z : ℝ) : ℂ :=
  if z < -1 then dyFun v (-2 - z) else if z ≤ 1 then dyFun v z else dyFun v (2 - z)

private lemma ext4₀_Ioo_left {v : ℝ → ℂ} {x : ℝ} (hx : x ∈ Ioo (-2 : ℝ) (-1)) :
    ext4₀ v x = -v (-2 - x) := by
  simp [ext4₀, hx.2]

private lemma ext4₀_Ioo_mid {v : ℝ → ℂ} {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    ext4₀ v x = v x := by
  simp [ext4₀, not_lt.mpr hx.1.le, hx.2.le]

private lemma ext4₀_Ioo_right {v : ℝ → ℂ} {x : ℝ} (hx : x ∈ Ioo (1 : ℝ) 2) :
    ext4₀ v x = -v (2 - x) := by
  have h1 : ¬ x < -1 := by linarith [hx.1]
  have h2 : ¬ x ≤ 1 := not_le.mpr hx.1
  simp [ext4₀, h1, h2]

private lemma ext4D₀_Ioo_left {v : ℝ → ℂ} {x : ℝ} (hx : x ∈ Ioo (-2 : ℝ) (-1)) :
    ext4D₀ v x = dyFun v (-2 - x) := by
  simp [ext4D₀, hx.2]

private lemma ext4D₀_Ioo_mid {v : ℝ → ℂ} {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) :
    ext4D₀ v x = dyFun v x := by
  simp [ext4D₀, not_lt.mpr hx.1.le, hx.2.le]

private lemma ext4D₀_Ioo_right {v : ℝ → ℂ} {x : ℝ} (hx : x ∈ Ioo (1 : ℝ) 2) :
    ext4D₀ v x = dyFun v (2 - x) := by
  have h1 : ¬ x < -1 := by linarith [hx.1]
  have h2 : ¬ x ≤ 1 := not_le.mpr hx.1
  simp [ext4D₀, h1, h2]

private lemma ext4₀_neg {v : ℝ → ℂ} (heven : ∀ y : ℝ, v (-y) = v y) (z : ℝ) :
    ext4₀ v (-z) = ext4₀ v z := by
  dsimp only [ext4₀]
  rcases lt_trichotomy z (-1) with hlt | rfl | hgt
  · have h1 : ¬ -z < -1 := by linarith
    have h2 : ¬ -z ≤ 1 := by linarith
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left hlt,
      show 2 - -z = -(-2 - z) by ring, heven]
  · have h1 : ¬ -(-1 : ℝ) < -1 := by norm_num
    have h2 : -(-1 : ℝ) ≤ 1 := by norm_num
    have h3 : ¬ (-1 : ℝ) < -1 := by norm_num
    have h4 : (-1 : ℝ) ≤ 1 := by norm_num
    rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3, ite_eq_left h4, neg_neg, heven]
  · rcases lt_trichotomy z 1 with hlt1 | rfl | hgt1
    · have h1 : ¬ -z < -1 := by linarith
      have h2 : -z ≤ 1 := by linarith
      have h3 : ¬ z < -1 := by linarith
      have h4 : z ≤ 1 := by linarith
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3, ite_eq_left h4, heven]
    · have h1 : ¬ -(1 : ℝ) < -1 := by norm_num
      have h2 : -(1 : ℝ) ≤ 1 := by norm_num
      have h3 : ¬ (1 : ℝ) < -1 := by norm_num
      have h4 : (1 : ℝ) ≤ 1 := by norm_num
      rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3, ite_eq_left h4, heven]
    · have h1 : -z < -1 := by linarith
      have h2 : ¬ z < -1 := by linarith
      have h3 : ¬ z ≤ 1 := by linarith
      rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right h3,
        show -2 - -z = -(2 - z) by ring, heven]

private lemma ext4₀_add_two {v : ℝ → ℂ} (heven : ∀ y : ℝ, v (-y) = v y)
    (hbdry : ∀ y ∈ VerticalDomain.channel.boundarySet, v y = 0)
    {z : ℝ} (hz : z ∈ Ioo (-2 : ℝ) 0) :
    ext4₀ v (z + 2) = -ext4₀ v z := by
  have hm1 : v (-1) = 0 := hbdry (-1) (by simp)
  have hp1 : v 1 = 0 := hbdry 1 (by simp)
  dsimp only [ext4₀]
  rcases lt_trichotomy z (-1) with hlt | rfl | hgt
  · have h1 : ¬ z + 2 < -1 := by linarith [hz.1]
    have h2 : z + 2 ≤ 1 := by linarith
    rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left hlt,
      show -2 - z = -(z + 2) by ring, heven, neg_neg]
  · have h1 : ¬ (-1 + 2 : ℝ) < -1 := by norm_num
    have h2 : (-1 + 2 : ℝ) ≤ 1 := by norm_num
    have h3 : ¬ (-1 : ℝ) < -1 := by norm_num
    have h4 : (-1 : ℝ) ≤ 1 := by norm_num
    rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right h3, ite_eq_left h4,
      show (-1 + 2 : ℝ) = 1 by norm_num, hp1, hm1, neg_zero]
  · have h1 : ¬ z + 2 < -1 := by linarith
    have h2 : ¬ z + 2 ≤ 1 := by linarith
    have h3 : ¬ z < -1 := by linarith
    have h4 : z ≤ 1 := by linarith [hz.2]
    rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_left h4,
      show 2 - (z + 2) = -z by ring, heven]

private lemma memLp_piecewise_Ioc {f₁ f₂ f₃ : ℝ → ℂ}
    (hf₁ : Continuous f₁) (hf₂ : Continuous f₂) (hf₃ : Continuous f₃) :
    MemLp (fun z ↦ if z < -1 then f₁ z else if z ≤ 1 then f₂ z else f₃ z) 2
      (volume.restrict (Ioc (-2 : ℝ) 2)) := by
  have hm : Measurable (fun z ↦ if z < -1 then f₁ z else if z ≤ 1 then f₂ z else f₃ z) :=
    hf₁.measurable.ite measurableSet_Iio (hf₂.measurable.ite measurableSet_Iic hf₃.measurable)
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hf₁.continuousOn
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hf₂.continuousOn
  obtain ⟨C₃, hC₃⟩ := isCompact_Icc.exists_bound_of_continuousOn hf₃.continuousOn
  refine MemLp.of_bound hm.aestronglyMeasurable (max C₁ (max C₂ C₃)) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  have hz_icc : z ∈ Icc (-2 : ℝ) 2 := Ioc_subset_Icc_self hz
  split_ifs
  · exact (hC₁ z hz_icc).trans (le_max_left _ _)
  · exact (hC₂ z hz_icc).trans ((le_max_left _ _).trans (le_max_right _ _))
  · exact (hC₃ z hz_icc).trans ((le_max_right _ _).trans (le_max_right _ _))

private lemma memLp_ext4₀ {v : ℝ → ℂ} (hv : Continuous v) :
    MemLp (ext4₀ v) 2 (volume.restrict (Ioc (-2 : ℝ) 2)) :=
  memLp_piecewise_Ioc (hv.comp (continuous_const.sub continuous_id)).neg hv
    (hv.comp (continuous_const.sub continuous_id)).neg

private lemma memLp_ext4D₀ {v : ℝ → ℂ} (hdv : Continuous (dyFun v)) :
    MemLp (ext4D₀ v) 2 (volume.restrict (Ioc (-2 : ℝ) 2)) :=
  memLp_piecewise_Ioc (hdv.comp (continuous_const.sub continuous_id)) hdv
    (hdv.comp (continuous_const.sub continuous_id))

private lemma intervalIntegrable_of_memLp_Ioc {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc (-2 : ℝ) 2))) :
    IntervalIntegrable f volume (-2) 2 := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioc (-2 : ℝ) 2)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mpr
    (hf.integrable (by norm_num))

private lemma intervalIntegrable_norm_sq_of_memLp_Ioc {f : ℝ → ℂ}
    (hf : MemLp f 2 (volume.restrict (Ioc (-2 : ℝ) 2))) :
    IntervalIntegrable (fun x ↦ ‖f x‖ ^ 2) volume (-2) 2 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
  have hmul : (fun x ↦ ‖f x‖ ^ 2) = fun x ↦ ‖f x‖ * ‖f x‖ := funext fun x ↦ sq (‖f x‖)
  rw [hmul]
  exact hf.norm.integrable_mul hf.norm

private lemma intervalIntegrable_fourier_mul_of_memLp_Ioc {f : ℝ → ℂ} (n : ℤ)
    (hf : MemLp f 2 (volume.restrict (Ioc (-2 : ℝ) 2))) :
    IntervalIntegrable (fun x : ℝ ↦ fourier (-n) (x : AddCircle (4 : ℝ)) * f x) volume (-2) 2 := by
  have hfin : IsFiniteMeasure (volume.restrict (Ioc (-2 : ℝ) 2)) :=
    isFiniteMeasure_restrict.mpr (by simp)
  have hf_int : IntegrableOn f (Ioc (-2 : ℝ) 2) volume := hf.integrable (by norm_num)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)]
  refine hf_int.bdd_mul (c := 1) ?_ (ae_of_all _ fun x ↦ ?_)
  · exact ((map_continuous (fourier (-n))).comp (AddCircle.continuous_mk' _)).aestronglyMeasurable
  · rw [fourier_apply, Circle.norm_coe]

private lemma integral_split_m2_2 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : IntervalIntegrable f volume (-2) 2) :
    ∫ x in (-2 : ℝ)..2, f x =
      (∫ x in (-2 : ℝ)..(-1), f x) + (∫ x in (-1 : ℝ)..1, f x) + ∫ x in (1 : ℝ)..2, f x := by
  have h12 : IntervalIntegrable f volume (-2) (-1) :=
    hf.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num))
  have h23 : IntervalIntegrable f volume (-1) 1 :=
    hf.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num))
  have h13 : IntervalIntegrable f volume (-2) 1 :=
    hf.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num))
  have h34 : IntervalIntegrable f volume 1 2 :=
    hf.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num))
  rw [← intervalIntegral.integral_add_adjacent_intervals h13 h34,
    ← intervalIntegral.integral_add_adjacent_intervals h12 h23]

private lemma integral_norm_sq_reflected {f g : ℝ → ℂ}
    (hf : IntervalIntegrable (fun x ↦ ‖f x‖ ^ 2) volume (-2) 2)
    (hg : Continuous g)
    (hL : ∀ x ∈ Ioo (-2 : ℝ) (-1), ‖f x‖ = ‖g (-2 - x)‖)
    (hM : ∀ x ∈ Ioo (-1 : ℝ) 1, ‖f x‖ = ‖g x‖)
    (hR : ∀ x ∈ Ioo (1 : ℝ) 2, ‖f x‖ = ‖g (2 - x)‖) :
    ∫ x in (-2 : ℝ)..2, ‖f x‖ ^ 2 = 2 * yNormSq .channel g := by
  rw [integral_split_m2_2 hf]
  have hIL : ∫ x in (-2 : ℝ)..(-1), ‖f x‖ ^ 2 = ∫ s in (-1 : ℝ)..0, ‖g s‖ ^ 2 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (-2 : ℝ) ≤ -1)
      (fun x hx ↦ by rw [hL x hx])]
    rw [intervalIntegral.integral_comp_sub_left (fun s ↦ ‖g s‖ ^ 2) (-2 : ℝ) (a := -2) (b := -1),
      show (-2 : ℝ) - (-1) = -1 by norm_num, show (-2 : ℝ) - (-2) = 0 by norm_num]
  have hIM : ∫ x in (-1 : ℝ)..1, ‖f x‖ ^ 2 = yNormSq .channel g := by
    rw [yNormSq_channel_eq_intervalIntegral]
    exact intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1)
      fun x hx ↦ by rw [hM x hx]
  have hIR : ∫ x in (1 : ℝ)..2, ‖f x‖ ^ 2 = ∫ s in (0 : ℝ)..1, ‖g s‖ ^ 2 := by
    rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (1 : ℝ) ≤ 2)
      (fun x hx ↦ by rw [hR x hx])]
    rw [intervalIntegral.integral_comp_sub_left (fun s ↦ ‖g s‖ ^ 2) (2 : ℝ) (a := 1) (b := 2),
      show (2 : ℝ) - 2 = 0 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num]
  have hg1 : IntervalIntegrable (fun s ↦ ‖g s‖ ^ 2) volume (-1) 0 :=
    (hg.norm.pow 2).intervalIntegrable _ _
  have hg2 : IntervalIntegrable (fun s ↦ ‖g s‖ ^ 2) volume 0 1 :=
    (hg.norm.pow 2).intervalIntegrable _ _
  have hsum : (∫ s in (-1 : ℝ)..0, ‖g s‖ ^ 2) + ∫ s in (0 : ℝ)..1, ‖g s‖ ^ 2 =
      yNormSq .channel g := by
    rw [intervalIntegral.integral_add_adjacent_intervals hg1 hg2,
      yNormSq_channel_eq_intervalIntegral]
  rw [hIL, hIM, hIR]
  linarith

private lemma integral_norm_sq_ext4₀ {v : ℝ → ℂ} (hv : Continuous v) :
    ∫ x in (-2 : ℝ)..2, ‖ext4₀ v x‖ ^ 2 = 2 * yNormSq .channel v :=
  integral_norm_sq_reflected (intervalIntegrable_norm_sq_of_memLp_Ioc (memLp_ext4₀ hv)) hv
    (fun _ hx ↦ by rw [ext4₀_Ioo_left hx, norm_neg])
    (fun _ hx ↦ by rw [ext4₀_Ioo_mid hx])
    (fun _ hx ↦ by rw [ext4₀_Ioo_right hx, norm_neg])

private lemma integral_norm_sq_ext4D₀ {v : ℝ → ℂ} (hdv : Continuous (dyFun v)) :
    ∫ x in (-2 : ℝ)..2, ‖ext4D₀ v x‖ ^ 2 = 2 * yNormSq .channel (dyFun v) :=
  integral_norm_sq_reflected (intervalIntegrable_norm_sq_of_memLp_Ioc (memLp_ext4D₀ hdv)) hdv
    (fun _ hx ↦ by rw [ext4D₀_Ioo_left hx])
    (fun _ hx ↦ by rw [ext4D₀_Ioo_mid hx])
    (fun _ hx ↦ by rw [ext4D₀_Ioo_right hx])

private lemma fourierCoeffOn_ext4₀_even {v : ℝ → ℂ} (hv : Continuous v)
    (heven : ∀ y : ℝ, v (-y) = v y)
    (hbdry : ∀ y ∈ VerticalDomain.channel.boundarySet, v y = 0)
    (hab : (-2 : ℝ) < 2) (m : ℤ) :
    fourierCoeffOn hab (ext4₀ v) (2 * m) = 0 := by
  rw [fourierCoeffOn_eq_integral, show (2 : ℝ) - (-2 : ℝ) = 4 by norm_num]
  let F : ℝ → ℂ := fun x ↦ fourier (-(2 * m)) (x : AddCircle (4 : ℝ)) * ext4₀ v x
  have hF_int : IntervalIntegrable F volume (-2) 2 :=
    intervalIntegrable_fourier_mul_of_memLp_Ioc (2 * m) (memLp_ext4₀ hv)
  have h1 : IntervalIntegrable F volume (-2) 0 :=
    hF_int.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num))
  have h2 : IntervalIntegrable F volume 0 2 :=
    hF_int.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num))
  have hshift : ∫ x in (0 : ℝ)..2, F x = ∫ x in (-2 : ℝ)..0, F (x + 2) := by
    rw [intervalIntegral.integral_comp_add_right F (2 : ℝ) (a := -2) (b := 0),
      show (-2 : ℝ) + 2 = 0 by norm_num, show (0 : ℝ) + 2 = 2 by norm_num]
  have hanti : ∫ x in (-2 : ℝ)..0, F (x + 2) = ∫ x in (-2 : ℝ)..0, (-F x) := by
    refine intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (-2 : ℝ) ≤ 0) fun x hx ↦ ?_
    have hf : fourier (-(2 * m)) ((x + 2 : ℝ) : AddCircle (4 : ℝ)) =
        fourier (-(2 * m)) (x : AddCircle (4 : ℝ)) := by
      rw [fourier_coe_apply, fourier_coe_apply]
      have harg : 2 * ↑Real.pi * Complex.I * ↑(-(2 * m)) * ↑(x + 2) / ↑(4 : ℝ) =
          2 * ↑Real.pi * Complex.I * ↑(-(2 * m)) * ↑x / ↑(4 : ℝ) +
            ↑(-m) * (2 * ↑Real.pi * Complex.I) := by
        push_cast; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    simp only [F, hf, ext4₀_add_two heven hbdry hx, mul_neg]
  have hsum : ∫ x in (-2 : ℝ)..2, F x = 0 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals h1 h2, hshift, hanti,
      intervalIntegral.integral_neg, add_neg_cancel]
  change (1 / 4 : ℝ) • ∫ x in (-2 : ℝ)..2, F x = 0
  rw [hsum, smul_zero]

private lemma fourierCoeffOn_ext4₀_pm_one {v : ℝ → ℂ} (hv : Continuous v)
    (heven : ∀ y : ℝ, v (-y) = v y)
    (horth : yInner .channel v e0 = 0) (hab : (-2 : ℝ) < 2) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    fourierCoeffOn hab (ext4₀ v) s = 0 := by
  rw [fourierCoeffOn_eq_integral, show (2 : ℝ) - (-2 : ℝ) = 4 by norm_num]
  have hmem := memLp_ext4₀ hv
  have h1 : IntervalIntegrable (ext4₀ v) volume (-2) 2 := intervalIntegrable_of_memLp_Ioc hmem
  have hsin_int : IntervalIntegrable
      (fun x : ℝ ↦ (Real.sin (Real.pi / 2 * x) : ℂ) * ext4₀ v x) volume (-2) 2 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at h1 ⊢
    refine h1.bdd_mul (c := 1)
      (Complex.continuous_ofReal.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_sin_le_one _
  have hcos_int : IntervalIntegrable
      (fun x : ℝ ↦ (Real.cos (Real.pi / 2 * x) : ℂ) * ext4₀ v x) volume (-2) 2 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)] at h1 ⊢
    refine h1.bdd_mul (c := 1)
      (Complex.continuous_ofReal.comp (by fun_prop)).aestronglyMeasurable
      (ae_of_all _ fun x ↦ ?_)
    rw [Complex.norm_real, Real.norm_eq_abs]; exact Real.abs_cos_le_one _
  have hsin_zero :
      ∫ x in (-2 : ℝ)..2, (Real.sin (Real.pi / 2 * x) : ℂ) * ext4₀ v x = 0 := by
    let S : ℝ → ℂ := fun x ↦ (Real.sin (Real.pi / 2 * x) : ℂ) * ext4₀ v x
    have hS1 : IntervalIntegrable S volume (-2) 0 :=
      hsin_int.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num))
    have hS2 : IntervalIntegrable S volume 0 2 :=
      hsin_int.mono_set (Set.uIcc_subset_uIcc (by norm_num) (by norm_num))
    have hcomp : ∫ x in (0 : ℝ)..2, S x = ∫ x in (-2 : ℝ)..0, S (-x) := by
      rw [intervalIntegral.integral_comp_neg S (a := -2) (b := 0), neg_zero, neg_neg]
    have hodd : ∀ x : ℝ, S (-x) = -S x := fun x ↦ by
      simp only [S, mul_neg, Real.sin_neg, Complex.ofReal_neg, ext4₀_neg heven, neg_mul]
    rw [← intervalIntegral.integral_add_adjacent_intervals hS1 hS2, hcomp]
    simp_rw [hodd, intervalIntegral.integral_neg, add_neg_cancel]
  have hcos_zero :
      ∫ x in (-2 : ℝ)..2, (Real.cos (Real.pi / 2 * x) : ℂ) * ext4₀ v x = 0 := by
    rw [integral_split_m2_2 hcos_int]
    have hL : ∫ x in (-2 : ℝ)..(-1), (Real.cos (Real.pi / 2 * x) : ℂ) * ext4₀ v x =
        ∫ y in (-1 : ℝ)..0, v y * starRingEnd ℂ (e0 y) := by
      rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (-2 : ℝ) ≤ -1)
        (fun x hx ↦ by rw [ext4₀_Ioo_left hx])]
      have hsub : ∫ x in (-2 : ℝ)..(-1), (Real.cos (Real.pi / 2 * x) : ℂ) * (-v (-2 - x)) =
          ∫ y in (-1 : ℝ)..0, (Real.cos (Real.pi / 2 * (-2 - y)) : ℂ) * (-v y) := by
        have hc := intervalIntegral.integral_comp_sub_left
          (fun y : ℝ ↦ (Real.cos (Real.pi / 2 * (-2 - y)) : ℂ) * (-v y)) (-2 : ℝ)
          (a := -2) (b := -1)
        rw [show (-2 : ℝ) - (-1) = -1 by norm_num, show (-2 : ℝ) - (-2) = 0 by norm_num] at hc
        rw [← hc]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        rw [show (-2 : ℝ) - (-2 - x) = x by ring]
      rw [hsub]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      have hcos : Real.cos (Real.pi / 2 * (-2 - y)) = -Real.cos (Real.pi / 2 * y) := by
        rw [show Real.pi / 2 * (-2 - y) = -(Real.pi / 2 * y + Real.pi) by ring,
          Real.cos_neg, Real.cos_add_pi]
      rw [hcos, Complex.ofReal_neg, e0, Complex.conj_ofReal, e0Real]; ring
    have hM : ∫ x in (-1 : ℝ)..1, (Real.cos (Real.pi / 2 * x) : ℂ) * ext4₀ v x =
        yInner .channel v e0 := by
      rw [yInner_channel_eq_intervalIntegral]
      refine intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1) fun x hx ↦ ?_
      rw [ext4₀_Ioo_mid hx, e0, Complex.conj_ofReal, e0Real, mul_comm]
    have hR : ∫ x in (1 : ℝ)..2, (Real.cos (Real.pi / 2 * x) : ℂ) * ext4₀ v x =
        ∫ y in (0 : ℝ)..1, v y * starRingEnd ℂ (e0 y) := by
      rw [intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (1 : ℝ) ≤ 2)
        (fun x hx ↦ by rw [ext4₀_Ioo_right hx])]
      have hsub : ∫ x in (1 : ℝ)..2, (Real.cos (Real.pi / 2 * x) : ℂ) * (-v (2 - x)) =
          ∫ y in (0 : ℝ)..1, (Real.cos (Real.pi / 2 * (2 - y)) : ℂ) * (-v y) := by
        have hc := intervalIntegral.integral_comp_sub_left
          (fun y : ℝ ↦ (Real.cos (Real.pi / 2 * (2 - y)) : ℂ) * (-v y)) (2 : ℝ)
          (a := 1) (b := 2)
        rw [show (2 : ℝ) - 2 = 0 by norm_num, show (2 : ℝ) - 1 = 1 by norm_num] at hc
        rw [← hc]
        refine intervalIntegral.integral_congr fun x _ ↦ ?_
        rw [show (2 : ℝ) - (2 - x) = x by ring]
      rw [hsub]
      refine intervalIntegral.integral_congr fun y _ ↦ ?_
      have hcos : Real.cos (Real.pi / 2 * (2 - y)) = -Real.cos (Real.pi / 2 * y) := by
        rw [show Real.pi / 2 * (2 - y) = Real.pi - Real.pi / 2 * y by ring, Real.cos_pi_sub]
      rw [hcos, Complex.ofReal_neg, e0, Complex.conj_ofReal, e0Real]; ring
    have hv_m1_0 : IntervalIntegrable (fun y ↦ v y * starRingEnd ℂ (e0 y)) volume (-1) 0 :=
      (hv.mul continuous_e0.star).intervalIntegrable _ _
    have hv_0_1 : IntervalIntegrable (fun y ↦ v y * starRingEnd ℂ (e0 y)) volume 0 1 :=
      (hv.mul continuous_e0.star).intervalIntegrable _ _
    rw [hL, hM, hR, add_right_comm, intervalIntegral.integral_add_adjacent_intervals hv_m1_0 hv_0_1,
      ← yInner_channel_eq_intervalIntegral, horth]
    ring
  have heuler : ∀ x : ℝ, (fourier (-s) (x : AddCircle (4 : ℝ)) : ℂ) * ext4₀ v x =
      (Real.cos (Real.pi / 2 * x) : ℂ) * ext4₀ v x +
        (-(s : ℂ) * Complex.I) * ((Real.sin (Real.pi / 2 * x) : ℂ) * ext4₀ v x) := fun x ↦ by
    rw [fourier_coe_apply]
    have harg : 2 * ↑Real.pi * Complex.I * ↑(-s) * ↑x / ↑(4 : ℝ) =
        (((-(s : ℝ) * (Real.pi / 2 * x) : ℝ) : ℂ) * Complex.I) := by
      push_cast; ring
    rw [harg, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    rcases hs with rfl | rfl
    · simp only [Int.cast_one, neg_one_mul, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
      ring
    · simp only [Int.cast_neg, Int.cast_one, neg_neg, one_mul]
      ring
  have hint_sin : IntervalIntegrable
      (fun x : ℝ ↦ (-(s : ℂ) * Complex.I) * ((Real.sin (Real.pi / 2 * x) : ℂ) * ext4₀ v x))
      volume (-2) 2 := hsin_int.const_mul _
  have heq : (fun x : ℝ ↦ fourier (-s) (x : AddCircle (4 : ℝ)) • ext4₀ v x) =
      fun x ↦ (Real.cos (Real.pi / 2 * x) : ℂ) * ext4₀ v x +
        (-(s : ℂ) * Complex.I) * ((Real.sin (Real.pi / 2 * x) : ℂ) * ext4₀ v x) :=
    funext fun x ↦ by rw [smul_eq_mul]; exact heuler x
  rw [heq, intervalIntegral.integral_add hcos_int hint_sin, intervalIntegral.integral_const_mul,
    hcos_zero, hsin_zero, mul_zero, add_zero, smul_zero]

private lemma fourierCoeffOn_ext4₀_eq {v : ℝ → ℂ} (hv_diff : Differentiable ℝ v)
    (hdy_cont : Continuous (dyFun v)) (hbdry : ∀ y ∈ VerticalDomain.channel.boundarySet, v y = 0)
    (hab : (-2 : ℝ) < 2) {n : ℤ} (hn : n ≠ 0) :
    fourierCoeffOn hab (ext4₀ v) n =
      (2 / (Complex.I * Real.pi * (n : ℂ))) * fourierCoeffOn hab (ext4D₀ v) n := by
  have hm1 : v (-1) = 0 := hbdry (-1) (by simp)
  have hp1 : v 1 = 0 := hbdry 1 (by simp)
  let cE : ℂ := ((4 : ℝ) : ℂ) / (-2 * Real.pi * Complex.I * n)
  let E : ℝ → ℂ := fun x ↦ cE * fourier (-n) (x : AddCircle (4 : ℝ))
  have hE : ∀ x : ℝ, HasDerivAt E (fourier (-n) (x : AddCircle (4 : ℝ))) x := fun x ↦ by
    simpa [cE, E] using has_antideriv_at_fourier_neg (T := (4 : ℝ)) inferInstance hn x
  have hE_int : ∀ a b : ℝ, IntervalIntegrable (fun x ↦ fourier (-n) (x : AddCircle (4 : ℝ)))
      volume a b := fun a b ↦
    ((map_continuous (fourier (-n))).comp (AddCircle.continuous_mk' _)).intervalIntegrable a b
  have h1 : ∫ x in (-2 : ℝ)..(-1), fourier (-n) (x : AddCircle (4 : ℝ)) * ext4₀ v x =
      v 0 * E (-2) - ∫ x in (-2 : ℝ)..(-1), E x * ext4D₀ v x := by
    let u : ℝ → ℂ := fun x ↦ -v (-2 - x)
    let u' : ℝ → ℂ := fun x ↦ dyFun v (-2 - x)
    have hu : ∀ x : ℝ, HasDerivAt u (u' x) x := fun x ↦ by
      have hsub : HasDerivAt (fun w : ℝ ↦ (-2 : ℝ) - w) (-1 : ℝ) x :=
        (hasDerivAt_id x).const_sub (-2 : ℝ)
      refine (((hv_diff (-2 - x)).hasDerivAt.scomp x hsub).neg).congr_deriv ?_
      simp [u', dyFun_apply]
    have hu' : IntervalIntegrable u' volume (-2) (-1) :=
      (hdy_cont.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (fun x _ ↦ (hu x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hE x).continuousAt.continuousWithinAt)
      (fun x _ ↦ hu x) (fun x _ ↦ hE x) hu' (hE_int (-2) (-1))
    have hcongr : ∫ x in (-2 : ℝ)..(-1), fourier (-n) (x : AddCircle (4 : ℝ)) * ext4₀ v x =
        ∫ x in (-2 : ℝ)..(-1), u x * fourier (-n) (x : AddCircle (4 : ℝ)) :=
      intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (-2 : ℝ) ≤ -1) fun x hx ↦ by
        rw [ext4₀_Ioo_left hx, mul_comm]
    have hcongrD : ∫ x in (-2 : ℝ)..(-1), u' x * E x =
        ∫ x in (-2 : ℝ)..(-1), E x * ext4D₀ v x :=
      intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (-2 : ℝ) ≤ -1) fun x hx ↦ by
        rw [ext4D₀_Ioo_left hx, mul_comm]
    have hu_m1 : u (-1) = 0 := by simp [u, show (-2 : ℝ) - (-1) = -1 by norm_num, hm1]
    have hu_m2 : u (-2) = -v 0 := by simp [u]
    rw [hcongr, hibp, hu_m1, hu_m2, hcongrD]
    ring
  have h2 : ∫ x in (-1 : ℝ)..1, fourier (-n) (x : AddCircle (4 : ℝ)) * ext4₀ v x =
      -∫ x in (-1 : ℝ)..1, E x * ext4D₀ v x := by
    have hu' : IntervalIntegrable (dyFun v) volume (-1) 1 := hdy_cont.intervalIntegrable _ _
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (fun x _ ↦ (hv_diff x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hE x).continuousAt.continuousWithinAt)
      (fun x _ ↦ by rw [dyFun_apply]; exact (hv_diff x).hasDerivAt)
      (fun x _ ↦ hE x) hu' (hE_int (-1) 1)
    have hcongr : ∫ x in (-1 : ℝ)..1, fourier (-n) (x : AddCircle (4 : ℝ)) * ext4₀ v x =
        ∫ x in (-1 : ℝ)..1, v x * fourier (-n) (x : AddCircle (4 : ℝ)) :=
      intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1) fun x hx ↦ by
        rw [ext4₀_Ioo_mid hx, mul_comm]
    have hcongrD : ∫ x in (-1 : ℝ)..1, dyFun v x * E x =
        ∫ x in (-1 : ℝ)..1, E x * ext4D₀ v x :=
      intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (-1 : ℝ) ≤ 1) fun x hx ↦ by
        rw [ext4D₀_Ioo_mid hx, mul_comm]
    rw [hcongr, hibp, hp1, hm1, hcongrD]
    ring
  have h3 : ∫ x in (1 : ℝ)..2, fourier (-n) (x : AddCircle (4 : ℝ)) * ext4₀ v x =
      -v 0 * E 2 - ∫ x in (1 : ℝ)..2, E x * ext4D₀ v x := by
    let u : ℝ → ℂ := fun x ↦ -v (2 - x)
    let u' : ℝ → ℂ := fun x ↦ dyFun v (2 - x)
    have hu : ∀ x : ℝ, HasDerivAt u (u' x) x := fun x ↦ by
      have hsub : HasDerivAt (fun w : ℝ ↦ (2 : ℝ) - w) (-1 : ℝ) x :=
        (hasDerivAt_id x).const_sub (2 : ℝ)
      refine (((hv_diff (2 - x)).hasDerivAt.scomp x hsub).neg).congr_deriv ?_
      simp [u', dyFun_apply]
    have hu' : IntervalIntegrable u' volume 1 2 :=
      (hdy_cont.comp (continuous_const.sub continuous_id)).intervalIntegrable _ _
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (fun x _ ↦ (hu x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hE x).continuousAt.continuousWithinAt)
      (fun x _ ↦ hu x) (fun x _ ↦ hE x) hu' (hE_int 1 2)
    have hcongr : ∫ x in (1 : ℝ)..2, fourier (-n) (x : AddCircle (4 : ℝ)) * ext4₀ v x =
        ∫ x in (1 : ℝ)..2, u x * fourier (-n) (x : AddCircle (4 : ℝ)) :=
      intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (1 : ℝ) ≤ 2) fun x hx ↦ by
        rw [ext4₀_Ioo_right hx, mul_comm]
    have hcongrD : ∫ x in (1 : ℝ)..2, u' x * E x =
        ∫ x in (1 : ℝ)..2, E x * ext4D₀ v x :=
      intervalIntegral.integral_congr_Ioo_of_le (by norm_num : (1 : ℝ) ≤ 2) fun x hx ↦ by
        rw [ext4D₀_Ioo_right hx, mul_comm]
    have hu_1 : u 1 = 0 := by simp [u, show (2 : ℝ) - 1 = 1 by norm_num, hp1]
    have hu_2 : u 2 = -v 0 := by simp [u]
    rw [hcongr, hibp, hu_1, hu_2, hcongrD]
    ring
  have hE_eq : E 2 = E (-2) := by
    have h2eq : ((2 : ℝ) : AddCircle (4 : ℝ)) = ((-2 : ℝ) : AddCircle (4 : ℝ)) := by
      simpa [show (-2 : ℝ) + 4 = 2 by norm_num] using AddCircle.coe_add_period (4 : ℝ) (-2 : ℝ)
    simp only [E, h2eq]
  have hf_int := intervalIntegrable_fourier_mul_of_memLp_Ioc n (memLp_ext4₀ hv_diff.continuous)
  have hfD_int := intervalIntegrable_fourier_mul_of_memLp_Ioc n (memLp_ext4D₀ hdy_cont)
  have hE_int_all : IntervalIntegrable (fun x ↦ E x * ext4D₀ v x) volume (-2) 2 := by
    simpa [E, mul_assoc] using hfD_int.const_mul cE
  have htot : ∫ x in (-2 : ℝ)..2, fourier (-n) (x : AddCircle (4 : ℝ)) * ext4₀ v x =
      -∫ x in (-2 : ℝ)..2, E x * ext4D₀ v x := by
    rw [integral_split_m2_2 hf_int, integral_split_m2_2 hE_int_all, h1, h2, h3, hE_eq]
    ring
  rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral,
    show (2 : ℝ) - (-2 : ℝ) = 4 by norm_num]
  simp_rw [smul_eq_mul, real_smul]
  rw [htot]
  have hE_pull : ∫ x in (-2 : ℝ)..2, E x * ext4D₀ v x =
      cE * ∫ x in (-2 : ℝ)..2, fourier (-n) (x : AddCircle (4 : ℝ)) * ext4D₀ v x := by
    simp_rw [E, mul_assoc]; exact intervalIntegral.integral_const_mul _ _
  rw [hE_pull]
  have hcE_eq : -cE = 2 / (Complex.I * Real.pi * (n : ℂ)) := by
    dsimp [cE]
    have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn
    have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    field_simp; ring
  calc
    (((1 / 4 : ℝ) : ℂ) * -(cE * ∫ x in (-2 : ℝ)..2,
        fourier (-n) (x : AddCircle (4 : ℝ)) * ext4D₀ v x))
        = (-cE) * (((1 / 4 : ℝ) : ℂ) * ∫ x in (-2 : ℝ)..2,
            fourier (-n) (x : AddCircle (4 : ℝ)) * ext4D₀ v x) := by ring
    _ = (2 / (Complex.I * Real.pi * (n : ℂ))) * (((1 / 4 : ℝ) : ℂ) * ∫ x in (-2 : ℝ)..2,
          fourier (-n) (x : AddCircle (4 : ℝ)) * ext4D₀ v x) := by rw [hcE_eq]

theorem yNormSq_channel_le_even_orth {v : ℝ → ℂ}
    (hv_diff : Differentiable ℝ v) (hdy_cont : Continuous (dyFun v))
    (heven : ∀ y : ℝ, v (-y) = v y)
    (hbdry : ∀ y ∈ VerticalDomain.channel.boundarySet, v y = 0)
    (horth : yInner .channel v e0 = 0) :
    yNormSq .channel v ≤ (4 / (9 * Real.pi ^ 2)) * yNormSq .channel (dyFun v) := by
  have hab : (-2 : ℝ) < 2 := by norm_num
  have hmem_v := memLp_ext4₀ hv_diff.continuous
  have hmem_dv := memLp_ext4D₀ hdy_cont
  have hP_v := hasSum_sq_fourierCoeffOn hab hmem_v
  have hP_dv := hasSum_sq_fourierCoeffOn hab hmem_dv
  have hterm : ∀ n : ℤ, ‖fourierCoeffOn hab (ext4₀ v) n‖ ^ 2 ≤
      (4 / (9 * Real.pi ^ 2)) * ‖fourierCoeffOn hab (ext4D₀ v) n‖ ^ 2 := fun n ↦ by
    by_cases hlt : n.natAbs < 3
    · have hzero : fourierCoeffOn hab (ext4₀ v) n = 0 := by
        have hn_cases : n = -2 ∨ n = -1 ∨ n = 0 ∨ n = 1 ∨ n = 2 := by omega
        rcases hn_cases with rfl | rfl | rfl | rfl | rfl
        · simpa using fourierCoeffOn_ext4₀_even hv_diff.continuous heven hbdry hab (-1)
        · exact fourierCoeffOn_ext4₀_pm_one hv_diff.continuous heven horth hab (Or.inr rfl)
        · simpa using fourierCoeffOn_ext4₀_even hv_diff.continuous heven hbdry hab 0
        · exact fourierCoeffOn_ext4₀_pm_one hv_diff.continuous heven horth hab (Or.inl rfl)
        · simpa using fourierCoeffOn_ext4₀_even hv_diff.continuous heven hbdry hab 1
      rw [hzero, norm_zero, zero_pow two_ne_zero]; positivity
    · have hge3 : 3 ≤ n.natAbs := not_lt.mp hlt
      have hn : n ≠ 0 := by omega
      have hge3R : (3 : ℝ) ≤ |(n : ℝ)| := by
        have : (3 : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast hge3
        simpa [← Int.cast_abs] using this
      rw [fourierCoeffOn_ext4₀_eq hv_diff hdy_cont hbdry hab hn, norm_mul, norm_div, norm_ofNat,
        norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos Real.pi_pos, Complex.norm_intCast, mul_pow, div_pow]
      have hden : (9 : ℝ) * Real.pi ^ 2 ≤ (Real.pi * |(n : ℝ)|) ^ 2 := by
        have hsq : (9 : ℝ) ≤ |(n : ℝ)| ^ 2 := by nlinarith
        have hpi2 : (0 : ℝ) ≤ Real.pi ^ 2 := sq_nonneg Real.pi
        calc
          (9 : ℝ) * Real.pi ^ 2 ≤ |(n : ℝ)| ^ 2 * Real.pi ^ 2 := mul_le_mul_of_nonneg_right hsq hpi2
          _ = (Real.pi * |(n : ℝ)|) ^ 2 := by ring
      have hdiv : (2 : ℝ) ^ 2 / (Real.pi * |(n : ℝ)|) ^ 2 ≤ 4 / (9 * Real.pi ^ 2) := by
        rw [show (2 : ℝ) ^ 2 = 4 by norm_num]
        exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hden
      exact mul_le_mul_of_nonneg_right hdiv (sq_nonneg _)
  have htsum := hP_v.summable.tsum_le_tsum hterm (hP_dv.summable.mul_left _)
  rw [tsum_mul_left, hP_v.tsum_eq, hP_dv.tsum_eq] at htsum
  simp_rw [smul_eq_mul, show (2 : ℝ) - (-2 : ℝ) = 4 by norm_num] at htsum
  rw [integral_norm_sq_ext4₀ hv_diff.continuous, integral_norm_sq_ext4D₀ hdy_cont] at htsum
  linarith

/-- Spectral contraction factor `(1 + 9π² / 4)⁻¹` on the even `e₀^⊥` subspace. -/
noncomputable def c3 : ℝ := (1 + 9 * Real.pi ^ 2 / 4)⁻¹

theorem c3_def : c3 = (1 + 9 * Real.pi ^ 2 / 4)⁻¹ := by rfl

theorem c3_pos : 0 < c3 := by
  dsimp [c3]; positivity

theorem c3_lt_inv23 : c3 < (1 / 23 : ℝ) := by
  dsimp [c3]
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hden : (23 : ℝ) < 1 + 9 * Real.pi ^ 2 / 4 := by nlinarith
  simpa using inv_strictAnti₀ (by norm_num : (0 : ℝ) < 23) hden

theorem c3_rpow_three_quarters_lt : c3 ^ (3 / 4 : ℝ) < (1 / 10 : ℝ) := by
  have hc3_pow : c3 ^ 3 < (1 / 10 : ℝ) ^ 4 := by
    have h1 : c3 ^ 3 < (1 / 23 : ℝ) ^ 3 :=
      pow_lt_pow_left₀ c3_lt_inv23 c3_pos.le (by norm_num)
    linarith [h1, show (1 / 23 : ℝ) ^ 3 < (1 / 10 : ℝ) ^ 4 by norm_num]
  have h4 : (c3 ^ (3 : ℕ)) ^ (1 / 4 : ℝ) < ((1 / 10 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) :=
    Real.rpow_lt_rpow (pow_nonneg c3_pos.le 3) hc3_pow (by norm_num)
  have hl : c3 ^ (3 / 4 : ℝ) = (c3 ^ (3 : ℕ)) ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_natCast c3 3, ← Real.rpow_mul c3_pos.le]; norm_num
  have hr : ((1 / 10 : ℝ) ^ (4 : ℕ)) ^ (1 / 4 : ℝ) = 1 / 10 := by
    rw [← Real.rpow_natCast (1 / 10 : ℝ) 4, ← Real.rpow_mul (by norm_num)]; norm_num
  linarith

theorem yNorm_resolventR_le_of_even_orth {h : ℝ → ℂ} (hh : Continuous h)
    (heven : ∀ y : ℝ, h (-y) = h y) (horth : yInner .channel h e0 = 0) :
    yNorm .channel (resolventR h) ≤ c3 * yNorm .channel h ∧
      yNorm .channel (dyFun (resolventR h)) ≤ Real.sqrt c3 * yNorm .channel h ∧
      yNorm .channel (dyyFun (resolventR h)) ≤ yNorm .channel h := by
  let v := resolventR h
  have hreg := modeProfileRegular_resolventR hh
  have hdy_cont : Continuous (dyFun v) := hreg.diff_dy.continuous
  have hpoinc : yNormSq .channel v ≤ (4 / (9 * Real.pi ^ 2)) * yNormSq .channel (dyFun v) :=
    yNormSq_channel_le_even_orth hreg.diff_g hdy_cont (resolventR_even hh heven)
      hreg.bdry_zero (yInner_resolventR_e0 hh horth)
  have hgreen := yInnerRe_modeLap_self (k := 1) hreg.diff_g hreg.diff_dy hreg.memLp_g
    hreg.memLp_dy hreg.memLp_dyy hreg.bdry_zero
  have hml : modeLap 1 v = h := funext fun y ↦ modeLap_one_resolventR hh y
  rw [hml, modeGradSq_def] at hgreen
  simp only [Int.cast_one, one_pow, one_mul] at hgreen
  have hh_mem : MemLp h 2 VerticalDomain.channel.measure := memLp_channel_of_continuous hh 2
  have hcs : yNormSq .channel (dyFun v) + yNormSq .channel v ≤
      yNorm .channel v * yNorm .channel h := by
    have hab := abs_yInnerRe_le_yNorm_mul_yNorm hreg.memLp_g hh_mem
    linarith [neg_abs_le (yInnerRe .channel v h)]
  have hc3_inv : c3⁻¹ = 1 + 9 * Real.pi ^ 2 / 4 := by dsimp [c3]; rw [inv_inv]
  have hpi_mul : (9 * Real.pi ^ 2 / 4) * yNormSq .channel v ≤ yNormSq .channel (dyFun v) := by
    have hpi_pos : (0 : ℝ) < 9 * Real.pi ^ 2 / 4 := by positivity
    calc
      (9 * Real.pi ^ 2 / 4) * yNormSq .channel v
          ≤ (9 * Real.pi ^ 2 / 4) * ((4 / (9 * Real.pi ^ 2)) * yNormSq .channel (dyFun v)) :=
            mul_le_mul_of_nonneg_left hpoinc hpi_pos.le
      _ = yNormSq .channel (dyFun v) := by
            have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
            rw [← mul_assoc]; field_simp
  have hquad : c3⁻¹ * yNorm .channel v ^ 2 ≤ yNorm .channel v * yNorm .channel h := by
    rw [hc3_inv, sq_yNorm]; nlinarith
  have hv_le : yNorm .channel v ≤ c3 * yNorm .channel h := by
    by_cases hv0 : yNorm .channel v = 0
    · rw [hv0]; exact mul_nonneg c3_pos.le (yNorm_nonneg _ _)
    · have hv_pos : 0 < yNorm .channel v := lt_of_le_of_ne (yNorm_nonneg _ _) (Ne.symm hv0)
      have hlin : c3⁻¹ * yNorm .channel v ≤ yNorm .channel h := by nlinarith
      calc
        yNorm .channel v = c3 * (c3⁻¹ * yNorm .channel v) := by
          rw [← mul_assoc, mul_inv_cancel₀ c3_pos.ne', one_mul]
        _ ≤ c3 * yNorm .channel h := mul_le_mul_of_nonneg_left hlin c3_pos.le
  have hdy_sq : yNormSq .channel (dyFun v) ≤ c3 * yNorm .channel h ^ 2 := by
    have hv_nn := yNormSq_nonneg .channel v
    have h1 : yNormSq .channel (dyFun v) ≤ yNorm .channel v * yNorm .channel h := by linarith
    calc
      yNormSq .channel (dyFun v) ≤ (c3 * yNorm .channel h) * yNorm .channel h :=
        h1.trans (mul_le_mul_of_nonneg_right hv_le (yNorm_nonneg _ _))
      _ = c3 * yNorm .channel h ^ 2 := by ring
  have hdy_le : yNorm .channel (dyFun v) ≤ Real.sqrt c3 * yNorm .channel h := by
    rw [yNorm_def]
    calc
      Real.sqrt (yNormSq .channel (dyFun v)) ≤ Real.sqrt (c3 * yNorm .channel h ^ 2) :=
        Real.sqrt_le_sqrt hdy_sq
      _ = Real.sqrt c3 * yNorm .channel h := by
        rw [Real.sqrt_mul c3_pos.le, Real.sqrt_sq (yNorm_nonneg _ _)]
  have hdyy_le : yNorm .channel (dyyFun v) ≤ yNorm .channel h := by
    have hdiff_eq : (fun y ↦ dyyFun v y - v y) = h := funext fun y ↦ by
      simpa [v] using modeLap_one_resolventR hh y
    have hnorm_sq : yNormSq .channel h =
        yNormSq .channel (dyyFun v) + 2 * yNormSq .channel (dyFun v) + yNormSq .channel v := by
      have hibp : yInnerRe .channel (dyyFun v) v = -yNormSq .channel (dyFun v) := by
        rw [← dyFun_dyFun v,
          yInnerRe_dyFun_left hreg.diff_dy hreg.diff_g hreg.memLp_dy hreg.memLp_g
            (dyFun_dyFun v ▸ hreg.memLp_dyy) hreg.memLp_dy
            (fun y hy ↦ Or.inr (hreg.bdry_zero y hy)),
          yInnerRe_self_eq_yNormSq]
      have hcomm : yInnerRe .channel v (dyyFun v) = -yNormSq .channel (dyFun v) := by
        rw [yInnerRe_comm, hibp]
      calc
        yNormSq .channel h
            = yInnerRe .channel (fun y ↦ dyyFun v y - v y) (fun y ↦ dyyFun v y - v y) := by
              rw [hdiff_eq, yInnerRe_self_eq_yNormSq]
        _ = yInnerRe .channel (dyyFun v) (fun y ↦ dyyFun v y - v y) -
              yInnerRe .channel v (fun y ↦ dyyFun v y - v y) :=
            yInnerRe_sub_left hreg.memLp_dyy hreg.memLp_g (hreg.memLp_dyy.sub hreg.memLp_g)
        _ = (yNormSq .channel (dyyFun v) - yInnerRe .channel (dyyFun v) v) -
              (yInnerRe .channel v (dyyFun v) - yNormSq .channel v) := by
            rw [yInnerRe_sub_right hreg.memLp_dyy hreg.memLp_dyy hreg.memLp_g,
              yInnerRe_sub_right hreg.memLp_g hreg.memLp_dyy hreg.memLp_g,
              yInnerRe_self_eq_yNormSq, yInnerRe_self_eq_yNormSq]
        _ = yNormSq .channel (dyyFun v) + 2 * yNormSq .channel (dyFun v) + yNormSq .channel v := by
            rw [hibp, hcomm]; ring
    have hsq_le : yNormSq .channel (dyyFun v) ≤ yNormSq .channel h := by
      linarith [yNormSq_nonneg .channel (dyFun v), yNormSq_nonneg .channel v]
    rw [yNorm_def, yNorm_def]
    exact Real.sqrt_le_sqrt hsq_le
  exact ⟨hv_le, hdy_le, hdyy_le⟩

theorem ySupNorm_resolventR_le_of_even_orth {h : ℝ → ℂ} (hh : Continuous h)
    (heven : ∀ y : ℝ, h (-y) = h y) (horth : yInner .channel h e0 = 0) :
    ySupNorm .channel (resolventR h) ≤ c3 ^ (3 / 4 : ℝ) * yNorm .channel h := by
  let v := resolventR h
  have hreg := modeProfileRegular_resolventR hh
  obtain ⟨hv_le, hdy_le, _⟩ := yNorm_resolventR_le_of_even_orth hh heven horth
  have hgn := ySupNorm_sq_le_of_bdry_zero hreg.diff_g hreg.memLp_g hreg.memLp_dy hreg.bdry_zero
  have hsq : ySupNorm .channel v ^ 2 ≤ (c3 * Real.sqrt c3) * yNorm .channel h ^ 2 := by
    calc
      ySupNorm .channel v ^ 2 ≤ yNorm .channel v * yNorm .channel (dyFun v) := hgn
      _ ≤ (c3 * yNorm .channel h) * (Real.sqrt c3 * yNorm .channel h) :=
          mul_le_mul hv_le hdy_le (yNorm_nonneg _ _) (mul_nonneg c3_pos.le (yNorm_nonneg _ _))
      _ = (c3 * Real.sqrt c3) * yNorm .channel h ^ 2 := by ring
  have hpow : c3 * Real.sqrt c3 = (c3 ^ (3 / 4 : ℝ)) ^ 2 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' c3_pos.le (by norm_num),
      ← Real.rpow_natCast (c3 ^ (3 / 4 : ℝ)) 2, ← Real.rpow_mul c3_pos.le]
    norm_num
  rw [hpow] at hsq
  have hsq' : ySupNorm .channel v ^ 2 ≤ (c3 ^ (3 / 4 : ℝ) * yNorm .channel h) ^ 2 := by
    linarith [show (c3 ^ (3 / 4 : ℝ) * yNorm .channel h) ^ 2 =
      (c3 ^ (3 / 4 : ℝ)) ^ 2 * yNorm .channel h ^ 2 by ring]
  have hrhs_nn : 0 ≤ c3 ^ (3 / 4 : ℝ) * yNorm .channel h :=
    mul_nonneg (Real.rpow_nonneg c3_pos.le _) (yNorm_nonneg _ _)
  rw [← Real.sqrt_sq (ySupNorm_nonneg _ _), ← Real.sqrt_sq hrhs_nn]
  exact Real.sqrt_le_sqrt hsq'

end Papers.arxiv_2610_07598
