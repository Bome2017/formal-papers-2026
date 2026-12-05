module

/- Source paper attribution (adapted work):
   Adapted from: Christian Klein, Svetlana Roudenko, and Nikola Stoilov,
   "The 3D critical Zakharov--Kuznetsov equation: blow-up and soliton dynamics",
   arXiv:2608.15086 (v1), https://arxiv.org/abs/2608.15086v1.
   Copyright (c) 2026 Christian Klein, Svetlana Roudenko, and Nikola Stoilov;
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: adapted into an AI-generated Lean 4
   formalization; no endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.Fourier.RadialBessel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Papers.arxiv_2608_15086.ModulationODE
public import TauCeti.Analysis.Distribution.SchwartzSpace.LaplacianResolvent
public import TauCeti.Analysis.Distribution.SchwartzSpace.Slice

import Mathlib.Analysis.InnerProductSpace.NormPow
import TauCeti.Analysis.Distribution.SchwartzSpace.Basic
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Geometry.Euclidean.Volume.Sphere

/-!
# Unitary Fourier Transform, Helmholtz Corrector, and Radial Fourier--Bessel Reduction

Formalizes under standard Lean axioms the unitary Fourier calculus, transverse Schwartz Helmholtz
corrector, Fourier-domain 3D critical Zakharov--Kuznetsov equation and integrating-factor ODE,
coordinate projection-slice identity, spherical character integrals, Grafakos--Teschl radial
Fourier--Bessel transform, and polar $L^2$ rate-quotient reduction from Sections 2 and 4 of
Christian Klein, Svetlana Roudenko, and Nikola Stoilov, *"The 3D critical Zakharov--Kuznetsov
equation: blow-up and soliton dynamics"*, arXiv:2608.15086v1.

## Main declarations

* `Papers.arxiv_2608_15086.unitaryFourier`, `Papers.arxiv_2608_15086.unitaryFourierReal`,
  `Papers.arxiv_2608_15086.unitaryFourier_eq_fourier`,
  `Papers.arxiv_2608_15086.unitaryFourierSchwartz`,
  `Papers.arxiv_2608_15086.integral_mul_eq_re_unitaryFourierReal`,
  `Papers.arxiv_2608_15086.integral_norm_unitaryFourierReal_sq`,
  `Papers.arxiv_2608_15086.unitaryFourierReal_lineDerivOp`,
  `Papers.arxiv_2608_15086.unitaryFourierReal_laplacian`: unitary $(2\pi)^{-d/2}$ Fourier
  transform on
  $\mathbb{R}^d$, Schwartz promotion, Parseval/Plancherel identities, and derivative/Laplacian
  symbols.
* `Papers.arxiv_2608_15086.helmholtzInvSchwartz`,
  `Papers.arxiv_2608_15086.helmholtzCorrectorSchwartz`,
  `Papers.arxiv_2608_15086.neg_laplacian_helmholtzCorrectorSchwartz_add_self`,
  `Papers.arxiv_2608_15086.unitaryFourierReal_helmholtzCorrectorSchwartz`,
  `Papers.arxiv_2608_15086.integral_add_helmholtzCorrectorSchwartz_mul_self`: real Schwartz
  Helmholtz
  resolvent $(-\Delta + 1)^{-1} F$ and corrector $h = (-\Delta + 1)^{-1} F - F$.
* `Papers.arxiv_2608_15086.unitaryFourierReal_zkSpatialOp3D`,
  `Papers.arxiv_2608_15086.hasDerivAt_unitaryFourierReal_zk3D`,
  `Papers.arxiv_2608_15086.hasDerivAt_zkIntegratingFactor3D`,
  `Papers.arxiv_2608_15086.hasDerivAt_zkIntegratingFactor3D_travelingSoliton`,
  `Papers.arxiv_2608_15086.hasDerivAt_zkIntegratingFactor3D_zero`: 3D critical ZK spatial symbol,
  Fourier-domain PDE, integrating-factor ODE, and solitary-wave / zero witnesses.
* `Papers.arxiv_2608_15086.consVec`, `Papers.arxiv_2608_15086.tailVec`,
  `Papers.arxiv_2608_15086.consVecLIE`,
  `Papers.arxiv_2608_15086.consVecMeasurableEquiv`,
  `Papers.arxiv_2608_15086.measurePreserving_consVecMeasurableEquiv`,
  `Papers.arxiv_2608_15086.projFirstSchwartz`,
  `Papers.arxiv_2608_15086.unitaryFourierReal_projFirstSchwartz`:
  coordinate splitting $\mathbb{R} \times \mathbb{R}^m \simeq \mathbb{R}^{m+1}$, Schwartz first-axis
  projection, and the $\sqrt{2\pi}$ Fourier projection-slice theorem.
* `Papers.arxiv_2608_15086.integral_exp_neg_I_mul_cos_two_pi`,
  `Papers.arxiv_2608_15086.integral_exp_neg_I_mul_cos_sin_two_pi_pi`,
  `Papers.arxiv_2608_15086.integral_sphere_three_exp_inner_eq_sinc`,
  `Papers.arxiv_2608_15086.integral_sphere_exp_inner_eq_besselJ`,
  `Papers.arxiv_2608_15086.radialFourierKernel`,
  `Papers.arxiv_2608_15086.unitaryFourierReal_radial_eq_kernel`,
  `Papers.arxiv_2608_15086.unitaryFourierReal_radial_eq_besselJ`,
  `Papers.arxiv_2608_15086.radialQuotient_eq_polar`: spherical character integrals, smooth radial
  Fourier--Bessel kernel ($d = 2, 3, 4$), Grafakos--Teschl radial Fourier transform, and polar
  $L^2$ quotient reduction.

## Source correspondence

From `ZK3crit-August2026.tex` (arXiv:2608.15086v1):

* Sections 2.3, 2.4, & 2.6 (`\label{E:theta_3}`, lines 325--360, 391--419,
  570--606) — `consVec`, `tailVec`, `consVecLIE`, `projFirstSchwartz`,
  `unitaryFourierReal_projFirstSchwartz`, `integral_exp_neg_I_mul_cos_two_pi`,
  `integral_exp_neg_I_mul_cos_sin_two_pi_pi`,
  `integral_exp_neg_I_mul_cos_sin_two_pi_pi_of_ne_zero`,
  `integral_sphere_three_exp_inner_eq_sinc`, `integral_sphere_exp_inner_eq_besselJ`,
  `radialFourierKernel`, `radialFourierKernel_two`, `radialFourierKernel_three`,
  `radialFourierKernel_four_of_ne_zero`, `unitaryFourierReal_radial_eq_kernel`,
  `unitaryFourierReal_radial_eq_besselJ`, `radialQuotient_eq_polar`,
  `radialQuotient_eq_polar_one`, `radialQuotient_eq_polar_two`, `radialQuotient_eq_polar_three`.
* Section 2.5 (`\label{E:hd}`, lines 521--538) —
  `helmholtzInvSchwartz`, `helmholtzCorrectorSchwartz`,
  `neg_laplacian_helmholtzCorrectorSchwartz_add_self`,
  `unitaryFourierReal_helmholtzCorrectorSchwartz`,
  `integral_add_helmholtzCorrectorSchwartz_mul_self`.
* Section 4 (`\label{ZK-fourier}`, lines 717--742) —
  `unitaryFourier`, `unitaryFourierReal`, `unitaryFourierReal_zkSpatialOp3D`,
  `hasDerivAt_unitaryFourierReal_zk3D`, `deriv_unitaryFourierReal_zk3D`,
  `hasDerivAt_zkIntegratingFactor3D`, `deriv_zkIntegratingFactor3D`,
  `hasDerivAt_zkIntegratingFactor3D_travelingSoliton`,
  `hasDerivAt_zkIntegratingFactor3D_zero`.

## Formalization Notes: None.
-/

public section
noncomputable section

namespace Papers.arxiv_2608_15086

open Filter FourierTransform MeasureTheory Metric Set
open scoped ENNReal FourierTransform Gradient InnerProductSpace Laplacian LineDeriv
  RealInnerProductSpace SchwartzMap Topology

/-! ### 1. Unitary Fourier Transform, Plancherel, Symbols, and Schwartz Helmholtz Corrector -/

/-- The unitary Fourier transform
$\widehat{f}(k) = (2\pi)^{-d/2} \int_{\mathbb{R}^d} e^{-i \langle x, k \rangle} f(x)\,dx$
on `EuclideanSpace ℝ (Fin d)`. -/
def unitaryFourier (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (k : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) *
    ∫ x : EuclideanSpace ℝ (Fin d), Complex.exp (-Complex.I * (⟪x, k⟫_ℝ : ℂ)) * f x
/-- Unfolding equation for `unitaryFourier`. -/
theorem unitaryFourier_def (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℂ) :
    unitaryFourier d f = fun k ↦ ((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) *
      ∫ x : EuclideanSpace ℝ (Fin d), Complex.exp (-Complex.I * (⟪x, k⟫_ℝ : ℂ)) * f x := by rfl
/-- Pointwise evaluation of `unitaryFourier`. -/
@[simp, grind =] theorem unitaryFourier_apply (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (k : EuclideanSpace ℝ (Fin d)) : unitaryFourier d f k = ((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) *
      ∫ x : EuclideanSpace ℝ (Fin d), Complex.exp (-Complex.I * (⟪x, k⟫_ℝ : ℂ)) * f x := by rfl

/-- The unitary Fourier transform of a real-valued function on `EuclideanSpace ℝ (Fin d)`. -/
def unitaryFourierReal (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : EuclideanSpace ℝ (Fin d)) : ℂ := unitaryFourier d (fun x ↦ (f x : ℂ)) k
/-- Unfolding equation for `unitaryFourierReal`. -/
theorem unitaryFourierReal_def (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    unitaryFourierReal d f = fun k ↦ unitaryFourier d (fun x ↦ (f x : ℂ)) k := by rfl
/-- Pointwise evaluation of `unitaryFourierReal`. -/
@[simp, grind =] theorem unitaryFourierReal_apply (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : EuclideanSpace ℝ (Fin d)) :
    unitaryFourierReal d f k = unitaryFourier d (fun x ↦ (f x : ℂ)) k := by rfl

/-- Exact bridge between `unitaryFourier` and Mathlib's `FourierTransform.fourier` (`𝓕`). -/
theorem unitaryFourier_eq_fourier (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℂ)
    (k : EuclideanSpace ℝ (Fin d)) :
    unitaryFourier d f k = ((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) * 𝓕 f ((2 * Real.pi)⁻¹ • k) := by
  rw [unitaryFourier_apply, Real.fourier_eq]; congr 1
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  dsimp only; rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, inner_smul_right]
  congr 1; have h2pi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  push_cast; congr 1; field_simp [h2pi]

/-- Exact bridge between `unitaryFourierReal` and Mathlib's `FourierTransform.fourier` (`𝓕`). -/
theorem unitaryFourierReal_eq_fourier (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : EuclideanSpace ℝ (Fin d)) : unitaryFourierReal d f k =
      ((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) * 𝓕 (fun x ↦ (f x : ℂ)) ((2 * Real.pi)⁻¹ • k) := by
  rw [unitaryFourierReal_apply, unitaryFourier_eq_fourier]

/-- Evaluation of `unitaryFourierReal` at frequency $0$. -/
theorem unitaryFourierReal_zero (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    unitaryFourierReal d f 0 = (((2 * Real.pi) ^ (-(d : ℝ) / 2) * ∫ x, f x : ℝ) : ℂ) := by
  rw [unitaryFourierReal_apply, unitaryFourier_apply]
  simp only [inner_zero_right, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
    integral_complex_ofReal, Complex.ofReal_mul]

/-- Unconditional negation linearity of `unitaryFourierReal`. -/
theorem unitaryFourierReal_neg (d : ℕ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : EuclideanSpace ℝ (Fin d)) :
    unitaryFourierReal d (-f) k = -unitaryFourierReal d f k := by
  rw [unitaryFourierReal_apply, unitaryFourierReal_apply, unitaryFourier_apply,
    unitaryFourier_apply]
  have hneg : (∫ x, Complex.exp (-Complex.I * (⟪x, k⟫_ℝ : ℂ)) * (((-f) x : ℝ) : ℂ)) =
      -∫ x, Complex.exp (-Complex.I * (⟪x, k⟫_ℝ : ℂ)) * (f x : ℂ) := by
    rw [← integral_neg]; exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp)
  rw [hneg, mul_neg]

/-- Unconditional real scalar linearity of `unitaryFourierReal`. -/
theorem unitaryFourierReal_const_mul (d : ℕ) (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (k : EuclideanSpace ℝ (Fin d)) :
    unitaryFourierReal d (fun x ↦ c * f x) k = (c : ℂ) * unitaryFourierReal d f k := by
  rw [unitaryFourierReal_apply, unitaryFourierReal_apply, unitaryFourier_apply,
    unitaryFourier_apply]
  have hmul : (∫ x, Complex.exp (-Complex.I * (⟪x, k⟫_ℝ : ℂ)) * ((c * f x : ℝ) : ℂ)) =
      (c : ℂ) * ∫ x, Complex.exp (-Complex.I * (⟪x, k⟫_ℝ : ℂ)) * (f x : ℂ) := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp only; push_cast; ring)
  rw [hmul]; ring

private lemma integrable_exp_mul_of_integrable {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℂ}
    (hf : Integrable f volume) (k : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun x ↦ Complex.exp (-Complex.I * (⟪x, k⟫_ℝ : ℂ)) * f x) volume := by
  refine hf.norm.mono' ?_ (Eventually.of_forall fun x ↦ ?_)
  · exact ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (continuous_id.inner continuous_const)))).aestronglyMeasurable).mul hf.aestronglyMeasurable
  · rw [norm_mul, show -Complex.I * (⟪x, k⟫_ℝ : ℂ) = ((-⟪x, k⟫_ℝ : ℝ) : ℂ) * Complex.I by
      push_cast; ring, Complex.norm_exp_ofReal_mul_I, one_mul]

private lemma unitaryFourierReal_add_of_integrable {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : Integrable f volume) (hg : Integrable g volume) (k : EuclideanSpace ℝ (Fin d)) :
    unitaryFourierReal d (fun x ↦ f x + g x) k =
      unitaryFourierReal d f k + unitaryFourierReal d g k := by
  rw [unitaryFourierReal_apply, unitaryFourierReal_apply, unitaryFourierReal_apply,
    unitaryFourier_apply, unitaryFourier_apply, unitaryFourier_apply]
  have hfc : Integrable (fun x ↦ (f x : ℂ)) volume := Complex.ofRealCLM.integrable_comp hf
  have hgc : Integrable (fun x ↦ (g x : ℂ)) volume := Complex.ofRealCLM.integrable_comp hg
  have hsum : (fun x ↦ Complex.exp (-Complex.I * (⟪x, k⟫_ℝ : ℂ)) * ((f x + g x : ℝ) : ℂ)) =
      fun x ↦ Complex.exp (-Complex.I * (⟪x, k⟫_ℝ : ℂ)) * (f x : ℂ) +
        Complex.exp (-Complex.I * (⟪x, k⟫_ℝ : ℂ)) * (g x : ℂ) := funext fun x ↦ by push_cast; ring
  rw [hsum, integral_add (integrable_exp_mul_of_integrable hfc k)
    (integrable_exp_mul_of_integrable hgc k), mul_add]

private def invTwoPiCLE (d : ℕ) : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  ContinuousLinearEquiv.smulLeft (Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero Real.two_pi_pos.ne'))

/-- Promotion of the unitary Fourier transform to complex Schwartz space `𝓢(ℝ^d, ℂ)`. -/
def unitaryFourierSchwartz (d : ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  ((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) •
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (invTwoPiCLE d) (𝓕 f)
/-- Unfolding equation for `unitaryFourierSchwartz`. -/
theorem unitaryFourierSchwartz_def (d : ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    unitaryFourierSchwartz d f = ((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) •
      SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
        (ContinuousLinearEquiv.smulLeft
          (Units.mk0 (2 * Real.pi)⁻¹ (inv_ne_zero Real.two_pi_pos.ne'))) (𝓕 f) := by rfl
/-- Pointwise evaluation of `unitaryFourierSchwartz`. -/
@[simp, grind =] theorem unitaryFourierSchwartz_apply (d : ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (k : EuclideanSpace ℝ (Fin d)) : unitaryFourierSchwartz d f k = unitaryFourier d f k := by
  rw [unitaryFourierSchwartz, smul_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    show invTwoPiCLE d k = (2 * Real.pi)⁻¹ • k from rfl, SchwartzMap.fourier_coe,
    Complex.real_smul, unitaryFourier_eq_fourier]

/-- Continuity of `unitaryFourierSchwartz d` on `𝓢(EuclideanSpace ℝ (Fin d), ℂ)`. -/
theorem continuous_unitaryFourierSchwartz (d : ℕ) : Continuous (unitaryFourierSchwartz d) := by
  let L : 𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
    (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) •
      ((SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (invTwoPiCLE d)).comp
        (FourierTransform.fourierCLM ℂ 𝓢(EuclideanSpace ℝ (Fin d), ℂ)))
  have heq : unitaryFourierSchwartz d = L := by
    ext f k; rw [unitaryFourierSchwartz_apply, unitaryFourier_eq_fourier]
    simp only [L, smul_apply, ContinuousLinearMap.comp_apply, fourierCLM_apply,
      SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
      show invTwoPiCLE d k = (2 * Real.pi)⁻¹ • k from rfl, SchwartzMap.fourier_coe, smul_eq_mul]
  rw [heq]; exact L.continuous

private def realToComplexSchwartz (d : ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) := f.postcompCLM Complex.ofRealCLM

private lemma unitaryFourierReal_eq_schwartz (d : ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    unitaryFourierReal d f = ⇑(unitaryFourierSchwartz d (realToComplexSchwartz d f)) := by
  ext k; rw [unitaryFourierSchwartz_apply, unitaryFourierReal_apply]; rfl

/-- Continuity of `unitaryFourierReal d f` for every real Schwartz function `f`. -/
theorem continuous_unitaryFourierReal (d : ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    Continuous (unitaryFourierReal d f) := by
  rw [unitaryFourierReal_eq_schwartz]
  exact (unitaryFourierSchwartz d (realToComplexSchwartz d f)).continuous

/-- Squared-norm integrability of `unitaryFourierReal d f` for `f ∈ 𝓢(ℝ^d, ℝ)`. -/
theorem integrable_norm_unitaryFourierReal_sq (d : ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    Integrable (fun k ↦ ‖unitaryFourierReal d f k‖ ^ 2) volume := by
  rw [unitaryFourierReal_eq_schwartz]
  simpa using (unitaryFourierSchwartz d (realToComplexSchwartz d f))
    |>.integrable_norm_pow_mul_norm_sq (μ := volume) 0

private lemma two_pi_rpow_sq_mul_pow (d : ℕ) :
    ((2 * Real.pi) ^ (-(d : ℝ) / 2)) ^ 2 * (2 * Real.pi) ^ d = 1 := by
  have hpos : 0 < 2 * Real.pi := Real.two_pi_pos
  rw [← Real.rpow_natCast ((2 * Real.pi) ^ _) 2, ← Real.rpow_mul hpos.le,
    ← Real.rpow_natCast (2 * Real.pi) d, ← Real.rpow_add hpos,
    show -(d : ℝ) / 2 * ((2 : ℕ) : ℝ) + (d : ℝ) = 0 by push_cast; ring, Real.rpow_zero]

/-- **Parseval's identity** for `unitaryFourierReal` on `𝓢(EuclideanSpace ℝ (Fin d), ℝ)`. -/
theorem integral_mul_eq_re_unitaryFourierReal (d : ℕ) (f g : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    (∫ x, f x * g x) = ∫ k, (unitaryFourierReal d f k * star (unitaryFourierReal d g k)).re := by
  let fc := realToComplexSchwartz d f; let gc := realToComplexSchwartz d g
  have hrhs_x : (∫ x, ⟪gc x, fc x⟫_ℂ) = ((∫ x, f x * g x : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by simp [fc, gc, realToComplexSchwartz])
  have hpair_int : Integrable
      (fun k ↦ unitaryFourierReal d f k * star (unitaryFourierReal d g k)) volume := by
    let U := unitaryFourierSchwartz d fc
    let V := (unitaryFourierSchwartz d gc).postcompCLM Complex.conjCLE.toContinuousLinearMap
    have heq : (fun k ↦ unitaryFourierReal d f k * star (unitaryFourierReal d g k)) =
        fun k ↦ (ContinuousLinearMap.mul ℂ ℂ) (U k) (V k) := by
      ext k; simp only [U, V, SchwartzMap.postcompCLM_apply, unitaryFourierSchwartz_apply,
        ContinuousLinearMap.mul_apply', RCLike.star_def, fc, gc, realToComplexSchwartz,
        unitaryFourierReal_apply]; rfl
    rw [heq]; exact (SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ) U V).integrable
  have hcov : (∫ k, unitaryFourierReal d f k * star (unitaryFourierReal d g k)) =
      ((∫ x, f x * g x : ℝ) : ℂ) := by
    have hpt : (fun k ↦ unitaryFourierReal d f k * star (unitaryFourierReal d g k)) =
        fun k ↦ ((((2 * Real.pi) ^ (-(d : ℝ) / 2)) ^ 2 : ℝ) : ℂ) *
          ⟪(𝓕 gc) ((2 * Real.pi)⁻¹ • k), (𝓕 fc) ((2 * Real.pi)⁻¹ • k)⟫_ℂ := by
      ext k; rw [unitaryFourierReal_eq_fourier, unitaryFourierReal_eq_fourier, RCLike.inner_apply,
        SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
      change (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * 𝓕 (fun x ↦ (f x : ℂ)) _ *
          star ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) * 𝓕 (fun x ↦ (g x : ℂ)) _) =
        ((((2 * Real.pi) ^ (-(d : ℝ) / 2)) ^ 2 : ℝ) : ℂ) *
          (𝓕 (fun x ↦ (f x : ℂ)) _ * (starRingEnd ℂ) (𝓕 (fun x ↦ (g x : ℂ)) _))
      rw [star_mul', RCLike.star_def, Complex.conj_ofReal]; push_cast; ring
    have hinv_cov := Measure.integral_comp_inv_smul (volume : Measure (EuclideanSpace ℝ (Fin d)))
      (fun ξ ↦ ⟪(𝓕 gc) ξ, (𝓕 fc) ξ⟫_ℂ) (2 * Real.pi)
    rw [hpt, integral_const_mul, hinv_cov, finrank_euclideanSpace_fin,
      abs_of_pos (pow_pos Real.two_pi_pos d), Complex.real_smul, ← mul_assoc,
      show ((((2 * Real.pi) ^ (-(d : ℝ) / 2)) ^ 2 : ℝ) : ℂ) * (((2 * Real.pi) ^ d : ℝ) : ℂ) = 1 by
        exact_mod_cast two_pi_rpow_sq_mul_pow d,
      one_mul, SchwartzMap.integral_inner_fourier_fourier gc fc, hrhs_x]
  have hire : (∫ k, (unitaryFourierReal d f k * star (unitaryFourierReal d g k)).re) =
      (∫ k, unitaryFourierReal d f k * star (unitaryFourierReal d g k)).re := by
    simpa only [RCLike.re_to_complex] using integral_re hpair_int
  rw [hire, congrArg Complex.re hcov, Complex.ofReal_re]

/-- **Plancherel's theorem** for `unitaryFourierReal` on `𝓢(EuclideanSpace ℝ (Fin d), ℝ)`. -/
theorem integral_norm_unitaryFourierReal_sq (d : ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) :
    (∫ k, ‖unitaryFourierReal d f k‖ ^ 2) = ∫ x, (f x) ^ 2 := by
  symm; calc (∫ x, (f x) ^ 2) = ∫ x, f x * f x := by simp_rw [sq]
    _ = ∫ k, (unitaryFourierReal d f k * star (unitaryFourierReal d f k)).re :=
        integral_mul_eq_re_unitaryFourierReal d f f
    _ = ∫ k, ‖unitaryFourierReal d f k‖ ^ 2 := integral_congr_ae (Eventually.of_forall fun k ↦ by
        dsimp only; rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.ofReal_re])

/-- Unitary Fourier symbol of a directional derivative on `𝓢(EuclideanSpace ℝ (Fin d), ℝ)`. -/
theorem unitaryFourierReal_lineDerivOp (d : ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (v k : EuclideanSpace ℝ (Fin d)) :
    unitaryFourierReal d (∂_{v} f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) k =
      Complex.I * (⟪k, v⟫_ℝ : ℂ) * unitaryFourierReal d f k := by
  let fc := realToComplexSchwartz d f
  have hpost : realToComplexSchwartz d (∂_{v} f) = ∂_{v} fc :=
    (TauCeti.lineDerivOp_postcompCLM v Complex.ofRealCLM f).symm
  have h1 : unitaryFourierReal d (∂_{v} f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) k =
      ((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) * (𝓕 (∂_{v} fc)) ((2 * Real.pi)⁻¹ • k) := by
    rw [unitaryFourierReal_eq_fourier,
      show (fun x ↦ (((∂_{v} f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) x : ℝ) : ℂ)) =
        ⇑(realToComplexSchwartz d (∂_{v} f)) from rfl, hpost, ← SchwartzMap.fourier_coe]
  rw [h1, SchwartzMap.fourier_lineDerivOp_apply, inner_smul_left, RCLike.conj_to_real,
    SchwartzMap.fourier_coe, unitaryFourierReal_eq_fourier]
  have hcancel : (2 * Real.pi) * ((2 * Real.pi)⁻¹ * ⟪k, v⟫_ℝ) = ⟪k, v⟫_ℝ :=
    mul_inv_cancel_left₀ Real.two_pi_pos.ne' _
  change (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
      ((2 * ↑Real.pi * Complex.I * ↑((2 * Real.pi)⁻¹ * ⟪k, v⟫_ℝ)) *
        𝓕 (fun x ↦ (f x : ℂ)) ((2 * Real.pi)⁻¹ • k)) = _
  calc (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        ((2 * ↑Real.pi * Complex.I * ↑((2 * Real.pi)⁻¹ * ⟪k, v⟫_ℝ)) *
          𝓕 (fun x ↦ (f x : ℂ)) ((2 * Real.pi)⁻¹ • k))
      = Complex.I * (((2 * Real.pi) * ((2 * Real.pi)⁻¹ * ⟪k, v⟫_ℝ) : ℝ) : ℂ) *
          ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
            𝓕 (fun x ↦ (f x : ℂ)) ((2 * Real.pi)⁻¹ • k)) := by push_cast; ring
    _ = Complex.I * (⟪k, v⟫_ℝ : ℂ) * ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
          𝓕 (fun x ↦ (f x : ℂ)) ((2 * Real.pi)⁻¹ • k)) := by rw [hcancel]

/-- Unitary Fourier symbol of the Laplacian on `𝓢(EuclideanSpace ℝ (Fin d), ℝ)`. -/
theorem unitaryFourierReal_laplacian (d : ℕ) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    (k : EuclideanSpace ℝ (Fin d)) :
    unitaryFourierReal d (fun x ↦ Δ (f : EuclideanSpace ℝ (Fin d) → ℝ) x) k =
      -((‖k‖ ^ 2 : ℝ) : ℂ) * unitaryFourierReal d f k := by
  let fc := realToComplexSchwartz d f
  have hcoe : (fun x ↦ Δ (f : EuclideanSpace ℝ (Fin d) → ℝ) x) =
      ((Δ f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) : EuclideanSpace ℝ (Fin d) → ℝ) :=
    funext fun x ↦ (SchwartzMap.laplacian_apply f x).symm
  have hpost : realToComplexSchwartz d (Δ f) = Δ fc :=
    (TauCeti.laplacian_postcompCLM Complex.ofRealCLM f).symm
  rw [hcoe, unitaryFourierReal_eq_fourier,
    show (fun x ↦ (((Δ f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) x : ℝ) : ℂ)) =
      ⇑(realToComplexSchwartz d (Δ f)) from rfl,
    hpost, ← SchwartzMap.fourier_coe (Δ fc), SchwartzMap.fourier_laplacian_apply,
    SchwartzMap.fourier_coe, unitaryFourierReal_eq_fourier]
  have hnorm : ‖(2 * Real.pi)⁻¹ • k‖ ^ 2 = (2 * Real.pi)⁻¹ ^ 2 * ‖k‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr Real.two_pi_pos.le), mul_pow]
  have h2pi : (2 * Real.pi) ^ 2 * (2 * Real.pi)⁻¹ ^ 2 = 1 := by
    rw [inv_pow, mul_inv_cancel₀ (pow_ne_zero 2 Real.two_pi_pos.ne')]
  rw [hnorm, Complex.real_smul]
  change (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
      (((-(2 * Real.pi) ^ 2 * ((2 * Real.pi)⁻¹ ^ 2 * ‖k‖ ^ 2) : ℝ) : ℂ) *
        𝓕 (fun x ↦ (f x : ℂ)) ((2 * Real.pi)⁻¹ • k)) = _
  calc (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
        (((-(2 * Real.pi) ^ 2 * ((2 * Real.pi)⁻¹ ^ 2 * ‖k‖ ^ 2) : ℝ) : ℂ) *
          𝓕 (fun x ↦ (f x : ℂ)) ((2 * Real.pi)⁻¹ • k))
      = -((((2 * Real.pi) ^ 2 * (2 * Real.pi)⁻¹ ^ 2) * ‖k‖ ^ 2 : ℝ) : ℂ) *
          ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
            𝓕 (fun x ↦ (f x : ℂ)) ((2 * Real.pi)⁻¹ • k)) := by push_cast; ring
    _ = -((‖k‖ ^ 2 : ℝ) : ℂ) * ((((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
          𝓕 (fun x ↦ (f x : ℂ)) ((2 * Real.pi)⁻¹ • k)) := by rw [h2pi, one_mul]

/-- The real Schwartz Helmholtz resolvent $(-\Delta + 1)^{-1} F$ on `EuclideanSpace ℝ (Fin m)`. -/
def helmholtzInvSchwartz {m : ℕ} (F : 𝓢(EuclideanSpace ℝ (Fin m), ℝ)) :
    𝓢(EuclideanSpace ℝ (Fin m), ℝ) := SchwartzMap.laplacianResolvent 1 F
/-- Unfolding equation for `helmholtzInvSchwartz`. -/
theorem helmholtzInvSchwartz_def {m : ℕ} (F : 𝓢(EuclideanSpace ℝ (Fin m), ℝ)) :
    helmholtzInvSchwartz F = SchwartzMap.laplacianResolvent 1 F := by rfl

/-- Pointwise Helmholtz equation $-\Delta u(z) + u(z) = F(z)$ for `u = helmholtzInvSchwartz F`. -/
theorem neg_laplacian_helmholtzInvSchwartz_add_self {m : ℕ}
    (F : 𝓢(EuclideanSpace ℝ (Fin m), ℝ)) (z : EuclideanSpace ℝ (Fin m)) :
    -Δ (helmholtzInvSchwartz F : EuclideanSpace ℝ (Fin m) → ℝ) z + helmholtzInvSchwartz F z =
      F z := by
  have h := congrArg (fun u : 𝓢(EuclideanSpace ℝ (Fin m), ℝ) ↦ u z)
    (SchwartzMap.neg_laplacian_laplacianResolvent_add_smul zero_lt_one F)
  simpa [helmholtzInvSchwartz_def, SchwartzMap.laplacian_apply] using h

/-- Unitary Fourier symbol $(1 + \|\xi\|^2)^{-1} \widehat{F}(\xi)$ of `helmholtzInvSchwartz F`. -/
theorem unitaryFourierReal_helmholtzInvSchwartz {m : ℕ}
    (F : 𝓢(EuclideanSpace ℝ (Fin m), ℝ)) (ξ : EuclideanSpace ℝ (Fin m)) :
    unitaryFourierReal m (helmholtzInvSchwartz F) ξ =
      (((1 + ‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) * unitaryFourierReal m F ξ := by
  set u := helmholtzInvSchwartz F
  have hpde : (F : EuclideanSpace ℝ (Fin m) → ℝ) =
      fun z ↦ -(Δ (u : EuclideanSpace ℝ (Fin m) → ℝ) z) + u z :=
    funext fun z ↦ (neg_laplacian_helmholtzInvSchwartz_add_self F z).symm
  have hlap_int : Integrable (fun z ↦ -(Δ (u : EuclideanSpace ℝ (Fin m) → ℝ) z)) volume := by
    have hc : (fun z ↦ -(Δ (u : EuclideanSpace ℝ (Fin m) → ℝ) z)) =
        ((-(Δ u : 𝓢(EuclideanSpace ℝ (Fin m), ℝ))) : EuclideanSpace ℝ (Fin m) → ℝ) :=
      funext fun z ↦ by simp [SchwartzMap.laplacian_apply]
    rw [hc]; exact (-(Δ u : 𝓢(EuclideanSpace ℝ (Fin m), ℝ))).integrable
  have hF : unitaryFourierReal m F ξ = ((1 + ‖ξ‖ ^ 2 : ℝ) : ℂ) * unitaryFourierReal m u ξ := by
    conv_lhs => rw [hpde]
    rw [unitaryFourierReal_add_of_integrable hlap_int u.integrable,
      show (fun z ↦ -(Δ (u : EuclideanSpace ℝ (Fin m) → ℝ) z)) =
        -(fun z ↦ Δ (u : EuclideanSpace ℝ (Fin m) → ℝ) z) from rfl,
      unitaryFourierReal_neg, unitaryFourierReal_laplacian]; push_cast; ring
  rw [hF, Complex.ofReal_inv,
    inv_mul_cancel_left₀ (Complex.ofReal_ne_zero.mpr (by positivity))]

/-- The transverse Schwartz Helmholtz corrector $h = (-\Delta + 1)^{-1} F - F$. -/
def helmholtzCorrectorSchwartz {m : ℕ} (F : 𝓢(EuclideanSpace ℝ (Fin m), ℝ)) :
    𝓢(EuclideanSpace ℝ (Fin m), ℝ) := helmholtzInvSchwartz F - F
/-- Unfolding equation for `helmholtzCorrectorSchwartz`. -/
theorem helmholtzCorrectorSchwartz_def {m : ℕ} (F : 𝓢(EuclideanSpace ℝ (Fin m), ℝ)) :
    helmholtzCorrectorSchwartz F = helmholtzInvSchwartz F - F := by rfl
/-- Pointwise evaluation of `helmholtzCorrectorSchwartz`. -/
@[simp, grind =] theorem helmholtzCorrectorSchwartz_apply {m : ℕ}
    (F : 𝓢(EuclideanSpace ℝ (Fin m), ℝ)) (z : EuclideanSpace ℝ (Fin m)) :
    helmholtzCorrectorSchwartz F z = helmholtzInvSchwartz F z - F z := by rfl

/-- Pointwise elliptic corrector equation $-\Delta h(z) + h(z) = \Delta F(z)$. -/
theorem neg_laplacian_helmholtzCorrectorSchwartz_add_self {m : ℕ}
    (F : 𝓢(EuclideanSpace ℝ (Fin m), ℝ)) (z : EuclideanSpace ℝ (Fin m)) :
    -Δ (helmholtzCorrectorSchwartz F : EuclideanSpace ℝ (Fin m) → ℝ) z +
      helmholtzCorrectorSchwartz F z = Δ (F : EuclideanSpace ℝ (Fin m) → ℝ) z := by
  have hlap : Δ (helmholtzCorrectorSchwartz F : EuclideanSpace ℝ (Fin m) → ℝ) z =
      Δ (helmholtzInvSchwartz F : EuclideanSpace ℝ (Fin m) → ℝ) z -
        Δ (F : EuclideanSpace ℝ (Fin m) → ℝ) z := by
    rw [← SchwartzMap.laplacian_apply, helmholtzCorrectorSchwartz_def,
      show Δ (helmholtzInvSchwartz F - F) = Δ (helmholtzInvSchwartz F) - Δ F from
        (LineDeriv.laplacianCLM ℝ (EuclideanSpace ℝ (Fin m))
          𝓢(EuclideanSpace ℝ (Fin m), ℝ)).map_sub _ _,
      sub_apply, SchwartzMap.laplacian_apply, SchwartzMap.laplacian_apply]
  linarith [neg_laplacian_helmholtzInvSchwartz_add_self F z,
    helmholtzCorrectorSchwartz_apply F z]

/-- Unitary Fourier symbol $-\frac{\|\xi\|^2}{1 + \|\xi\|^2} \widehat{F}(\xi)$ of
`helmholtzCorrectorSchwartz F`. -/
theorem unitaryFourierReal_helmholtzCorrectorSchwartz {m : ℕ}
    (F : 𝓢(EuclideanSpace ℝ (Fin m), ℝ)) (ξ : EuclideanSpace ℝ (Fin m)) :
    unitaryFourierReal m (helmholtzCorrectorSchwartz F) ξ =
      (-((‖ξ‖ ^ 2 / (1 + ‖ξ‖ ^ 2) : ℝ) : ℂ)) * unitaryFourierReal m F ξ := by
  have hsub : (helmholtzCorrectorSchwartz F : EuclideanSpace ℝ (Fin m) → ℝ) =
      fun z ↦ helmholtzInvSchwartz F z + (-⇑F) z := funext fun z ↦ by simp [sub_eq_add_neg]
  rw [hsub, unitaryFourierReal_add_of_integrable (helmholtzInvSchwartz F).integrable
    F.integrable.neg, unitaryFourierReal_neg, unitaryFourierReal_helmholtzInvSchwartz]
  have halg : ((1 + ‖ξ‖ ^ 2)⁻¹ : ℝ) - 1 = -(‖ξ‖ ^ 2 / (1 + ‖ξ‖ ^ 2)) := by
    field_simp [(by positivity : (1 + ‖ξ‖ ^ 2 : ℝ) ≠ 0)]; ring
  calc (((1 + ‖ξ‖ ^ 2)⁻¹ : ℝ) : ℂ) * unitaryFourierReal m F ξ + -unitaryFourierReal m F ξ
      = ((((1 + ‖ξ‖ ^ 2)⁻¹ - 1 : ℝ)) : ℂ) * unitaryFourierReal m F ξ := by push_cast; ring
    _ = (-((‖ξ‖ ^ 2 / (1 + ‖ξ‖ ^ 2) : ℝ) : ℂ)) * unitaryFourierReal m F ξ := by
        rw [halg, Complex.ofReal_neg]

/-- Plancherel pairing $\int (F + h) F = \int |\widehat{F}(\xi)|^2 / (1 + \|\xi\|^2)\,d\xi$
for `h = helmholtzCorrectorSchwartz F`. -/
theorem integral_add_helmholtzCorrectorSchwartz_mul_self {m : ℕ}
    (F : 𝓢(EuclideanSpace ℝ (Fin m), ℝ)) :
    (∫ z, (F z + helmholtzCorrectorSchwartz F z) * F z) =
      ∫ ξ, ‖unitaryFourierReal m F ξ‖ ^ 2 / (1 + ‖ξ‖ ^ 2) := by
  have hsum : (fun z ↦ (F z + helmholtzCorrectorSchwartz F z) * F z) =
      fun z ↦ helmholtzInvSchwartz F z * F z := by ext z; simp [helmholtzCorrectorSchwartz_apply]
  rw [hsum, integral_mul_eq_re_unitaryFourierReal m (helmholtzInvSchwartz F) F]
  refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only; rw [unitaryFourierReal_helmholtzInvSchwartz, mul_assoc, Complex.re_ofReal_mul,
    RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re,
    inv_mul_eq_div]

/-! ### 2. Section 4 Fourier-Domain 3D Critical ZK Equation and Integrating Factor -/

private lemma contDiff_one_critNonlinearity3D : ContDiff ℝ 1 critNonlinearity3D := by
  rw [funext critNonlinearity3D_def]
  exact (contDiff_norm_rpow (E := ℝ) (by norm_num : (1 : ℝ) < 4 / 3)).mul contDiff_id

private lemma norm_deriv_critNonlinearity3D_le (u : ℝ) :
    ‖deriv critNonlinearity3D u‖ ≤ (7 / 3 : ℝ) * |u| ^ (4 / 3 : ℝ) := by
  have hd : HasDerivAt critNonlinearity3D
      ((4 / 3 : ℝ) * |u| ^ ((4 / 3 : ℝ) - 2) * u * u + |u| ^ (4 / 3 : ℝ) * 1) u := by
    rw [funext critNonlinearity3D_def]
    exact (hasDerivAt_abs_rpow u (by norm_num : (1 : ℝ) < 4 / 3)).mul (hasDerivAt_id' u)
  rw [hd.deriv, mul_one]
  rcases eq_or_ne u 0 with rfl | hu
  · simp [Real.zero_rpow (by norm_num : (4 / 3 : ℝ) ≠ 0)]
  · have hpow : |u| ^ ((4 / 3 : ℝ) - 2) * (u * u) = |u| ^ (4 / 3 : ℝ) := by
      rw [← sq, ← sq_abs, ← Real.rpow_natCast |u| 2, ← Real.rpow_add (abs_pos.mpr hu)]; norm_num
    have hval : (4 / 3 : ℝ) * |u| ^ ((4 / 3 : ℝ) - 2) * u * u + |u| ^ (4 / 3 : ℝ) =
        (7 / 3 : ℝ) * |u| ^ (4 / 3 : ℝ) := by linear_combination (4 / 3 : ℝ) * hpow
    rw [hval, Real.norm_of_nonneg (by positivity)]

private lemma integrable_critNonlinearity3D_comp_schwartz
    (φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) :
    Integrable (fun x ↦ critNonlinearity3D (φ x)) volume := by
  refine (φ.integrable.norm.const_mul ((SchwartzMap.seminorm ℝ 0 0 φ) ^ (4 / 3 : ℝ))).mono'
    (contDiff_one_critNonlinearity3D.continuous.comp φ.continuous).aestronglyMeasurable
    (Eventually.of_forall fun x ↦ ?_)
  rw [critNonlinearity3D_def, Real.norm_eq_abs, abs_mul,
    abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), ← Real.norm_eq_abs (φ x)]
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow (norm_nonneg _) (φ.norm_le_seminorm ℝ x) (by positivity)) (norm_nonneg _)

private lemma integrable_fderiv_critNonlinearity3D_comp_schwartz
    (φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) :
    Integrable (fderiv ℝ fun x ↦ (critNonlinearity3D (φ x) : ℂ)) volume := by
  set M := SchwartzMap.seminorm ℝ 0 0 φ
  have hc1 : ContDiff ℝ 1 (fun x ↦ (critNonlinearity3D (φ x) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp (contDiff_one_critNonlinearity3D.comp (φ.smooth 1))
  refine ((SchwartzMap.fderivCLM ℝ (EuclideanSpace ℝ (Fin 3)) ℝ φ).integrable.norm.const_mul
      ((7 / 3 : ℝ) * M ^ (4 / 3 : ℝ))).mono'
    (hc1.continuous_fderiv one_ne_zero).aestronglyMeasurable (Eventually.of_forall fun x ↦ ?_)
  have hd_nl := (contDiff_one_critNonlinearity3D.differentiable one_ne_zero (φ x)).hasDerivAt
  have hdf : HasFDerivAt (fun y ↦ (critNonlinearity3D (φ y) : ℂ))
      (Complex.ofRealCLM.comp ((deriv critNonlinearity3D (φ x)) •
        fderiv ℝ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x)) x :=
    Complex.ofRealCLM.hasFDerivAt.comp x
      ((hd_nl.comp_hasFDerivAt x φ.differentiableAt.hasFDerivAt).congr_fderiv (by ext v; simp))
  rw [hdf.fderiv, SchwartzMap.fderivCLM_apply]
  have hop : ‖Complex.ofRealCLM.comp ((deriv critNonlinearity3D (φ x)) •
      fderiv ℝ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x)‖ ≤
      ‖deriv critNonlinearity3D (φ x)‖ * ‖fderiv ℝ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x‖ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply, smul_apply, smul_eq_mul,
      Complex.norm_real, norm_mul]
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
      ((fderiv ℝ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x).le_opNorm v) (norm_nonneg _)
  refine hop.trans (mul_le_mul_of_nonneg_right ((norm_deriv_critNonlinearity3D_le (φ x)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _)
      (by simpa [Real.norm_eq_abs] using φ.norm_le_seminorm ℝ x) (by positivity))
      (by positivity))) (norm_nonneg _))

private lemma unitaryFourierReal_fderiv_critNonlinearity3D
    (φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) (v k : EuclideanSpace ℝ (Fin 3)) :
    unitaryFourierReal 3 (fun x ↦ fderiv ℝ (fun z ↦ critNonlinearity3D (φ z)) x v) k =
      Complex.I * (⟪k, v⟫_ℝ : ℂ) * unitaryFourierReal 3 (fun x ↦ critNonlinearity3D (φ x)) k := by
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ critNonlinearity3D (φ z)
  let gc : EuclideanSpace ℝ (Fin 3) → ℂ := fun z ↦ (g z : ℂ)
  have hgc_int : Integrable gc volume :=
    Complex.ofRealCLM.integrable_comp (integrable_critNonlinearity3D_comp_schwartz φ)
  have hgc_diff : Differentiable ℝ gc := (Complex.ofRealCLM.contDiff.comp
    (contDiff_one_critNonlinearity3D.comp (φ.smooth 1))).differentiable one_ne_zero
  have hgc_fderiv_int : Integrable (fderiv ℝ gc) volume :=
    integrable_fderiv_critNonlinearity3D_comp_schwartz φ
  have hpt : (fun x ↦ ((fderiv ℝ g x v : ℝ) : ℂ)) = fun x ↦ fderiv ℝ gc x v := funext fun x ↦ by
    have hg_diff : DifferentiableAt ℝ g x :=
      ((contDiff_one_critNonlinearity3D.comp (φ.smooth 1)).differentiable one_ne_zero) x
    rw [show gc = Complex.ofRealCLM ∘ g from rfl,
      (Complex.ofRealCLM.hasFDerivAt.comp x hg_diff.hasFDerivAt).fderiv]; rfl
  have hf_eval := congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ ↦ L v)
    (congrFun (Real.fourier_fderiv hgc_int hgc_diff hgc_fderiv_int) ((2 * Real.pi)⁻¹ • k))
  rw [Real.fourier_continuousLinearMap_apply hgc_fderiv_int] at hf_eval
  rw [unitaryFourierReal_eq_fourier, hpt,
    show 𝓕 (fun x ↦ fderiv ℝ gc x v) ((2 * Real.pi)⁻¹ • k) =
      (VectorFourier.fourierSMulRight (-innerSL ℝ) (𝓕 gc) ((2 * Real.pi)⁻¹ • k)) v from hf_eval,
    unitaryFourierReal_eq_fourier]
  simp only [VectorFourier.fourierSMulRight_apply, neg_apply, innerSL_apply_apply ℝ]
  rw [inner_smul_left, RCLike.conj_to_real, Complex.real_smul, smul_eq_mul]
  have hcancel : (2 * Real.pi) * ((2 * Real.pi)⁻¹ * ⟪k, v⟫_ℝ) = ⟪k, v⟫_ℝ :=
    mul_inv_cancel_left₀ Real.two_pi_pos.ne' _
  calc (((2 * Real.pi) ^ (-((3 : ℕ) : ℝ) / 2) : ℝ) : ℂ) *
        (-(2 * ↑Real.pi * Complex.I) * (↑(-((2 * Real.pi)⁻¹ * ⟪k, v⟫_ℝ)) *
          𝓕 gc ((2 * Real.pi)⁻¹ • k)))
      = Complex.I * (((2 * Real.pi) * ((2 * Real.pi)⁻¹ * ⟪k, v⟫_ℝ) : ℝ) : ℂ) *
          ((((2 * Real.pi) ^ (-((3 : ℕ) : ℝ) / 2) : ℝ) : ℂ) * 𝓕 gc ((2 * Real.pi)⁻¹ • k)) := by
        push_cast; ring
    _ = Complex.I * (⟪k, v⟫_ℝ : ℂ) *
          ((((2 * Real.pi) ^ (-((3 : ℕ) : ℝ) / 2) : ℝ) : ℂ) * 𝓕 gc ((2 * Real.pi)⁻¹ • k)) := by
        rw [hcancel]

/-- **3D Critical ZK Spatial Symbol Identity**: for every $\varphi \in \mathcal{S}(\mathbb{R}^3,
\mathbb{R})$ and $k \in \mathbb{R}^3$,
$\widehat{\partial_{x_1}(\Delta\varphi + |\varphi|^{4/3}\varphi)}(k) =
-i k_1 ((k_1^2 + k_2^2 + k_3^2)\widehat{\varphi}(k) - \widehat{|\varphi|^{4/3}\varphi}(k))$. -/
theorem unitaryFourierReal_zkSpatialOp3D
    (φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) (k : EuclideanSpace ℝ (Fin 3)) :
    unitaryFourierReal 3 (zkSpatialOp 3 (by decide) critNonlinearity3D φ) k =
      -Complex.I * (k 0 : ℂ) *
        ((((k 0) ^ 2 + (k 1) ^ 2 + (k 2) ^ 2 : ℝ) : ℂ) * unitaryFourierReal 3 φ k -
          unitaryFourierReal 3 (fun x ↦ critNonlinearity3D (φ x)) k) := by
  let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  let g : EuclideanSpace ℝ (Fin 3) → ℝ := fun z ↦ critNonlinearity3D (φ z)
  let lapφ : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ) := Δ φ
  have hsplit : zkSpatialOp 3 (by decide) critNonlinearity3D φ =
      fun x ↦ ((∂_{e₀} lapφ : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) x) + fderiv ℝ g x e₀ :=
    funext fun x ↦ by
      rw [zkSpatialOp_apply]
      have hlap_eq : (fun z ↦ Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) z) = ⇑lapφ :=
        funext fun z ↦ (SchwartzMap.laplacian_apply φ z).symm
      have hg_diff : DifferentiableAt ℝ g x :=
        ((contDiff_one_critNonlinearity3D.comp (φ.smooth 1)).differentiable one_ne_zero) x
      change fderiv ℝ ((fun z ↦ Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) z) + g) x e₀ = _
      rw [hlap_eq, fderiv_add lapφ.differentiableAt hg_diff, add_apply,
        SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have hd_nonlin_int : Integrable (fun x ↦ fderiv ℝ g x e₀) volume := by
    have hre : (fun x ↦ fderiv ℝ g x e₀) =
        fun x ↦ Complex.reCLM ((fderiv ℝ fun z ↦ (g z : ℂ)) x e₀) := funext fun x ↦ by
      have hg_diff : DifferentiableAt ℝ g x :=
        ((contDiff_one_critNonlinearity3D.comp (φ.smooth 1)).differentiable one_ne_zero) x
      rw [show (fun z ↦ (g z : ℂ)) = Complex.ofRealCLM ∘ g from rfl,
        (Complex.ofRealCLM.hasFDerivAt.comp x hg_diff.hasFDerivAt).fderiv]; rfl
    rw [hre]
    exact Complex.reCLM.integrable_comp ((ContinuousLinearMap.apply ℝ ℂ e₀).integrable_comp
      (integrable_fderiv_critNonlinearity3D_comp_schwartz φ))
  have hinner : ⟪k, e₀⟫_ℝ = k 0 := by rw [PiLp.inner_apply]; simp [e₀]
  have hnorm : ‖k‖ ^ 2 = (k 0) ^ 2 + (k 1) ^ 2 + (k 2) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]; simp [Real.norm_eq_abs, sq_abs, add_assoc]
  rw [hsplit, unitaryFourierReal_add_of_integrable
      (∂_{e₀} lapφ : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)).integrable hd_nonlin_int,
    unitaryFourierReal_lineDerivOp, show (⇑lapφ : EuclideanSpace ℝ (Fin 3) → ℝ) =
      fun x ↦ Δ (φ : EuclideanSpace ℝ (Fin 3) → ℝ) x from
        funext fun x ↦ SchwartzMap.laplacian_apply φ x,
    unitaryFourierReal_laplacian, unitaryFourierReal_fderiv_critNonlinearity3D, hinner, hnorm]
  ring

/-- **Fourier-Domain 3D Critical ZK Equation**:
$\partial_t \widehat{u}(k, t) = i k_x \bigl[(k_x^2 + k_y^2 + k_z^2)\widehat{u}(k, t) -
\widehat{|u|^{4/3} u}(k, t)\bigr]$. -/
theorem hasDerivAt_unitaryFourierReal_zk3D
    {u : ℝ → 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)} {u_t : EuclideanSpace ℝ (Fin 3) → ℝ}
    {k : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hdt : HasDerivAt (fun τ ↦ unitaryFourierReal 3 (u τ) k) (unitaryFourierReal 3 u_t k) t)
    (hpde : ∀ x, u_t x + zkSpatialOp 3 (by decide) critNonlinearity3D (u t) x = 0) :
    HasDerivAt (fun τ ↦ unitaryFourierReal 3 (u τ) k)
      (Complex.I * (k 0 : ℂ) *
        ((((k 0) ^ 2 + (k 1) ^ 2 + (k 2) ^ 2 : ℝ) : ℂ) * unitaryFourierReal 3 (u t) k -
          unitaryFourierReal 3 (fun x ↦ critNonlinearity3D (u t x)) k)) t := by
  refine hdt.congr_deriv ?_
  rw [show u_t = -zkSpatialOp 3 (by decide) critNonlinearity3D (u t) from
    funext fun x ↦ eq_neg_of_add_eq_zero_left (hpde x),
    unitaryFourierReal_neg, unitaryFourierReal_zkSpatialOp3D]; ring

/-- Pointwise `deriv` form of `\label{ZK-fourier}`. -/
theorem deriv_unitaryFourierReal_zk3D
    {u : ℝ → 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)} {u_t : EuclideanSpace ℝ (Fin 3) → ℝ}
    {k : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hdt : HasDerivAt (fun τ ↦ unitaryFourierReal 3 (u τ) k) (unitaryFourierReal 3 u_t k) t)
    (hpde : ∀ x, u_t x + zkSpatialOp 3 (by decide) critNonlinearity3D (u t) x = 0) :
    deriv (fun τ ↦ unitaryFourierReal 3 (u τ) k) t =
      Complex.I * (k 0 : ℂ) *
        ((((k 0) ^ 2 + (k 1) ^ 2 + (k 2) ^ 2 : ℝ) : ℂ) * unitaryFourierReal 3 (u t) k -
          unitaryFourierReal 3 (fun x ↦ critNonlinearity3D (u t x)) k) :=
  (hasDerivAt_unitaryFourierReal_zk3D hdt hpde).deriv

/-- **3D Critical ZK Integrating-Factor ODE Identity**:
$\frac{d}{dt}\bigl(e^{-i k_x (k_x^2 + k_y^2 + k_z^2) t} \widehat{u}(k, t)\bigr) =
-i k_x e^{-i k_x (k_x^2 + k_y^2 + k_z^2) t} \widehat{|u|^{4/3} u}(k, t)$. -/
theorem hasDerivAt_zkIntegratingFactor3D
    {u : ℝ → 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)} {u_t : EuclideanSpace ℝ (Fin 3) → ℝ}
    {k : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hdt : HasDerivAt (fun τ ↦ unitaryFourierReal 3 (u τ) k) (unitaryFourierReal 3 u_t k) t)
    (hpde : ∀ x, u_t x + zkSpatialOp 3 (by decide) critNonlinearity3D (u t) x = 0) :
    let phase : ℂ := -Complex.I * (k 0 : ℂ) * (((k 0) ^ 2 + (k 1) ^ 2 + (k 2) ^ 2 : ℝ) : ℂ)
    HasDerivAt (fun τ : ℝ ↦ Complex.exp (phase * (τ : ℂ)) * unitaryFourierReal 3 (u τ) k)
      (-Complex.I * (k 0 : ℂ) * Complex.exp (phase * (t : ℂ)) *
        unitaryFourierReal 3 (fun x ↦ critNonlinearity3D (u t x)) k) t := by
  intro phase
  have hexp : HasDerivAt (fun τ : ℝ ↦ Complex.exp (phase * (τ : ℂ)))
      (Complex.exp (phase * (t : ℂ)) * phase) t :=
    (Complex.hasDerivAt_exp (phase * (t : ℂ))).comp t
      (by simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul phase)
  refine (hexp.mul (hasDerivAt_unitaryFourierReal_zk3D hdt hpde)).congr_deriv ?_
  dsimp only [phase]; ring

/-- Pointwise `deriv` form of the integrating-factor identity `\label{ZKIF}`. -/
theorem deriv_zkIntegratingFactor3D
    {u : ℝ → 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)} {u_t : EuclideanSpace ℝ (Fin 3) → ℝ}
    {k : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hdt : HasDerivAt (fun τ ↦ unitaryFourierReal 3 (u τ) k) (unitaryFourierReal 3 u_t k) t)
    (hpde : ∀ x, u_t x + zkSpatialOp 3 (by decide) critNonlinearity3D (u t) x = 0) :
    let phase : ℂ := -Complex.I * (k 0 : ℂ) * (((k 0) ^ 2 + (k 1) ^ 2 + (k 2) ^ 2 : ℝ) : ℂ)
    deriv (fun τ : ℝ ↦ Complex.exp (phase * (τ : ℂ)) * unitaryFourierReal 3 (u τ) k) t =
      -Complex.I * (k 0 : ℂ) * Complex.exp (phase * (t : ℂ)) *
        unitaryFourierReal 3 (fun x ↦ critNonlinearity3D (u t x)) k :=
  (hasDerivAt_zkIntegratingFactor3D hdt hpde).deriv

/-- Time derivative of the unitary Fourier transform along a rigid $x_1$-traveling Schwartz profile
$u(\tau, x) = \Phi(x - c \tau e_1)$. -/
theorem hasDerivAt_unitaryFourierReal_travelingSchwartz3D
    (Φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) (c : ℝ) (k : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let u : ℝ → 𝓢(EuclideanSpace ℝ (Fin 3), ℝ) :=
      fun τ ↦ SchwartzMap.compSubConstCLM ℝ ((c * τ) • e₀) Φ
    HasDerivAt (fun τ ↦ unitaryFourierReal 3 (u τ) k)
      (unitaryFourierReal 3
        (fun x ↦ -c * ((∂_{e₀} (u t) : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) x)) k) t := by
  intro e₀ u
  have hinner : ⟪e₀, k⟫_ℝ = k 0 := by rw [PiLp.inner_apply]; simp [e₀]
  have hshift : ∀ τ : ℝ, unitaryFourierReal 3 (u τ) k =
      Complex.exp (-Complex.I * (c * k 0 * τ : ℂ)) * unitaryFourierReal 3 Φ k := fun τ ↦ by
    rw [unitaryFourierReal_apply, unitaryFourier_apply, unitaryFourierReal_apply,
      unitaryFourier_apply]
    have hcov := integral_sub_right_eq_self (μ := (volume : Measure (EuclideanSpace ℝ (Fin 3))))
      (fun y : EuclideanSpace ℝ (Fin 3) ↦
        Complex.exp (-Complex.I * (⟪y + (c * τ) • e₀, k⟫_ℝ : ℂ)) * (Φ y : ℂ)) ((c * τ) • e₀)
    have hlhs : (∫ x, Complex.exp (-Complex.I * (⟪x, k⟫_ℝ : ℂ)) * ((u τ x : ℝ) : ℂ)) =
        ∫ x, Complex.exp (-Complex.I * (⟪x - (c * τ) • e₀ + (c * τ) • e₀, k⟫_ℝ : ℂ)) *
          (Φ (x - (c * τ) • e₀) : ℂ) :=
      integral_congr_ae (Eventually.of_forall fun x ↦ by
        simp [u, SchwartzMap.compSubConstCLM_apply])
    have hrhs : (∫ y, Complex.exp (-Complex.I * (⟪y + (c * τ) • e₀, k⟫_ℝ : ℂ)) * (Φ y : ℂ)) =
        Complex.exp (-Complex.I * (c * k 0 * τ : ℂ)) *
          ∫ y, Complex.exp (-Complex.I * (⟪y, k⟫_ℝ : ℂ)) * (Φ y : ℂ) := by
      rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only
      have hi : (⟪y + (c * τ) • e₀, k⟫_ℝ : ℂ) = (⟪y, k⟫_ℝ : ℂ) + c * τ * k 0 := by
        rw [inner_add_left, inner_smul_left, RCLike.conj_to_real, hinner]; push_cast; ring
      rw [show Complex.exp (-Complex.I * (⟪y + (c * τ) • e₀, k⟫_ℝ : ℂ)) =
        Complex.exp (-Complex.I * (c * k 0 * τ : ℂ)) *
          Complex.exp (-Complex.I * (⟪y, k⟫_ℝ : ℂ)) by rw [← Complex.exp_add, hi]; congr 1; ring,
        mul_assoc]
    rw [hlhs, hcov, hrhs]; ring
  have hexp : HasDerivAt
      (fun τ : ℝ ↦ Complex.exp (-Complex.I * (c * k 0 * τ : ℂ)) * unitaryFourierReal 3 Φ k)
      ((Complex.exp (-Complex.I * (c * k 0 * t : ℂ)) * (-Complex.I * (c * k 0 : ℂ))) *
        unitaryFourierReal 3 Φ k) t :=
    (((Complex.hasDerivAt_exp _).comp t (by simpa [mul_assoc] using
      (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul (-Complex.I * (c * k 0 : ℂ)))).mul_const _)
  rw [funext hshift]; refine hexp.congr_deriv ?_
  have hinner' : ⟪k, e₀⟫_ℝ = k 0 := by rw [real_inner_comm, hinner]
  rw [unitaryFourierReal_const_mul, unitaryFourierReal_lineDerivOp, hshift t, hinner']
  push_cast; ring

/-- Concrete instantiation of `\label{ZKIF}` for any Schwartz solitary-wave profile
$\Phi \in \mathcal{S}(\mathbb{R}^3, \mathbb{R})$ solving $-c \Phi + \Delta \Phi + |\Phi|^{4/3}\Phi =
0$. -/
theorem hasDerivAt_zkIntegratingFactor3D_travelingSoliton
    {Φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)} {c : ℝ}
    (hsol : ∀ y, -c * Φ y + Δ (Φ : EuclideanSpace ℝ (Fin 3) → ℝ) y +
      critNonlinearity3D (Φ y) = 0)
    (k : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    let e₀ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let u : ℝ → 𝓢(EuclideanSpace ℝ (Fin 3), ℝ) :=
      fun τ ↦ SchwartzMap.compSubConstCLM ℝ ((c * τ) • e₀) Φ
    let phase : ℂ := -Complex.I * (k 0 : ℂ) * (((k 0) ^ 2 + (k 1) ^ 2 + (k 2) ^ 2 : ℝ) : ℂ)
    HasDerivAt (fun τ : ℝ ↦ Complex.exp (phase * (τ : ℂ)) * unitaryFourierReal 3 (u τ) k)
      (-Complex.I * (k 0 : ℂ) * Complex.exp (phase * (t : ℂ)) *
        unitaryFourierReal 3 (fun x ↦ critNonlinearity3D (u t x)) k) t := by
  intro e₀ u phase
  refine hasDerivAt_zkIntegratingFactor3D
    (hasDerivAt_unitaryFourierReal_travelingSchwartz3D Φ c k t) (fun x ↦ ?_)
  have hfun : (fun z : EuclideanSpace ℝ (Fin 3) ↦
      Δ (u t : EuclideanSpace ℝ (Fin 3) → ℝ) z + critNonlinearity3D (u t z)) =
      fun z ↦ c * u t z := funext fun z ↦ by
    have hcoe_u : (u t : EuclideanSpace ℝ (Fin 3) → ℝ) = fun y ↦ Φ (y + -((c * t) • e₀)) :=
      funext fun y ↦ by simp [u, SchwartzMap.compSubConstCLM_apply, sub_eq_add_neg]
    have hlap : Δ (u t : EuclideanSpace ℝ (Fin 3) → ℝ) z =
        Δ (Φ : EuclideanSpace ℝ (Fin 3) → ℝ) (z - (c * t) • e₀) := by
      rw [hcoe_u,
        congrFun (TauCeti.laplacian_comp_add_right (Φ : EuclideanSpace ℝ (Fin 3) → ℝ)
          (-((c * t) • e₀))) z, ← sub_eq_add_neg]
    have hy := hsol (z - (c * t) • e₀)
    simp only [u, SchwartzMap.compSubConstCLM_apply] at hlap ⊢; linarith
  have he0 : (EuclideanSpace.single ⟨0, by decide⟩ (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) = e₀ := rfl
  rw [zkSpatialOp_apply, he0, hfun, fderiv_const_mul (u t).differentiableAt, smul_apply,
    smul_eq_mul, ← SchwartzMap.lineDerivOp_apply_eq_fderiv e₀ (u t) x]; dsimp only [u]; ring

/-- Unconditional concrete instantiation of `\label{ZKIF}` on the zero Schwartz trajectory. -/
theorem hasDerivAt_zkIntegratingFactor3D_zero
    (k : EuclideanSpace ℝ (Fin 3)) (t : ℝ) :
    let u : ℝ → 𝓢(EuclideanSpace ℝ (Fin 3), ℝ) := fun _ ↦ 0
    let phase : ℂ := -Complex.I * (k 0 : ℂ) * (((k 0) ^ 2 + (k 1) ^ 2 + (k 2) ^ 2 : ℝ) : ℂ)
    HasDerivAt (fun τ : ℝ ↦ Complex.exp (phase * (τ : ℂ)) * unitaryFourierReal 3 (u τ) k)
      (-Complex.I * (k 0 : ℂ) * Complex.exp (phase * (t : ℂ)) *
        unitaryFourierReal 3 (fun x ↦ critNonlinearity3D (u t x)) k) t := by
  simpa using hasDerivAt_zkIntegratingFactor3D_travelingSoliton
    (Φ := (0 : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ))) (c := 1)
    (fun y ↦ by
      rw [← SchwartzMap.laplacian_apply (0 : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) y,
        show (Δ (0 : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) = 0 from
          (LineDeriv.laplacianCLM ℝ (EuclideanSpace ℝ (Fin 3))
            𝓢(EuclideanSpace ℝ (Fin 3), ℝ)).map_zero]; simp) k t

/-! ### 3. Coordinate Splitting and Fourier Projection-Slice Theorem -/

/-- Prepends a first real coordinate $y_1$ to a transverse vector $z \in \mathbb{R}^m$. -/
def consVec {m : ℕ} (y₁ : ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    EuclideanSpace ℝ (Fin (m + 1)) := WithLp.toLp 2 (Fin.cons y₁ z.ofLp)
/-- Unfolding equation for `consVec`. -/
theorem consVec_def {m : ℕ} (y₁ : ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    consVec y₁ z = WithLp.toLp 2 (Fin.cons y₁ z.ofLp) := by rfl
/-- Zeroth coordinate of `consVec y₁ z`. -/
@[simp, grind =] theorem consVec_zero {m : ℕ} (y₁ : ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    consVec y₁ z 0 = y₁ := by rfl
/-- Successor coordinates of `consVec y₁ z`. -/
@[simp, grind =] theorem consVec_succ {m : ℕ} (y₁ : ℝ) (z : EuclideanSpace ℝ (Fin m)) (i : Fin m) :
    consVec y₁ z i.succ = z i := by rfl

/-- Extracts the transverse tail $(y_2, \dots, y_{m+1}) \in \mathbb{R}^m$ of $y \in
\mathbb{R}^{m+1}$. -/
def tailVec {m : ℕ} (y : EuclideanSpace ℝ (Fin (m + 1))) : EuclideanSpace ℝ (Fin m) :=
  WithLp.toLp 2 (fun i ↦ y i.succ)
/-- Unfolding equation for `tailVec`. -/
theorem tailVec_def {m : ℕ} (y : EuclideanSpace ℝ (Fin (m + 1))) :
    tailVec y = WithLp.toLp 2 (fun i ↦ y i.succ) := by rfl
/-- Coordinate evaluation of `tailVec`. -/
@[simp, grind =] theorem tailVec_apply {m : ℕ} (y : EuclideanSpace ℝ (Fin (m + 1))) (i : Fin m) :
    tailVec y i = y i.succ := by rfl
/-- Left inverse `tailVec (consVec y₁ z) = z`. -/
@[simp, grind =] theorem tailVec_consVec {m : ℕ} (y₁ : ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    tailVec (consVec y₁ z) = z := by ext i; simp
/-- Right inverse `consVec (y 0) (tailVec y) = y`. -/
@[simp, grind =] theorem consVec_head_tail {m : ℕ} (y : EuclideanSpace ℝ (Fin (m + 1))) :
    consVec (y 0) (tailVec y) = y := by ext i; refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp

/-- Squared Euclidean norm of `consVec y₁ z`. -/
@[simp, grind =] theorem norm_consVec_sq {m : ℕ} (y₁ : ℝ) (z : EuclideanSpace ℝ (Fin m)) :
    ‖consVec y₁ z‖ ^ 2 = y₁ ^ 2 + ‖z‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]
  simp [Real.norm_eq_abs, sq_abs]

/-- Real inner product of two `consVec` vectors. -/
@[simp, grind =] theorem inner_consVec {m : ℕ} (x₁ y₁ : ℝ) (z w : EuclideanSpace ℝ (Fin m)) :
    ⟪consVec x₁ z, consVec y₁ w⟫_ℝ = x₁ * y₁ + ⟪z, w⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_succ]; simp [mul_comm]

/-- Linear isometric coordinate splitting $\mathbb{R} \oplus_2 \mathbb{R}^m \simeq_{\ell i}
\mathbb{R}^{m+1}$. -/
def consVecLIE (m : ℕ) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (m + 1)) where
  toFun p := consVec (WithLp.ofLp p).1 (WithLp.ofLp p).2
  invFun y := WithLp.toLp 2 (y 0, tailVec y)
  map_add' p q := by
    ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [WithLp.ofLp_add, Prod.fst_add, PiLp.add_apply, consVec_zero]
    · simp only [WithLp.ofLp_add, Prod.snd_add, PiLp.add_apply, consVec_succ]
  map_smul' c p := by
    ext i; refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [WithLp.ofLp_smul, Prod.smul_fst, PiLp.smul_apply, consVec_zero, RingHom.id_apply]
    · simp only [WithLp.ofLp_smul, Prod.smul_snd, PiLp.smul_apply, consVec_succ, RingHom.id_apply]
  left_inv p := by apply WithLp.ofLp_injective 2; ext <;> simp
  right_inv y := consVec_head_tail y
  norm_map' p := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    change ‖consVec (WithLp.ofLp p).1 (WithLp.ofLp p).2‖ ^ 2 = ‖p‖ ^ 2
    rw [norm_consVec_sq, WithLp.prod_norm_sq_eq_of_L2, Real.norm_eq_abs, sq_abs]; rfl

/-- Unfolding equation for `consVecLIE`. -/
theorem consVecLIE_def (m : ℕ) (p : WithLp 2 (ℝ × EuclideanSpace ℝ (Fin m))) :
    consVecLIE m p = consVec (WithLp.ofLp p).1 (WithLp.ofLp p).2 := by rfl

private def consVecCLE (m : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin m)) ≃L[ℝ] EuclideanSpace ℝ (Fin (m + 1)) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin m))).symm.trans
    (consVecLIE m).toContinuousLinearEquiv

/-- Measurable coordinate-splitting equivalence $\mathbb{R} \times \mathbb{R}^m \simeq_{\mathrm{m}}
\mathbb{R}^{m+1}$ given by `(y₁, z) ↦ consVec y₁ z`. -/
def consVecMeasurableEquiv (m : ℕ) :
    (ℝ × EuclideanSpace ℝ (Fin m)) ≃ᵐ EuclideanSpace ℝ (Fin (m + 1)) :=
  (consVecCLE m).toHomeomorph.toMeasurableEquiv
/-- Unfolding equation for `consVecMeasurableEquiv`. -/
theorem consVecMeasurableEquiv_def (m : ℕ) :
    (consVecMeasurableEquiv m : ℝ × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1))) =
      fun p ↦ consVec p.1 p.2 := by rfl
/-- Forward evaluation of `consVecMeasurableEquiv`. -/
@[simp, grind =] theorem consVecMeasurableEquiv_apply {m : ℕ}
    (p : ℝ × EuclideanSpace ℝ (Fin m)) : consVecMeasurableEquiv m p = consVec p.1 p.2 := by rfl
/-- Inverse evaluation of `consVecMeasurableEquiv`. -/
@[simp, grind =] theorem consVecMeasurableEquiv_symm_apply {m : ℕ}
    (y : EuclideanSpace ℝ (Fin (m + 1))) :
    (consVecMeasurableEquiv m).symm y = (y 0, tailVec y) := by rfl

/-- Volume preservation of `consVecMeasurableEquiv` between product and Euclidean Lebesgue
measures. -/
theorem measurePreserving_consVecMeasurableEquiv (m : ℕ) :
    MeasurePreserving (consVecMeasurableEquiv m) volume volume := by
  have hcomp : (consVecMeasurableEquiv m :
      ℝ × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (m + 1))) =
      (consVecLIE m) ∘ WithLp.toLp 2 := rfl
  refine ⟨(consVecMeasurableEquiv m).measurable, ?_⟩
  rw [hcomp, ← Measure.map_map (consVecLIE m).continuous.measurable
    (WithLp.prod_continuous_toLp 2 ℝ (EuclideanSpace ℝ (Fin m))).measurable,
    (WithLp.volume_preserving_toLp ℝ (EuclideanSpace ℝ (Fin m))).map_eq,
    (consVecLIE m).measurePreserving.map_eq]

private def fourierZeroSliceSchwartz {m : ℕ} (G : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℝ)) :
    𝓢(EuclideanSpace ℝ (Fin m), ℂ) :=
  SchwartzMap.sliceRightCLM ℂ (0 : ℝ)
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (consVecCLE m)
      (𝓕 (realToComplexSchwartz (m + 1) G)))

private lemma fourierZeroSliceSchwartz_apply {m : ℕ} (G : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℝ))
    (ξ : EuclideanSpace ℝ (Fin m)) :
    fourierZeroSliceSchwartz G ξ = 𝓕 (fun y ↦ (G y : ℂ)) (consVec 0 ξ) := by
  rw [fourierZeroSliceSchwartz, SchwartzMap.sliceRightCLM_apply,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    show consVecCLE m (0, ξ) = consVec 0 ξ from rfl, SchwartzMap.fourier_coe]; rfl

/-- Schwartz projection $F(z) = \int_{\mathbb{R}} G(y_1, z)\,dy_1$ along the first coordinate axis.
Constructed via inverse Fourier transform of the hyperplane restriction $\widehat{G}(0, \cdot)$. -/
def projFirstSchwartz {m : ℕ} (G : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℝ)) :
    𝓢(EuclideanSpace ℝ (Fin m), ℝ) :=
  (𝓕⁻ (fourierZeroSliceSchwartz G)).postcompCLM Complex.reCLM
/-- Unfolding equation for `projFirstSchwartz`. -/
theorem projFirstSchwartz_def {m : ℕ} (G : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℝ)) :
    projFirstSchwartz G =
      (𝓕⁻ (SchwartzMap.sliceRightCLM ℂ (0 : ℝ)
        (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
          ((WithLp.prodContinuousLinearEquiv 2 ℝ ℝ (EuclideanSpace ℝ (Fin m))).symm.trans
            (consVecLIE m).toContinuousLinearEquiv)
          (𝓕 (G.postcompCLM Complex.ofRealCLM))))).postcompCLM Complex.reCLM := by rfl

private lemma fourier_projFirstIntegral_eq {m : ℕ}
    (G : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℝ)) :
    (Continuous fun z : EuclideanSpace ℝ (Fin m) ↦ ∫ y₁ : ℝ, (G (consVec y₁ z) : ℂ)) ∧
      Integrable (fun z : EuclideanSpace ℝ (Fin m) ↦ ∫ y₁ : ℝ, (G (consVec y₁ z) : ℂ)) volume ∧
      𝓕 (fun z : EuclideanSpace ℝ (Fin m) ↦ ∫ y₁ : ℝ, (G (consVec y₁ z) : ℂ)) =
        ⇑(fourierZeroSliceSchwartz G) := by
  let Gc : EuclideanSpace ℝ (Fin (m + 1)) → ℂ := fun y ↦ (G y : ℂ)
  have hint_prod : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦ Gc (consVec p.1 p.2))
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin m)))) := by
    change Integrable (Gc ∘ consVecMeasurableEquiv m) volume
    exact (measurePreserving_consVecMeasurableEquiv m).integrable_comp_emb
      (consVecMeasurableEquiv m).measurableEmbedding |>.mpr
        (Complex.ofRealCLM.integrable_comp G.integrable)
  set C : ℝ := SchwartzMap.seminorm ℝ 0 0 G + SchwartzMap.seminorm ℝ 2 0 G
  have hdom : ∀ (z : EuclideanSpace ℝ (Fin m)) (y₁ : ℝ),
      ‖(G (consVec y₁ z) : ℂ)‖ ≤ C * (1 + y₁ ^ 2)⁻¹ := fun z y₁ ↦ by
    have h0 := G.norm_le_seminorm ℝ (consVec y₁ z)
    have h2 := G.le_seminorm ℝ 2 0 (consVec y₁ z); rw [norm_iteratedFDeriv_zero] at h2
    have hy : y₁ ^ 2 ≤ ‖consVec y₁ z‖ ^ 2 := by rw [norm_consVec_sq]; linarith [sq_nonneg ‖z‖]
    rw [le_mul_inv_iff₀' (by positivity), Complex.norm_real]
    nlinarith [norm_nonneg (G (consVec y₁ z))]
  have hcont : Continuous fun z : EuclideanSpace ℝ (Fin m) ↦ ∫ y₁ : ℝ, (G (consVec y₁ z) : ℂ) :=
    MeasureTheory.continuous_of_dominated
      (fun z ↦ (Complex.continuous_ofReal.comp (G.continuous.comp ((consVecCLE m).continuous.comp
        (continuous_id.prodMk continuous_const)))).aestronglyMeasurable)
      (fun z ↦ Eventually.of_forall (hdom z)) (integrable_inv_one_add_sq.const_mul C)
      (Eventually.of_forall fun y₁ ↦ Complex.continuous_ofReal.comp (G.continuous.comp
        ((consVecCLE m).continuous.comp (continuous_const.prodMk continuous_id))))
  refine ⟨hcont, hint_prod.integral_prod_right, funext fun ξ ↦ ?_⟩
  rw [Real.fourier_eq, fourierZeroSliceSchwartz_apply, Real.fourier_eq,
    ← (measurePreserving_consVecMeasurableEquiv m).integral_comp
      (consVecMeasurableEquiv m).measurableEmbedding]
  change (∫ v : EuclideanSpace ℝ (Fin m), 𝐞 (-⟪v, ξ⟫_ℝ) • ∫ y₁ : ℝ, Gc (consVec y₁ v)) =
    ∫ p : ℝ × EuclideanSpace ℝ (Fin m),
      𝐞 (-⟪consVec p.1 p.2, consVec 0 ξ⟫_ℝ) • Gc (consVec p.1 p.2)
      ∂((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin m))))
  have hchar_int : Integrable (fun p : ℝ × EuclideanSpace ℝ (Fin m) ↦
      𝐞 (-⟪consVec p.1 p.2, consVec 0 ξ⟫_ℝ) • Gc (consVec p.1 p.2))
      ((volume : Measure ℝ).prod (volume : Measure (EuclideanSpace ℝ (Fin m)))) :=
    hint_prod.norm.mono' (((Real.continuous_fourierChar.comp (continuous_neg.comp
      ((consVecCLE m).continuous.inner continuous_const))).aestronglyMeasurable).smul
        hint_prod.aestronglyMeasurable) (Eventually.of_forall fun p ↦ by simp [Circle.norm_smul])
  rw [integral_prod_symm _ hchar_int]; refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  simp_rw [inner_consVec, mul_zero, zero_add, Circle.smul_def, smul_eq_mul]
  exact (integral_const_mul _ _).symm

/-- Pointwise evaluation `projFirstSchwartz G z = ∫ y₁ : ℝ, G (consVec y₁ z)`. -/
@[simp, grind =] theorem projFirstSchwartz_apply {m : ℕ}
    (G : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℝ)) (z : EuclideanSpace ℝ (Fin m)) :
    projFirstSchwartz G z = ∫ y₁ : ℝ, G (consVec y₁ z) := by
  obtain ⟨hcont, hint, hF⟩ := fourier_projFirstIntegral_eq G
  have hinv : 𝓕⁻ (fourierZeroSliceSchwartz G : EuclideanSpace ℝ (Fin m) → ℂ) z =
      ∫ y₁ : ℝ, (G (consVec y₁ z) : ℂ) := by
    rw [← hF]; exact congrFun (hcont.fourierInv_fourier_eq hint
      (by rw [hF]; exact (fourierZeroSliceSchwartz G).integrable)) z
  rw [projFirstSchwartz, SchwartzMap.postcompCLM_apply, SchwartzMap.fourierInv_coe, hinv,
    integral_complex_ofReal, Complex.reCLM_apply, Complex.ofReal_re]

/-- **Fourier Projection-Slice Theorem**:
$\widehat{\int_{\mathbb{R}} G(y_1, \cdot)\,dy_1}(\xi) = \sqrt{2\pi}\,\widehat{G}(0, \xi)$. -/
theorem unitaryFourierReal_projFirstSchwartz {m : ℕ}
    (G : 𝓢(EuclideanSpace ℝ (Fin (m + 1)), ℝ)) (ξ : EuclideanSpace ℝ (Fin m)) :
    unitaryFourierReal m (projFirstSchwartz G) ξ =
      (√(2 * Real.pi) : ℂ) * unitaryFourierReal (m + 1) G (consVec 0 ξ) := by
  obtain ⟨_, _, hF⟩ := fourier_projFirstIntegral_eq G
  have hcoe : (fun z ↦ (projFirstSchwartz G z : ℂ)) = fun z ↦ ∫ y₁ : ℝ, (G (consVec y₁ z) : ℂ) :=
    funext fun z ↦ by rw [projFirstSchwartz_apply, integral_complex_ofReal]
  have hcons_smul : consVec 0 ((2 * Real.pi)⁻¹ • ξ) = (2 * Real.pi)⁻¹ • consVec 0 ξ := by
    ext i; refine Fin.cases (by simp) (fun j ↦ by simp) i
  have hrpow : (2 * Real.pi) ^ (-(m : ℝ) / 2) =
      √(2 * Real.pi) * (2 * Real.pi) ^ (-((m + 1 : ℕ) : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.two_pi_pos]; congr 1; push_cast; ring
  rw [unitaryFourierReal_eq_fourier, hcoe, hF, fourierZeroSliceSchwartz_apply, hcons_smul,
    unitaryFourierReal_eq_fourier, hrpow, Complex.ofReal_mul, mul_assoc]

/-! ### 4. Spherical Character Integrals and Grafakos--Teschl Radial Fourier Transform -/

/-- **Two-dimensional circular character integral** (`line 412`):
$\int_0^{2\pi} e^{-i k r \cos\theta}\,d\theta = 2\pi J_0(k r)$. -/
theorem integral_exp_neg_I_mul_cos_two_pi (k r : ℝ) :
    (∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (-Complex.I * ((k * r * Real.cos θ : ℝ) : ℂ))) =
      (2 * Real.pi * Real.besselJ 0 (k * r) : ℂ) := by
  have h := Real.integral_exp_I_mul_cos_sub (-(k * r)) 0
  rw [Real.even_besselJ_zero (k * r)] at h
  refine (intervalIntegral.integral_congr fun θ _ ↦ ?_).trans h
  rw [sub_zero]; congr 1; push_cast; ring

/-- **Three-dimensional spherical character integral in polar angles** (`lines 353--355`):
$\int_0^{2\pi} \int_0^\pi e^{-i k r \cos\theta} \sin\theta\,d\theta\,d\varphi =
4\pi\,\mathrm{sinc}(k r)$. -/
theorem integral_exp_neg_I_mul_cos_sin_two_pi_pi (k r : ℝ) :
    (∫ _ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi,
        Complex.exp (-Complex.I * ((k * r * Real.cos θ : ℝ) : ℂ)) * (Real.sin θ : ℂ)) =
      (4 * Real.pi * Real.sinc (k * r) : ℂ) := by
  set a := k * r
  have dinner : (∫ θ in (0 : ℝ)..Real.pi,
      Complex.exp (-Complex.I * ((a * Real.cos θ : ℝ) : ℂ)) * (Real.sin θ : ℂ)) =
      (2 * Real.sinc a : ℂ) := by
    by_cases ha : a = 0
    · simp only [ha, zero_mul, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
        Real.sinc_zero]
      rw [intervalIntegral.integral_ofReal, integral_sin, Real.cos_zero, Real.cos_pi]; norm_num
    · have haC : Complex.I * (a : ℂ) ≠ 0 :=
        mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr ha)
      let P : ℝ → ℂ := fun θ ↦
        Complex.exp (-Complex.I * ((a * Real.cos θ : ℝ) : ℂ)) / (Complex.I * (a : ℂ))
      have hd : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
          HasDerivAt P (Complex.exp (-Complex.I * ((a * Real.cos θ : ℝ) : ℂ)) * (Real.sin θ : ℂ))
            θ := fun θ _ ↦ by
        have hc : HasDerivAt (fun u : ℝ ↦ ((a * Real.cos u : ℝ) : ℂ))
            ((a * -Real.sin θ : ℝ) : ℂ) θ :=
          Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt θ ((Real.hasDerivAt_cos θ).const_mul a)
        have harg := (hc.const_mul (-Complex.I)).congr_deriv (show -Complex.I *
          ((a * -Real.sin θ : ℝ) : ℂ) = Complex.I * (a : ℂ) * (Real.sin θ : ℂ) by push_cast; ring)
        exact (((Complex.hasDerivAt_exp _).comp θ harg).div_const
          (Complex.I * (a : ℂ))).congr_deriv
            (by field_simp [haC, Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr ha])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous _).intervalIntegrable _ _)]
      dsimp only [P]; rw [Real.cos_pi, Real.cos_zero, Real.sinc_of_ne_zero ha]
      have hsin : Complex.exp (-Complex.I * ((a * -1 : ℝ) : ℂ)) -
          Complex.exp (-Complex.I * ((a * 1 : ℝ) : ℂ)) = 2 * Complex.I * (Real.sin a : ℂ) := by
        rw [show -Complex.I * ((a * -1 : ℝ) : ℂ) = (a : ℂ) * Complex.I by push_cast; ring,
          show -Complex.I * ((a * 1 : ℝ) : ℂ) = (-(a : ℂ)) * Complex.I by push_cast; ring,
          Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg,
          Complex.ofReal_sin]
        ring
      rw [← sub_div, hsin]
      push_cast; field_simp [haC, Complex.I_ne_zero, Complex.ofReal_ne_zero.mpr ha]
  rw [dinner, intervalIntegral.integral_const, sub_zero, Complex.real_smul]; push_cast; ring

/-- Quotient form of the 3D polar-angle character integral when $k r \neq 0$ (`line 355`). -/
theorem integral_exp_neg_I_mul_cos_sin_two_pi_pi_of_ne_zero {k r : ℝ} (hkr : k * r ≠ 0) :
    (∫ _ in (0 : ℝ)..(2 * Real.pi), ∫ θ in (0 : ℝ)..Real.pi,
        Complex.exp (-Complex.I * ((k * r * Real.cos θ : ℝ) : ℂ)) * (Real.sin θ : ℂ)) =
      (4 * Real.pi * Real.sin (k * r) / (k * r) : ℂ) := by
  rw [integral_exp_neg_I_mul_cos_sin_two_pi_pi, Real.sinc_of_ne_zero hkr]; push_cast; ring

/-- **General-$d$ spherical character integral** ($d \ge 2$, $\eta \neq 0$, $r > 0$):
$\int_{\mathbb{S}^{d-1}} e^{-i \langle r\omega, \eta \rangle}\,d\sigma(\omega) =
(2\pi)^{d/2} (\|\eta\| r)^{1 - d/2} J_{d/2 - 1}(\|\eta\| r)$. -/
theorem integral_sphere_exp_inner_eq_besselJ {d : ℕ} (hd : 2 ≤ d)
    {η : EuclideanSpace ℝ (Fin d)} (hη : η ≠ 0) {r : ℝ} (hr : 0 < r) :
    ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        Complex.exp (-Complex.I * (⟪r • ω.1, η⟫_ℝ : ℂ))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere =
      (((2 * Real.pi) ^ ((d : ℝ) / 2) * (‖η‖ * r) ^ (1 - (d : ℝ) / 2) *
        Real.besselJ ((d : ℝ) / 2 - 1) (‖η‖ * r) : ℝ) : ℂ) := by
  have hrη : r • η ≠ 0 := smul_ne_zero hr.ne' hη
  have hnorm : ‖r • η‖ = ‖η‖ * r := by rw [norm_smul, Real.norm_of_nonneg hr.le, mul_comm]
  have h1 := MeasureTheory.integral_toSphere_cexp_neg_inner hd hrη
  have hcongr : ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
      Complex.exp (-Complex.I * (⟪r • ω.1, η⟫_ℝ : ℂ))
      ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere =
      ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        Complex.exp (-Complex.I * (⟪r • η, (ω : EuclideanSpace ℝ (Fin d))⟫_ℝ : ℂ))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere :=
    integral_congr_ae (Eventually.of_forall fun ω ↦ by
      dsimp only; rw [inner_smul_left, inner_smul_left, RCLike.conj_to_real, real_inner_comm])
  rw [hcongr, h1, hnorm, show -(((d : ℝ) - 2) / 2) = 1 - (d : ℝ) / 2 by ring,
    show ((d : ℝ) - 2) / 2 = (d : ℝ) / 2 - 1 by ring]

/-- Universal hypergeometric evaluation of the spherical character integral on
$\mathbb{S}^{d-1} \subset \mathbb{R}^d$ ($d \ge 2$) for all $\eta \in \mathbb{R}^d$ and $r \in
\mathbb{R}$. -/
theorem integral_sphere_exp_inner_eq_regularizedHGFun {d : ℕ} (hd : 2 ≤ d)
    (η : EuclideanSpace ℝ (Fin d)) (r : ℝ) :
    ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin d)) 1,
        Complex.exp (-Complex.I * (⟪r • ω.1, η⟫_ℝ : ℂ))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))).toSphere =
      (((2 * Real.pi) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (1 - (d : ℝ) / 2) *
        (Complex.regularizedHGFun 0 {(((d : ℝ) / 2 : ℝ) : ℂ)}
          (-((‖η‖ * r / 2) ^ 2) : ℝ)).re : ℝ) : ℂ) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hfin : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hfin]; omega)
  by_cases h0 : r • η = 0
  · have hzero : ∫ ω : sphere (0 : E) 1,
        Complex.exp (-Complex.I * (⟪r • ω.1, η⟫_ℝ : ℂ)) ∂(volume : Measure E).toSphere =
        ((2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) : ℝ) : ℂ) := by
      have hfn : (fun ω : sphere (0 : E) 1 ↦ Complex.exp (-Complex.I * (⟪r • ω.1, η⟫_ℝ : ℂ))) =
          fun _ ↦ (1 : ℂ) := funext fun ω ↦ by
        rcases smul_eq_zero.mp h0 with rfl | rfl <;> simp
      rw [hfn, integral_const, Measure.real, TauCeti.toSphere_volume_apply_univ, hfin,
        ENNReal.toReal_ofReal (by positivity), Complex.real_smul, mul_one]
    have hkr0 : ‖η‖ * r = 0 := by rcases smul_eq_zero.mp h0 with rfl | rfl <;> simp
    have hpow2 : (2 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (1 - (d : ℝ) / 2) = 2 := by
      rw [← Real.rpow_add two_pos, show (d : ℝ) / 2 + (1 - (d : ℝ) / 2) = 1 by ring, Real.rpow_one]
    rw [hzero, hkr0]; congr 1
    rw [show ((-(((0 : ℝ) / 2) ^ 2) : ℝ) : ℂ) = 0 by norm_num,
      Complex.regularizedHGFun_zero_singleton_ofReal_zero_re,
      Real.mul_rpow two_pos.le Real.pi_pos.le]
    calc 2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2)
        = ((2 : ℝ) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (1 - (d : ℝ) / 2)) *
            Real.pi ^ ((d : ℝ) / 2) * (Real.Gamma ((d : ℝ) / 2))⁻¹ := by
          rw [hpow2, div_eq_mul_inv]
      _ = (2 : ℝ) ^ ((d : ℝ) / 2) * Real.pi ^ ((d : ℝ) / 2) *
            (2 : ℝ) ^ (1 - (d : ℝ) / 2) * (Real.Gamma ((d : ℝ) / 2))⁻¹ := by ring
  · have hη : η ≠ 0 := right_ne_zero_of_smul h0
    have habs_pos : 0 < |r| := abs_pos.mpr (left_ne_zero_of_smul h0)
    have hnorm_v : ‖r • η‖ = ‖η‖ * |r| := by rw [norm_smul, Real.norm_eq_abs, mul_comm]
    have h1 := MeasureTheory.integral_toSphere_cexp_neg_inner hd h0
    have hcongr : ∫ ω : sphere (0 : E) 1,
        Complex.exp (-Complex.I * (⟪r • ω.1, η⟫_ℝ : ℂ)) ∂(volume : Measure E).toSphere =
        ∫ ω : sphere (0 : E) 1,
          Complex.exp (-Complex.I * (⟪r • η, (ω : E)⟫_ℝ : ℂ)) ∂(volume : Measure E).toSphere :=
      integral_congr_ae (Eventually.of_forall fun ω ↦ by
        dsimp only; rw [inner_smul_left, inner_smul_left, RCLike.conj_to_real, real_inner_comm])
    have hsq : (‖η‖ * |r| / 2) ^ 2 = (‖η‖ * r / 2) ^ 2 := by
      rw [div_pow, div_pow, mul_pow, mul_pow, sq_abs]
    rw [hcongr, h1, hnorm_v, Real.besselJ_eq_rpow_mul,
      show ((d : ℝ) - 2) / 2 + 1 = (d : ℝ) / 2 by ring, hsq]
    congr 1
    have hs : 0 < ‖η‖ * |r| := mul_pos (norm_pos_iff.mpr hη) habs_pos
    have hpow : (‖η‖ * |r|) ^ (-(((d : ℝ) - 2) / 2)) * (‖η‖ * |r| / 2) ^ (((d : ℝ) - 2) / 2) =
        (2 : ℝ) ^ (1 - (d : ℝ) / 2) := by
      rw [Real.div_rpow hs.le two_pos.le, ← mul_div_assoc, ← Real.rpow_add hs, neg_add_cancel,
        Real.rpow_zero, one_div, ← Real.rpow_neg two_pos.le]
      congr 1; ring
    linear_combination (2 * Real.pi) ^ ((d : ℝ) / 2) *
      (Complex.regularizedHGFun 0 {(((d : ℝ) / 2 : ℝ) : ℂ)} (-((‖η‖ * r / 2) ^ 2) : ℝ)).re * hpow

private lemma regularizedHGFun_three_halves_re (s : ℝ) :
    (2 : ℝ) ^ (1 - ((3 : ℕ) : ℝ) / 2) *
      (Complex.regularizedHGFun 0 {((((3 : ℕ) : ℝ) / 2 : ℝ) : ℂ)} (-((s / 2) ^ 2) : ℝ)).re =
      √(2 / Real.pi) * Real.sinc s := by
  let x : ℝ := |s|
  have hx_nn : 0 ≤ x := abs_nonneg s
  have hsinc : Real.sinc s = Real.sinc x := by
    dsimp [x]; rcases le_or_gt 0 s with hs | hs
    · rw [abs_of_nonneg hs]
    · rw [abs_of_neg hs, Real.sinc_neg]
  have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hs2 : √2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
  rw [show -((s / 2) ^ 2) = -((x / 2) ^ 2) by dsimp [x]; rw [div_pow, div_pow, sq_abs], hsinc,
    show (2 : ℝ) ^ (1 - ((3 : ℕ) : ℝ) / 2) = (√2)⁻¹ by
      rw [show 1 - ((3 : ℕ) : ℝ) / 2 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg two_pos.le,
        Real.sqrt_eq_rpow], Real.sqrt_div two_pos.le Real.pi]
  rcases hx_nn.eq_or_lt with hx0 | hx_pos
  · rw [← hx0, show ((-(((0 : ℝ) / 2) ^ 2) : ℝ) : ℂ) = 0 by norm_num, Real.sinc_zero, mul_one,
      show (((3 : ℕ) : ℝ) / 2 : ℝ) = (3 / 2 : ℝ) by norm_num,
      Complex.regularizedHGFun_zero_singleton_ofReal_zero_re,
      show (3 / 2 : ℝ) = (1 / 2 : ℝ) + 1 by ring, Real.Gamma_add_one (by norm_num),
      Real.Gamma_one_half_eq]
    field_simp [hpi, hs2]; rw [Real.sq_sqrt two_pos.le]
  · have hb1 := Real.besselJ_one_half hx_pos
    rw [Real.besselJ_eq_rpow_mul, show (1 / 2 : ℝ) + 1 = ((3 : ℕ) : ℝ) / 2 by norm_num,
      show (x / 2) ^ (1 / 2 : ℝ) = √x / √2 by rw [← Real.sqrt_eq_rpow, Real.sqrt_div hx_pos.le],
      show √(2 / (Real.pi * x)) = √2 / (√Real.pi * √x) by
        rw [Real.sqrt_div two_pos.le, Real.sqrt_mul Real.pi_pos.le]] at hb1
    have hxs : √x ≠ 0 := (Real.sqrt_pos.mpr hx_pos).ne'
    rw [Real.sinc_of_ne_zero hx_pos.ne']
    set H := (Complex.regularizedHGFun 0 {((((3 : ℕ) : ℝ) / 2 : ℝ) : ℂ)} (-((x / 2) ^ 2) : ℝ)).re
    have hH : H = (√2 * √2) * Real.sin x / (√Real.pi * (√x * √x)) := by
      field_simp [hpi, hs2, hxs] at hb1 ⊢; linarith
    rw [hH, Real.mul_self_sqrt two_pos.le, Real.mul_self_sqrt hx_pos.le]
    field_simp [hpi, hs2, hx_pos.ne']; rw [Real.sq_sqrt two_pos.le]

/-- **Three-dimensional spherical character integral on `Metric.sphere 0 1`** (`line 353`):
$\int_{\mathbb{S}^2} e^{-i \langle r\omega, \eta \rangle}\,d\sigma(\omega) =
4\pi\,\mathrm{sinc}(\|\eta\| r)$. -/
theorem integral_sphere_three_exp_inner_eq_sinc (η : EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    ∫ ω : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        Complex.exp (-Complex.I * (⟪r • ω.1, η⟫_ℝ : ℂ))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere =
      (4 * Real.pi * Real.sinc (‖η‖ * r) : ℂ) := by
  rw [integral_sphere_exp_inner_eq_regularizedHGFun (by decide) η r, mul_assoc,
    regularizedHGFun_three_halves_re]
  have hconst : (2 * Real.pi) ^ (((3 : ℕ) : ℝ) / 2) * √(2 / Real.pi) = 4 * Real.pi := by
    have hpi : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    rw [show ((3 : ℕ) : ℝ) / 2 = (1 : ℝ) + 1 / 2 by norm_num, Real.rpow_add Real.two_pi_pos,
      Real.rpow_one, ← Real.sqrt_eq_rpow, Real.sqrt_mul two_pos.le, Real.sqrt_div two_pos.le]
    field_simp [hpi]; rw [Real.sq_sqrt two_pos.le]; ring
  rw [← mul_assoc, hconst]; push_cast; rfl

/-- Smooth even radial Fourier--Bessel kernel
$K_d(k, r) = 2^{1 - d/2} \mathrm{Re}\,{}_0\tilde{F}_1(; d/2; -(k r / 2)^2)\,r^{d-1}$. -/
def radialFourierKernel (d : ℕ) (k r : ℝ) : ℝ :=
  (2 : ℝ) ^ (1 - (d : ℝ) / 2) *
    (Complex.regularizedHGFun 0 {(((d : ℝ) / 2 : ℝ) : ℂ)} (-((k * r / 2) ^ 2) : ℝ)).re *
    r ^ (d - 1)
/-- Unfolding equation for `radialFourierKernel`. -/
theorem radialFourierKernel_def (d : ℕ) (k r : ℝ) : radialFourierKernel d k r =
    (2 : ℝ) ^ (1 - (d : ℝ) / 2) *
      (Complex.regularizedHGFun 0 {(((d : ℝ) / 2 : ℝ) : ℂ)} (-((k * r / 2) ^ 2) : ℝ)).re *
      r ^ (d - 1) := by rfl
/-- Pointwise evaluation of `radialFourierKernel`. -/
@[simp, grind =] theorem radialFourierKernel_apply (d : ℕ) (k r : ℝ) : radialFourierKernel d k r =
    (2 : ℝ) ^ (1 - (d : ℝ) / 2) *
      (Complex.regularizedHGFun 0 {(((d : ℝ) / 2 : ℝ) : ℂ)} (-((k * r / 2) ^ 2) : ℝ)).re *
      r ^ (d - 1) := by rfl

/-- Evenness of `radialFourierKernel` in the radial frequency $k$. -/
theorem radialFourierKernel_neg_left (d : ℕ) (k r : ℝ) :
    radialFourierKernel d (-k) r = radialFourierKernel d k r := by
  rw [radialFourierKernel_apply, radialFourierKernel_apply,
    show (-k * r / 2) ^ 2 = (k * r / 2) ^ 2 by ring]

/-- Representation $K_d(k, r) = k^{1 - d/2} J_{d/2 - 1}(k r)\,r^{d/2}$ for $d \ge 2$, $k > 0$, and
$r > 0$. -/
theorem radialFourierKernel_eq_besselJ {d : ℕ} (hd : 2 ≤ d) {k r : ℝ} (hk : 0 < k) (hr : 0 < r) :
    radialFourierKernel d k r =
      k ^ (1 - (d : ℝ) / 2) * Real.besselJ ((d : ℝ) / 2 - 1) (k * r) * r ^ ((d : ℝ) / 2) := by
  rw [radialFourierKernel_apply, Real.besselJ_eq_rpow_mul,
    show (d : ℝ) / 2 - 1 + 1 = (d : ℝ) / 2 by ring]
  have hd1 : 1 ≤ d := by omega
  have hsplit : (k * r / 2) ^ ((d : ℝ) / 2 - 1) =
      k ^ ((d : ℝ) / 2 - 1) * r ^ ((d : ℝ) / 2 - 1) * (2 : ℝ) ^ (1 - (d : ℝ) / 2) := by
    rw [Real.div_rpow (mul_pos hk hr).le two_pos.le, Real.mul_rpow hk.le hr.le, div_eq_mul_inv,
      ← Real.rpow_neg two_pos.le, show -((d : ℝ) / 2 - 1) = 1 - (d : ℝ) / 2 by ring]
  have hk_cancel : k ^ (1 - (d : ℝ) / 2) * k ^ ((d : ℝ) / 2 - 1) = 1 := by
    rw [← Real.rpow_add hk, show 1 - (d : ℝ) / 2 + ((d : ℝ) / 2 - 1) = 0 by ring, Real.rpow_zero]
  have hr_comb : r ^ ((d : ℝ) / 2 - 1) * r ^ ((d : ℝ) / 2) = r ^ (d - 1) := by
    rw [← Real.rpow_add hr, show (d : ℝ) / 2 - 1 + (d : ℝ) / 2 = ((d - 1 : ℕ) : ℝ) by
      push_cast [hd1]; ring, Real.rpow_natCast]
  rw [hsplit]
  set H := (Complex.regularizedHGFun 0 {(((d : ℝ) / 2 : ℝ) : ℂ)} (-((k * r / 2) ^ 2) : ℝ)).re
  calc (2 : ℝ) ^ (1 - (d : ℝ) / 2) * H * r ^ (d - 1)
      = (k ^ (1 - (d : ℝ) / 2) * k ^ ((d : ℝ) / 2 - 1)) * (2 : ℝ) ^ (1 - (d : ℝ) / 2) * H *
          (r ^ ((d : ℝ) / 2 - 1) * r ^ ((d : ℝ) / 2)) := by rw [hk_cancel, hr_comb, one_mul]
    _ = k ^ (1 - (d : ℝ) / 2) *
          (k ^ ((d : ℝ) / 2 - 1) * r ^ ((d : ℝ) / 2 - 1) * (2 : ℝ) ^ (1 - (d : ℝ) / 2) * H) *
          r ^ ((d : ℝ) / 2) := by ring

/-- Explicit closed form $K_2(k, r) = J_0(k r)\,r$ in dimension $d = 2$. -/
theorem radialFourierKernel_two (k r : ℝ) :
    radialFourierKernel 2 k r = Real.besselJ 0 (k * r) * r := by
  rw [radialFourierKernel_apply, Real.besselJ_eq_rpow_mul]; norm_num

/-- Explicit closed form $K_3(k, r) = \sqrt{2/\pi}\,\mathrm{sinc}(k r)\,r^2$ in dimension $d = 3$.
-/
theorem radialFourierKernel_three (k r : ℝ) :
    radialFourierKernel 3 k r = √(2 / Real.pi) * Real.sinc (k * r) * r ^ 2 := by
  rw [radialFourierKernel_apply, regularizedHGFun_three_halves_re]

/-- Explicit closed form $K_4(k, r) = (1 / k)\,J_1(k r)\,r^2$ in dimension $d = 4$ for $k \neq 0$.
-/
theorem radialFourierKernel_four_of_ne_zero {k : ℝ} (hk : k ≠ 0) (r : ℝ) :
    radialFourierKernel 4 k r = (1 / k) * Real.besselJ 1 (k * r) * r ^ 2 := by
  rw [radialFourierKernel_apply, Real.besselJ_eq_rpow_mul, Real.rpow_one,
    show (1 - ((4 : ℕ) : ℝ) / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one,
    show (((4 : ℕ) : ℝ) / 2 : ℝ) = 1 + 1 by norm_num]
  change 2⁻¹ *
      (Complex.regularizedHGFun 0 {((1 + 1 : ℝ) : ℂ)} (-((k * r / 2) ^ 2) : ℝ)).re * r ^ 3 = _
  field_simp [hk]

/-- Value $K_4(0, r) = (1 / 2)\,r^3$ at $k = 0$ in dimension $d = 4$. -/
theorem radialFourierKernel_four_zero (r : ℝ) :
    radialFourierKernel 4 0 r = (1 / 2 : ℝ) * r ^ 3 := by
  rw [radialFourierKernel_apply, show ((-((0 * r / 2) ^ 2) : ℝ) : ℂ) = 0 by norm_num,
    Complex.regularizedHGFun_zero_singleton_ofReal_zero_re,
    show (((4 : ℕ) : ℝ) / 2 : ℝ) = 2 by norm_num, Real.Gamma_two]; norm_num

/-- **Grafakos--Teschl Radial Fourier Transform (smooth kernel form)** (`line 592`):
valid for all $d \ge 2$, $\psi(\|\cdot\|) \in L^1(\mathbb{R}^d)$, and every $\eta \in \mathbb{R}^d$.
-/
theorem unitaryFourierReal_radial_eq_kernel {d : ℕ} (hd : 2 ≤ d) {ψ : ℝ → ℝ}
    (hψ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ψ ‖x‖) volume)
    (η : EuclideanSpace ℝ (Fin d)) :
    unitaryFourierReal d (fun x ↦ ψ ‖x‖) η =
      ((∫ r in Set.Ioi (0 : ℝ), ψ r * radialFourierKernel d ‖η‖ r : ℝ) : ℂ) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hfin : Module.finrank ℝ E = d := finrank_euclideanSpace_fin
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hfin]; omega)
  let F : E → ℂ := fun x ↦ Complex.exp (-Complex.I * (⟪x, η⟫_ℝ : ℂ)) * (ψ ‖x‖ : ℂ)
  rw [unitaryFourierReal_apply, unitaryFourier_apply,
    TauCeti.integral_eq_integral_Ioi_integral_toSphere F
      (integrable_exp_mul_of_integrable (Complex.ofRealCLM.integrable_comp hψ) η), hfin]
  have hray : ∀ r ∈ Ioi (0 : ℝ),
      (((2 * Real.pi) ^ (-(d : ℝ) / 2) : ℝ) : ℂ) *
          (r ^ (d - 1) • ∫ u : sphere (0 : E) 1, F (r • (u : E)) ∂(volume : Measure E).toSphere) =
        ((ψ r * radialFourierKernel d ‖η‖ r : ℝ) : ℂ) := fun r hr ↦ by
    have hr0 : 0 < r := mem_Ioi.mp hr
    have hpull : ∫ u : sphere (0 : E) 1, F (r • (u : E)) ∂(volume : Measure E).toSphere =
        (∫ ω : sphere (0 : E) 1, Complex.exp (-Complex.I * (⟪r • ω.1, η⟫_ℝ : ℂ))
          ∂(volume : Measure E).toSphere) * (ψ r : ℂ) := by
      rw [← integral_mul_const]; refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
      dsimp only [F]; rw [norm_smul, norm_eq_of_mem_sphere ω, mul_one, Real.norm_of_nonneg hr0.le]
    have h2pi_cancel : (2 * Real.pi) ^ (-(d : ℝ) / 2) * (2 * Real.pi) ^ ((d : ℝ) / 2) = 1 := by
      rw [← Real.rpow_add Real.two_pi_pos, show -(d : ℝ) / 2 + (d : ℝ) / 2 = 0 by ring,
        Real.rpow_zero]
    rw [hpull, integral_sphere_exp_inner_eq_regularizedHGFun hd η r, Complex.real_smul,
      radialFourierKernel_apply]
    set H := (Complex.regularizedHGFun 0 {(((d : ℝ) / 2 : ℝ) : ℂ)} (-((‖η‖ * r / 2) ^ 2) : ℝ)).re
    have hreal : (2 * Real.pi) ^ (-(d : ℝ) / 2) * r ^ (d - 1) *
        ((2 * Real.pi) ^ ((d : ℝ) / 2) * (2 : ℝ) ^ (1 - (d : ℝ) / 2) * H) * ψ r =
        ψ r * ((2 : ℝ) ^ (1 - (d : ℝ) / 2) * H * r ^ (d - 1)) := by
      linear_combination (ψ r * ((2 : ℝ) ^ (1 - (d : ℝ) / 2) * H * r ^ (d - 1))) * h2pi_cancel
    rw [← hreal]; push_cast; ring
  rw [← integral_const_mul, setIntegral_congr_fun measurableSet_Ioi hray, integral_complex_ofReal]

/-- **Grafakos--Teschl Radial Fourier Transform (Bessel form)** (`line 592`):
for $d \ge 2$, $\psi(\|\cdot\|) \in L^1(\mathbb{R}^d)$, and $\eta \neq 0$,
$\widehat{\psi(\|\cdot\|)}(\eta) =
\|\eta\|^{1 - d/2} \int_0^\infty \psi(r)\,J_{d/2 - 1}(\|\eta\| r)\,r^{d/2}\,dr$. -/
theorem unitaryFourierReal_radial_eq_besselJ {d : ℕ} (hd : 2 ≤ d) {ψ : ℝ → ℝ}
    (hψ : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ψ ‖x‖) volume)
    {η : EuclideanSpace ℝ (Fin d)} (hη : η ≠ 0) :
    unitaryFourierReal d (fun x ↦ ψ ‖x‖) η =
      ((‖η‖ ^ (1 - (d : ℝ) / 2) *
        ∫ r in Set.Ioi (0 : ℝ),
          ψ r * Real.besselJ ((d : ℝ) / 2 - 1) (‖η‖ * r) * r ^ ((d : ℝ) / 2) : ℝ) : ℂ) := by
  rw [unitaryFourierReal_radial_eq_kernel hd hψ η]; congr 1
  rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  rw [radialFourierKernel_eq_besselJ hd (norm_pos_iff.mpr hη) (mem_Ioi.mp hr)]; ring

/-! ### 5. Polar $L^2$ Quotient Reduction -/

/-- Radial $L^2$-denominator integrability on $(0, \infty)$ for a radially factored modulus. -/
theorem integrableOn_radialQuotient_denom {m : ℕ} (hm : 1 ≤ m)
    {G : EuclideanSpace ℝ (Fin m) → ℂ} {H : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hInt : Integrable (fun ξ ↦ ‖G ξ‖ ^ 2) volume)
    (hGH : ∀ ξ, ‖G ξ‖ ^ 2 = c * |H ‖ξ‖| ^ 2) :
    IntegrableOn (fun k : ℝ ↦ |H k| ^ 2 * k ^ (m - 1)) (Set.Ioi 0) volume := by
  let E := EuclideanSpace ℝ (Fin m)
  have hfin : Module.finrank ℝ E = m := finrank_euclideanSpace_fin
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hfin]; exact hm)
  have hp := (integrable_fun_norm_addHaar (E := E) (f := fun k ↦ |H k| ^ 2) volume).mp
    ((hInt.const_mul c⁻¹).congr (Eventually.of_forall fun ξ ↦ by
      dsimp only; rw [hGH ξ, inv_mul_cancel_left₀ hc.ne']))
  rw [hfin] at hp
  exact hp.congr_fun (fun k _ ↦ by dsimp only; rw [smul_eq_mul, mul_comm]) measurableSet_Ioi

/-- Radial weighted-numerator integrability on $(0, \infty)$ for a radially factored modulus. -/
theorem integrableOn_radialQuotient_numer {m : ℕ} (hm : 1 ≤ m)
    {G : EuclideanSpace ℝ (Fin m) → ℂ} {H : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hInt : Integrable (fun ξ ↦ ‖G ξ‖ ^ 2) volume)
    (hGH : ∀ ξ, ‖G ξ‖ ^ 2 = c * |H ‖ξ‖| ^ 2) :
    IntegrableOn (fun k : ℝ ↦ (|H k| ^ 2 / (1 + k ^ 2)) * k ^ (m - 1)) (Set.Ioi 0) volume := by
  have hden := integrableOn_radialQuotient_denom hm hc hInt hGH
  refine hden.mono' ?_ ?_
  · rw [show (fun k : ℝ ↦ (|H k| ^ 2 / (1 + k ^ 2)) * k ^ (m - 1)) =
      fun k ↦ (1 + k ^ 2)⁻¹ * (|H k| ^ 2 * k ^ (m - 1)) from funext fun _ ↦ by ring]
    exact (((continuous_const.add (continuous_id.pow 2)).inv₀ fun k ↦
      (add_pos_of_pos_of_nonneg one_pos (sq_nonneg k)).ne').aestronglyMeasurable).mul
      hden.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with k hk
    have hk0 : 0 ≤ k := (mem_Ioi.mp hk).le
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_right
      (div_le_self (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg k))) (pow_nonneg hk0 _)

/-- Integrability of the weighted Fourier numerator $\|\widehat{F}(\xi)\|^2 / (1 + \|\xi\|^2)$ on
$\mathbb{R}^m$ from $L^2$ integrability of $\widehat{F}$. -/
theorem integrable_radialQuotient_numer {m : ℕ} {G : EuclideanSpace ℝ (Fin m) → ℂ}
    (hInt : Integrable (fun ξ ↦ ‖G ξ‖ ^ 2) volume) :
    Integrable (fun ξ : EuclideanSpace ℝ (Fin m) ↦ ‖G ξ‖ ^ 2 / (1 + ‖ξ‖ ^ 2)) volume := by
  refine hInt.mono' ?_ (Eventually.of_forall fun ξ ↦ ?_)
  · rw [show (fun ξ : EuclideanSpace ℝ (Fin m) ↦ ‖G ξ‖ ^ 2 / (1 + ‖ξ‖ ^ 2)) =
      fun ξ ↦ (1 + ‖ξ‖ ^ 2)⁻¹ * ‖G ξ‖ ^ 2 from funext fun _ ↦ by ring]
    exact (((continuous_const.add (continuous_norm.pow 2)).inv₀ fun ξ ↦
      (add_pos_of_pos_of_nonneg one_pos (sq_nonneg ‖ξ‖)).ne').aestronglyMeasurable).mul
      hInt.aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity)]
    exact div_le_self (sq_nonneg _) (le_add_of_nonneg_right (sq_nonneg _))

private lemma integral_radial_eq_toSphere_mul {m : ℕ} (hm : 1 ≤ m)
    {F : EuclideanSpace ℝ (Fin m) → ℝ} {R : ℝ → ℝ}
    (hInt : Integrable F volume) (hFR : ∀ ξ, F ξ = R ‖ξ‖) :
    (∫ ξ : EuclideanSpace ℝ (Fin m), F ξ) =
      (volume : Measure (EuclideanSpace ℝ (Fin m))).toSphere.real univ *
        ∫ k in Set.Ioi (0 : ℝ), R k * k ^ (m - 1) := by
  let E := EuclideanSpace ℝ (Fin m)
  have hfin : Module.finrank ℝ E = m := finrank_euclideanSpace_fin
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (by rw [hfin]; exact hm)
  rw [TauCeti.integral_eq_integral_Ioi_integral_toSphere F hInt, hfin, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
  have hr0 : 0 < r := mem_Ioi.mp hr
  have hs : ∫ u : sphere (0 : E) 1, F (r • (u : E)) ∂(volume : Measure E).toSphere =
      (volume : Measure E).toSphere.real univ * R r := by
    have hfn : (fun u : sphere (0 : E) 1 ↦ F (r • (u : E))) = fun _ ↦ R r := funext fun u ↦ by
      rw [hFR, norm_smul, norm_eq_of_mem_sphere u, mul_one, Real.norm_of_nonneg hr0.le]
    rw [hfn, integral_const, smul_eq_mul]
  rw [hs, smul_eq_mul]; ring

/-- Strict positivity of the polar $L^2$ denominator on $(0, \infty)$ when $\int \|\widehat{F}\|^2
> 0$. -/
theorem radialQuotient_denom_pos {m : ℕ} (hm : 1 ≤ m)
    {G : EuclideanSpace ℝ (Fin m) → ℂ} {H : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hInt : Integrable (fun ξ ↦ ‖G ξ‖ ^ 2) volume)
    (hPos : 0 < ∫ ξ : EuclideanSpace ℝ (Fin m), ‖G ξ‖ ^ 2)
    (hGH : ∀ ξ, ‖G ξ‖ ^ 2 = c * |H ‖ξ‖| ^ 2) :
    0 < ∫ k in Set.Ioi (0 : ℝ), |H k| ^ 2 * k ^ (m - 1) := by
  let E := EuclideanSpace ℝ (Fin m)
  have hsurf_pos : 0 < (volume : Measure E).toSphere.real univ := by
    rw [Measure.real, TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin]
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    exact ENNReal.toReal_pos (ENNReal.ofReal_pos.mpr (by positivity)).ne' ENNReal.ofReal_ne_top
  rw [integral_radial_eq_toSphere_mul hm hInt (R := fun k ↦ c * |H k| ^ 2) hGH,
    show (fun k : ℝ ↦ c * |H k| ^ 2 * k ^ (m - 1)) = fun k ↦ c * (|H k| ^ 2 * k ^ (m - 1)) from
      funext fun _ ↦ by ring, integral_const_mul, ← mul_assoc] at hPos
  exact pos_of_mul_pos_right hPos (mul_pos hsurf_pos hc).le

/-- **Polar $L^2$ Quotient Reduction**: for $m \ge 1$, integrable $\|\widehat{F}\|^2$ with
$\int_{\mathbb{R}^m} \|\widehat{F}(\xi)\|^2\,d\xi > 0$, and $\|\widehat{F}(\xi)\|^2 = c
|H(\|\xi\|)|^2$ ($c > 0$),
$\frac{2 \int_{\mathbb{R}^m} \|\widehat{F}(\xi)\|^2 / (1 + \|\xi\|^2)\,d\xi}{\int_{\mathbb{R}^m}
\|\widehat{F}(\xi)\|^2\,d\xi} =
\frac{2 \int_0^\infty (|H(k)|^2 / (1 + k^2))\,k^{m-1}\,dk}{\int_0^\infty |H(k)|^2\,k^{m-1}\,dk}$. -/
theorem radialQuotient_eq_polar {m : ℕ} (hm : 1 ≤ m)
    {G : EuclideanSpace ℝ (Fin m) → ℂ} {H : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hInt : Integrable (fun ξ ↦ ‖G ξ‖ ^ 2) volume)
    (hPos : 0 < ∫ ξ : EuclideanSpace ℝ (Fin m), ‖G ξ‖ ^ 2)
    (hGH : ∀ ξ, ‖G ξ‖ ^ 2 = c * |H ‖ξ‖| ^ 2) :
    (2 * ∫ ξ : EuclideanSpace ℝ (Fin m), ‖G ξ‖ ^ 2 / (1 + ‖ξ‖ ^ 2)) /
        (∫ ξ : EuclideanSpace ℝ (Fin m), ‖G ξ‖ ^ 2) =
      (2 * ∫ k in Set.Ioi (0 : ℝ), (|H k| ^ 2 / (1 + k ^ 2)) * k ^ (m - 1)) /
        (∫ k in Set.Ioi (0 : ℝ), |H k| ^ 2 * k ^ (m - 1)) := by
  have hD_pos := radialQuotient_denom_pos hm hc hInt hPos hGH
  have hden := integral_radial_eq_toSphere_mul hm hInt (R := fun k ↦ c * |H k| ^ 2) hGH
  have hnum := integral_radial_eq_toSphere_mul hm (integrable_radialQuotient_numer hInt)
    (R := fun k ↦ c * (|H k| ^ 2 / (1 + k ^ 2))) (fun ξ ↦ by rw [hGH ξ, mul_div_assoc])
  rw [show (fun k : ℝ ↦ c * |H k| ^ 2 * k ^ (m - 1)) = fun k ↦ c * (|H k| ^ 2 * k ^ (m - 1)) from
      funext fun _ ↦ by ring, integral_const_mul] at hden
  rw [show (fun k : ℝ ↦ c * (|H k| ^ 2 / (1 + k ^ 2)) * k ^ (m - 1)) =
      fun k ↦ c * ((|H k| ^ 2 / (1 + k ^ 2)) * k ^ (m - 1)) from funext fun _ ↦ by ring,
    integral_const_mul] at hnum
  rw [div_eq_div_iff hPos.ne' hD_pos.ne', hden, hnum]; ring

/-- One-dimensional transverse specialization ($d = 2$, $m = 1$) of `radialQuotient_eq_polar`. -/
theorem radialQuotient_eq_polar_one
    {G : EuclideanSpace ℝ (Fin 1) → ℂ} {H : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hInt : Integrable (fun ξ ↦ ‖G ξ‖ ^ 2) volume)
    (hPos : 0 < ∫ ξ : EuclideanSpace ℝ (Fin 1), ‖G ξ‖ ^ 2)
    (hGH : ∀ ξ, ‖G ξ‖ ^ 2 = c * |H ‖ξ‖| ^ 2) :
    (2 * ∫ ξ : EuclideanSpace ℝ (Fin 1), ‖G ξ‖ ^ 2 / (1 + ‖ξ‖ ^ 2)) /
        (∫ ξ : EuclideanSpace ℝ (Fin 1), ‖G ξ‖ ^ 2) =
      (2 * ∫ k in Set.Ioi (0 : ℝ), |H k| ^ 2 / (1 + k ^ 2)) /
        (∫ k in Set.Ioi (0 : ℝ), |H k| ^ 2) := by
  simpa using radialQuotient_eq_polar (m := 1) le_rfl hc hInt hPos hGH

/-- Two-dimensional transverse specialization ($d = 3$, $m = 2$) of `radialQuotient_eq_polar`. -/
theorem radialQuotient_eq_polar_two
    {G : EuclideanSpace ℝ (Fin 2) → ℂ} {H : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hInt : Integrable (fun ξ ↦ ‖G ξ‖ ^ 2) volume)
    (hPos : 0 < ∫ ξ : EuclideanSpace ℝ (Fin 2), ‖G ξ‖ ^ 2)
    (hGH : ∀ ξ, ‖G ξ‖ ^ 2 = c * |H ‖ξ‖| ^ 2) :
    (2 * ∫ ξ : EuclideanSpace ℝ (Fin 2), ‖G ξ‖ ^ 2 / (1 + ‖ξ‖ ^ 2)) /
        (∫ ξ : EuclideanSpace ℝ (Fin 2), ‖G ξ‖ ^ 2) =
      (2 * ∫ k in Set.Ioi (0 : ℝ), (|H k| ^ 2 / (1 + k ^ 2)) * k) /
        (∫ k in Set.Ioi (0 : ℝ), |H k| ^ 2 * k) := by
  simpa using radialQuotient_eq_polar (m := 2) (by decide) hc hInt hPos hGH

/-- Three-dimensional transverse specialization ($d = 4$, $m = 3$) of `radialQuotient_eq_polar`. -/
theorem radialQuotient_eq_polar_three
    {G : EuclideanSpace ℝ (Fin 3) → ℂ} {H : ℝ → ℝ} {c : ℝ} (hc : 0 < c)
    (hInt : Integrable (fun ξ ↦ ‖G ξ‖ ^ 2) volume)
    (hPos : 0 < ∫ ξ : EuclideanSpace ℝ (Fin 3), ‖G ξ‖ ^ 2)
    (hGH : ∀ ξ, ‖G ξ‖ ^ 2 = c * |H ‖ξ‖| ^ 2) :
    (2 * ∫ ξ : EuclideanSpace ℝ (Fin 3), ‖G ξ‖ ^ 2 / (1 + ‖ξ‖ ^ 2)) /
        (∫ ξ : EuclideanSpace ℝ (Fin 3), ‖G ξ‖ ^ 2) =
      (2 * ∫ k in Set.Ioi (0 : ℝ), (|H k| ^ 2 / (1 + k ^ 2)) * k ^ 2) /
        (∫ k in Set.Ioi (0 : ℝ), |H k| ^ 2 * k ^ 2) := by
  simpa using radialQuotient_eq_polar (m := 3) (by decide) hc hInt hPos hGH

end Papers.arxiv_2608_15086
