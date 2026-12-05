module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: David Krantz, Pritpal Matharu, and
Anna-Karin Tornberg, "Tolerance-driven close evaluation of the Stokes double layer potential on
axisymmetric surfaces", arXiv:2609.11778 (v1), https://arxiv.org/abs/2609.11778v1.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2609_11778.AxisymmetricSurface
public import Papers.arxiv_2609_11778.LinePotentials
public import Papers.arxiv_2609_11778.StressletKernel
public import Papers.arxiv_2609_11778.SurfaceDivergence
public import Papers.arxiv_2609_11778.SurfaceGeometries

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Stokes Double Layer Potential, Exterior Stresslet Gauss Identity, and Density Subtraction

Parametric Stokes double layer potential on axisymmetric surfaces, scalar component-sum and
unit-density decompositions, azimuthal rotational equivariance, exterior stresslet Gauss identity,
sphere benchmarks, density subtraction, and iterated close-evaluation integrals in Krantz, Matharu,
and Tornberg (`arXiv:2609.11778v1`), proved under standard Lean axioms.

## Main declarations

* `doubleLayerIntegrand`, `doubleLayerPotential`, `doubleLayerPotential_apply_eq_sum`,
  `doubleLayerPotential_unitBasis_apply`, `azimuthRot_doubleLayerPotential`.
* `doubleLayerPotential_const_exterior_eq_zero`, `doubleLayerPotential_sphere_const_center`,
  `doubleLayerPotential_sphere_const_northPole`, `doubleLayerPotential_sub_const_exterior`.
* `closeEvalNumerator`, `azimuthalCloseIntegral`, `azimuthalCloseIntegral_eq_linePotentialIntegral`,
  `doubleLayerPotential_apply_eq_integral_azimuthalCloseIntegral`,
  `doubleLayerPotential_apply_eq_subtracted_closeEval`.

## Source correspondence

* `\label{s:problem_setting}`, `\eqref{eq:dbl}` (`manuscript.tex:176-184`);
  `\label{ss:tensor_indicator}`, `\eqref{eq:dbl_sum}`, `\eqref{eq:fij_r}`
  (`manuscript.tex:645-662`).
* `\label{ss:overview_close_eval}`, Footnote 2 (`manuscript.tex:1066`),
  `\eqref{eq:density_subtraction}`, `\eqref{eq:dbl_close_eval}`–`\eqref{eq:g_close_eval}`
  (`manuscript.tex:1052-1099`).

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section
namespace Papers.arxiv_2609_11778

open Filter InnerProductSpace MeasureTheory Set Topology
open scoped ContDiff Matrix RealInnerProductSpace

private abbrev Vec3 := EuclideanSpace ℝ (Fin 3)
private abbrev paramRect : Set (ℝ × ℝ) := Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi)

private lemma vec3_ext {u v : Vec3} (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i <;> assumption
private lemma real_inner_vec3 (u v : Vec3) : ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]; simp only [RCLike.inner_apply, conj_trivial]; ring
private lemma norm_sq_vec3 (u : Vec3) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
private lemma continuous_vec3 {X : Type*} [TopologicalSpace X] {f₀ f₁ f₂ : X → ℝ}
    (h₀ : Continuous f₀) (h₁ : Continuous f₁) (h₂ : Continuous f₂) :
    Continuous (fun x ↦ (!₂[f₀ x, f₁ x, f₂ x] : Vec3)) := by
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;> assumption
private lemma intervalIntegral_congr_Ioc {f g : ℝ → ℝ} (h : EqOn f g (Ioc 0 Real.pi)) :
    (∫ ϑ in (0 : ℝ)..Real.pi, f ϑ) = ∫ ϑ in (0 : ℝ)..Real.pi, g ϑ := by
  rw [intervalIntegral.integral_of_le Real.pi_pos.le, setIntegral_congr_fun measurableSet_Ioc h,
    ← intervalIntegral.integral_of_le Real.pi_pos.le]
private lemma intervalIntegrable_inner_of_continuousOn {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn g.uncurry paramRect) {ϑ : ℝ} (hϑ : ϑ ∈ Icc 0 Real.pi) :
    IntervalIntegrable (g ϑ) volume 0 (2 * Real.pi) := by
  refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le Real.two_pi_pos.le]
  exact hg.comp (continuousOn_const.prodMk continuousOn_id) fun φ hφ ↦ ⟨hϑ, hφ⟩
private lemma intervalIntegrable_outer_of_continuousOn {g : ℝ → ℝ → ℝ}
    (hg : ContinuousOn g.uncurry paramRect) :
    IntervalIntegrable (fun ϑ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), g ϑ φ) volume 0 Real.pi := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
  have hint : IntegrableOn g.uncurry (Ioc 0 Real.pi ×ˢ Ioc 0 (2 * Real.pi)) :=
    (hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint
  simpa [IntegrableOn, Function.uncurry_def,
    intervalIntegral.integral_of_le Real.two_pi_pos.le] using hint.integral_prod_left
private lemma iterated_integral_add {g₁ g₂ : ℝ → ℝ → ℝ}
    (hg₁ : ContinuousOn g₁.uncurry paramRect) (hg₂ : ContinuousOn g₂.uncurry paramRect) :
    (∫ ϑ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), (g₁ ϑ φ + g₂ ϑ φ)) =
      (∫ ϑ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), g₁ ϑ φ) +
        ∫ ϑ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), g₂ ϑ φ := by
  have hcongr : EqOn (fun ϑ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), (g₁ ϑ φ + g₂ ϑ φ))
      (fun ϑ ↦ (∫ φ in (0 : ℝ)..(2 * Real.pi), g₁ ϑ φ) +
        ∫ φ in (0 : ℝ)..(2 * Real.pi), g₂ ϑ φ) (uIcc 0 Real.pi) := by
    rw [uIcc_of_le Real.pi_pos.le]; intro ϑ hϑ
    exact intervalIntegral.integral_add (intervalIntegrable_inner_of_continuousOn hg₁ hϑ)
      (intervalIntegrable_inner_of_continuousOn hg₂ hϑ)
  rw [intervalIntegral.integral_congr hcongr]
  exact intervalIntegral.integral_add (intervalIntegrable_outer_of_continuousOn hg₁)
    (intervalIntegrable_outer_of_continuousOn hg₂)

private lemma integral_trig_poly_two_pi (A B D E F G : ℝ) :
    (∫ φ in (0 : ℝ)..(2 * Real.pi),
      (A * Real.cos φ ^ 2 + B * Real.sin φ ^ 2 + D * (Real.cos φ * Real.sin φ) +
        E * Real.cos φ + F * Real.sin φ + G)) = Real.pi * (A + B + 2 * G) := by
  have hd : ∀ φ ∈ uIcc (0 : ℝ) (2 * Real.pi), HasDerivAt
      (fun t ↦ A * (t / 2 + Real.sin t * Real.cos t / 2) +
        B * (t / 2 - Real.sin t * Real.cos t / 2) +
        D * (Real.sin t ^ 2 / 2) + E * Real.sin t - F * Real.cos t + G * t)
      (A * Real.cos φ ^ 2 + B * Real.sin φ ^ 2 + D * (Real.cos φ * Real.sin φ) +
        E * Real.cos φ + F * Real.sin φ + G) φ := fun φ _ ↦ by
    have h1 := (((hasDerivAt_id' φ).div_const 2).add
      (((Real.hasDerivAt_sin φ).mul (Real.hasDerivAt_cos φ)).div_const 2)).const_mul A
    have h2 := (((hasDerivAt_id' φ).div_const 2).sub
      (((Real.hasDerivAt_sin φ).mul (Real.hasDerivAt_cos φ)).div_const 2)).const_mul B
    have h3 := (((Real.hasDerivAt_sin φ).pow 2).div_const 2).const_mul D
    refine (((((h1.add h2).add h3).add ((Real.hasDerivAt_sin φ).const_mul E)).sub
      ((Real.hasDerivAt_cos φ).const_mul F)).add ((hasDerivAt_id' φ).const_mul G)).congr_deriv ?_
    linear_combination ((A + B) / 2) * (Real.cos_sq_add_sin_sq φ).symm
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous _).intervalIntegrable _ _)]; simp; ring

private lemma integral_phi_axial_symm (k rR rZ : ℝ) (C : Vec3) :
    let v : ℝ → Vec3 := fun φ ↦ !₂[rR * Real.cos φ, rR * Real.sin φ, rZ]
    (∫ φ in (0 : ℝ)..(2 * Real.pi), (k * ⟪v φ, C⟫_ℝ) * v φ 0) = k * rR ^ 2 * Real.pi * C 0 ∧
      (∫ φ in (0 : ℝ)..(2 * Real.pi), (k * ⟪v φ, C⟫_ℝ) * v φ 1) = k * rR ^ 2 * Real.pi * C 1 ∧
      (∫ φ in (0 : ℝ)..(2 * Real.pi), (k * ⟪v φ, C⟫_ℝ) * v φ 2) =
        2 * k * rZ ^ 2 * Real.pi * C 2 := by
  intro v; refine ⟨?_, ?_, ?_⟩
  · simp_rw [show ∀ φ, (k * ⟪v φ, C⟫_ℝ) * v φ 0 = (k * rR ^ 2 * C 0) * Real.cos φ ^ 2 +
      0 * Real.sin φ ^ 2 + (k * rR ^ 2 * C 1) * (Real.cos φ * Real.sin φ) +
      (k * rR * rZ * C 2) * Real.cos φ + 0 * Real.sin φ + 0 from fun φ ↦ by
        rw [real_inner_vec3]; simp [v]; ring, integral_trig_poly_two_pi]; ring
  · simp_rw [show ∀ φ, (k * ⟪v φ, C⟫_ℝ) * v φ 1 = 0 * Real.cos φ ^ 2 +
      (k * rR ^ 2 * C 1) * Real.sin φ ^ 2 + (k * rR ^ 2 * C 0) * (Real.cos φ * Real.sin φ) +
      0 * Real.cos φ + (k * rR * rZ * C 2) * Real.sin φ + 0 from fun φ ↦ by
        rw [real_inner_vec3]; simp [v]; ring, integral_trig_poly_two_pi]; ring
  · simp_rw [show ∀ φ, (k * ⟪v φ, C⟫_ℝ) * v φ 2 = 0 * Real.cos φ ^ 2 + 0 * Real.sin φ ^ 2 +
      0 * (Real.cos φ * Real.sin φ) + (k * rR * rZ * C 0) * Real.cos φ +
      (k * rR * rZ * C 1) * Real.sin φ + k * rZ ^ 2 * C 2 from fun φ ↦ by
        rw [real_inner_vec3]; simp [v]; ring, integral_trig_poly_two_pi]; ring

private lemma ftc_pi {F f : ℝ → ℝ} (hf : Continuous f) (hd : ∀ t, HasDerivAt F (f t) t) :
    (∫ t in (0 : ℝ)..Real.pi, f t) = F Real.pi - F 0 :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hd t) (hf.intervalIntegrable _ _)
private lemma integral_sin_cube_pi : (∫ ϑ in (0 : ℝ)..Real.pi, Real.sin ϑ ^ 3) = 4 / 3 := by
  rw [ftc_pi (by fun_prop) fun ϑ ↦ ((Real.hasDerivAt_cos ϑ).neg.add
    (((Real.hasDerivAt_cos ϑ).pow 3).div_const 3)).congr_deriv
    (by linear_combination -Real.sin ϑ * Real.sin_sq_add_cos_sq ϑ)]; simp; norm_num
private lemma integral_cos_sq_mul_sin_pi :
    (∫ ϑ in (0 : ℝ)..Real.pi, Real.cos ϑ ^ 2 * Real.sin ϑ) = 2 / 3 := by
  rw [ftc_pi (by fun_prop) fun ϑ ↦
    (((Real.hasDerivAt_cos ϑ).pow 3).neg.div_const 3).congr_deriv (by ring)]; simp; norm_num
private lemma hasDerivAt_sin_half (ϑ : ℝ) :
    HasDerivAt (fun t ↦ Real.sin (t / 2)) (Real.cos (ϑ / 2) * (1 / 2)) ϑ := by
  change HasDerivAt (Real.sin ∘ fun t : ℝ ↦ t / 2) _ ϑ
  exact (Real.hasDerivAt_sin (ϑ / 2)).comp ϑ ((hasDerivAt_id' ϑ).div_const 2)
private lemma integral_three_cos_half_cube_pi :
    (∫ ϑ in (0 : ℝ)..Real.pi, 3 * Real.cos (ϑ / 2) ^ 3) = 4 := by
  rw [ftc_pi (by fun_prop) fun ϑ ↦ (((hasDerivAt_sin_half ϑ).const_mul 6).sub
    (((hasDerivAt_sin_half ϑ).pow 3).const_mul 2)).congr_deriv
    (by linear_combination -3 * Real.cos (ϑ / 2) * Real.sin_sq_add_cos_sq (ϑ / 2))]; simp; norm_num
private lemma integral_six_sin_half_sq_mul_cos_half_pi :
    (∫ ϑ in (0 : ℝ)..Real.pi, 6 * (Real.sin (ϑ / 2) ^ 2 * Real.cos (ϑ / 2))) = 4 := by
  rw [ftc_pi (by fun_prop) fun ϑ ↦
    (((hasDerivAt_sin_half ϑ).pow 3).const_mul 4).congr_deriv (by ring)]; simp

/-! ### Stokes Double Layer Potential on Axisymmetric Surfaces -/

/-- Parametric Stokes double-layer integrand $\mathcal{J}(\vartheta, \varphi) \,
\mathrm{stressletApply}(\boldsymbol{x} - \boldsymbol{\gamma}(\vartheta, \varphi),
\boldsymbol{\sigma}(\vartheta, \varphi), \widehat{\boldsymbol{n}}(\vartheta, \varphi))$. -/
def doubleLayerIntegrand (a c : ℝ → ℝ) (σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (ϑ φ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  axisymmetricJacobian a c ϑ φ •
    stressletApply (x - axisymmetricParam a c ϑ φ) (σ ϑ φ) (axisymmetricUnitNormal a c ϑ φ)

theorem doubleLayerIntegrand_def (a c : ℝ → ℝ) (σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (ϑ φ : ℝ) :
    doubleLayerIntegrand a c σ x ϑ φ = axisymmetricJacobian a c ϑ φ •
      stressletApply (x - axisymmetricParam a c ϑ φ) (σ ϑ φ)
        (axisymmetricUnitNormal a c ϑ φ) := rfl
@[simp, grind =] theorem doubleLayerIntegrand_apply (a c : ℝ → ℝ)
    (σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) (ϑ φ : ℝ) (i : Fin 3) :
    doubleLayerIntegrand a c σ x ϑ φ i = axisymmetricJacobian a c ϑ φ *
      stressletApply (x - axisymmetricParam a c ϑ φ) (σ ϑ φ)
        (axisymmetricUnitNormal a c ϑ φ) i := rfl

/-- Unnormalized-normal representation of `doubleLayerIntegrand`, avoiding division by
$\mathcal{J}(\vartheta, \varphi)$ at the polar endpoints. -/
theorem doubleLayerIntegrand_eq_normalVec (a c : ℝ → ℝ)
    (σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) (ϑ φ : ℝ) :
    doubleLayerIntegrand a c σ x ϑ φ =
      stressletApply (x - axisymmetricParam a c ϑ φ) (σ ϑ φ) (axisymmetricNormalVec a c ϑ φ) := by
  rw [doubleLayerIntegrand_def, ← stressletApply_smul_right,
    axisymmetricJacobian_smul_axisymmetricUnitNormal]

/-- Coordinate expansion of `doubleLayerIntegrand` via `stressletTensor`. -/
theorem doubleLayerIntegrand_apply_eq_sum_stressletTensor (a c : ℝ → ℝ)
    (σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) (ϑ φ : ℝ) (i : Fin 3) :
    doubleLayerIntegrand a c σ x ϑ φ i =
      (∑ j : Fin 3, ∑ k : Fin 3, stressletTensor (x - axisymmetricParam a c ϑ φ) i j k *
        σ ϑ φ j * axisymmetricUnitNormal a c ϑ φ k) * axisymmetricJacobian a c ϑ φ := by
  rw [doubleLayerIntegrand_apply, stressletApply_apply, mul_comm]

@[simp, grind =] theorem doubleLayerIntegrand_zero (a c : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (ϑ φ : ℝ) :
    doubleLayerIntegrand a c 0 x ϑ φ = 0 := by simp [doubleLayerIntegrand_def]
@[simp, grind =] theorem doubleLayerIntegrand_const_zero (a c : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (ϑ φ : ℝ) :
    doubleLayerIntegrand a c (fun _ _ ↦ 0) x ϑ φ = 0 := by simp [doubleLayerIntegrand_def]
theorem doubleLayerIntegrand_add (a c : ℝ → ℝ)
    (σ₁ σ₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) (ϑ φ : ℝ) :
    doubleLayerIntegrand a c (fun ϑ' φ' ↦ σ₁ ϑ' φ' + σ₂ ϑ' φ') x ϑ φ =
      doubleLayerIntegrand a c σ₁ x ϑ φ + doubleLayerIntegrand a c σ₂ x ϑ φ := by
  rw [doubleLayerIntegrand_eq_normalVec, doubleLayerIntegrand_eq_normalVec,
    doubleLayerIntegrand_eq_normalVec, stressletApply_add_mid]
theorem doubleLayerIntegrand_smul (a c : ℝ → ℝ) (r : ℝ)
    (σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) (ϑ φ : ℝ) :
    doubleLayerIntegrand a c (fun ϑ' φ' ↦ r • σ ϑ' φ') x ϑ φ =
      r • doubleLayerIntegrand a c σ x ϑ φ := by
  rw [doubleLayerIntegrand_eq_normalVec, doubleLayerIntegrand_eq_normalVec, stressletApply_smul_mid]
theorem doubleLayerIntegrand_neg (a c : ℝ → ℝ)
    (σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) (ϑ φ : ℝ) :
    doubleLayerIntegrand a c (fun ϑ' φ' ↦ -σ ϑ' φ') x ϑ φ =
      -doubleLayerIntegrand a c σ x ϑ φ := by
  simpa using doubleLayerIntegrand_smul a c (-1 : ℝ) σ x ϑ φ
theorem doubleLayerIntegrand_sub (a c : ℝ → ℝ)
    (σ₁ σ₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) (ϑ φ : ℝ) :
    doubleLayerIntegrand a c (fun ϑ' φ' ↦ σ₁ ϑ' φ' - σ₂ ϑ' φ') x ϑ φ =
      doubleLayerIntegrand a c σ₁ x ϑ φ - doubleLayerIntegrand a c σ₂ x ϑ φ := by
  simp only [sub_eq_add_neg, doubleLayerIntegrand_add, doubleLayerIntegrand_neg]

/-- Identity $(R_{\boldsymbol{\gamma}}^2(\vartheta, \varphi, \boldsymbol{x}))^{5/2} =
\|\boldsymbol{x} - \boldsymbol{\gamma}(\vartheta, \varphi)\|^5$. -/
theorem surfaceSqDist_rpow_five_halves (a c : ℝ → ℝ) (ϑ φ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (surfaceSqDist a c ϑ φ x) ^ (5 / 2 : ℝ) = ‖x - axisymmetricParam a c ϑ φ‖ ^ 5 := by
  rw [surfaceSqDist_eq_norm_sq, norm_sub_rev, ← Real.rpow_natCast ‖x - axisymmetricParam a c ϑ φ‖ 2,
    ← Real.rpow_mul (norm_nonneg _), show ((2 : ℕ) : ℝ) * (5 / 2 : ℝ) = ((5 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]

/-- Positivity of $(R_{\boldsymbol{\gamma}}^2(\vartheta, \varphi, \boldsymbol{x}))^{5/2}$ for
$\vartheta \in [0, \pi]$ and off-surface targets $\boldsymbol{x} \notin \Gamma$. -/
theorem surfaceSqDist_rpow_five_halves_pos {a c : ℝ → ℝ} {ϑ : ℝ} (hϑ : ϑ ∈ Icc 0 Real.pi) (φ : ℝ)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ axisymmetricSurfaceSet a c) :
    0 < (surfaceSqDist a c ϑ φ x) ^ (5 / 2 : ℝ) :=
  Real.rpow_pos_of_pos (surfaceSqDist_pos_of_notMem hϑ φ hx) (5 / 2 : ℝ)

/-- Scalar component-sum decomposition of `doubleLayerIntegrand` via `stressletSmoothFactor`. -/
theorem doubleLayerIntegrand_apply_eq_sum_smoothFactor (a c : ℝ → ℝ)
    (σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) (ϑ φ : ℝ) (i : Fin 3) :
    doubleLayerIntegrand a c σ x ϑ φ i =
      ∑ j : Fin 3, stressletSmoothFactor a c ϑ φ x i j * σ ϑ φ j /
        (surfaceSqDist a c ϑ φ x) ^ (5 / 2 : ℝ) := by
  rw [doubleLayerIntegrand_apply, stressletApply_def, PiLp.smul_apply, smul_eq_mul,
    real_inner_vec3 (x - axisymmetricParam a c ϑ φ) (σ ϑ φ), Fin.sum_univ_three]
  simp only [stressletSmoothFactor_def, surfaceSqDist_rpow_five_halves]; ring

/-- Parametric Stokes double layer potential $\boldsymbol{\mathcal{D}}[\boldsymbol{\sigma}; \Gamma]
(\boldsymbol{x})$ on an axisymmetric surface over $[0, \pi] \times [0, 2\pi]$. -/
def doubleLayerPotential (a c : ℝ → ℝ) (σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i : Fin 3 ↦
    ∫ ϑ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), doubleLayerIntegrand a c σ x ϑ φ i

theorem doubleLayerPotential_def (a c : ℝ → ℝ) (σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    doubleLayerPotential a c σ x = WithLp.toLp 2 fun i : Fin 3 ↦
      ∫ ϑ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        doubleLayerIntegrand a c σ x ϑ φ i := rfl
@[simp, grind =] theorem doubleLayerPotential_apply (a c : ℝ → ℝ)
    (σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    doubleLayerPotential a c σ x i =
      ∫ ϑ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        doubleLayerIntegrand a c σ x ϑ φ i := rfl
@[simp, grind =] theorem doubleLayerPotential_zero (a c : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    doubleLayerPotential a c 0 x = 0 := by ext i; simp
@[simp, grind =] theorem doubleLayerPotential_const_zero (a c : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    doubleLayerPotential a c (fun _ _ ↦ 0) x = 0 := by ext i; simp

/-- Scalar homogeneity of `doubleLayerPotential` in the density $\boldsymbol{\sigma}$. -/
theorem doubleLayerPotential_smul (a c : ℝ → ℝ) (r : ℝ)
    (σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    doubleLayerPotential a c (fun ϑ φ ↦ r • σ ϑ φ) x = r • doubleLayerPotential a c σ x := by
  ext i; simp only [doubleLayerPotential_apply, doubleLayerIntegrand_smul, PiLp.smul_apply,
    smul_eq_mul, intervalIntegral.integral_const_mul]

/-- Negation linearity of `doubleLayerPotential` in the density $\boldsymbol{\sigma}$. -/
theorem doubleLayerPotential_neg (a c : ℝ → ℝ)
    (σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) :
    doubleLayerPotential a c (fun ϑ φ ↦ -σ ϑ φ) x = -doubleLayerPotential a c σ x := by
  simpa using doubleLayerPotential_smul a c (-1 : ℝ) σ x

private lemma continuous_axisymmetricParam_uncurry {a c : ℝ → ℝ}
    (ha : Continuous a) (hc : Continuous c) :
    Continuous (fun p : ℝ × ℝ ↦ axisymmetricParam a c p.1 p.2) := by
  rw [funext fun p : ℝ × ℝ ↦ axisymmetricParam_def a c p.1 p.2]
  exact continuous_vec3 (by fun_prop) (by fun_prop) (by fun_prop)

private lemma continuous_axisymmetricNormalVec_uncurry {a c : ℝ → ℝ}
    (ha : ContDiff ℝ 1 a) (hc : ContDiff ℝ 1 c) :
    Continuous (fun p : ℝ × ℝ ↦ axisymmetricNormalVec a c p.1 p.2) := by
  have hra_cd : ContDiff ℝ 1 (radialProfile a) := by
    rw [radialProfile_def]; exact ha.mul Real.contDiff_sin
  have hax_cd : ContDiff ℝ 1 (axialProfile c) := by
    rw [axialProfile_def]; exact hc.mul Real.contDiff_cos
  have hra_c := hra_cd.continuous
  have hdra_c := hra_cd.continuous_deriv le_rfl; have hdax_c := hax_cd.continuous_deriv le_rfl
  rw [funext fun p : ℝ × ℝ ↦ axisymmetricNormalVec_def a c p.1 p.2]
  exact continuous_vec3 (by fun_prop) (by fun_prop) (by fun_prop)

/-- Joint continuity of `(ϑ, φ) ↦ doubleLayerIntegrand a c σ x ϑ φ i` on $[0, \pi] \times [0, 2\pi]$
for $C^1$ profiles $(a, c)$, continuous density $\boldsymbol{\sigma}$, and off-surface targets
$\boldsymbol{x} \notin \Gamma$. -/
theorem continuousOn_doubleLayerIntegrand_apply {a c : ℝ → ℝ}
    (ha : ContDiff ℝ 1 a) (hc : ContDiff ℝ 1 c) {σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hσ : ContinuousOn σ.uncurry (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi)))
    {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∉ axisymmetricSurfaceSet a c) (i : Fin 3) :
    ContinuousOn (fun ϑ φ ↦ doubleLayerIntegrand a c σ x ϑ φ i).uncurry
      (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi)) := by
  have hr_cont : Continuous (fun p : ℝ × ℝ ↦ x - axisymmetricParam a c p.1 p.2) :=
    continuous_const.sub (continuous_axisymmetricParam_uncurry ha.continuous hc.continuous)
  have hN_cont := continuous_axisymmetricNormalVec_uncurry ha hc
  have hr_ne : ∀ p ∈ paramRect, ‖x - axisymmetricParam a c p.1 p.2‖ ^ 5 ≠ 0 := fun p hp ↦
    pow_ne_zero 5 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun heq ↦
      hx (mem_axisymmetricSurfaceSet_iff_Icc.mpr ⟨p.1, hp.1, p.2, hp.2, heq.symm⟩)))
  have hcoef : ContinuousOn (fun p : ℝ × ℝ ↦
      (-6 * ⟪x - axisymmetricParam a c p.1 p.2, σ p.1 p.2⟫_ℝ *
        ⟪x - axisymmetricParam a c p.1 p.2, axisymmetricNormalVec a c p.1 p.2⟫_ℝ /
          ‖x - axisymmetricParam a c p.1 p.2‖ ^ 5) *
        (x - axisymmetricParam a c p.1 p.2) i) paramRect :=
    ((((continuousOn_const.mul (hr_cont.continuousOn.inner hσ)).mul
      (hr_cont.continuousOn.inner hN_cont.continuousOn)).div
        ((hr_cont.norm.pow 5).continuousOn) hr_ne).mul
      ((EuclideanSpace.proj i).continuous.comp hr_cont).continuousOn)
  refine hcoef.congr fun p _ ↦ ?_; dsimp only [Function.uncurry]
  rw [doubleLayerIntegrand_eq_normalVec, stressletApply_def, PiLp.smul_apply, smul_eq_mul]

/-- Additivity of `doubleLayerPotential` for continuous densities at off-surface targets. -/
theorem doubleLayerPotential_add {a c : ℝ → ℝ} (ha : ContDiff ℝ 1 a) (hc : ContDiff ℝ 1 c)
    {σ₁ σ₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hσ₁ : ContinuousOn σ₁.uncurry (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi)))
    (hσ₂ : ContinuousOn σ₂.uncurry (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi)))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ axisymmetricSurfaceSet a c) :
    doubleLayerPotential a c (fun ϑ φ ↦ σ₁ ϑ φ + σ₂ ϑ φ) x =
      doubleLayerPotential a c σ₁ x + doubleLayerPotential a c σ₂ x := by
  ext i; simp only [doubleLayerPotential_apply, PiLp.add_apply, doubleLayerIntegrand_add]
  exact iterated_integral_add (continuousOn_doubleLayerIntegrand_apply ha hc hσ₁ hx i)
    (continuousOn_doubleLayerIntegrand_apply ha hc hσ₂ hx i)

/-- Subtractivity of `doubleLayerPotential` for continuous densities at off-surface targets. -/
theorem doubleLayerPotential_sub {a c : ℝ → ℝ} (ha : ContDiff ℝ 1 a) (hc : ContDiff ℝ 1 c)
    {σ₁ σ₂ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hσ₁ : ContinuousOn σ₁.uncurry (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi)))
    (hσ₂ : ContinuousOn σ₂.uncurry (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi)))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ axisymmetricSurfaceSet a c) :
    doubleLayerPotential a c (fun ϑ φ ↦ σ₁ ϑ φ - σ₂ ϑ φ) x =
      doubleLayerPotential a c σ₁ x - doubleLayerPotential a c σ₂ x := by
  have hneg : ContinuousOn (fun ϑ φ ↦ -σ₂ ϑ φ).uncurry paramRect := hσ₂.neg
  simp only [sub_eq_add_neg]
  rw [doubleLayerPotential_add ha hc hσ₁ hneg hx, doubleLayerPotential_neg]

/-- **Scalar component-sum decomposition of the Stokes double layer potential** for off-surface
targets $\boldsymbol{x} \notin \Gamma$. -/
theorem doubleLayerPotential_apply_eq_sum {a c : ℝ → ℝ} (ha : ContDiff ℝ 1 a) (hc : ContDiff ℝ 1 c)
    {σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hσ : ContinuousOn σ.uncurry (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi)))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ axisymmetricSurfaceSet a c) (i : Fin 3) :
    doubleLayerPotential a c σ x i =
      ∑ j : Fin 3, ∫ ϑ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        stressletSmoothFactor a c ϑ φ x i j * σ ϑ φ j /
          (surfaceSqDist a c ϑ φ x) ^ (5 / 2 : ℝ) := by
  let term : Fin 3 → ℝ → ℝ → ℝ := fun j ϑ φ ↦
    stressletSmoothFactor a c ϑ φ x i j * σ ϑ φ j / (surfaceSqDist a c ϑ φ x) ^ (5 / 2 : ℝ)
  have hterm : ∀ j : Fin 3, ContinuousOn (term j).uncurry paramRect := fun j ↦ by
    have hsingle : ContinuousOn
        (fun ϑ φ ↦ σ ϑ φ j • EuclideanSpace.single j (1 : ℝ)).uncurry paramRect :=
      ((EuclideanSpace.proj j).continuous.comp_continuousOn hσ).smul continuousOn_const
    refine (continuousOn_doubleLayerIntegrand_apply ha hc hsingle hx i).congr fun p _ ↦ ?_
    dsimp only [Function.uncurry, term]
    rw [doubleLayerIntegrand_apply_eq_sum_smoothFactor,
      Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj]) (by simp)]; simp
  have h01 : ContinuousOn (fun ϑ φ ↦ term 0 ϑ φ + term 1 ϑ φ).uncurry paramRect :=
    (hterm 0).add (hterm 1)
  rw [doubleLayerPotential_apply, Fin.sum_univ_three]
  simp_rw [show ∀ ϑ φ, doubleLayerIntegrand a c σ x ϑ φ i =
      (term 0 ϑ φ + term 1 ϑ φ) + term 2 ϑ φ from fun ϑ φ ↦ by
    rw [doubleLayerIntegrand_apply_eq_sum_smoothFactor, Fin.sum_univ_three]]
  rw [iterated_integral_add h01 (hterm 2), iterated_integral_add (hterm 0) (hterm 1)]

/-- **Constant unit-basis density identity** for $\boldsymbol{e}_j = \mathrm{single}(j, 1)$. -/
theorem doubleLayerPotential_unitBasis_apply (a c : ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    doubleLayerPotential a c (fun _ _ ↦ EuclideanSpace.single j (1 : ℝ)) x i =
      ∫ ϑ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        stressletSmoothFactor a c ϑ φ x i j / (surfaceSqDist a c ϑ φ x) ^ (5 / 2 : ℝ) := by
  rw [doubleLayerPotential_apply]
  refine intervalIntegral.integral_congr fun ϑ _ ↦ intervalIntegral.integral_congr fun φ _ ↦ ?_
  rw [doubleLayerIntegrand_apply_eq_sum_smoothFactor,
    Finset.sum_eq_single j (fun k _ hkj ↦ by simp [hkj]) (by simp)]; simp

/-- Azimuthal rotational equivariance of `doubleLayerIntegrand` under `azimuthRot α`. -/
theorem azimuthRot_doubleLayerIntegrand (α : ℝ) (a c : ℝ → ℝ)
    (σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) (ϑ ψ : ℝ) :
    azimuthRot α (doubleLayerIntegrand a c σ x ϑ (ψ + α)) =
      doubleLayerIntegrand a c (fun ϑ' ψ' ↦ azimuthRot α (σ ϑ' (ψ' + α))) (azimuthRot α x) ϑ ψ := by
  rw [doubleLayerIntegrand_eq_normalVec, doubleLayerIntegrand_eq_normalVec,
    ← stressletApply_linearIsometryEquiv (azimuthRot α), map_sub, azimuthRot_axisymmetricParam,
    azimuthRot_axisymmetricNormalVec, add_sub_cancel_right]

/-- **Azimuthal rotational equivariance of `doubleLayerPotential`** under $B_\alpha =
\mathrm{azimuthRot}\,\alpha$ for $2\pi$-periodic continuous densities at off-surface targets. -/
theorem azimuthRot_doubleLayerPotential (α : ℝ) {a c : ℝ → ℝ}
    (ha : ContDiff ℝ 1 a) (hc : ContDiff ℝ 1 c) {σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hσ_cont : ContinuousOn σ.uncurry (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi)))
    (hσ_per : ∀ ϑ ∈ Icc 0 Real.pi, Function.Periodic (σ ϑ) (2 * Real.pi))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ axisymmetricSurfaceSet a c) :
    azimuthRot α (doubleLayerPotential a c σ x) =
      doubleLayerPotential a c (fun ϑ ψ ↦ azimuthRot α (σ ϑ (ψ + α))) (azimuthRot α x) := by
  have hg_int := fun i : Fin 3 ↦ continuousOn_doubleLayerIntegrand_apply ha hc hσ_cont hx i
  have hshift : ∀ (i : Fin 3) {ϑ : ℝ}, ϑ ∈ Icc 0 Real.pi →
      (∫ φ in (0 : ℝ)..(2 * Real.pi), azimuthRot α (doubleLayerIntegrand a c σ x ϑ φ) i) =
        ∫ ψ in (0 : ℝ)..(2 * Real.pi),
          doubleLayerIntegrand a c (fun ϑ' ψ' ↦ azimuthRot α (σ ϑ' (ψ' + α)))
            (azimuthRot α x) ϑ ψ i := by
    intro i ϑ hϑ; let hfun : ℝ → ℝ := fun φ ↦ azimuthRot α (doubleLayerIntegrand a c σ x ϑ φ) i
    have hper : Function.Periodic hfun (2 * Real.pi) := fun φ ↦ by
      have hN : axisymmetricNormalVec a c ϑ (φ + 2 * Real.pi) = axisymmetricNormalVec a c ϑ φ :=
        vec3_ext (by rw [axisymmetricNormalVec_apply_zero, Real.cos_add_two_pi]; rfl)
          (by rw [axisymmetricNormalVec_apply_one, Real.sin_add_two_pi]; rfl) rfl
      dsimp only [hfun]
      rw [show doubleLayerIntegrand a c σ x ϑ (φ + 2 * Real.pi) = doubleLayerIntegrand a c σ x ϑ φ
        by rw [doubleLayerIntegrand_eq_normalVec, doubleLayerIntegrand_eq_normalVec,
          axisymmetricParam_periodic a c ϑ φ, hσ_per ϑ hϑ φ, hN]]
    change (∫ φ in (0 : ℝ)..(2 * Real.pi), hfun φ) = _
    rw [← show (∫ ψ in (0 : ℝ)..(2 * Real.pi), hfun (ψ + α)) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), hfun φ by
        rw [intervalIntegral.integral_comp_add_right hfun α, zero_add, add_comm (2 * Real.pi) α]
        simpa [zero_add] using hper.intervalIntegral_add_eq α 0]
    exact intervalIntegral.integral_congr fun ψ _ ↦
      congrArg (fun v : Vec3 ↦ v i) (azimuthRot_doubleLayerIntegrand α a c σ x ϑ ψ)
  have hlin : ∀ (c₀ c₁ : ℝ) (i : Fin 3) (hrot : ∀ v : Vec3, azimuthRot α v i = v 0 * c₀ + v 1 * c₁),
      doubleLayerPotential a c σ x 0 * c₀ + doubleLayerPotential a c σ x 1 * c₁ =
        doubleLayerPotential a c (fun ϑ ψ ↦ azimuthRot α (σ ϑ (ψ + α))) (azimuthRot α x) i := by
    intro c₀ c₁ i hrot
    have hc₀ : ContinuousOn (fun ϑ φ ↦ doubleLayerIntegrand a c σ x ϑ φ 0 * c₀).uncurry paramRect :=
      (hg_int 0).mul continuousOn_const
    have hc₁ : ContinuousOn (fun ϑ φ ↦ doubleLayerIntegrand a c σ x ϑ φ 1 * c₁).uncurry paramRect :=
      (hg_int 1).mul continuousOn_const
    simp_rw [doubleLayerPotential_apply, ← intervalIntegral.integral_mul_const]
    rw [← iterated_integral_add hc₀ hc₁]; refine intervalIntegral.integral_congr ?_
    rw [uIcc_of_le Real.pi_pos.le]; intro ϑ hϑ; dsimp only
    rw [← hshift i hϑ]; exact intervalIntegral.integral_congr fun φ _ ↦ (hrot _).symm
  refine vec3_ext (by rw [azimuthRot_apply_zero]; exact hlin _ _ 0 (azimuthRot_apply_zero α)) ?_ ?_
  · rw [azimuthRot_apply_one, show -doubleLayerPotential a c σ x 0 * Real.sin α =
        doubleLayerPotential a c σ x 0 * (-Real.sin α) by ring]
    exact hlin (-Real.sin α) (Real.cos α) 1 fun v ↦ by rw [azimuthRot_apply_one]; ring
  · rw [azimuthRot_apply_two, doubleLayerPotential_apply, doubleLayerPotential_apply]
    refine intervalIntegral.integral_congr ?_; rw [uIcc_of_le Real.pi_pos.le]; intro ϑ hϑ
    simpa [azimuthRot_apply_two] using hshift 2 hϑ

/-! ### Exterior Stresslet Gauss Identity, Sphere Benchmarks, and Density Subtraction -/

/-- **Exterior Stresslet Gauss Identity.** For $C^2$ axisymmetric profiles $(a, c)$, every constant
density $\boldsymbol{C} \in \mathbb{R}^3$, and every exterior target $\boldsymbol{x} \notin
\mathrm{axisymmetricSolidSet}\,a\,c$, $\boldsymbol{\mathcal{D}}[\boldsymbol{C}; \Gamma]
(\boldsymbol{x}) = \boldsymbol{0}$. -/
theorem doubleLayerPotential_const_exterior_eq_zero {a c : ℝ → ℝ}
    (ha : ContDiff ℝ 2 a) (hc : ContDiff ℝ 2 c) (C : EuclideanSpace ℝ (Fin 3))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ axisymmetricSolidSet a c) :
    doubleLayerPotential a c (fun _ _ ↦ C) x = 0 := by
  have hsub : axisymmetricSolidSet a c ⊆ {y | y ≠ x} := fun y hy hxy ↦ hx (hxy ▸ hy)
  ext i; rw [doubleLayerPotential_apply, PiLp.zero_apply]
  let F : Vec3 → Vec3 := fun y ↦ stressletApply (x - y) C (EuclideanSpace.single i (1 : ℝ))
  have hF : ContDiffOn ℝ 1 F {y | y ≠ x} :=
    (contDiffOn_stressletApply_source x C (EuclideanSpace.single i (1 : ℝ))).of_le (by simp)
  have hdiv : ∀ y ∈ ({y | y ≠ x} : Set Vec3), TauCeti.PDE.pointwiseDiv F y = 0 :=
    fun y hy ↦ pointwiseDiv_stressletApply_source x C (EuclideanSpace.single i (1 : ℝ)) hy
  simp_rw [show ∀ ϑ φ : ℝ, doubleLayerIntegrand a c (fun _ _ ↦ C) x ϑ φ i =
      ⟪F (axisymmetricParam a c ϑ φ), axisymmetricNormalVec a c ϑ φ⟫_ℝ from fun ϑ φ ↦ by
    rw [doubleLayerIntegrand_eq_normalVec, stressletApply_def, PiLp.smul_apply, smul_eq_mul]
    dsimp only [F]; rw [stressletApply_def, real_inner_smul_left,
      real_inner_vec3 (x - axisymmetricParam a c ϑ φ) (EuclideanSpace.single i (1 : ℝ))]
    fin_cases i <;> simp <;> ring]
  exact integral_axisymmetricNormalVec_eq_zero_of_pointwiseDiv_eq_zero ha hc isOpen_ne hsub hF hdiv

/-- Specialization of the exterior stresslet Gauss identity to any smooth axisymmetric profile. -/
theorem IsSmoothAxisymmetricProfile.doubleLayerPotential_const_exterior_eq_zero
    {a c : ℝ → ℝ} (hprof : IsSmoothAxisymmetricProfile a c) (C : EuclideanSpace ℝ (Fin 3))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ axisymmetricSolidSet a c) :
    doubleLayerPotential a c (fun _ _ ↦ C) x = 0 :=
  Papers.arxiv_2609_11778.doubleLayerPotential_const_exterior_eq_zero hprof.1 hprof.2.1 C hx

private lemma axisymmetricNormalVec_sphere (a₀ ϑ φ : ℝ) :
    axisymmetricNormalVec (fun _ ↦ a₀) (fun _ ↦ a₀) ϑ φ =
      (a₀ * Real.sin ϑ) • axisymmetricParam (fun _ ↦ a₀) (fun _ ↦ a₀) ϑ φ := by
  have hra : deriv (radialProfile fun _ ↦ a₀) ϑ = a₀ * Real.cos ϑ := by
    simpa using deriv_radialProfile (differentiableAt_const a₀)
  have hax : deriv (axialProfile fun _ ↦ a₀) ϑ = -a₀ * Real.sin ϑ := by
    simpa [neg_mul] using deriv_axialProfile (differentiableAt_const a₀)
  exact vec3_ext (by simp [axisymmetricNormalVec_apply_zero, hax]; ring)
    (by simp [axisymmetricNormalVec_apply_one, hax]; ring)
    (by simp [axisymmetricNormalVec_apply_two, hra])
private lemma norm_axisymmetricParam_sphere {a₀ : ℝ} (ha₀ : 0 ≤ a₀) (ϑ φ : ℝ) :
    ‖axisymmetricParam (fun _ ↦ a₀) (fun _ ↦ a₀) ϑ φ‖ = a₀ :=
  (sq_eq_sq₀ (norm_nonneg _) ha₀).mp (by
    rw [norm_axisymmetricParam_sq, radialProfile_apply, axialProfile_apply]
    linear_combination a₀ ^ 2 * Real.sin_sq_add_cos_sq ϑ)

private lemma doubleLayer_axial_eval {a c : ℝ → ℝ} {x : Vec3} (C : Vec3)
    (k rR rZ : ℝ → ℝ) (cVal : ℝ)
    (hdli : ∀ {ϑ : ℝ}, ϑ ∈ Ioc 0 Real.pi → ∀ φ : ℝ,
      doubleLayerIntegrand a c (fun _ _ ↦ C) x ϑ φ =
        (k ϑ * ⟪(!₂[rR ϑ * Real.cos φ, rR ϑ * Real.sin φ, rZ ϑ] : Vec3), C⟫_ℝ) •
          (!₂[rR ϑ * Real.cos φ, rR ϑ * Real.sin φ, rZ ϑ] : Vec3))
    (hXY : (∫ ϑ in (0 : ℝ)..Real.pi, k ϑ * rR ϑ ^ 2 * Real.pi) = cVal)
    (hZ : (∫ ϑ in (0 : ℝ)..Real.pi, 2 * k ϑ * rZ ϑ ^ 2 * Real.pi) = cVal) :
    doubleLayerPotential a c (fun _ _ ↦ C) x = cVal • C := by
  refine vec3_ext ?_ ?_ ?_
  · rw [doubleLayerPotential_apply, PiLp.smul_apply, smul_eq_mul, intervalIntegral_congr_Ioc
      (g := fun ϑ ↦ (k ϑ * rR ϑ ^ 2 * Real.pi) * C 0) fun ϑ hϑ ↦ by
        dsimp only; simp_rw [hdli hϑ, PiLp.smul_apply, smul_eq_mul]
        exact (integral_phi_axial_symm (k ϑ) (rR ϑ) (rZ ϑ) C).1,
      intervalIntegral.integral_mul_const, hXY]
  · rw [doubleLayerPotential_apply, PiLp.smul_apply, smul_eq_mul, intervalIntegral_congr_Ioc
      (g := fun ϑ ↦ (k ϑ * rR ϑ ^ 2 * Real.pi) * C 1) fun ϑ hϑ ↦ by
        dsimp only; simp_rw [hdli hϑ, PiLp.smul_apply, smul_eq_mul]
        exact (integral_phi_axial_symm (k ϑ) (rR ϑ) (rZ ϑ) C).2.1,
      intervalIntegral.integral_mul_const, hXY]
  · rw [doubleLayerPotential_apply, PiLp.smul_apply, smul_eq_mul, intervalIntegral_congr_Ioc
      (g := fun ϑ ↦ (2 * k ϑ * rZ ϑ ^ 2 * Real.pi) * C 2) fun ϑ hϑ ↦ by
        dsimp only; simp_rw [hdli hϑ, PiLp.smul_apply, smul_eq_mul]
        exact (integral_phi_axial_symm (k ϑ) (rR ϑ) (rZ ϑ) C).2.2,
      intervalIntegral.integral_mul_const, hZ]

/-- The origin lies inside `axisymmetricSolidSet (fun _ ↦ a₀) (fun _ ↦ a₀)` for $a_0 > 0$. -/
theorem zero_mem_axisymmetricSolidSet_sphere {a₀ : ℝ} (ha₀ : 0 < a₀) :
    (0 : EuclideanSpace ℝ (Fin 3)) ∈ axisymmetricSolidSet (fun _ ↦ a₀) (fun _ ↦ a₀) := by
  rw [axisymmetricSolidSet_sphere ha₀]; exact Metric.mem_closedBall_self ha₀.le

/-- **Interior Sphere Center Identity.** For a sphere of radius $a_0 > 0$ and any constant density
$\boldsymbol{C} \in \mathbb{R}^3$, $\boldsymbol{\mathcal{D}}[\boldsymbol{C}; S^2(a_0)]
(\boldsymbol{0}) = 8\pi \boldsymbol{C}$. -/
theorem doubleLayerPotential_sphere_const_center {a₀ : ℝ} (ha₀ : 0 < a₀)
    (C : EuclideanSpace ℝ (Fin 3)) :
    doubleLayerPotential (fun _ ↦ a₀) (fun _ ↦ a₀) (fun _ _ ↦ C) 0 = (8 * Real.pi) • C := by
  have ha0 : a₀ ≠ 0 := ha₀.ne'
  refine doubleLayer_axial_eval C (fun ϑ ↦ 6 * Real.sin ϑ / a₀ ^ 2)
    (fun ϑ ↦ a₀ * Real.sin ϑ) (fun ϑ ↦ a₀ * Real.cos ϑ) (8 * Real.pi) (fun _ φ ↦ ?_) ?_ ?_
  · rename_i ϑ _; let γ := axisymmetricParam (fun _ ↦ a₀) (fun _ ↦ a₀) ϑ φ
    have hnorm : ‖γ‖ = a₀ := norm_axisymmetricParam_sphere ha₀.le ϑ φ
    have hgg : ⟪γ, γ⟫_ℝ = a₀ ^ 2 := by rw [real_inner_self_eq_norm_sq, hnorm]
    rw [doubleLayerIntegrand_eq_normalVec, axisymmetricNormalVec_sphere, zero_sub,
      stressletApply_neg_left, stressletApply_def, real_inner_smul_right, hgg, hnorm, ← neg_smul,
      ← axisymmetricParam_def (fun _ ↦ a₀) (fun _ ↦ a₀) ϑ φ]
    exact congrArg (· • γ) (by field_simp)
  · simp_rw [show ∀ ϑ : ℝ, 6 * Real.sin ϑ / a₀ ^ 2 * (a₀ * Real.sin ϑ) ^ 2 * Real.pi =
      (6 * Real.pi) * Real.sin ϑ ^ 3 from fun ϑ ↦ by field_simp]
    rw [intervalIntegral.integral_const_mul, integral_sin_cube_pi]; ring
  · simp_rw [show ∀ ϑ : ℝ, 2 * (6 * Real.sin ϑ / a₀ ^ 2) * (a₀ * Real.cos ϑ) ^ 2 * Real.pi =
      (12 * Real.pi) * (Real.cos ϑ ^ 2 * Real.sin ϑ) from fun ϑ ↦ by field_simp; ring]
    rw [intervalIntegral.integral_const_mul, integral_cos_sq_mul_sin_pi]; ring

/-- **Interior Sphere Axial Identity.** For a sphere of radius $a_0 > 0$, any constant density
$\boldsymbol{C} \in \mathbb{R}^3$, and any interior axial target $\boldsymbol{x} = (0, 0, z)$ with
$z \in (-a_0, a_0)$, $\boldsymbol{\mathcal{D}}[\boldsymbol{C}; S^2(a_0)](\boldsymbol{x}) =
8\pi \boldsymbol{C}$. -/
theorem doubleLayerPotential_sphere_const_axial_interior {a₀ : ℝ} (ha₀ : 0 < a₀)
    (C : EuclideanSpace ℝ (Fin 3)) {z : ℝ} (hz : z ∈ Ioo (-a₀) a₀) :
    doubleLayerPotential (fun _ ↦ a₀) (fun _ ↦ a₀) (fun _ _ ↦ C) !₂[0, 0, z] =
      (8 * Real.pi) • C := by
  let x : Vec3 := !₂[0, 0, z]
  let S : ℝ → ℝ := fun ϑ ↦ a₀ ^ 2 - 2 * a₀ * z * Real.cos ϑ + z ^ 2
  let R : ℝ → ℝ := fun ϑ ↦ Real.sqrt (S ϑ)
  let w : ℝ → ℝ := fun ϑ ↦ (z - a₀ * Real.cos ϑ) / R ϑ
  have hS_pos : ∀ ϑ : ℝ, 0 < S ϑ := fun ϑ ↦ by
    have heq : S ϑ = (1 + Real.cos ϑ) / 2 * (a₀ - z) ^ 2 +
        (1 - Real.cos ϑ) / 2 * (a₀ + z) ^ 2 := by dsimp [S]; ring
    have hc1 : 0 ≤ 1 + Real.cos ϑ := by linarith [Real.neg_one_le_cos ϑ]
    have hc2 : 0 ≤ 1 - Real.cos ϑ := by linarith [Real.cos_le_one ϑ]
    have hp1 : 0 < (a₀ - z) ^ 2 := sq_pos_of_pos (by linarith [hz.2])
    have hp2 : 0 < (a₀ + z) ^ 2 := sq_pos_of_pos (by linarith [hz.1])
    rw [heq]
    rcases le_or_gt 0 (Real.cos ϑ) with hcos | hcos
    · have hle : (a₀ - z) ^ 2 / 2 ≤ (1 + Real.cos ϑ) / 2 * (a₀ - z) ^ 2 := by nlinarith
      have hnn : 0 ≤ (1 - Real.cos ϑ) / 2 * (a₀ + z) ^ 2 := mul_nonneg (by linarith) hp2.le
      linarith
    · have hle : (a₀ + z) ^ 2 / 2 ≤ (1 - Real.cos ϑ) / 2 * (a₀ + z) ^ 2 := by nlinarith
      have hnn : 0 ≤ (1 + Real.cos ϑ) / 2 * (a₀ - z) ^ 2 := mul_nonneg (by linarith) hp1.le
      linarith
  have hR_pos : ∀ ϑ : ℝ, 0 < R ϑ := fun ϑ ↦ Real.sqrt_pos.mpr (hS_pos ϑ)
  have hR_sq : ∀ ϑ : ℝ, R ϑ ^ 2 = S ϑ := fun ϑ ↦ Real.sq_sqrt (hS_pos ϑ).le
  have hw_deriv : ∀ ϑ : ℝ,
      HasDerivAt w (a₀ ^ 2 * Real.sin ϑ * (a₀ - z * Real.cos ϑ) / R ϑ ^ 3) ϑ := fun ϑ ↦ by
    have hSd : HasDerivAt S (2 * a₀ * z * Real.sin ϑ) ϑ := by
      dsimp [S]
      refine (((hasDerivAt_const ϑ (a₀ ^ 2)).sub
        ((Real.hasDerivAt_cos ϑ).const_mul (2 * a₀ * z))).add
        (hasDerivAt_const ϑ (z ^ 2))).congr_deriv (by ring)
    have hRd : HasDerivAt R (a₀ * z * Real.sin ϑ / R ϑ) ϑ :=
      (hSd.sqrt (hS_pos ϑ).ne').congr_deriv (by dsimp [R]; field_simp)
    have hnd : HasDerivAt (fun t ↦ z - a₀ * Real.cos t) (a₀ * Real.sin ϑ) ϑ :=
      ((hasDerivAt_const ϑ z).sub ((Real.hasDerivAt_cos ϑ).const_mul a₀)).congr_deriv (by ring)
    refine (hnd.div hRd (hR_pos ϑ).ne').congr_deriv ?_
    have hRn : R ϑ ≠ 0 := (hR_pos ϑ).ne'
    field_simp
    rw [hR_sq ϑ]; dsimp [S]; ring
  have hw_zero : w 0 = -1 := by
    have hR0 : R 0 = a₀ - z := by
      dsimp [R, S]; rw [Real.cos_zero, show a₀ ^ 2 - 2 * a₀ * z * 1 + z ^ 2 = (a₀ - z) ^ 2 by ring,
        Real.sqrt_sq (by linarith [hz.2])]
    dsimp [w]; rw [Real.cos_zero, mul_one, hR0]
    have hne : a₀ - z ≠ 0 := by linarith [hz.2]
    field_simp; ring
  have hw_pi : w Real.pi = 1 := by
    have hRpi : R Real.pi = a₀ + z := by
      dsimp [R, S]; rw [Real.cos_pi, show a₀ ^ 2 - 2 * a₀ * z * (-1) + z ^ 2 = (a₀ + z) ^ 2 by ring,
        Real.sqrt_sq (by linarith [hz.1])]
    dsimp [w]; rw [Real.cos_pi, hRpi]
    have hne : a₀ + z ≠ 0 := by linarith [hz.1]
    field_simp; ring
  have hdisp : ∀ ϑ φ : ℝ, x - axisymmetricParam (fun _ ↦ a₀) (fun _ ↦ a₀) ϑ φ =
      !₂[(-a₀ * Real.sin ϑ) * Real.cos φ, (-a₀ * Real.sin ϑ) * Real.sin φ,
        z - a₀ * Real.cos ϑ] := fun ϑ φ ↦
    vec3_ext (by simp [x, neg_mul]) (by simp [x, neg_mul]) (by simp [x])
  have hR_cont : Continuous R :=
    ((continuous_const.sub (continuous_const.mul Real.continuous_cos)).add continuous_const).sqrt
  have hR5_ne : ∀ ϑ : ℝ, R ϑ ^ 5 ≠ 0 := fun ϑ ↦ pow_ne_zero 5 (hR_pos ϑ).ne'
  refine doubleLayer_axial_eval C
    (fun ϑ ↦ 6 * a₀ ^ 2 * Real.sin ϑ * (a₀ - z * Real.cos ϑ) / R ϑ ^ 5)
    (fun ϑ ↦ -a₀ * Real.sin ϑ) (fun ϑ ↦ z - a₀ * Real.cos ϑ) (8 * Real.pi)
    (fun _ φ ↦ ?_) ?_ ?_
  · rename_i ϑ _; let γ := axisymmetricParam (fun _ ↦ a₀) (fun _ ↦ a₀) ϑ φ
    have hr_norm : ‖x - γ‖ = R ϑ := by
      refine (sq_eq_sq₀ (norm_nonneg _) (hR_pos ϑ).le).mp ?_
      rw [hdisp ϑ φ, norm_sq_vec3, hR_sq ϑ]; dsimp [S]
      linear_combination a₀ ^ 2 * Real.sin ϑ ^ 2 * Real.cos_sq_add_sin_sq φ +
        a₀ ^ 2 * Real.sin_sq_add_cos_sq ϑ
    have hrN : ⟪x - γ, axisymmetricNormalVec (fun _ ↦ a₀) (fun _ ↦ a₀) ϑ φ⟫_ℝ =
        -a₀ ^ 2 * Real.sin ϑ * (a₀ - z * Real.cos ϑ) := by
      rw [axisymmetricNormalVec_sphere, real_inner_smul_right, inner_sub_left,
        real_inner_self_eq_norm_sq, norm_axisymmetricParam_sphere ha₀.le, real_inner_vec3 x γ]
      simp only [x, γ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, axisymmetricParam_apply_two]; ring
    rw [doubleLayerIntegrand_eq_normalVec, stressletApply_def, hrN, hr_norm, ← hdisp ϑ φ]
    exact congrArg (· • (x - γ)) (by ring)
  · have hc_xy : Continuous (fun ϑ ↦ 6 * a₀ ^ 2 * Real.sin ϑ * (a₀ - z * Real.cos ϑ) /
        R ϑ ^ 5 * (-a₀ * Real.sin ϑ) ^ 2 * Real.pi) :=
      (((by fun_prop : Continuous fun ϑ ↦ 6 * a₀ ^ 2 * Real.sin ϑ * (a₀ - z * Real.cos ϑ)).div
        (hR_cont.pow 5) hR5_ne).mul (by fun_prop)).mul continuous_const
    rw [ftc_pi (F := fun ϑ ↦ 2 * Real.pi * (3 * w ϑ - w ϑ ^ 3)) hc_xy fun ϑ ↦ by
      refine ((((hw_deriv ϑ).const_mul 3).sub ((hw_deriv ϑ).pow 3)).const_mul
        (2 * Real.pi)).congr_deriv ?_
      have hRn : R ϑ ≠ 0 := (hR_pos ϑ).ne'
      rw [show (-a₀ * Real.sin ϑ) ^ 2 = a₀ ^ 2 * (1 - Real.cos ϑ ^ 2) by
        linear_combination a₀ ^ 2 * Real.sin_sq_add_cos_sq ϑ]
      dsimp [w]; field_simp; rw [hR_sq ϑ]; dsimp [S]; ring]
    rw [hw_pi, hw_zero]; ring
  · have hc_z : Continuous (fun ϑ ↦ 2 * (6 * a₀ ^ 2 * Real.sin ϑ * (a₀ - z * Real.cos ϑ) /
        R ϑ ^ 5) * (z - a₀ * Real.cos ϑ) ^ 2 * Real.pi) :=
      ((continuous_const.mul ((by fun_prop : Continuous fun ϑ ↦
        6 * a₀ ^ 2 * Real.sin ϑ * (a₀ - z * Real.cos ϑ)).div (hR_cont.pow 5) hR5_ne)).mul
        (by fun_prop)).mul continuous_const
    rw [ftc_pi (F := fun ϑ ↦ 4 * Real.pi * w ϑ ^ 3) hc_z fun ϑ ↦ by
      refine (((hw_deriv ϑ).pow 3).const_mul (4 * Real.pi)).congr_deriv ?_
      have hRn : R ϑ ≠ 0 := (hR_pos ϑ).ne'
      dsimp [w]; field_simp; ring]
    rw [hw_pi, hw_zero]; ring

/-- The north pole $(0, 0, a_0)$ lies on `axisymmetricSurfaceSet (fun _ ↦ a₀) (fun _ ↦ a₀)`. -/
theorem northPole_mem_axisymmetricSurfaceSet_sphere (a₀ : ℝ) :
    (!₂[0, 0, a₀] : EuclideanSpace ℝ (Fin 3)) ∈
      axisymmetricSurfaceSet (fun _ ↦ a₀) (fun _ ↦ a₀) :=
  ⟨0, ⟨le_rfl, Real.pi_pos.le⟩, 0, ⟨le_rfl, Real.two_pi_pos⟩,
    vec3_ext (by simp) (by simp) (by simp)⟩

/-- **On-Surface Sphere North-Pole Identity.** For $a_0 > 0$ and constant density $\boldsymbol{C}$,
evaluating `doubleLayerPotential` at $\boldsymbol{x}_0 = (0, 0, a_0) \in S^2(a_0)$ yields
$4\pi \boldsymbol{C}$. -/
theorem doubleLayerPotential_sphere_const_northPole {a₀ : ℝ} (ha₀ : 0 < a₀)
    (C : EuclideanSpace ℝ (Fin 3)) :
    doubleLayerPotential (fun _ ↦ a₀) (fun _ ↦ a₀) (fun _ _ ↦ C) !₂[0, 0, a₀] =
      (4 * Real.pi) • C := by
  let x₀ : Vec3 := !₂[0, 0, a₀]; have ha0 : a₀ ≠ 0 := ha₀.ne'
  have hsin_pos : ∀ {ϑ : ℝ}, ϑ ∈ Ioc 0 Real.pi → 0 < Real.sin (ϑ / 2) := fun hϑ ↦
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hϑ.1]) (by linarith [hϑ.2, Real.pi_pos])
  have hsin_two : ∀ ϑ : ℝ, Real.sin ϑ = 2 * Real.sin (ϑ / 2) * Real.cos (ϑ / 2) := fun ϑ ↦ by
    conv_lhs => rw [show ϑ = 2 * (ϑ / 2) by ring, Real.sin_two_mul]
  have hcos_two : ∀ ϑ : ℝ, 1 - Real.cos ϑ = 2 * Real.sin (ϑ / 2) ^ 2 := fun ϑ ↦ by
    conv_lhs => rw [show ϑ = 2 * (ϑ / 2) by ring, Real.cos_two_mul]
    linarith [Real.sin_sq_add_cos_sq (ϑ / 2)]
  have hdisp : ∀ ϑ φ : ℝ, x₀ - axisymmetricParam (fun _ ↦ a₀) (fun _ ↦ a₀) ϑ φ =
      !₂[(-a₀ * Real.sin ϑ) * Real.cos φ, (-a₀ * Real.sin ϑ) * Real.sin φ,
        a₀ * (1 - Real.cos ϑ)] := fun ϑ φ ↦
    vec3_ext (by simp [x₀, neg_mul]) (by simp [x₀, neg_mul]) (by simp [x₀]; ring)
  refine doubleLayer_axial_eval C
    (fun ϑ ↦ 3 * Real.cos (ϑ / 2) / (4 * a₀ ^ 2 * Real.sin (ϑ / 2) ^ 2))
    (fun ϑ ↦ -a₀ * Real.sin ϑ) (fun ϑ ↦ a₀ * (1 - Real.cos ϑ)) (4 * Real.pi)
    (fun hϑ φ ↦ ?_) ?_ ?_
  · rename_i ϑ; let γ := axisymmetricParam (fun _ ↦ a₀) (fun _ ↦ a₀) ϑ φ
    have hsp := hsin_pos hϑ; have hsn := hsp.ne'
    have hr_norm : ‖x₀ - γ‖ = 2 * a₀ * Real.sin (ϑ / 2) := by
      refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
      rw [hdisp ϑ φ, norm_sq_vec3]; dsimp
      have h1 : (-a₀ * Real.sin ϑ * Real.cos φ) ^ 2 + (-a₀ * Real.sin ϑ * Real.sin φ) ^ 2 +
          (a₀ * (1 - Real.cos ϑ)) ^ 2 = a₀ ^ 2 * (Real.sin ϑ ^ 2 + (1 - Real.cos ϑ) ^ 2) := by
        linear_combination a₀ ^ 2 * Real.sin ϑ ^ 2 * Real.cos_sq_add_sin_sq φ
      rw [h1, hsin_two ϑ, hcos_two ϑ]
      linear_combination 4 * a₀ ^ 2 * Real.sin (ϑ / 2) ^ 2 * Real.sin_sq_add_cos_sq (ϑ / 2)
    have hrN : ⟪x₀ - γ, axisymmetricNormalVec (fun _ ↦ a₀) (fun _ ↦ a₀) ϑ φ⟫_ℝ =
        -4 * a₀ ^ 3 * Real.sin (ϑ / 2) ^ 3 * Real.cos (ϑ / 2) := by
      rw [axisymmetricNormalVec_sphere, real_inner_smul_right, inner_sub_left,
        real_inner_self_eq_norm_sq, norm_axisymmetricParam_sphere ha₀.le, real_inner_vec3 x₀ γ]
      simp only [x₀, γ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons, axisymmetricParam_apply_two]
      rw [show a₀ * Real.sin ϑ * (0 * γ 0 + 0 * γ 1 + a₀ * (a₀ * Real.cos ϑ) - a₀ ^ 2) =
        -a₀ ^ 3 * Real.sin ϑ * (1 - Real.cos ϑ) by ring, hsin_two ϑ, hcos_two ϑ]; ring
    rw [doubleLayerIntegrand_eq_normalVec, stressletApply_def, hrN, hr_norm, ← hdisp ϑ φ]
    exact congrArg (· • (x₀ - γ)) (by field_simp; ring)
  · rw [intervalIntegral_congr_Ioc (g := fun ϑ ↦ Real.pi * (3 * Real.cos (ϑ / 2) ^ 3))
      (fun ϑ hϑ ↦ by dsimp only; have := (hsin_pos hϑ).ne'; rw [hsin_two ϑ]; field_simp; ring),
      intervalIntegral.integral_const_mul, integral_three_cos_half_cube_pi, mul_comm]
  · rw [intervalIntegral_congr_Ioc
      (g := fun ϑ ↦ Real.pi * (6 * (Real.sin (ϑ / 2) ^ 2 * Real.cos (ϑ / 2))))
      (fun ϑ hϑ ↦ by dsimp only; have := (hsin_pos hϑ).ne'; rw [hcos_two ϑ]; field_simp; ring),
      intervalIntegral.integral_const_mul, integral_six_sin_half_sq_mul_cos_half_pi, mul_comm]

/-- **Exact Exterior Density Subtraction** for $C^2$ axisymmetric profiles $(a, c)$ and exterior
targets $\boldsymbol{x} \notin \mathrm{axisymmetricSolidSet}\,a\,c$. -/
theorem doubleLayerPotential_sub_const_exterior {a c : ℝ → ℝ}
    (ha : ContDiff ℝ 2 a) (hc : ContDiff ℝ 2 c) {σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hσ : ContinuousOn σ.uncurry (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi)))
    (σBar : EuclideanSpace ℝ (Fin 3)) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∉ axisymmetricSolidSet a c) :
    doubleLayerPotential a c σ x = doubleLayerPotential a c (fun ϑ φ ↦ σ ϑ φ - σBar) x := by
  rw [doubleLayerPotential_sub (ha.of_le one_le_two) (hc.of_le one_le_two) hσ continuousOn_const
    (fun hmem ↦ hx (axisymmetricSurfaceSet_subset_axisymmetricSolidSet a c hmem)),
    doubleLayerPotential_const_exterior_eq_zero ha hc σBar hx, sub_zero]

/-- Vanishing of the density-subtracted integrand at $(\bar{\vartheta}, \bar{\varphi})$. -/
theorem doubleLayerIntegrand_sub_self_at_ref (a c : ℝ → ℝ)
    (σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) (θBar φBar : ℝ) :
    doubleLayerIntegrand a c (fun ϑ φ ↦ σ ϑ φ - σ θBar φBar) x θBar φBar = 0 := by
  simp [doubleLayerIntegrand_def]

/-! ### Iterated Close-Evaluation Representation -/

/-- Smooth close-evaluation numerator $g_i(\vartheta, \varphi, \boldsymbol{x}) =
-6 r_i (\boldsymbol{r} \cdot \widehat{\boldsymbol{n}})(\boldsymbol{r} \cdot \boldsymbol{\sigma})
\mathcal{J}(\vartheta, \varphi)$. -/
def closeEvalNumerator (a c : ℝ → ℝ) (σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (ϑ φ : ℝ) (i : Fin 3) : ℝ :=
  -6 * (x - axisymmetricParam a c ϑ φ) i *
    ⟪x - axisymmetricParam a c ϑ φ, axisymmetricUnitNormal a c ϑ φ⟫_ℝ *
    ⟪x - axisymmetricParam a c ϑ φ, σ ϑ φ⟫_ℝ * axisymmetricJacobian a c ϑ φ
theorem closeEvalNumerator_def (a c : ℝ → ℝ) (σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (ϑ φ : ℝ) (i : Fin 3) :
    closeEvalNumerator a c σ x ϑ φ i = -6 * (x - axisymmetricParam a c ϑ φ) i *
      ⟪x - axisymmetricParam a c ϑ φ, axisymmetricUnitNormal a c ϑ φ⟫_ℝ *
      ⟪x - axisymmetricParam a c ϑ φ, σ ϑ φ⟫_ℝ * axisymmetricJacobian a c ϑ φ := rfl
@[simp, grind =] theorem closeEvalNumerator_zero (a c : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (ϑ φ : ℝ) (i : Fin 3) :
    closeEvalNumerator a c 0 x ϑ φ i = 0 := by simp [closeEvalNumerator_def]

/-- Unnormalized-normal representation of `closeEvalNumerator`. -/
theorem closeEvalNumerator_eq_normalVec (a c : ℝ → ℝ)
    (σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) (ϑ φ : ℝ) (i : Fin 3) :
    closeEvalNumerator a c σ x ϑ φ i =
      -6 * (x - axisymmetricParam a c ϑ φ) i *
        ⟪x - axisymmetricParam a c ϑ φ, axisymmetricNormalVec a c ϑ φ⟫_ℝ *
        ⟪x - axisymmetricParam a c ϑ φ, σ ϑ φ⟫_ℝ := by
  have hJ : axisymmetricJacobian a c ϑ φ *
      ⟪x - axisymmetricParam a c ϑ φ, axisymmetricUnitNormal a c ϑ φ⟫_ℝ =
      ⟪x - axisymmetricParam a c ϑ φ, axisymmetricNormalVec a c ϑ φ⟫_ℝ := by
    rw [← real_inner_smul_right, axisymmetricJacobian_smul_axisymmetricUnitNormal]
  rw [closeEvalNumerator_def]
  linear_combination -6 * (x - axisymmetricParam a c ϑ φ) i *
    ⟪x - axisymmetricParam a c ϑ φ, σ ϑ φ⟫_ℝ * hJ

/-- Expansion of `closeEvalNumerator` in terms of `stressletSmoothFactor`. -/
theorem closeEvalNumerator_eq_sum_smoothFactor (a c : ℝ → ℝ)
    (σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) (ϑ φ : ℝ) (i : Fin 3) :
    closeEvalNumerator a c σ x ϑ φ i =
      ∑ j : Fin 3, stressletSmoothFactor a c ϑ φ x i j * σ ϑ φ j := by
  rw [closeEvalNumerator_def, real_inner_vec3 (x - axisymmetricParam a c ϑ φ) (σ ϑ φ),
    Fin.sum_univ_three]; simp only [stressletSmoothFactor_def]; ring

/-- Quotient identity expressing `doubleLayerIntegrand` via `closeEvalNumerator`. -/
theorem doubleLayerIntegrand_apply_eq_closeEvalNumerator (a c : ℝ → ℝ)
    (σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) (ϑ φ : ℝ) (i : Fin 3) :
    doubleLayerIntegrand a c σ x ϑ φ i =
      closeEvalNumerator a c σ x ϑ φ i / (surfaceSqDist a c ϑ φ x) ^ (5 / 2 : ℝ) := by
  rw [doubleLayerIntegrand_apply_eq_sum_smoothFactor, closeEvalNumerator_eq_sum_smoothFactor,
    Finset.sum_div]

/-- Inner azimuthal close-evaluation integral $U_i^\varphi(\vartheta; \boldsymbol{x})$. -/
def azimuthalCloseIntegral (a c : ℝ → ℝ) (σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (ϑ : ℝ) (i : Fin 3) : ℝ :=
  ∫ φ in (0 : ℝ)..(2 * Real.pi),
    closeEvalNumerator a c σ x ϑ φ i / (surfaceSqDist a c ϑ φ x) ^ (5 / 2 : ℝ)
theorem azimuthalCloseIntegral_def (a c : ℝ → ℝ) (σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) (ϑ : ℝ) (i : Fin 3) :
    azimuthalCloseIntegral a c σ x ϑ i = ∫ φ in (0 : ℝ)..(2 * Real.pi),
      closeEvalNumerator a c σ x ϑ φ i / (surfaceSqDist a c ϑ φ x) ^ (5 / 2 : ℝ) := rfl
@[simp, grind =] theorem azimuthalCloseIntegral_zero (a c : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3))
    (ϑ : ℝ) (i : Fin 3) :
    azimuthalCloseIntegral a c 0 x ϑ i = 0 := by simp [azimuthalCloseIntegral_def]

/-- Bridge identifying `azimuthalCloseIntegral` with `linePotentialIntegral` at $p = 5/2$. -/
theorem azimuthalCloseIntegral_eq_linePotentialIntegral (a c : ℝ → ℝ)
    (σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) (ϑ : ℝ) (i : Fin 3) :
    azimuthalCloseIntegral a c σ x ϑ i =
      linePotentialIntegral 0 (2 * Real.pi) (axisymmetricParam a c ϑ) x (5 / 2 : ℝ)
        (fun φ ↦ closeEvalNumerator a c σ x ϑ φ i) := by
  rw [azimuthalCloseIntegral_def, linePotentialIntegral_def]
  exact intervalIntegral.integral_congr fun φ _ ↦ by
    rw [linePotentialIntegrand_def, surfaceSqDist_def, curveSqDist_def]

/-- Continuity of `ϑ ↦ azimuthalCloseIntegral a c σ x ϑ i` on $[0, \pi]$ for $C^1$ profiles
$(a, c)$, continuous density $\boldsymbol{\sigma}$, and off-surface targets
$\boldsymbol{x} \notin \Gamma$. -/
theorem continuousOn_azimuthalCloseIntegral {a c : ℝ → ℝ}
    (ha : ContDiff ℝ 1 a) (hc : ContDiff ℝ 1 c)
    {σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hσ : ContinuousOn σ.uncurry (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi)))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ axisymmetricSurfaceSet a c) (i : Fin 3) :
    ContinuousOn (fun ϑ ↦ azimuthalCloseIntegral a c σ x ϑ i) (Icc 0 Real.pi) := by
  have hg := continuousOn_doubleLayerIntegrand_apply ha hc hσ hx i
  have huc := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hg
  rw [Metric.uniformContinuousOn_iff] at huc
  rw [Metric.continuousOn_iff]
  intro ϑ₀ hϑ₀ ε hε
  have hε' : 0 < ε / (2 * Real.pi + 1) := div_pos hε (by positivity)
  obtain ⟨δ, hδ, hdist⟩ := huc (ε / (2 * Real.pi + 1)) hε'
  refine ⟨δ, hδ, fun ϑ hϑ hd ↦ ?_⟩
  have heq : ∀ θ : ℝ, azimuthalCloseIntegral a c σ x θ i =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), doubleLayerIntegrand a c σ x θ φ i := fun θ ↦ by
    rw [azimuthalCloseIntegral_def]
    exact intervalIntegral.integral_congr fun φ _ ↦
      (doubleLayerIntegrand_apply_eq_closeEvalNumerator a c σ x θ φ i).symm
  rw [Real.dist_eq, heq ϑ, heq ϑ₀, ← intervalIntegral.integral_sub
    (intervalIntegrable_inner_of_continuousOn hg hϑ)
    (intervalIntegrable_inner_of_continuousOn hg hϑ₀)]
  have hbnd : ∀ φ ∈ Ioc (0 : ℝ) (2 * Real.pi),
      ‖doubleLayerIntegrand a c σ x ϑ φ i - doubleLayerIntegrand a c σ x ϑ₀ φ i‖ ≤
        ε / (2 * Real.pi + 1) := fun φ hφ ↦ by
    have hφ_cc : φ ∈ Icc (0 : ℝ) (2 * Real.pi) := Ioc_subset_Icc_self hφ
    have hp : dist (ϑ, φ) (ϑ₀, φ) < δ := by rwa [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
    exact (hdist (ϑ, φ) ⟨hϑ, hφ_cc⟩ (ϑ₀, φ) ⟨hϑ₀, hφ_cc⟩ hp).le
  have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / (2 * Real.pi + 1))
    (fun φ hφ ↦ hbnd φ (by rwa [uIoc_of_le Real.two_pi_pos.le] at hφ))
  rw [Real.norm_eq_abs, sub_zero, abs_of_pos Real.two_pi_pos] at hint_le
  have hstrict : ε / (2 * Real.pi + 1) * (2 * Real.pi) < ε := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith [Real.pi_pos]
  exact hint_le.trans_lt hstrict

/-- **Iterated Close-Evaluation Integral Representation** over $\vartheta \in [0, \pi]$. -/
theorem doubleLayerPotential_apply_eq_integral_azimuthalCloseIntegral (a c : ℝ → ℝ)
    (σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    doubleLayerPotential a c σ x i =
      ∫ ϑ in (0 : ℝ)..Real.pi, azimuthalCloseIntegral a c σ x ϑ i := by
  rw [doubleLayerPotential_apply]; refine intervalIntegral.integral_congr fun ϑ _ ↦ ?_
  rw [azimuthalCloseIntegral_def]; exact intervalIntegral.integral_congr fun φ _ ↦
    doubleLayerIntegrand_apply_eq_closeEvalNumerator a c σ x ϑ φ i

/-- Combined density-subtracted iterated close-evaluation formula for exterior targets. -/
theorem doubleLayerPotential_apply_eq_subtracted_closeEval {a c : ℝ → ℝ}
    (ha : ContDiff ℝ 2 a) (hc : ContDiff ℝ 2 c) {σ : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (hσ : ContinuousOn σ.uncurry (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi)))
    (σBar : EuclideanSpace ℝ (Fin 3)) {x : EuclideanSpace ℝ (Fin 3)}
    (hx : x ∉ axisymmetricSolidSet a c) (i : Fin 3) :
    doubleLayerPotential a c σ x i =
      ∫ ϑ in (0 : ℝ)..Real.pi,
        azimuthalCloseIntegral a c (fun ϑ' φ' ↦ σ ϑ' φ' - σBar) x ϑ i := by
  rw [doubleLayerPotential_sub_const_exterior ha hc hσ σBar hx,
    doubleLayerPotential_apply_eq_integral_azimuthalCloseIntegral]

end Papers.arxiv_2609_11778

end
