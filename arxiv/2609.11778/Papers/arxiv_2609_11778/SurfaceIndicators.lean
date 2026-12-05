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

public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Papers.arxiv_2609_11778.ComplexRoots
public import Papers.arxiv_2609_11778.LineErrorIndicators

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Quadrature Error Indicators for Surface Layer Potentials and the Stresslet Kernel

Directional quadrature error indicators for scalar surface layer potentials and the tensor-valued
Stokes double layer (stresslet) potential on axisymmetric surfaces, together with local quadratic
root approximations and Gauss–Laguerre half-line rescaling, following Sections 3.2–3.3 and
Appendix A of Krantz, Matharu, and Tornberg (`arXiv:2609.11778v1`) under standard Lean axioms.

## Main declarations
* `scalarSurfaceIntegrand`, `scalarSurfacePotential`, `polarGLNode`, `polarGLWeight`,
  `polarGLQuad`, `tensorSurfaceQuad`, `tensorSurfaceQuad_error_decomp`,
  `surfaceQuadError_le_dirErrors_add_quad`: surface layer potential, mapped polar Gauss–Legendre
  rule on $[0, \pi]$, and exact tensor-product quadrature error decomposition.
* `surfaceGeomFactorPhi`, `surfaceGeomFactorTheta`, `mappedPolarRoot`, `polarAngleOfRef`,
  `glLineIndicator_polar_scaling`: directional geometry factors and $(\pi / 2)^{1 - p}$ scaling.
* `indicatorIntegralPhi`, `indicatorIntegralTheta`, `unitSurfaceIndicatorPhi`,
  `unitSurfaceIndicatorTheta`, `scalarDensityModifier`, `surfaceDensityIndicator_le_modified`:
  reference-point unit-density directional indicators and scalar density modifier bound.
* `stressletSmoothFactorComplex`, `stressletUnitIndicatorPhi`,
  `stressletUnitIndicatorTheta`, `stressletUnitIndicator`, `stressletDensityModifier`,
  `stressletComponentIndicator`, `stressletMaxIndicator`, `stressletCollapsedIndicator`,
  `stressletMaxIndicator_le_classificationIndicator`: stresslet indicators and output collapse.
* `localQuadA`, `localQuadB`, `localQuadC`, `localQuad_discriminant_nonneg`, `localPolarRootPos`,
  `localPolarRootNeg`, `correctedLocalRoot`, `tangentAspectRatio`, `gaussLaguerreIntegrandTZPos`,
  `gaussLaguerreIntegrandGLPos`, `gaussLaguerre_tz_rescaling`, `gaussLaguerre_gl_rescaling`:
  local quadratic root formulas, reference-root correction, and Gauss–Laguerre rescaling.

## Source correspondence
* `\label{ss:error_formulas_surfaces}`,
  `\label{eq:surface_error_phi}`–`\label{eq:surface_density_modified_indicator}` (`402-643`).
* `\label{ss:tensor_indicator}`,
  `\label{eq:stresslet_unit_indicator_phi}`–`\label{eq:stresslet_classification_indicator}`
  (`manuscript.tex:645-761`).
* `\label{a:error_formulas}`, `\label{eq:Jintegrals}` (`manuscript.tex:1651-1715`).

## Formalization Notes
None.
-/

@[expose] public section
noncomputable section
open Set MeasureTheory
open scoped Matrix RealInnerProductSpace Interval

namespace Papers.arxiv_2609_11778

/-! ### Section 1: Scalar Surface Layer Potential and Tensor-Product Quadrature Decomposition -/

/-- Parametric integrand $f(\vartheta, \varphi)\sigma(\vartheta, \varphi) /
R_{\boldsymbol{\gamma}}^2(\vartheta, \varphi, \boldsymbol{x})^p$ of a scalar surface potential. -/
def scalarSurfaceIntegrand (a c : ℝ → ℝ) (p : ℝ) (f σ : ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (ϑ φ : ℝ) : ℝ := (f ϑ φ * σ ϑ φ) / (surfaceSqDist a c ϑ φ x) ^ p
theorem scalarSurfaceIntegrand_def (a c : ℝ → ℝ) (p : ℝ) (f σ : ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (ϑ φ : ℝ) :
    scalarSurfaceIntegrand a c p f σ x ϑ φ = (f ϑ φ * σ ϑ φ) / (surfaceSqDist a c ϑ φ x) ^ p := rfl
@[simp, grind =] theorem scalarSurfaceIntegrand_apply (a c : ℝ → ℝ) (p : ℝ) (f σ : ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (ϑ φ : ℝ) :
    scalarSurfaceIntegrand a c p f σ x ϑ φ = (f ϑ φ * σ ϑ φ) / (surfaceSqDist a c ϑ φ x) ^ p := rfl
/-- Azimuthal slice bridge from `scalarSurfaceIntegrand` to `linePotentialIntegrand`. -/
theorem scalarSurfaceIntegrand_eq_azimuthal (a c : ℝ → ℝ) (p : ℝ) (f σ : ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (ϑ φ : ℝ) : scalarSurfaceIntegrand a c p f σ x ϑ φ =
      linePotentialIntegrand (axisymmetricParam a c ϑ) x p (fun φ' ↦ f ϑ φ' * σ ϑ φ') φ := by
  rw [scalarSurfaceIntegrand_def, linePotentialIntegrand_def, curveSqDist_def, surfaceSqDist_def]
/-- Polar slice bridge from `scalarSurfaceIntegrand` to `linePotentialIntegrand`. -/
theorem scalarSurfaceIntegrand_eq_polar (a c : ℝ → ℝ) (p : ℝ) (f σ : ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) (ϑ φ : ℝ) : scalarSurfaceIntegrand a c p f σ x ϑ φ =
      linePotentialIntegrand (fun ϑ' ↦ axisymmetricParam a c ϑ' φ) x p
        (fun ϑ' ↦ f ϑ' φ * σ ϑ' φ) ϑ := by
  rw [scalarSurfaceIntegrand_def, linePotentialIntegrand_def, curveSqDist_def, surfaceSqDist_def]
/-- Scalar surface layer potential $U_p[f\sigma](x)$ over $[0, \pi] \times [0, 2\pi]$. -/
def scalarSurfacePotential (a c : ℝ → ℝ) (p : ℝ) (f σ : ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ ϑ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), scalarSurfaceIntegrand a c p f σ x ϑ φ
theorem scalarSurfacePotential_def (a c : ℝ → ℝ) (p : ℝ) (f σ : ℝ → ℝ → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : scalarSurfacePotential a c p f σ x =
      ∫ ϑ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi),
        scalarSurfaceIntegrand a c p f σ x ϑ φ := rfl
/-- Mapped `(nθ + 1)`-point Gauss–Legendre polar node $\theta_s = \frac{\pi}{2}(t_s + 1)$. -/
def polarGLNode (nθ : ℕ) (s : Fin (nθ + 1)) : ℝ := (Real.pi / 2) * (gaussLegendreIccNode nθ s + 1)
theorem polarGLNode_def (nθ : ℕ) (s : Fin (nθ + 1)) :
    polarGLNode nθ s = (Real.pi / 2) * (gaussLegendreIccNode nθ s + 1) := rfl
/-- Every `polarGLNode` lies strictly inside $(0, \pi)$. -/
theorem polarGLNode_mem_Ioo (nθ : ℕ) (s : Fin (nθ + 1)) : polarGLNode nθ s ∈ Ioo 0 Real.pi := by
  have ht := gaussLegendreIccNode_mem_Ioo nθ s; rw [polarGLNode_def]
  exact ⟨mul_pos (by positivity) (by linarith [ht.1]), by nlinarith [Real.pi_pos, ht.2]⟩
/-- Every `polarGLNode` lies in $[0, \pi]$. -/
theorem polarGLNode_mem_Icc (nθ : ℕ) (s : Fin (nθ + 1)) : polarGLNode nθ s ∈ Icc 0 Real.pi :=
  Ioo_subset_Icc_self (polarGLNode_mem_Ioo nθ s)
/-- Mapped `(nθ + 1)`-point Gauss–Legendre polar weight $w_s^\theta = \frac{\pi}{2} w_s$. -/
def polarGLWeight (nθ : ℕ) (s : Fin (nθ + 1)) : ℝ := (Real.pi / 2) * gaussLegendreIccWeight nθ s
theorem polarGLWeight_def (nθ : ℕ) (s : Fin (nθ + 1)) :
    polarGLWeight nθ s = (Real.pi / 2) * gaussLegendreIccWeight nθ s := rfl
/-- Every `polarGLWeight` is strictly positive. -/
theorem polarGLWeight_pos (nθ : ℕ) (s : Fin (nθ + 1)) : 0 < polarGLWeight nθ s :=
  mul_pos (by positivity) (gaussLegendreIccWeight_pos nθ s)
/-- The polar Gauss–Legendre weights on $[0, \pi]$ sum to $\pi$. -/
theorem sum_polarGLWeight (nθ : ℕ) : ∑ s : Fin (nθ + 1), polarGLWeight nθ s = Real.pi := by
  simp_rw [polarGLWeight_def, ← Finset.mul_sum, sum_gaussLegendreIccWeight]; ring
/-- Mapped Gauss–Legendre quadrature $Q_{n_\theta}^{\mathrm{GL}}$ on $[0, \pi]$. -/
def polarGLQuad (nθ : ℕ) (g : ℝ → ℝ) : ℝ := lineQuadApprox (polarGLNode nθ) (polarGLWeight nθ) g
theorem polarGLQuad_def (nθ : ℕ) (g : ℝ → ℝ) :
    polarGLQuad nθ g = lineQuadApprox (polarGLNode nθ) (polarGLWeight nθ) g := rfl
/-- Rescaling bridge from `polarGLQuad` on $[0, \pi]$ to $[-1, 1]$ Gauss–Legendre quadrature. -/
theorem polarGLQuad_eq_ref (nθ : ℕ) (g : ℝ → ℝ) :
    polarGLQuad nθ g = (Real.pi / 2) * lineQuadApprox (gaussLegendreIccNode nθ)
      (gaussLegendreIccWeight nθ) (fun t ↦ g ((Real.pi / 2) * (t + 1))) := by
  rw [polarGLQuad_def, lineQuadApprox_def, lineQuadApprox_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun s _ ↦ by rw [polarGLNode_def, polarGLWeight_def]; ring
private lemma polarGLQuad_sub (nθ : ℕ) (g₁ g₂ : ℝ → ℝ) :
    polarGLQuad nθ (fun ϑ ↦ g₁ ϑ - g₂ ϑ) = polarGLQuad nθ g₁ - polarGLQuad nθ g₂ := by
  simp only [polarGLQuad_def, lineQuadApprox_def, sub_mul, Finset.sum_sub_distrib]
private lemma intervalIntegrable_finset_sum {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ S, IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun x ↦ ∑ i ∈ S, f i x) volume a b := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j T hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j T)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
private lemma integral_finset_sum_interval {ι : Type*} (S : Finset ι) {f : ι → ℝ → ℝ} {a b : ℝ}
    (hf : ∀ i ∈ S, IntervalIntegrable (f i) volume a b) :
    (∫ x in a..b, ∑ i ∈ S, f i x) = ∑ i ∈ S, ∫ x in a..b, f i x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert j T hj ih =>
    have hT : ∀ i ∈ T, IntervalIntegrable (f i) volume a b :=
      fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert hj]
    rw [intervalIntegral.integral_add (hf j (Finset.mem_insert_self j T))
      (intervalIntegrable_finset_sum T hT), ih hT]
/-- Tensor-product surface quadrature $Q_{n_\theta}^{\mathrm{GL}} Q_{n_\phi}^{\mathrm{TZ}}[v]$. -/
def tensorSurfaceQuad (nθ nφ : ℕ) (v : ℝ → ℝ → ℝ) : ℝ :=
  polarGLQuad nθ (fun ϑ ↦ periodicTrapezoidalQuad nφ (v ϑ))
theorem tensorSurfaceQuad_def (nθ nφ : ℕ) (v : ℝ → ℝ → ℝ) :
    tensorSurfaceQuad nθ nφ v = polarGLQuad nθ (fun ϑ ↦ periodicTrapezoidalQuad nφ (v ϑ)) := rfl
/-- Commutativity of polar and azimuthal finite sums in `tensorSurfaceQuad`. -/
theorem tensorSurfaceQuad_comm (nθ nφ : ℕ) (v : ℝ → ℝ → ℝ) :
    tensorSurfaceQuad nθ nφ v =
      periodicTrapezoidalQuad nφ (fun φ ↦ polarGLQuad nθ (fun ϑ ↦ v ϑ φ)) := by
  simp only [tensorSurfaceQuad_def, polarGLQuad_def, periodicTrapezoidalQuad_def,
    lineQuadApprox_def, Finset.sum_mul]
  rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
/-- Total tensor-product surface quadrature error. -/
def surfaceQuadError (nθ nφ : ℕ) (v : ℝ → ℝ → ℝ) : ℝ :=
  |(∫ ϑ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), v ϑ φ) - tensorSurfaceQuad nθ nφ v|
theorem surfaceQuadError_def (nθ nφ : ℕ) (v : ℝ → ℝ → ℝ) : surfaceQuadError nθ nφ v =
    |(∫ ϑ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), v ϑ φ) - tensorSurfaceQuad nθ nφ v| :=
  rfl
/-- Integrated azimuthal quadrature error on $[0, \pi]$. -/
def surfaceDirQuadErrorPhi (nφ : ℕ) (v : ℝ → ℝ → ℝ) : ℝ :=
  ∫ ϑ in (0 : ℝ)..Real.pi,
    |(∫ φ in (0 : ℝ)..(2 * Real.pi), v ϑ φ) - periodicTrapezoidalQuad nφ (v ϑ)|
theorem surfaceDirQuadErrorPhi_def (nφ : ℕ) (v : ℝ → ℝ → ℝ) : surfaceDirQuadErrorPhi nφ v =
    ∫ ϑ in (0 : ℝ)..Real.pi,
      |(∫ φ in (0 : ℝ)..(2 * Real.pi), v ϑ φ) - periodicTrapezoidalQuad nφ (v ϑ)| := rfl
/-- Integrated polar quadrature error on $[0, 2\pi]$. -/
def surfaceDirQuadErrorTheta (nθ : ℕ) (v : ℝ → ℝ → ℝ) : ℝ :=
  ∫ φ in (0 : ℝ)..(2 * Real.pi),
    |(∫ ϑ in (0 : ℝ)..Real.pi, v ϑ φ) - polarGLQuad nθ (fun ϑ ↦ v ϑ φ)|
theorem surfaceDirQuadErrorTheta_def (nθ : ℕ) (v : ℝ → ℝ → ℝ) : surfaceDirQuadErrorTheta nθ v =
    ∫ φ in (0 : ℝ)..(2 * Real.pi),
      |(∫ ϑ in (0 : ℝ)..Real.pi, v ϑ φ) - polarGLQuad nθ (fun ϑ ↦ v ϑ φ)| := rfl
private lemma intervalIntegrable_slice_phi {v : ℝ → ℝ → ℝ}
    (hv : ContinuousOn v.uncurry (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi)))
    {ϑ : ℝ} (hϑ : ϑ ∈ Icc 0 Real.pi) : IntervalIntegrable (v ϑ) volume 0 (2 * Real.pi) := by
  refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le Real.two_pi_pos.le]
  exact hv.comp (continuousOn_const.prodMk continuousOn_id) fun φ hφ ↦ ⟨hϑ, hφ⟩
private lemma intervalIntegrable_slice_theta {v : ℝ → ℝ → ℝ}
    (hv : ContinuousOn v.uncurry (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi)))
    {φ : ℝ} (hφ : φ ∈ Icc 0 (2 * Real.pi)) :
    IntervalIntegrable (fun ϑ ↦ v ϑ φ) volume 0 Real.pi := by
  refine ContinuousOn.intervalIntegrable ?_; rw [uIcc_of_le Real.pi_pos.le]
  exact hv.comp (continuousOn_id.prodMk continuousOn_const) fun ϑ hϑ ↦ ⟨hϑ, hφ⟩
private lemma intervalIntegrable_outer_phi {v : ℝ → ℝ → ℝ}
    (hv : ContinuousOn v.uncurry (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi))) :
    IntervalIntegrable (fun ϑ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), v ϑ φ) volume 0 Real.pi := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le]
  have hint : IntegrableOn v.uncurry (Ioc 0 Real.pi ×ˢ Ioc 0 (2 * Real.pi)) :=
    (hv.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint
  simpa [IntegrableOn, Function.uncurry_def,
    intervalIntegral.integral_of_le Real.two_pi_pos.le] using hint.integral_prod_left
private lemma intervalIntegrable_outer_theta {v : ℝ → ℝ → ℝ}
    (hv : ContinuousOn v.uncurry (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi))) :
    IntervalIntegrable (fun φ ↦ ∫ ϑ in (0 : ℝ)..Real.pi, v ϑ φ) volume 0 (2 * Real.pi) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.two_pi_pos.le]
  have hv_swap : ContinuousOn (fun p : ℝ × ℝ ↦ v p.2 p.1)
      (Icc 0 (2 * Real.pi) ×ˢ Icc 0 Real.pi) :=
    hv.comp continuous_swap.continuousOn
      fun (p : ℝ × ℝ) (hp : p ∈ Icc 0 (2 * Real.pi) ×ˢ Icc 0 Real.pi) ↦ ⟨hp.2, hp.1⟩
  have hint : IntegrableOn (fun p : ℝ × ℝ ↦ v p.2 p.1)
      (Ioc 0 (2 * Real.pi) ×ˢ Ioc 0 Real.pi) :=
    (hv_swap.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hint
  simpa [IntegrableOn, intervalIntegral.integral_of_le Real.pi_pos.le] using hint.integral_prod_left
/-- Symmetric decomposition of the tensor-product surface quadrature error into azimuthal, polar,
and quadratic cross-error terms for continuous integrands on $[0, \pi] \times [0, 2\pi]$. -/
theorem tensorSurfaceQuad_error_decomp (nθ nφ : ℕ) {v : ℝ → ℝ → ℝ}
    (hv : ContinuousOn v.uncurry (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi))) :
    let ePhi := fun ϑ ↦ (∫ φ in (0 : ℝ)..(2 * Real.pi), v ϑ φ) - periodicTrapezoidalQuad nφ (v ϑ)
    let eTheta := fun φ ↦ (∫ ϑ in (0 : ℝ)..Real.pi, v ϑ φ) - polarGLQuad nθ (fun ϑ ↦ v ϑ φ)
    (∫ ϑ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), v ϑ φ) - tensorSurfaceQuad nθ nφ v =
      (∫ ϑ in (0 : ℝ)..Real.pi, ePhi ϑ) + (∫ φ in (0 : ℝ)..(2 * Real.pi), eTheta φ) -
        ((∫ ϑ in (0 : ℝ)..Real.pi, ePhi ϑ) - polarGLQuad nθ ePhi) := by
  intro ePhi eTheta
  have hfub : (∫ ϑ in (0 : ℝ)..Real.pi, ∫ φ in (0 : ℝ)..(2 * Real.pi), v ϑ φ) =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), ∫ ϑ in (0 : ℝ)..Real.pi, v ϑ φ := by
    refine intervalIntegral_intervalIntegral_swap ?_
    rw [uIoc_of_le Real.pi_pos.le, uIoc_of_le Real.two_pi_pos.le]
    exact (hv.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
  have hQφ : IntervalIntegrable (fun ϑ ↦ periodicTrapezoidalQuad nφ (v ϑ)) volume 0 Real.pi := by
    simp only [periodicTrapezoidalQuad_def, lineQuadApprox_def]
    exact intervalIntegrable_finset_sum Finset.univ fun t _ ↦
      (intervalIntegrable_slice_theta hv
        (Ico_subset_Icc_self (periodicTrapezoidalNode_mem_Ico t))).mul_const _
  have hv_nodes : ∀ s : Fin (nθ + 1),
      IntervalIntegrable (v (polarGLNode nθ s)) volume 0 (2 * Real.pi) :=
    fun s ↦ intervalIntegrable_slice_phi hv (polarGLNode_mem_Icc nθ s)
  have hQϑ_int : IntervalIntegrable (fun φ ↦ polarGLQuad nθ (fun ϑ ↦ v ϑ φ))
      volume 0 (2 * Real.pi) := by
    simp only [polarGLQuad_def, lineQuadApprox_def]
    exact intervalIntegrable_finset_sum Finset.univ fun s _ ↦ (hv_nodes s).mul_const _
  have hQϑ_swap : (∫ φ in (0 : ℝ)..(2 * Real.pi), polarGLQuad nθ (fun ϑ ↦ v ϑ φ)) =
      polarGLQuad nθ (fun ϑ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), v ϑ φ) := by
    simp only [polarGLQuad_def, lineQuadApprox_def]
    rw [integral_finset_sum_interval Finset.univ fun s _ ↦ (hv_nodes s).mul_const _]
    exact Finset.sum_congr rfl fun s _ ↦ intervalIntegral.integral_mul_const _ _
  have hsub1 := intervalIntegral.integral_sub (intervalIntegrable_outer_phi hv) hQφ
  have hsub2 := intervalIntegral.integral_sub (intervalIntegrable_outer_theta hv) hQϑ_int
  have hQ_sub : polarGLQuad nθ ePhi =
      polarGLQuad nθ (fun ϑ ↦ ∫ φ in (0 : ℝ)..(2 * Real.pi), v ϑ φ) -
        tensorSurfaceQuad nθ nφ v := polarGLQuad_sub nθ _ _
  dsimp only [ePhi, eTheta]; rw [hsub1, hsub2, hQϑ_swap, hQ_sub, ← hfub]; ring
/-- Triangle-inequality bound decomposing `surfaceQuadError` into directional errors plus quadratic
cross-error magnitude for continuous integrands on $[0, \pi] \times [0, 2\pi]$. -/
theorem surfaceQuadError_le_dirErrors_add_quad (nθ nφ : ℕ) {v : ℝ → ℝ → ℝ}
    (hv : ContinuousOn v.uncurry (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi))) :
    let ePhi := fun ϑ ↦ (∫ φ in (0 : ℝ)..(2 * Real.pi), v ϑ φ) - periodicTrapezoidalQuad nφ (v ϑ)
    surfaceQuadError nθ nφ v ≤ surfaceDirQuadErrorPhi nφ v + surfaceDirQuadErrorTheta nθ v +
      |(∫ ϑ in (0 : ℝ)..Real.pi, ePhi ϑ) - polarGLQuad nθ ePhi| := by
  intro ePhi
  let eTheta := fun φ ↦ (∫ ϑ in (0 : ℝ)..Real.pi, v ϑ φ) - polarGLQuad nθ (fun ϑ ↦ v ϑ φ)
  have hdecomp := tensorSurfaceQuad_error_decomp nθ nφ hv
  dsimp only at hdecomp
  have hbPhi : |∫ ϑ in (0 : ℝ)..Real.pi, ePhi ϑ| ≤ surfaceDirQuadErrorPhi nφ v :=
    intervalIntegral.abs_integral_le_integral_abs Real.pi_pos.le
  have hbTheta : |∫ φ in (0 : ℝ)..(2 * Real.pi), eTheta φ| ≤ surfaceDirQuadErrorTheta nθ v :=
    intervalIntegral.abs_integral_le_integral_abs (by positivity)
  rw [surfaceQuadError_def, hdecomp]
  linarith [abs_sub ((∫ ϑ in (0 : ℝ)..Real.pi, ePhi ϑ) + ∫ φ in (0 : ℝ)..(2 * Real.pi), eTheta φ)
    ((∫ ϑ in (0 : ℝ)..Real.pi, ePhi ϑ) - polarGLQuad nθ ePhi),
    abs_add_le (∫ ϑ in (0 : ℝ)..Real.pi, ePhi ϑ) (∫ φ in (0 : ℝ)..(2 * Real.pi), eTheta φ)]
/-- Specialization of `surfaceQuadError_le_dirErrors_add_quad` to `scalarSurfaceIntegrand` at any
off-surface target $x \notin \mathrm{axisymmetricSurfaceSet}\,a\,c$. -/
theorem surfaceQuadError_scalarSurfaceIntegrand_le (nθ nφ : ℕ) {a c : ℝ → ℝ}
    (ha : ContinuousOn a (Icc 0 Real.pi)) (hc : ContinuousOn c (Icc 0 Real.pi)) (p : ℝ)
    {f σ : ℝ → ℝ → ℝ} (hf : ContinuousOn f.uncurry (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi)))
    (hσ : ContinuousOn σ.uncurry (Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi)))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∉ axisymmetricSurfaceSet a c) :
    let v := scalarSurfaceIntegrand a c p f σ x
    let ePhi := fun ϑ ↦ (∫ φ in (0 : ℝ)..(2 * Real.pi), v ϑ φ) - periodicTrapezoidalQuad nφ (v ϑ)
    surfaceQuadError nθ nφ v ≤ surfaceDirQuadErrorPhi nφ v + surfaceDirQuadErrorTheta nθ v +
      |(∫ ϑ in (0 : ℝ)..Real.pi, ePhi ϑ) - polarGLQuad nθ ePhi| := by
  let R : Set (ℝ × ℝ) := Icc 0 Real.pi ×ˢ Icc 0 (2 * Real.pi)
  have ha_fst : ContinuousOn (fun q : ℝ × ℝ ↦ a q.1) R :=
    ha.comp continuousOn_fst fun (q : ℝ × ℝ) (hq : q ∈ R) ↦ hq.1
  have hc_fst : ContinuousOn (fun q : ℝ × ℝ ↦ c q.1) R :=
    hc.comp continuousOn_fst fun (q : ℝ × ℝ) (hq : q ∈ R) ↦ hq.1
  have hγ : ContinuousOn (fun q : ℝ × ℝ ↦ axisymmetricParam a c q.1 q.2) R := by
    have h0 : ContinuousOn (fun q : ℝ × ℝ ↦ a q.1 * Real.sin q.1 * Real.cos q.2) R :=
      (ha_fst.mul (Real.continuous_sin.comp continuous_fst).continuousOn).mul
        (Real.continuous_cos.comp continuous_snd).continuousOn
    have h1 : ContinuousOn (fun q : ℝ × ℝ ↦ a q.1 * Real.sin q.1 * Real.sin q.2) R :=
      (ha_fst.mul (Real.continuous_sin.comp continuous_fst).continuousOn).mul
        (Real.continuous_sin.comp continuous_snd).continuousOn
    have h2 : ContinuousOn (fun q : ℝ × ℝ ↦ c q.1 * Real.cos q.1) R :=
      hc_fst.mul (Real.continuous_cos.comp continuous_fst).continuousOn
    rw [funext fun q : ℝ × ℝ ↦ axisymmetricParam_def a c q.1 q.2]
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.continuous.comp_continuousOn
      (continuousOn_pi.mpr fun i ↦ ?_)
    fin_cases i <;> assumption
  have hsq : ContinuousOn (fun q : ℝ × ℝ ↦ surfaceSqDist a c q.1 q.2 x) R :=
    (((hγ.sub (continuousOn_const (c := x))).norm.pow 2)).congr fun q _ ↦
      surfaceSqDist_eq_norm_sq a c q.1 q.2 x
  have hrpow : ContinuousOn (fun q : ℝ × ℝ ↦ (surfaceSqDist a c q.1 q.2 x) ^ p) R :=
    hsq.rpow_const fun q hq ↦ Or.inl (surfaceSqDist_pos_of_notMem hq.1 q.2 hx).ne'
  have hv : ContinuousOn (scalarSurfaceIntegrand a c p f σ x).uncurry R :=
    (hf.mul hσ).div hrpow fun q hq ↦
      (Real.rpow_pos_of_pos (surfaceSqDist_pos_of_notMem hq.1 q.2 hx) p).ne'
  exact surfaceQuadError_le_dirErrors_add_quad nθ nφ hv

/-! ### Section 2: Directional Geometry Factors, Polar Scaling, and Scalar Surface Indicators -/

/-- Azimuthal complex geometry factor $G_\varphi(\vartheta, \varphi)$. -/
def surfaceGeomFactorPhi (a c : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (ϑ : ℝ) (φ : ℂ) : ℂ :=
  curveGeomFactor (azimuthalCurveComplex a c ϑ) x φ
theorem surfaceGeomFactorPhi_def (a c : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 3)) (ϑ : ℝ) (φ : ℂ) :
    surfaceGeomFactorPhi a c x ϑ φ = curveGeomFactor (azimuthalCurveComplex a c ϑ) x φ := rfl
/-- Polar complex geometry factor $G_\vartheta(\vartheta, \varphi)$. -/
def surfaceGeomFactorTheta (aC cC : ℂ → ℂ) (x : EuclideanSpace ℝ (Fin 3)) (ϑ : ℂ) (φ : ℝ) : ℂ :=
  curveGeomFactor (polarCurveComplex aC cC φ) x ϑ
theorem surfaceGeomFactorTheta_def (aC cC : ℂ → ℂ) (x : EuclideanSpace ℝ (Fin 3)) (ϑ : ℂ)
    (φ : ℝ) :
    surfaceGeomFactorTheta aC cC x ϑ φ = curveGeomFactor (polarCurveComplex aC cC φ) x ϑ := rfl
/-- Affine map $t_0(\vartheta_0) = 2\vartheta_0 / \pi - 1$ sending $[0, \pi]$ to $[-1, 1]$. -/
def mappedPolarRoot (ϑ₀ : ℂ) : ℂ := 2 * ϑ₀ / (Real.pi : ℂ) - 1
theorem mappedPolarRoot_def (ϑ₀ : ℂ) : mappedPolarRoot ϑ₀ = 2 * ϑ₀ / (Real.pi : ℂ) - 1 := rfl
@[simp, grind =] theorem mappedPolarRoot_conj (ϑ₀ : ℂ) :
    mappedPolarRoot (starRingEnd ℂ ϑ₀) = starRingEnd ℂ (mappedPolarRoot ϑ₀) := by
  rw [mappedPolarRoot_def, mappedPolarRoot_def]; simp [map_sub, map_div₀, map_mul, map_ofNat]
/-- Inverse affine map $\vartheta(t) = \frac{\pi}{2}(t + 1)$ sending $[-1, 1]$ to $[0, \pi]$. -/
def polarAngleOfRef (t : ℂ) : ℂ := ((Real.pi / 2 : ℝ) : ℂ) * (t + 1)
theorem polarAngleOfRef_def (t : ℂ) : polarAngleOfRef t = ((Real.pi / 2 : ℝ) : ℂ) * (t + 1) := rfl
@[simp, grind =] theorem polarAngleOfRef_mappedPolarRoot (ϑ₀ : ℂ) :
    polarAngleOfRef (mappedPolarRoot ϑ₀) = ϑ₀ := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [polarAngleOfRef_def, mappedPolarRoot_def]; push_cast; field_simp; ring
@[simp, grind =] theorem mappedPolarRoot_polarAngleOfRef (t : ℂ) :
    mappedPolarRoot (polarAngleOfRef t) = t := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [mappedPolarRoot_def, polarAngleOfRef_def]; push_cast; field_simp; ring
/-- Chain-rule rescaling of `curveGeomFactor` under $\vartheta(t) = \frac{\pi}{2}(t + 1)$. -/
theorem curveGeomFactor_polarAngleOfRef {aC cC : ℂ → ℂ} {φ : ℝ} {ϑ₀ : ℂ}
    (hy : ∀ i : Fin 3, DifferentiableAt ℂ (fun ϑ ↦ polarCurveComplex aC cC φ ϑ i) ϑ₀)
    (x : EuclideanSpace ℝ (Fin 3)) :
    curveGeomFactor (fun t ↦ polarCurveComplex aC cC φ (polarAngleOfRef t)) x
      (mappedPolarRoot ϑ₀) = ((Real.pi / 2 : ℝ) : ℂ)⁻¹ * surfaceGeomFactorTheta aC cC x ϑ₀ φ := by
  have href : ∀ t : ℂ, HasDerivAt polarAngleOfRef ((Real.pi / 2 : ℝ) : ℂ) t := fun t ↦ by
    rw [funext polarAngleOfRef_def]
    simpa using (((hasDerivAt_id t).add_const (1 : ℂ)).const_mul ((Real.pi / 2 : ℝ) : ℂ))
  have hderiv : ∀ i : Fin 3,
      deriv (fun t ↦ polarCurveComplex aC cC φ (polarAngleOfRef t) i) (mappedPolarRoot ϑ₀) =
        deriv (fun ϑ ↦ polarCurveComplex aC cC φ ϑ i) ϑ₀ * ((Real.pi / 2 : ℝ) : ℂ) := fun i ↦ by
    have hi : DifferentiableAt ℂ (fun ϑ ↦ polarCurveComplex aC cC φ ϑ i)
        (polarAngleOfRef (mappedPolarRoot ϑ₀)) := by
      rw [polarAngleOfRef_mappedPolarRoot]; exact hy i
    have hc := (hi.hasDerivAt.comp (mappedPolarRoot ϑ₀) (href (mappedPolarRoot ϑ₀))).deriv
    rw [polarAngleOfRef_mappedPolarRoot] at hc; exact hc
  rw [curveGeomFactor_def, surfaceGeomFactorTheta_def, curveGeomFactor_def,
    polarAngleOfRef_mappedPolarRoot]
  have hsum : 2 * ∑ i : Fin 3, (polarCurveComplex aC cC φ ϑ₀ i - (x i : ℂ)) *
        deriv (fun t ↦ polarCurveComplex aC cC φ (polarAngleOfRef t) i) (mappedPolarRoot ϑ₀) =
      ((Real.pi / 2 : ℝ) : ℂ) * (2 * ∑ i : Fin 3, (polarCurveComplex aC cC φ ϑ₀ i - (x i : ℂ)) *
        deriv (fun ϑ ↦ polarCurveComplex aC cC φ ϑ i) ϑ₀) := by
    simp_rw [hderiv, ← mul_assoc, ← Finset.sum_mul]; ring
  rw [hsum, mul_inv]
/-- Exact $(\pi / 2)^{1 - p}$ change-of-variables scaling for the polar Gauss–Legendre 1D error
indicator under $\vartheta(t) = \frac{\pi}{2}(t + 1)$. -/
theorem glLineIndicator_polar_scaling (nθ : ℕ) (p : ℝ) (h : ℂ → ℂ) {aC cC : ℂ → ℂ} {φ : ℝ}
    {ϑ₀ : ℂ} (hy : ∀ i : Fin 3, DifferentiableAt ℂ (fun ϑ ↦ polarCurveComplex aC cC φ ϑ i) ϑ₀)
    (x : EuclideanSpace ℝ (Fin 3)) :
    glLineIndicator nθ p (fun t ↦ ((Real.pi / 2 : ℝ) : ℂ) * h (polarAngleOfRef t))
      (fun t ↦ polarCurveComplex aC cC φ (polarAngleOfRef t)) x (mappedPolarRoot ϑ₀) =
      (Real.pi / 2) ^ (1 - p) * ‖h ϑ₀‖ * ‖surfaceGeomFactorTheta aC cC x ϑ₀ φ‖ ^ p *
        glRootFactor nθ p (mappedPolarRoot ϑ₀) := by
  have hc_pos : 0 < Real.pi / 2 := by positivity
  rw [glLineIndicator_def, polarAngleOfRef_mappedPolarRoot, curveGeomFactor_polarAngleOfRef hy x,
    norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hc_pos.le,
    Real.mul_rpow (inv_nonneg.mpr hc_pos.le) (norm_nonneg _), Real.inv_rpow hc_pos.le,
    ← Real.rpow_neg hc_pos.le]
  have hpow : (Real.pi / 2) * (Real.pi / 2) ^ (-p) = (Real.pi / 2) ^ (1 - p) := by
    rw [sub_eq_add_neg, Real.rpow_add hc_pos, Real.rpow_one]
  calc (Real.pi / 2 * ‖h ϑ₀‖) * ((Real.pi / 2) ^ (-p) * ‖surfaceGeomFactorTheta aC cC x ϑ₀ φ‖ ^ p) *
        glRootFactor nθ p (mappedPolarRoot ϑ₀)
      = ((Real.pi / 2) * (Real.pi / 2) ^ (-p)) * ‖h ϑ₀‖ *
          ‖surfaceGeomFactorTheta aC cC x ϑ₀ φ‖ ^ p * glRootFactor nθ p (mappedPolarRoot ϑ₀) :=
        by ring
    _ = (Real.pi / 2) ^ (1 - p) * ‖h ϑ₀‖ * ‖surfaceGeomFactorTheta aC cC x ϑ₀ φ‖ ^ p *
          glRootFactor nθ p (mappedPolarRoot ϑ₀) := by rw [hpow]
/-- Azimuthal root-factor integral $J_\varphi$. -/
def indicatorIntegralPhi (nφ : ℕ) (p : ℝ) (φ₀ : ℝ → ℂ) : ℝ :=
  ∫ ϑ in (0 : ℝ)..Real.pi, tzRootFactor nφ p (φ₀ ϑ)
theorem indicatorIntegralPhi_def (nφ : ℕ) (p : ℝ) (φ₀ : ℝ → ℂ) :
    indicatorIntegralPhi nφ p φ₀ = ∫ ϑ in (0 : ℝ)..Real.pi, tzRootFactor nφ p (φ₀ ϑ) := rfl
theorem indicatorIntegralPhi_nonneg (nφ : ℕ) {p : ℝ} (hp : 0 < p) (φ₀ : ℝ → ℂ) :
    0 ≤ indicatorIntegralPhi nφ p φ₀ :=
  intervalIntegral.integral_nonneg Real.pi_pos.le fun ϑ _ ↦ tzRootFactor_nonneg nφ hp (φ₀ ϑ)
/-- Polar root-factor integral $J_\vartheta$. -/
def indicatorIntegralTheta (nθ : ℕ) (p : ℝ) (ϑ₀ : ℝ → ℂ) : ℝ :=
  ∫ φ in (0 : ℝ)..(2 * Real.pi), glRootFactor nθ p (mappedPolarRoot (ϑ₀ φ))
theorem indicatorIntegralTheta_def (nθ : ℕ) (p : ℝ) (ϑ₀ : ℝ → ℂ) :
    indicatorIntegralTheta nθ p ϑ₀ =
      ∫ φ in (0 : ℝ)..(2 * Real.pi), glRootFactor nθ p (mappedPolarRoot (ϑ₀ φ)) := rfl
theorem indicatorIntegralTheta_nonneg (nθ : ℕ) {p : ℝ} (hp : 0 < p) (ϑ₀ : ℝ → ℂ) :
    0 ≤ indicatorIntegralTheta nθ p ϑ₀ :=
  intervalIntegral.integral_nonneg (by positivity) fun φ _ ↦
    glRootFactor_nonneg nθ hp (mappedPolarRoot (ϑ₀ φ))
/-- Reference-point unit-density azimuthal surface error indicator $E_{n_\phi, p}^\varphi[f](x)$. -/
def unitSurfaceIndicatorPhi (nφ : ℕ) (p : ℝ) (a c : ℝ → ℝ) (f : ℂ → ℂ → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) (θb : ℝ) (φb₀ : ℂ) (φ₀ : ℝ → ℂ) : ℝ :=
  ‖f (θb : ℂ) φb₀‖ * ‖surfaceGeomFactorPhi a c x θb φb₀‖ ^ p * indicatorIntegralPhi nφ p φ₀
theorem unitSurfaceIndicatorPhi_def (nφ : ℕ) (p : ℝ) (a c : ℝ → ℝ) (f : ℂ → ℂ → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) (θb : ℝ) (φb₀ : ℂ) (φ₀ : ℝ → ℂ) :
    unitSurfaceIndicatorPhi nφ p a c f x θb φb₀ φ₀ =
      ‖f (θb : ℂ) φb₀‖ * ‖surfaceGeomFactorPhi a c x θb φb₀‖ ^ p * indicatorIntegralPhi nφ p φ₀ :=
  rfl
theorem unitSurfaceIndicatorPhi_nonneg (nφ : ℕ) {p : ℝ} (hp : 0 < p) (a c : ℝ → ℝ)
    (f : ℂ → ℂ → ℂ) (x : EuclideanSpace ℝ (Fin 3)) (θb : ℝ) (φb₀ : ℂ) (φ₀ : ℝ → ℂ) :
    0 ≤ unitSurfaceIndicatorPhi nφ p a c f x θb φb₀ φ₀ :=
  mul_nonneg (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (norm_nonneg _) p))
    (indicatorIntegralPhi_nonneg nφ hp φ₀)
/-- Reference-point unit-density polar surface error indicator $E_{n_\theta, p}^\vartheta[f](x)$. -/
def unitSurfaceIndicatorTheta (nθ : ℕ) (p : ℝ) (aC cC : ℂ → ℂ) (f : ℂ → ℂ → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) (θb₀ : ℂ) (φb : ℝ) (ϑ₀ : ℝ → ℂ) : ℝ :=
  (Real.pi / 2) ^ (1 - p) * ‖f θb₀ (φb : ℂ)‖ *
    ‖surfaceGeomFactorTheta aC cC x θb₀ φb‖ ^ p * indicatorIntegralTheta nθ p ϑ₀
theorem unitSurfaceIndicatorTheta_def (nθ : ℕ) (p : ℝ) (aC cC : ℂ → ℂ) (f : ℂ → ℂ → ℂ)
    (x : EuclideanSpace ℝ (Fin 3)) (θb₀ : ℂ) (φb : ℝ) (ϑ₀ : ℝ → ℂ) :
    unitSurfaceIndicatorTheta nθ p aC cC f x θb₀ φb ϑ₀ =
      (Real.pi / 2) ^ (1 - p) * ‖f θb₀ (φb : ℂ)‖ *
        ‖surfaceGeomFactorTheta aC cC x θb₀ φb‖ ^ p * indicatorIntegralTheta nθ p ϑ₀ := rfl
theorem unitSurfaceIndicatorTheta_nonneg (nθ : ℕ) {p : ℝ} (hp : 0 < p) (aC cC : ℂ → ℂ)
    (f : ℂ → ℂ → ℂ) (x : EuclideanSpace ℝ (Fin 3)) (θb₀ : ℂ) (φb : ℝ) (ϑ₀ : ℝ → ℂ) :
    0 ≤ unitSurfaceIndicatorTheta nθ p aC cC f x θb₀ φb ϑ₀ :=
  mul_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) (norm_nonneg _))
    (Real.rpow_nonneg (norm_nonneg _) p)) (indicatorIntegralTheta_nonneg nθ hp ϑ₀)
/-- Local scalar density modifier $\sigma^M(x)$. -/
def scalarDensityModifier (σ : ℂ → ℂ → ℂ) (θb : ℝ) (φb₀ θb₀ : ℂ) (φb : ℝ) : ℝ :=
  max ‖σ (θb : ℂ) φb₀‖ ‖σ θb₀ (φb : ℂ)‖
theorem scalarDensityModifier_def (σ : ℂ → ℂ → ℂ) (θb : ℝ) (φb₀ θb₀ : ℂ) (φb : ℝ) :
    scalarDensityModifier σ θb φb₀ θb₀ φb = max ‖σ (θb : ℂ) φb₀‖ ‖σ θb₀ (φb : ℂ)‖ := rfl
theorem scalarDensityModifier_nonneg (σ : ℂ → ℂ → ℂ) (θb : ℝ) (φb₀ θb₀ : ℂ) (φb : ℝ) :
    0 ≤ scalarDensityModifier σ θb φb₀ θb₀ φb := le_max_of_le_left (norm_nonneg _)
/-- Upper bound of the density-scaled directional surface indicator sum by
`scalarDensityModifier`. -/
theorem surfaceDensityIndicator_le_modified (nθ nφ : ℕ) {p : ℝ} (hp : 0 < p)
    (a c : ℝ → ℝ) (aC cC : ℂ → ℂ) (f σ : ℂ → ℂ → ℂ) (x : EuclideanSpace ℝ (Fin 3))
    (θb : ℝ) (φb₀ θb₀ : ℂ) (φb : ℝ) (φ₀ ϑ₀ : ℝ → ℂ) :
    ‖σ (θb : ℂ) φb₀‖ * unitSurfaceIndicatorPhi nφ p a c f x θb φb₀ φ₀ +
      ‖σ θb₀ (φb : ℂ)‖ * unitSurfaceIndicatorTheta nθ p aC cC f x θb₀ φb ϑ₀ ≤
      scalarDensityModifier σ θb φb₀ θb₀ φb *
        (unitSurfaceIndicatorPhi nφ p a c f x θb φb₀ φ₀ +
          unitSurfaceIndicatorTheta nθ p aC cC f x θb₀ φb ϑ₀) := by
  have h1 := mul_le_mul_of_nonneg_right (le_max_left ‖σ (θb : ℂ) φb₀‖ ‖σ θb₀ (φb : ℂ)‖)
    (unitSurfaceIndicatorPhi_nonneg nφ hp a c f x θb φb₀ φ₀)
  have h2 := mul_le_mul_of_nonneg_right (le_max_right ‖σ (θb : ℂ) φb₀‖ ‖σ θb₀ (φb : ℂ)‖)
    (unitSurfaceIndicatorTheta_nonneg nθ hp aC cC f x θb₀ φb ϑ₀)
  rw [scalarDensityModifier_def, mul_add]; linarith

/-! ### Section 3: Tensor-Valued Stresslet Kernel Indicators and Output-Index Collapse -/

/-- Complexified surface parametrization $\boldsymbol{\gamma}(\vartheta, \varphi)$. -/
def complexSurfaceParam (aC cC : ℂ → ℂ) (ϑ φ : ℂ) : Fin 3 → ℂ :=
  ![aC ϑ * Complex.sin ϑ * Complex.cos φ, aC ϑ * Complex.sin ϑ * Complex.sin φ,
    cC ϑ * Complex.cos ϑ]
theorem complexSurfaceParam_def (aC cC : ℂ → ℂ) (ϑ φ : ℂ) : complexSurfaceParam aC cC ϑ φ =
    ![aC ϑ * Complex.sin ϑ * Complex.cos φ, aC ϑ * Complex.sin ϑ * Complex.sin φ,
      cC ϑ * Complex.cos ϑ] := rfl
@[simp, grind =] theorem complexSurfaceParam_apply_zero (aC cC : ℂ → ℂ) (ϑ φ : ℂ) :
    complexSurfaceParam aC cC ϑ φ 0 = aC ϑ * Complex.sin ϑ * Complex.cos φ := rfl
@[simp, grind =] theorem complexSurfaceParam_apply_one (aC cC : ℂ → ℂ) (ϑ φ : ℂ) :
    complexSurfaceParam aC cC ϑ φ 1 = aC ϑ * Complex.sin ϑ * Complex.sin φ := rfl
@[simp, grind =] theorem complexSurfaceParam_apply_two (aC cC : ℂ → ℂ) (ϑ φ : ℂ) :
    complexSurfaceParam aC cC ϑ φ 2 = cC ϑ * Complex.cos ϑ := rfl
/-- Complexified unnormalized surface normal vector in $\mathbb{C}^3$. -/
def complexNormalVec (aC cC : ℂ → ℂ) (ϑ φ : ℂ) : Fin 3 → ℂ :=
  ![-(aC ϑ * Complex.sin ϑ) * deriv (fun w ↦ cC w * Complex.cos w) ϑ * Complex.cos φ,
    -(aC ϑ * Complex.sin ϑ) * deriv (fun w ↦ cC w * Complex.cos w) ϑ * Complex.sin φ,
    (aC ϑ * Complex.sin ϑ) * deriv (fun w ↦ aC w * Complex.sin w) ϑ]
theorem complexNormalVec_def (aC cC : ℂ → ℂ) (ϑ φ : ℂ) : complexNormalVec aC cC ϑ φ =
    ![-(aC ϑ * Complex.sin ϑ) * deriv (fun w ↦ cC w * Complex.cos w) ϑ * Complex.cos φ,
      -(aC ϑ * Complex.sin ϑ) * deriv (fun w ↦ cC w * Complex.cos w) ϑ * Complex.sin φ,
      (aC ϑ * Complex.sin ϑ) * deriv (fun w ↦ aC w * Complex.sin w) ϑ] := rfl
/-- Complexified smooth stresslet numerator factor $f_{ij}(\vartheta, \varphi, \boldsymbol{x})$. -/
def stressletSmoothFactorComplex (aC cC : ℂ → ℂ) (ϑ φ : ℂ) (x : EuclideanSpace ℝ (Fin 3))
    (i j : Fin 3) : ℂ :=
  -6 * ((x i : ℂ) - complexSurfaceParam aC cC ϑ φ i) *
    ((x j : ℂ) - complexSurfaceParam aC cC ϑ φ j) *
      ∑ k : Fin 3, ((x k : ℂ) - complexSurfaceParam aC cC ϑ φ k) * complexNormalVec aC cC ϑ φ k
theorem stressletSmoothFactorComplex_def (aC cC : ℂ → ℂ) (ϑ φ : ℂ) (x : EuclideanSpace ℝ (Fin 3))
    (i j : Fin 3) : stressletSmoothFactorComplex aC cC ϑ φ x i j =
      -6 * ((x i : ℂ) - complexSurfaceParam aC cC ϑ φ i) *
        ((x j : ℂ) - complexSurfaceParam aC cC ϑ φ j) *
          ∑ k : Fin 3, ((x k : ℂ) - complexSurfaceParam aC cC ϑ φ k) *
            complexNormalVec aC cC ϑ φ k := rfl
/-- On real surface parameters $(\vartheta, \varphi)$, `stressletSmoothFactorComplex` agrees with
`stressletSmoothFactor` whenever `aC, cC` holomorphically extend `a, c` at $\vartheta$. -/
theorem stressletSmoothFactorComplex_ofReal {a c : ℝ → ℝ} {aC cC : ℂ → ℂ} {ϑ : ℝ} (φ : ℝ)
    (ha_val : aC (ϑ : ℂ) = (a ϑ : ℂ)) (hc_val : cC (ϑ : ℂ) = (c ϑ : ℂ))
    (ha_diff : DifferentiableAt ℝ a ϑ) (hc_diff : DifferentiableAt ℝ c ϑ)
    (haC_deriv : HasDerivAt aC ((deriv a ϑ : ℝ) : ℂ) (ϑ : ℂ))
    (hcC_deriv : HasDerivAt cC ((deriv c ϑ : ℝ) : ℂ) (ϑ : ℂ))
    (x : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    stressletSmoothFactorComplex aC cC (ϑ : ℂ) (φ : ℂ) x i j =
      (stressletSmoothFactor a c ϑ φ x i j : ℂ) := by
  have hd_radR : deriv (radialProfile a) ϑ = deriv a ϑ * Real.sin ϑ + a ϑ * Real.cos ϑ := by
    rw [funext (radialProfile_apply a)]
    exact (ha_diff.hasDerivAt.mul (Real.hasDerivAt_sin ϑ)).deriv
  have hd_axR : deriv (axialProfile c) ϑ = deriv c ϑ * Real.cos ϑ - c ϑ * Real.sin ϑ := by
    rw [funext (axialProfile_apply c)]; change deriv (c * Real.cos) ϑ = _
    rw [(hc_diff.hasDerivAt.mul (Real.hasDerivAt_cos ϑ)).deriv]; ring
  have hd_radC : deriv (fun w ↦ aC w * Complex.sin w) (ϑ : ℂ) =
      ((deriv (radialProfile a) ϑ : ℝ) : ℂ) := by
    change deriv (aC * Complex.sin) (ϑ : ℂ) = _
    rw [(haC_deriv.mul (Complex.hasDerivAt_sin (ϑ : ℂ))).deriv, ha_val, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, hd_radR]; push_cast; ring
  have hd_axC : deriv (fun w ↦ cC w * Complex.cos w) (ϑ : ℂ) =
      ((deriv (axialProfile c) ϑ : ℝ) : ℂ) := by
    change deriv (cC * Complex.cos) (ϑ : ℂ) = _
    rw [(hcC_deriv.mul (Complex.hasDerivAt_cos (ϑ : ℂ))).deriv, hc_val, ← Complex.ofReal_sin,
      ← Complex.ofReal_cos, hd_axR]; push_cast; ring
  have hγ : ∀ k : Fin 3, complexSurfaceParam aC cC (ϑ : ℂ) (φ : ℂ) k =
      (axisymmetricParam a c ϑ φ k : ℂ) := fun k ↦ by fin_cases k <;> simp [ha_val, hc_val]
  have hn : ∀ k : Fin 3, complexNormalVec aC cC (ϑ : ℂ) (φ : ℂ) k =
      (axisymmetricNormalVec a c ϑ φ k : ℂ) := fun k ↦ by
    fin_cases k <;> simp [complexNormalVec_def, ha_val, hd_radC, hd_axC, radialProfile_apply]
  rw [stressletSmoothFactorComplex_def, stressletSmoothFactor_eq_inner_normalVec, PiLp.inner_apply]
  simp only [hγ, hn, Fin.sum_univ_three, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
  push_cast; ring

section StressletIndicators
variable (nθ nφ : ℕ) (a c : ℝ → ℝ) (aC cC : ℂ → ℂ) (x : EuclideanSpace ℝ (Fin 3))
  (θb : ℝ) (φb₀ θb₀ : ℂ) (φb : ℝ) (φ₀ ϑ₀ : ℝ → ℂ)
/-- Azimuthal unit-density stresslet indicator $E_{ij}^\varphi(x)$. -/
def stressletUnitIndicatorPhi (i j : Fin 3) : ℝ :=
  unitSurfaceIndicatorPhi nφ (5 / 2 : ℝ) a c
    (fun ϑ φ ↦ stressletSmoothFactorComplex aC cC ϑ φ x i j) x θb φb₀ φ₀
theorem stressletUnitIndicatorPhi_def (i j : Fin 3) :
    stressletUnitIndicatorPhi nφ a c aC cC x θb φb₀ φ₀ i j =
      unitSurfaceIndicatorPhi nφ (5 / 2 : ℝ) a c
        (fun ϑ φ ↦ stressletSmoothFactorComplex aC cC ϑ φ x i j) x θb φb₀ φ₀ := rfl
theorem stressletUnitIndicatorPhi_nonneg (i j : Fin 3) :
    0 ≤ stressletUnitIndicatorPhi nφ a c aC cC x θb φb₀ φ₀ i j :=
  unitSurfaceIndicatorPhi_nonneg nφ (by norm_num) a c _ x θb φb₀ φ₀
/-- Polar unit-density stresslet indicator $E_{ij}^\vartheta(x)$. -/
def stressletUnitIndicatorTheta (i j : Fin 3) : ℝ :=
  unitSurfaceIndicatorTheta nθ (5 / 2 : ℝ) aC cC
    (fun ϑ φ ↦ stressletSmoothFactorComplex aC cC ϑ φ x i j) x θb₀ φb ϑ₀
theorem stressletUnitIndicatorTheta_def (i j : Fin 3) :
    stressletUnitIndicatorTheta nθ aC cC x θb₀ φb ϑ₀ i j =
      unitSurfaceIndicatorTheta nθ (5 / 2 : ℝ) aC cC
        (fun ϑ φ ↦ stressletSmoothFactorComplex aC cC ϑ φ x i j) x θb₀ φb ϑ₀ := rfl
theorem stressletUnitIndicatorTheta_nonneg (i j : Fin 3) :
    0 ≤ stressletUnitIndicatorTheta nθ aC cC x θb₀ φb ϑ₀ i j :=
  unitSurfaceIndicatorTheta_nonneg nθ (by norm_num) aC cC _ x θb₀ φb ϑ₀
/-- Combined unit-density stresslet indicator $E_{ij}(x) = E_{ij}^\varphi(x) + E_{ij}^\vartheta$. -/
def stressletUnitIndicator (i j : Fin 3) : ℝ :=
  stressletUnitIndicatorPhi nφ a c aC cC x θb φb₀ φ₀ i j +
    stressletUnitIndicatorTheta nθ aC cC x θb₀ φb ϑ₀ i j
theorem stressletUnitIndicator_def (i j : Fin 3) :
    stressletUnitIndicator nθ nφ a c aC cC x θb φb₀ θb₀ φb φ₀ ϑ₀ i j =
      stressletUnitIndicatorPhi nφ a c aC cC x θb φb₀ φ₀ i j +
        stressletUnitIndicatorTheta nθ aC cC x θb₀ φb ϑ₀ i j := rfl
theorem stressletUnitIndicator_nonneg (i j : Fin 3) :
    0 ≤ stressletUnitIndicator nθ nφ a c aC cC x θb φb₀ θb₀ φb φ₀ ϑ₀ i j :=
  add_nonneg (stressletUnitIndicatorPhi_nonneg nφ a c aC cC x θb φb₀ φ₀ i j)
    (stressletUnitIndicatorTheta_nonneg nθ aC cC x θb₀ φb ϑ₀ i j)
/-- Componentwise vector density modifier $\sigma_j^M(x)$. -/
def stressletDensityModifier (σ : ℂ → ℂ → Fin 3 → ℂ) (j : Fin 3) : ℝ :=
  max ‖σ (θb : ℂ) φb₀ j‖ ‖σ θb₀ (φb : ℂ) j‖
theorem stressletDensityModifier_def (σ : ℂ → ℂ → Fin 3 → ℂ) (j : Fin 3) :
    stressletDensityModifier θb φb₀ θb₀ φb σ j = max ‖σ (θb : ℂ) φb₀ j‖ ‖σ θb₀ (φb : ℂ) j‖ := rfl
theorem stressletDensityModifier_nonneg (σ : ℂ → ℂ → Fin 3 → ℂ) (j : Fin 3) :
    0 ≤ stressletDensityModifier θb φb₀ θb₀ φb σ j := le_max_of_le_left (norm_nonneg _)
/-- Output-component stresslet error indicator $E_i[\boldsymbol{\sigma}](x)$. -/
def stressletComponentIndicator (σ : ℂ → ℂ → Fin 3 → ℂ) (i : Fin 3) : ℝ :=
  ∑ j : Fin 3, (stressletUnitIndicatorPhi nφ a c aC cC x θb φb₀ φ₀ i j * ‖σ (θb : ℂ) φb₀ j‖ +
    stressletUnitIndicatorTheta nθ aC cC x θb₀ φb ϑ₀ i j * ‖σ θb₀ (φb : ℂ) j‖)
theorem stressletComponentIndicator_def (σ : ℂ → ℂ → Fin 3 → ℂ) (i : Fin 3) :
    stressletComponentIndicator nθ nφ a c aC cC x θb φb₀ θb₀ φb φ₀ ϑ₀ σ i =
      ∑ j : Fin 3, (stressletUnitIndicatorPhi nφ a c aC cC x θb φb₀ φ₀ i j * ‖σ (θb : ℂ) φb₀ j‖ +
        stressletUnitIndicatorTheta nθ aC cC x θb₀ φb ϑ₀ i j * ‖σ θb₀ (φb : ℂ) j‖) := rfl
/-- Componentwise bound $E_i[\boldsymbol{\sigma}](x) \le \sum_{j=1}^3 E_{ij}(x)\sigma_j^M(x)$. -/
theorem stressletComponentIndicator_le (σ : ℂ → ℂ → Fin 3 → ℂ) (i : Fin 3) :
    stressletComponentIndicator nθ nφ a c aC cC x θb φb₀ θb₀ φb φ₀ ϑ₀ σ i ≤
      ∑ j : Fin 3, stressletUnitIndicator nθ nφ a c aC cC x θb φb₀ θb₀ φb φ₀ ϑ₀ i j *
        stressletDensityModifier θb φb₀ θb₀ φb σ j := by
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [stressletUnitIndicator_def, add_mul, stressletDensityModifier_def]
  exact add_le_add
    (mul_le_mul_of_nonneg_left (le_max_left _ _)
      (stressletUnitIndicatorPhi_nonneg nφ a c aC cC x θb φb₀ φ₀ i j))
    (mul_le_mul_of_nonneg_left (le_max_right _ _)
      (stressletUnitIndicatorTheta_nonneg nθ aC cC x θb₀ φb ϑ₀ i j))
/-- Maximum-over-outputs stresslet error indicator $E[\boldsymbol{\sigma}](x)$. -/
def stressletMaxIndicator (σ : ℂ → ℂ → Fin 3 → ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i : Fin 3 ↦
    ∑ j : Fin 3, stressletUnitIndicator nθ nφ a c aC cC x θb φb₀ θb₀ φb φ₀ ϑ₀ i j *
      stressletDensityModifier θb φb₀ θb₀ φb σ j
theorem stressletMaxIndicator_def (σ : ℂ → ℂ → Fin 3 → ℂ) :
    stressletMaxIndicator nθ nφ a c aC cC x θb φb₀ θb₀ φb φ₀ ϑ₀ σ =
      Finset.univ.sup' Finset.univ_nonempty fun i : Fin 3 ↦ ∑ j : Fin 3,
        stressletUnitIndicator nθ nφ a c aC cC x θb φb₀ θb₀ φb φ₀ ϑ₀ i j *
          stressletDensityModifier θb φb₀ θb₀ φb σ j := rfl
/-- Every output-component indicator is bounded above by `stressletMaxIndicator`. -/
theorem stressletComponentIndicator_le_maxIndicator (σ : ℂ → ℂ → Fin 3 → ℂ) (i : Fin 3) :
    stressletComponentIndicator nθ nφ a c aC cC x θb φb₀ θb₀ φb φ₀ ϑ₀ σ i ≤
      stressletMaxIndicator nθ nφ a c aC cC x θb φb₀ θb₀ φb φ₀ ϑ₀ σ := by
  rw [stressletMaxIndicator_def]
  exact (stressletComponentIndicator_le nθ nφ a c aC cC x θb φb₀ θb₀ φb φ₀ ϑ₀ σ i).trans
    (Finset.le_sup' (f := fun k : Fin 3 ↦ ∑ j : Fin 3,
      stressletUnitIndicator nθ nφ a c aC cC x θb φb₀ θb₀ φb φ₀ ϑ₀ k j *
        stressletDensityModifier θb φb₀ θb₀ φb σ j) (Finset.mem_univ i))
/-- Output-collapsed unit-density stresslet indicator $E_j(x)$. -/
def stressletCollapsedIndicator (j : Fin 3) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin 3 ↦ stressletUnitIndicatorPhi nφ a c aC cC x θb φb₀ φ₀ i j) +
  Finset.univ.sup' Finset.univ_nonempty
    (fun i : Fin 3 ↦ stressletUnitIndicatorTheta nθ aC cC x θb₀ φb ϑ₀ i j)
theorem stressletCollapsedIndicator_def (j : Fin 3) :
    stressletCollapsedIndicator nθ nφ a c aC cC x θb φb₀ θb₀ φb φ₀ ϑ₀ j =
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin 3 ↦ stressletUnitIndicatorPhi nφ a c aC cC x θb φb₀ φ₀ i j) +
      Finset.univ.sup' Finset.univ_nonempty
        (fun i : Fin 3 ↦ stressletUnitIndicatorTheta nθ aC cC x θb₀ φb ϑ₀ i j) := rfl
/-- Pointwise dominance $E_{ij}(x) \le E_j(x)$ of the output-collapsed unit-density indicator. -/
theorem stressletUnitIndicator_le_collapsed (i j : Fin 3) :
    stressletUnitIndicator nθ nφ a c aC cC x θb φb₀ θb₀ φb φ₀ ϑ₀ i j ≤
      stressletCollapsedIndicator nθ nφ a c aC cC x θb φb₀ θb₀ φb φ₀ ϑ₀ j := by
  rw [stressletUnitIndicator_def, stressletCollapsedIndicator_def]
  exact add_le_add
    (Finset.le_sup' (f := fun k : Fin 3 ↦
      stressletUnitIndicatorPhi nφ a c aC cC x θb φb₀ φ₀ k j) (Finset.mem_univ i))
    (Finset.le_sup' (f := fun k : Fin 3 ↦
      stressletUnitIndicatorTheta nθ aC cC x θb₀ φb ϑ₀ k j) (Finset.mem_univ i))
/-- Nonnegativity of `stressletCollapsedIndicator`. -/
theorem stressletCollapsedIndicator_nonneg (j : Fin 3) :
    0 ≤ stressletCollapsedIndicator nθ nφ a c aC cC x θb φb₀ θb₀ φb φ₀ ϑ₀ j :=
  (stressletUnitIndicator_nonneg nθ nφ a c aC cC x θb φb₀ θb₀ φb φ₀ ϑ₀ 0 j).trans
    (stressletUnitIndicator_le_collapsed nθ nφ a c aC cC x θb φb₀ θb₀ φb φ₀ ϑ₀ 0 j)
/-- Upper bound $E[\boldsymbol{\sigma}](x) \le \sum_{j=1}^3 E_j(x)\sigma_j^M(x)$ justifying the
3-component classification indicator. -/
theorem stressletMaxIndicator_le_classificationIndicator (σ : ℂ → ℂ → Fin 3 → ℂ) :
    stressletMaxIndicator nθ nφ a c aC cC x θb φb₀ θb₀ φb φ₀ ϑ₀ σ ≤
      ∑ j : Fin 3, stressletCollapsedIndicator nθ nφ a c aC cC x θb φb₀ θb₀ φb φ₀ ϑ₀ j *
        stressletDensityModifier θb φb₀ θb₀ φb σ j := by
  rw [stressletMaxIndicator_def]
  exact Finset.sup'_le _ _ fun i _ ↦ Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right
    (stressletUnitIndicator_le_collapsed nθ nφ a c aC cC x θb φb₀ θb₀ φb φ₀ ϑ₀ i j)
    (stressletDensityModifier_nonneg θb φb₀ θb₀ φb σ j)
end StressletIndicators

/-! ### Section 4: Local Quadratic Root Approximation and Gauss–Laguerre Rescaling -/

/-- Constant coefficient $a(\Delta\varphi)$ of the local quadratic squared-distance expansion. -/
def localQuadA (r γPhi : EuclideanSpace ℝ (Fin 3)) (Δφ : ℝ) : ℝ :=
  ‖r‖ ^ 2 + 2 * ⟪r, γPhi⟫ * Δφ + ‖γPhi‖ ^ 2 * Δφ ^ 2
theorem localQuadA_def (r γPhi : EuclideanSpace ℝ (Fin 3)) (Δφ : ℝ) :
    localQuadA r γPhi Δφ = ‖r‖ ^ 2 + 2 * ⟪r, γPhi⟫ * Δφ + ‖γPhi‖ ^ 2 * Δφ ^ 2 := rfl
/-- Identification of `localQuadA` with $\|\boldsymbol{r} + \Delta\varphi\,
\bar{\boldsymbol{\gamma}}_\phi\|^2$. -/
theorem localQuadA_eq_norm_sq (r γPhi : EuclideanSpace ℝ (Fin 3)) (Δφ : ℝ) :
    localQuadA r γPhi Δφ = ‖r + Δφ • γPhi‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    localQuadA_def]; ring
/-- Linear coefficient $b(\Delta\varphi)$ of the local quadratic squared-distance expansion. -/
def localQuadB (r γTheta γPhi : EuclideanSpace ℝ (Fin 3)) (Δφ : ℝ) : ℝ :=
  2 * ⟪r, γTheta⟫ + 2 * ⟪γPhi, γTheta⟫ * Δφ
theorem localQuadB_def (r γTheta γPhi : EuclideanSpace ℝ (Fin 3)) (Δφ : ℝ) :
    localQuadB r γTheta γPhi Δφ = 2 * ⟪r, γTheta⟫ + 2 * ⟪γPhi, γTheta⟫ * Δφ := rfl
/-- Identification of `localQuadB` with $2\langle \boldsymbol{r} + \Delta\varphi\,
\bar{\boldsymbol{\gamma}}_\phi, \bar{\boldsymbol{\gamma}}_\theta\rangle$. -/
theorem localQuadB_eq_inner (r γTheta γPhi : EuclideanSpace ℝ (Fin 3)) (Δφ : ℝ) :
    localQuadB r γTheta γPhi Δφ = 2 * ⟪r + Δφ • γPhi, γTheta⟫ := by
  rw [inner_add_left, real_inner_smul_left, localQuadB_def]; ring
/-- Quadratic coefficient $c = \|\bar{\boldsymbol{\gamma}}_\theta\|^2$. -/
def localQuadC (γTheta : EuclideanSpace ℝ (Fin 3)) : ℝ := ‖γTheta‖ ^ 2
theorem localQuadC_def (γTheta : EuclideanSpace ℝ (Fin 3)) : localQuadC γTheta = ‖γTheta‖ ^ 2 := rfl
/-- Cauchy–Schwarz nonnegativity $4 a(\Delta\varphi) c - b(\Delta\varphi)^2 \ge 0$ of the local
quadratic root discriminant. -/
theorem localQuad_discriminant_nonneg (r γTheta γPhi : EuclideanSpace ℝ (Fin 3)) (Δφ : ℝ) :
    0 ≤ 4 * localQuadA r γPhi Δφ * localQuadC γTheta - (localQuadB r γTheta γPhi Δφ) ^ 2 := by
  rw [localQuadA_eq_norm_sq, localQuadB_eq_inner, localQuadC_def]
  have hcs := abs_real_inner_le_norm (r + Δφ • γPhi) γTheta
  have hsq : ⟪r + Δφ • γPhi, γTheta⟫ ^ 2 ≤ ‖r + Δφ • γPhi‖ ^ 2 * ‖γTheta‖ ^ 2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hcs 2; rwa [sq_abs, mul_pow] at h
  nlinarith
/-- Upper-half-plane local quadratic polar root approximation $\theta_0^{L,+}(\varphi)$. -/
def localPolarRootPos (θb : ℝ) (r γTheta γPhi : EuclideanSpace ℝ (Fin 3)) (φb φ : ℝ) : ℂ :=
  let a := localQuadA r γPhi (φ - φb); let b := localQuadB r γTheta γPhi (φ - φb)
  let c := localQuadC γTheta
  ((θb - b / (2 * c) : ℝ) : ℂ) + Complex.I * ((Real.sqrt (4 * a * c - b ^ 2) / (2 * c) : ℝ) : ℂ)
theorem localPolarRootPos_def (θb : ℝ) (r γTheta γPhi : EuclideanSpace ℝ (Fin 3)) (φb φ : ℝ) :
    localPolarRootPos θb r γTheta γPhi φb φ =
      ((θb - localQuadB r γTheta γPhi (φ - φb) / (2 * localQuadC γTheta) : ℝ) : ℂ) +
        Complex.I * ((Real.sqrt (4 * localQuadA r γPhi (φ - φb) * localQuadC γTheta -
          localQuadB r γTheta γPhi (φ - φb) ^ 2) / (2 * localQuadC γTheta) : ℝ) : ℂ) := rfl
/-- Lower-half-plane local quadratic polar root approximation $\theta_0^{L,-}(\varphi)$. -/
def localPolarRootNeg (θb : ℝ) (r γTheta γPhi : EuclideanSpace ℝ (Fin 3)) (φb φ : ℝ) : ℂ :=
  starRingEnd ℂ (localPolarRootPos θb r γTheta γPhi φb φ)
theorem localPolarRootNeg_def (θb : ℝ) (r γTheta γPhi : EuclideanSpace ℝ (Fin 3)) (φb φ : ℝ) :
    localPolarRootNeg θb r γTheta γPhi φb φ =
      starRingEnd ℂ (localPolarRootPos θb r γTheta γPhi φb φ) := rfl
/-- Whenever $\bar{\boldsymbol{\gamma}}_\theta \ne 0$, `localPolarRootPos` solves the local
quadratic squared-distance equation in $\mathbb{C}$. -/
theorem localPolarRootPos_is_root (θb : ℝ) (r γTheta : EuclideanSpace ℝ (Fin 3))
    (hγ : γTheta ≠ 0) (γPhi : EuclideanSpace ℝ (Fin 3)) (φb φ : ℝ) :
    let ϑ := localPolarRootPos θb r γTheta γPhi φb φ
    (localQuadC γTheta : ℂ) * (ϑ - (θb : ℂ)) ^ 2 +
      (localQuadB r γTheta γPhi (φ - φb) : ℂ) * (ϑ - (θb : ℂ)) +
      (localQuadA r γPhi (φ - φb) : ℂ) = 0 := by
  dsimp only; rw [localPolarRootPos_def]
  set a := localQuadA r γPhi (φ - φb); set b := localQuadB r γTheta γPhi (φ - φb)
  set c := localQuadC γTheta
  have hcC : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero 2 (norm_ne_zero_iff.mpr hγ))
  have hdiscC : (Real.sqrt (4 * a * c - b ^ 2) : ℂ) ^ 2 = 4 * (a : ℂ) * (c : ℂ) - (b : ℂ) ^ 2 := by
    exact_mod_cast Real.sq_sqrt (localQuad_discriminant_nonneg r γTheta γPhi (φ - φb))
  have hdiff : ((θb - b / (2 * c) : ℝ) : ℂ) +
        Complex.I * ((Real.sqrt (4 * a * c - b ^ 2) / (2 * c) : ℝ) : ℂ) - (θb : ℂ) =
      (-(b : ℂ) + Complex.I * (Real.sqrt (4 * a * c - b ^ 2) : ℂ)) / (2 * (c : ℂ)) := by
    push_cast; field_simp [hcC]; ring
  have hsq : (-(b : ℂ) + Complex.I * (Real.sqrt (4 * a * c - b ^ 2) : ℂ)) ^ 2 =
      (b : ℂ) ^ 2 - 2 * (b : ℂ) * Complex.I * (Real.sqrt (4 * a * c - b ^ 2) : ℂ) -
        (4 * (a : ℂ) * (c : ℂ) - (b : ℂ) ^ 2) := by
    linear_combination (Real.sqrt (4 * a * c - b ^ 2) : ℂ) ^ 2 * Complex.I_sq - hdiscC
  rw [hdiff, div_pow, hsq]; field_simp [hcC]; ring
/-- Whenever $\bar{\boldsymbol{\gamma}}_\theta \ne 0$, `localPolarRootNeg` also solves the local
quadratic squared-distance equation in $\mathbb{C}$. -/
theorem localPolarRootNeg_is_root (θb : ℝ) (r γTheta : EuclideanSpace ℝ (Fin 3))
    (hγ : γTheta ≠ 0) (γPhi : EuclideanSpace ℝ (Fin 3)) (φb φ : ℝ) :
    let ϑ := localPolarRootNeg θb r γTheta γPhi φb φ
    (localQuadC γTheta : ℂ) * (ϑ - (θb : ℂ)) ^ 2 +
      (localQuadB r γTheta γPhi (φ - φb) : ℂ) * (ϑ - (θb : ℂ)) +
      (localQuadA r γPhi (φ - φb) : ℂ) = 0 := by
  intro ϑ
  have hpos := congr_arg (starRingEnd ℂ) (localPolarRootPos_is_root θb r γTheta hγ γPhi φb φ)
  simpa [ϑ, localPolarRootNeg_def] using hpos
/-- Reference-corrected local root $\widetilde{w}_0(t) = \bar{w}_0 - w_0^L(\bar{t}) + w_0^L(t)$. -/
def correctedLocalRoot (wBar₀ : ℂ) (wL : ℝ → ℂ) (tBar t : ℝ) : ℂ := wBar₀ - wL tBar + wL t
theorem correctedLocalRoot_def (wBar₀ : ℂ) (wL : ℝ → ℂ) (tBar t : ℝ) :
    correctedLocalRoot wBar₀ wL tBar t = wBar₀ - wL tBar + wL t := rfl
@[simp, grind =] theorem correctedLocalRoot_self (wBar₀ : ℂ) (wL : ℝ → ℂ) (tBar : ℝ) :
    correctedLocalRoot wBar₀ wL tBar tBar = wBar₀ := by rw [correctedLocalRoot_def]; ring
/-- Tangent-vector aspect ratio $K = \|\bar{\boldsymbol{\gamma}}_\theta\| /
\|\bar{\boldsymbol{\gamma}}_\phi\|$. -/
def tangentAspectRatio (γTheta γPhi : EuclideanSpace ℝ (Fin 3)) : ℝ := ‖γTheta‖ / ‖γPhi‖
theorem tangentAspectRatio_def (γTheta γPhi : EuclideanSpace ℝ (Fin 3)) :
    tangentAspectRatio γTheta γPhi = ‖γTheta‖ / ‖γPhi‖ := rfl
theorem tangentAspectRatio_pos {γTheta γPhi : EuclideanSpace ℝ (Fin 3)}
    (hθ : γTheta ≠ 0) (hφ : γPhi ≠ 0) : 0 < tangentAspectRatio γTheta γPhi :=
  div_pos (norm_pos_iff.mpr hθ) (norm_pos_iff.mpr hφ)
/-- Exponentially weighted Gauss–Laguerre integrand $h_+^{\mathrm{TZ}}(s)$ on $(0, \infty)$. -/
def gaussLaguerreIntegrandTZPos (nφ : ℕ) (p : ℝ) (φTilde : ℝ → ℂ) (θb K s : ℝ) : ℝ :=
  tzRootFactor nφ p (φTilde (θb + s / ((nφ : ℝ) * K))) * Real.exp s
theorem gaussLaguerreIntegrandTZPos_def (nφ : ℕ) (p : ℝ) (φTilde : ℝ → ℂ) (θb K s : ℝ) :
    gaussLaguerreIntegrandTZPos nφ p φTilde θb K s =
      tzRootFactor nφ p (φTilde (θb + s / ((nφ : ℝ) * K))) * Real.exp s := rfl
/-- Exponentially weighted Gauss–Laguerre integrand $h_-^{\mathrm{TZ}}(s)$ on $(0, \infty)$. -/
def gaussLaguerreIntegrandTZNeg (nφ : ℕ) (p : ℝ) (φTilde : ℝ → ℂ) (θb K s : ℝ) : ℝ :=
  tzRootFactor nφ p (φTilde (θb - s / ((nφ : ℝ) * K))) * Real.exp s
theorem gaussLaguerreIntegrandTZNeg_def (nφ : ℕ) (p : ℝ) (φTilde : ℝ → ℂ) (θb K s : ℝ) :
    gaussLaguerreIntegrandTZNeg nφ p φTilde θb K s =
      tzRootFactor nφ p (φTilde (θb - s / ((nφ : ℝ) * K))) * Real.exp s := rfl
/-- Exponentially weighted Gauss–Laguerre integrand $h_+^{\mathrm{GL}}(s)$ on $(0, \infty)$. -/
def gaussLaguerreIntegrandGLPos (nθ : ℕ) (p : ℝ) (θTilde : ℝ → ℂ) (φb K s : ℝ) : ℝ :=
  glRootFactor nθ p (mappedPolarRoot (θTilde (φb + Real.pi * K * s / (4 * (nθ : ℝ))))) * Real.exp s
theorem gaussLaguerreIntegrandGLPos_def (nθ : ℕ) (p : ℝ) (θTilde : ℝ → ℂ) (φb K s : ℝ) :
    gaussLaguerreIntegrandGLPos nθ p θTilde φb K s = glRootFactor nθ p
      (mappedPolarRoot (θTilde (φb + Real.pi * K * s / (4 * (nθ : ℝ))))) * Real.exp s := rfl
/-- Exponentially weighted Gauss–Laguerre integrand $h_-^{\mathrm{GL}}(s)$ on $(0, \infty)$. -/
def gaussLaguerreIntegrandGLNeg (nθ : ℕ) (p : ℝ) (θTilde : ℝ → ℂ) (φb K s : ℝ) : ℝ :=
  glRootFactor nθ p (mappedPolarRoot (θTilde (φb - Real.pi * K * s / (4 * (nθ : ℝ))))) * Real.exp s
theorem gaussLaguerreIntegrandGLNeg_def (nθ : ℕ) (p : ℝ) (θTilde : ℝ → ℂ) (φb K s : ℝ) :
    gaussLaguerreIntegrandGLNeg nθ p θTilde φb K s = glRootFactor nθ p
      (mappedPolarRoot (θTilde (φb - Real.pi * K * s / (4 * (nθ : ℝ))))) * Real.exp s := rfl
private lemma exp_mul_exp_neg_cancel (a s : ℝ) : a * Real.exp s * Real.exp (-s) = a := by
  rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
/-- Exact Gauss–Laguerre half-line rescaling identity for the azimuthal indicator integral. -/
theorem gaussLaguerre_tz_rescaling {nφ : ℕ} (hn : 1 ≤ nφ) (p : ℝ) (φTilde : ℝ → ℂ)
    (θb : ℝ) {K : ℝ} (hK : 0 < K) :
    ((nφ : ℝ) * K)⁻¹ *
      ((∫ s in Ioi (0 : ℝ), gaussLaguerreIntegrandTZNeg nφ p φTilde θb K s * Real.exp (-s)) +
        (∫ s in Ioi (0 : ℝ), gaussLaguerreIntegrandTZPos nφ p φTilde θb K s * Real.exp (-s))) =
      (∫ u in Ioi (0 : ℝ), tzRootFactor nφ p (φTilde (θb - u))) +
        (∫ u in Ioi (0 : ℝ), tzRootFactor nφ p (φTilde (θb + u))) := by
  set α := ((nφ : ℝ) * K)⁻¹
  have hα : 0 < α := inv_pos.mpr (mul_pos (Nat.cast_pos.mpr hn) hK)
  have hneg : ∀ s : ℝ, gaussLaguerreIntegrandTZNeg nφ p φTilde θb K s * Real.exp (-s) =
      tzRootFactor nφ p (φTilde (θb - α * s)) := fun s ↦ by
    rw [gaussLaguerreIntegrandTZNeg_def, exp_mul_exp_neg_cancel, div_eq_inv_mul]
  have hpos : ∀ s : ℝ, gaussLaguerreIntegrandTZPos nφ p φTilde θb K s * Real.exp (-s) =
      tzRootFactor nφ p (φTilde (θb + α * s)) := fun s ↦ by
    rw [gaussLaguerreIntegrandTZPos_def, exp_mul_exp_neg_cancel, div_eq_inv_mul]
  simp_rw [hneg, hpos, mul_add]
  have h1 := MeasureTheory.integral_comp_mul_left_Ioi'
    (fun u ↦ tzRootFactor nφ p (φTilde (θb - u))) 0 hα
  have h2 := MeasureTheory.integral_comp_mul_left_Ioi'
    (fun u ↦ tzRootFactor nφ p (φTilde (θb + u))) 0 hα
  simp only [smul_eq_mul, mul_zero] at h1 h2; rw [h1, h2]
/-- Exact Gauss–Laguerre half-line rescaling identity for the polar indicator integral. -/
theorem gaussLaguerre_gl_rescaling {nθ : ℕ} (hn : 1 ≤ nθ) (p : ℝ) (θTilde : ℝ → ℂ)
    (φb : ℝ) {K : ℝ} (hK : 0 < K) :
    (Real.pi * K / (4 * (nθ : ℝ))) *
      ((∫ s in Ioi (0 : ℝ), gaussLaguerreIntegrandGLNeg nθ p θTilde φb K s * Real.exp (-s)) +
        (∫ s in Ioi (0 : ℝ), gaussLaguerreIntegrandGLPos nθ p θTilde φb K s * Real.exp (-s))) =
      (∫ u in Ioi (0 : ℝ), glRootFactor nθ p (mappedPolarRoot (θTilde (φb - u)))) +
        (∫ u in Ioi (0 : ℝ), glRootFactor nθ p (mappedPolarRoot (θTilde (φb + u)))) := by
  set β := Real.pi * K / (4 * (nθ : ℝ))
  have hn_pos : (0 : ℝ) < nθ := Nat.cast_pos.mpr hn
  have hβ : 0 < β := div_pos (mul_pos Real.pi_pos hK) (by positivity)
  have hmul_eq : ∀ s : ℝ, Real.pi * K * s / (4 * (nθ : ℝ)) = β * s := fun s ↦ by dsimp [β]; ring
  have hneg : ∀ s : ℝ, gaussLaguerreIntegrandGLNeg nθ p θTilde φb K s * Real.exp (-s) =
      glRootFactor nθ p (mappedPolarRoot (θTilde (φb - β * s))) := fun s ↦ by
    rw [gaussLaguerreIntegrandGLNeg_def, exp_mul_exp_neg_cancel, hmul_eq]
  have hpos : ∀ s : ℝ, gaussLaguerreIntegrandGLPos nθ p θTilde φb K s * Real.exp (-s) =
      glRootFactor nθ p (mappedPolarRoot (θTilde (φb + β * s))) := fun s ↦ by
    rw [gaussLaguerreIntegrandGLPos_def, exp_mul_exp_neg_cancel, hmul_eq]
  simp_rw [hneg, hpos, mul_add]
  have h1 := MeasureTheory.integral_comp_mul_left_Ioi'
    (fun u ↦ glRootFactor nθ p (mappedPolarRoot (θTilde (φb - u)))) 0 hβ
  have h2 := MeasureTheory.integral_comp_mul_left_Ioi'
    (fun u ↦ glRootFactor nθ p (mappedPolarRoot (θTilde (φb + u)))) 0 hβ
  simp only [smul_eq_mul, mul_zero] at h1 h2; rw [h1, h2]

end Papers.arxiv_2609_11778
end
