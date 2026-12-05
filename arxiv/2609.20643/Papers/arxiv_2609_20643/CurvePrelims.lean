module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vicente Vergara, "Normal-Direction Energy
   and Fourier Restriction for Convex Planar Curves", arXiv:2609.20643,
   https://arxiv.org/abs/2609.20643. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2609_20643/README.md.
-/

public import Papers.arxiv_2609_20643.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Geometric and Extension-Operator Preliminaries

This module formalizes the geometric and extension-operator preliminaries of Section 2.1 of
`arXiv:2609.20643`:

- Lemma `lem:q-nondegenerate`: two-sided bounds on the graph sum-map transverse defect
  $q_\phi(\bar{t}, \tilde{t})$ and its separation derivative $\partial_{\tilde{t}} q_\phi$
  under uniform curvature bounds $c_0 \le \phi'' \le C_0$.
- Extension-operator utilities: parameter-space representation, continuity, sup-norm bounds,
  additivity, bi-Lipschitz estimates on arcs of angular range $\le \pi / 2$, and injectivity of
  the sum map $(u, v) \mapsto \gamma(u) + \gamma(v)$ on ordered pairs in arcs of angular range
  $< \pi$.

All proofs use standard Lean axioms.

## Formalization Notes

None.
-/

public section

open scoped Real ENNReal NNReal Topology InnerProductSpace
open MeasureTheory Set Filter

namespace Papers.arxiv_2609_20643

/-! ### 1. Nondegenerate Graph Sum-Map Bounds (`lem:q-nondegenerate`) -/

/-- Two-sided bounds on `qPhiDeriv` and `qPhi` assuming `φ` has first derivative `φ'` and
continuous second derivative `φ''` bounded between `c₀` and `C₀` on `[tBar - tTilde, tBar + tTilde]`
(Lemma `lem:q-nondegenerate`). -/
theorem qPhi_nondegenerate_bounds_of_hasDerivAt {φ φ' φ'' : ℝ → ℝ}
    {c₀ C₀ tBar tTilde : ℝ} (htTilde : 0 ≤ tTilde)
    (hφ : ∀ u ∈ Set.Icc (tBar - tTilde) (tBar + tTilde), HasDerivAt φ (φ' u) u)
    (hφ' : ∀ u ∈ Set.Icc (tBar - tTilde) (tBar + tTilde), HasDerivAt φ' (φ'' u) u)
    (hφ''_cont : ContinuousOn φ'' (Set.Icc (tBar - tTilde) (tBar + tTilde)))
    (hbounds : ∀ u ∈ Set.Icc (tBar - tTilde) (tBar + tTilde), c₀ ≤ φ'' u ∧ φ'' u ≤ C₀) :
    (2 * c₀ * tTilde ≤ qPhiDeriv φ tBar tTilde ∧ qPhiDeriv φ tBar tTilde ≤ 2 * C₀ * tTilde) ∧
      (c₀ * tTilde ^ 2 ≤ qPhi φ tBar tTilde ∧ qPhi φ tBar tTilde ≤ C₀ * tTilde ^ 2) := by
  have hderiv_r : ∀ r ∈ Set.Icc 0 tTilde,
      2 * c₀ * r ≤ qPhiDeriv φ tBar r ∧ qPhiDeriv φ tBar r ≤ 2 * C₀ * r := by
    intro r hr
    have hsub : Set.Icc (tBar - r) (tBar + r) ⊆ Set.Icc (tBar - tTilde) (tBar + tTilde) :=
      Set.Icc_subset_Icc (by linarith [hr.2]) (by linarith [hr.2])
    have hle : tBar - r ≤ tBar + r := by linarith [hr.1]
    have hmem_plus : tBar + r ∈ Set.Icc (tBar - tTilde) (tBar + tTilde) :=
      hsub ⟨hle, le_rfl⟩
    have hmem_minus : tBar - r ∈ Set.Icc (tBar - tTilde) (tBar + tTilde) :=
      hsub ⟨le_rfl, hle⟩
    have hqeq : qPhiDeriv φ tBar r = ∫ u in (tBar - r)..(tBar + r), φ'' u := by
      rw [qPhiDeriv_def, (hφ _ hmem_plus).deriv, (hφ _ hmem_minus).deriv]
      symm
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt
      · intro u hu
        rw [Set.uIcc_of_le hle] at hu
        exact hφ' u (hsub hu)
      · apply ContinuousOn.intervalIntegrable
        rw [Set.uIcc_of_le hle]
        exact hφ''_cont.mono hsub
    have hint_φ'' : IntervalIntegrable φ'' volume (tBar - r) (tBar + r) := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le hle]
      exact hφ''_cont.mono hsub
    rw [hqeq]
    constructor
    · calc 2 * c₀ * r = ∫ _u in (tBar - r)..(tBar + r), c₀ := by
              rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ ∫ u in (tBar - r)..(tBar + r), φ'' u :=
            intervalIntegral.integral_mono_on hle intervalIntegrable_const hint_φ''
              (fun u hu ↦ (hbounds u (hsub hu)).1)
    · calc ∫ u in (tBar - r)..(tBar + r), φ'' u
          ≤ ∫ _u in (tBar - r)..(tBar + r), C₀ :=
            intervalIntegral.integral_mono_on hle hint_φ'' intervalIntegrable_const
              (fun u hu ↦ (hbounds u (hsub hu)).2)
        _ = 2 * C₀ * r := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  refine ⟨hderiv_r tTilde ⟨htTilde, le_rfl⟩, ?_⟩
  have hφ'_cont : ContinuousOn φ' (Set.Icc (tBar - tTilde) (tBar + tTilde)) := fun u hu ↦
    (hφ' u hu).continuousAt.continuousWithinAt
  have hqDeriv_eq : ∀ r ∈ Set.Icc 0 tTilde,
      qPhiDeriv φ tBar r = φ' (tBar + r) - φ' (tBar - r) := fun r hr ↦ by
    rw [qPhiDeriv_def,
      (hφ _ ⟨by linarith [hr.1, hr.2], by linarith [hr.2]⟩).deriv,
      (hφ _ ⟨by linarith [hr.2], by linarith [hr.1, hr.2]⟩).deriv]
  have hqDeriv_cont : ContinuousOn (fun r ↦ qPhiDeriv φ tBar r) (Set.Icc 0 tTilde) := by
    have hadd : Continuous (fun r : ℝ ↦ tBar + r) := continuous_const.add continuous_id
    have hsub' : Continuous (fun r : ℝ ↦ tBar - r) := continuous_const.sub continuous_id
    have h1 : ContinuousOn (fun r ↦ φ' (tBar + r) - φ' (tBar - r)) (Set.Icc 0 tTilde) :=
      (hφ'_cont.comp hadd.continuousOn
        (fun r hr ↦ ⟨by linarith [hr.1, hr.2], by linarith [hr.2]⟩)).sub
      (hφ'_cont.comp hsub'.continuousOn
        (fun r hr ↦ ⟨by linarith [hr.2], by linarith [hr.1, hr.2]⟩))
    exact h1.congr hqDeriv_eq
  have hq_int : qPhi φ tBar tTilde = ∫ r in (0 : ℝ)..tTilde, qPhiDeriv φ tBar r := by
    have h0 : qPhi φ tBar 0 = 0 := by simp [qPhi_def]; ring
    have hsub0 : qPhi φ tBar tTilde = qPhi φ tBar tTilde - qPhi φ tBar 0 := by
      rw [h0, sub_zero]
    rw [hsub0]
    symm
    apply intervalIntegral.integral_eq_sub_of_hasDerivAt
    · intro r hr
      rw [Set.uIcc_of_le htTilde] at hr
      have hplus : HasDerivAt (fun s ↦ φ (tBar + s)) (φ' (tBar + r)) r := by
        simpa [add_comm] using
          (hφ _ ⟨by linarith [hr.1, hr.2], by linarith [hr.2]⟩).comp_const_add tBar r
      have hminus : HasDerivAt (fun s ↦ φ (tBar - s)) (-φ' (tBar - r)) r := by
        simpa using
          (hφ _ ⟨by linarith [hr.2], by linarith [hr.1, hr.2]⟩).comp_const_sub tBar r
      have hfun : qPhi φ tBar = fun s ↦ φ (tBar + s) + φ (tBar - s) - 2 * φ tBar :=
        funext (fun s ↦ qPhi_def φ tBar s)
      rw [hfun, hqDeriv_eq r hr]
      simpa [sub_eq_add_neg] using (hplus.add hminus).sub_const (2 * φ tBar)
    · apply ContinuousOn.intervalIntegrable
      rwa [Set.uIcc_of_le htTilde]
  have hint_qD : IntervalIntegrable (fun r ↦ qPhiDeriv φ tBar r) volume 0 tTilde := by
    apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le htTilde]
  have hint_lin : ∀ k : ℝ, IntervalIntegrable (fun r : ℝ ↦ 2 * k * r) volume 0 tTilde := fun k ↦
    (continuous_const.mul continuous_id).intervalIntegrable 0 tTilde
  have hval_lin : ∀ k : ℝ, ∫ r in (0 : ℝ)..tTilde, 2 * k * r = k * tTilde ^ 2 := fun k ↦ by
    rw [intervalIntegral.integral_const_mul, integral_id]
    ring
  rw [hq_int]
  constructor
  · calc c₀ * tTilde ^ 2 = ∫ r in (0 : ℝ)..tTilde, 2 * c₀ * r := (hval_lin c₀).symm
      _ ≤ ∫ r in (0 : ℝ)..tTilde, qPhiDeriv φ tBar r :=
          intervalIntegral.integral_mono_on htTilde (hint_lin c₀) hint_qD
            (fun r hr ↦ (hderiv_r r hr).1)
  · calc ∫ r in (0 : ℝ)..tTilde, qPhiDeriv φ tBar r
        ≤ ∫ r in (0 : ℝ)..tTilde, 2 * C₀ * r :=
          intervalIntegral.integral_mono_on htTilde hint_qD (hint_lin C₀)
            (fun r hr ↦ (hderiv_r r hr).2)
      _ = C₀ * tTilde ^ 2 := hval_lin C₀

/-- Corollary of `qPhi_nondegenerate_bounds_of_hasDerivAt` for a $C^2$ function on an open
interval `(a, b)` containing `[tBar - tTilde, tBar + tTilde]` (Lemma `lem:q-nondegenerate`). -/
theorem qPhi_nondegenerate_bounds {φ : ℝ → ℝ} {a b c₀ C₀ tBar tTilde : ℝ}
    (htTilde : 0 ≤ tTilde) (hsub : Set.Icc (tBar - tTilde) (tBar + tTilde) ⊆ Set.Ioo a b)
    (hφ_c2 : ContDiffOn ℝ 2 φ (Set.Ioo a b))
    (hbounds : ∀ u ∈ Set.Icc (tBar - tTilde) (tBar + tTilde),
      c₀ ≤ deriv (deriv φ) u ∧ deriv (deriv φ) u ≤ C₀) :
    (2 * c₀ * tTilde ≤ qPhiDeriv φ tBar tTilde ∧ qPhiDeriv φ tBar tTilde ≤ 2 * C₀ * tTilde) ∧
      (c₀ * tTilde ^ 2 ≤ qPhi φ tBar tTilde ∧ qPhi φ tBar tTilde ≤ C₀ * tTilde ^ 2) := by
  have hopen : IsOpen (Set.Ioo a b) := isOpen_Ioo
  have hd1 : DifferentiableOn ℝ φ (Set.Ioo a b) :=
    hφ_c2.differentiableOn (by norm_num)
  have hφ'_c1 : ContDiffOn ℝ 1 (deriv φ) (Set.Ioo a b) := by
    have hdw := hφ_c2.derivWithin hopen.uniqueDiffOn (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
    refine hdw.congr (fun u hu ↦ ?_)
    exact (derivWithin_of_isOpen hopen hu).symm
  have hd2 : DifferentiableOn ℝ (deriv φ) (Set.Ioo a b) :=
    hφ'_c1.differentiableOn one_ne_zero
  have hφ''_cont : ContinuousOn (deriv (deriv φ)) (Set.Ioo a b) := by
    have hdw := hφ'_c1.continuousOn_derivWithin hopen.uniqueDiffOn le_rfl
    refine hdw.congr (fun u hu ↦ ?_)
    exact (derivWithin_of_isOpen hopen hu).symm
  exact qPhi_nondegenerate_bounds_of_hasDerivAt htTilde
    (fun u hu ↦ ((hd1 u (hsub hu)).differentiableAt (hopen.mem_nhds (hsub hu))).hasDerivAt)
    (fun u hu ↦ ((hd2 u (hsub hu)).differentiableAt (hopen.mem_nhds (hsub hu))).hasDerivAt)
    (hφ''_cont.mono hsub) hbounds

/-! ### 2. Curve Geometry, Extension Operator Helpers, and Sum-Map Injectivity -/

namespace ConvexPlanarCurve

variable (Γ : ConvexPlanarCurve)

/-- Strict monotonicity of `Γ.angle` on `Γ.paramDomain`. -/
private lemma strictMonoOn_angle_aux : StrictMonoOn Γ.angle Γ.paramDomain := by
  rw [paramDomain_def]
  exact Γ.strictMono_angle

/-- Derivative of `Γ.pos` within `Γ.paramDomain` equals `Γ.tangent`. -/
lemma hasDerivWithinAt_pos {t : ℝ} (ht : t ∈ Γ.paramDomain) :
    HasDerivWithinAt Γ.pos (Γ.tangent t) Γ.paramDomain t := by
  rw [paramDomain_def] at ht ⊢
  rw [tangent_def]
  exact Γ.hasDeriv_pos t ht

/-- Injectivity of `Γ.pos` on `Γ.fundDomain`. -/
lemma injOn_pos_fundDomain : Set.InjOn Γ.pos Γ.fundDomain := by
  rw [fundDomain_def]
  exact Γ.injOn_pos

/-- Total arc-length measure on `[0, L]` equals `ENNReal.ofReal Γ.length`. -/
lemma arcLengthMeasure_univ : Γ.arcLengthMeasure Set.univ = ENNReal.ofReal Γ.length := by
  rw [arcLengthMeasure_def, Measure.restrict_apply_univ, Real.volume_Icc, sub_zero]

/-- Total surface measure of `Γ` equals `ENNReal.ofReal Γ.length`. -/
lemma surfaceMeasure_univ : Γ.surfaceMeasure Set.univ = ENNReal.ofReal Γ.length := by
  rw [surfaceMeasure_def, Measure.map_apply_of_aemeasurable Γ.aemeasurable_pos MeasurableSet.univ,
    preimage_univ, Γ.arcLengthMeasure_univ]

/-- `Γ.surfaceMeasure` is a finite measure. -/
lemma isFiniteMeasure_surfaceMeasure : IsFiniteMeasure Γ.surfaceMeasure :=
  ⟨by rw [Γ.surfaceMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

/-- `Γ.arcLengthMeasure` is a finite measure. -/
lemma isFiniteMeasure_arcLengthMeasure : IsFiniteMeasure Γ.arcLengthMeasure :=
  ⟨by rw [Γ.arcLengthMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

/-- On the open parameter interval `(0, L)`, `Γ.pos t ∈ Γ.pos '' I` iff `t ∈ I` for every
subset `I ⊆ [0, L]`. -/
lemma pos_mem_image_iff_of_mem_Ioo {I : Set ℝ} (hI : I ⊆ Set.Icc 0 Γ.length)
    {t : ℝ} (ht : t ∈ Set.Ioo 0 Γ.length) :
    Γ.pos t ∈ Γ.pos '' I ↔ t ∈ I := by
  constructor
  · rintro ⟨s, hsI, hst⟩
    have hs := hI hsI
    have ht_fund : t ∈ Γ.fundDomain := by
      rw [fundDomain_def]
      split_ifs
      · exact ⟨ht.1.le, ht.2⟩
      · exact ⟨ht.1.le, ht.2.le⟩
    by_cases hc : Γ.isClosed = true
    · rcases lt_or_eq_of_le hs.2 with hslt | rfl
      · have hs_fund : s ∈ Γ.fundDomain := by simp [fundDomain_def, hc, hs.1, hslt]
        have hEq : s = t := Γ.injOn_pos_fundDomain hs_fund ht_fund hst
        rwa [← hEq]
      · have h0_fund : (0 : ℝ) ∈ Γ.fundDomain := by simp [fundDomain_def, hc, Γ.length_pos]
        have hposL : Γ.pos Γ.length = Γ.pos 0 := by
          simpa [zero_add] using Γ.periodic_pos hc 0
        rw [hposL] at hst
        have hEq : (0 : ℝ) = t := Γ.injOn_pos_fundDomain h0_fund ht_fund hst
        linarith [ht.1]
    · have hs_fund : s ∈ Γ.fundDomain := by simp [fundDomain_def, hc, hs]
      have hEq : s = t := Γ.injOn_pos_fundDomain hs_fund ht_fund hst
      rwa [← hEq]
  · intro htI
    exact ⟨t, htI, rfl⟩

/-- The pullback of `Γ.pos '' I` agrees with `I` a.e. with respect to `Γ.arcLengthMeasure`. -/
lemma pos_preimage_image_ae_eq {I : Set ℝ} (hI : I ⊆ Set.Icc 0 Γ.length) :
    Γ.pos ⁻¹' (Γ.pos '' I) =ᵐ[Γ.arcLengthMeasure] I := by
  rw [arcLengthMeasure_def]
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 Γ.length)), t ∈ Set.Ioo 0 Γ.length := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    exact ae_restrict_mem measurableSet_Ioo
  filter_upwards [hae] with t ht
  exact Γ.pos_mem_image_iff_of_mem_Ioo hI ht

private lemma continuous_extensionPhase (x : EuclideanSpace ℝ (Fin 2)) :
    Continuous (fun ξ : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)) :=
  Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp
      (continuous_const.mul (continuous_const.inner continuous_id))).mul continuous_const)

/-- Parameter-space integral representation of `Γ.extensionOp`. -/
lemma extensionOp_eq_integral_param {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : AEStronglyMeasurable f Γ.surfaceMeasure) (x : EuclideanSpace ℝ (Fin 2)) :
    Γ.extensionOp f x =
      ∫ t in Set.Icc 0 Γ.length,
        Complex.exp (((2 * Real.pi * ⟪x, Γ.pos t⟫_ℝ : ℝ) : ℂ) * Complex.I) * f (Γ.pos t) := by
  rw [extensionOp_def, surfaceMeasure_def, arcLengthMeasure_def]
  have hphase := continuous_extensionPhase x
  have hmeas : AEStronglyMeasurable
      (fun ξ ↦ Complex.exp (((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * f ξ)
      (Measure.map Γ.pos (volume.restrict (Set.Icc 0 Γ.length))) := by
    rw [← Γ.arcLengthMeasure_def, ← Γ.surfaceMeasure_def]
    exact hphase.aestronglyMeasurable.mul hf
  rw [MeasureTheory.integral_map (by simpa [arcLengthMeasure_def] using Γ.aemeasurable_pos) hmeas]

/-- Parameter-space integral of `Γ.extensionOp f` restricted to the parameter support `I`. -/
lemma extensionOp_eq_integral_of_support {I : Set ℝ} (hI_meas : MeasurableSet I)
    (hI_sub : I ⊆ Set.Icc 0 Γ.length) {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : AEStronglyMeasurable f Γ.surfaceMeasure)
    (hf_supp : ∀ ξ, ξ ∉ Γ.pos '' I → f ξ = 0) (x : EuclideanSpace ℝ (Fin 2)) :
    Γ.extensionOp f x =
      ∫ t in I,
        Complex.exp (((2 * Real.pi * ⟪x, Γ.pos t⟫_ℝ : ℝ) : ℂ) * Complex.I) * f (Γ.pos t) := by
  rw [Γ.extensionOp_eq_integral_param hf x]
  have hae : ∀ᵐ t ∂(volume.restrict (Set.Icc 0 Γ.length)), t ∈ Set.Ioo 0 Γ.length := by
    rw [Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
    exact ae_restrict_mem measurableSet_Ioo
  have hcongr : (fun t ↦
      Complex.exp (((2 * Real.pi * ⟪x, Γ.pos t⟫_ℝ : ℝ) : ℂ) * Complex.I) * f (Γ.pos t)) =ᵐ[
        volume.restrict (Set.Icc 0 Γ.length)]
      I.indicator (fun t ↦
        Complex.exp (((2 * Real.pi * ⟪x, Γ.pos t⟫_ℝ : ℝ) : ℂ) * Complex.I) * f (Γ.pos t)) := by
    filter_upwards [hae] with t ht
    by_cases htI : t ∈ I
    · simp [Set.indicator_of_mem htI]
    · have hnot : Γ.pos t ∉ Γ.pos '' I := by
        rwa [Γ.pos_mem_image_iff_of_mem_Ioo hI_sub ht]
      simp [Set.indicator_of_notMem htI, hf_supp _ hnot]
  rw [integral_congr_ae hcongr, integral_indicator hI_meas,
    Measure.restrict_restrict hI_meas, Set.inter_eq_left.mpr hI_sub]

/-- Pointwise bound on `‖Γ.extensionOp f x‖` by the $L^1(\Gamma, \mathrm{d}\sigma)$ norm of `f`. -/
lemma norm_extensionOp_le {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖Γ.extensionOp f x‖ ≤ ∫ ξ, ‖f ξ‖ ∂Γ.surfaceMeasure := by
  rw [extensionOp_def]
  calc ‖∫ ξ, Complex.exp (((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * f ξ
          ∂Γ.surfaceMeasure‖
      ≤ ∫ ξ, ‖Complex.exp (((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * f ξ‖
          ∂Γ.surfaceMeasure := norm_integral_le_integral_norm _
    _ = ∫ ξ, ‖f ξ‖ ∂Γ.surfaceMeasure := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
        dsimp only
        rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The extension operator of an $L^1(\Gamma, \mathrm{d}\sigma)$ function is continuous on
$\mathbb{R}^2$. -/
lemma continuous_extensionOp {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : Integrable f Γ.surfaceMeasure) :
    Continuous (Γ.extensionOp f) := by
  have hfun : Γ.extensionOp f = fun x ↦
      ∫ ξ, Complex.exp (((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * f ξ
        ∂Γ.surfaceMeasure :=
    funext (fun x ↦ Γ.extensionOp_def f x)
  rw [hfun]
  refine MeasureTheory.continuous_of_dominated (bound := fun ξ ↦ ‖f ξ‖) ?_ ?_ hf.norm ?_
  · intro x
    have hphase := continuous_extensionPhase x
    exact hphase.aestronglyMeasurable.mul hf.aestronglyMeasurable
  · intro x
    refine Filter.Eventually.of_forall fun ξ ↦ ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  · refine Filter.Eventually.of_forall fun ξ ↦ ?_
    exact (Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp
        (continuous_const.mul (continuous_id.inner continuous_const))).mul
          continuous_const)).mul continuous_const

/-- Integrability of the oscillatory integrand in `Γ.extensionOp`. -/
lemma integrable_extensionOp_integrand {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : Integrable f Γ.surfaceMeasure) (x : EuclideanSpace ℝ (Fin 2)) :
    Integrable (fun ξ ↦ Complex.exp (((2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I) * f ξ)
      Γ.surfaceMeasure := by
  have hphase := continuous_extensionPhase x
  refine hf.norm.mono' (hphase.aestronglyMeasurable.mul hf.aestronglyMeasurable) ?_
  refine Filter.Eventually.of_forall fun ξ ↦ ?_
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Additivity of `Γ.extensionOp`. -/
lemma extensionOp_add {f g : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf : Integrable f Γ.surfaceMeasure) (hg : Integrable g Γ.surfaceMeasure)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Γ.extensionOp (f + g) x = Γ.extensionOp f x + Γ.extensionOp g x := by
  rw [extensionOp_def, extensionOp_def, extensionOp_def,
    ← integral_add (Γ.integrable_extensionOp_integrand hf x)
      (Γ.integrable_extensionOp_integrand hg x)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
  simp [mul_add]

/-- Additivity of `Γ.extensionOp` on indicators of disjoint sets. -/
lemma extensionOp_indicator_add {A B : Set (EuclideanSpace ℝ (Fin 2))}
    (hdisj : Disjoint A B) {f : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hfA : Integrable (Set.indicator A f) Γ.surfaceMeasure)
    (hfB : Integrable (Set.indicator B f) Γ.surfaceMeasure)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Γ.extensionOp (Set.indicator (A ∪ B) f) x =
      Γ.extensionOp (Set.indicator A f) x + Γ.extensionOp (Set.indicator B f) x := by
  have hEq : Set.indicator (A ∪ B) f = Set.indicator A f + Set.indicator B f := by
    ext ξ
    exact congrFun (Set.indicator_union_of_disjoint hdisj f) ξ
  rw [hEq, Γ.extensionOp_add hfA hfB x]

/-- Fundamental theorem of calculus for projections of `Γ.pos` onto a fixed direction `v`. -/
lemma inner_pos_sub_eq_integral {a b : ℝ} (hsub : Set.Icc a b ⊆ Γ.paramDomain)
    (hab : a ≤ b) (v : EuclideanSpace ℝ (Fin 2)) :
    ⟪Γ.pos b - Γ.pos a, v⟫_ℝ = ∫ r in a..b, ⟪Γ.tangent r, v⟫_ℝ := by
  rw [inner_sub_left]
  symm
  have hcont_tan : ContinuousOn (fun r ↦ ⟪Γ.tangent r, v⟫_ℝ) (Set.Icc a b) := by
    have hfun : (fun r ↦ ⟪Γ.tangent r, v⟫_ℝ) =
        fun r ↦ Real.cos (Γ.angle r) * v 0 + Real.sin (Γ.angle r) * v 1 := by
      ext r
      simp [tangent_def, unitVec_def, inner_fin2]
    rw [hfun]
    have hang := Γ.continuousOn_angle.mono hsub
    exact ((Real.continuous_cos.comp_continuousOn hang).mul continuousOn_const).add
      ((Real.continuous_sin.comp_continuousOn hang).mul continuousOn_const)
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab
  · exact (Γ.continuousOn_pos.mono hsub).inner continuousOn_const
  · intro r hr
    have hpos_d : HasDerivAt Γ.pos (Γ.tangent r) r :=
      ((Γ.hasDerivWithinAt_pos (hsub (Set.Ioo_subset_Icc_self hr))).mono hsub).hasDerivAt
        (Icc_mem_nhds hr.1 hr.2)
    simpa using hpos_d.inner ℝ (hasDerivAt_const r v)
  · apply ContinuousOn.intervalIntegrable
    rwa [Set.uIcc_of_le hab]

/-- Any arc of `Γ` of total angular turning at most $\pi / 2$ is bi-Lipschitz with lower
constant $\sqrt{2} / 2$. -/
lemma biLipschitz_of_angle_range_le_pi_div_two {a b : ℝ}
    (hsub : Set.Icc a b ⊆ Γ.paramDomain) (hang : Γ.angle b - Γ.angle a ≤ Real.pi / 2) :
    ∀ s ∈ Set.Icc a b, ∀ t ∈ Set.Icc a b,
      (Real.sqrt 2 / 2) * |s - t| ≤ ‖Γ.pos s - Γ.pos t‖ := by
  set θ₀ : ℝ := (Γ.angle a + Γ.angle b) / 2 with hθ₀
  have hcos_ge : ∀ r ∈ Set.Icc a b, Real.sqrt 2 / 2 ≤ Real.cos (Γ.angle r - θ₀) := by
    intro r hr
    have hmono := Γ.strictMonoOn_angle_aux.monotoneOn
    have hle1 : Γ.angle a ≤ Γ.angle r := hmono (hsub ⟨le_rfl, hr.1.trans hr.2⟩) (hsub hr) hr.1
    have hle2 : Γ.angle r ≤ Γ.angle b := hmono (hsub hr) (hsub ⟨hr.1.trans hr.2, le_rfl⟩) hr.2
    have habs : |Γ.angle r - θ₀| ≤ Real.pi / 4 := by
      rw [abs_le]
      constructor <;> linarith [hθ₀]
    have hcos_eq : Real.cos (Γ.angle r - θ₀) = Real.cos (|Γ.angle r - θ₀|) := by
      rcases le_or_gt 0 (Γ.angle r - θ₀) with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_neg h, Real.cos_neg]
    rw [hcos_eq, ← Real.cos_pi_div_four]
    exact Real.antitoneOn_cos ⟨abs_nonneg _, by linarith [Real.pi_pos]⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ habs
  have hle_case : ∀ s t, s ∈ Set.Icc a b → t ∈ Set.Icc a b → s ≤ t →
      (Real.sqrt 2 / 2) * (t - s) ≤ ‖Γ.pos t - Γ.pos s‖ := by
    intro s t hs ht hst
    have hsub_st : Set.Icc s t ⊆ Γ.paramDomain :=
      (Set.Icc_subset_Icc hs.1 ht.2).trans hsub
    have hint_eq : ⟪Γ.pos t - Γ.pos s, unitVec θ₀⟫_ℝ =
        ∫ r in s..t, Real.cos (Γ.angle r - θ₀) := by
      rw [Γ.inner_pos_sub_eq_integral hsub_st hst (unitVec θ₀)]
      refine intervalIntegral.integral_congr (fun r _ ↦ ?_)
      rw [tangent_def, inner_unitVec_unitVec_eq_cos]
    have hcont_cos : ContinuousOn (fun r ↦ Real.cos (Γ.angle r - θ₀)) (Set.Icc s t) :=
      Real.continuous_cos.comp_continuousOn ((Γ.continuousOn_angle.mono hsub_st).sub
        continuousOn_const)
    have hge : (Real.sqrt 2 / 2) * (t - s) ≤ ⟪Γ.pos t - Γ.pos s, unitVec θ₀⟫_ℝ := by
      rw [hint_eq]
      calc (Real.sqrt 2 / 2) * (t - s) = ∫ _r in s..t, Real.sqrt 2 / 2 := by
            rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ ∫ r in s..t, Real.cos (Γ.angle r - θ₀) :=
            intervalIntegral.integral_mono_on hst intervalIntegrable_const
              (by apply ContinuousOn.intervalIntegrable; rwa [Set.uIcc_of_le hst])
              (fun r hr ↦ hcos_ge r ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩)
    calc (Real.sqrt 2 / 2) * (t - s)
        ≤ ⟪Γ.pos t - Γ.pos s, unitVec θ₀⟫_ℝ := hge
      _ ≤ ‖Γ.pos t - Γ.pos s‖ * ‖unitVec θ₀‖ := real_inner_le_norm _ _
      _ = ‖Γ.pos t - Γ.pos s‖ := by rw [norm_unitVec, mul_one]
  intro s hs t ht
  rcases le_total s t with hst | hts
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst), norm_sub_rev]
    exact hle_case s t hs ht hst
  · rw [abs_of_nonneg (sub_nonneg.mpr hts)]
    exact hle_case t s ht hs hts

/-- Injectivity of the sum map $(u, v) \mapsto \gamma(u) + \gamma(v)$ on ordered pairs inside any
convex arc of total turning strictly less than $\pi$. -/
lemma sumMap_injOn_of_strictMono_angle {a d : ℝ} {I₁ I₂ : Set ℝ}
    (hsub : Set.Icc a d ⊆ Γ.paramDomain) (hang : Γ.angle d - Γ.angle a < Real.pi)
    (hI₁ : I₁ ⊆ Set.Icc a d) (hI₂ : I₂ ⊆ Set.Icc a d)
    (hord : ∀ u ∈ I₁, ∀ v ∈ I₂, u ≤ v) :
    Set.InjOn (fun p : ℝ × ℝ ↦ Γ.pos p.1 + Γ.pos p.2) (I₁ ×ˢ I₂) := by
  set θ₀ : ℝ := (Γ.angle a + Γ.angle d) / 2 with hθ₀
  have hproj_strictMono : StrictMonoOn (fun t ↦ ⟪Γ.pos t, unitVec θ₀⟫_ℝ) (Set.Icc a d) := by
    intro s hs t ht hst
    have hsub_st : Set.Icc s t ⊆ Γ.paramDomain := (Set.Icc_subset_Icc hs.1 ht.2).trans hsub
    have hdiff : ⟪Γ.pos t, unitVec θ₀⟫_ℝ - ⟪Γ.pos s, unitVec θ₀⟫_ℝ =
        ∫ r in s..t, Real.cos (Γ.angle r - θ₀) := by
      rw [← inner_sub_left, Γ.inner_pos_sub_eq_integral hsub_st hst.le (unitVec θ₀)]
      refine intervalIntegral.integral_congr (fun r _ ↦ ?_)
      rw [tangent_def, inner_unitVec_unitVec_eq_cos]
    have hpos_cos : ∀ r ∈ Set.Icc s t, 0 < Real.cos (Γ.angle r - θ₀) := by
      intro r hr
      have hmono := Γ.strictMonoOn_angle_aux.monotoneOn
      have h1 : Γ.angle a ≤ Γ.angle r :=
        hmono (hsub ⟨le_rfl, hs.1.trans (hst.le.trans ht.2)⟩)
          (hsub ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩) (hs.1.trans hr.1)
      have h2 : Γ.angle r ≤ Γ.angle d :=
        hmono (hsub ⟨hs.1.trans hr.1, hr.2.trans ht.2⟩)
          (hsub ⟨hs.1.trans (hst.le.trans ht.2), le_rfl⟩) (hr.2.trans ht.2)
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ₀], by linarith [hθ₀]⟩
    have hcont : ContinuousOn (fun r ↦ Real.cos (Γ.angle r - θ₀)) (Set.Icc s t) :=
      Real.continuous_cos.comp_continuousOn
        ((Γ.continuousOn_angle.mono hsub_st).sub continuousOn_const)
    have hpos_int : 0 < ∫ r in s..t, Real.cos (Γ.angle r - θ₀) :=
      intervalIntegral.integral_pos hst hcont
        (fun r hr ↦ (hpos_cos r (Set.Ioc_subset_Icc_self hr)).le)
        ⟨s, ⟨le_rfl, hst.le⟩, hpos_cos s ⟨le_rfl, hst.le⟩⟩
    linarith
  have hcontra : ∀ {u₁ v₁ u₂ v₂ : ℝ},
      u₁ ∈ I₁ → v₁ ∈ I₂ → u₂ ∈ I₁ → v₂ ∈ I₂ →
      Γ.pos u₁ + Γ.pos v₁ = Γ.pos u₂ + Γ.pos v₂ → u₁ < u₂ → False := by
    intro u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂ hsum hlt
    have hveq : Γ.pos u₂ - Γ.pos u₁ = Γ.pos v₁ - Γ.pos v₂ := by
      calc Γ.pos u₂ - Γ.pos u₁
          = (Γ.pos u₂ + Γ.pos v₂) - Γ.pos u₁ - Γ.pos v₂ := by abel
        _ = (Γ.pos u₁ + Γ.pos v₁) - Γ.pos u₁ - Γ.pos v₂ := by rw [← hsum]
        _ = Γ.pos v₁ - Γ.pos v₂ := by abel
    have hvlt : v₂ < v₁ := by
      have hpos : 0 < ⟪Γ.pos u₂ - Γ.pos u₁, unitVec θ₀⟫_ℝ := by
        rw [inner_sub_left, sub_pos]
        exact hproj_strictMono (hI₁ hu₁) (hI₁ hu₂) hlt
      rw [hveq, inner_sub_left, sub_pos] at hpos
      by_contra hle
      push Not at hle
      have := hproj_strictMono.monotoneOn (hI₂ hv₁) (hI₂ hv₂) hle
      linarith
    have hu₂_le_v₂ : u₂ ≤ v₂ := hord u₂ hu₂ v₂ hv₂
    set θs : ℝ := Γ.angle u₂
    have hsub1 : Set.Icc u₁ u₂ ⊆ Γ.paramDomain :=
      (Set.Icc_subset_Icc (hI₁ hu₁).1 (hI₁ hu₂).2).trans hsub
    have hsub2 : Set.Icc v₂ v₁ ⊆ Γ.paramDomain :=
      (Set.Icc_subset_Icc (hI₂ hv₂).1 (hI₂ hv₁).2).trans hsub
    have ha_mem : a ∈ Γ.paramDomain := hsub ⟨le_rfl, (hI₁ hu₁).1.trans (hI₁ hu₁).2⟩
    have hd_mem : d ∈ Γ.paramDomain := hsub ⟨(hI₁ hu₁).1.trans (hI₁ hu₁).2, le_rfl⟩
    have hneg : ⟪Γ.pos u₂ - Γ.pos u₁, normalVec θs⟫_ℝ < 0 := by
      rw [Γ.inner_pos_sub_eq_integral hsub1 hlt.le (normalVec θs)]
      have heq : ∫ r in u₁..u₂, ⟪Γ.tangent r, normalVec θs⟫_ℝ =
          -(∫ r in u₁..u₂, Real.sin (θs - Γ.angle r)) := by
        rw [← intervalIntegral.integral_neg]
        refine intervalIntegral.integral_congr (fun r _ ↦ ?_)
        rw [tangent_def, inner_unitVec_normalVec_eq_sin, ← Real.sin_neg, neg_sub]
      rw [heq, neg_lt_zero]
      have hcont : ContinuousOn (fun r ↦ Real.sin (θs - Γ.angle r)) (Set.Icc u₁ u₂) :=
        Real.continuous_sin.comp_continuousOn
          (continuousOn_const.sub (Γ.continuousOn_angle.mono hsub1))
      have hnn : ∀ r ∈ Set.Ioc u₁ u₂, 0 ≤ Real.sin (θs - Γ.angle r) := by
        intro r hr
        have hr' := Set.Ioc_subset_Icc_self hr
        have h1 : Γ.angle r ≤ θs :=
          Γ.strictMonoOn_angle_aux.monotoneOn (hsub1 hr') (hsub (hI₁ hu₂)) hr'.2
        have h2 : Γ.angle a ≤ Γ.angle r :=
          Γ.strictMonoOn_angle_aux.monotoneOn ha_mem (hsub1 hr') ((hI₁ hu₁).1.trans hr'.1)
        have h3 : θs ≤ Γ.angle d :=
          Γ.strictMonoOn_angle_aux.monotoneOn (hsub (hI₁ hu₂)) hd_mem (hI₁ hu₂).2
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have hpos_u₁ : 0 < Real.sin (θs - Γ.angle u₁) := by
        have h1 : Γ.angle u₁ < θs := Γ.strictMonoOn_angle_aux (hsub (hI₁ hu₁)) (hsub (hI₁ hu₂)) hlt
        have h2 : Γ.angle a ≤ Γ.angle u₁ :=
          Γ.strictMonoOn_angle_aux.monotoneOn ha_mem (hsub (hI₁ hu₁)) (hI₁ hu₁).1
        have h3 : θs ≤ Γ.angle d :=
          Γ.strictMonoOn_angle_aux.monotoneOn (hsub (hI₁ hu₂)) hd_mem (hI₁ hu₂).2
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      exact intervalIntegral.integral_pos hlt hcont hnn ⟨u₁, ⟨le_rfl, hlt.le⟩, hpos_u₁⟩
    have hpos : 0 < ⟪Γ.pos v₁ - Γ.pos v₂, normalVec θs⟫_ℝ := by
      rw [Γ.inner_pos_sub_eq_integral hsub2 hvlt.le (normalVec θs)]
      have heq : ∫ r in v₂..v₁, ⟪Γ.tangent r, normalVec θs⟫_ℝ =
          ∫ r in v₂..v₁, Real.sin (Γ.angle r - θs) := by
        refine intervalIntegral.integral_congr (fun r _ ↦ ?_)
        rw [tangent_def, inner_unitVec_normalVec_eq_sin]
      rw [heq]
      have hcont : ContinuousOn (fun r ↦ Real.sin (Γ.angle r - θs)) (Set.Icc v₂ v₁) :=
        Real.continuous_sin.comp_continuousOn
          ((Γ.continuousOn_angle.mono hsub2).sub continuousOn_const)
      have hnn : ∀ r ∈ Set.Ioc v₂ v₁, 0 ≤ Real.sin (Γ.angle r - θs) := by
        intro r hr
        have hr' := Set.Ioc_subset_Icc_self hr
        have h1 : θs ≤ Γ.angle r :=
          Γ.strictMonoOn_angle_aux.monotoneOn (hsub (hI₁ hu₂)) (hsub2 hr') (hu₂_le_v₂.trans hr'.1)
        have h2 : Γ.angle a ≤ θs :=
          Γ.strictMonoOn_angle_aux.monotoneOn ha_mem (hsub (hI₁ hu₂)) (hI₁ hu₂).1
        have h3 : Γ.angle r ≤ Γ.angle d :=
          Γ.strictMonoOn_angle_aux.monotoneOn (hsub2 hr') hd_mem (hr'.2.trans (hI₂ hv₁).2)
        exact Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
      have hpos_v₁ : 0 < Real.sin (Γ.angle v₁ - θs) := by
        have h1 : θs < Γ.angle v₁ :=
          Γ.strictMonoOn_angle_aux (hsub (hI₁ hu₂)) (hsub (hI₂ hv₁)) (hu₂_le_v₂.trans_lt hvlt)
        have h2 : Γ.angle a ≤ θs :=
          Γ.strictMonoOn_angle_aux.monotoneOn ha_mem (hsub (hI₁ hu₂)) (hI₁ hu₂).1
        have h3 : Γ.angle v₁ ≤ Γ.angle d :=
          Γ.strictMonoOn_angle_aux.monotoneOn (hsub (hI₂ hv₁)) hd_mem (hI₂ hv₁).2
        exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
      exact intervalIntegral.integral_pos hvlt hcont hnn ⟨v₁, ⟨hvlt.le, le_rfl⟩, hpos_v₁⟩
    rw [hveq] at hneg
    linarith
  rintro ⟨u₁, v₁⟩ ⟨hu₁, hv₁⟩ ⟨u₂, v₂⟩ ⟨hu₂, hv₂⟩ hsum
  simp only at hsum
  rcases lt_trichotomy u₁ u₂ with hlt | rfl | hgt
  · exact (hcontra hu₁ hv₁ hu₂ hv₂ hsum hlt).elim
  · have hv : Γ.pos v₁ = Γ.pos v₂ := add_left_cancel hsum
    have hv_eq : v₁ = v₂ := hproj_strictMono.injOn (hI₂ hv₁) (hI₂ hv₂) (by rw [hv])
    exact Prod.ext rfl hv_eq
  · exact (hcontra hu₂ hv₂ hu₁ hv₁ hsum.symm hgt).elim

end ConvexPlanarCurve

end Papers.arxiv_2609_20643
