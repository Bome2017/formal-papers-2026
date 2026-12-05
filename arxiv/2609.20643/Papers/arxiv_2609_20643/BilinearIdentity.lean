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

public import Papers.arxiv_2609_20643.CurvePrelims
public import Mathlib.Analysis.Fourier.FourierTransform

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
import Mathlib.Analysis.Fourier.Convolution
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.Fourier.LpSpace
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.Distribution.TemperedDistribution.Lp
import TauCeti.Analysis.Fourier.Continuous
import TauCeti.Analysis.Fourier.LpSpace
import TauCeti.Analysis.Fourier.NonnegTestFunction

/-!
# Exact Bilinear Identity

This module formalizes Proposition `prop:bilinear-identity` of Section 2.1 of `arXiv:2609.20643`,
relating $\|E_\Gamma f_1 E_\Gamma f_2\|_{L^2(\mathbb{R}^2)}^2$ to the weighted
normal-determinant double integral on ordered disjoint arcs.

All proofs use standard Lean axioms.

## Formalization Notes

None.
-/

public section

open scoped Real ENNReal NNReal Topology InnerProductSpace FourierTransform
open MeasureTheory Set Filter

namespace Papers.arxiv_2609_20643

/-! ### 3. Exact Bilinear Identity (`prop:bilinear-identity`) -/

private lemma lintegral_ofReal_norm_sq_eq_eLpNorm_sq
    {α : Type*} [MeasurableSpace α] {μ : Measure α} {g : α → ℂ}
    (hg : AEStronglyMeasurable g μ) :
    ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) ∂μ = (eLpNorm g 2 μ) ^ (2 : ℝ) := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) hg
  rw [show ((2 : ℝ≥0) : ℝ≥0∞) = 2 by rfl, show ((2 : ℝ≥0) : ℝ) = 2 by rfl] at h
  rw [h]
  refine lintegral_congr (fun x ↦ ?_)
  rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]

private lemma lintegral_norm_sq_fourier_eq {g : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hg : Integrable g) (hg₂ : MemLp g 2) :
    ∫⁻ x, ENNReal.ofReal (‖𝓕 g x‖ ^ 2) = ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) := by
  rw [lintegral_ofReal_norm_sq_eq_eLpNorm_sq (hg.memLp_fourier_two hg₂).aestronglyMeasurable,
    lintegral_ofReal_norm_sq_eq_eLpNorm_sq hg₂.aestronglyMeasurable,
    hg.eLpNorm_fourier_two_eq hg₂]

private lemma lintegral_norm_sq_fourierInv_eq {g : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hg : Integrable g) (hg₂ : MemLp g 2) :
    ∫⁻ x, ENNReal.ofReal (‖𝓕⁻ g x‖ ^ 2) = ∫⁻ x, ENNReal.ofReal (‖g x‖ ^ 2) := by
  have hneg : ∫⁻ x, ENNReal.ofReal (‖𝓕⁻ g x‖ ^ 2) = ∫⁻ x, ENNReal.ofReal (‖𝓕 g x‖ ^ 2) := by
    have hfun : (fun x : EuclideanSpace ℝ (Fin 2) ↦ ENNReal.ofReal (‖𝓕⁻ g x‖ ^ 2)) =
        fun x ↦ ENNReal.ofReal (‖𝓕 g (-x)‖ ^ 2) := by
      ext x
      simp [Real.fourierInv_eq_fourier_neg]
    rw [hfun]
    exact (Measure.measurePreserving_neg
      (volume : Measure (EuclideanSpace ℝ (Fin 2)))).lintegral_comp_emb
      (MeasurableEquiv.neg (EuclideanSpace ℝ (Fin 2))).measurableEmbedding
      (fun y ↦ ENNReal.ofReal (‖𝓕 g y‖ ^ 2))
  rw [hneg, lintegral_norm_sq_fourier_eq hg hg₂]

private noncomputable def planeMeasEquiv : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma planeMeasEquiv_apply (p : EuclideanSpace ℝ (Fin 2)) :
    planeMeasEquiv p = (p 0, p 1) := rfl

private lemma planeMeasEquiv_symm_apply (q : ℝ × ℝ) :
    planeMeasEquiv.symm q = planeVec q.1 q.2 := by
  ext i
  fin_cases i <;> simp [planeMeasEquiv, planeVec_def]

private lemma measurePreserving_planeMeasEquiv :
    MeasurePreserving planeMeasEquiv volume volume :=
  (MeasureTheory.volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 2))

private lemma hasFDerivWithinAt_sumMap (Γ : ConvexPlanarCurve)
    {I₁ I₂ : Set ℝ} (hI₁ : I₁ ⊆ Set.Icc 0 Γ.length) (hI₂ : I₂ ⊆ Set.Icc 0 Γ.length) :
    let s : Set (EuclideanSpace ℝ (Fin 2)) := planeMeasEquiv ⁻¹' (I₁ ×ˢ I₂)
    let S : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
      fun p ↦ Γ.pos (p 0) + Γ.pos (p 1)
    let S' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
      fun p ↦
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Γ.tangent (p 0))).comp
            (EuclideanSpace.proj (0 : Fin 2)) +
          (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Γ.tangent (p 1))).comp
            (EuclideanSpace.proj (1 : Fin 2))
    (∀ p ∈ s, HasFDerivWithinAt S (S' p) s p) ∧
      (∀ p, (S' p).det = det2 (Γ.normal (p 0)) (Γ.normal (p 1))) := by
  intro s S S'
  constructor
  · intro p hp
    have hp0 : p 0 ∈ Γ.paramDomain :=
      Γ.Icc_subset_paramDomain (hI₁ (by simpa [s, planeMeasEquiv_apply] using hp.1))
    have hp1 : p 1 ∈ Γ.paramDomain :=
      Γ.Icc_subset_paramDomain (hI₂ (by simpa [s, planeMeasEquiv_apply] using hp.2))
    have hproj0 : HasFDerivWithinAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0)
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) s p := by
      simpa [EuclideanSpace.coe_proj ℝ] using
        (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivWithinAt
    have hproj1 : HasFDerivWithinAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1)
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)) s p := by
      simpa [EuclideanSpace.coe_proj ℝ] using
        (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivWithinAt
    have h0 : HasFDerivWithinAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ Γ.pos (q 0))
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Γ.tangent (p 0))).comp
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2))) s p :=
      (Γ.hasDerivWithinAt_pos hp0).hasFDerivWithinAt.comp p hproj0
        (fun q hq ↦ Γ.Icc_subset_paramDomain (hI₁ (by simpa [s, planeMeasEquiv_apply] using hq.1)))
    have h1 : HasFDerivWithinAt (fun q : EuclideanSpace ℝ (Fin 2) ↦ Γ.pos (q 1))
        ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Γ.tangent (p 1))).comp
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))) s p :=
      (Γ.hasDerivWithinAt_pos hp1).hasFDerivWithinAt.comp p hproj1
        (fun q hq ↦ Γ.Icc_subset_paramDomain (hI₂ (by simpa [s, planeMeasEquiv_apply] using hq.2)))
    exact h0.add h1
  · intro p
    let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    change (S' p).toLinearMap.det = _
    rw [← LinearMap.det_toMatrix b, Matrix.det_fin_two]
    have hcol0 : S' p (b 0) = Γ.tangent (p 0) := by
      ext i
      simp [S', b, EuclideanSpace.basisFun_apply]
    have hcol1 : S' p (b 1) = Γ.tangent (p 1) := by
      ext i
      simp [S', b, EuclideanSpace.basisFun_apply]
    have hM : ∀ i j : Fin 2, LinearMap.toMatrix b b (S' p).toLinearMap i j = (S' p (b j)) i := by
      intro i j
      simp [LinearMap.toMatrix_apply, b]
    rw [hM 0 0, hM 1 1, hM 0 1, hM 1 0, hcol0, hcol1]
    have hdet : Γ.tangent (p 0) 0 * Γ.tangent (p 1) 1 -
        Γ.tangent (p 1) 0 * Γ.tangent (p 0) 1 = det2 (Γ.tangent (p 0)) (Γ.tangent (p 1)) := by
      rw [det2_def]; ring
    rw [hdet, Γ.tangent_def, Γ.tangent_def, Γ.normal_def, Γ.normal_def,
      det2_unitVec, det2_normalVec]

/-- Exact $[0, \infty]$-valued bilinear identity for `ConvexPlanarCurve`
(Proposition `prop:bilinear-identity`). -/
theorem bilinear_identity (Γ : ConvexPlanarCurve)
    {I₁ I₂ : Set ℝ} (hI₁_meas : MeasurableSet I₁) (hI₂_meas : MeasurableSet I₂)
    (hI₁_sub : I₁ ⊆ Set.Icc 0 Γ.length) (hI₂_sub : I₂ ⊆ Set.Icc 0 Γ.length)
    (hS_inj : Set.InjOn (fun p : ℝ × ℝ ↦ Γ.pos p.1 + Γ.pos p.2) (I₁ ×ˢ I₂))
    {f₁ f₂ : EuclideanSpace ℝ (Fin 2) → ℂ}
    (hf₁ : Integrable f₁ Γ.surfaceMeasure) (hf₂ : Integrable f₂ Γ.surfaceMeasure)
    (hf₁_supp : ∀ ξ, ξ ∉ Γ.pos '' I₁ → f₁ ξ = 0)
    (hf₂_supp : ∀ ξ, ξ ∉ Γ.pos '' I₂ → f₂ ξ = 0) :
    ∫⁻ x : EuclideanSpace ℝ (Fin 2),
      ENNReal.ofReal (‖Γ.extensionOp f₁ x * Γ.extensionOp f₂ x‖ ^ 2) =
      ∫⁻ u in I₁, ∫⁻ v in I₂,
        ENNReal.ofReal (‖f₁ (Γ.pos u)‖ ^ 2 * ‖f₂ (Γ.pos v)‖ ^ 2) /
          ENNReal.ofReal |det2 (Γ.normal u) (Γ.normal v)| := by
  let s : Set (EuclideanSpace ℝ (Fin 2)) := planeMeasEquiv ⁻¹' (I₁ ×ˢ I₂)
  let S : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ Γ.pos (p 0) + Γ.pos (p 1)
  let S' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    fun p ↦
      (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Γ.tangent (p 0))).comp
          (EuclideanSpace.proj (0 : Fin 2)) +
        (ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (Γ.tangent (p 1))).comp
          (EuclideanSpace.proj (1 : Fin 2))
  let F : EuclideanSpace ℝ (Fin 2) → ℂ := fun p ↦ f₁ (Γ.pos (p 0)) * f₂ (Γ.pos (p 1))
  let J : EuclideanSpace ℝ (Fin 2) → ℝ := fun p ↦ |det2 (Γ.normal (p 0)) (Γ.normal (p 1))|
  have hs_meas : MeasurableSet s := (hI₁_meas.prod hI₂_meas).preimage planeMeasEquiv.measurable
  have hS_deriv := hasFDerivWithinAt_sumMap Γ hI₁_sub hI₂_sub
  have hS_inj_s : Set.InjOn S s := by
    intro p hp q hq hpq
    exact planeMeasEquiv.injective (hS_inj hp hq hpq)
  have hS_cont : ContinuousOn S s := by
    have h0 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ Γ.pos (p 0)) s :=
      Γ.continuousOn_pos.comp (EuclideanSpace.proj (0 : Fin 2)).continuous.continuousOn
        (fun p hp ↦ Γ.Icc_subset_paramDomain (hI₁_sub hp.1))
    have h1 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ Γ.pos (p 1)) s :=
      Γ.continuousOn_pos.comp (EuclideanSpace.proj (1 : Fin 2)).continuous.continuousOn
        (fun p hp ↦ Γ.Icc_subset_paramDomain (hI₂_sub hp.2))
    exact h0.add h1
  have hJ_cont : ContinuousOn J s := by
    have hfun : J = fun p ↦ |Real.sin (Γ.angle (p 1) - Γ.angle (p 0))| := by
      ext p; simp [J, Γ.normal_def, det2_normalVec]
    rw [hfun]
    have ha0 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ Γ.angle (p 0)) s :=
      Γ.continuousOn_angle.comp (EuclideanSpace.proj (0 : Fin 2)).continuous.continuousOn
        (fun p hp ↦ Γ.Icc_subset_paramDomain (hI₁_sub hp.1))
    have ha1 : ContinuousOn (fun p : EuclideanSpace ℝ (Fin 2) ↦ Γ.angle (p 1)) s :=
      Γ.continuousOn_angle.comp (EuclideanSpace.proj (1 : Fin 2)).continuous.continuousOn
        (fun p hp ↦ Γ.Icc_subset_paramDomain (hI₂_sub hp.2))
    exact continuous_abs.comp_continuousOn (Real.continuous_sin.comp_continuousOn (ha1.sub ha0))
  have hf₁_param : IntegrableOn (fun u ↦ f₁ (Γ.pos u)) I₁ volume := by
    have hf₁' : Integrable f₁ (Measure.map Γ.pos Γ.arcLengthMeasure) := by
      rwa [← Γ.surfaceMeasure_def]
    have h1 : Integrable (fun u ↦ f₁ (Γ.pos u)) Γ.arcLengthMeasure :=
      (integrable_map_measure hf₁'.aestronglyMeasurable Γ.aemeasurable_pos).mp hf₁'
    rw [ConvexPlanarCurve.arcLengthMeasure_def] at h1
    exact Integrable.mono_measure h1 (Measure.restrict_mono hI₁_sub le_rfl)
  have hf₂_param : IntegrableOn (fun v ↦ f₂ (Γ.pos v)) I₂ volume := by
    have hf₂' : Integrable f₂ (Measure.map Γ.pos Γ.arcLengthMeasure) := by
      rwa [← Γ.surfaceMeasure_def]
    have h2 : Integrable (fun v ↦ f₂ (Γ.pos v)) Γ.arcLengthMeasure :=
      (integrable_map_measure hf₂'.aestronglyMeasurable Γ.aemeasurable_pos).mp hf₂'
    rw [ConvexPlanarCurve.arcLengthMeasure_def] at h2
    exact Integrable.mono_measure h2 (Measure.restrict_mono hI₂_sub le_rfl)
  have hF_int : IntegrableOn F s volume := by
    have hprod : Integrable (fun q : ℝ × ℝ ↦ f₁ (Γ.pos q.1) * f₂ (Γ.pos q.2))
        ((volume.restrict I₁).prod (volume.restrict I₂)) :=
      hf₁_param.mul_prod hf₂_param
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at hprod
    have hmp := measurePreserving_planeMeasEquiv.symm
    have hpre : planeMeasEquiv.symm ⁻¹' s = I₁ ×ˢ I₂ := by ext q; simp [s]
    have hprod' : IntegrableOn (F ∘ planeMeasEquiv.symm) (planeMeasEquiv.symm ⁻¹' s) volume := by
      rw [hpre]
      exact hprod
    exact (hmp.integrableOn_comp_preimage planeMeasEquiv.symm.measurableEmbedding).mp hprod'
  have hRHS_eq :
      (∫⁻ u in I₁, ∫⁻ v in I₂,
        ENNReal.ofReal (‖f₁ (Γ.pos u)‖ ^ 2 * ‖f₂ (Γ.pos v)‖ ^ 2) /
          ENNReal.ofReal |det2 (Γ.normal u) (Γ.normal v)|) =
      ∫⁻ p in s, ENNReal.ofReal (‖F p‖ ^ 2) / ENNReal.ofReal (J p) := by
    have hJ_meas : AEMeasurable J (volume.restrict s) := hJ_cont.aemeasurable hs_meas
    have hF_meas : AEMeasurable (fun p ↦ ENNReal.ofReal (‖F p‖ ^ 2) / ENNReal.ofReal (J p))
        (volume.restrict s) :=
      ((hF_int.aestronglyMeasurable.norm.pow 2).aemeasurable.ennreal_ofReal).div
        hJ_meas.ennreal_ofReal
    have hmp := measurePreserving_planeMeasEquiv.symm
    have hpre : planeMeasEquiv.symm ⁻¹' s = I₁ ×ˢ I₂ := by ext q; simp [s]
    rw [← hmp.setLIntegral_comp_preimage_emb planeMeasEquiv.symm.measurableEmbedding _ s, hpre,
      Measure.volume_eq_prod, ← Measure.prod_restrict]
    have hprod_meas : AEMeasurable
        (fun q : ℝ × ℝ ↦ ENNReal.ofReal (‖F (planeMeasEquiv.symm q)‖ ^ 2) /
          ENNReal.ofReal (J (planeMeasEquiv.symm q)))
        ((volume.restrict I₁).prod (volume.restrict I₂)) := by
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod, ← hpre]
      exact hF_meas.comp_quasiMeasurePreserving (hmp.restrict_preimage_emb
        planeMeasEquiv.symm.measurableEmbedding s).quasiMeasurePreserving
    rw [lintegral_prod _ hprod_meas]
    refine lintegral_congr (fun u ↦ lintegral_congr (fun v ↦ ?_))
    simp [F, J, planeMeasEquiv_symm_apply, mul_pow]
  have hH_eq : ∀ x : EuclideanSpace ℝ (Fin 2),
      Γ.extensionOp f₁ x * Γ.extensionOp f₂ x =
        ∫ p in s, Complex.exp (((2 * Real.pi * ⟪x, S p⟫_ℝ : ℝ) : ℂ) * Complex.I) * F p := by
    intro x
    rw [Γ.extensionOp_eq_integral_of_support hI₁_meas hI₁_sub hf₁.aestronglyMeasurable hf₁_supp,
      Γ.extensionOp_eq_integral_of_support hI₂_meas hI₂_sub hf₂.aestronglyMeasurable hf₂_supp]
    have hmp := measurePreserving_planeMeasEquiv.symm
    have hpre : planeMeasEquiv.symm ⁻¹' s = I₁ ×ˢ I₂ := by ext q; simp [s]
    rw [← hmp.setIntegral_preimage_emb planeMeasEquiv.symm.measurableEmbedding _ s, hpre,
      Measure.volume_eq_prod, ← Measure.prod_restrict]
    rw [← MeasureTheory.integral_prod_mul (f := fun u ↦
        Complex.exp (((2 * Real.pi * ⟪x, Γ.pos u⟫_ℝ : ℝ) : ℂ) * Complex.I) * f₁ (Γ.pos u))
      (g := fun v ↦
        Complex.exp (((2 * Real.pi * ⟪x, Γ.pos v⟫_ℝ : ℝ) : ℂ) * Complex.I) * f₂ (Γ.pos v))]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
    simp only [F, S, planeMeasEquiv_symm_apply, planeVec_zero, planeVec_one, inner_add_right,
      mul_add, Complex.ofReal_add, add_mul, Complex.exp_add]
    ring
  let sPos : Set (EuclideanSpace ℝ (Fin 2)) := {p ∈ s | J p ≠ 0}
  let sZero : Set (EuclideanSpace ℝ (Fin 2)) := {p ∈ s | J p = 0}
  have hsPos_sub : sPos ⊆ s := fun _ h ↦ h.1
  have hsZero_sub : sZero ⊆ s := fun _ h ↦ h.1
  have hsPos_meas : MeasurableSet sPos := by
    have hpre : sPos = s ∩ (Subtype.val '' (((s.domRestrict J) ⁻¹' ({0} : Set ℝ)ᶜ))) := by
      ext p
      simp only [sPos, mem_ofPred_eq, mem_inter_iff, mem_image, mem_preimage, Subtype.exists]
      constructor
      · rintro ⟨hps, hpJ⟩
        exact ⟨hps, p, hps, hpJ, rfl⟩
      · rintro ⟨hps, _, _, hqJ, rfl⟩
        exact ⟨hps, hqJ⟩
    rw [hpre]
    have hopen : IsOpen ((s.domRestrict J) ⁻¹' ({0} : Set ℝ)ᶜ) :=
      isOpen_compl_singleton.preimage hJ_cont.domRestrict
    exact hs_meas.inter ((MeasurableEmbedding.subtype_coe hs_meas).measurableSet_image.mpr
      hopen.measurableSet)
  have hsZero_meas : MeasurableSet sZero := by
    have : sZero = s \ sPos := by ext p; simp [sZero, sPos]
    rw [this]; exact hs_meas.diff hsPos_meas
  have hS_sPos_meas : MeasurableSet (S '' sPos) :=
    hsPos_meas.image_of_continuousOn_injOn (hS_cont.mono hsPos_sub) (hS_inj_s.mono hsPos_sub)
  have hJ_sPos_meas : Measurable (sPos.indicator J) := by
    classical
    have hJ_cont_sub : Continuous (sPos.domRestrict J) := (hJ_cont.mono hsPos_sub).domRestrict
    have hpre_open : ∀ U : Set ℝ, IsOpen U → MeasurableSet ((sPos.indicator J) ⁻¹' U) := by
      intro U hU
      have h1 : (sPos.indicator J) ⁻¹' U =
          (Subtype.val '' ((sPos.domRestrict J) ⁻¹' U)) ∪ (if (0 : ℝ) ∈ U then sPosᶜ else ∅) := by
        ext p
        by_cases hp : p ∈ sPos
        · simp only [mem_preimage, Set.indicator_of_mem hp, mem_union, mem_image, Subtype.exists]
          constructor
          · intro hpU; exact Or.inl ⟨p, hp, hpU, rfl⟩
          · rintro (⟨q, _, hqU, rfl⟩ | h2)
            · exact hqU
            · split_ifs at h2 with h0 <;> simp_all
        · simp only [mem_preimage, Set.indicator_of_notMem hp, mem_union, mem_image,
            Subtype.exists]
          constructor
          · intro h0
            right
            simp only [h0, ↓reduceIte]
            exact hp
          · rintro (⟨x, hx, _, rfl⟩ | h2)
            · exact (hp hx).elim
            · split_ifs at h2 with h0
              · exact h0
              · exact h2.elim
      rw [h1]
      refine ((MeasurableEmbedding.subtype_coe hsPos_meas).measurableSet_image.mpr
        (hU.preimage hJ_cont_sub).measurableSet).union ?_
      split_ifs
      · exact hsPos_meas.compl
      · exact MeasurableSet.empty
    exact measurable_of_isOpen hpre_open
  rw [hRHS_eq]
  by_cases hRHS_fin :
      (∫⁻ p in s, ENNReal.ofReal (‖F p‖ ^ 2) / ENNReal.ofReal (J p)) < ⊤
  · -- Case 1: RHS < ⊤. Construct `g ∈ L¹ ∩ L²` with `𝓕⁻ g = E_Γ f₁ * E_Γ f₂`.
    have hJ_meas : AEMeasurable J (volume.restrict s) := hJ_cont.aemeasurable hs_meas
    have hint_meas : AEMeasurable
        (fun p ↦ ENNReal.ofReal (‖F p‖ ^ 2) / ENNReal.ofReal (J p)) (volume.restrict s) :=
      ((hF_int.aestronglyMeasurable.norm.pow 2).aemeasurable.ennreal_ofReal).div
        hJ_meas.ennreal_ofReal
    have hae_lt_top : ∀ᵐ p ∂(volume.restrict s),
        ENNReal.ofReal (‖F p‖ ^ 2) / ENNReal.ofReal (J p) < ⊤ :=
      ae_lt_top' hint_meas hRHS_fin.ne
    have hF_zero_on_sZero : ∀ᵐ p ∂(volume.restrict s), J p = 0 → F p = 0 := by
      filter_upwards [hae_lt_top] with p hp hJp
      rw [hJp, ENNReal.ofReal_zero] at hp
      by_contra hFp
      have hpos : ENNReal.ofReal (‖F p‖ ^ 2) ≠ 0 := by
        rw [ne_eq, ENNReal.ofReal_eq_zero]; push Not
        exact sq_pos_of_pos (norm_pos_iff.mpr hFp)
      rw [ENNReal.div_zero hpos] at hp
      exact lt_irrefl ⊤ hp
    let Fm : EuclideanSpace ℝ (Fin 2) → ℂ := hF_int.aestronglyMeasurable.mk F
    have hFm_meas : Measurable Fm := hF_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hFm_ae : F =ᵐ[volume.restrict s] Fm := hF_int.aestronglyMeasurable.ae_eq_mk
    let g : EuclideanSpace ℝ (Fin 2) → ℂ :=
      Set.indicator (S '' sPos) (fun ξ ↦
        Fm (Function.invFunOn S sPos ξ) / ((J (Function.invFunOn S sPos ξ) : ℝ) : ℂ))
    have hg_S : ∀ p ∈ sPos, g (S p) = Fm p / ((J p : ℝ) : ℂ) := by
      intro p hp
      dsimp only [g]
      rw [Set.indicator_of_mem (Set.mem_image_of_mem S hp),
        (hS_inj_s.mono hsPos_sub).leftInvOn_invFunOn hp]
    have hg_meas : Measurable g := by
      classical
      intro U hU
      have hmeas_sub : MeasurableSet {p ∈ sPos | Fm p / ((J p : ℝ) : ℂ) ∈ U} := by
        have hq : Measurable (fun p ↦ Fm p / ((sPos.indicator J p : ℝ) : ℂ)) :=
          hFm_meas.div (Complex.continuous_ofReal.measurable.comp hJ_sPos_meas)
        have hEq : {p ∈ sPos | Fm p / ((J p : ℝ) : ℂ) ∈ U} =
            sPos ∩ (fun p ↦ Fm p / ((sPos.indicator J p : ℝ) : ℂ)) ⁻¹' U := by
          ext p; simp only [mem_ofPred_eq, mem_inter_iff, mem_preimage]
          constructor
          · rintro ⟨hp, hpU⟩; exact ⟨hp, by simpa [Set.indicator_of_mem hp] using hpU⟩
          · rintro ⟨hp, hpU⟩; exact ⟨hp, by simpa [Set.indicator_of_mem hp] using hpU⟩
        rw [hEq]; exact hsPos_meas.inter (hq hU)
      have hpre : g ⁻¹' U =
          S '' {p ∈ sPos | Fm p / ((J p : ℝ) : ℂ) ∈ U} ∪
            (if (0 : ℂ) ∈ U then (S '' sPos)ᶜ else ∅) := by
        ext ξ
        simp only [mem_preimage, mem_union, mem_image, mem_ofPred_eq]
        by_cases hξ : ξ ∈ S '' sPos
        · obtain ⟨p, hp, rfl⟩ := hξ
          rw [hg_S p hp]
          have hnot : S p ∉ (if (0 : ℂ) ∈ U then (S '' sPos)ᶜ else ∅) := by
            split_ifs <;> simp [Set.mem_image_of_mem S hp]
          simp only [hnot, or_false]
          constructor
          · intro h; exact ⟨p, ⟨hp, h⟩, rfl⟩
          · rintro ⟨q, ⟨hq, hqU⟩, hqp⟩
            have : q = p := hS_inj_s hq.1 hp.1 hqp
            rwa [← this]
        · rw [show g ξ = 0 from Set.indicator_of_notMem hξ _]
          have hnot : ¬∃ p, (p ∈ sPos ∧ Fm p / ((J p : ℝ) : ℂ) ∈ U) ∧ S p = ξ := by
            rintro ⟨p, ⟨hp, _⟩, rfl⟩; exact hξ ⟨p, hp, rfl⟩
          simp only [hnot, false_or]
          split_ifs with h0 <;> simp [h0, hξ]
      rw [hpre]
      refine (hmeas_sub.image_of_continuousOn_injOn
        (hS_cont.mono (fun _ h ↦ h.1.1)) (hS_inj_s.mono (fun _ h ↦ h.1.1))).union ?_
      split_ifs
      · exact hS_sPos_meas.compl
      · exact MeasurableSet.empty
    have hL2_g : ∫⁻ ξ, ENNReal.ofReal (‖g ξ‖ ^ 2) =
        ∫⁻ p in s, ENNReal.ofReal (‖F p‖ ^ 2) / ENNReal.ofReal (J p) := by
      have h1 : ∫⁻ ξ, ENNReal.ofReal (‖g ξ‖ ^ 2) =
          ∫⁻ ξ in S '' sPos, ENNReal.ofReal (‖g ξ‖ ^ 2) := by
        rw [← lintegral_indicator hS_sPos_meas]
        refine lintegral_congr (fun ξ ↦ ?_)
        by_cases hξ : ξ ∈ S '' sPos
        · simp [Set.indicator_of_mem hξ]
        · simp [g, Set.indicator_of_notMem hξ]
      rw [h1, MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hsPos_meas
        (fun p hp ↦ (hS_deriv.1 p hp.1).mono hsPos_sub) (hS_inj_s.mono hsPos_sub)]
      have h2 : ∫⁻ p in sPos, ENNReal.ofReal |(S' p).det| * ENNReal.ofReal (‖g (S p)‖ ^ 2) =
          ∫⁻ p in sPos, ENNReal.ofReal (‖F p‖ ^ 2) / ENNReal.ofReal (J p) := by
        have hFm_sPos : F =ᵐ[volume.restrict sPos] Fm :=
          ae_restrict_of_ae_restrict_of_subset hsPos_sub hFm_ae
        rw [← lintegral_indicator hsPos_meas, ← lintegral_indicator hsPos_meas]
        refine lintegral_congr_ae ?_
        filter_upwards [(ae_restrict_iff' hsPos_meas).mp hFm_sPos] with p hp
        by_cases hpsPos : p ∈ sPos
        · rw [Set.indicator_of_mem hpsPos, Set.indicator_of_mem hpsPos]
          rw [hS_deriv.2 p, hg_S p hpsPos, ← hp hpsPos]
          have hJpos : 0 < J p := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hpsPos.2)
          change ENNReal.ofReal (J p) * ENNReal.ofReal (‖F p / ((J p : ℝ) : ℂ)‖ ^ 2) =
            ENNReal.ofReal (‖F p‖ ^ 2) / ENNReal.ofReal (J p)
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hJpos.le, div_pow,
            ← ENNReal.ofReal_mul hJpos.le, ← ENNReal.ofReal_div_of_pos hJpos]
          congr 1
          field_simp [hJpos.ne']
        · simp [hpsPos]
      rw [h2]
      have hsplit : s = sPos ∪ sZero := by ext p; simp [sPos, sZero]; tauto
      have hdisj : Disjoint sPos sZero := Set.disjoint_left.mpr (fun _ h1 h2 ↦ h1.2 h2.2)
      rw [hsplit, lintegral_union hsZero_meas hdisj]
      have hzero : ∫⁻ p in sZero, ENNReal.ofReal (‖F p‖ ^ 2) / ENNReal.ofReal (J p) = 0 := by
        rw [lintegral_eq_zero_iff'
          (hint_meas.mono_measure (Measure.restrict_mono hsZero_sub le_rfl))]
        have hF0 : ∀ᵐ p ∂(volume.restrict sZero), J p = 0 → F p = 0 :=
          ae_restrict_of_ae_restrict_of_subset hsZero_sub hF_zero_on_sZero
        filter_upwards [hF0, ae_restrict_mem hsZero_meas] with p hp hpsZero
        simp [hp hpsZero.2]
      rw [hzero, add_zero]
    have hg_int : Integrable g volume := by
      refine ⟨hg_meas.aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_def]
      have h1 : ∫⁻ ξ, ‖g ξ‖ₑ = ∫⁻ ξ in S '' sPos, ‖g ξ‖ₑ := by
        rw [← lintegral_indicator hS_sPos_meas]
        refine lintegral_congr (fun ξ ↦ ?_)
        by_cases hξ : ξ ∈ S '' sPos
        · simp [Set.indicator_of_mem hξ]
        · simp [g, Set.indicator_of_notMem hξ]
      have heq_ofReal : (∫⁻ ξ in S '' sPos, ‖g ξ‖ₑ) =
          ∫⁻ ξ in S '' sPos, ENNReal.ofReal ‖g ξ‖ := by
        refine setLIntegral_congr_fun hS_sPos_meas (fun ξ _ ↦ (ofReal_norm (g ξ)).symm)
      rw [h1, heq_ofReal, MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume
        hsPos_meas (fun p hp ↦ (hS_deriv.1 p hp.1).mono hsPos_sub) (hS_inj_s.mono hsPos_sub)]
      have h2 : ∫⁻ p in sPos, ENNReal.ofReal |(S' p).det| * ENNReal.ofReal ‖g (S p)‖ =
          ∫⁻ p in sPos, ENNReal.ofReal ‖F p‖ := by
        have hFm_sPos : F =ᵐ[volume.restrict sPos] Fm :=
          ae_restrict_of_ae_restrict_of_subset hsPos_sub hFm_ae
        rw [← lintegral_indicator hsPos_meas, ← lintegral_indicator hsPos_meas]
        refine lintegral_congr_ae ?_
        filter_upwards [(ae_restrict_iff' hsPos_meas).mp hFm_sPos] with p hp
        by_cases hpsPos : p ∈ sPos
        · rw [Set.indicator_of_mem hpsPos, Set.indicator_of_mem hpsPos]
          rw [hS_deriv.2 p, hg_S p hpsPos, ← hp hpsPos]
          have hJpos : 0 < J p := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hpsPos.2)
          change ENNReal.ofReal (J p) * ENNReal.ofReal ‖F p / ((J p : ℝ) : ℂ)‖ =
            ENNReal.ofReal ‖F p‖
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hJpos.le,
            ← ENNReal.ofReal_mul hJpos.le, mul_div_cancel₀ _ hJpos.ne']
        · simp [hpsPos]
      rw [h2]
      calc ∫⁻ p in sPos, ENNReal.ofReal ‖F p‖
          ≤ ∫⁻ p in s, ENNReal.ofReal ‖F p‖ := lintegral_mono_set hsPos_sub
        _ < ⊤ := by
            have hfin := hF_int.hasFiniteIntegral
            rw [hasFiniteIntegral_def] at hfin
            simpa [ofReal_norm] using hfin
    have hg_l2 : MemLp g 2 volume := by
      change eLpNorm g 2 volume < ⊤
      have hsq : (eLpNorm g 2 volume) ^ (2 : ℝ) < ⊤ := by
        rw [← lintegral_ofReal_norm_sq_eq_eLpNorm_sq hg_meas.aestronglyMeasurable, hL2_g]
        exact hRHS_fin
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] at hsq
      exact lt_irrefl ⊤ hsq
    have hfourierInv_g : ∀ x : EuclideanSpace ℝ (Fin 2),
        𝓕⁻ g x = Γ.extensionOp f₁ x * Γ.extensionOp f₂ x := by
      intro x
      rw [Real.fourierInv_eq, hH_eq x]
      have h1 : (∫ ξ, Real.fourierChar ⟪ξ, x⟫_ℝ • g ξ) =
          ∫ ξ in S '' sPos, Real.fourierChar ⟪ξ, x⟫_ℝ • g ξ := by
        rw [← integral_indicator hS_sPos_meas]
        refine integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ ?_)
        by_cases hξ : ξ ∈ S '' sPos
        · simp [Set.indicator_of_mem hξ]
        · simp [g, Set.indicator_of_notMem hξ]
      rw [h1, MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hsPos_meas
        (fun p hp ↦ (hS_deriv.1 p hp.1).mono hsPos_sub) (hS_inj_s.mono hsPos_sub)]
      have h2 : (∫ p in sPos, |(S' p).det| • (Real.fourierChar ⟪S p, x⟫_ℝ • g (S p))) =
          ∫ p in sPos, Complex.exp (((2 * Real.pi * ⟪x, S p⟫_ℝ : ℝ) : ℂ) * Complex.I) * F p := by
        have hFm_sPos : F =ᵐ[volume.restrict sPos] Fm :=
          ae_restrict_of_ae_restrict_of_subset hsPos_sub hFm_ae
        refine setIntegral_congr_ae hsPos_meas ?_
        filter_upwards [ae_restrict_iff' hsPos_meas |>.mp hFm_sPos] with p hp hpsPos
        rw [hS_deriv.2 p, hg_S p hpsPos, ← hp hpsPos, real_inner_comm]
        have hJpos : 0 < J p := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hpsPos.2)
        have hJne : ((J p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hJpos.ne'
        change J p • (Real.fourierChar ⟪x, S p⟫_ℝ • (F p / ((J p : ℝ) : ℂ))) = _
        rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply, Complex.real_smul]
        field_simp [hJne]
      rw [h2]
      have hsplit : s = sPos ∪ sZero := by ext p; simp [sPos, sZero]; tauto
      have hdisj : Disjoint sPos sZero := Set.disjoint_left.mpr (fun _ h1 h2 ↦ h1.2 h2.2)
      have hphase_int : IntegrableOn
          (fun p ↦ Complex.exp (((2 * Real.pi * ⟪x, S p⟫_ℝ : ℝ) : ℂ) * Complex.I) * F p) s := by
        refine hF_int.norm.mono' ?_ (Filter.Eventually.of_forall fun p ↦ by
          rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
        have hcont : ContinuousOn (fun p ↦
            Complex.exp (((2 * Real.pi * ⟪x, S p⟫_ℝ : ℝ) : ℂ) * Complex.I)) s :=
          Complex.continuous_exp.comp_continuousOn
            ((Complex.continuous_ofReal.comp_continuousOn
              (continuousOn_const.mul (continuousOn_const.inner hS_cont))).mul continuousOn_const)
        exact (hcont.aestronglyMeasurable hs_meas).mul hF_int.aestronglyMeasurable
      rw [hsplit, setIntegral_union hdisj hsZero_meas (hphase_int.mono_set hsPos_sub)
        (hphase_int.mono_set hsZero_sub)]
      have hzero : ∫ p in sZero,
          Complex.exp (((2 * Real.pi * ⟪x, S p⟫_ℝ : ℝ) : ℂ) * Complex.I) * F p = 0 := by
        refine integral_eq_zero_of_ae ?_
        have hF0 : ∀ᵐ p ∂(volume.restrict sZero), J p = 0 → F p = 0 :=
          ae_restrict_of_ae_restrict_of_subset hsZero_sub hF_zero_on_sZero
        filter_upwards [hF0, ae_restrict_mem hsZero_meas] with p hp hpsZero
        simp [hp hpsZero.2]
      rw [hzero, add_zero]
    have hLHS_eq : ∫⁻ x, ENNReal.ofReal (‖Γ.extensionOp f₁ x * Γ.extensionOp f₂ x‖ ^ 2) =
        ∫⁻ x, ENNReal.ofReal (‖𝓕⁻ g x‖ ^ 2) :=
      lintegral_congr (fun x ↦ by rw [hfourierInv_g x])
    rw [hLHS_eq, lintegral_norm_sq_fourierInv_eq hg_int hg_l2, hL2_g]
  · -- Case 2: RHS = ⊤. Show LHS = ⊤ by contradiction via the L² Fourier transform.
    rw [not_lt, top_le_iff] at hRHS_fin
    rw [hRHS_fin]
    by_contra hLHS_ne_top
    have hLHS_lt_top : ∫⁻ x, ENNReal.ofReal (‖Γ.extensionOp f₁ x * Γ.extensionOp f₂ x‖ ^ 2) < ⊤ :=
      lt_top_iff_ne_top.mpr hLHS_ne_top
    let H : EuclideanSpace ℝ (Fin 2) → ℂ := fun x ↦ Γ.extensionOp f₁ x * Γ.extensionOp f₂ x
    have hH_cont : Continuous H := (Γ.continuous_extensionOp hf₁).mul (Γ.continuous_extensionOp hf₂)
    have hH_l2 : MemLp H 2 volume := by
      change eLpNorm H 2 volume < ⊤
      have hsq : (eLpNorm H 2 volume) ^ (2 : ℝ) < ⊤ := by
        rw [← lintegral_ofReal_norm_sq_eq_eLpNorm_sq hH_cont.aestronglyMeasurable]
        exact hLHS_lt_top
      by_contra htop
      rw [not_lt, top_le_iff] at htop
      rw [htop, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 2)] at hsq
      exact lt_irrefl ⊤ hsq
    let hLp : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) := hH_l2.toLp H
    let hHat : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 2))) := 𝓕 hLp
    let w : EuclideanSpace ℝ (Fin 2) → ℂ := (Lp.aestronglyMeasurable hHat).mk hHat
    have hw_meas : Measurable w := (Lp.aestronglyMeasurable hHat).stronglyMeasurable_mk.measurable
    have hw_ae : (hHat : EuclideanSpace ℝ (Fin 2) → ℂ) =ᵐ[volume] w :=
      (Lp.aestronglyMeasurable hHat).ae_eq_mk
    have hw_l2 : MemLp w 2 volume := (Lp.memLp hHat).ae_eq hw_ae
    -- Step A: pairing with real-valued smooth compactly supported test functions.
    have hpair_smooth : ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContDiff ℝ (↑(⊤ : ℕ∞)) φ → HasCompactSupport φ →
        ∫ ξ, (φ ξ : ℂ) * w ξ = ∫ p in s, (φ (S p) : ℂ) * F p := by
      intro φ hφ_cd hφ_cs
      let φC : EuclideanSpace ℝ (Fin 2) → ℂ := fun ξ ↦ (φ ξ : ℂ)
      have hφC_cd : ContDiff ℝ (↑(⊤ : ℕ∞)) φC := Complex.ofRealCLM.contDiff.comp hφ_cd
      have hφC_cs : HasCompactSupport φC := hφ_cs.comp_left Complex.ofReal_zero
      let φS : SchwartzMap (EuclideanSpace ℝ (Fin 2)) ℂ := hφC_cs.toSchwartzMap hφC_cd
      have hinner : ⟪φS.toLp 2, hHat⟫_ℂ = ⟪(𝓕⁻ φS).toLp 2, hLp⟫_ℂ := by
        have h1 := MeasureTheory.Lp.inner_fourier_eq ((𝓕⁻ φS).toLp 2) hLp
        rw [SchwartzMap.toLp_fourier_eq, FourierTransform.fourier_fourierInv_eq] at h1
        exact h1
      rw [L2.inner_def, L2.inner_def] at hinner
      have hLHS_i : (∫ ξ, ⟪(φS.toLp 2 : EuclideanSpace ℝ (Fin 2) → ℂ) ξ,
            (hHat : EuclideanSpace ℝ (Fin 2) → ℂ) ξ⟫_ℂ) =
          ∫ ξ, (φ ξ : ℂ) * w ξ := by
        refine integral_congr_ae ?_
        filter_upwards [φS.coeFn_toLp 2 volume, hw_ae] with ξ hξ hwξ
        rw [hξ, hwξ, RCLike.inner_apply]
        have : φS ξ = (φ ξ : ℂ) := rfl
        rw [this, mul_comm, Complex.conj_ofReal]
      have hRHS_i : (∫ x, ⟪((𝓕⁻ φS).toLp 2 : EuclideanSpace ℝ (Fin 2) → ℂ) x,
            (hLp : EuclideanSpace ℝ (Fin 2) → ℂ) x⟫_ℂ) =
          ∫ x, starRingEnd ℂ (𝓕⁻ φS x) * H x := by
        refine integral_congr_ae ?_
        filter_upwards [(𝓕⁻ φS).coeFn_toLp 2 volume, hH_l2.coeFn_toLp] with x hx1 hx2
        rw [hx1, hx2, RCLike.inner_apply, mul_comm]
      rw [hLHS_i, hRHS_i] at hinner
      rw [hinner]
      have hprod_int : Integrable (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          starRingEnd ℂ (𝓕⁻ φS q.1) *
            (Complex.exp (((2 * Real.pi * ⟪q.1, S q.2⟫_ℝ : ℝ) : ℂ) * Complex.I) * F q.2))
          (volume.prod (volume.restrict s)) := by
        have hdom : Integrable (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
            ‖𝓕⁻ φS q.1‖ * ‖F q.2‖) (volume.prod (volume.restrict s)) :=
          (𝓕⁻ φS).integrable.norm.mul_prod hF_int.norm
        refine hdom.mono' ?_ (Filter.Eventually.of_forall fun q ↦ by
          rw [norm_mul, RCLike.norm_conj, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
        have h1 : Continuous (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
            starRingEnd ℂ (𝓕⁻ φS q.1)) :=
          Complex.continuous_conj.comp ((𝓕⁻ φS).continuous.comp continuous_fst)
        have h2 : ContinuousOn (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
            Complex.exp (((2 * Real.pi * ⟪q.1, S q.2⟫_ℝ : ℝ) : ℂ) * Complex.I))
            (Set.univ ×ˢ s) :=
          Complex.continuous_exp.comp_continuousOn
            ((Complex.continuous_ofReal.comp_continuousOn
              (continuousOn_const.mul (continuousOn_fst.inner
                (hS_cont.comp (continuous_snd.continuousOn (s := Set.univ ×ˢ s))
                  (fun q (hq : q ∈ Set.univ ×ˢ s) ↦ hq.2))))).mul continuousOn_const)
        have h2m : AEStronglyMeasurable
            (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
              Complex.exp (((2 * Real.pi * ⟪q.1, S q.2⟫_ℝ : ℝ) : ℂ) * Complex.I))
            (volume.prod (volume.restrict s)) := by
          rw [← Measure.restrict_univ (μ := volume), Measure.prod_restrict]
          exact h2.aestronglyMeasurable (MeasurableSet.univ.prod hs_meas)
        have h3m : AEStronglyMeasurable
            (fun q : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ F q.2)
            (volume.prod (volume.restrict s)) :=
          hF_int.aestronglyMeasurable.comp_snd
        exact h1.aestronglyMeasurable.mul (h2m.mul h3m)
      have hH_sub : (∫ x, starRingEnd ℂ (𝓕⁻ φS x) * H x) =
          ∫ x, ∫ p in s, starRingEnd ℂ (𝓕⁻ φS x) *
            (Complex.exp (((2 * Real.pi * ⟪x, S p⟫_ℝ : ℝ) : ℂ) * Complex.I) * F p) := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        change starRingEnd ℂ (𝓕⁻ φS x) * (Γ.extensionOp f₁ x * Γ.extensionOp f₂ x) = _
        rw [hH_eq x, ← integral_const_mul]
      rw [hH_sub, MeasureTheory.integral_integral_swap hprod_int]
      refine setIntegral_congr_fun hs_meas (fun p _ ↦ ?_)
      have hfactor : (∫ x, starRingEnd ℂ (𝓕⁻ φS x) *
          (Complex.exp (((2 * Real.pi * ⟪x, S p⟫_ℝ : ℝ) : ℂ) * Complex.I) * F p)) =
          (∫ x, starRingEnd ℂ (𝓕⁻ φS x) *
            Complex.exp (((2 * Real.pi * ⟪x, S p⟫_ℝ : ℝ) : ℂ) * Complex.I)) * F p := by
        rw [← integral_mul_const]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ by ring)
      rw [hfactor]
      congr 1
      have hconj_int : (∫ x, starRingEnd ℂ (𝓕⁻ φS x) *
          Complex.exp (((2 * Real.pi * ⟪x, S p⟫_ℝ : ℝ) : ℂ) * Complex.I)) =
          starRingEnd ℂ (𝓕 ((𝓕⁻ φS : SchwartzMap _ ℂ) : EuclideanSpace ℝ (Fin 2) → ℂ) (S p)) := by
        rw [Real.fourier_eq, ← integral_conj]
        refine integral_congr_ae (Filter.Eventually.of_forall fun x ↦ ?_)
        change starRingEnd ℂ ((𝓕⁻ φS : SchwartzMap _ ℂ) x) *
            Complex.exp (((2 * Real.pi * ⟪x, S p⟫_ℝ : ℝ) : ℂ) * Complex.I) =
          starRingEnd ℂ ((Real.fourierChar (-⟪x, S p⟫_ℝ) : ℂ) * (𝓕⁻ φS : SchwartzMap _ ℂ) x)
        rw [Real.fourierChar_apply, map_mul, ← Complex.exp_conj]
        have hre : (starRingEnd ℂ) (↑(2 * Real.pi * -⟪x, S p⟫_ℝ) * Complex.I) =
            ↑(2 * Real.pi * ⟪x, S p⟫_ℝ) * Complex.I := by
          rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
          push_cast
          ring
        rw [hre, mul_comm]
      rw [hconj_int, ← SchwartzMap.fourier_coe]
      change (starRingEnd ℂ) ((𝓕 (𝓕⁻ φS)) (S p)) = (φ (S p) : ℂ)
      rw [FourierTransform.fourier_fourierInv_eq]
      have : φS (S p) = (φ (S p) : ℂ) := rfl
      rw [this, Complex.conj_ofReal]
    -- Step B: extend to continuous compactly supported `φ : ℝ² → [0, 1]`.
    have hpair_cont : ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
        Continuous φ → HasCompactSupport φ → (∀ ξ, 0 ≤ φ ξ ∧ φ ξ ≤ 1) →
        ∫ ξ, (φ ξ : ℂ) * w ξ = ∫ p in s, (φ (S p) : ℂ) * F p := by
      intro φ hφ_cont hφ_cs hφ_rng
      obtain ⟨R₁, hR₁⟩ := hφ_cs.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
      let η : ℕ → ContDiffBump (0 : EuclideanSpace ℝ (Fin 2)) := fun n ↦
        ⟨(2 * ((n : ℝ) + 1))⁻¹, ((n : ℝ) + 1)⁻¹,
          inv_pos.mpr (by positivity),
          inv_strictAnti₀ (by positivity) (by linarith)⟩
      let ψ : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ := fun n ↦
        MeasureTheory.convolution ((η n).normed volume) φ
          (ContinuousLinearMap.lsmul ℝ ℝ) volume
      have hψ_eq : ∀ n, ∫ ξ, (ψ n ξ : ℂ) * w ξ = ∫ p in s, (ψ n (S p) : ℂ) * F p := by
        intro n
        have hcd : ContDiff ℝ (↑(⊤ : ℕ∞)) (ψ n) :=
          (η n).hasCompactSupport_normed.contDiff_convolution_left _
            (η n).contDiff_normed hφ_cont.locallyIntegrable
        have hcs : HasCompactSupport (ψ n) :=
          (η n).hasCompactSupport_normed.convolution _ hφ_cs
        exact hpair_smooth (ψ n) hcd hcs
      have hψ_lim : ∀ ξ, Tendsto (fun n ↦ ψ n ξ) atTop (𝓝 (φ ξ)) := fun ξ ↦ by
        refine ContDiffBump.convolution_tendsto_right_of_continuous ?_ hφ_cont ξ
        simpa [η, one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)))
      have hψ_rng : ∀ n ξ, 0 ≤ ψ n ξ ∧ ψ n ξ ≤ 1 := by
        intro n ξ
        have hdef : ψ n ξ = ∫ y, (η n).normed volume y * φ (ξ - y) := rfl
        rw [hdef]
        have hint : Integrable (fun y ↦ (η n).normed volume y * φ (ξ - y)) volume := by
          refine (η n).integrable_normed.mono' ?_ (Filter.Eventually.of_forall fun y ↦ ?_)
          · exact ((η n).continuous_normed.mul
              (hφ_cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
          · rw [norm_mul, Real.norm_of_nonneg ((η n).nonneg_normed _),
              Real.norm_of_nonneg (hφ_rng _).1]
            exact mul_le_of_le_one_right ((η n).nonneg_normed _) (hφ_rng _).2
        constructor
        · exact integral_nonneg (fun y ↦ mul_nonneg ((η n).nonneg_normed _) (hφ_rng _).1)
        · calc ∫ y, (η n).normed volume y * φ (ξ - y)
              ≤ ∫ y, (η n).normed volume y := integral_mono hint (η n).integrable_normed
                (fun y ↦ mul_le_of_le_one_right ((η n).nonneg_normed _) (hφ_rng _).2)
            _ = 1 := (η n).integral_normed
      have hψ_supp : ∀ n ξ, ξ ∉ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (|R₁| + 1) →
          ψ n ξ = 0 := by
        intro n ξ hξ
        have hdef : ψ n ξ = ∫ y, (η n).normed volume y * φ (ξ - y) := rfl
        rw [hdef]
        refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y ↦ ?_)
        change (η n).normed volume y * φ (ξ - y) = 0
        by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
        · have hnot : ξ - y ∉ tsupport φ := by
            intro hmem
            have h1 : ‖ξ - y‖ ≤ R₁ := by
              simpa [Metric.mem_closedBall, dist_zero_right] using hR₁ hmem
            have h2 : ‖y‖ ≤ 1 := by simpa [Metric.mem_closedBall, dist_zero_right] using hy
            have h3 : ‖ξ‖ ≤ |R₁| + 1 := by
              calc ‖ξ‖ = ‖(ξ - y) + y‖ := by abel_nf
                _ ≤ ‖ξ - y‖ + ‖y‖ := norm_add_le _ _
                _ ≤ R₁ + 1 := by linarith
                _ ≤ |R₁| + 1 := by linarith [le_abs_self R₁]
            exact hξ (by simpa [Metric.mem_closedBall, dist_zero_right] using h3)
          rw [image_eq_zero_of_notMem_tsupport hnot, mul_zero]
        · have hout : ‖y‖ > (η n).rOut := by
            have hy1 : 1 < ‖y‖ := by
              simpa [Metric.mem_closedBall, dist_zero_right, not_le] using hy
            have hrle : (η n).rOut ≤ 1 := by
              change ((n : ℝ) + 1)⁻¹ ≤ 1
              exact inv_le_one_of_one_le₀ (by linarith)
            linarith
          have hy0 : (η n).normed volume y = 0 := by
            have hnot : y ∉ Function.support ((η n).normed volume) := by
              rw [ContDiffBump.support_normed_eq, Metric.mem_ball, dist_zero_right, not_lt]
              exact hout.le
            exact Function.notMem_support.mp hnot
          rw [hy0, zero_mul]
      have hK_meas : MeasurableSet (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (|R₁| + 1)) :=
        Metric.isClosed_closedBall.measurableSet
      have hw_K_int : Integrable
          ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (|R₁| + 1)).indicator
            (fun ξ ↦ ‖w ξ‖)) volume := by
        rw [integrable_indicator_iff hK_meas]
        have hfin : volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (|R₁| + 1)) < ⊤ :=
          measure_closedBall_lt_top
        have hinst : IsFiniteMeasure (volume.restrict
            (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (|R₁| + 1))) :=
          ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
        exact ((hw_l2.restrict
          (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (|R₁| + 1))).integrable
          one_le_two).norm
      have htend_LHS : Tendsto (fun n ↦ ∫ ξ, (ψ n ξ : ℂ) * w ξ) atTop
          (𝓝 (∫ ξ, (φ ξ : ℂ) * w ξ)) := by
        refine tendsto_integral_of_dominated_convergence
          ((Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (|R₁| + 1)).indicator
            (fun ξ ↦ ‖w ξ‖)) ?_ hw_K_int ?_ ?_
        · intro n
          have hcd : ContDiff ℝ (⊤ : ℕ∞) (ψ n) :=
            (η n).hasCompactSupport_normed.contDiff_convolution_left _
              (η n).contDiff_normed hφ_cont.locallyIntegrable
          exact (Complex.continuous_ofReal.comp hcd.continuous).aestronglyMeasurable.mul
            hw_l2.aestronglyMeasurable
        · intro n
          refine Filter.Eventually.of_forall fun ξ ↦ ?_
          by_cases hξ : ξ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) (|R₁| + 1)
          · rw [Set.indicator_of_mem hξ, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (hψ_rng n ξ).1]
            exact mul_le_of_le_one_left (norm_nonneg _) (hψ_rng n ξ).2
          · rw [Set.indicator_of_notMem hξ, hψ_supp n ξ hξ, Complex.ofReal_zero, zero_mul,
              norm_zero]
        · refine Filter.Eventually.of_forall fun ξ ↦ ?_
          exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (hψ_lim ξ)).mul
            tendsto_const_nhds
      have htend_RHS : Tendsto (fun n ↦ ∫ p in s, (ψ n (S p) : ℂ) * F p) atTop
          (𝓝 (∫ p in s, (φ (S p) : ℂ) * F p)) := by
        refine tendsto_integral_of_dominated_convergence (fun p ↦ ‖F p‖) ?_ hF_int.norm ?_ ?_
        · intro n
          have hcd : ContDiff ℝ (⊤ : ℕ∞) (ψ n) :=
            (η n).hasCompactSupport_normed.contDiff_convolution_left _
              (η n).contDiff_normed hφ_cont.locallyIntegrable
          have hcomp : ContinuousOn (fun p ↦ (ψ n (S p) : ℂ)) s :=
            (Complex.continuous_ofReal.comp hcd.continuous).comp_continuousOn hS_cont
          exact (hcomp.aestronglyMeasurable hs_meas).mul hF_int.aestronglyMeasurable
        · intro n
          refine Filter.Eventually.of_forall fun p ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hψ_rng n (S p)).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (hψ_rng n (S p)).2
        · refine Filter.Eventually.of_forall fun p ↦ ?_
          exact (Complex.continuous_ofReal.continuousAt.tendsto.comp (hψ_lim (S p))).mul
            tendsto_const_nhds
      have htend_LHS' : Tendsto (fun n ↦ ∫ p in s, (ψ n (S p) : ℂ) * F p) atTop
          (𝓝 (∫ ξ, (φ ξ : ℂ) * w ξ)) := by
        simpa [hψ_eq] using htend_LHS
      exact tendsto_nhds_unique htend_LHS' htend_RHS
    -- Step C: fix an open ball `B` containing `S '' s`, extend to all open `U ⊆ B`.
    have hcar_comp : IsCompact Γ.carrier := by
      rw [ConvexPlanarCurve.carrier_def]
      exact isCompact_Icc.image_of_continuousOn (Γ.continuousOn_pos.mono Γ.Icc_subset_paramDomain)
    obtain ⟨R₀, hR₀_sub⟩ := hcar_comp.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 2))
    let B : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 (2 * |R₀| + 1)
    have hB_open : IsOpen B := Metric.isOpen_ball
    have hS_sub_B : S '' s ⊆ B := by
      rintro _ ⟨p, hp, rfl⟩
      have hp0_mem : Γ.pos (p 0) ∈ Γ.carrier := by
        rw [ConvexPlanarCurve.carrier_def]
        exact ⟨p 0, hI₁_sub hp.1, rfl⟩
      have hp1_mem : Γ.pos (p 1) ∈ Γ.carrier := by
        rw [ConvexPlanarCurve.carrier_def]
        exact ⟨p 1, hI₂_sub hp.2, rfl⟩
      have h0 : ‖Γ.pos (p 0)‖ ≤ R₀ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR₀_sub hp0_mem
      have h1 : ‖Γ.pos (p 1)‖ ≤ R₀ := by
        simpa [Metric.mem_closedBall, dist_zero_right] using hR₀_sub hp1_mem
      simp only [B, Metric.mem_ball, dist_zero_right, S]
      calc ‖Γ.pos (p 0) + Γ.pos (p 1)‖ ≤ ‖Γ.pos (p 0)‖ + ‖Γ.pos (p 1)‖ := norm_add_le _ _
        _ ≤ R₀ + R₀ := by linarith
        _ < 2 * |R₀| + 1 := by linarith [le_abs_self R₀]
    have hw_B_int : IntegrableOn w B volume := by
      have hfin : volume B < ⊤ := measure_ball_lt_top
      have hinst : IsFiniteMeasure (volume.restrict B) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
      exact (hw_l2.restrict B).integrable one_le_two
    have hpair_open : ∀ U : Set (EuclideanSpace ℝ (Fin 2)), IsOpen U → U ⊆ B →
        ∫ ξ in U, w ξ = ∫ p in s ∩ S ⁻¹' U, F p := by
      intro U hU_open hU_sub
      have hUc_ne : Uᶜ.Nonempty := by
        refine ⟨planeVec (2 * |R₀| + 2) 0, fun hmem ↦ ?_⟩
        have hBmem := hU_sub hmem
        simp only [B, Metric.mem_ball, dist_zero_right, norm_planeVec] at hBmem
        have hnorm : Real.sqrt ((2 * |R₀| + 2) ^ 2 + 0 ^ 2) = 2 * |R₀| + 2 := by
          rw [sq, ← sq, show (0 : ℝ) ^ 2 = 0 by norm_num, add_zero, Real.sqrt_sq (by positivity)]
        linarith
      let φk : ℕ → EuclideanSpace ℝ (Fin 2) → ℝ :=
        fun k ξ ↦ min 1 ((k : ℝ) * Metric.infDist ξ Uᶜ)
      have hφk_cont : ∀ k, Continuous (φk k) := fun k ↦
        continuous_const.min (continuous_const.mul (Metric.continuous_infDist_pt Uᶜ))
      have hφk_rng : ∀ k ξ, 0 ≤ φk k ξ ∧ φk k ξ ≤ 1 := fun k ξ ↦
        ⟨le_min zero_le_one (mul_nonneg (Nat.cast_nonneg k) Metric.infDist_nonneg),
          min_le_left _ _⟩
      have hφk_zero : ∀ k ξ, ξ ∉ U → φk k ξ = 0 := fun k ξ hξ ↦ by
        simp [φk, Metric.infDist_zero_of_mem (show ξ ∈ Uᶜ from hξ)]
      have hφk_cs : ∀ k, HasCompactSupport (φk k) := fun k ↦ by
        refine HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) (2 * |R₀| + 1)) ?_
        intro ξ hξ
        have hUmem : ξ ∈ U := by
          by_contra hnot; exact hξ (hφk_zero k ξ hnot)
        exact Metric.ball_subset_closedBall (hU_sub hUmem)
      have hφk_lim : ∀ ξ, Tendsto (fun k ↦ φk k ξ) atTop (𝓝 (U.indicator (fun _ ↦ (1 : ℝ)) ξ)) := by
        intro ξ
        by_cases hξ : ξ ∈ U
        · rw [Set.indicator_of_mem hξ]
          have hdpos : 0 < Metric.infDist ξ Uᶜ :=
            (hU_open.isClosed_compl.notMem_iff_infDist_pos hUc_ne).mp (by simpa using hξ)
          obtain ⟨N, hN⟩ := exists_nat_gt (Metric.infDist ξ Uᶜ)⁻¹
          refine tendsto_atTop_of_eventually_const (i₀ := N) (fun k hk ↦ ?_)
          have hge1 : 1 ≤ (k : ℝ) * Metric.infDist ξ Uᶜ := by
            have hk' : (Metric.infDist ξ Uᶜ)⁻¹ < (k : ℝ) := hN.trans_le (Nat.cast_le.mpr hk)
            calc (1 : ℝ) = (Metric.infDist ξ Uᶜ)⁻¹ * Metric.infDist ξ Uᶜ :=
                  (inv_mul_cancel₀ hdpos.ne').symm
              _ ≤ (k : ℝ) * Metric.infDist ξ Uᶜ :=
                  mul_le_mul_of_nonneg_right hk'.le hdpos.le
          exact min_eq_left hge1
        · rw [Set.indicator_of_notMem hξ]
          exact tendsto_const_nhds.congr (fun k ↦ (hφk_zero k ξ hξ).symm)
      have hLHS_lim : Tendsto (fun k ↦ ∫ ξ, (φk k ξ : ℂ) * w ξ) atTop (𝓝 (∫ ξ in U, w ξ)) := by
        rw [← integral_indicator hU_open.measurableSet]
        refine tendsto_integral_of_dominated_convergence (B.indicator (fun ξ ↦ ‖w ξ‖)) ?_
          ((integrable_indicator_iff hB_open.measurableSet).mpr hw_B_int.norm) ?_ ?_
        · intro k
          exact (Complex.continuous_ofReal.comp (hφk_cont k)).aestronglyMeasurable.mul
            hw_l2.aestronglyMeasurable
        · intro k
          refine Filter.Eventually.of_forall fun ξ ↦ ?_
          by_cases hξ : ξ ∈ B
          · rw [Set.indicator_of_mem hξ, norm_mul, Complex.norm_real,
              Real.norm_of_nonneg (hφk_rng k ξ).1]
            exact mul_le_of_le_one_left (norm_nonneg _) (hφk_rng k ξ).2
          · have hnotU : ξ ∉ U := fun h ↦ hξ (hU_sub h)
            rw [Set.indicator_of_notMem hξ, hφk_zero k ξ hnotU, Complex.ofReal_zero, zero_mul,
              norm_zero]
        · refine Filter.Eventually.of_forall fun ξ ↦ ?_
          have hlim := (Complex.continuous_ofReal.continuousAt.tendsto.comp (hφk_lim ξ)).mul
            (tendsto_const_nhds (x := w ξ))
          have hEq : ((U.indicator (fun _ ↦ (1 : ℝ)) ξ : ℝ) : ℂ) * w ξ = U.indicator w ξ := by
            by_cases hξ : ξ ∈ U <;> simp [hξ]
          rwa [hEq] at hlim
      have hRHS_lim : Tendsto (fun k ↦ ∫ p in s, (φk k (S p) : ℂ) * F p) atTop
          (𝓝 (∫ p in s ∩ S ⁻¹' U, F p)) := by
        have hpreU_meas : MeasurableSet (s ∩ S ⁻¹' U) := by
          have h1 : s ∩ S ⁻¹' U = Subtype.val '' ((s.domRestrict S) ⁻¹' U) := by
            ext p
            simp only [mem_inter_iff, mem_preimage, mem_image, Subtype.exists]
            exact ⟨fun ⟨hps, hpU⟩ ↦ ⟨p, hps, hpU, rfl⟩,
              fun ⟨_, hqs, hqU, rfl⟩ ↦ ⟨hqs, hqU⟩⟩
          rw [h1]
          exact (MeasurableEmbedding.subtype_coe hs_meas).measurableSet_image.mpr
            (hU_open.preimage hS_cont.domRestrict).measurableSet
        have hind_eq : ∫ p in s ∩ S ⁻¹' U, F p =
            ∫ p in s, (s ∩ S ⁻¹' U).indicator F p := by
          rw [integral_indicator hpreU_meas, Measure.restrict_restrict hpreU_meas,
            Set.inter_eq_left.mpr Set.inter_subset_left]
        rw [hind_eq]
        refine tendsto_integral_of_dominated_convergence (fun p ↦ ‖F p‖) ?_ hF_int.norm ?_ ?_
        · intro k
          exact (((Complex.continuous_ofReal.comp (hφk_cont k)).comp_continuousOn
            hS_cont).aestronglyMeasurable hs_meas).mul hF_int.aestronglyMeasurable
        · intro k
          refine Filter.Eventually.of_forall fun p ↦ ?_
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hφk_rng k (S p)).1]
          exact mul_le_of_le_one_left (norm_nonneg _) (hφk_rng k (S p)).2
        · filter_upwards [ae_restrict_mem hs_meas] with p hp
          have hlim := (Complex.continuous_ofReal.continuousAt.tendsto.comp (hφk_lim (S p))).mul
            (tendsto_const_nhds (x := F p))
          have hEq : ((U.indicator (fun _ ↦ (1 : ℝ)) (S p) : ℝ) : ℂ) * F p =
              (s ∩ S ⁻¹' U).indicator F p := by
            by_cases hSp : S p ∈ U <;> simp [hp, hSp]
          rwa [hEq] at hlim
      have hLHS_lim' : Tendsto (fun k ↦ ∫ p in s, (φk k (S p) : ℂ) * F p) atTop
          (𝓝 (∫ ξ in U, w ξ)) := by
        simpa [fun k ↦ hpair_cont (φk k) (hφk_cont k) (hφk_cs k) (hφk_rng k)] using hLHS_lim
      exact tendsto_nhds_unique hLHS_lim' hRHS_lim
    -- Step D: Dynkin π-λ theorem extends the set-integral identity to all Borel sets `A`.
    have hpair_meas : ∀ A : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet A →
        ∫ ξ in A ∩ B, w ξ = ∫ p in s ∩ S ⁻¹' (A ∩ B), F p := by
      have hpre_meas : ∀ A : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet A →
          MeasurableSet (s ∩ S ⁻¹' A) := fun A hA ↦ by
        have hS_aem : Measurable (s.domRestrict S) := hS_cont.domRestrict.measurable
        have h1 : MeasurableSet ((s.domRestrict S) ⁻¹' A) := hS_aem hA
        have h2 : s ∩ S ⁻¹' A = Subtype.val '' ((s.domRestrict S) ⁻¹' A) := by
          ext p
          simp only [mem_inter_iff, mem_preimage, mem_image, Subtype.exists]
          exact ⟨fun ⟨hps, hpA⟩ ↦ ⟨p, hps, hpA, rfl⟩,
            fun ⟨_, hqs, hqA, rfl⟩ ↦ ⟨hqs, hqA⟩⟩
        rw [h2]
        exact (MeasurableEmbedding.subtype_coe hs_meas).measurableSet_image.mpr h1
      intro A hA
      refine MeasurableSpace.induction_on_inter
        (C := fun A _ ↦ ∫ ξ in A ∩ B, w ξ = ∫ p in s ∩ S ⁻¹' (A ∩ B), F p)
        BorelSpace.measurable_eq isPiSystem_isOpen ?_ ?_ ?_ ?_ A hA
      · simp
      · intro U hU
        exact hpair_open (U ∩ B) (hU.inter hB_open) Set.inter_subset_right
      · intro A hA ih
        have hB_eq : ∫ ξ in B, w ξ = ∫ p in s ∩ S ⁻¹' B, F p :=
          hpair_open B hB_open Subset.rfl
        have hdisj1 : Disjoint (A ∩ B) (Aᶜ ∩ B) :=
          Set.disjoint_left.mpr (fun _ h1 h2 ↦ h2.1 h1.1)
        have hunion1 : (A ∩ B) ∪ (Aᶜ ∩ B) = B := by ext x; by_cases hx : x ∈ A <;> simp [hx]
        have hdisj2 : Disjoint (s ∩ S ⁻¹' (A ∩ B)) (s ∩ S ⁻¹' (Aᶜ ∩ B)) :=
          Set.disjoint_left.mpr (fun _ h1 h2 ↦ h2.2.1 h1.2.1)
        have hunion2 : (s ∩ S ⁻¹' (A ∩ B)) ∪ (s ∩ S ⁻¹' (Aᶜ ∩ B)) = s ∩ S ⁻¹' B := by
          ext p; by_cases hp : S p ∈ A <;> simp [hp]
        have hadd1 : ∫ ξ in B, w ξ = (∫ ξ in A ∩ B, w ξ) + (∫ ξ in Aᶜ ∩ B, w ξ) := by
          have h := setIntegral_union hdisj1 (hA.compl.inter hB_open.measurableSet)
            (hw_B_int.mono_set Set.inter_subset_right) (hw_B_int.mono_set Set.inter_subset_right)
          rwa [hunion1] at h
        have hadd2 : ∫ p in s ∩ S ⁻¹' B, F p =
            (∫ p in s ∩ S ⁻¹' (A ∩ B), F p) + (∫ p in s ∩ S ⁻¹' (Aᶜ ∩ B), F p) := by
          have h := setIntegral_union hdisj2 (hpre_meas _ (hA.compl.inter hB_open.measurableSet))
            (hF_int.mono_set Set.inter_subset_left) (hF_int.mono_set Set.inter_subset_left)
          rwa [hunion2] at h
        rw [hadd1, hadd2, ih] at hB_eq
        exact add_left_cancel hB_eq
      · intro f hdisj hf ih
        have hdisj1 : Pairwise fun i j ↦ Disjoint (f i ∩ B) (f j ∩ B) := fun i j hij ↦
          (hdisj hij).mono Set.inter_subset_left Set.inter_subset_left
        have hdisj2 : Pairwise fun i j ↦
            Disjoint (s ∩ S ⁻¹' (f i ∩ B)) (s ∩ S ⁻¹' (f j ∩ B)) := fun i j hij ↦
          Set.disjoint_left.mpr (fun p h1 h2 ↦ Set.disjoint_left.mp (hdisj hij) h1.2.1 h2.2.1)
        have hU1 : (⋃ n, f n) ∩ B = ⋃ n, (f n ∩ B) := Set.iUnion_inter _ _
        have hU2 : s ∩ S ⁻¹' (⋃ n, (f n ∩ B)) = ⋃ n, (s ∩ S ⁻¹' (f n ∩ B)) := by
          ext p; simp
        rw [hU1, hU2,
          MeasureTheory.integral_iUnion (fun n ↦ (hf n).inter hB_open.measurableSet) hdisj1
            (hw_B_int.mono_set (Set.iUnion_subset fun _ ↦ Set.inter_subset_right)),
          MeasureTheory.integral_iUnion
            (fun n ↦ hpre_meas _ ((hf n).inter hB_open.measurableSet)) hdisj2
            (hF_int.mono_set (Set.iUnion_subset fun _ ↦ Set.inter_subset_left))]
        exact tsum_congr ih
    have hpair_sub : ∀ E : Set (EuclideanSpace ℝ (Fin 2)), MeasurableSet E → E ⊆ s →
        ∫ ξ in S '' E, w ξ = ∫ p in E, F p := by
      intro E hE hEs
      have hSE_meas : MeasurableSet (S '' E) :=
        hE.image_of_continuousOn_injOn (hS_cont.mono hEs) (hS_inj_s.mono hEs)
      have hSE_sub : S '' E ⊆ B := (Set.image_mono hEs).trans hS_sub_B
      have h := hpair_meas (S '' E) hSE_meas
      rw [Set.inter_eq_left.mpr hSE_sub] at h
      have hpre_eq : s ∩ S ⁻¹' (S '' E) = E := by
        ext p
        simp only [mem_inter_iff, mem_preimage, mem_image]
        constructor
        · rintro ⟨hps, q, hqE, hqp⟩
          rwa [← hS_inj_s (hEs hqE) hps hqp]
        · intro hpE; exact ⟨hEs hpE, p, hpE, rfl⟩
      rwa [hpre_eq] at h
    -- Step E: `F = 0` a.e. on `sZero` and `(J p : ℂ) * w (S p) = F p` a.e. on `sPos`.
    have hvol_sZero : volume (S '' sZero) = 0 := by
      have h := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hsZero_meas
        (fun p hp ↦ (hS_deriv.1 p hp.1).mono hsZero_sub) (hS_inj_s.mono hsZero_sub) (fun _ ↦ 1)
      simp only [lintegral_const, one_mul, Measure.restrict_apply_univ] at h
      have hzero : ∫⁻ p in sZero, ENNReal.ofReal |(S' p).det| * (1 : ℝ≥0∞) = 0 := by
        simp_rw [mul_one]
        refine (lintegral_eq_zero_iff' ?_).mpr ?_
        · have : (fun p ↦ ENNReal.ofReal |(S' p).det|) = fun p ↦ ENNReal.ofReal (J p) := by
            ext p; rw [hS_deriv.2 p]
          rw [this]; exact (hJ_cont.mono hsZero_sub).aemeasurable hsZero_meas |>.ennreal_ofReal
        · filter_upwards [ae_restrict_mem hsZero_meas] with p hp
          rw [hS_deriv.2 p]
          change ENNReal.ofReal (J p) = 0
          rw [hp.2, ENNReal.ofReal_zero]
      exact h.trans hzero
    have hF_zero_sZero : F =ᵐ[volume.restrict sZero] 0 := by
      refine (hF_int.mono_set hsZero_sub).ae_eq_zero_of_forall_setIntegral_eq_zero fun E hE _ ↦ ?_
      rw [Measure.restrict_restrict hE]
      have hEs : E ∩ sZero ⊆ s := Set.inter_subset_right.trans hsZero_sub
      have hvolE : volume (S '' (E ∩ sZero)) = 0 :=
        measure_mono_null (Set.image_mono Set.inter_subset_right) hvol_sZero
      rw [← hpair_sub (E ∩ sZero) (hE.inter hsZero_meas) hEs, Measure.restrict_eq_zero.mpr hvolE,
        integral_zero_measure]
    have hJw_int : IntegrableOn (fun p ↦ ((J p : ℝ) : ℂ) * w (S p)) sPos volume := by
      have hJw_meas : AEStronglyMeasurable (fun p ↦ ((J p : ℝ) : ℂ) * w (S p))
          (volume.restrict sPos) :=
        ((Complex.continuous_ofReal.comp_continuousOn
          (hJ_cont.mono hsPos_sub)).aestronglyMeasurable hsPos_meas).mul
          (hw_meas.comp_aemeasurable
            ((hS_cont.mono hsPos_sub).aemeasurable hsPos_meas)).aestronglyMeasurable
      refine ⟨hJw_meas, ?_⟩
      rw [HasFiniteIntegral]
      have hconv := MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hsPos_meas
        (fun p hp ↦ (hS_deriv.1 p hp.1).mono hsPos_sub) (hS_inj_s.mono hsPos_sub)
        (fun ξ ↦ ‖w ξ‖ₑ)
      have heq : (∫⁻ p in sPos, ‖((J p : ℝ) : ℂ) * w (S p)‖ₑ) =
          ∫⁻ p in sPos, ENNReal.ofReal |(S' p).det| * ‖w (S p)‖ₑ := by
        refine lintegral_congr fun p ↦ ?_
        rw [eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (abs_nonneg _),
          hS_deriv.2 p]
      rw [heq, ← hconv]
      calc ∫⁻ ξ in S '' sPos, ‖w ξ‖ₑ
          ≤ ∫⁻ ξ in B, ‖w ξ‖ₑ := lintegral_mono_set ((Set.image_mono hsPos_sub).trans hS_sub_B)
        _ < ⊤ := hw_B_int.hasFiniteIntegral
    have hJw_eq_F : (fun p ↦ ((J p : ℝ) : ℂ) * w (S p)) =ᵐ[volume.restrict sPos] F := by
      have hdiff_zero :
          (fun p ↦ ((J p : ℝ) : ℂ) * w (S p) - F p) =ᵐ[volume.restrict sPos] 0 := by
        refine (hJw_int.sub (hF_int.mono_set hsPos_sub)).ae_eq_zero_of_forall_setIntegral_eq_zero
          fun E hE _ ↦ ?_
        rw [Measure.restrict_restrict hE]
        have hE'_meas : MeasurableSet (E ∩ sPos) := hE.inter hsPos_meas
        have hE'_sub : E ∩ sPos ⊆ sPos := Set.inter_subset_right
        have hE'_s : E ∩ sPos ⊆ s := hE'_sub.trans hsPos_sub
        change ∫ p in E ∩ sPos, (((J p : ℝ) : ℂ) * w (S p) - F p) = 0
        rw [integral_sub (hJw_int.mono_set hE'_sub) (hF_int.mono_set hE'_s),
          ← hpair_sub (E ∩ sPos) hE'_meas hE'_s,
          MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume hE'_meas
            (fun p hp ↦ (hS_deriv.1 p (hE'_s hp)).mono hE'_s) (hS_inj_s.mono hE'_s) w]
        have hEq : (∫ p in E ∩ sPos, |(S' p).det| • w (S p)) =
            ∫ p in E ∩ sPos, ((J p : ℝ) : ℂ) * w (S p) := by
          refine setIntegral_congr_fun hE'_meas fun p _ ↦ ?_
          rw [hS_deriv.2 p, Complex.real_smul]
        rw [hEq, sub_self]
      filter_upwards [hdiff_zero] with p hp
      exact sub_eq_zero.mp hp
    have hRHS_lt_top : (∫⁻ p in s, ENNReal.ofReal (‖F p‖ ^ 2) / ENNReal.ofReal (J p)) < ⊤ := by
      have hsplit : s = sPos ∪ sZero := by ext p; simp [sPos, sZero]; tauto
      have hdisj : Disjoint sPos sZero := Set.disjoint_left.mpr (fun _ h1 h2 ↦ h1.2 h2.2)
      rw [hsplit, lintegral_union hsZero_meas hdisj]
      have hsZero_zero : ∫⁻ p in sZero, ENNReal.ofReal (‖F p‖ ^ 2) / ENNReal.ofReal (J p) = 0 := by
        have hm1 :=
          ((hF_int.mono_set hsZero_sub).aestronglyMeasurable.norm.pow 2).aemeasurable
        have hm := hm1.ennreal_ofReal.div
          ((hJ_cont.mono hsZero_sub).aemeasurable hsZero_meas).ennreal_ofReal
        refine (lintegral_eq_zero_iff' hm).mpr ?_
        filter_upwards [hF_zero_sZero] with p hp
        change ENNReal.ofReal (‖F p‖ ^ 2) / ENNReal.ofReal (J p) = 0
        rw [hp, Pi.zero_apply, norm_zero, zero_pow two_ne_zero, ENNReal.ofReal_zero,
          ENNReal.zero_div]
      rw [hsZero_zero, add_zero]
      have hsPos_eq : ∫⁻ p in sPos, ENNReal.ofReal (‖F p‖ ^ 2) / ENNReal.ofReal (J p) =
          ∫⁻ p in sPos, ENNReal.ofReal |(S' p).det| * ENNReal.ofReal (‖w (S p)‖ ^ 2) := by
        refine lintegral_congr_ae ?_
        filter_upwards [hJw_eq_F, ae_restrict_mem hsPos_meas] with p hp hpsPos
        have hJpos : 0 < J p := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hpsPos.2)
        rw [← hp, hS_deriv.2 p, norm_mul, Complex.norm_real, Real.norm_of_nonneg hJpos.le,
          mul_pow, ← ENNReal.ofReal_div_of_pos hJpos]
        have halg : J p ^ 2 * ‖w (S p)‖ ^ 2 / J p = J p * ‖w (S p)‖ ^ 2 := by
          field_simp [hJpos.ne']
        rw [halg, ENNReal.ofReal_mul hJpos.le]
      rw [hsPos_eq,
        ← MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hsPos_meas
          (fun p hp ↦ (hS_deriv.1 p hp.1).mono hsPos_sub) (hS_inj_s.mono hsPos_sub)
          (fun ξ ↦ ENNReal.ofReal (‖w ξ‖ ^ 2))]
      calc ∫⁻ ξ in S '' sPos, ENNReal.ofReal (‖w ξ‖ ^ 2)
          ≤ ∫⁻ ξ in B, ENNReal.ofReal (‖w ξ‖ ^ 2) :=
            lintegral_mono_set ((Set.image_mono hsPos_sub).trans hS_sub_B)
        _ ≤ ∫⁻ ξ, ENNReal.ofReal (‖w ξ‖ ^ 2) := setLIntegral_le_lintegral B _
        _ = (eLpNorm w 2 volume) ^ (2 : ℝ) :=
            lintegral_ofReal_norm_sq_eq_eLpNorm_sq hw_l2.aestronglyMeasurable
        _ < ⊤ := ENNReal.rpow_lt_top_of_nonneg (by norm_num) hw_l2.eLpNorm_ne_top
    exact lt_irrefl ⊤ (hRHS_fin ▸ hRHS_lt_top)

end Papers.arxiv_2609_20643
