module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nawaf Bou-Rabee, Sonja Cox, Roy Schieven,
   "On couplings for kinetic Langevin diffusions", arXiv:2605.31088v1,
   https://arxiv.org/abs/2605.31088v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.Probability.Distributions.Gaussian.Basic
public import Papers.arxiv_2605_31088.Preliminaries

import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
import PaperLib.Probability.GaussianTail.TaylorBounds
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Measure.ChangeOfVariables
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.IntegrationByParts
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Diffeomorphism Total Variation Bounds and Appendix A Exponential Inequalities

Smoothness helpers on phase and noise spaces, Pinsker/Stein total variation upper bounds for
$C^1$ diffeomorphisms pushing forward standard Gaussian laws, and Appendix A exponential
inequalities for `arXiv:2605.31088` (*On couplings for kinetic Langevin diffusions* by
Nawaf Bou-Rabee, Sonja Cox, and Roy Schieven).

## Main declarations

* `contDiff_posPart`, `contDiff_velPart`, `contDiff_mkPhase`, `ContDiff.mkPhase`,
  `contDiff_noiseStep`: $C^m$ regularity of phase-space and noise-trajectory projections.
* `dTV_stdGaussian_map_diffeo_le`, `dTV_stdGaussian_map_unitLowerTriangular_le`: Pinsker/Stein
  total variation bounds for $C^1$ diffeomorphisms of standard Gaussians.
* `auxiliary_exp_bound_1`..`auxiliary_exp_bound_6`: Appendix A exponential inequalities.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter TauCeti TauCeti.Probability
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder

namespace Papers.arxiv_2605_31088

/-! ### 1. Smoothness of Phase and Noise Space Projections -/

section SmoothProjections

private abbrev posPartSmoothCLM (d : ℕ) : PhaseSpace d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap ⟨⟨posPart, posPart_add⟩, posPart_smul⟩

private abbrev velPartSmoothCLM (d : ℕ) : PhaseSpace d →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearMap.toContinuousLinearMap ⟨⟨velPart, velPart_add⟩, velPart_smul⟩

private abbrev mkPhaseSmoothCLM (d : ℕ) :
    EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) →L[ℝ] PhaseSpace d :=
  LinearMap.toContinuousLinearMap
    ⟨⟨fun p ↦ mkPhase p.1 p.2, fun p q ↦ (mkPhase_add p.1 p.2 q.1 q.2).symm⟩,
      fun c p ↦ (mkPhase_smul c p.1 p.2).symm⟩

theorem contDiff_posPart {d : ℕ} {m : WithTop ℕ∞} :
    ContDiff ℝ m (@posPart d) := (posPartSmoothCLM d).contDiff

theorem contDiff_velPart {d : ℕ} {m : WithTop ℕ∞} :
    ContDiff ℝ m (@velPart d) := (velPartSmoothCLM d).contDiff

theorem contDiff_mkPhase {d : ℕ} {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦ mkPhase p.1 p.2) :=
  (mkPhaseSmoothCLM d).contDiff

theorem ContDiff.mkPhase {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℕ}
    {m : WithTop ℕ∞} {f g : E → EuclideanSpace ℝ (Fin d)}
    (hf : ContDiff ℝ m f) (hg : ContDiff ℝ m g) :
    ContDiff ℝ m (fun a ↦ mkPhase (f a) (g a)) := contDiff_mkPhase.comp (hf.prodMk hg)

theorem contDiff_noiseStep {d n : ℕ} (k : Fin n) {m : WithTop ℕ∞} :
    ContDiff ℝ m (fun ξ : NoiseSpace d n ↦ noiseStep ξ k) := (noiseStepCLM d n k).contDiff

end SmoothProjections

/-! ### 2. Pinsker and Stein Total Variation Bounds for Diffeomorphisms of Standard Gaussians -/

section DiffeoTVBounds

private lemma ae_comp_of_diffeo {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {Ψ : E → E} (hΨ_diff : ContDiff ℝ 1 Ψ) (hΨ_bij : Function.Bijective Ψ)
    (hΨ_det : ∀ x, (fderiv ℝ Ψ x).det ≠ 0) {P : E → Prop} (hP : ∀ᵐ y ∂volume, P y) :
    ∀ᵐ x ∂volume, P (Ψ x) := by
  rw [ae_iff] at hP ⊢
  obtain ⟨N, hNP, hNm, hN0⟩ := exists_measurable_superset_of_null hP
  have hpre_m : MeasurableSet (Ψ ⁻¹' N) := hΨ_diff.continuous.measurable hNm
  have himg : Ψ '' (Ψ ⁻¹' N) = N := Set.image_preimage_eq N hΨ_bij.surjective
  have hcov : ∫⁻ x in Ψ ⁻¹' N, ENNReal.ofReal |(fderiv ℝ Ψ x).det| ∂volume =
      ∫⁻ _y in N, (1 : ℝ≥0∞) ∂volume := by
    have h1 := (lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hpre_m
      (fun x _ ↦ (hΨ_diff.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
      hΨ_bij.injective.injOn 1).symm
    simpa [himg] using h1
  have hlint0 : ∫⁻ x in Ψ ⁻¹' N, ENNReal.ofReal |(fderiv ℝ Ψ x).det| ∂volume = 0 := by
    rw [hcov, setLIntegral_one, hN0]
  have hJ_meas : Measurable (fun x ↦ ENNReal.ofReal |(fderiv ℝ Ψ x).det|) :=
    (ContinuousLinearMap.continuous_det.comp
      (hΨ_diff.continuous_fderiv one_ne_zero)).abs.measurable.ennreal_ofReal
  have hpre0 : volume (Ψ ⁻¹' N) = 0 :=
    measure_eq_zero_iff_ae_notMem.mpr (((setLIntegral_eq_zero_iff hpre_m hJ_meas).1 hlint0).mono
      fun x hx hxs ↦ (ENNReal.ofReal_pos.mpr (abs_pos.mpr (hΨ_det x))).ne' (hx hxs))
  have hsub : {x | ¬ P (Ψ x)} ⊆ Ψ ⁻¹' N := fun x hx ↦ hNP (by simpa using hx)
  exact measure_mono_null hsub hpre0

private lemma integrable_inner_sub_stdGaussian {ι : Type*} [Fintype ι]
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hg_cont : Continuous g)
    (hg_sq : Integrable (fun x ↦ ‖g x‖ ^ 2) (stdGaussian (EuclideanSpace ℝ ι))) :
    Integrable (fun x ↦ ⟪x, g x⟫) (stdGaussian (EuclideanSpace ℝ ι)) := by
  have hnorm_id : Integrable (fun x : EuclideanSpace ℝ ι ↦ ‖x‖ ^ 2)
      (stdGaussian (EuclideanSpace ℝ ι)) := by
    simpa using (IsGaussian.memLp_two_id (E := EuclideanSpace ℝ ι)).integrable_norm_rpow
      (by norm_num) (by norm_num)
  refine ((hnorm_id.add hg_sq).const_mul (1 / 2 : ℝ)).mono'
    (continuous_id.inner hg_cont).aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs]; change |⟪x, g x⟫| ≤ (1 / 2 : ℝ) * (‖x‖ ^ 2 + ‖g x‖ ^ 2)
  linarith [abs_real_inner_le_norm x (g x), two_mul_le_add_sq ‖x‖ ‖g x‖]

private lemma dTV_stdGaussian_map_le_of_klDiv_eq {E : Type*} [MeasurableSpace E]
    (μ₀ ν : Measure E) [IsProbabilityMeasure μ₀] [IsProbabilityMeasure ν]
    {I : ℝ} (hkl_ne_top : InformationTheory.klDiv ν μ₀ ≠ ⊤)
    (hkl : 2 * (InformationTheory.klDiv ν μ₀).toReal = I) :
    dTV μ₀ ν ≤ (1 / 2 : ℝ) * √I := by
  have htv_sq : tvDist ν μ₀ ^ 2 ≤ I := by
    have htr := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofNat_ne_top hkl_ne_top)
      (TauCeti.etvDist_sq_le_two_mul_klDiv (μ := ν) (ν := μ₀))
    rwa [ENNReal.toReal_pow, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ← tvDist, hkl] at htr
  rw [dTV_symm, dTV_def]; linarith [Real.le_sqrt_of_sq_le htv_sq]

private lemma klDiv_stdGaussian_map_diffeo {ι : Type*} [Fintype ι]
    {Ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hΨ_diff : ContDiff ℝ 1 Ψ) (hΨ_bij : Function.Bijective Ψ)
    (hΨ_det : ∀ x, (fderiv ℝ Ψ x).det ≠ 0)
    (hΨ_sq : Integrable (fun x ↦ ‖Ψ x - x‖ ^ 2) (stdGaussian (EuclideanSpace ℝ ι)))
    (hΨ_log : Integrable (fun x ↦ Real.log |(fderiv ℝ Ψ x).det|)
      (stdGaussian (EuclideanSpace ℝ ι))) :
    2 * (InformationTheory.klDiv ((stdGaussian (EuclideanSpace ℝ ι)).map Ψ)
        (stdGaussian (EuclideanSpace ℝ ι))).toReal =
      ∫ x, (‖Ψ x - x‖ ^ 2 + 2 * ⟪x, Ψ x - x⟫ - 2 * Real.log |(fderiv ℝ Ψ x).det|)
        ∂(stdGaussian (EuclideanSpace ℝ ι)) ∧
      InformationTheory.klDiv ((stdGaussian (EuclideanSpace ℝ ι)).map Ψ)
        (stdGaussian (EuclideanSpace ℝ ι)) ≠ ⊤ := by
  classical
  let E := EuclideanSpace ℝ ι
  let μ₀ : Measure E := stdGaussian E
  let ν : Measure E := μ₀.map Ψ
  have hΨ_meas : Measurable Ψ := hΨ_diff.continuous.measurable
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hΨ_meas.aemeasurable).mpr inferInstance
  let J : E → ℝ≥0∞ := fun x ↦ ENNReal.ofReal |(fderiv ℝ Ψ x).det|
  have hJ_meas : Measurable J :=
    (ContinuousLinearMap.continuous_det.comp
      (hΨ_diff.continuous_fderiv one_ne_zero)).abs.measurable.ennreal_ofReal
  have hJ_pos : ∀ x, J x ≠ 0 := fun x ↦ (ENNReal.ofReal_pos.mpr (abs_pos.mpr (hΨ_det x))).ne'
  have himage : ∀ s : Set E, MeasurableSet s → s ⊆ Set.univ → MeasurableSet (Ψ '' s) :=
    fun s hs _ ↦ measurable_image_of_fderivWithin hs
      (fun x _ ↦ (hΨ_diff.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
      hΨ_bij.injective.injOn
  have hcov : ∀ s : Set E, MeasurableSet s → s ⊆ Set.univ → ∀ g : E → ℝ≥0∞,
      (volume : Measure E).withDensity g (Ψ '' s) = ∫⁻ x in s, J x * g (Ψ x) ∂volume :=
    fun s hs _ g ↦ by
      rw [withDensity_apply' _ (Ψ '' s)]
      exact lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hs
        (fun x _ ↦ (hΨ_diff.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
        hΨ_bij.injective.injOn g
  let c : ℝ := (2 * π) ^ (-(Fintype.card ι : ℝ) / 2)
  let φ : E → ℝ := fun x ↦ c * Real.exp (-‖x‖ ^ 2 / 2)
  have hc_pos : 0 < c := by positivity
  have hφ_pos : ∀ x, 0 < φ x := fun x ↦ mul_pos hc_pos (Real.exp_pos _)
  have hμ₀_dens : μ₀ = (volume : Measure E).withDensity (fun x ↦ ENNReal.ofReal (φ x)) :=
    stdGaussian_eq_withDensity
  have hμ₀_vol : μ₀ ≪ volume := hμ₀_dens ▸ withDensity_absolutelyContinuous volume _
  have hvol_μ₀ : (volume : Measure E) ≪ μ₀ :=
    hμ₀_dens ▸ absolutelyContinuous_withDensity_ofReal (by fun_prop) (ae_of_all _ hφ_pos)
  have hν_vol : ν ≪ volume := by
    simpa [ν] using TauCeti.map_restrict_absolutelyContinuous_of_withDensity_image_eq
      (volume : Measure E) hΨ_meas MeasurableSet.univ hJ_meas (fun x _ ↦ hJ_pos x) hcov hμ₀_vol
  have hν_μ₀ : ν ≪ μ₀ := hν_vol.trans hvol_μ₀
  have hrestrict :
      μ₀ = (volume : Measure E).withDensity (fun x ↦ J x * ν.rnDeriv volume (Ψ x)) := by
    simpa [ν] using TauCeti.restrict_eq_withDensity_indicator_rnDeriv_map_restrict
      (volume : Measure E) hΨ_meas MeasurableSet.univ hΨ_bij.injective.injOn himage hcov
      (by simpa [ν] using hν_vol)
  have hrn_ν_vol : ∀ᵐ x ∂volume, ν.rnDeriv volume (Ψ x) =
      ENNReal.ofReal (φ x / |(fderiv ℝ Ψ x).det|) := by
    have h1 := Measure.rnDeriv_withDensity (volume : Measure E)
      (show Measurable (fun x ↦ J x * ν.rnDeriv volume (Ψ x)) from
        hJ_meas.mul ((Measure.measurable_rnDeriv ν volume).comp hΨ_meas))
    have h2 := Measure.rnDeriv_withDensity (volume : Measure E)
      (show Measurable (fun x ↦ ENNReal.ofReal (φ x)) by fun_prop)
    rw [← hrestrict] at h1; rw [← hμ₀_dens] at h2
    filter_upwards [h1, h2] with x hx1 hx2
    rw [ENNReal.ofReal_div_of_pos (abs_pos.mpr (hΨ_det x)), ← hx1.symm.trans hx2,
      mul_comm (J x), mul_div_assoc, ENNReal.div_self (hJ_pos x) ENNReal.ofReal_ne_top, mul_one]
  have hrn_μ₀_vol : ∀ᵐ y ∂volume, μ₀.rnDeriv volume y = ENNReal.ofReal (φ y) := by
    have h := Measure.rnDeriv_withDensity (volume : Measure E)
      (show Measurable (fun x ↦ ENNReal.ofReal (φ x)) by fun_prop)
    rwa [← hμ₀_dens] at h
  have hllr_ae : ∀ᵐ x ∂μ₀, llr ν μ₀ (Ψ x) =
      (1 / 2 : ℝ) * (‖Ψ x‖ ^ 2 - ‖x‖ ^ 2 - 2 * Real.log |(fderiv ℝ Ψ x).det|) := by
    refine hμ₀_vol.ae_le ?_
    filter_upwards [hrn_ν_vol, ae_comp_of_diffeo hΨ_diff hΨ_bij hΨ_det hrn_μ₀_vol,
      ae_comp_of_diffeo hΨ_diff hΨ_bij hΨ_det
        (hvol_μ₀.ae_le (Measure.rnDeriv_eq_div hν_vol hμ₀_vol))] with x h1 h2 h3
    change Real.log ((ν.rnDeriv μ₀ (Ψ x)).toReal) = _
    rw [h3, h1, h2]
    have hJ_pos' : 0 < |(fderiv ℝ Ψ x).det| := abs_pos.mpr (hΨ_det x)
    rw [← ENNReal.ofReal_div_of_pos (hφ_pos (Ψ x)), ENNReal.toReal_ofReal
      (div_nonneg (div_nonneg (hφ_pos x).le hJ_pos'.le) (hφ_pos (Ψ x)).le)]
    have hratio : φ x / |(fderiv ℝ Ψ x).det| / φ (Ψ x) =
        Real.exp ((‖Ψ x‖ ^ 2 - ‖x‖ ^ 2) / 2) / |(fderiv ℝ Ψ x).det| := by
      dsimp only [φ]
      have hexp : Real.exp (-‖x‖ ^ 2 / 2) / Real.exp (-‖Ψ x‖ ^ 2 / 2) =
          Real.exp ((‖Ψ x‖ ^ 2 - ‖x‖ ^ 2) / 2) := by rw [← Real.exp_sub]; ring_nf
      calc
        c * Real.exp (-‖x‖ ^ 2 / 2) / |(fderiv ℝ Ψ x).det| / (c * Real.exp (-‖Ψ x‖ ^ 2 / 2))
            = (c / c) * (Real.exp (-‖x‖ ^ 2 / 2) / Real.exp (-‖Ψ x‖ ^ 2 / 2)) /
                |(fderiv ℝ Ψ x).det| := by ring
        _ = Real.exp ((‖Ψ x‖ ^ 2 - ‖x‖ ^ 2) / 2) / |(fderiv ℝ Ψ x).det| := by
            rw [div_self hc_pos.ne', one_mul, hexp]
    rw [hratio, Real.log_div (Real.exp_pos _).ne' hJ_pos'.ne', Real.log_exp]; ring
  have hcross_int : Integrable (fun x : E ↦ ⟪x, Ψ x - x⟫) μ₀ :=
    integrable_inner_sub_stdGaussian (hΨ_diff.continuous.sub continuous_id) hΨ_sq
  have h_alg : ∀ x : E,
      (1 / 2 : ℝ) * (‖Ψ x‖ ^ 2 - ‖x‖ ^ 2 - 2 * Real.log |(fderiv ℝ Ψ x).det|) =
      (1 / 2 : ℝ) * (‖Ψ x - x‖ ^ 2 + 2 * ⟪x, Ψ x - x⟫ - 2 * Real.log |(fderiv ℝ Ψ x).det|) :=
    fun x ↦ by
      have hsub : ‖Ψ x - x‖ ^ 2 = ‖Ψ x‖ ^ 2 - 2 * ⟪x, Ψ x⟫ + ‖x‖ ^ 2 := by
        rw [norm_sub_sq_real, real_inner_comm]
      rw [inner_sub_right, real_inner_self_eq_norm_sq]; linarith
  have h_rhs_int : Integrable (fun x : E ↦
      (1 / 2 : ℝ) * (‖Ψ x - x‖ ^ 2 + 2 * ⟪x, Ψ x - x⟫ - 2 * Real.log |(fderiv ℝ Ψ x).det|)) μ₀ :=
    ((hΨ_sq.add (hcross_int.const_mul 2)).sub (hΨ_log.const_mul 2)).const_mul (1 / 2)
  have hllr_int : Integrable (llr ν μ₀) ν :=
    (integrable_map_measure (measurable_llr ν μ₀).aestronglyMeasurable
      hΨ_meas.aemeasurable).mpr
      (h_rhs_int.congr (hllr_ae.mono fun x hx ↦ by change _ = llr ν μ₀ (Ψ x); rw [hx, h_alg]))
  refine ⟨?_, InformationTheory.klDiv_ne_top hν_μ₀ hllr_int⟩
  rw [InformationTheory.toReal_klDiv hν_μ₀ hllr_int]
  simp only [probReal_univ, add_sub_cancel_right]
  rw [integral_map hΨ_meas.aemeasurable (measurable_llr ν μ₀).aestronglyMeasurable]
  have hint_eq : ∫ x, llr ν μ₀ (Ψ x) ∂μ₀ =
      (1 / 2 : ℝ) * ∫ x, (‖Ψ x - x‖ ^ 2 + 2 * ⟪x, Ψ x - x⟫ -
        2 * Real.log |(fderiv ℝ Ψ x).det|) ∂μ₀ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (hllr_ae.mono fun x hx ↦ by dsimp only; rw [hx, h_alg])
  rw [hint_eq]; ring

private def coordSliceEquiv {ι : Type*} [DecidableEq ι] (i : ι) :
    ℝ × ((j : {j : ι // j ≠ i}) → ℝ) ≃ᵐ EuclideanSpace ℝ ι :=
  let e_split := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) (fun j ↦ j = i)
  let e_head := MeasurableEquiv.piUnique (fun _ : {j : ι // j = i} ↦ ℝ)
  (e_split.trans (e_head.prodCongr (MeasurableEquiv.refl _))).symm.trans
    (MeasurableEquiv.toLp 2 (ι → ℝ))

private lemma coordSliceEquiv_apply {ι : Type*} [DecidableEq ι] (i : ι)
    (q : ℝ × ((j : {j : ι // j ≠ i}) → ℝ)) (k : ι) :
    coordSliceEquiv i q k = if hk : k = i then q.1 else q.2 ⟨k, hk⟩ := by
  rcases q with ⟨t, z⟩
  change ((MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) (fun j ↦ j = i)).symm
    ((MeasurableEquiv.piUnique (fun _ : {j : ι // j = i} ↦ ℝ)).symm t, z)) k = _
  rw [MeasurableEquiv.piEquivPiSubtypeProd_symm_apply]; dsimp only; split_ifs with hk <;> simp [hk]

private lemma coordSliceEquiv_line {ι : Type*} [DecidableEq ι] (i : ι)
    (z : (j : {j : ι // j ≠ i}) → ℝ) (t : ℝ) :
    coordSliceEquiv i (t, z) =
      coordSliceEquiv i (0, z) + t • EuclideanSpace.single i (1 : ℝ) := by
  ext k; simp only [coordSliceEquiv_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  change (if hk : k = i then t else z ⟨k, hk⟩) =
    (if hk : k = i then (0 : ℝ) else z ⟨k, hk⟩) +
      t * (@Pi.single ι (fun _ ↦ ℝ) _ _ i (1 : ℝ) k)
  split_ifs with hk <;> simp [hk]

private lemma measurePreserving_coordSliceEquiv {ι : Type*} [Fintype ι] [DecidableEq ι] (i : ι) :
    MeasurePreserving (coordSliceEquiv i)
      ((gaussianReal 0 1).prod (Measure.pi fun _ : {j : ι // j ≠ i} ↦ gaussianReal 0 1))
      (stdGaussian (EuclideanSpace ℝ ι)) := by
  let μ_pi : Measure (ι → ℝ) := Measure.pi fun _ : ι ↦ gaussianReal 0 1
  let μ_rest : Measure ((j : {j : ι // ¬ (j = i)}) → ℝ) :=
    Measure.pi fun _ : {j : ι // ¬ (j = i)} ↦ gaussianReal 0 1
  have hmp_split := measurePreserving_piEquivPiSubtypeProd (fun _ : ι ↦ gaussianReal 0 1)
    (fun j ↦ j = i)
  have hpi_sub :
      (@Measure.pi {j : ι // j = i} (fun _ ↦ ℝ) (Subtype.fintype _) _
        (fun _ ↦ gaussianReal 0 1)) =
      Measure.pi (fun _ : {j : ι // j = i} ↦ gaussianReal 0 1) := by
    congr 1; exact Subsingleton.elim _ _
  rw [hpi_sub] at hmp_split
  have hmp_i := ((measurePreserving_piUnique
    (fun _ : {j : ι // j = i} ↦ gaussianReal 0 1)).prod (MeasurePreserving.id μ_rest)).comp
    hmp_split
  have hmp_toE : MeasurePreserving (MeasurableEquiv.toLp 2 (ι → ℝ)) μ_pi
      (stdGaussian (EuclideanSpace ℝ ι)) :=
    ⟨(MeasurableEquiv.toLp 2 (ι → ℝ)).measurable, ProbabilityTheory.map_pi_eq_stdGaussian⟩
  exact hmp_toE.comp hmp_i.symm

private lemma integral_coordSlice_fubini {ι : Type*} [Fintype ι] [DecidableEq ι]
    (i : ι) {F : EuclideanSpace ℝ ι → ℝ}
    (hF : Integrable F (stdGaussian (EuclideanSpace ℝ ι))) :
    ∫ x, F x ∂(stdGaussian (EuclideanSpace ℝ ι)) =
      ∫ z : (j : {j : ι // j ≠ i}) → ℝ,
        (∫ t : ℝ, F (coordSliceEquiv i (t, z)) ∂(gaussianReal 0 1))
        ∂(Measure.pi fun _ : {j : ι // j ≠ i} ↦ gaussianReal 0 1) := by
  have hmp := measurePreserving_coordSliceEquiv i
  have hprod : Integrable (fun q ↦ F (coordSliceEquiv i q))
      ((gaussianReal 0 1).prod (Measure.pi fun _ : {j : ι // j ≠ i} ↦ gaussianReal 0 1)) := by
    rw [hmp.map_eq.symm] at hF
    exact (integrable_map_measure hF.aestronglyMeasurable
      (coordSliceEquiv i).measurable.aemeasurable).mp hF
  exact (hmp.integral_comp' F).symm.trans (integral_prod_symm _ hprod)

private lemma integral_coord_mul_eq_fderiv_stdGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hg : ContDiff ℝ 1 g) (i : ι)
    (hl : Integrable (fun x : EuclideanSpace ℝ ι ↦ x i * g x i)
      (stdGaussian (EuclideanSpace ℝ ι)))
    (hr : Integrable
      (fun x : EuclideanSpace ℝ ι ↦ ⟪EuclideanSpace.single i 1,
        (fderiv ℝ g x) (EuclideanSpace.single i 1)⟫)
      (stdGaussian (EuclideanSpace ℝ ι))) :
    ∫ x : EuclideanSpace ℝ ι, x i * g x i ∂(stdGaussian (EuclideanSpace ℝ ι)) =
      ∫ x : EuclideanSpace ℝ ι, ⟪EuclideanSpace.single i 1,
        (fderiv ℝ g x) (EuclideanSpace.single i 1)⟫
        ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
  let μ_rest : Measure ((j : {j : ι // j ≠ i}) → ℝ) :=
    Measure.pi fun _ : {j : ι // j ≠ i} ↦ gaussianReal 0 1
  have hmp := measurePreserving_coordSliceEquiv i
  have hl_prod : Integrable (fun q : ℝ × ((j : {j : ι // j ≠ i}) → ℝ) ↦
      q.1 * g (coordSliceEquiv i q) i) ((gaussianReal 0 1).prod μ_rest) := by
    have hl' := hl; rw [hmp.map_eq.symm] at hl'
    exact ((integrable_map_measure hl'.aestronglyMeasurable
      (coordSliceEquiv i).measurable.aemeasurable).mp hl').congr
      (ae_of_all _ fun ⟨t, z⟩ ↦ by simp [coordSliceEquiv_apply])
  have hr_prod : Integrable (fun q : ℝ × ((j : {j : ι // j ≠ i}) → ℝ) ↦
      ⟪EuclideanSpace.single i 1,
        (fderiv ℝ g (coordSliceEquiv i q)) (EuclideanSpace.single i 1)⟫)
      ((gaussianReal 0 1).prod μ_rest) := by
    have hr' := hr; rw [hmp.map_eq.symm] at hr'
    exact (integrable_map_measure hr'.aestronglyMeasurable
      (coordSliceEquiv i).measurable.aemeasurable).mp hr'
  rw [integral_coordSlice_fubini i hl, integral_coordSlice_fubini i hr]
  refine integral_congr_ae ?_
  filter_upwards [hl_prod.prod_left_ae, hr_prod.prod_left_ae] with z hzl hzr
  rw [show (fun t : ℝ ↦ coordSliceEquiv i (t, z) i * g (coordSliceEquiv i (t, z)) i) =
      fun t : ℝ ↦ t * g (coordSliceEquiv i (t, z)) i from
    funext fun t ↦ by simp [coordSliceEquiv_apply]]
  let h1d : ℝ → ℝ := fun t ↦ g (coordSliceEquiv i (t, z)) i
  have hderiv : ∀ t : ℝ, HasDerivAt h1d
      ⟪EuclideanSpace.single i 1,
        (fderiv ℝ g (coordSliceEquiv i (t, z))) (EuclideanSpace.single i 1)⟫ t := fun t ↦ by
    have hupd : HasDerivAt (fun s : ℝ ↦ coordSliceEquiv i (s, z))
        (EuclideanSpace.single i (1 : ℝ)) t := by
      rw [funext (coordSliceEquiv_line i z)]
      simpa using ((hasDerivAt_id t).smul_const
        (EuclideanSpace.single i (1 : ℝ))).const_add (coordSliceEquiv i (0, z))
    have hg' := ((hg.differentiable one_ne_zero _).hasFDerivAt).comp_hasDerivAt t hupd
    have hproj : HasDerivAt
        (fun s : ℝ ↦ ⟪EuclideanSpace.single i (1 : ℝ), g (coordSliceEquiv i (s, z))⟫)
        ⟪EuclideanSpace.single i (1 : ℝ),
          (fderiv ℝ g (coordSliceEquiv i (t, z))) (EuclideanSpace.single i (1 : ℝ))⟫ t := by
      simpa using HasDerivAt.inner ℝ
        (hasDerivAt_const t (EuclideanSpace.single i (1 : ℝ))) hg'
    exact (show (fun s : ℝ ↦ ⟪EuclideanSpace.single i (1 : ℝ), g (coordSliceEquiv i (s, z))⟫) =
      h1d by ext s; simp [h1d, EuclideanSpace.inner_single_left]) ▸ hproj
  have hder_eq : deriv h1d = fun t ↦
      ⟪EuclideanSpace.single i 1,
        (fderiv ℝ g (coordSliceEquiv i (t, z))) (EuclideanSpace.single i 1)⟫ :=
    funext fun t ↦ (hderiv t).deriv
  simpa [h1d, hder_eq] using TauCeti.Probability.integral_mul_eq_integral_deriv_gaussianReal h1d
    (fun t ↦ (hderiv t).differentiableAt) hzl (hder_eq ▸ hzr)

private lemma integral_inner_eq_integral_trace_stdGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hg : ContDiff ℝ 1 g)
    (hg_sq : Integrable (fun x ↦ ‖g x‖ ^ 2) (stdGaussian (EuclideanSpace ℝ ι)))
    (hg_diag : ∀ i : ι, Integrable
      (fun x ↦ ⟪EuclideanSpace.single i 1, (fderiv ℝ g x) (EuclideanSpace.single i 1)⟫)
      (stdGaussian (EuclideanSpace ℝ ι))) :
    ∫ x, ⟪x, g x⟫ ∂(stdGaussian (EuclideanSpace ℝ ι)) =
      ∫ x, LinearMap.trace ℝ (EuclideanSpace ℝ ι) (fderiv ℝ g x).toLinearMap
        ∂(stdGaussian (EuclideanSpace ℝ ι)) := by
  let E := EuclideanSpace ℝ ι
  let μ₀ : Measure E := stdGaussian E
  have hnorm_id : Integrable (fun x : E ↦ ‖x‖ ^ 2) μ₀ := by
    simpa using (IsGaussian.memLp_two_id (E := E)).integrable_norm_rpow (by norm_num) (by norm_num)
  have hl_int : ∀ i : ι, Integrable (fun x : E ↦ x i * g x i) μ₀ := fun i ↦ by
    have hmeas : AEStronglyMeasurable (fun x : E ↦ x i * g x i) μ₀ :=
      ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.mul
        ((EuclideanSpace.proj (𝕜 := ℝ) i).continuous.comp hg.continuous)).aestronglyMeasurable
    refine ((hnorm_id.add hg_sq).const_mul (1 / 2 : ℝ)).mono' hmeas (ae_of_all _ fun x ↦ ?_)
    rw [Real.norm_eq_abs]; change |x i * g x i| ≤ (1 / 2 : ℝ) * (‖x‖ ^ 2 + ‖g x‖ ^ 2); rw [abs_mul]
    have h1 := mul_le_mul (PiLp.norm_apply_le x i) (PiLp.norm_apply_le (g x) i) (abs_nonneg _)
      (norm_nonneg _)
    simp only [Real.norm_eq_abs] at h1
    linarith [two_mul_le_add_sq ‖x‖ ‖g x‖]
  have h_lhs_sum : ∫ x, ⟪x, g x⟫ ∂μ₀ = ∑ i : ι, ∫ x, x i * g x i ∂μ₀ := by
    rw [show (fun x : E ↦ ⟪x, g x⟫) = fun x ↦ ∑ i : ι, x i * g x i from
      funext fun x ↦ by
        dsimp only [E]; simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]]
    exact integral_finsetSum Finset.univ (fun i _ ↦ hl_int i)
  have h_tr_eq : ∀ x : E, LinearMap.trace ℝ E (fderiv ℝ g x).toLinearMap =
      ∑ i : ι, ⟪EuclideanSpace.single i 1, (fderiv ℝ g x) (EuclideanSpace.single i 1)⟫ :=
    fun x ↦ by
      let b := EuclideanSpace.basisFun ι ℝ
      rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
      simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      change b.repr ((fderiv ℝ g x) (b i)) i = _
      rw [b.repr_apply_apply, EuclideanSpace.basisFun_apply]
  have h_rhs_sum : ∫ x, LinearMap.trace ℝ E (fderiv ℝ g x).toLinearMap ∂μ₀ =
      ∑ i : ι, ∫ x, ⟪EuclideanSpace.single i 1,
        (fderiv ℝ g x) (EuclideanSpace.single i 1)⟫ ∂μ₀ := by
    simp_rw [h_tr_eq]; exact integral_finsetSum Finset.univ (fun i _ ↦ hg_diag i)
  rw [h_lhs_sum, h_rhs_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    integral_coord_mul_eq_fderiv_stdGaussian hg i (hl_int i) (hg_diag i)

/-- Pinsker/Stein total variation bound for a $C^1$ diffeomorphism $\Psi$ pushing forward a
standard Gaussian law $\mathcal{N}(0, I)$:
$$d_{\mathrm{TV}}\bigl(\mathcal{N}(0, I),\, \Psi_*\mathcal{N}(0, I)\bigr)
\le \frac{1}{2}\Bigl(\mathbb{E}\bigl[|\Psi(\xi) - \xi|^2
+ 2\mathrm{tr}(D\Psi(\xi) - I) - 2\log|\det D\Psi(\xi)|\bigr]\Bigr)^{1/2}.$$ -/
theorem dTV_stdGaussian_map_diffeo_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hΨ_diff : ContDiff ℝ 1 Ψ) (hΨ_bij : Function.Bijective Ψ)
    (hΨ_det : ∀ x, (fderiv ℝ Ψ x).det ≠ 0)
    (hΨ_sq : Integrable (fun x ↦ ‖Ψ x - x‖ ^ 2) (stdGaussian (EuclideanSpace ℝ ι)))
    (hΨ_diag : ∀ i : ι, Integrable
      (fun x ↦ ⟪EuclideanSpace.single i 1,
        (fderiv ℝ Ψ x - ContinuousLinearMap.id ℝ (EuclideanSpace ℝ ι))
          (EuclideanSpace.single i 1)⟫)
      (stdGaussian (EuclideanSpace ℝ ι)))
    (hΨ_log : Integrable (fun x ↦ Real.log |(fderiv ℝ Ψ x).det|)
      (stdGaussian (EuclideanSpace ℝ ι))) :
    dTV (stdGaussian (EuclideanSpace ℝ ι)) ((stdGaussian (EuclideanSpace ℝ ι)).map Ψ) ≤
      (1 / 2 : ℝ) * √(∫ x, (‖Ψ x - x‖ ^ 2 +
        2 * LinearMap.trace ℝ (EuclideanSpace ℝ ι)
          ((fderiv ℝ Ψ x).toLinearMap - LinearMap.id) -
        2 * Real.log |(fderiv ℝ Ψ x).det|)
        ∂(stdGaussian (EuclideanSpace ℝ ι))) := by
  let E := EuclideanSpace ℝ ι
  let μ₀ : Measure E := stdGaussian E
  let ν : Measure E := μ₀.map Ψ
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hΨ_diff.continuous.measurable.aemeasurable).mpr
      inferInstance
  obtain ⟨hkl_eq, hkl_ne_top⟩ := klDiv_stdGaussian_map_diffeo hΨ_diff hΨ_bij hΨ_det hΨ_sq hΨ_log
  let g : E → E := fun x ↦ Ψ x - x
  have hg_diff : ContDiff ℝ 1 g := hΨ_diff.sub contDiff_id
  have hg_fderiv : ∀ x : E, fderiv ℝ g x = fderiv ℝ Ψ x - ContinuousLinearMap.id ℝ E := fun x ↦
    ((hΨ_diff.differentiable one_ne_zero x).hasFDerivAt.sub (hasFDerivAt_id x)).fderiv
  have hstein := integral_inner_eq_integral_trace_stdGaussian hg_diff hΨ_sq
    (fun i ↦ by simpa only [hg_fderiv] using hΨ_diag i)
  have hcross_int : Integrable (fun x : E ↦ ⟪x, Ψ x - x⟫) μ₀ :=
    integrable_inner_sub_stdGaussian (hΨ_diff.continuous.sub continuous_id) hΨ_sq
  have htr_eq : (fun x : E ↦ LinearMap.trace ℝ E (fderiv ℝ g x).toLinearMap) =
      fun x ↦ LinearMap.trace ℝ E ((fderiv ℝ Ψ x).toLinearMap - LinearMap.id) :=
    funext fun x ↦ by rw [hg_fderiv, ContinuousLinearMap.toLinearMap_sub]; rfl
  have htr_int : Integrable
      (fun x : E ↦ LinearMap.trace ℝ E ((fderiv ℝ Ψ x).toLinearMap - LinearMap.id)) μ₀ := by
    have hsum : (fun x : E ↦ LinearMap.trace ℝ E ((fderiv ℝ Ψ x).toLinearMap - LinearMap.id)) =
        fun x ↦ ∑ i : ι, ⟪EuclideanSpace.single i 1,
          (fderiv ℝ Ψ x - ContinuousLinearMap.id ℝ E) (EuclideanSpace.single i 1)⟫ :=
      funext fun x ↦ by
        rw [← congrFun htr_eq x]
        let b := EuclideanSpace.basisFun ι ℝ
        rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
        simp only [Matrix.trace, Matrix.diag, LinearMap.toMatrix_apply,
          OrthonormalBasis.coe_toBasis, hg_fderiv, sub_apply]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        change b.repr ((fderiv ℝ Ψ x) (b i) - (ContinuousLinearMap.id ℝ E) (b i)) i = _
        rw [b.repr_apply_apply, EuclideanSpace.basisFun_apply]
    rw [hsum]; exact integrable_finsetSum Finset.univ (fun i _ ↦ hΨ_diag i)
  have hadd1 : Integrable (fun x ↦ ‖Ψ x - x‖ ^ 2 + 2 * ⟪x, Ψ x - x⟫) μ₀ :=
    hΨ_sq.add (hcross_int.const_mul 2)
  have hadd2 : Integrable (fun x ↦ ‖Ψ x - x‖ ^ 2 +
      2 * LinearMap.trace ℝ E ((fderiv ℝ Ψ x).toLinearMap - LinearMap.id)) μ₀ :=
    hΨ_sq.add (htr_int.const_mul 2)
  have h_kl_tr : 2 * (InformationTheory.klDiv ν μ₀).toReal =
      ∫ x, (‖Ψ x - x‖ ^ 2 +
        2 * LinearMap.trace ℝ E ((fderiv ℝ Ψ x).toLinearMap - LinearMap.id) -
        2 * Real.log |(fderiv ℝ Ψ x).det|) ∂μ₀ := by
    rw [hkl_eq, integral_sub hadd1 (hΨ_log.const_mul 2),
      integral_sub hadd2 (hΨ_log.const_mul 2),
      integral_add hΨ_sq (hcross_int.const_mul 2),
      integral_add hΨ_sq (htr_int.const_mul 2),
      integral_const_mul, integral_const_mul, hstein, htr_eq, ← integral_const_mul]
  exact dTV_stdGaussian_map_le_of_klDiv_eq μ₀ ν hkl_ne_top h_kl_tr

/-- Exact Kullback–Leibler divergence identity for a unit-Jacobian $C^1$ diffeomorphism $\Psi$
with vanishing cross-inner-product expectation
$\mathbb{E}[\langle \xi, \Psi(\xi) - \xi \rangle] = 0$:
$$D_{\mathrm{KL}}\bigl(\Psi_*\mathcal{N}(0, I) \,\|\, \mathcal{N}(0, I)\bigr)
= \frac{1}{2}\,\mathbb{E}\bigl[|\Psi(\xi) - \xi|^2\bigr].$$ -/
theorem klDiv_stdGaussian_map_unitLowerTriangular_eq
    {ι : Type*} [Fintype ι] {Ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hΨ_diff : ContDiff ℝ 1 Ψ) (hΨ_bij : Function.Bijective Ψ)
    (hΨ_det : ∀ x, |(fderiv ℝ Ψ x).det| = 1)
    (hΨ_sq : Integrable (fun x ↦ ‖Ψ x - x‖ ^ 2) (stdGaussian (EuclideanSpace ℝ ι)))
    (hΨ_cross : ∫ x, ⟪x, Ψ x - x⟫ ∂(stdGaussian (EuclideanSpace ℝ ι)) = 0) :
    InformationTheory.klDiv ((stdGaussian (EuclideanSpace ℝ ι)).map Ψ)
        (stdGaussian (EuclideanSpace ℝ ι)) =
      ENNReal.ofReal ((1 / 2 : ℝ) *
        ∫ x, ‖Ψ x - x‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ ι))) := by
  let E := EuclideanSpace ℝ ι
  let μ₀ : Measure E := stdGaussian E
  let ν : Measure E := μ₀.map Ψ
  have hdet_ne : ∀ x, (fderiv ℝ Ψ x).det ≠ 0 := fun x h0 ↦ by
    have h1 := hΨ_det x; rw [h0, abs_zero] at h1; exact zero_ne_one h1
  have hlog_eq : (fun x : E ↦ Real.log |(fderiv ℝ Ψ x).det|) = 0 := funext fun x ↦ by
    rw [hΨ_det x, Real.log_one]; rfl
  have hlog_int : Integrable (fun x : E ↦ Real.log |(fderiv ℝ Ψ x).det|) μ₀ := by
    rw [hlog_eq]; exact integrable_zero _ _ μ₀
  obtain ⟨hkl_eq, hkl_ne_top⟩ := klDiv_stdGaussian_map_diffeo hΨ_diff hΨ_bij hdet_ne hΨ_sq hlog_int
  have hcross_int : Integrable (fun x : E ↦ ⟪x, Ψ x - x⟫) μ₀ :=
    integrable_inner_sub_stdGaussian (hΨ_diff.continuous.sub continuous_id) hΨ_sq
  have hadd1 : Integrable (fun x ↦ ‖Ψ x - x‖ ^ 2 + 2 * ⟪x, Ψ x - x⟫) μ₀ :=
    hΨ_sq.add (hcross_int.const_mul 2)
  have hlog0 : ∀ x : E, Real.log |(fderiv ℝ Ψ x).det| = 0 := congrFun hlog_eq
  have h_kl_sq : 2 * (InformationTheory.klDiv ν μ₀).toReal = ∫ x, ‖Ψ x - x‖ ^ 2 ∂μ₀ := by
    rw [hkl_eq, integral_sub hadd1 (hlog_int.const_mul 2),
      integral_add hΨ_sq (hcross_int.const_mul 2), integral_const_mul, hΨ_cross, mul_zero,
      add_zero]
    simp [hlog0]; rfl
  rw [← ENNReal.ofReal_toReal hkl_ne_top]
  congr 1
  linarith

/-- Specialized Pinsker/Stein total variation bound for a unit-Jacobian $C^1$ diffeomorphism $\Psi$
with vanishing cross-inner-product expectation
$\mathbb{E}[\langle \xi, \Psi(\xi) - \xi \rangle] = 0$:
$$d_{\mathrm{TV}}\bigl(\mathcal{N}(0, I),\, \Psi_*\mathcal{N}(0, I)\bigr)
\le \frac{1}{2}\bigl(\mathbb{E}\bigl[|\Psi(\xi) - \xi|^2\bigr]\bigr)^{1/2}.$$ -/
theorem dTV_stdGaussian_map_unitLowerTriangular_le
    {ι : Type*} [Fintype ι] {Ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hΨ_diff : ContDiff ℝ 1 Ψ) (hΨ_bij : Function.Bijective Ψ)
    (hΨ_det : ∀ x, |(fderiv ℝ Ψ x).det| = 1)
    (hΨ_sq : Integrable (fun x ↦ ‖Ψ x - x‖ ^ 2) (stdGaussian (EuclideanSpace ℝ ι)))
    (hΨ_cross : ∫ x, ⟪x, Ψ x - x⟫ ∂(stdGaussian (EuclideanSpace ℝ ι)) = 0) :
    dTV (stdGaussian (EuclideanSpace ℝ ι)) ((stdGaussian (EuclideanSpace ℝ ι)).map Ψ) ≤
      (1 / 2 : ℝ) * √(∫ x, ‖Ψ x - x‖ ^ 2 ∂(stdGaussian (EuclideanSpace ℝ ι))) := by
  let E := EuclideanSpace ℝ ι
  let μ₀ : Measure E := stdGaussian E
  let ν : Measure E := μ₀.map Ψ
  have hν_prob : IsProbabilityMeasure ν :=
    (Measure.isProbabilityMeasure_map_iff hΨ_diff.continuous.measurable.aemeasurable).mpr
      inferInstance
  have hkl := klDiv_stdGaussian_map_unitLowerTriangular_eq hΨ_diff hΨ_bij hΨ_det hΨ_sq hΨ_cross
  have hint_nn : 0 ≤ ∫ x : E, ‖Ψ x - x‖ ^ 2 ∂μ₀ := integral_nonneg fun _ ↦ sq_nonneg _
  refine dTV_stdGaussian_map_le_of_klDiv_eq μ₀ ν (by rw [hkl]; exact ENNReal.ofReal_ne_top) ?_
  rw [hkl, ENNReal.toReal_ofReal (by positivity)]
  ring

/-- Unconditional Lebesgue-integral (`ℝ≥0∞`) Pinsker/Stein total variation bound for a
unit-Jacobian $C^1$ diffeomorphism $\Psi$ whose cross-inner-product expectation vanishes whenever
$\Psi(\xi) - \xi$ is square-integrable: holds without any finite-second-moment hypothesis. -/
theorem dTV_stdGaussian_map_unitLowerTriangular_le_lintegral
    {ι : Type*} [Fintype ι] {Ψ : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι}
    (hΨ_diff : ContDiff ℝ 1 Ψ) (hΨ_bij : Function.Bijective Ψ)
    (hΨ_det : ∀ x, |(fderiv ℝ Ψ x).det| = 1)
    (hΨ_cross : Integrable (fun x ↦ ‖Ψ x - x‖ ^ 2) (stdGaussian (EuclideanSpace ℝ ι)) →
      ∫ x, ⟪x, Ψ x - x⟫ ∂(stdGaussian (EuclideanSpace ℝ ι)) = 0) :
    ENNReal.ofReal (dTV (stdGaussian (EuclideanSpace ℝ ι))
        ((stdGaussian (EuclideanSpace ℝ ι)).map Ψ)) ≤
      (1 / 2 : ℝ≥0∞) *
        (∫⁻ x, ENNReal.ofReal (‖Ψ x - x‖ ^ 2)
          ∂(stdGaussian (EuclideanSpace ℝ ι))) ^ (1 / 2 : ℝ) := by
  let E := EuclideanSpace ℝ ι
  let μ₀ : Measure E := stdGaussian E
  set I : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (‖Ψ x - x‖ ^ 2) ∂μ₀
  by_cases hI : I = ⊤
  · rw [hI, ENNReal.top_rpow_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
      ENNReal.mul_top (by norm_num : (1 / 2 : ℝ≥0∞) ≠ 0)]
    exact le_top
  · have hΨ_sq : Integrable (fun x : E ↦ ‖Ψ x - x‖ ^ 2) μ₀ := by
      refine ⟨((hΨ_diff.continuous.sub continuous_id).norm.pow 2).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_eNorm]
      have hconv : (fun x : E ↦ ‖‖Ψ x - x‖ ^ 2‖ₑ) = fun x ↦ ENNReal.ofReal (‖Ψ x - x‖ ^ 2) := by
        ext x; rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (sq_nonneg _)]
      rw [hconv]
      exact lt_top_iff_ne_top.mpr hI
    have hreal := dTV_stdGaussian_map_unitLowerTriangular_le hΨ_diff hΨ_bij hΨ_det hΨ_sq
      (hΨ_cross hΨ_sq)
    have hI_eq : I = ENNReal.ofReal (∫ x : E, ‖Ψ x - x‖ ^ 2 ∂μ₀) :=
      (ofReal_integral_eq_lintegral_ofReal hΨ_sq (ae_of_all _ fun _ ↦ sq_nonneg _)).symm
    have hint_nn : 0 ≤ ∫ x : E, ‖Ψ x - x‖ ^ 2 ∂μ₀ := integral_nonneg fun _ ↦ sq_nonneg _
    calc
      ENNReal.ofReal (dTV μ₀ (μ₀.map Ψ)) ≤
          ENNReal.ofReal ((1 / 2 : ℝ) * √(∫ x : E, ‖Ψ x - x‖ ^ 2 ∂μ₀)) :=
        ENNReal.ofReal_le_ofReal hreal
      _ = (1 / 2 : ℝ≥0∞) * I ^ (1 / 2 : ℝ) := by
        rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2), hI_eq,
          ENNReal.ofReal_rpow_of_nonneg hint_nn (by norm_num : (0 : ℝ) ≤ 1 / 2),
          Real.sqrt_eq_rpow]
        simp [one_div]

end DiffeoTVBounds

/-! ### 3. Auxiliary Exponential Bounds (Appendix A) -/

section AuxiliaryExponentialBounds

private lemma expNegTaylorPoly_four_eq (t : ℝ) :
    Real.expNegTaylorPoly 4 t = 1 - t + t ^ 2 / 2 - t ^ 3 / 6 := by
  rw [Real.expNegTaylorPoly_def]
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
    Nat.factorial_two, Nat.cast_ofNat]
  rw [show ((3 : ℕ).factorial : ℝ) = 6 by norm_num]; ring

/-- Auxiliary exponential bound 1: for all $x \ge 0$,
$$\frac{x}{1 + x} \le 1 - e^{-x} \le \frac{2x}{2 + x}.$$ -/
theorem auxiliary_exp_bound_1 {x : ℝ} (hx : 0 ≤ x) :
    x / (1 + x) ≤ 1 - Real.exp (-x) ∧ 1 - Real.exp (-x) ≤ 2 * x / (2 + x) := by
  refine ⟨?_, ?_⟩
  · have hexp : Real.exp (-x) ≤ (1 + x)⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ (by positivity) (by linarith [Real.add_one_le_exp x])
    have h1 : 1 - (1 + x)⁻¹ = x / (1 + x) := by field_simp; ring
    linarith
  · let f : ℝ → ℝ := fun t ↦ 2 + t - (2 - t) * Real.exp t
    have hderiv : ∀ t : ℝ, HasDerivAt f (1 - (1 - t) * Real.exp t) t := fun t ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ 2 + s) 1 t := by simpa using (hasDerivAt_id t).const_add 2
      have h2 : HasDerivAt (fun s : ℝ ↦ 2 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub 2
      refine (h1.sub (h2.mul (Real.hasDerivAt_exp t))).congr_deriv ?_; ring
    have hmono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
        (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt)
        (fun t _ ↦ by
          rw [(hderiv t).deriv, sub_nonneg]
          calc
            (1 - t) * Real.exp t ≤ Real.exp (-t) * Real.exp t :=
              mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (-t)])
                (Real.exp_pos t).le
            _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero])
    have hf0 : f 0 ≤ f x := hmono Set.self_mem_Ici hx hx
    have hmul : (2 - x) * Real.exp x ≤ 2 + x := by dsimp [f] at hf0; simp at hf0; linarith
    have hexp_neg : 2 - x ≤ (2 + x) * Real.exp (-x) := by
      calc
        2 - x = (2 - x) * Real.exp x * Real.exp (-x) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
        _ ≤ (2 + x) * Real.exp (-x) := mul_le_mul_of_nonneg_right hmul (Real.exp_pos (-x)).le
    rw [le_div_iff₀ (by positivity)]; linarith

/-- Auxiliary exponential bound 2: for all $x \ge 0$,
$$\frac{6 - 2x}{6 + 4x + x^2} \le e^{-x} \le \frac{6}{6 + x^3}.$$ -/
theorem auxiliary_exp_bound_2 {x : ℝ} (hx : 0 ≤ x) :
    (6 - 2 * x) / (6 + 4 * x + x ^ 2) ≤ Real.exp (-x) ∧ Real.exp (-x) ≤ 6 / (6 + x ^ 3) := by
  refine ⟨?_, ?_⟩
  · let g : ℝ → ℝ := fun t ↦ (6 + 4 * t + t ^ 2) * Real.exp (-t) - 6 + 2 * t
    have hderiv : ∀ t : ℝ, HasDerivAt g (2 - (2 + 2 * t + t ^ 2) * Real.exp (-t)) t := fun t ↦ by
      have h4 : HasDerivAt (fun s : ℝ ↦ 6 + 4 * s) 4 t := by
        simpa using ((hasDerivAt_id t).const_mul 4).const_add 6
      have hp : HasDerivAt (fun s : ℝ ↦ 6 + 4 * s + s ^ 2) (4 + 2 * t) t :=
        h4.add (by simpa using hasDerivAt_pow 2 t)
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
        simpa using (hasDerivAt_id t).neg.exp
      have hlin : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
        simpa using (hasDerivAt_id t).const_mul 2
      refine (((hp.mul hexp).sub_const 6).add hlin).congr_deriv ?_; ring
    have hmono : MonotoneOn g (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
        (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ by
          rw [(hderiv t).deriv, sub_nonneg]
          have hsum := Real.sum_le_exp_of_nonneg (interior_subset ht) 3
          simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
            pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
            Nat.factorial_two, Nat.cast_ofNat] at hsum
          calc
            (2 + 2 * t + t ^ 2) * Real.exp (-t) = 2 * (1 + t + t ^ 2 / 2) * Real.exp (-t) := by
              ring
            _ ≤ 2 * Real.exp t * Real.exp (-t) := by gcongr
            _ = 2 := by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one])
    have hg0 : g 0 ≤ g x := hmono Set.self_mem_Ici hx hx
    rw [div_le_iff₀ (by positivity)]; dsimp [g] at hg0; simp at hg0; linarith
  · have hsum := Real.sum_le_exp_of_nonneg hx 4
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
      Nat.factorial_two, Nat.cast_ofNat] at hsum
    rw [show ((3 : ℕ).factorial : ℝ) = 6 by norm_num] at hsum
    have hpoly : 6 + x ^ 3 ≤ 6 * Real.exp x := by
      have hnonneg : 0 ≤ 6 * x + 3 * x ^ 2 := by positivity
      linarith
    rw [le_div_iff₀ (by positivity), Real.exp_neg]
    calc
      (Real.exp x)⁻¹ * (6 + x ^ 3) ≤ (Real.exp x)⁻¹ * (6 * Real.exp x) :=
        mul_le_mul_of_nonneg_left hpoly (inv_nonneg.mpr (Real.exp_pos x).le)
      _ = 6 := by have := (Real.exp_pos x).ne'; field_simp

/-- Cleared-denominator version of auxiliary exponential bound 3, valid for all $x \ge 0$:
$$0 \le 1 - e^{-2x} - 2 x e^{-x} \le \frac{4}{3} x^3.$$ -/
theorem auxiliary_exp_bound_3_mul {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ 1 - Real.exp (-2 * x) - 2 * x * Real.exp (-x) ∧
      1 - Real.exp (-2 * x) - 2 * x * Real.exp (-x) ≤ 4 / 3 * x ^ 3 := by
  refine ⟨?_, ?_⟩
  · let f : ℝ → ℝ := fun t ↦ 1 - Real.exp (-2 * t) - 2 * t * Real.exp (-t)
    have hderiv : ∀ t : ℝ, HasDerivAt f (2 * Real.exp (-t) * (Real.exp (-t) - (1 - t))) t :=
      fun t ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-2 * s)) (-2 * Real.exp (-2 * t)) t := by
          simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-2)).exp
        have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
        have h3 : HasDerivAt (fun s : ℝ ↦ Real.exp (-s)) (-Real.exp (-t)) t := by
          simpa using (hasDerivAt_id t).neg.exp
        refine (((hasDerivAt_const t 1).sub h1).sub (h2.mul h3)).congr_deriv ?_
        rw [show Real.exp (-2 * t) = Real.exp (-t) * Real.exp (-t) by rw [← Real.exp_add]; ring_nf]
        ring
    have hmono : MonotoneOn f (Set.Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0) (by fun_prop)
        (fun t _ ↦ (hderiv t).differentiableAt.differentiableWithinAt)
        (fun t _ ↦ by
          rw [(hderiv t).deriv]
          have hsub : 0 ≤ Real.exp (-t) - (1 - t) := by linarith [Real.add_one_le_exp (-t)]
          exact mul_nonneg (by positivity) hsub)
    have hf0 : f 0 ≤ f x := hmono Set.self_mem_Ici hx hx
    have hf0_val : f 0 = 0 := by simp [f]
    rwa [hf0_val] at hf0
  · have h2x := Real.expNegTaylorPoly_even_le_exp_neg 2 (by positivity : 0 ≤ 2 * x)
    rw [expNegTaylorPoly_four_eq] at h2x
    have hmul : 2 * x * (1 - x) ≤ 2 * x * Real.exp (-x) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-x)]) (by positivity)
    rw [show Real.exp (-2 * x) = Real.exp (-(2 * x)) by ring_nf]; linarith

/-- Auxiliary exponential bound 3: for all $x > 0$,
$$0 \le \frac{1 - e^{-2x}}{2x} - e^{-x} \le \frac{2}{3} x^2.$$ -/
theorem auxiliary_exp_bound_3 {x : ℝ} (hx : 0 < x) :
    0 ≤ (1 - Real.exp (-2 * x)) / (2 * x) - Real.exp (-x) ∧
      (1 - Real.exp (-2 * x)) / (2 * x) - Real.exp (-x) ≤ 2 / 3 * x ^ 2 := by
  obtain ⟨hlo, hhi⟩ := auxiliary_exp_bound_3_mul hx.le
  have h2x : 0 < 2 * x := by positivity
  rw [show (1 - Real.exp (-2 * x)) / (2 * x) - Real.exp (-x) =
      (1 - Real.exp (-2 * x) - 2 * x * Real.exp (-x)) / (2 * x) by field_simp]
  exact ⟨div_nonneg hlo h2x.le, (div_le_iff₀ h2x).mpr (by linarith)⟩

/-- Auxiliary exponential bound 4: for all $a \ge b \ge 0$ and $x \ge 0$,
$$2ax(1 + e^{-x}) - 4b(1 - e^{-x}) \ge \frac{2ax^3}{6 + 4x + x^2}.$$ -/
theorem auxiliary_exp_bound_4 {a b x : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (hx : 0 ≤ x) :
    2 * a * x ^ 3 / (6 + 4 * x + x ^ 2) ≤
      2 * a * x * (1 + Real.exp (-x)) - 4 * b * (1 - Real.exp (-x)) := by
  have hden : 0 < 6 + 4 * x + x ^ 2 := by positivity
  have hmul : (2 * a * x + 4 * b) * ((6 - 2 * x) / (6 + 4 * x + x ^ 2)) ≤
      (2 * a * x + 4 * b) * Real.exp (-x) :=
    mul_le_mul_of_nonneg_left (auxiliary_exp_bound_2 hx).1
      (by have ha : 0 ≤ a := hb.trans hab; positivity)
  have hid2 : 2 * a * x - 4 * b + (2 * a * x + 4 * b) * ((6 - 2 * x) / (6 + 4 * x + x ^ 2)) =
      (24 * (a - b) * x + 4 * (a - b) * x ^ 2 + 2 * a * x ^ 3) / (6 + 4 * x + x ^ 2) := by
    field_simp; ring
  have hnum : 2 * a * x ^ 3 ≤ 24 * (a - b) * x + 4 * (a - b) * x ^ 2 + 2 * a * x ^ 3 := by
    have h1 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 24) (sub_nonneg.mpr hab)) hx
    have h2 : 0 ≤ 4 * (a - b) * x ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) (sub_nonneg.mpr hab)) (sq_nonneg x)
    linarith
  rw [show 2 * a * x * (1 + Real.exp (-x)) - 4 * b * (1 - Real.exp (-x)) =
      2 * a * x - 4 * b + (2 * a * x + 4 * b) * Real.exp (-x) by ring]
  calc
    2 * a * x ^ 3 / (6 + 4 * x + x ^ 2)
        ≤ (24 * (a - b) * x + 4 * (a - b) * x ^ 2 + 2 * a * x ^ 3) / (6 + 4 * x + x ^ 2) :=
      div_le_div_of_nonneg_right hnum hden.le
    _ = 2 * a * x - 4 * b + (2 * a * x + 4 * b) * ((6 - 2 * x) / (6 + 4 * x + x ^ 2)) := hid2.symm
    _ ≤ 2 * a * x - 4 * b + (2 * a * x + 4 * b) * Real.exp (-x) := by linarith

/-- Auxiliary exponential bound 5: for all $a \in \mathbb{R}$, $b \ge 0$, and $x \ge 0$,
$$2ax - 4b(1 - e^{-x}) + b(1 - e^{-2x}) \le 2(a - b)x + \frac{4}{3} b x^3.$$ -/
theorem auxiliary_exp_bound_5 {a b x : ℝ} (hb : 0 ≤ b) (hx : 0 ≤ x) :
    2 * a * x - 4 * b * (1 - Real.exp (-x)) + b * (1 - Real.exp (-2 * x)) ≤
      2 * (a - b) * x + 4 / 3 * b * x ^ 3 := by
  have hx1 : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := by
    have h := Real.exp_neg_le_expNegTaylorPoly_odd 1 hx
    rw [Real.expNegTaylorPoly_def] at h
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one] at h
    linarith
  have hx2 := Real.expNegTaylorPoly_even_le_exp_neg 2 (by positivity : 0 ≤ 2 * x)
  rw [expNegTaylorPoly_four_eq] at hx2
  have hb1 : 4 * b * (x - x ^ 2 / 2) ≤ 4 * b * (1 - Real.exp (-x)) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hb2 : b * (1 - Real.exp (-2 * x)) ≤ b * (2 * x - 2 * x ^ 2 + 4 / 3 * x ^ 3) := by
    rw [show Real.exp (-2 * x) = Real.exp (-(2 * x)) by ring_nf]
    exact mul_le_mul_of_nonneg_left (by linarith) hb
  linarith

/-- Auxiliary exponential bound 6: for all $a \ge b \ge 0$ and $x \ge 0$,
$$2ax - 2b(1 - e^{-x}) - b(1 - e^{-x})^2 \ge \frac{24ax^3 + 13ax^4 + 2ax^5}{(6 + 4x + x^2)^2}.$$ -/
theorem auxiliary_exp_bound_6 {a b x : ℝ} (hb : 0 ≤ b) (hab : b ≤ a) (hx : 0 ≤ x) :
    (24 * a * x ^ 3 + 13 * a * x ^ 4 + 2 * a * x ^ 5) / (6 + 4 * x + x ^ 2) ^ 2 ≤
      2 * a * x - 2 * b * (1 - Real.exp (-x)) - b * (1 - Real.exp (-x)) ^ 2 := by
  have hden : 0 < 6 + 4 * x + x ^ 2 := by positivity
  have h2 := (auxiliary_exp_bound_2 hx).1
  have h1m_nonneg : 0 ≤ 1 - Real.exp (-x) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx))
  have h1m_le : 1 - Real.exp (-x) ≤ (6 * x + x ^ 2) / (6 + 4 * x + x ^ 2) := by
    have hid : 1 - (6 - 2 * x) / (6 + 4 * x + x ^ 2) = (6 * x + x ^ 2) / (6 + 4 * x + x ^ 2) := by
      field_simp; ring
    linarith
  have hb1 : 2 * b * (1 - Real.exp (-x)) ≤ 2 * b * ((6 * x + x ^ 2) / (6 + 4 * x + x ^ 2)) :=
    mul_le_mul_of_nonneg_left h1m_le (by positivity)
  have hb2 : b * (1 - Real.exp (-x)) ^ 2 ≤ b * ((6 * x + x ^ 2) / (6 + 4 * x + x ^ 2)) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h1m_nonneg h1m_le 2) hb
  have hid : 2 * a * x - 2 * b * ((6 * x + x ^ 2) / (6 + 4 * x + x ^ 2)) -
      b * ((6 * x + x ^ 2) / (6 + 4 * x + x ^ 2)) ^ 2 =
      (72 * (a - b) * x + 96 * (a - b) * x ^ 2 + (56 * a - 32 * b) * x ^ 3 +
        (16 * a - 3 * b) * x ^ 4 + 2 * a * x ^ 5) / (6 + 4 * x + x ^ 2) ^ 2 := by
    field_simp; ring
  have hnum : 24 * a * x ^ 3 + 13 * a * x ^ 4 + 2 * a * x ^ 5 ≤
      72 * (a - b) * x + 96 * (a - b) * x ^ 2 + (56 * a - 32 * b) * x ^ 3 +
        (16 * a - 3 * b) * x ^ 4 + 2 * a * x ^ 5 := by
    have hdiff : (72 * (a - b) * x + 96 * (a - b) * x ^ 2 + (56 * a - 32 * b) * x ^ 3 +
        (16 * a - 3 * b) * x ^ 4 + 2 * a * x ^ 5) -
        (24 * a * x ^ 3 + 13 * a * x ^ 4 + 2 * a * x ^ 5) =
        (a - b) * (72 * x + 96 * x ^ 2 + 32 * x ^ 3 + 3 * x ^ 4) := by ring
    have hpoly_nn : 0 ≤ 72 * x + 96 * x ^ 2 + 32 * x ^ 3 + 3 * x ^ 4 := by positivity
    linarith [mul_nonneg (sub_nonneg.mpr hab) hpoly_nn]
  calc
    (24 * a * x ^ 3 + 13 * a * x ^ 4 + 2 * a * x ^ 5) / (6 + 4 * x + x ^ 2) ^ 2
        ≤ (72 * (a - b) * x + 96 * (a - b) * x ^ 2 + (56 * a - 32 * b) * x ^ 3 +
            (16 * a - 3 * b) * x ^ 4 + 2 * a * x ^ 5) / (6 + 4 * x + x ^ 2) ^ 2 :=
      div_le_div_of_nonneg_right hnum (sq_nonneg _)
    _ = 2 * a * x - 2 * b * ((6 * x + x ^ 2) / (6 + 4 * x + x ^ 2)) -
          b * ((6 * x + x ^ 2) / (6 + 4 * x + x ^ 2)) ^ 2 := hid.symm
    _ ≤ 2 * a * x - 2 * b * (1 - Real.exp (-x)) - b * (1 - Real.exp (-x)) ^ 2 := by linarith

end AuxiliaryExponentialBounds

end Papers.arxiv_2605_31088
