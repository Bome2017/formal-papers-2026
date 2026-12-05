module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tianyi Ma, Kabir A. Verchand, Chao Gao,
   Richard J. Samworth, "Adaptive confidence intervals with missing data", arXiv:2609.28336v1,
   https://arxiv.org/abs/2609.28336. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Papers.arxiv_2609_28336.Auxiliary
public import Papers.arxiv_2609_28336.ConfidenceIntervals

import PaperLib.InformationTheory.KullbackLeibler.BinaryJeffreys
import PaperLib.Probability.SteinMethod.MultivariatePoisson
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.InformationTheory.KullbackLeibler.Pinsker
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf

/-!
# Two-Hypothesis Testing, Density Divergence, and Gaussian Integral Helpers

This module provides reusable measure-theoretic and analytic infrastructure for the Gaussian
minimax point-estimation and confidence-interval lower bounds in `arXiv:2609.28336v1`
(Appendices C.1.2, C.3.2, and C.4.2):

- `minimaxLengthGaussianRand_mono_class`: class-inclusion antimonotonicity of randomized minimax
  quantile length.
- `klDiv_measureOfDensity_le` and `measureReal_measureOfDensity_sub_le`: Kullback–Leibler and
  event-wise total-variation bounds for probability measures `measureOfDensity volume f c` on
  `RStar`.
- `abs_measureReal_pi_sub_le_of_klDiv_left`, `abs_measureReal_pi_sub_le_of_klDiv_right`, and
  `abs_measureReal_pi_sub_le_of_event_bound`: product-measure Pinsker and total-variation
  telescoping bounds on `Fin n → α`.
- `randCI_lenGe_of_two_hypotheses`, `le_minimaxLengthGaussianRand_of_two_hypotheses`, and
  `le_minimaxEstQuantile_of_two_hypotheses`: Le Cam two-hypothesis testing reductions for
  randomized confidence intervals and point estimators.
- Gaussian log-likelihood ratio, affine change-of-variables, ramp-tail integration, and MCAR
  Kullback–Leibler helper lemmas.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2609_28336

/-- Monotonicity of randomized Gaussian minimax quantile length: a larger class of confidence
intervals has smaller or equal minimax quantile length. -/
lemma minimaxLengthGaussianRand_mono_class {n : ℕ} {α : ℝ}
    {C₁ C₂ : Set (RandConfidenceInterval n)} (hsub : C₁ ⊆ C₂) (σ ε₁ ε₂ : ℝ) :
    minimaxLengthGaussianRand n α C₂ σ ε₁ ε₂ ≤ minimaxLengthGaussianRand n α C₁ σ ε₁ ε₂ := by
  rw [minimaxLengthGaussianRand_def, minimaxLengthGaussianRand_def]
  refine le_iInf₂ fun r ⟨hr, hinf⟩ ↦ iInf₂_le r ⟨hr, ?_⟩
  exact (le_iInf₂ fun ci hci ↦ iInf₂_le ci (hsub hci)).trans hinf

/-! ### Density Divergence Bounds and Two-Hypothesis Testing Infrastructure -/

section TestingInfrastructure

private lemma measurable_rStar_elim {β : Type*} [MeasurableSpace β] {g : ℝ → β} (hg : Measurable g)
    (b₀ : β) :
    Measurable (fun z : RStar ↦ match z with | RStar.ofReal x => g x | RStar.star => b₀) := by
  let F : ℝ ⊕ Unit → β := Sum.elim g (fun _ ↦ b₀)
  have hF : Measurable F := hg.sumElim measurable_const
  have heq : (fun z : RStar ↦ match z with | RStar.ofReal x => g x | RStar.star => b₀) =
      F ∘ RStar.measurableEquivSum := by
    ext z; cases z <;> rfl
  rw [heq]
  exact hF.comp RStar.measurableEquivSum.measurable

/-- A measure `measureOfDensity volume f c` with nonnegative integrable density `f` and
`(∫ x, f x) + c = 1` (`c ≥ 0`) is a probability measure on `RStar`. -/
lemma isProbabilityMeasure_measureOfDensity {f : ℝ → ℝ} {c : ℝ} (hf_int : Integrable f)
    (hf_nn : ∀ x, 0 ≤ f x) (hc : 0 ≤ c) (htot : (∫ x, f x) + c = 1) :
    IsProbabilityMeasure (measureOfDensity volume f c) := ⟨by
  rw [measureOfDensity_def]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    measure_univ, mul_one, Measure.map_apply RStar.measurable_ofReal MeasurableSet.univ,
    Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn),
    ← ENNReal.ofReal_add (integral_nonneg hf_nn) hc, htot, ENNReal.ofReal_one]⟩

/-- Membership criterion in `realisableModel (normalDist θ σ) ε₁ ε₂` via Lebesgue density sandwich
bounds on `ℝ`. -/
lemma mem_realisableModel_normalDist_of_density {θ σ ε₁ ε₂ c : ℝ} (hσ : 0 < σ)
    {f : ℝ → ℝ} (hf_int : Integrable f) (hf_nn : ∀ x, 0 ≤ f x) (hc : 0 ≤ c)
    (htot : (∫ x, f x) + c = 1) (h1 : 0 ≤ ε₁) (h2 : 0 ≤ ε₂) (h12 : ε₁ + ε₂ ≤ 1)
    (hbounds : ∀ x,
      (1 - ε₁ - ε₂) * gaussianPDFReal θ ⟨σ ^ 2, sq_nonneg σ⟩ x ≤ f x ∧
        f x ≤ (1 - ε₁) * gaussianPDFReal θ ⟨σ ^ 2, sq_nonneg σ⟩ x) :
    measureOfDensity volume f c ∈ realisableModel (normalDist θ σ) ε₁ ε₂ := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (pow_ne_zero 2 hσ.ne')
  have htot' : (∫⁻ x, ENNReal.ofReal (f x)) + ENNReal.ofReal c = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn),
      ← ENNReal.ofReal_add (integral_nonneg hf_nn) hc, htot, ENNReal.ofReal_one]
  have hp_eq : normalDist θ σ =
      volume.withDensity (fun x ↦ ENNReal.ofReal (gaussianPDFReal θ v x)) := by
    rw [normalDist_def, gaussianReal_of_var_ne_zero θ hv, gaussianPDF_def]
  exact mem_realisableModel_of_density (measurable_gaussianPDFReal θ v) htot' hp_eq h1 h2 h12
    hbounds

private lemma measureOfDensity_ofReal_image {f : ℝ → ℝ} {c : ℝ} {B : Set ℝ} (hB : MeasurableSet B) :
    measureOfDensity volume f c (RStar.ofReal '' B) = ∫⁻ x in B, ENNReal.ofReal (f x) := by
  have hmeas := RStar.measurableEmbedding_ofReal.measurableSet_image.mpr hB
  have hpre : RStar.ofReal ⁻¹' (RStar.ofReal '' B) = B :=
    Set.preimage_image_eq B RStar.ofReal_injective
  have hstar : RStar.star ∉ RStar.ofReal '' B := by
    rintro ⟨x, -, hx⟩; exact RStar.ofReal_ne_star x hx
  rw [measureOfDensity_def]
  simp [Measure.map_apply RStar.measurable_ofReal hmeas, hpre, Measure.dirac_apply' _ hmeas, hstar,
    withDensity_apply _ hB]

private lemma measureOfDensity_singleton_star {f : ℝ → ℝ} {c : ℝ} :
    measureOfDensity volume f c ({RStar.star} : Set RStar) = ENNReal.ofReal c := by
  have hpre : RStar.ofReal ⁻¹' ({RStar.star} : Set RStar) = ∅ := by ext x; simp
  rw [measureOfDensity_def]
  simp [Measure.map_apply RStar.measurable_ofReal RStar.measurableSet_singleton_star, hpre,
    Measure.dirac_apply' _ RStar.measurableSet_singleton_star]

private lemma lintegral_measureOfDensity {f : ℝ → ℝ} (hf : Measurable f) {c : ℝ}
    {φ : RStar → ℝ≥0∞} (hφ : Measurable φ) :
    ∫⁻ z, φ z ∂measureOfDensity volume f c =
      (∫⁻ x, ENNReal.ofReal (f x) * φ (RStar.ofReal x)) + ENNReal.ofReal c * φ RStar.star := by
  have hφ_comp : Measurable (fun x : ℝ ↦ φ (RStar.ofReal x)) :=
    hφ.comp RStar.measurable_ofReal
  rw [measureOfDensity_def, lintegral_add_measure,
    lintegral_map hφ RStar.measurable_ofReal,
    lintegral_withDensity_eq_lintegral_mul₀ hf.ennreal_ofReal.aemeasurable hφ_comp.aemeasurable,
    lintegral_smul_measure, lintegral_dirac' _ hφ]
  rfl

/-- Upper bound on the Kullback–Leibler divergence between two `measureOfDensity` probability
measures on `RStar` when `f₂ > 0` everywhere on `ℝ` and `0 ≤ c₁ ≤ c₂`. -/
lemma klDiv_measureOfDensity_le {f₁ f₂ : ℝ → ℝ} {c₁ c₂ : ℝ}
    (hf₁_meas : Measurable f₁) (hf₂_meas : Measurable f₂)
    (hf₁_int : Integrable f₁) (hf₂_int : Integrable f₂)
    (hf₁_nn : ∀ x, 0 ≤ f₁ x) (hf₂_pos : ∀ x, 0 < f₂ x)
    (hc₁ : 0 ≤ c₁) (hc_le : c₁ ≤ c₂)
    (htot₁ : (∫ x, f₁ x) + c₁ = 1) (htot₂ : (∫ x, f₂ x) + c₂ = 1)
    (hllr_int : Integrable (fun x ↦ f₁ x * Real.log (f₁ x / f₂ x))) :
    klDiv (measureOfDensity volume f₁ c₁) (measureOfDensity volume f₂ c₂) ≤
      ENNReal.ofReal (∫ x, f₁ x * Real.log (f₁ x / f₂ x)) := by
  let M₁ := measureOfDensity volume f₁ c₁
  let M₂ := measureOfDensity volume f₂ c₂
  have hc₂ : 0 ≤ c₂ := hc₁.trans hc_le
  have : IsProbabilityMeasure M₁ := isProbabilityMeasure_measureOfDensity hf₁_int hf₁_nn hc₁ htot₁
  have : IsProbabilityMeasure M₂ := isProbabilityMeasure_measureOfDensity hf₂_int
    (fun x ↦ (hf₂_pos x).le) hc₂ htot₂
  let g : RStar → ℝ≥0∞ := fun z ↦ match z with
    | RStar.ofReal x => ENNReal.ofReal (f₁ x / f₂ x)
    | RStar.star => ENNReal.ofReal (c₁ / c₂)
  have hg_meas : Measurable g :=
    measurable_rStar_elim (hf₁_meas.div hf₂_meas).ennreal_ofReal (ENNReal.ofReal (c₁ / c₂))
  have hM₁_eq : M₁ = M₂.withDensity g := by
    refine measure_ext_rStar (fun B hB ↦ ?_) ?_
    · have hmeasB := RStar.measurableEmbedding_ofReal.measurableSet_image.mpr hB
      rw [show M₁ (RStar.ofReal '' B) = ∫⁻ x in B, ENNReal.ofReal (f₁ x) from
          measureOfDensity_ofReal_image hB,
        withDensity_apply _ hmeasB]
      have hres : M₂.restrict (RStar.ofReal '' B) =
          ((volume.restrict B).withDensity (fun x ↦ ENNReal.ofReal (f₂ x))).map RStar.ofReal := by
        refine Measure.ext fun S hS ↦ ?_
        have hS' := hS.inter hmeasB
        have hstar : RStar.star ∉ S ∩ RStar.ofReal '' B := by
          rintro ⟨-, x, -, hx⟩; exact RStar.ofReal_ne_star x hx
        have hpre : RStar.ofReal ⁻¹' (S ∩ RStar.ofReal '' B) = (RStar.ofReal ⁻¹' S) ∩ B := by
          ext x; simp [RStar.ofReal_injective.eq_iff]
        dsimp only [M₂]
        rw [Measure.restrict_apply hS, measureOfDensity_def, FunLike.coe_add, Pi.add_apply,
          FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
          Measure.map_apply RStar.measurable_ofReal hS',
          Measure.dirac_apply' _ hS', Set.indicator_of_notMem hstar, mul_zero, add_zero, hpre,
          withDensity_apply _ ((RStar.measurable_ofReal hS).inter hB),
          Measure.map_apply RStar.measurable_ofReal hS,
          withDensity_apply _ (RStar.measurable_ofReal hS),
          ← Measure.restrict_restrict (RStar.measurable_ofReal hS)]
      have hg_comp : Measurable (fun x : ℝ ↦ g (RStar.ofReal x)) :=
        hg_meas.comp RStar.measurable_ofReal
      rw [hres, lintegral_map hg_meas RStar.measurable_ofReal,
        lintegral_withDensity_eq_lintegral_mul₀ hf₂_meas.ennreal_ofReal.aemeasurable
          hg_comp.aemeasurable]
      refine lintegral_congr fun x ↦ ?_
      dsimp [g]
      rw [← ENNReal.ofReal_mul (hf₂_pos x).le, mul_div_cancel₀ _ (hf₂_pos x).ne']
    · rw [withDensity_apply _ RStar.measurableSet_singleton_star,
        Measure.restrict_singleton, lintegral_smul_measure,
        lintegral_dirac' _ hg_meas]
      change M₁ {RStar.star} = M₂ {RStar.star} * ENNReal.ofReal (c₁ / c₂)
      rw [measureOfDensity_singleton_star, measureOfDensity_singleton_star]
      by_cases hc₂0 : c₂ = 0
      · have hc₁0 : c₁ = 0 := le_antisymm (hc_le.trans_eq hc₂0) hc₁
        simp [hc₁0, hc₂0]
      · have hc₂_pos : 0 < c₂ := lt_of_le_of_ne hc₂ (Ne.symm hc₂0)
        rw [← ENNReal.ofReal_mul hc₂, mul_div_cancel₀ _ hc₂_pos.ne']
  have hac : M₁ ≪ M₂ := hM₁_eq ▸ withDensity_absolutelyContinuous M₂ g
  have hrn : M₁.rnDeriv M₂ =ᵐ[M₂] g := by
    rw [hM₁_eq]
    exact Measure.rnDeriv_withDensity M₂ hg_meas
  rw [klDiv_eq_lintegral_klFun_of_ac hac]
  have hcongr : (fun z ↦ ENNReal.ofReal (klFun (M₁.rnDeriv M₂ z).toReal)) =ᵐ[M₂]
      fun z ↦ ENNReal.ofReal (klFun (g z).toReal) :=
    hrn.mono fun z hz ↦ by dsimp only; rw [hz]
  have hkl_meas : Measurable (fun z : RStar ↦ ENNReal.ofReal (klFun (g z).toReal)) :=
    (continuous_klFun.measurable.comp hg_meas.ennreal_toReal).ennreal_ofReal
  rw [lintegral_congr_ae hcongr]
  dsimp only [M₂]
  rw [lintegral_measureOfDensity hf₂_meas hkl_meas]
  let l : ℝ → ℝ := fun x ↦ f₁ x * Real.log (f₁ x / f₂ x)
  let h : ℝ → ℝ := l + f₂ - f₁
  have hh_eq : ∀ x, f₂ x * klFun (f₁ x / f₂ x) = h x := fun x ↦ by
    have hf₂_ne : f₂ x ≠ 0 := (hf₂_pos x).ne'
    rw [klFun_apply]
    change f₂ x * (f₁ x / f₂ x * Real.log (f₁ x / f₂ x) + 1 - f₁ x / f₂ x) =
      f₁ x * Real.log (f₁ x / f₂ x) + f₂ x - f₁ x
    field_simp [hf₂_ne]
  have hh_nn : ∀ x, 0 ≤ h x := fun x ↦ by
    rw [← hh_eq x]
    exact mul_nonneg (hf₂_pos x).le (klFun_nonneg (div_nonneg (hf₁_nn x) (hf₂_pos x).le))
  have hh_int : Integrable h := (hllr_int.add hf₂_int).sub hf₁_int
  have hint_eq : ∫ x, h x = (∫ x, f₁ x * Real.log (f₁ x / f₂ x)) + c₁ - c₂ := by
    change ∫ x, (l + f₂) x - f₁ x = _
    rw [integral_sub (hllr_int.add hf₂_int) hf₁_int]
    change (∫ x, l x + f₂ x) - ∫ x, f₁ x = _
    rw [integral_add hllr_int hf₂_int]
    linarith
  have hreal_part :
      (∫⁻ x, ENNReal.ofReal (f₂ x) * ENNReal.ofReal (klFun (g (RStar.ofReal x)).toReal)) =
        ENNReal.ofReal ((∫ x, f₁ x * Real.log (f₁ x / f₂ x)) + c₁ - c₂) := by
    have hl : (fun x ↦ ENNReal.ofReal (f₂ x) *
        ENNReal.ofReal (klFun (g (RStar.ofReal x)).toReal)) = fun x ↦ ENNReal.ofReal (h x) := by
      ext x
      dsimp [g]
      rw [ENNReal.toReal_ofReal (div_nonneg (hf₁_nn x) (hf₂_pos x).le),
        ← ENNReal.ofReal_mul (hf₂_pos x).le, hh_eq x]
    rw [hl, ← ofReal_integral_eq_lintegral_ofReal hh_int (ae_of_all _ hh_nn), hint_eq]
  have hstar_val : c₂ * klFun ((g RStar.star).toReal) = c₁ * Real.log (c₁ / c₂) + c₂ - c₁ := by
    dsimp [g]
    rw [ENNReal.toReal_ofReal (div_nonneg hc₁ hc₂), klFun_apply]
    by_cases hc₂0 : c₂ = 0
    · have hc₁0 : c₁ = 0 := le_antisymm (hc_le.trans_eq hc₂0) hc₁
      simp [hc₁0, hc₂0]
    · field_simp [hc₂0]
  have hstar_nn : 0 ≤ c₂ * klFun ((g RStar.star).toReal) :=
    mul_nonneg hc₂ (klFun_nonneg ENNReal.toReal_nonneg)
  have hstar_part : ENNReal.ofReal c₂ * ENNReal.ofReal (klFun (g RStar.star).toReal) =
      ENNReal.ofReal (c₂ * klFun ((g RStar.star).toReal)) :=
    (ENNReal.ofReal_mul hc₂).symm
  rw [hreal_part, hstar_part]
  have hreal_nn : 0 ≤ (∫ x, f₁ x * Real.log (f₁ x / f₂ x)) + c₁ - c₂ := by
    rw [← hint_eq]
    exact integral_nonneg hh_nn
  rw [← ENNReal.ofReal_add hreal_nn hstar_nn, hstar_val]
  refine ENNReal.ofReal_le_ofReal ?_
  have hlog_np : c₁ * Real.log (c₁ / c₂) ≤ 0 := by
    by_cases hc₁0 : c₁ = 0
    · simp [hc₁0]
    · have hc₁_pos : 0 < c₁ := lt_of_le_of_ne hc₁ (Ne.symm hc₁0)
      have hc₂_pos : 0 < c₂ := hc₁_pos.trans_le hc_le
      exact mul_nonpos_of_nonneg_of_nonpos hc₁
        (Real.log_nonpos (div_nonneg hc₁ hc₂) ((div_le_one hc₂_pos).mpr hc_le))
  linarith

private lemma measureReal_measureOfDensity_of_notMem_star {f : ℝ → ℝ} {c : ℝ}
    (hf_int : Integrable f) (hf_nn : ∀ x, 0 ≤ f x) {B : Set RStar} (hB : MeasurableSet B)
    (hstar : RStar.star ∉ B) :
    (measureOfDensity volume f c).real B = ∫ x in RStar.ofReal ⁻¹' B, f x := by
  have hBeq : B = RStar.ofReal '' (RStar.ofReal ⁻¹' B) := by
    ext z; cases z with
    | ofReal x => simp [RStar.ofReal_injective.eq_iff]
    | star => simp [hstar]
  have hpre_meas : MeasurableSet (RStar.ofReal ⁻¹' B) := RStar.measurable_ofReal hB
  rw [measureReal_def, hBeq, measureOfDensity_ofReal_image hpre_meas,
    Set.preimage_image_eq _ RStar.ofReal_injective,
    ← ofReal_integral_eq_lintegral_ofReal hf_int.integrableOn (ae_of_all _ hf_nn),
    ENNReal.toReal_ofReal (integral_nonneg hf_nn)]

/-- Event-wise probability difference bound for two `measureOfDensity` probability measures on
`RStar` in terms of the positive parts of `f₁ - f₂` and `f₂ - f₁` on `ℝ`. -/
lemma measureReal_measureOfDensity_sub_le {f₁ f₂ : ℝ → ℝ} {c₁ c₂ : ℝ}
    (hf₁_int : Integrable f₁) (hf₂_int : Integrable f₂)
    (hf₁_nn : ∀ x, 0 ≤ f₁ x) (hf₂_nn : ∀ x, 0 ≤ f₂ x)
    (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂)
    (htot₁ : (∫ x, f₁ x) + c₁ = 1) (htot₂ : (∫ x, f₂ x) + c₂ = 1)
    {B : Set RStar} (hB : MeasurableSet B) :
    (measureOfDensity volume f₁ c₁).real B - (measureOfDensity volume f₂ c₂).real B ≤
      max (∫ x, max (f₁ x - f₂ x) 0) (∫ x, max (f₂ x - f₁ x) 0) := by
  let M₁ := measureOfDensity volume f₁ c₁
  let M₂ := measureOfDensity volume f₂ c₂
  have : IsProbabilityMeasure M₁ := isProbabilityMeasure_measureOfDensity hf₁_int hf₁_nn hc₁ htot₁
  have : IsProbabilityMeasure M₂ := isProbabilityMeasure_measureOfDensity hf₂_int hf₂_nn hc₂ htot₂
  by_cases hstar : RStar.star ∈ B
  · have hstar_c : RStar.star ∉ Bᶜ := fun h ↦ h hstar
    have h1 : M₁.real B = 1 - M₁.real Bᶜ := by
      have hc := measureReal_compl (μ := M₁) hB
      rw [probReal_univ] at hc; linarith
    have h2 : M₂.real B = 1 - M₂.real Bᶜ := by
      have hc := measureReal_compl (μ := M₂) hB
      rw [probReal_univ] at hc; linarith
    have hsub : M₁.real B - M₂.real B =
        (∫ x in RStar.ofReal ⁻¹' Bᶜ, f₂ x) - ∫ x in RStar.ofReal ⁻¹' Bᶜ, f₁ x := by
      rw [h1, h2, measureReal_measureOfDensity_of_notMem_star hf₁_int hf₁_nn hB.compl hstar_c,
        measureReal_measureOfDensity_of_notMem_star hf₂_int hf₂_nn hB.compl hstar_c]
      ring
    have hint21 : Integrable (fun x ↦ max (f₂ x - f₁ x) 0) :=
      (hf₂_int.sub hf₁_int).sup (integrable_zero _ _ _)
    rw [hsub, ← integral_sub hf₂_int.integrableOn hf₁_int.integrableOn]
    refine le_trans ?_ (le_max_right _ _)
    calc
      ∫ x in RStar.ofReal ⁻¹' Bᶜ, (f₂ x - f₁ x)
        ≤ ∫ x in RStar.ofReal ⁻¹' Bᶜ, max (f₂ x - f₁ x) 0 :=
          integral_mono (hf₂_int.sub hf₁_int).integrableOn hint21.integrableOn
            (fun x ↦ le_max_left _ _)
      _ ≤ ∫ x, max (f₂ x - f₁ x) 0 :=
          setIntegral_le_integral hint21 (ae_of_all _ fun x ↦ le_max_right _ _)
  · have hsub : M₁.real B - M₂.real B =
        (∫ x in RStar.ofReal ⁻¹' B, f₁ x) - ∫ x in RStar.ofReal ⁻¹' B, f₂ x := by
      rw [measureReal_measureOfDensity_of_notMem_star hf₁_int hf₁_nn hB hstar,
        measureReal_measureOfDensity_of_notMem_star hf₂_int hf₂_nn hB hstar]
    have hint12 : Integrable (fun x ↦ max (f₁ x - f₂ x) 0) :=
      (hf₁_int.sub hf₂_int).sup (integrable_zero _ _ _)
    rw [hsub, ← integral_sub hf₁_int.integrableOn hf₂_int.integrableOn]
    refine le_trans ?_ (le_max_left _ _)
    calc
      ∫ x in RStar.ofReal ⁻¹' B, (f₁ x - f₂ x)
        ≤ ∫ x in RStar.ofReal ⁻¹' B, max (f₁ x - f₂ x) 0 :=
          integral_mono (hf₁_int.sub hf₂_int).integrableOn hint12.integrableOn
            (fun x ↦ le_max_left _ _)
      _ ≤ ∫ x, max (f₁ x - f₂ x) 0 :=
          setIntegral_le_integral hint12 (ae_of_all _ fun x ↦ le_max_right _ _)

/-- Product-measure Pinsker bound from a forward Kullback–Leibler upper bound `klDiv M₁ M₂ ≤ κ`. -/
lemma abs_measureReal_pi_sub_le_of_klDiv_left {α : Type*} [MeasurableSpace α]
    {M₁ M₂ : Measure α} [IsProbabilityMeasure M₁] [IsProbabilityMeasure M₂]
    (n : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) (hkl : klDiv M₁ M₂ ≤ ENNReal.ofReal κ)
    {S : Set (Fin n → α)} (hS : MeasurableSet S) :
    |(Measure.pi fun _ : Fin n ↦ M₁).real S - (Measure.pi fun _ : Fin n ↦ M₂).real S| ≤
      Real.sqrt ((n : ℝ) * κ / 2) := by
  have hpi : klDiv (Measure.pi fun _ : Fin n ↦ M₁) (Measure.pi fun _ : Fin n ↦ M₂) ≤
      ENNReal.ofReal ((n : ℝ) * κ) := by
    rw [klDiv_pi_const, Fintype.card_fin]
    calc
      (n : ℝ≥0∞) * klDiv M₁ M₂ ≤ (n : ℝ≥0∞) * ENNReal.ofReal κ := by gcongr
      _ = ENNReal.ofReal ((n : ℝ) * κ) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg n)]
  have hpin := (TauCeti.two_mul_sq_measureReal_sub_le_klDiv
    (μ := Measure.pi fun _ : Fin n ↦ M₁) (ν := Measure.pi fun _ : Fin n ↦ M₂) hS).trans hpi
  have hreal : 2 * ((Measure.pi fun _ : Fin n ↦ M₁).real S -
      (Measure.pi fun _ : Fin n ↦ M₂).real S) ^ 2 ≤ (n : ℝ) * κ :=
    (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Nat.cast_nonneg n) hκ)).mp hpin
  have hsq : |(Measure.pi fun _ : Fin n ↦ M₁).real S -
      (Measure.pi fun _ : Fin n ↦ M₂).real S| ^ 2 ≤ (n : ℝ) * κ / 2 := by
    rw [sq_abs]; linarith
  exact (Real.le_sqrt (abs_nonneg _) (div_nonneg (mul_nonneg (Nat.cast_nonneg n) hκ)
    zero_le_two)).mpr hsq

/-- Product-measure Pinsker bound from a reverse Kullback–Leibler upper bound `klDiv M₂ M₁ ≤ κ`. -/
lemma abs_measureReal_pi_sub_le_of_klDiv_right {α : Type*} [MeasurableSpace α]
    {M₁ M₂ : Measure α} [IsProbabilityMeasure M₁] [IsProbabilityMeasure M₂]
    (n : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) (hkl : klDiv M₂ M₁ ≤ ENNReal.ofReal κ)
    {S : Set (Fin n → α)} (hS : MeasurableSet S) :
    |(Measure.pi fun _ : Fin n ↦ M₁).real S - (Measure.pi fun _ : Fin n ↦ M₂).real S| ≤
      Real.sqrt ((n : ℝ) * κ / 2) := by
  rw [abs_sub_comm]
  exact abs_measureReal_pi_sub_le_of_klDiv_left n hκ hkl hS

/-- Product-measure total-variation subadditivity from a one-sample event bound `≤ δ`. -/
lemma abs_measureReal_pi_sub_le_of_event_bound {α : Type*} [MeasurableSpace α]
    {M₁ M₂ : Measure α} [IsProbabilityMeasure M₁] [IsProbabilityMeasure M₂]
    (n : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hev : ∀ B : Set α, MeasurableSet B → M₁.real B - M₂.real B ≤ δ)
    {S : Set (Fin n → α)} (hS : MeasurableSet S) :
    |(Measure.pi fun _ : Fin n ↦ M₁).real S - (Measure.pi fun _ : Fin n ↦ M₂).real S| ≤
      (n : ℝ) * δ := by
  have hetv : etvDist M₁ M₂ ≤ 2 * ENNReal.ofReal δ := by
    refine (etvDist_le_two_mul_iff (by simp)).mpr fun B hB ↦ ?_
    rw [← ofReal_measureReal (μ := M₁), ← ofReal_measureReal (μ := M₂),
      ← ENNReal.ofReal_add measureReal_nonneg hδ]
    exact ENNReal.ofReal_le_ofReal (by linarith [hev B hB])
  have htv_one : tvDist M₁ M₂ / 2 ≤ δ := by
    have h2 : tvDist M₁ M₂ ≤ 2 * δ := by
      rw [tvDist, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two] at *
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hetv).trans_eq
        (ENNReal.toReal_ofReal (mul_nonneg zero_le_two hδ))
    linarith
  let μ₁ := Measure.pi fun _ : Fin n ↦ M₁
  let μ₂ := Measure.pi fun _ : Fin n ↦ M₂
  have htv_pi : tvDist μ₁ μ₂ / 2 ≤ (n : ℝ) * δ := by
    calc
      tvDist μ₁ μ₂ / 2 ≤ ∑ _i : Fin n, tvDist M₁ M₂ / 2 := tvDist_pi_div_two_le _ _
      _ ≤ ∑ _i : Fin n, δ := Finset.sum_le_sum fun _ _ ↦ htv_one
      _ = (n : ℝ) * δ := by simp
  have hhalf_le : ∀ {A : Set (Fin n → α)}, MeasurableSet A →
      μ₁.real A - μ₂.real A ≤ tvDist μ₁ μ₂ / 2 := fun {A} hA ↦ by
    have h2eq : etvDist μ₁ μ₂ ≤ 2 * ENNReal.ofReal (tvDist μ₁ μ₂ / 2) := by
      rw [← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two,
        mul_div_cancel₀ _ two_ne_zero, tvDist, ENNReal.ofReal_toReal (etvDist_ne_top μ₁ μ₂)]
    have hA_le := (etvDist_le_two_mul_iff (by simp)).mp h2eq A hA
    have hreal := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ₂ A,
      ENNReal.ofReal_ne_top⟩) hA_le
    rw [ENNReal.toReal_add (measure_ne_top μ₂ A) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal (div_nonneg tvDist_nonneg zero_le_two)] at hreal
    change μ₁.real A ≤ μ₂.real A + tvDist μ₁ μ₂ / 2 at hreal
    linarith
  have hpos := hhalf_le hS
  have hneg : μ₂.real S - μ₁.real S ≤ tvDist μ₁ μ₂ / 2 := by
    have hc := hhalf_le hS.compl
    rw [measureReal_compl hS, measureReal_compl hS, probReal_univ, probReal_univ] at hc
    linarith
  exact (abs_sub_le_iff.mpr ⟨hpos, hneg⟩).trans htv_pi

/-- Reusable two-hypothesis testing lower bound on the probability that a randomized confidence
interval has length at least `r`. -/
lemma randCI_lenGe_of_two_hypotheses {n : ℕ} (ci : RandConfidenceInterval n)
    {θ₁ θ₂ r α₁ α₂ δ : ℝ} (hsep : r ≤ |θ₂ - θ₁|) (hα₁ : 0 ≤ α₁) (hα₂ : 0 ≤ α₂)
    {M₁ M₂ : Measure RStar} [IsProbabilityMeasure M₁] [IsProbabilityMeasure M₂]
    (hcov₁ : ci.jointMeasure M₁ {p | θ₁ ∉ ci.set p.1 p.2} ≤ ENNReal.ofReal α₁)
    (hcov₂ : ci.jointMeasure M₂ {p | θ₂ ∉ ci.set p.1 p.2} ≤ ENNReal.ofReal α₂)
    (htv : ∀ S : Set (Fin n → RStar), MeasurableSet S →
      |(Measure.pi fun _ : Fin n ↦ M₁).real S - (Measure.pi fun _ : Fin n ↦ M₂).real S| ≤ δ) :
    1 - α₁ - α₂ - δ ≤ (ci.jointMeasure M₂).real {p | ENNReal.ofReal r ≤ ci.length p.1 p.2} := by
  have : IsProbabilityMeasure (ci.jointMeasure M₁) := by
    rw [RandConfidenceInterval.jointMeasure_def]; infer_instance
  have : IsProbabilityMeasure (ci.jointMeasure M₂) := by
    rw [RandConfidenceInterval.jointMeasure_def]; infer_instance
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (htv ∅ MeasurableSet.empty)
  let E₀ : Set (ci.Aux × (Fin n → RStar)) := {p | θ₁ ∉ ci.set p.1 p.2}
  let E₂ : Set (ci.Aux × (Fin n → RStar)) := {p | θ₂ ∉ ci.set p.1 p.2}
  let EL : Set (ci.Aux × (Fin n → RStar)) := {p | ENNReal.ofReal r ≤ ci.length p.1 p.2}
  have hE₀_M₁ : (ci.jointMeasure M₁).real E₀ ≤ α₁ :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcov₁).trans_eq (ENNReal.toReal_ofReal hα₁)
  have hE₂_M₂ : (ci.jointMeasure M₂).real E₂ ≤ α₂ :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top hcov₂).trans_eq (ENNReal.toReal_ofReal hα₂)
  have hE₀_diff : ci.jointMeasure M₂ E₀ ≤ ci.jointMeasure M₁ E₀ + ENNReal.ofReal δ := by
    rw [ci.miscovProb_eq_lintegral M₂ θ₁, ci.miscovProb_eq_lintegral M₁ θ₁]
    have hpt : ∀ ω : ci.Aux,
        (Measure.pi fun _ : Fin n ↦ M₂) {z | θ₁ ∉ (ci.slice ω).set z} ≤
          (Measure.pi fun _ : Fin n ↦ M₁) {z | θ₁ ∉ (ci.slice ω).set z} + ENNReal.ofReal δ := by
      intro ω
      have hm : MeasurableSet {z : Fin n → RStar | θ₁ ∉ (ci.slice ω).set z} :=
        (ci.slice ω).measurableSet_not_mem θ₁
      have hd := (abs_sub_le_iff.mp (htv _ hm)).2
      rw [← ofReal_measureReal (μ := Measure.pi fun _ : Fin n ↦ M₂),
        ← ofReal_measureReal (μ := Measure.pi fun _ : Fin n ↦ M₁),
        ← ENNReal.ofReal_add measureReal_nonneg hδ0]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    calc
      ∫⁻ ω, (Measure.pi fun _ : Fin n ↦ M₂) {z | θ₁ ∉ (ci.slice ω).set z} ∂ci.auxMeasure
        ≤ ∫⁻ ω, ((Measure.pi fun _ : Fin n ↦ M₁) {z | θ₁ ∉ (ci.slice ω).set z} +
            ENNReal.ofReal δ) ∂ci.auxMeasure := lintegral_mono hpt
      _ = (∫⁻ ω, (Measure.pi fun _ : Fin n ↦ M₁) {z | θ₁ ∉ (ci.slice ω).set z} ∂ci.auxMeasure) +
            ENNReal.ofReal δ := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
  have hE₀_M₂ : (ci.jointMeasure M₂).real E₀ ≤ α₁ + δ := by
    have hr := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr
      ⟨measure_ne_top _ _, ENNReal.ofReal_ne_top⟩) hE₀_diff
    rw [ENNReal.toReal_add (measure_ne_top _ _) ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hδ0] at hr
    change (ci.jointMeasure M₂).real E₀ ≤ (ci.jointMeasure M₁).real E₀ + δ at hr
    linarith
  have hcover : (Set.univ : Set (ci.Aux × (Fin n → RStar))) ⊆ E₀ ∪ E₂ ∪ EL := by
    rintro ⟨ω, z⟩ -
    by_cases h1 : θ₁ ∈ ci.set ω z
    · by_cases h2 : θ₂ ∈ ci.set ω z
      · right
        change ENNReal.ofReal r ≤ ci.length ω z
        rw [RandConfidenceInterval.length_def]
        rw [RandConfidenceInterval.set_def] at h1 h2
        exact (ENNReal.ofReal_le_ofReal hsep).trans (le_intervalLength_of_mem h2 h1)
      · exact Or.inl (Or.inr h2)
    · exact Or.inl (Or.inl h1)
  have hsub1 := measureReal_mono (μ := ci.jointMeasure M₂) hcover
  have hsub2 := measureReal_union_le (μ := ci.jointMeasure M₂) (E₀ ∪ E₂) EL
  have hsub3 := measureReal_union_le (μ := ci.jointMeasure M₂) E₀ E₂
  rw [probReal_univ] at hsub1
  linarith

/-- Two-hypothesis testing lower bound on `minimaxLengthGaussianRand` over
`ciClassGaussianRand n α S E`. -/
lemma le_minimaxLengthGaussianRand_of_two_hypotheses {n : ℕ} {α r₀ δ : ℝ}
    (hr₀ : 0 < r₀) (hα0 : 0 < α) {S : Set ℝ} {E : Set (ℝ × ℝ)}
    {θ₁ θ₂ σ₁ σ ε₁' ε₂' ε₁ ε₂ : ℝ} (hsep : r₀ ≤ |θ₂ - θ₁|)
    (hσ₁ : σ₁ ∈ S) (hσ : σ ∈ S) (hε' : (ε₁', ε₂') ∈ E) (hε : (ε₁, ε₂) ∈ E)
    {M₁ M₂ : Measure RStar}
    (hM₁ : M₁ ∈ realisableModel (normalDist θ₁ σ₁) ε₁' ε₂')
    (hM₂ : M₂ ∈ realisableModel (normalDist θ₂ σ) ε₁ ε₂)
    (hgap : α < 1 - 2 * α - δ)
    (htv : ∀ B : Set (Fin n → RStar), MeasurableSet B →
      |(Measure.pi fun _ : Fin n ↦ M₁).real B - (Measure.pi fun _ : Fin n ↦ M₂).real B| ≤ δ) :
    ENNReal.ofReal r₀ ≤
      minimaxLengthGaussianRand n α (ciClassGaussianRand n α S E) σ ε₁ ε₂ := by
  have : IsProbabilityMeasure M₁ := realisableModel.isProbabilityMeasure hM₁
  have : IsProbabilityMeasure M₂ := realisableModel.isProbabilityMeasure hM₂
  have hδ0 : 0 ≤ δ := (abs_nonneg _).trans (htv ∅ MeasurableSet.empty)
  have hα1 : α ≤ 1 := by linarith
  rw [minimaxLengthGaussianRand_def]
  refine le_iInf₂ fun r ⟨hr, hinf⟩ ↦ ?_
  by_contra hlt
  push Not at hlt
  have hrr₀ : r ≤ r₀ := (ENNReal.ofReal_lt_ofReal_iff hr₀).mp hlt |>.le
  have hci_lb : ENNReal.ofReal (1 - 2 * α - δ) ≤
      ⨅ ci ∈ ciClassGaussianRand n α S E, ⨆ θ : ℝ, ⨆ M ∈ realisableModel (normalDist θ σ) ε₁ ε₂,
        ci.jointMeasure M {p | ENNReal.ofReal r ≤ ci.length p.1 p.2} := by
    refine le_iInf₂ fun ci hci ↦ ?_
    have : IsProbabilityMeasure (ci.jointMeasure M₂) := by
      rw [RandConfidenceInterval.jointMeasure_def]; infer_instance
    rw [mem_ciClassGaussianRand_iff] at hci
    have hmiscov : ∀ {θ' σ' εa εb : ℝ} {M' : Measure RStar}, [IsProbabilityMeasure M'] →
        σ' ∈ S → (εa, εb) ∈ E → M' ∈ realisableModel (normalDist θ' σ') εa εb →
        ci.jointMeasure M' {p | θ' ∉ ci.set p.1 p.2} ≤ ENNReal.ofReal α := by
      intro θ' σ' εa εb M' _ hσ' hεab hM'
      have : IsProbabilityMeasure (ci.jointMeasure M') := by
        rw [RandConfidenceInterval.jointMeasure_def]; infer_instance
      have hcov := hci θ' σ' hσ' εa εb hεab M' hM'
      have hcompl : {p : ci.Aux × (Fin n → RStar) | θ' ∉ ci.set p.1 p.2} =
          {p | θ' ∈ ci.set p.1 p.2}ᶜ := rfl
      rw [hcompl, prob_compl_eq_one_sub (ci.measurableSet_mem_prod θ')]
      exact (tsub_le_tsub_left hcov 1).trans_eq
        (by rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 (sub_nonneg.mpr hα1), sub_sub_cancel])
    have hlen := randCI_lenGe_of_two_hypotheses ci (hrr₀.trans hsep) hα0.le hα0.le
      (hmiscov hσ₁ hε' hM₁) (hmiscov hσ hε hM₂) htv
    have hlen_enn : ENNReal.ofReal (1 - 2 * α - δ) ≤
        ci.jointMeasure M₂ {p | ENNReal.ofReal r ≤ ci.length p.1 p.2} := by
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (by linarith)
    exact hlen_enn.trans (le_iSup_of_le θ₂ (le_iSup₂_of_le M₂ hM₂ le_rfl))
  have hcontra := hci_lb.trans hinf
  have hstrict : ENNReal.ofReal α < ENNReal.ofReal (1 - 2 * α - δ) :=
    ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr hgap
  exact (hcontra.trans_lt hstrict).false

/-- Symmetric two-hypothesis testing lower bound on `minimaxEstQuantile` for point estimation. -/
lemma le_minimaxEstQuantile_of_two_hypotheses {n : ℕ} {a α σ ε₁ ε₂ δ : ℝ}
    (ha : 0 < a) (hα0 : 0 < α)
    {M₁ M₂ : Measure RStar}
    (hM₁ : M₁ ∈ realisableModel (normalDist (-a) σ) ε₁ ε₂)
    (hM₂ : M₂ ∈ realisableModel (normalDist a σ) ε₁ ε₂)
    (hgap : 2 * α < 1 - δ)
    (htv : ∀ B : Set (Fin n → RStar), MeasurableSet B →
      |(Measure.pi fun _ : Fin n ↦ M₁).real B - (Measure.pi fun _ : Fin n ↦ M₂).real B| ≤ δ) :
    ENNReal.ofReal a ≤ minimaxEstQuantile n α σ ε₁ ε₂ := by
  have : IsProbabilityMeasure M₁ := realisableModel.isProbabilityMeasure hM₁
  have : IsProbabilityMeasure M₂ := realisableModel.isProbabilityMeasure hM₂
  rw [minimaxEstQuantile_def]
  refine le_iInf₂ fun r ⟨_, hinf⟩ ↦ ?_
  by_contra hlt
  push Not at hlt
  have hra : r < a := (ENNReal.ofReal_lt_ofReal_iff ha).mp hlt
  have hest_lb : ENNReal.ofReal ((1 - δ) / 2) ≤
      ⨅ θHat : PointEstimator n, ⨆ θ : ℝ, ⨆ M ∈ realisableModel (normalDist θ σ) ε₁ ε₂,
        (Measure.pi fun _ : Fin n ↦ M) {z | r < |θHat.est z - θ|} := by
    refine le_iInf fun θHat ↦ ?_
    let E₀ : Set (Fin n → RStar) := {z | 0 ≤ θHat.est z}
    have hE₀_meas : MeasurableSet E₀ := θHat.measurable_est measurableSet_Ici
    have hsub₁ : E₀ ⊆ {z | r < |θHat.est z - (-a)|} := fun z hz ↦ by
      change 0 ≤ θHat.est z at hz
      change r < |θHat.est z - (-a)|
      rw [sub_neg_eq_add, abs_of_pos (by linarith)]
      linarith
    have hsub₂ : E₀ᶜ ⊆ {z | r < |θHat.est z - a|} := fun z hz ↦ by
      change ¬ 0 ≤ θHat.est z at hz
      push Not at hz
      change r < |θHat.est z - a|
      rw [abs_of_neg (by linarith)]
      linarith
    let μ₁ := Measure.pi fun _ : Fin n ↦ M₁
    let μ₂ := Measure.pi fun _ : Fin n ↦ M₂
    have hsum : 1 - δ ≤ μ₁.real {z | r < |θHat.est z - (-a)|} +
        μ₂.real {z | r < |θHat.est z - a|} := by
      have h1 : μ₁.real E₀ ≤ μ₁.real {z | r < |θHat.est z - (-a)|} := measureReal_mono hsub₁
      have h2 : 1 - μ₂.real E₀ ≤ μ₂.real {z | r < |θHat.est z - a|} := by
        have hc : μ₂.real E₀ᶜ = 1 - μ₂.real E₀ := by
          rw [measureReal_compl hE₀_meas, probReal_univ]
        rw [← hc]
        exact measureReal_mono hsub₂
      have hd := (abs_sub_le_iff.mp (htv E₀ hE₀_meas)).2
      linarith
    rcases le_total (μ₁.real {z | r < |θHat.est z - (-a)|})
        (μ₂.real {z | r < |θHat.est z - a|}) with hle | hle
    · have hge : (1 - δ) / 2 ≤ μ₂.real {z | r < |θHat.est z - a|} := by linarith
      refine (ENNReal.ofReal_le_ofReal hge).trans ?_
      rw [ofReal_measureReal]
      exact le_iSup_of_le a (le_iSup₂_of_le M₂ hM₂ le_rfl)
    · have hge : (1 - δ) / 2 ≤ μ₁.real {z | r < |θHat.est z - (-a)|} := by linarith
      refine (ENNReal.ofReal_le_ofReal hge).trans ?_
      rw [ofReal_measureReal]
      exact le_iSup_of_le (-a) (le_iSup₂_of_le M₁ hM₁ le_rfl)
  have hcontra := hest_lb.trans hinf
  have hstrict : ENNReal.ofReal α < ENNReal.ofReal ((1 - δ) / 2) :=
    ENNReal.ofReal_lt_ofReal_iff (by linarith) |>.mpr (by linarith)
  exact (hcontra.trans_lt hstrict).false

end TestingInfrastructure

/-! ### Gaussian Density, Ramp Integral, and MCAR KL Helpers -/

section GaussianHelpers

/-- Location-scale identity expressing `gaussianPDFReal θ ⟨σ ^ 2, _⟩ x` via
`gaussianPDFReal 0 1`. -/
lemma gaussianPDFReal_scale_eq (θ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    gaussianPDFReal θ ⟨σ ^ 2, sq_nonneg σ⟩ x = gaussianPDFReal 0 1 ((x - θ) / σ) / σ := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  change gaussianPDFReal θ v x = gaussianPDFReal 0 1 ((x - θ) / σ) / σ
  rw [TauCeti.Probability.gaussianPDFReal_eq_gaussianPDFReal_zero_one]
  have hsq : Real.sqrt (v : ℝ) = σ := Real.sqrt_sq hσ.le
  rw [hsq]

/-- Exact log-likelihood ratio between two equal-variance normal densities on `ℝ`. -/
lemma log_div_gaussianPDFReal (θ₁ θ₂ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    Real.log (gaussianPDFReal θ₁ ⟨σ ^ 2, sq_nonneg σ⟩ x /
      gaussianPDFReal θ₂ ⟨σ ^ 2, sq_nonneg σ⟩ x) =
      ((θ₁ - θ₂) * (2 * x - θ₁ - θ₂)) / (2 * σ ^ 2) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv_eq : (v : ℝ) = σ ^ 2 := rfl
  have hv_pos : 0 < (v : ℝ) := hv_eq ▸ sq_pos_of_pos hσ
  have hc_pos : 0 < (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ := by positivity
  change Real.log (gaussianPDFReal θ₁ v x / gaussianPDFReal θ₂ v x) = _
  rw [gaussianPDFReal_def, gaussianPDFReal_def, mul_div_mul_left _ _ hc_pos.ne',
    ← Real.exp_sub, Real.log_exp, hv_eq]
  field_simp [hσ.ne']
  ring

/-- Exponential density-ratio identity between two equal-variance normal densities on `ℝ`. -/
lemma gaussianPDFReal_div_eq_exp (θ₁ θ₂ : ℝ) {σ : ℝ} (hσ : 0 < σ) (x : ℝ) :
    gaussianPDFReal θ₁ ⟨σ ^ 2, sq_nonneg σ⟩ x =
      gaussianPDFReal θ₂ ⟨σ ^ 2, sq_nonneg σ⟩ x *
        Real.exp (((θ₁ - θ₂) * (2 * x - θ₁ - θ₂)) / (2 * σ ^ 2)) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (pow_ne_zero 2 hσ.ne')
  have hpos₂ : 0 < gaussianPDFReal θ₂ v x := gaussianPDFReal_pos θ₂ v x hv
  have hpos₁ : 0 < gaussianPDFReal θ₁ v x := gaussianPDFReal_pos θ₁ v x hv
  change gaussianPDFReal θ₁ v x = gaussianPDFReal θ₂ v x * _
  rw [← log_div_gaussianPDFReal θ₁ θ₂ hσ x]
  change gaussianPDFReal θ₁ v x =
    gaussianPDFReal θ₂ v x * Real.exp (Real.log (gaussianPDFReal θ₁ v x / gaussianPDFReal θ₂ v x))
  rw [Real.exp_log (div_pos hpos₁ hpos₂), mul_div_cancel₀ _ hpos₂.ne']

/-- Integrability under affine location-scale change of variables `x ↦ (x - θ) / σ`. -/
lemma integrable_scale_shift {h : ℝ → ℝ} (hh : Integrable h) (θ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Integrable (fun x ↦ h ((x - θ) / σ) / σ) :=
  ((hh.comp_div hσ.ne').comp_sub_right θ).div_const σ

/-- Lebesgue integral invariance under location-scale transformation `x ↦ (x - θ) / σ`. -/
lemma integral_scale_shift (h : ℝ → ℝ) (θ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x, h ((x - θ) / σ) / σ = ∫ z, h z := by
  rw [integral_div]
  have hsub : (∫ x, h ((x - θ) / σ)) = ∫ y, h (y / σ) :=
    integral_sub_right_eq_self (fun y ↦ h (y / σ)) θ
  rw [hsub, Measure.integral_comp_div h σ, abs_of_pos hσ, smul_eq_mul,
    mul_div_cancel_left₀ _ hσ.ne']

/-- Integrability of `z ↦ z * gaussianPDFReal 0 1 z` on `ℝ`. -/
lemma integrable_id_mul_gaussianPDFReal :
    Integrable (fun z : ℝ ↦ z * gaussianPDFReal 0 1 z) := by
  have h := (TauCeti.Probability.integrable_gaussianReal_iff_integrable_gaussianPDFReal_smul
    (μ := 0) (v := 1) one_ne_zero (g := id)).mp ((memLp_id_gaussianReal 1).integrable le_rfl)
  simpa [smul_eq_mul, mul_comm] using h

/-- First moment `∫ z, z * gaussianPDFReal 0 1 z = 0` of the standard Gaussian density. -/
lemma integral_id_mul_gaussianPDFReal :
    ∫ z : ℝ, z * gaussianPDFReal 0 1 z = 0 := by
  let k : ℝ → ℝ := fun z ↦ z * gaussianPDFReal 0 1 z
  have hneg : ∀ z, k (-z) = -k z := fun z ↦ by
    dsimp [k]
    rw [TauCeti.Probability.gaussianPDFReal_zero_neg]
    ring
  have heq : ∫ z, k (-z) = ∫ z, k z := integral_neg_eq_self k volume
  simp only [hneg, integral_neg] at heq
  linarith

/-- Integrability of the Gaussian ramp `z ↦ max (z - u) 0 * gaussianPDFReal 0 1 z`. -/
lemma integrable_ramp_mul_gaussianPDFReal (u : ℝ) :
    Integrable (fun z : ℝ ↦ max (z - u) 0 * gaussianPDFReal 0 1 z) := by
  have hlin : Integrable (fun z : ℝ ↦ (z - u) * gaussianPDFReal 0 1 z) := by
    have heq : (fun z : ℝ ↦ (z - u) * gaussianPDFReal 0 1 z) =
        fun z ↦ z * gaussianPDFReal 0 1 z - u * gaussianPDFReal 0 1 z := by ext z; ring
    rw [heq]
    exact integrable_id_mul_gaussianPDFReal.sub ((integrable_gaussianPDFReal 0 1).const_mul u)
  have hmax : (fun z : ℝ ↦ max (z - u) 0 * gaussianPDFReal 0 1 z) =
      fun z ↦ max ((z - u) * gaussianPDFReal 0 1 z) 0 := by
    ext z
    rw [max_mul_of_nonneg _ _ (gaussianPDFReal_nonneg 0 1 z), zero_mul]
  rw [hmax]
  exact hlin.sup (integrable_zero _ _ _)

/-- Upper bound `∫ (max (z - u) 0 - max (z - (u + δ)) 0) φ(z) dz ≤ δ * gaussianQ u` for `0 ≤ δ`. -/
lemma ramp_diff_gaussian_le (u : ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    ∫ z : ℝ, (max (z - u) 0 - max (z - (u + δ)) 0) * gaussianPDFReal 0 1 z ≤
      δ * gaussianQ u := by
  have hint_lhs : Integrable (fun z : ℝ ↦
      (max (z - u) 0 - max (z - (u + δ)) 0) * gaussianPDFReal 0 1 z) := by
    have heq : (fun z : ℝ ↦ (max (z - u) 0 - max (z - (u + δ)) 0) * gaussianPDFReal 0 1 z) =
        fun z ↦ max (z - u) 0 * gaussianPDFReal 0 1 z -
          max (z - (u + δ)) 0 * gaussianPDFReal 0 1 z := by ext z; ring
    rw [heq]
    exact (integrable_ramp_mul_gaussianPDFReal u).sub
      (integrable_ramp_mul_gaussianPDFReal (u + δ))
  have hint_rhs : Integrable ((Set.Ioi u).indicator fun z ↦ δ * gaussianPDFReal 0 1 z) :=
    ((integrable_gaussianPDFReal 0 1).const_mul δ).integrableOn.integrable_indicator
      measurableSet_Ioi
  have hpt : ∀ z : ℝ, (max (z - u) 0 - max (z - (u + δ)) 0) * gaussianPDFReal 0 1 z ≤
      (Set.Ioi u).indicator (fun z ↦ δ * gaussianPDFReal 0 1 z) z := fun z ↦ by
    by_cases hz : u < z
    · rw [Set.indicator_of_mem hz, max_eq_left (by linarith : 0 ≤ z - u)]
      have hle' : (z - u) - max (z - (u + δ)) 0 ≤ δ := by
        linarith [le_max_left (z - (u + δ)) 0]
      exact mul_le_mul_of_nonneg_right hle' (gaussianPDFReal_nonneg 0 1 z)
    · have hzu : z ≤ u := not_lt.mp hz
      rw [Set.indicator_of_notMem hz, max_eq_right (by linarith), max_eq_right (by linarith)]
      simp
  calc
    ∫ z, (max (z - u) 0 - max (z - (u + δ)) 0) * gaussianPDFReal 0 1 z
      ≤ ∫ z, (Set.Ioi u).indicator (fun z ↦ δ * gaussianPDFReal 0 1 z) z :=
        integral_mono hint_lhs hint_rhs hpt
    _ = ∫ z in Set.Ioi u, δ * gaussianPDFReal 0 1 z := integral_indicator measurableSet_Ioi
    _ = δ * ∫ z in Set.Ioi u, gaussianPDFReal 0 1 z := integral_const_mul δ _
    _ = δ * gaussianQ u := by
        rw [TauCeti.Probability.integral_Ioi_gaussianPDFReal_eq_cdf 0 one_ne_zero u]
        simp [gaussianQ_eq_cdf_neg]

/-- Kullback–Leibler divergence bound `(1 - c) * 2 * a^2 / σ^2` between symmetric MCAR Gaussian
laws with missingness fraction `c ∈ [0, 1)`. -/
lemma mcar_klDiv_le {a σ c : ℝ} (hσ : 0 < σ) (hc0 : 0 ≤ c) (hc1 : c < 1) :
    klDiv
      (measureOfDensity volume
        (fun x ↦ (1 - c) * gaussianPDFReal (-a) ⟨σ ^ 2, sq_nonneg σ⟩ x) c)
      (measureOfDensity volume
        (fun x ↦ (1 - c) * gaussianPDFReal a ⟨σ ^ 2, sq_nonneg σ⟩ x) c) ≤
      ENNReal.ofReal ((1 - c) * 2 * a ^ 2 / σ ^ 2) := by
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (pow_ne_zero 2 hσ.ne')
  have h1c_pos : 0 < 1 - c := sub_pos.mpr hc1
  let f₁ : ℝ → ℝ := fun x ↦ (1 - c) * gaussianPDFReal (-a) v x
  let f₂ : ℝ → ℝ := fun x ↦ (1 - c) * gaussianPDFReal a v x
  have hf₁_int : Integrable f₁ := (integrable_gaussianPDFReal (-a) v).const_mul (1 - c)
  have hf₂_int : Integrable f₂ := (integrable_gaussianPDFReal a v).const_mul (1 - c)
  have htot₁ : (∫ x, f₁ x) + c = 1 := by
    dsimp [f₁]
    rw [integral_const_mul, integral_gaussianPDFReal_eq_one (-a) hv, mul_one, sub_add_cancel]
  have htot₂ : (∫ x, f₂ x) + c = 1 := by
    dsimp [f₂]
    rw [integral_const_mul, integral_gaussianPDFReal_eq_one a hv, mul_one, sub_add_cancel]
  let h₀ : ℝ → ℝ := fun z ↦
    (1 - c) * (-(2 * a / σ) * z + 2 * a ^ 2 / σ ^ 2) * gaussianPDFReal 0 1 z
  have hh₀_eq : h₀ = fun z ↦
      -((1 - c) * (2 * a / σ)) * (z * gaussianPDFReal 0 1 z) +
        ((1 - c) * 2 * a ^ 2 / σ ^ 2) * gaussianPDFReal 0 1 z := by ext z; dsimp [h₀]; ring
  have hh₀_int : Integrable h₀ := by
    rw [hh₀_eq]
    exact (integrable_id_mul_gaussianPDFReal.const_mul _).add
      ((integrable_gaussianPDFReal 0 1).const_mul _)
  have hllr_eq : (fun x ↦ f₁ x * Real.log (f₁ x / f₂ x)) =
      fun x ↦ h₀ ((x - (-a)) / σ) / σ := by
    ext x
    dsimp [f₁, f₂, h₀]
    rw [mul_div_mul_left _ _ h1c_pos.ne', log_div_gaussianPDFReal (-a) a hσ x,
      gaussianPDFReal_scale_eq (-a) hσ x]
    field_simp [hσ.ne']
    ring
  have hllr_int : Integrable (fun x ↦ f₁ x * Real.log (f₁ x / f₂ x)) := by
    rw [hllr_eq]
    exact integrable_scale_shift hh₀_int (-a) hσ
  have hint_val : ∫ x, f₁ x * Real.log (f₁ x / f₂ x) = (1 - c) * 2 * a ^ 2 / σ ^ 2 := by
    rw [hllr_eq, integral_scale_shift h₀ (-a) hσ, hh₀_eq,
      integral_add (integrable_id_mul_gaussianPDFReal.const_mul _)
        ((integrable_gaussianPDFReal 0 1).const_mul _),
      integral_const_mul, integral_id_mul_gaussianPDFReal, mul_zero, zero_add,
      integral_const_mul, integral_gaussianPDFReal_eq_one 0 one_ne_zero, mul_one]
  change klDiv (measureOfDensity volume f₁ c) (measureOfDensity volume f₂ c) ≤ _
  refine (klDiv_measureOfDensity_le ((measurable_gaussianPDFReal (-a) v).const_mul _)
    ((measurable_gaussianPDFReal a v).const_mul _) hf₁_int hf₂_int
    (fun x ↦ mul_nonneg h1c_pos.le (gaussianPDFReal_nonneg _ _ _))
    (fun x ↦ mul_pos h1c_pos (gaussianPDFReal_pos a v x hv))
    hc0 le_rfl htot₁ htot₂ hllr_int).trans_eq ?_
  rw [hint_val]

/-- Parametric MCAR lower bound `σ / (8 * √n)` on `minimaxLengthGaussianRand` whenever
`ε₁ + ε₂ < 1` and `α ∈ (0, 1 / 4]`. -/
lemma mcar_ci_lb_of_lt_one {n : ℕ} (hn : 1 ≤ n) {σ ε₁ ε₂ α : ℝ} {S : Set ℝ} {E : Set (ℝ × ℝ)}
    (hσ : 0 < σ) (hσS : σ ∈ S) (hεE : (ε₁, ε₂) ∈ E)
    (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (h12 : ε₁ + ε₂ < 1)
    (hα0 : 0 < α) (hα1 : α ≤ 1 / 4) :
    ENNReal.ofReal (σ / (8 * Real.sqrt n)) ≤
      minimaxLengthGaussianRand n α (ciClassGaussianRand n α S E) σ ε₁ ε₂ := by
  have hn_pos : (0 : ℝ) < n := by positivity
  let a := σ / (16 * Real.sqrt n)
  have ha_pos : 0 < a := by dsimp [a]; positivity
  let c := ε₁ + ε₂
  have hc0 : 0 ≤ c := add_nonneg hε₁ hε₂
  have h1c : 0 < 1 - c := sub_pos.mpr h12
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (pow_ne_zero 2 hσ.ne')
  let M₁ := measureOfDensity volume (fun x ↦ (1 - c) * gaussianPDFReal (-a) v x) c
  let M₂ := measureOfDensity volume (fun x ↦ (1 - c) * gaussianPDFReal a v x) c
  have hM₁ : M₁ ∈ realisableModel (normalDist (-a) σ) ε₁ ε₂ := by
    refine mem_realisableModel_normalDist_of_density hσ
      ((integrable_gaussianPDFReal (-a) v).const_mul _)
      (fun x ↦ mul_nonneg h1c.le (gaussianPDFReal_nonneg _ _ _)) hc0 ?_ hε₁ hε₂ h12.le fun x ↦
      ⟨mul_le_mul_of_nonneg_right (by dsimp [c]; linarith) (gaussianPDFReal_nonneg _ _ _),
        mul_le_mul_of_nonneg_right (by dsimp [c]; linarith) (gaussianPDFReal_nonneg _ _ _)⟩
    rw [integral_const_mul, integral_gaussianPDFReal_eq_one (-a) hv, mul_one, sub_add_cancel]
  have hM₂ : M₂ ∈ realisableModel (normalDist a σ) ε₁ ε₂ := by
    refine mem_realisableModel_normalDist_of_density hσ
      ((integrable_gaussianPDFReal a v).const_mul _)
      (fun x ↦ mul_nonneg h1c.le (gaussianPDFReal_nonneg _ _ _)) hc0 ?_ hε₁ hε₂ h12.le fun x ↦
      ⟨mul_le_mul_of_nonneg_right (by dsimp [c]; linarith) (gaussianPDFReal_nonneg _ _ _),
        mul_le_mul_of_nonneg_right (by dsimp [c]; linarith) (gaussianPDFReal_nonneg _ _ _)⟩
    rw [integral_const_mul, integral_gaussianPDFReal_eq_one a hv, mul_one, sub_add_cancel]
  have : IsProbabilityMeasure M₁ := realisableModel.isProbabilityMeasure hM₁
  have : IsProbabilityMeasure M₂ := realisableModel.isProbabilityMeasure hM₂
  have hkl : klDiv M₁ M₂ ≤ ENNReal.ofReal (1 / (128 * (n : ℝ))) := by
    refine (mcar_klDiv_le hσ hc0 h12).trans (ENNReal.ofReal_le_ofReal ?_)
    have hle1 : (1 - c) * 2 * a ^ 2 / σ ^ 2 ≤ 2 * a ^ 2 / σ ^ 2 := by
      have h1c_le : 1 - c ≤ 1 := by dsimp [c]; linarith
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg a)) (sq_nonneg σ)
    refine hle1.trans_eq ?_
    dsimp [a]
    have hsq_ne : Real.sqrt (n : ℝ) ≠ 0 := by positivity
    field_simp [hσ.ne', hsq_ne, hn_pos.ne']
    rw [Real.sq_sqrt hn_pos.le]
    ring
  have h2a_eq : σ / (8 * Real.sqrt n) = 2 * a := by dsimp [a]; ring
  rw [h2a_eq]
  refine le_minimaxLengthGaussianRand_of_two_hypotheses (by positivity) hα0
    (by rw [sub_neg_eq_add, ← two_mul]; exact le_abs_self _)
    hσS hσS hεE hεE hM₁ hM₂ (δ := 1 / 16) (by linarith) fun B hB ↦ ?_
  refine (abs_measureReal_pi_sub_le_of_klDiv_left n (by positivity) hkl hB).trans_eq ?_
  have heq : (n : ℝ) * (1 / (128 * (n : ℝ))) / 2 = (1 / 16 : ℝ) ^ 2 := by
    field_simp [hn_pos.ne']; norm_num
  rw [heq, Real.sqrt_sq (by norm_num)]

/-- Sharp logarithmic inequality `(1 - x) * (log (1 / (1 - x)))^2 ≤ x^2` for `x ∈ [0, 1)`. -/
lemma one_sub_mul_sq_log_inv_le_sq {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    (1 - x) * (Real.log (1 / (1 - x))) ^ 2 ≤ x ^ 2 := by
  have h1x : 0 < 1 - x := sub_pos.mpr hx1
  let t : ℝ := Real.log (1 / (1 - x))
  have ht0 : 0 ≤ t := Real.log_nonneg (by rw [le_div_iff₀ h1x]; linarith)
  let s : ℝ := t / 2
  have hs0 : 0 ≤ s := div_nonneg ht0 zero_le_two
  let g : ℝ → ℝ := fun y ↦ Real.exp y - Real.exp (-y) - 2 * y
  have hg_deriv : ∀ y : ℝ, HasDerivAt g (Real.exp y + Real.exp (-y) - 2) y := fun y ↦ by
    have h1 := (Real.hasDerivAt_exp (-y)).comp y (hasDerivAt_id y).neg
    have h2 : HasDerivAt (fun y : ℝ ↦ 2 * y) 2 y := by simpa using (hasDerivAt_id y).const_mul 2
    exact (((Real.hasDerivAt_exp y).sub h1).sub h2).congr_deriv (by ring)
  have hg_mono : MonotoneOn g (Set.Icc 0 s) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 s)
      (fun y _ ↦ (hg_deriv y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hg_deriv y).differentiableAt.differentiableWithinAt) ?_
    intro y _
    rw [(hg_deriv y).deriv]
    have hsq : (Real.exp (y / 2) - Real.exp (-(y / 2))) ^ 2 =
        Real.exp y + Real.exp (-y) - 2 := by
      have hp : Real.exp (y / 2) * Real.exp (-(y / 2)) = 1 := by
        rw [← Real.exp_add]; simp
      have h2p : Real.exp (y / 2) ^ 2 = Real.exp y := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      have h2n : Real.exp (-(y / 2)) ^ 2 = Real.exp (-y) := by
        rw [sq, ← Real.exp_add]; congr 1; ring
      nlinarith [sq_nonneg (Real.exp (y / 2) - Real.exp (-(y / 2)))]
    nlinarith [sq_nonneg (Real.exp (y / 2) - Real.exp (-(y / 2)))]
  have hgs := hg_mono ⟨le_rfl, hs0⟩ ⟨hs0, le_rfl⟩ hs0
  have hg0 : g 0 = 0 := by simp [g]
  rw [hg0] at hgs
  have hexp_t : Real.exp (-t) = 1 - x := by
    dsimp [t]
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log h1x]
  have hineq : Real.exp (-s) * t ≤ 1 - Real.exp (-t) := by
    have hmul := mul_le_mul_of_nonneg_left hgs (Real.exp_pos (-s)).le
    have h1 : Real.exp (-s) * Real.exp s = 1 := by rw [← Real.exp_add]; simp
    have h2 : Real.exp (-s) * Real.exp (-s) = Real.exp (-t) := by
      rw [← Real.exp_add]; dsimp [s]; congr 1; ring
    dsimp [g, s] at hmul ⊢
    nlinarith
  have hsq := pow_le_pow_left₀ (by positivity) hineq 2
  have hlhs : (Real.exp (-s) * t) ^ 2 = (1 - x) * t ^ 2 := by
    rw [mul_pow, sq (Real.exp (-s)), ← Real.exp_add,
      show -s + -s = -t by dsimp [s]; ring, hexp_t]
  rw [hlhs, hexp_t, sub_sub_cancel] at hsq
  exact hsq

/-- Exponential density-shift identity for scaled standard normal density `b * φ₀(y - r₀)`. -/
lemma mul_gaussianPDFReal_sub_eq {b : ℝ} (hb : 0 < b) (r₀ y : ℝ) :
    b * gaussianPDFReal 0 1 (y - r₀) =
      gaussianPDFReal 0 1 y * Real.exp (r₀ * y - r₀ ^ 2 / 2 - Real.log (1 / b)) := by
  have hb_exp : b = Real.exp (-Real.log (1 / b)) := by
    rw [one_div, Real.log_inv, neg_neg, Real.exp_log hb]
  nth_rw 1 [hb_exp]
  rw [TauCeti.Probability.gaussianPDFReal_zero_one,
    TauCeti.Probability.gaussianPDFReal_zero_one]
  calc
    Real.exp (-Real.log (1 / b)) *
        ((Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((y - r₀) ^ 2 / 2)))
      = (Real.sqrt (2 * Real.pi))⁻¹ *
          (Real.exp (-((y - r₀) ^ 2 / 2)) * Real.exp (-Real.log (1 / b))) := by ring
    _ = (Real.sqrt (2 * Real.pi))⁻¹ *
          Real.exp (-(y ^ 2 / 2) + (r₀ * y - r₀ ^ 2 / 2 - Real.log (1 / b))) := by
        rw [← Real.exp_add]; congr 2; ring
    _ = (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(y ^ 2 / 2)) *
          Real.exp (r₀ * y - r₀ ^ 2 / 2 - Real.log (1 / b)) := by
        rw [Real.exp_add]; ring

private lemma case2_unit_kl_le {b r₀ : ℝ} (hb_pos : 0 < b) (hb_le1 : b ≤ 1) (hr₀_pos : 0 < r₀)
    (hu_pos : 0 < Real.log (1 / b) / r₀ - r₀ / 2) :
    let m₂_0 : ℝ → ℝ := fun y ↦ b * gaussianPDFReal 0 1 (y - r₀)
    let m₁_0 : ℝ → ℝ := fun y ↦
      max (b ^ 2 * gaussianPDFReal 0 1 y) (min (m₂_0 y) (gaussianPDFReal 0 1 y))
    (∫ y, m₁_0 y ≤ ∫ y, m₂_0 y) ∧
      Integrable (fun y ↦ m₂_0 y * Real.log (m₂_0 y / m₁_0 y)) ∧
      (∫ y, m₂_0 y * Real.log (m₂_0 y / m₁_0 y)) ≤
        b * r₀ ^ 2 * gaussianQ (Real.log (1 / b) / r₀ - r₀ / 2) := by
  intro m₂_0 m₁_0
  let u := Real.log (1 / b) / r₀ - r₀ / 2
  have hu_pos' : 0 < u := hu_pos
  let τ := u + r₀
  let γ := -u
  have hb2_le1 : b ^ 2 ≤ 1 := by nlinarith
  have hφ_τ : ∀ y, b * gaussianPDFReal 0 1 (y - r₀) =
      gaussianPDFReal 0 1 y * Real.exp (r₀ * (y - τ)) := fun y ↦ by
    rw [mul_gaussianPDFReal_sub_eq hb_pos r₀ y]
    congr 2
    dsimp [τ, u]
    field_simp [hr₀_pos.ne']
    ring
  have hφ_γ : ∀ y, b * gaussianPDFReal 0 1 (y - r₀) =
      b ^ 2 * gaussianPDFReal 0 1 y * Real.exp (r₀ * (y - γ)) := fun y ↦ by
    have hb_exp : b = Real.exp (-Real.log (1 / b)) := by
      rw [one_div, Real.log_inv, neg_neg, Real.exp_log hb_pos]
    rw [mul_gaussianPDFReal_sub_eq hb_pos r₀ y]
    calc
      gaussianPDFReal 0 1 y * Real.exp (r₀ * y - r₀ ^ 2 / 2 - Real.log (1 / b))
        = gaussianPDFReal 0 1 y *
            (Real.exp (-Real.log (1 / b)) * Real.exp (-Real.log (1 / b)) *
              Real.exp (r₀ * (y - γ))) := by
            congr 1
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1
            dsimp [γ, u]
            field_simp [hr₀_pos.ne']
            ring
      _ = b ^ 2 * gaussianPDFReal 0 1 y * Real.exp (r₀ * (y - γ)) := by
            rw [← hb_exp]; ring
  have hm₁_piece : ∀ y,
      (y ≤ γ → m₁_0 y = b ^ 2 * gaussianPDFReal 0 1 y) ∧
      (γ ≤ y → y ≤ τ → m₁_0 y = m₂_0 y) ∧
      (τ ≤ y → m₁_0 y = gaussianPDFReal 0 1 y) := fun y ↦ by
    have hnn : 0 ≤ gaussianPDFReal 0 1 y := gaussianPDFReal_nonneg 0 1 y
    have hb2_nn : 0 ≤ b ^ 2 * gaussianPDFReal 0 1 y := mul_nonneg (sq_nonneg b) hnn
    have hb2_φ : b ^ 2 * gaussianPDFReal 0 1 y ≤ gaussianPDFReal 0 1 y :=
      mul_le_of_le_one_left hnn hb2_le1
    refine ⟨fun hyγ ↦ ?_, fun hyγ hyτ ↦ ?_, fun hyτ ↦ ?_⟩
    · have hyτ : y ≤ τ := hyγ.trans (by dsimp [γ, τ]; linarith)
      have he1 : Real.exp (r₀ * (y - τ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hr₀_pos.le (by linarith))
      have he2 : Real.exp (r₀ * (y - γ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hr₀_pos.le (by linarith))
      have hm2_le_φ : m₂_0 y ≤ gaussianPDFReal 0 1 y := by
        dsimp [m₂_0]; rw [hφ_τ y]
        exact (mul_le_mul_of_nonneg_left he1 hnn).trans_eq (mul_one _)
      have hm2_le_b2 : m₂_0 y ≤ b ^ 2 * gaussianPDFReal 0 1 y := by
        dsimp [m₂_0]; rw [hφ_γ y]
        exact (mul_le_mul_of_nonneg_left he2 hb2_nn).trans_eq (mul_one _)
      dsimp [m₁_0]
      rw [min_eq_left hm2_le_φ, max_eq_left hm2_le_b2]
    · have he1 : Real.exp (r₀ * (y - τ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hr₀_pos.le (by linarith))
      have he2 : 1 ≤ Real.exp (r₀ * (y - γ)) :=
        Real.one_le_exp (mul_nonneg hr₀_pos.le (by linarith))
      have hm2_le_φ : m₂_0 y ≤ gaussianPDFReal 0 1 y := by
        dsimp [m₂_0]; rw [hφ_τ y]
        exact (mul_le_mul_of_nonneg_left he1 hnn).trans_eq (mul_one _)
      have hb2_le_m2 : b ^ 2 * gaussianPDFReal 0 1 y ≤ m₂_0 y := by
        dsimp [m₂_0]; rw [hφ_γ y]
        exact (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left he2 hb2_nn)
      dsimp [m₁_0]
      rw [min_eq_left hm2_le_φ, max_eq_right hb2_le_m2]
    · have he1 : 1 ≤ Real.exp (r₀ * (y - τ)) :=
        Real.one_le_exp (mul_nonneg hr₀_pos.le (by linarith))
      have hφ_le_m2 : gaussianPDFReal 0 1 y ≤ m₂_0 y := by
        dsimp [m₂_0]; rw [hφ_τ y]
        exact (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left he1 hnn)
      dsimp [m₁_0]
      rw [min_eq_right hφ_le_m2, max_eq_right hb2_φ]
  have hm₂_0_int : Integrable m₂_0 :=
    ((integrable_gaussianPDFReal 0 1).comp_sub_right r₀).const_mul b
  have hm₁_0_int : Integrable m₁_0 :=
    ((integrable_gaussianPDFReal 0 1).const_mul (b ^ 2)).sup
      (hm₂_0_int.inf (integrable_gaussianPDFReal 0 1))
  have hint_m₁_le_m₂ : ∫ y, m₁_0 y ≤ ∫ y, m₂_0 y := by
    let q : ℝ → ℝ := fun y ↦ max (m₂_0 y - gaussianPDFReal 0 1 y) 0
    let q' : ℝ → ℝ := fun y ↦ max (b ^ 2 * gaussianPDFReal 0 1 y - m₂_0 y) 0
    have hq_int : Integrable q :=
      (hm₂_0_int.sub (integrable_gaussianPDFReal 0 1)).sup (integrable_zero _ _ _)
    have hq'_int : Integrable q' :=
      (((integrable_gaussianPDFReal 0 1).const_mul (b ^ 2)).sub hm₂_0_int).sup
        (integrable_zero _ _ _)
    have hdiff_pt : ∀ y, m₂_0 y - m₁_0 y = q y - q' y := fun y ↦ by
      have hnn : 0 ≤ gaussianPDFReal 0 1 y := gaussianPDFReal_nonneg 0 1 y
      have hb2_nn : 0 ≤ b ^ 2 * gaussianPDFReal 0 1 y := mul_nonneg (sq_nonneg b) hnn
      have hb2_φ : b ^ 2 * gaussianPDFReal 0 1 y ≤ gaussianPDFReal 0 1 y :=
        mul_le_of_le_one_left hnn hb2_le1
      by_cases hyγ : y ≤ γ
      · have hv1 := (hm₁_piece y).1 hyγ
        have hm2_le_b2 : m₂_0 y ≤ b ^ 2 * gaussianPDFReal 0 1 y := by
          have he2 : Real.exp (r₀ * (y - γ)) ≤ 1 :=
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hr₀_pos.le (by linarith))
          dsimp [m₂_0]; rw [hφ_γ y]
          exact (mul_le_mul_of_nonneg_left he2 hb2_nn).trans_eq (mul_one _)
        have hm2_le_φ : m₂_0 y ≤ gaussianPDFReal 0 1 y := hm2_le_b2.trans hb2_φ
        dsimp [q, q']
        rw [hv1, max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · push Not at hyγ
        by_cases hyτ : τ ≤ y
        · have hv1 := (hm₁_piece y).2.2 hyτ
          have hφ_le_m2 : gaussianPDFReal 0 1 y ≤ m₂_0 y := by
            have he1 : 1 ≤ Real.exp (r₀ * (y - τ)) :=
              Real.one_le_exp (mul_nonneg hr₀_pos.le (by linarith))
            dsimp [m₂_0]; rw [hφ_τ y]
            exact (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_left he1 hnn)
          have hb2_le_m2 : b ^ 2 * gaussianPDFReal 0 1 y ≤ m₂_0 y := hb2_φ.trans hφ_le_m2
          dsimp [q, q']
          rw [hv1, max_eq_left (by linarith), max_eq_right (by linarith)]; ring
        · push Not at hyτ
          have hv1 := (hm₁_piece y).2.1 hyγ.le hyτ.le
          have hb2_le_m2 : b ^ 2 * gaussianPDFReal 0 1 y ≤ m₂_0 y := by
            have hb2_m1 : b ^ 2 * gaussianPDFReal 0 1 y ≤ m₁_0 y := le_max_left _ _
            rwa [hv1] at hb2_m1
          have hm2_le_φ : m₂_0 y ≤ gaussianPDFReal 0 1 y := by
            have he1 : Real.exp (r₀ * (y - τ)) ≤ 1 :=
              Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hr₀_pos.le (by linarith))
            dsimp [m₂_0]; rw [hφ_τ y]
            exact (mul_le_mul_of_nonneg_left he1 hnn).trans_eq (mul_one _)
          dsimp [q, q']
          rw [hv1, max_eq_right (by linarith), max_eq_right (by linarith)]; ring
    have hq'_symm : q' = fun y ↦ b * q (r₀ - y) := by
      ext y
      dsimp [q', q, m₂_0]
      have h1 : r₀ - y - r₀ = -y := by ring
      have h2 : r₀ - y = -(y - r₀) := by ring
      rw [h1, TauCeti.Probability.gaussianPDFReal_zero_neg,
        h2, TauCeti.Probability.gaussianPDFReal_zero_neg,
        mul_max_of_nonneg _ 0 hb_pos.le, mul_zero]
      congr 1; ring
    have hint_q' : ∫ y, q' y = b * ∫ y, q y := by
      rw [hq'_symm, integral_const_mul, integral_sub_left_eq_self q volume r₀]
    have hq_nn : 0 ≤ ∫ y, q y := integral_nonneg fun y ↦ le_max_right _ _
    have hsub_eq : (∫ y, m₂_0 y) - ∫ y, m₁_0 y = (∫ y, q y) - ∫ y, q' y := by
      rw [← integral_sub hm₂_0_int hm₁_0_int, funext hdiff_pt, integral_sub hq_int hq'_int]
    nlinarith
  have hllr_0 : ∀ y, m₂_0 y * Real.log (m₂_0 y / m₁_0 y) =
      b * r₀ * (max (y - τ) 0 * gaussianPDFReal 0 1 (y - r₀) -
        max (γ - y) 0 * gaussianPDFReal 0 1 (y - r₀)) := fun y ↦ by
    have hpos2 : 0 < m₂_0 y := mul_pos hb_pos (gaussianPDFReal_pos 0 1 _ one_ne_zero)
    have hpos0 : 0 < gaussianPDFReal 0 1 y := gaussianPDFReal_pos 0 1 y one_ne_zero
    by_cases hyγ : y ≤ γ
    · have hv1 := (hm₁_piece y).1 hyγ
      have hdiv : m₂_0 y / m₁_0 y = Real.exp (r₀ * (y - γ)) := by
        rw [hv1]; dsimp [m₂_0]; rw [hφ_γ y]
        field_simp [hb_pos.ne', hpos0.ne']
      rw [hdiv, Real.log_exp, max_eq_right (by dsimp [γ, τ]; linarith : y - τ ≤ 0),
        max_eq_left (by linarith : 0 ≤ γ - y)]
      dsimp [m₂_0]; ring
    · push Not at hyγ
      by_cases hyτ : τ ≤ y
      · have hv1 := (hm₁_piece y).2.2 hyτ
        have hdiv : m₂_0 y / m₁_0 y = Real.exp (r₀ * (y - τ)) := by
          rw [hv1]; dsimp [m₂_0]; rw [hφ_τ y]
          field_simp [hpos0.ne']
        rw [hdiv, Real.log_exp, max_eq_left (by linarith : 0 ≤ y - τ),
          max_eq_right (by linarith : γ - y ≤ 0)]
        dsimp [m₂_0]; ring
      · push Not at hyτ
        have hv1 := (hm₁_piece y).2.1 hyγ.le hyτ.le
        rw [hv1, div_self hpos2.ne', Real.log_one, mul_zero,
          max_eq_right (by linarith : y - τ ≤ 0), max_eq_right (by linarith : γ - y ≤ 0)]
        ring
  let r_pos1 : ℝ → ℝ := fun y ↦ max (y - τ) 0 * gaussianPDFReal 0 1 (y - r₀)
  let r_pos2 : ℝ → ℝ := fun y ↦ max (γ - y) 0 * gaussianPDFReal 0 1 (y - r₀)
  have hr1_shift : r_pos1 = fun y ↦ (fun z ↦ max (z - u) 0 * gaussianPDFReal 0 1 z) (y - r₀) := by
    ext y; dsimp [r_pos1, τ]; congr 2; ring
  have hr2_shift : r_pos2 = fun y ↦
      (fun z ↦ max (z - (u + r₀)) 0 * gaussianPDFReal 0 1 z) (r₀ - y) := by
    ext y
    dsimp [r_pos2, γ]
    have h1 : r₀ - y - (u + r₀) = -u - y := by ring
    have h2 : r₀ - y = -(y - r₀) := by ring
    rw [h1, h2, TauCeti.Probability.gaussianPDFReal_zero_neg]
  have hr1_int : Integrable r_pos1 := by
    rw [hr1_shift]; exact (integrable_ramp_mul_gaussianPDFReal u).comp_sub_right r₀
  have hr2_int : Integrable r_pos2 := by
    rw [hr2_shift]; exact (integrable_ramp_mul_gaussianPDFReal (u + r₀)).comp_sub_left r₀
  have hllr_0_int : Integrable (fun y ↦ m₂_0 y * Real.log (m₂_0 y / m₁_0 y)) := by
    rw [funext hllr_0]
    exact (hr1_int.sub hr2_int).const_mul (b * r₀)
  refine ⟨hint_m₁_le_m₂, hllr_0_int, ?_⟩
  rw [funext hllr_0, integral_const_mul, integral_sub hr1_int hr2_int]
  have hi1 : ∫ y, r_pos1 y = ∫ z, max (z - u) 0 * gaussianPDFReal 0 1 z := by
    rw [hr1_shift]
    exact integral_sub_right_eq_self (fun z ↦ max (z - u) 0 * gaussianPDFReal 0 1 z) r₀
  have hi2 : ∫ y, r_pos2 y = ∫ z, max (z - (u + r₀)) 0 * gaussianPDFReal 0 1 z := by
    rw [hr2_shift]
    exact integral_sub_left_eq_self (fun z ↦ max (z - (u + r₀)) 0 * gaussianPDFReal 0 1 z)
      volume r₀
  rw [hi1, hi2, ← integral_sub (integrable_ramp_mul_gaussianPDFReal u)
    (integrable_ramp_mul_gaussianPDFReal (u + r₀))]
  have hsub_ramp : (∫ z, (max (z - u) 0 * gaussianPDFReal 0 1 z -
      max (z - (u + r₀)) 0 * gaussianPDFReal 0 1 z)) ≤ r₀ * gaussianQ u := by
    have heq : (fun z ↦ max (z - u) 0 * gaussianPDFReal 0 1 z -
        max (z - (u + r₀)) 0 * gaussianPDFReal 0 1 z) =
        fun z ↦ (max (z - u) 0 - max (z - (u + r₀)) 0) * gaussianPDFReal 0 1 z := by
      ext z; ring
    rw [heq]
    exact ramp_diff_gaussian_le u hr₀_pos.le
  exact (mul_le_mul_of_nonneg_left hsub_ramp (by positivity)).trans_eq (by ring)

/-- Case 2 (`2 / √n < ε₁ + ε₂ < 1 / 2`, `100 < n`) Kullback–Leibler construction for
`prop:unknown-eps-q-lb` (Appendix C.3.2). -/
lemma unknown_eps_case2_lb {n : ℕ} (hn_gt : 100 < n) {σ ε₁ ε₂ α : ℝ} (hσ : 0 < σ)
    (hε : (ε₁, ε₂) ∈ epsPrimeSet n) (h12_gt : 2 / Real.sqrt (n : ℝ) < ε₁ + ε₂)
    (h12_lt : ε₁ + ε₂ < 1 / 2) (hα0 : 0 < α) (hα1 : α < 1 / 9) :
    ENNReal.ofReal
      (σ * (Real.log (1 / (1 - ε₁ - ε₂)) /
        (4 * Real.sqrt (Real.log ((n : ℝ) * (ε₁ + ε₂) ^ 2))))) ≤
      minimaxLengthGaussianRand n α (ciClassGaussianRand n α {σ} (epsPrimeSet n)) σ ε₁ ε₂ := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn100 : (100 : ℝ) < n := by exact_mod_cast hn_gt
  have hε_iff := hε
  rw [mem_epsPrimeSet_iff] at hε_iff
  rcases hε_iff with ⟨hε₁, hε₂, _⟩
  let εp := ε₁ + ε₂
  have hεp_pos : 0 < εp := (by positivity : 0 < 2 / Real.sqrt (n : ℝ)).trans h12_gt
  let b := 1 - εp
  have hb_gt_half : 1 / 2 < b := by dsimp [b, εp]; linarith
  have hb_pos : 0 < b := by linarith
  have hb_lt1 : b < 1 := by dsimp [b]; linarith
  have hb2_le1 : b ^ 2 ≤ 1 := by nlinarith
  let c_min := 1 / (2 * (n : ℝ))
  have hc_min_pos : 0 < c_min := by dsimp [c_min]; positivity
  have hc_min_le_b2 : c_min ≤ b ^ 2 := by
    have hc4 : c_min ≤ 1 / 4 := by
      dsimp [c_min]
      refine one_div_le_one_div_of_le (by norm_num) (by linarith)
    exact hc4.trans (by nlinarith)
  have hc_min_le1 : c_min ≤ 1 := hc_min_le_b2.trans hb2_le1
  have hε0_mem : (0, 1 - c_min) ∈ epsPrimeSet n := by
    rw [mem_epsPrimeSet_iff]
    exact ⟨le_rfl, sub_nonneg.mpr hc_min_le1, by dsimp [c_min]; linarith⟩
  let X := (n : ℝ) * εp ^ 2
  have hX_gt4 : 4 < X := by
    have hsq := pow_lt_pow_left₀ h12_gt (by positivity) two_ne_zero
    rw [div_pow, Real.sq_sqrt hn_pos.le] at hsq
    have hmul := mul_lt_mul_of_pos_left hsq hn_pos
    have hl : (n : ℝ) * (2 ^ 2 / (n : ℝ)) = 4 := by field_simp [hn_pos.ne']; ring
    dsimp [X, εp] at hmul ⊢
    linarith
  have hX_pos : 0 < X := by linarith
  have hlogX_gt1 : 1 < Real.log X := by
    have he : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
    rw [← Real.log_exp 1]
    exact Real.log_lt_log (Real.exp_pos 1) (he.trans hX_gt4)
  have hlogX_pos : 0 < Real.log X := zero_lt_one.trans hlogX_gt1
  have hsqrt_pos : 0 < Real.sqrt (Real.log X) := Real.sqrt_pos.mpr hlogX_pos
  have hlogb_pos : 0 < Real.log (1 / b) := Real.log_pos ((one_lt_div hb_pos).mpr hb_lt1)
  have hlogb_le : Real.log (1 / b) ≤ 2 * εp := by
    calc
      Real.log (1 / b) ≤ 1 / b - 1 := Real.log_le_sub_one_of_pos (one_div_pos.mpr hb_pos)
      _ = εp / b := by rw [div_sub_one hb_pos.ne']; dsimp [b]; ring
      _ ≤ εp / (1 / 2) := div_le_div_of_nonneg_left hεp_pos.le (by norm_num) hb_gt_half.le
      _ = 2 * εp := by ring
  let r₀ := Real.log (1 / b) / (4 * Real.sqrt (Real.log X))
  have hr₀_pos : 0 < r₀ := div_pos hlogb_pos (mul_pos (by norm_num) hsqrt_pos)
  have hr₀_le_eps : r₀ ≤ εp / 2 := by
    have hsq_ge1 : 1 ≤ Real.sqrt (Real.log X) := Real.one_le_sqrt.mpr hlogX_gt1.le
    dsimp [r₀]
    rw [div_le_iff₀ (mul_pos (by norm_num) hsqrt_pos)]
    nlinarith
  have hr₀_le_sq : r₀ ≤ (1 / 4 : ℝ) * Real.sqrt (Real.log X) := by
    have hlogb_lt_logX : Real.log (1 / b) ≤ Real.log X := by
      dsimp [εp] at hlogb_le; linarith
    dsimp [r₀]
    rw [div_le_iff₀ (mul_pos (by norm_num) hsqrt_pos)]
    have hsq : Real.sqrt (Real.log X) * Real.sqrt (Real.log X) = Real.log X :=
      Real.mul_self_sqrt hlogX_pos.le
    nlinarith
  let u := Real.log (1 / b) / r₀ - r₀ / 2
  have hu_eq : u = 4 * Real.sqrt (Real.log X) - r₀ / 2 := by
    dsimp [u, r₀]
    field_simp [hlogb_pos.ne', hsqrt_pos.ne']
  have hu_ge : 3 * Real.sqrt (Real.log X) ≤ u := by
    rw [hu_eq]
    nlinarith
  have hu_pos : 0 < u := (mul_pos (by norm_num) hsqrt_pos).trans_le hu_ge
  let res := case2_unit_kl_le hb_pos hb_lt1.le hr₀_pos hu_pos
  rcases res with ⟨hint_m₁_le_m₂, hllr_0_int, hint_llr_0_le⟩
  let m₂_0 : ℝ → ℝ := fun y ↦ b * gaussianPDFReal 0 1 (y - r₀)
  let m₁_0 : ℝ → ℝ := fun y ↦
    max (b ^ 2 * gaussianPDFReal 0 1 y) (min (m₂_0 y) (gaussianPDFReal 0 1 y))
  have hm₂_0_int : Integrable m₂_0 :=
    ((integrable_gaussianPDFReal 0 1).comp_sub_right r₀).const_mul b
  have hm₁_0_int : Integrable m₁_0 :=
    ((integrable_gaussianPDFReal 0 1).const_mul (b ^ 2)).sup
      (hm₂_0_int.inf (integrable_gaussianPDFReal 0 1))
  let r := σ * r₀
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (pow_ne_zero 2 hσ.ne')
  let m₁ : ℝ → ℝ := fun x ↦ m₁_0 ((x - 0) / σ) / σ
  let m₂ : ℝ → ℝ := fun x ↦ b * gaussianPDFReal r v x
  have hm₂_eq_scale : m₂ = fun x ↦ m₂_0 ((x - 0) / σ) / σ := by
    ext x
    change b * gaussianPDFReal r ⟨σ ^ 2, sq_nonneg σ⟩ x = m₂_0 ((x - 0) / σ) / σ
    rw [gaussianPDFReal_scale_eq r hσ x]
    dsimp [m₂_0, r]
    have harg : (x - σ * r₀) / σ = (x - 0) / σ - r₀ := by field_simp [hσ.ne']; ring
    rw [harg]; ring
  have hm₁_0_meas : Measurable m₁_0 :=
    ((measurable_gaussianPDFReal 0 1).const_mul _).max
      ((((measurable_gaussianPDFReal 0 1).comp (measurable_id.sub_const r₀)).const_mul _).min
        (measurable_gaussianPDFReal 0 1))
  have hm₁_meas : Measurable m₁ :=
    (hm₁_0_meas.comp ((measurable_id.sub_const 0).div_const σ)).div_const σ
  have hm₂_meas : Measurable m₂ := (measurable_gaussianPDFReal r v).const_mul b
  have hm₁_int : Integrable m₁ := integrable_scale_shift hm₁_0_int 0 hσ
  have hm₂_int : Integrable m₂ := (integrable_gaussianPDFReal r v).const_mul b
  have hm₁_bounds : ∀ x, (1 - 0 - (1 - c_min)) * gaussianPDFReal 0 v x ≤ m₁ x ∧
      m₁ x ≤ (1 - 0) * gaussianPDFReal 0 v x := fun x ↦ by
    have hscale := gaussianPDFReal_scale_eq 0 hσ x
    change (1 - 0 - (1 - c_min)) * gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ x ≤ m₁ x ∧
      m₁ x ≤ (1 - 0) * gaussianPDFReal 0 ⟨σ ^ 2, sq_nonneg σ⟩ x
    rw [hscale]
    dsimp [m₁, m₁_0]
    have hnn : 0 ≤ gaussianPDFReal 0 1 ((x - 0) / σ) := gaussianPDFReal_nonneg 0 1 _
    constructor
    · simp only [sub_zero, sub_sub_cancel, ← mul_div_assoc] at hnn ⊢
      exact div_le_div_of_nonneg_right
        ((mul_le_mul_of_nonneg_right hc_min_le_b2 hnn).trans (le_max_left _ _)) hσ.le
    · simp only [sub_zero, one_mul] at hnn ⊢
      exact div_le_div_of_nonneg_right
        (max_le (mul_le_of_le_one_left hnn hb2_le1) (min_le_right _ _)) hσ.le
  have hm₁_pos : ∀ x, 0 < m₁ x := fun x ↦ by
    dsimp [m₁, m₁_0]
    exact div_pos ((mul_pos (sq_pos_of_pos hb_pos)
      (gaussianPDFReal_pos 0 1 _ one_ne_zero)).trans_le (le_max_left _ _)) hσ
  have hm₂_nn : ∀ x, 0 ≤ m₂ x := fun x ↦ mul_nonneg hb_pos.le (gaussianPDFReal_nonneg r v x)
  have hint_m₁_eq : ∫ x, m₁ x = ∫ y, m₁_0 y := integral_scale_shift m₁_0 0 hσ
  have hint_m₂_eq : ∫ x, m₂ x = ∫ y, m₂_0 y := by
    rw [hm₂_eq_scale]; exact integral_scale_shift m₂_0 0 hσ
  have hint_m₂_val : ∫ x, m₂ x = b := by
    dsimp [m₂]; rw [integral_const_mul, integral_gaussianPDFReal_eq_one r hv, mul_one]
  let c₁ := 1 - ∫ x, m₁ x
  let c₂ := ε₁ + ε₂
  have hc₂_nn : 0 ≤ c₂ := add_nonneg hε₁ hε₂
  have hc₂_le_c₁ : c₂ ≤ c₁ := by
    have hm1_le_b : ∫ x, m₁ x ≤ b := by
      rw [hint_m₁_eq, ← hint_m₂_val, hint_m₂_eq]
      exact hint_m₁_le_m₂
    dsimp [c₁, c₂, b, εp] at hm1_le_b ⊢
    linarith
  have hc₁_nn : 0 ≤ c₁ := hc₂_nn.trans hc₂_le_c₁
  have htot₁ : (∫ x, m₁ x) + c₁ = 1 := by dsimp [c₁]; ring
  have htot₂ : (∫ x, m₂ x) + c₂ = 1 := by rw [hint_m₂_val]; dsimp [c₂, b, εp]; ring
  let M₁ := measureOfDensity volume m₁ c₁
  let M₂ := measureOfDensity volume m₂ c₂
  have hM₁ : M₁ ∈ realisableModel (normalDist 0 σ) 0 (1 - c_min) :=
    mem_realisableModel_normalDist_of_density hσ hm₁_int (fun x ↦ (hm₁_pos x).le) hc₁_nn htot₁
      le_rfl (sub_nonneg.mpr hc_min_le1) (by linarith) hm₁_bounds
  have hM₂ : M₂ ∈ realisableModel (normalDist r σ) ε₁ ε₂ :=
    mem_realisableModel_normalDist_of_density hσ hm₂_int hm₂_nn hc₂_nn htot₂ hε₁ hε₂
      (by linarith) fun x ↦
      ⟨mul_le_mul_of_nonneg_right (by dsimp [b, εp]; linarith) (gaussianPDFReal_nonneg r v x),
        mul_le_mul_of_nonneg_right (by dsimp [b, εp]; linarith) (gaussianPDFReal_nonneg r v x)⟩
  have : IsProbabilityMeasure M₁ := realisableModel.isProbabilityMeasure hM₁
  have : IsProbabilityMeasure M₂ := realisableModel.isProbabilityMeasure hM₂
  let llr_0 : ℝ → ℝ := fun y ↦ m₂_0 y * Real.log (m₂_0 y / m₁_0 y)
  have hllr_scale : (fun x ↦ m₂ x * Real.log (m₂ x / m₁ x)) =
      fun x ↦ llr_0 ((x - 0) / σ) / σ := by
    ext x
    rw [hm₂_eq_scale]
    dsimp [m₁, llr_0]
    rw [div_div_div_cancel_right₀ hσ.ne']; ring
  have hllr_int : Integrable (fun x ↦ m₂ x * Real.log (m₂ x / m₁ x)) := by
    rw [hllr_scale]; exact integrable_scale_shift hllr_0_int 0 hσ
  have hQ_le : gaussianQ u ≤ 1 / (2 * X ^ 2) := by
    refine (gaussianQ_le_half_exp hu_pos.le).trans ?_
    have hu2 : 2 * Real.log X ≤ u ^ 2 / 2 := by
      have h9 := pow_le_pow_left₀ (mul_pos (by norm_num) hsqrt_pos).le hu_ge 2
      rw [mul_pow, Real.sq_sqrt hlogX_pos.le] at h9
      linarith
    have hexp_le : Real.exp (-u ^ 2 / 2) ≤ X⁻¹ ^ 2 := by
      have harg : -u ^ 2 / 2 ≤ Real.log (X⁻¹ ^ 2) := by
        rw [Real.log_pow, Real.log_inv]; linarith
      exact (Real.exp_le_exp.mpr harg).trans_eq
        (Real.exp_log (sq_pos_of_pos (inv_pos.mpr hX_pos)))
    calc
      1 / 2 * Real.exp (-u ^ 2 / 2) ≤ 1 / 2 * (X⁻¹ ^ 2) := by gcongr
      _ = 1 / (2 * X ^ 2) := by ring
  have hbr2 : b * r₀ ^ 2 ≤ X / (4 * (n : ℝ)) := by
    have hr2 : r₀ ^ 2 ≤ εp ^ 2 / 4 := by
      have hsq := pow_le_pow_left₀ hr₀_pos.le hr₀_le_eps 2
      nlinarith
    calc
      b * r₀ ^ 2 ≤ 1 * (εp ^ 2 / 4) := mul_le_mul hb_lt1.le hr2 (sq_nonneg _) zero_le_one
      _ = X / (4 * (n : ℝ)) := by dsimp [X]; field_simp [hn_pos.ne']
  have hint_llr_le : ∫ x, m₂ x * Real.log (m₂ x / m₁ x) ≤ 1 / (32 * (n : ℝ)) := by
    rw [hllr_scale, integral_scale_shift llr_0 0 hσ]
    calc
      ∫ y, llr_0 y ≤ b * r₀ ^ 2 * gaussianQ u := hint_llr_0_le
      _ ≤ (X / (4 * (n : ℝ))) * (1 / (2 * X ^ 2)) :=
          mul_le_mul hbr2 hQ_le (gaussianQ_pos u).le
            (div_nonneg hX_pos.le (mul_nonneg (by norm_num) hn_pos.le))
      _ = 1 / (8 * (n : ℝ) * X) := by
          field_simp [hX_pos.ne', hn_pos.ne']; ring
      _ ≤ 1 / (32 * (n : ℝ)) := by
          refine one_div_le_one_div_of_le (mul_pos (by norm_num) hn_pos) ?_
          calc
            32 * (n : ℝ) = (8 * (n : ℝ)) * 4 := by ring
            _ ≤ (8 * (n : ℝ)) * X :=
              mul_le_mul_of_nonneg_left hX_gt4.le (mul_nonneg (by norm_num) hn_pos.le)
            _ = 8 * (n : ℝ) * X := by ring
  have hkl : klDiv M₂ M₁ ≤ ENNReal.ofReal (1 / (32 * (n : ℝ))) :=
    (klDiv_measureOfDensity_le hm₂_meas hm₁_meas hm₂_int hm₁_int hm₂_nn hm₁_pos
      hc₂_nn hc₂_le_c₁ htot₂ htot₁ hllr_int).trans (ENNReal.ofReal_le_ofReal hint_llr_le)
  rw [show 1 - ε₁ - ε₂ = b by dsimp [b, εp]; ring]
  refine le_minimaxLengthGaussianRand_of_two_hypotheses (n := n) (mul_pos hσ hr₀_pos) hα0
    (by rw [sub_zero]; exact le_abs_self r) (Set.mem_singleton σ) (Set.mem_singleton σ)
    hε0_mem hε hM₁ hM₂ (δ := 1 / 8) (by linarith only [hα1]) fun B hB ↦ ?_
  refine (abs_measureReal_pi_sub_le_of_klDiv_right n
    (div_nonneg zero_le_one (mul_nonneg (by norm_num) hn_pos.le)) hkl hB).trans_eq ?_
  have heq : (n : ℝ) * (1 / (32 * (n : ℝ))) / 2 = (1 / 8 : ℝ) ^ 2 := by
    field_simp [hn_pos.ne']; norm_num
  rw [heq, Real.sqrt_sq (by norm_num)]

private lemma all_unknown_envelope_le {σ σ₁ b : ℝ} (hσ : 0 < σ) (hσ₁ : σ < σ₁)
    (hb_pos : 0 < b) (hσ₁b_le : σ₁ * b ≤ σ) (x : ℝ) :
    let r := Real.sqrt (2 * (σ₁ ^ 2 - σ ^ 2) * Real.log (σ / (σ₁ * b)))
    b * gaussianPDFReal r ⟨σ ^ 2, sq_nonneg σ⟩ x ≤
      gaussianPDFReal 0 ⟨σ₁ ^ 2, sq_nonneg σ₁⟩ x := by
  intro r
  have hσ₁_pos : 0 < σ₁ := hσ.trans hσ₁
  have hlog_nn : 0 ≤ Real.log (σ / (σ₁ * b)) :=
    Real.log_nonneg ((one_le_div (mul_pos hσ₁_pos hb_pos)).mpr hσ₁b_le)
  have hr_sq : r ^ 2 = 2 * (σ₁ ^ 2 - σ ^ 2) * Real.log (σ / (σ₁ * b)) :=
    Real.sq_sqrt (mul_nonneg (mul_nonneg zero_le_two (by nlinarith only [hσ, hσ₁])) hlog_nn)
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let v₁ : ℝ≥0 := ⟨σ₁ ^ 2, sq_nonneg σ₁⟩
  have hdiv_pos : 0 < σ / (σ₁ * b) := div_pos hσ (mul_pos hσ₁_pos hb_pos)
  have hcoef_eq : b * (Real.sqrt (2 * Real.pi * σ ^ 2))⁻¹ =
      (Real.sqrt (2 * Real.pi * σ₁ ^ 2))⁻¹ * Real.exp (-Real.log (σ / (σ₁ * b))) := by
    have hs1 : Real.sqrt (2 * Real.pi * σ ^ 2) = Real.sqrt (2 * Real.pi) * σ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
    have hs2 : Real.sqrt (2 * Real.pi * σ₁ ^ 2) = Real.sqrt (2 * Real.pi) * σ₁ := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hσ₁_pos.le]
    rw [hs1, hs2, Real.exp_neg, Real.exp_log hdiv_pos, inv_div]
    have hsp_ne : Real.sqrt (2 * Real.pi) ≠ 0 := by positivity
    field_simp [hσ.ne', hσ₁_pos.ne', hsp_ne]
  have hquad : x ^ 2 / (2 * σ₁ ^ 2) ≤
      (x - r) ^ 2 / (2 * σ ^ 2) + Real.log (σ / (σ₁ * b)) := by
    have hdiff_pos : 0 < σ₁ ^ 2 - σ ^ 2 := by nlinarith only [hσ, hσ₁]
    have hident : ((x - r) ^ 2 / (2 * σ ^ 2) + Real.log (σ / (σ₁ * b))) - x ^ 2 / (2 * σ₁ ^ 2) =
        ((σ₁ ^ 2 - σ ^ 2) * x - σ₁ ^ 2 * r) ^ 2 / (2 * σ ^ 2 * σ₁ ^ 2 * (σ₁ ^ 2 - σ ^ 2)) +
          (Real.log (σ / (σ₁ * b)) - r ^ 2 / (2 * (σ₁ ^ 2 - σ ^ 2))) := by
      field_simp [hσ.ne', hσ₁_pos.ne', hdiff_pos.ne']; ring
    have hrem : Real.log (σ / (σ₁ * b)) - r ^ 2 / (2 * (σ₁ ^ 2 - σ ^ 2)) = 0 := by
      rw [hr_sq]; field_simp [hdiff_pos.ne']; ring
    rw [hrem, add_zero] at hident
    have hsq_nn : 0 ≤ ((σ₁ ^ 2 - σ ^ 2) * x - σ₁ ^ 2 * r) ^ 2 /
        (2 * σ ^ 2 * σ₁ ^ 2 * (σ₁ ^ 2 - σ ^ 2)) := div_nonneg (sq_nonneg _) (by positivity)
    linarith only [hident, hsq_nn]
  change b * gaussianPDFReal r v x ≤ gaussianPDFReal 0 v₁ x
  rw [gaussianPDFReal_def, gaussianPDFReal_def]
  have hv_coe : (v : ℝ) = σ ^ 2 := rfl
  have hv₁_coe : (v₁ : ℝ) = σ₁ ^ 2 := rfl
  rw [hv_coe, hv₁_coe, ← mul_assoc, hcoef_eq, mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
  rw [sub_zero, neg_div, neg_div]; linarith only [hquad]

/-- Scale-and-shift two-hypothesis total-variation lower bound for unknown-scale Gaussian
confidence intervals (`prop:all-unknown-lb`, Appendix C.4.2). -/
lemma all_unknown_scale_shift_lb {n : ℕ} (hn : 1 ≤ n) {σ σ₁ σ_max ε₁ ε₂ α : ℝ}
    (hσ : 0 < σ) (hσ₁ : σ < σ₁) (hσ₁_le : σ₁ ≤ σ_max) (hσ_mem : σ ∈ Set.Ioc 0 σ_max)
    (hε : (ε₁, ε₂) ∈ epsPrimeSet n) (hσ₁b_le : σ₁ * (1 - ε₁ - ε₂) ≤ σ)
    (hr_pos : 0 < Real.sqrt (2 * (σ₁ ^ 2 - σ ^ 2) * Real.log (σ / (σ₁ * (1 - ε₁ - ε₂)))))
    (hα0 : 0 < α) (hα1 : α < 1 / 9) :
    ENNReal.ofReal (Real.sqrt (2 * (σ₁ ^ 2 - σ ^ 2) * Real.log (σ / (σ₁ * (1 - ε₁ - ε₂))))) ≤
      minimaxLengthGaussianRand n α (ciClassGaussianRand n α (Set.Ioc 0 σ_max) (epsPrimeSet n))
        σ ε₁ ε₂ := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hσ₁_pos : 0 < σ₁ := hσ.trans hσ₁
  have hσ₁_mem : σ₁ ∈ Set.Ioc 0 σ_max := ⟨hσ₁_pos, hσ₁_le⟩
  have hε_iff := hε; rw [mem_epsPrimeSet_iff] at hε_iff
  rcases hε_iff with ⟨hε₁, hε₂, h12_le⟩
  let b := 1 - ε₁ - ε₂
  let c_min := 1 / (2 * (n : ℝ))
  have hc_min_pos : 0 < c_min := by dsimp [c_min]; positivity
  have hc_min_le_b : c_min ≤ b := by dsimp [b, c_min]; linarith
  have hb_pos : 0 < b := hc_min_pos.trans_le hc_min_le_b
  have hc_min_le1 : c_min ≤ 1 := by
    have : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp [c_min]; rw [div_le_one (mul_pos zero_lt_two hn_pos)]; linarith
  have hε0_mem : (0, 1 - c_min) ∈ epsPrimeSet n := by
    rw [mem_epsPrimeSet_iff]; exact ⟨le_rfl, sub_nonneg.mpr hc_min_le1, by dsimp [c_min]; linarith⟩
  let r := Real.sqrt (2 * (σ₁ ^ 2 - σ ^ 2) * Real.log (σ / (σ₁ * b)))
  let v : ℝ≥0 := ⟨σ ^ 2, sq_nonneg σ⟩
  let v₁ : ℝ≥0 := ⟨σ₁ ^ 2, sq_nonneg σ₁⟩
  have hv : v ≠ 0 := NNReal.coe_ne_zero.mp (pow_ne_zero 2 hσ.ne')
  have hv₁ : v₁ ≠ 0 := NNReal.coe_ne_zero.mp (pow_ne_zero 2 hσ₁_pos.ne')
  let m₂ : ℝ → ℝ := fun x ↦ b * gaussianPDFReal r v x
  let m₁ : ℝ → ℝ := fun x ↦ max (c_min * gaussianPDFReal 0 v₁ x) (m₂ x)
  have hm₂_int : Integrable m₂ := (integrable_gaussianPDFReal r v).const_mul b
  have hm₁_int : Integrable m₁ := ((integrable_gaussianPDFReal 0 v₁).const_mul c_min).sup hm₂_int
  have hm₁_nn : ∀ x, 0 ≤ m₁ x := fun x ↦
    (mul_nonneg hc_min_pos.le (gaussianPDFReal_nonneg 0 v₁ x)).trans (le_max_left _ _)
  have hm₂_nn : ∀ x, 0 ≤ m₂ x := fun x ↦ mul_nonneg hb_pos.le (gaussianPDFReal_nonneg r v x)
  have hm₁_le_φ : ∀ x, m₁ x ≤ gaussianPDFReal 0 v₁ x := fun x ↦
    max_le (mul_le_of_le_one_left (gaussianPDFReal_nonneg 0 v₁ x) hc_min_le1)
      (all_unknown_envelope_le hσ hσ₁ hb_pos hσ₁b_le x)
  have hint_m₁_le1 : ∫ x, m₁ x ≤ 1 :=
    (integral_mono hm₁_int (integrable_gaussianPDFReal 0 v₁) hm₁_le_φ).trans_eq
      (integral_gaussianPDFReal_eq_one 0 hv₁)
  let c₁ := 1 - ∫ x, m₁ x
  let c₂ := ε₁ + ε₂
  have hc₁_nn : 0 ≤ c₁ := by dsimp [c₁]; linarith only [hint_m₁_le1]
  have hc₂_nn : 0 ≤ c₂ := add_nonneg hε₁ hε₂
  have htot₁ : (∫ x, m₁ x) + c₁ = 1 := by dsimp [c₁]; ring
  have htot₂ : (∫ x, m₂ x) + c₂ = 1 := by
    dsimp [m₂, c₂, b]; rw [integral_const_mul, integral_gaussianPDFReal_eq_one r hv, mul_one]; ring
  let M₁ := measureOfDensity volume m₁ c₁
  let M₂ := measureOfDensity volume m₂ c₂
  have hM₁ : M₁ ∈ realisableModel (normalDist 0 σ₁) 0 (1 - c_min) :=
    mem_realisableModel_normalDist_of_density hσ₁_pos hm₁_int hm₁_nn hc₁_nn htot₁
      le_rfl (sub_nonneg.mpr hc_min_le1) (by linarith only [hc_min_pos]) fun x ↦ by
      change (1 - 0 - (1 - c_min)) * gaussianPDFReal 0 v₁ x ≤ m₁ x ∧
        m₁ x ≤ (1 - 0) * gaussianPDFReal 0 v₁ x
      simp only [sub_zero, sub_sub_cancel, one_mul]; exact ⟨le_max_left _ _, hm₁_le_φ x⟩
  have hM₂ : M₂ ∈ realisableModel (normalDist r σ) ε₁ ε₂ :=
    mem_realisableModel_normalDist_of_density hσ hm₂_int hm₂_nn hc₂_nn htot₂ hε₁ hε₂
      (by linarith only [hb_pos]) fun x ↦
      ⟨le_rfl, mul_le_mul_of_nonneg_right (by dsimp [b]; linarith only [hε₂])
        (gaussianPDFReal_nonneg r v x)⟩
  have : IsProbabilityMeasure M₁ := realisableModel.isProbabilityMeasure hM₁
  have : IsProbabilityMeasure M₂ := realisableModel.isProbabilityMeasure hM₂
  have hev : ∀ B : Set RStar, MeasurableSet B → M₁.real B - M₂.real B ≤ c_min := fun B hB ↦ by
    refine (measureReal_measureOfDensity_sub_le hm₁_int hm₂_int hm₁_nn hm₂_nn hc₁_nn hc₂_nn
      htot₁ htot₂ hB).trans ?_
    have hint12 : ∫ x, max (m₁ x - m₂ x) 0 ≤ c_min := by
      have hpt : ∀ x, max (m₁ x - m₂ x) 0 ≤ c_min * gaussianPDFReal 0 v₁ x := fun x ↦ by
        have hnn1 : 0 ≤ c_min * gaussianPDFReal 0 v₁ x :=
          mul_nonneg hc_min_pos.le (gaussianPDFReal_nonneg 0 v₁ x)
        refine max_le ?_ hnn1; dsimp [m₁]
        exact sub_le_iff_le_add.mpr (max_le (le_add_of_nonneg_right (hm₂_nn x))
          (le_add_of_nonneg_left hnn1))
      refine (integral_mono ((hm₁_int.sub hm₂_int).sup (integrable_zero _ _ _))
        ((integrable_gaussianPDFReal 0 v₁).const_mul c_min) hpt).trans_eq ?_
      rw [integral_const_mul, integral_gaussianPDFReal_eq_one 0 hv₁, mul_one]
    have hint21 : ∫ x, max (m₂ x - m₁ x) 0 ≤ c_min := by
      have hz : (fun x ↦ max (m₂ x - m₁ x) 0) = fun _ ↦ 0 := by
        ext x; exact max_eq_right (sub_nonpos.mpr (le_max_right _ _))
      rw [hz, integral_zero]; exact hc_min_pos.le
    exact max_le hint12 hint21
  refine le_minimaxLengthGaussianRand_of_two_hypotheses (n := n) hr_pos hα0
    (by rw [sub_zero]; exact le_abs_self r) hσ₁_mem hσ_mem hε0_mem hε hM₁ hM₂
    (δ := 1 / 2) (by linarith only [hα1]) fun S hS ↦ ?_
  refine (abs_measureReal_pi_sub_le_of_event_bound n hc_min_pos.le hev hS).trans_eq ?_
  dsimp [c_min]; field_simp [hn_pos.ne']

end GaussianHelpers

end Papers.arxiv_2609_28336
