module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heather Battey, Nancy Reid, "Induced
   replication and the assessment of models", arXiv:2603.27718 (v3),
   https://arxiv.org/abs/2603.27718. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Papers.arxiv_2603_27718.Defs
import Mathlib.MeasureTheory.Measure.WithDensity
import Papers.arxiv_2603_27718.PairMeasures
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Gamma.Basic
import TauCeti.Probability.Quantile

/-!
# Transformation Structures and Marginal Equivalence Classes (`k = 3, 4`)

This module formalizes the transformation-structure parts of Section 6.1 (`propPairs` and its
Corollary, `inducedRepl20261115.tex`, lines 566–589), Appendices D–E (`secEquiv`,
`inducedRepl20261115.tex`, lines 1053–1118), the Kullback--Leibler and marginal Jacobian
characterizations for `equivClass3` and `equivClass4`, and the §6.1 reduction of Structure 4 to
Structure 3 for transformation families from H. S. Battey and N. Reid, *Induced replication and
the assessment of models* (`arXiv:2603.27718v3`), under standard Lean axioms:
* Unconditional equivalence-class uniformity characterizations
  `hasLaw_replicate3_iff_mem_equivClass3`, `hasLaw_replicate4_iff_mem_equivClass4`, and the
  multi-pair Section 6.1 Corollary theorems `forall_hasLaw_replicate3_iff_forall_mem_equivClass3`,
  `not_forall_hasLaw_replicate3_of_exists_notMem`,
  `forall_hasLaw_replicate4_iff_forall_mem_equivClass4`, and
  `not_forall_hasLaw_replicate4_of_exists_notMem`.
* Model-parameter uniqueness `hasLaw_replicate3_model_iff`, `hasLaw_replicate4_model_iff`, and
  `hasLaw_propExpReplicate_iff`.
* Kullback--Leibler and marginal Jacobian characterizations `mem_equivClass3_iff_klDiv_eq_zero`,
  `mem_equivClass3_iff_marginal_jacobian`, and `mem_equivClass4_iff_marginal_jacobian`.
* Transformation-family reduction theorems between Structures 3 and 4:
  `IsNuisanceFreeTransform.toParamNuisanceFreeTransform`, `replicate4_const_eq_replicate3`,
  `equivClass4_const_eq_equivClass3`,
  `IsNuisanceFreeTransform.toParamNuisanceFreeTransform_of_equiv`,
  `IsParamNuisanceFreeTransform.toNuisanceFreeTransform_of_factorization`,
  `replicate4_eq_replicate3_of_factorization`, `equivClass4_eq_equivClass3_of_factorization`, and
  their concrete instantiation on `propExpPairDensity`
  (`isParamNuisanceFreeTransform_propExp_scaled`, `replicate4_propExp_scaled_eq_replicate3`,
  `equivClass4_propExp_scaled_eq_equivClass3`).
-/

public section

namespace Papers.arxiv_2603_27718

open MeasureTheory ProbabilityTheory TauCeti TauCeti.Probability Set Filter InformationTheory
open scoped ENNReal NNReal Topology

/-! ### Transformation structures and marginal equivalence classes (`k = 3, 4`) -/

private theorem uniformMeasure_zero_one_eq_restrict_Icc :
    uniformMeasure 0 1 = volume.restrict (Icc (0 : ℝ) 1) := by
  rw [uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one, one_smul]
  exact Measure.restrict_congr_set Ioc_ae_eq_Icc

private theorem hasLaw_cdfTransform_uniform_iff {dom : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ}
    (hg : IsSupportedJointDensity dom g) {t₀ : ℝ × ℝ → ℝ} (ht₀ : Measurable t₀)
    {suppZ₀ : Set ℝ} {F₀ : ℝ → ℝ} (hcont : Continuous F₀) (hmono : Monotone F₀)
    (hpre : F₀ ⁻¹' Ioo 0 1 = suppZ₀) (hbij : BijOn F₀ suppZ₀ (Ioo 0 1))
    (hnn : ∀ z, 0 ≤ F₀ z) (hle1 : ∀ z, F₀ z ≤ 1) :
    HasLaw (fun y ↦ F₀ (t₀ y)) (uniformMeasure 0 1) (pairLaw g) ↔
      ⇑(cdf ((pairLaw g).map t₀)) = F₀ := by
  have _ := isProbabilityMeasure_pairLaw (((isSupportedJointDensity_iff dom g).mp hg).1)
  let ν := (pairLaw g).map t₀
  have _ : IsProbabilityMeasure ν :=
    ⟨by rw [Measure.map_apply ht₀ MeasurableSet.univ, preimage_univ, measure_univ]⟩
  constructor
  · intro hhl
    have hmap : ν.map F₀ = uniformMeasure 0 1 := by
      rw [Measure.map_map hcont.measurable ht₀]; exact hhl.2
    have hcdf_Ioo : ∀ z, F₀ z ∈ Ioo (0 : ℝ) 1 → cdf ν z = F₀ z := fun z hu ↦ by
      have hz : z ∈ suppZ₀ := hpre ▸ hu
      have hpre_z : F₀ ⁻¹' Iic (F₀ z) = Iic z := by
        ext w; simp only [mem_preimage, mem_Iic]; refine ⟨fun hle ↦ ?_, fun hle ↦ hmono hle⟩
        by_contra hlt; push Not at hlt; have heq := le_antisymm hle (hmono hlt.le)
        exact hlt.ne (hbij.injOn hz (hpre ▸ by simpa [heq] using hu) heq.symm)
      rw [cdf_eq_real, Measure.real, ← hpre_z,
        ← Measure.map_apply hcont.measurable measurableSet_Iic,
        hmap, ← Measure.real, ← cdf_eq_real, cdf_uniformMeasure zero_lt_one (F₀ z)]
      simp [not_le.mpr hu.1, not_le.mpr hu.2]
    ext z; by_cases h0 : F₀ z ≤ 0
    · rw [le_antisymm h0 (hnn z)]
      refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (cdf_nonneg ν z)
      let r := min (ε / 2) (1 / 2)
      have hr : r ∈ Ioo (0 : ℝ) 1 :=
        ⟨by positivity, lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩
      rcases hbij.surjOn hr with ⟨zr, _, hzr_eq⟩
      have hle : z ≤ zr := not_lt.mp fun h ↦ by linarith [hmono h.le, hr.1]
      calc cdf ν z ≤ cdf ν zr := monotone_cdf ν hle
        _ = r := by rw [hcdf_Ioo zr (hzr_eq.symm ▸ hr), hzr_eq]
        _ ≤ 0 + ε := by linarith [min_le_left (ε / 2) (1 / 2)]
    · by_cases h1 : 1 ≤ F₀ z
      · rw [le_antisymm (hle1 z) h1]
        refine le_antisymm (cdf_le_one ν z) (le_of_forall_pos_le_add fun ε hε ↦ ?_)
        let r := 1 - min (ε / 2) (1 / 2)
        have hr : r ∈ Ioo (0 : ℝ) 1 :=
          ⟨by linarith [min_le_right (ε / 2) (1 / 2)],
            by linarith [(by positivity : 0 < min (ε / 2) (1 / 2))]⟩
        rcases hbij.surjOn hr with ⟨zr, _, hzr_eq⟩
        have hle : zr ≤ z := not_lt.mp fun h ↦ by linarith [hmono h.le, hr.2]
        have hc : r = cdf ν zr := by rw [hcdf_Ioo zr (hzr_eq.symm ▸ hr), hzr_eq]
        linarith [monotone_cdf ν hle, min_le_left (ε / 2) (1 / 2)]
      · exact hcdf_Ioo z ⟨not_le.mp h0, not_le.mp h1⟩
  · intro hcdf
    have _ : NullSingletonClass ν :=
      ⟨fun x ↦ (Measure.continuousAt_cdf_iff ν x).mp (by rw [hcdf]; exact hcont.continuousAt)⟩
    refine ⟨(hcont.measurable.comp ht₀).aemeasurable, ?_⟩
    change (pairLaw g).map (F₀ ∘ t₀) = uniformMeasure 0 1
    rw [← Measure.map_map hcont.measurable ht₀, ← hcdf, Measure.cdf_map_eq_volume_restrict ν,
      uniformMeasure_zero_one_eq_restrict_Icc]

/-- Unconditional equivalence-class characterization of uniformity for `replicate3`. -/
theorem hasLaw_replicate3_iff_mem_equivClass3 {Γ Ψ : Type*} [Nonempty Γ] {dom : Set (ℝ × ℝ)}
    {f : Γ → Ψ → ℝ × ℝ → ℝ} {t : ℝ × ℝ → ℝ} {suppZ : Set ℝ} {F_Z : Ψ → ℝ → ℝ}
    (H : IsNuisanceFreeTransform dom f t suppZ F_Z) (ψ₀ : Ψ) {g_star : ℝ × ℝ → ℝ}
    (hg : IsSupportedJointDensity dom g_star) :
    HasLaw (replicate3 t F_Z ψ₀) (uniformMeasure 0 1) (pairLaw g_star) ↔
      g_star ∈ equivClass3 dom t F_Z ψ₀ := by
  have hF := (H.cdf_map_eq (Classical.arbitrary Γ) ψ₀).symm
  rw [replicate3_def, mem_equivClass3_iff, and_iff_right hg]
  exact hasLaw_cdfTransform_uniform_iff hg H.measurable_transform (H.continuous_cdf ψ₀)
    (H.monotone_cdf ψ₀) (H.preimage_Ioo_eq ψ₀) (H.bijOn_supp ψ₀)
    (fun z ↦ by rw [hF]; exact cdf_nonneg _ z) (fun z ↦ by rw [hF]; exact cdf_le_one _ z)

/-- Within `f γ ψ_star`, `replicate3 t F_Z ψ₀` is uniform on `(0, 1)` iff `ψ_star = ψ₀`. -/
theorem hasLaw_replicate3_model_iff {Γ Ψ : Type*} {dom : Set (ℝ × ℝ)} {f : Γ → Ψ → ℝ × ℝ → ℝ}
    {t : ℝ × ℝ → ℝ} {suppZ : Set ℝ} {F_Z : Ψ → ℝ → ℝ}
    (H : IsNuisanceFreeTransform dom f t suppZ F_Z) (γ : Γ) (ψ_star ψ₀ : Ψ) :
    HasLaw (replicate3 t F_Z ψ₀) (uniformMeasure 0 1) (pairLaw (f γ ψ_star)) ↔ ψ_star = ψ₀ := by
  have _ : Nonempty Γ := ⟨γ⟩
  rw [hasLaw_replicate3_iff_mem_equivClass3 H ψ₀ (H.isSupportedDensity γ ψ_star),
    mem_equivClass3_iff, and_iff_right (H.isSupportedDensity γ ψ_star), H.cdf_map_eq γ ψ_star]
  exact ⟨fun heq ↦ let ⟨z₀, hz₀⟩ := H.supp_nonempty; H.injective_param z₀ hz₀ (congrFun heq z₀),
    fun h ↦ h ▸ rfl⟩

/-- Unconditional equivalence-class characterization of uniformity for `replicate4`. -/
theorem hasLaw_replicate4_iff_mem_equivClass4 {Γ Ψ : Type*} [Nonempty Γ] {dom : Set (ℝ × ℝ)}
    {f : Γ → Ψ → ℝ × ℝ → ℝ} {t : Ψ → ℝ × ℝ → ℝ} {suppZ : Ψ → Set ℝ} {F_Z : Ψ → ℝ → ℝ}
    (H : IsParamNuisanceFreeTransform dom f t suppZ F_Z) (ψ₀ : Ψ) {g_star : ℝ × ℝ → ℝ}
    (hg : IsSupportedJointDensity dom g_star) :
    HasLaw (replicate4 t F_Z ψ₀) (uniformMeasure 0 1) (pairLaw g_star) ↔
      g_star ∈ equivClass4 dom t F_Z ψ₀ := by
  have hF := (H.cdf_map_diag (Classical.arbitrary Γ) ψ₀).symm
  rw [replicate4_def, mem_equivClass4_iff, and_iff_right hg]
  exact hasLaw_cdfTransform_uniform_iff hg (H.measurable_transform ψ₀) (H.continuous_cdf ψ₀)
    (H.monotone_cdf ψ₀) (H.preimage_Ioo_eq ψ₀) (H.bijOn_supp ψ₀)
    (fun z ↦ by rw [hF]; exact cdf_nonneg _ z) (fun z ↦ by rw [hF]; exact cdf_le_one _ z)

/-- Within `f γ ψ_star`, `replicate4 t F_Z ψ₀` is uniform on `(0, 1)` iff `ψ_star = ψ₀`. -/
theorem hasLaw_replicate4_model_iff {Γ Ψ : Type*} {dom : Set (ℝ × ℝ)} {f : Γ → Ψ → ℝ × ℝ → ℝ}
    {t : Ψ → ℝ × ℝ → ℝ} {suppZ : Ψ → Set ℝ} {F_Z : Ψ → ℝ → ℝ}
    (H : IsParamNuisanceFreeTransform dom f t suppZ F_Z) (γ : Γ) (ψ_star ψ₀ : Ψ) :
    HasLaw (replicate4 t F_Z ψ₀) (uniformMeasure 0 1) (pairLaw (f γ ψ_star)) ↔ ψ_star = ψ₀ := by
  have _ : Nonempty Γ := ⟨γ⟩
  rw [hasLaw_replicate4_iff_mem_equivClass4 H ψ₀ (H.isSupportedDensity γ ψ_star),
    mem_equivClass4_iff, and_iff_right (H.isSupportedDensity γ ψ_star)]
  exact ⟨H.identifiable_param γ ψ_star ψ₀, fun h ↦ h ▸ H.cdf_map_diag γ ψ₀⟩

/-- Uniformity characterization `HasLaw (propExpReplicate ψ₀) (uniformMeasure 0 1) ... ↔ ψ₀ = ψ*`.
-/
theorem hasLaw_propExpReplicate_iff {γ ψ_star ψ₀ : ℝ} (hγ : 0 < γ) (hψ_star : 0 < ψ_star)
    (hψ₀ : 0 < ψ₀) :
    HasLaw (propExpReplicate ψ₀) (uniformMeasure 0 1) (propExpPairMeasure γ ψ_star) ↔
      ψ₀ = ψ_star := by
  have hae : replicate3 ratioStat (fun ψ : {x : ℝ // 0 < x} ↦ propExpRatioCDF ψ.1) ⟨ψ₀, hψ₀⟩
      =ᵐ[propExpPairMeasure γ ψ_star] propExpReplicate ψ₀ := by
    rw [propExpPairMeasure_def]
    filter_upwards [ae_mem_prod_Ioi_gammaMeasure (a := 1) (r := γ * ψ_star) (b := 1) (s := γ)]
      with y hy
    rw [replicate3_apply]; exact (propExpReplicate_eq_propExpRatioCDF_ratioStat hψ₀ hy.1 hy.2).symm
  rw [← pairLaw_propExpPairDensity hγ hψ_star] at hae ⊢
  refine ⟨fun hhl ↦ ?_, ?_⟩
  · exact (Subtype.ext_iff.mp ((hasLaw_replicate3_model_iff isNuisanceFreeTransform_propExp
      ⟨γ, hγ⟩ ⟨ψ_star, hψ_star⟩ ⟨ψ₀, hψ₀⟩).mp (hhl.congr hae))).symm
  · rintro rfl; rw [pairLaw_propExpPairDensity hγ hψ_star]; exact hasLaw_propExpReplicate hγ hψ_star

/-- Kullback--Leibler divergence characterization of `equivClass3`. -/
theorem mem_equivClass3_iff_klDiv_eq_zero {Γ Ψ : Type*} {dom : Set (ℝ × ℝ)}
    {f : Γ → Ψ → ℝ × ℝ → ℝ} {t : ℝ × ℝ → ℝ} {suppZ : Set ℝ} {F_Z : Ψ → ℝ → ℝ}
    (H : IsNuisanceFreeTransform dom f t suppZ F_Z) (γ₀ : Γ) (ψ₀ : Ψ) {g_star : ℝ × ℝ → ℝ}
    (hg : IsSupportedJointDensity dom g_star) :
    g_star ∈ equivClass3 dom t F_Z ψ₀ ↔
      klDiv ((pairLaw g_star).map t) ((pairLaw (f γ₀ ψ₀)).map t) = 0 := by
  have _ := isProbabilityMeasure_pairLaw ((isSupportedJointDensity_iff dom g_star).mp hg).1
  have _ := isProbabilityMeasure_pairLaw
    ((isSupportedJointDensity_iff dom (f γ₀ ψ₀)).mp (H.isSupportedDensity γ₀ ψ₀)).1
  have _ : IsProbabilityMeasure ((pairLaw g_star).map t) :=
    ⟨by rw [Measure.map_apply H.measurable_transform .univ, preimage_univ, measure_univ]⟩
  have _ : IsProbabilityMeasure ((pairLaw (f γ₀ ψ₀)).map t) :=
    ⟨by rw [Measure.map_apply H.measurable_transform .univ, preimage_univ, measure_univ]⟩
  rw [mem_equivClass3_iff, and_iff_right hg, klDiv_eq_zero_iff, ← Measure.cdf_eq_iff,
    StieltjesFunction.ext_iff, ← funext_iff, H.cdf_map_eq γ₀ ψ₀]

private theorem map_eq_withDensity_of_marginal_jacobian {dom : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ}
    (hg : IsSupportedJointDensity dom g) {t₀ : ℝ × ℝ → ℝ} (ht₀ : Measurable t₀)
    {y₀Inv jac : ℝ → ℝ → ℝ} {suppY₁ : Set ℝ}
    (hchange : ∀ h : ℝ → ℝ, Measurable h → (∀ z, 0 ≤ h z) → (∀ z, h z ≤ 1) →
      ∫ y, h (t₀ y) * g y = ∫ z, h z * (∫ y₁ in suppY₁, g (y₁, y₀Inv z y₁) * |jac z y₁|)) :
    let m := fun z ↦ ∫ y₁ in suppY₁, g (y₁, y₀Inv z y₁) * |jac z y₁|
    Integrable m volume ∧
      (pairLaw g).map t₀ = volume.withDensity (fun z ↦ ENNReal.ofReal (m z)) := by
  intro m
  have hg_jd := ((isSupportedJointDensity_iff dom g).mp hg).1
  have hg_nn := ((isJointDensity_iff g).mp hg_jd).2.1
  have hm_nn : ∀ z, 0 ≤ m z := fun z ↦ integral_nonneg fun _ ↦ mul_nonneg (hg_nn _) (abs_nonneg _)
  have hm_int : Integrable m volume := by
    have h1 := hchange (fun _ ↦ 1) measurable_const (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
    simp only [one_mul] at h1; rw [((isJointDensity_iff g).mp hg_jd).2.2] at h1
    exact Integrable.of_integral_ne_zero (by linarith)
  refine ⟨hm_int, Measure.ext fun B hB ↦ ?_⟩
  have _ := isProbabilityMeasure_pairLaw hg_jd
  have _ : IsProbabilityMeasure ((pairLaw g).map t₀) :=
    ⟨by rw [Measure.map_apply ht₀ .univ, preimage_univ, measure_univ]⟩
  have hreal : ((pairLaw g).map t₀).real B = ∫ z in B, m z := by
    rw [Measure.real, Measure.map_apply ht₀ hB, ← Measure.real,
      pairLaw_real_eq_integral_indicator hg_jd (ht₀ hB),
      show (fun y ↦ (t₀ ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) y * g y) =
        fun y ↦ B.indicator (fun _ ↦ (1 : ℝ)) (t₀ y) * g y by
        ext y; by_cases hy : t₀ y ∈ B <;> simp [hy],
      hchange (B.indicator fun _ ↦ 1) (measurable_const.indicator hB)
        (fun _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        (fun z ↦ by by_cases hz : z ∈ B <;> simp [hz]), ← integral_indicator hB]
    congr 1 with z; dsimp only [m]; by_cases hz : z ∈ B <;> simp [hz]
  rw [withDensity_apply _ hB,
    ← ofReal_integral_eq_lintegral_ofReal hm_int.integrableOn (Eventually.of_forall hm_nn),
    ← hreal, Measure.real, ENNReal.ofReal_toReal (measure_ne_top _ B)]

private theorem withDensity_ofReal_ae_eq {f g : ℝ → ℝ} (hf : Integrable f volume)
    (hg : Integrable g volume) (hfn : ∀ x, 0 ≤ f x) (hgn : ∀ x, 0 ≤ g x)
    (hIic : ∀ z, ∫ w in Iic z, f w = ∫ w in Iic z, g w) : f =ᵐ[volume] g := by
  have _ := isFiniteMeasure_withDensity_ofReal hf.2
  have _ := isFiniteMeasure_withDensity_ofReal hg.2
  have hmeas : volume.withDensity (fun w ↦ ENNReal.ofReal (f w)) =
      volume.withDensity (fun w ↦ ENNReal.ofReal (g w)) := Measure.ext_of_Iic _ _ fun z ↦ by
    rw [withDensity_apply _ measurableSet_Iic, withDensity_apply _ measurableSet_Iic,
      ← ofReal_integral_eq_lintegral_ofReal hf.integrableOn (Eventually.of_forall hfn),
      ← ofReal_integral_eq_lintegral_ofReal hg.integrableOn (Eventually.of_forall hgn), hIic z]
  refine Integrable.ae_eq_of_forall_setIntegral_eq f g hf hg fun s hs _ ↦ ?_
  have h := congrArg (fun ν : Measure ℝ ↦ (ν s).toReal) hmeas
  change (volume.withDensity (fun w ↦ ENNReal.ofReal (f w)) s).toReal =
    (volume.withDensity (fun w ↦ ENNReal.ofReal (g w)) s).toReal at h
  rwa [withDensity_apply _ hs, withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal hf.integrableOn (Eventually.of_forall hfn),
    ← ofReal_integral_eq_lintegral_ofReal hg.integrableOn (Eventually.of_forall hgn),
    ENNReal.toReal_ofReal (setIntegral_nonneg hs fun w _ ↦ hfn w),
    ENNReal.toReal_ofReal (setIntegral_nonneg hs fun w _ ↦ hgn w)] at h

/-- Marginal Jacobian integral characterization of `equivClass3`. -/
theorem mem_equivClass3_iff_marginal_jacobian {Ψ : Type*} {dom : Set (ℝ × ℝ)} {t : ℝ × ℝ → ℝ}
    (ht : Measurable t) {F_Z f_Z : Ψ → ℝ → ℝ} (ψ₀ : Ψ) {y₀Inv jac : ℝ → ℝ → ℝ} {suppY₁ : Set ℝ}
    {g : ℝ × ℝ → ℝ} (hg : IsSupportedJointDensity dom g)
    (hchange : ∀ h : ℝ → ℝ, Measurable h → (∀ z, 0 ≤ h z) → (∀ z, h z ≤ 1) →
      ∫ y, h (t y) * g y = ∫ z, h z * (∫ y₁ in suppY₁, g (y₁, y₀Inv z y₁) * |jac z y₁|))
    (hfZ_int : Integrable (f_Z ψ₀) volume) (hfZ_nn : ∀ z, 0 ≤ f_Z ψ₀ z)
    (hFZ_cdf : ∀ z, F_Z ψ₀ z = ∫ w in Iic z, f_Z ψ₀ w) :
    g ∈ equivClass3 dom t F_Z ψ₀ ↔
      (fun z ↦ ∫ y₁ in suppY₁, g (y₁, y₀Inv z y₁) * |jac z y₁|) =ᵐ[volume] f_Z ψ₀ := by
  obtain ⟨hm_int, hmap⟩ := map_eq_withDensity_of_marginal_jacobian hg ht hchange
  let m := fun z ↦ ∫ y₁ in suppY₁, g (y₁, y₀Inv z y₁) * |jac z y₁|
  have hg_nn := ((isJointDensity_iff g).mp ((isSupportedJointDensity_iff dom g).mp hg).1).2.1
  have hm_nn : ∀ z, 0 ≤ m z := fun z ↦ integral_nonneg fun _ ↦ mul_nonneg (hg_nn _) (abs_nonneg _)
  have _ := isProbabilityMeasure_pairLaw ((isSupportedJointDensity_iff dom g).mp hg).1
  have _ : IsProbabilityMeasure ((pairLaw g).map t) :=
    ⟨by rw [Measure.map_apply ht .univ, preimage_univ, measure_univ]⟩
  rw [mem_equivClass3_iff, and_iff_right hg]; constructor
  · intro hcdf
    refine withDensity_ofReal_ae_eq hm_int hfZ_int hm_nn hfZ_nn fun z ↦ ?_
    rw [← hFZ_cdf z, ← hcdf, cdf_eq_real, hmap, Measure.real, withDensity_apply _ measurableSet_Iic,
      ← ofReal_integral_eq_lintegral_ofReal hm_int.integrableOn (Eventually.of_forall hm_nn),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun w _ ↦ hm_nn w)]
  · intro hae; ext z
    rw [cdf_eq_real, hmap, Measure.real, withDensity_apply _ measurableSet_Iic,
      ← ofReal_integral_eq_lintegral_ofReal hm_int.integrableOn (Eventually.of_forall hm_nn),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun w _ ↦ hm_nn w),
      integral_congr_ae hae.restrict, hFZ_cdf z]

/-- Marginal Jacobian integral characterization of `equivClass4`. -/
theorem mem_equivClass4_iff_marginal_jacobian {Ψ : Type*} {dom : Set (ℝ × ℝ)}
    {t : Ψ → ℝ × ℝ → ℝ} (ψ₀ : Ψ) (ht : Measurable (t ψ₀)) {F_Z f_Z : Ψ → ℝ → ℝ}
    {y₀Inv jac : ℝ → ℝ → ℝ} {suppY₁ : Set ℝ} {g : ℝ × ℝ → ℝ} (hg : IsSupportedJointDensity dom g)
    (hchange : ∀ h : ℝ → ℝ, Measurable h → (∀ z, 0 ≤ h z) → (∀ z, h z ≤ 1) →
      ∫ y, h (t ψ₀ y) * g y = ∫ z, h z * (∫ y₁ in suppY₁, g (y₁, y₀Inv z y₁) * |jac z y₁|))
    (hfZ_int : Integrable (f_Z ψ₀) volume) (hfZ_nn : ∀ z, 0 ≤ f_Z ψ₀ z)
    (hFZ_cdf : ∀ z, F_Z ψ₀ z = ∫ w in Iic z, f_Z ψ₀ w) :
    g ∈ equivClass4 dom t F_Z ψ₀ ↔
      (fun z ↦ ∫ y₁ in suppY₁, g (y₁, y₀Inv z y₁) * |jac z y₁|) =ᵐ[volume] f_Z ψ₀ := by
  rw [mem_equivClass4_iff]
  exact (mem_equivClass3_iff (g := g)).symm.trans
    (mem_equivClass3_iff_marginal_jacobian ht ψ₀ hg hchange hfZ_int hfZ_nn hFZ_cdf)

/-! ### Reduction between Structures 3 and 4 for transformation families -/

private theorem cdf_map_strictMono_apply {ν : Measure ℝ} [IsProbabilityMeasure ν] {h : ℝ → ℝ}
    (h_cont : Continuous h) (h_strict : StrictMono h) (z : ℝ) :
    cdf (ν.map h) (h z) = cdf ν z := by
  have hpre : h ⁻¹' Iic (h z) = Iic z := by ext x; exact h_strict.le_iff_le
  rw [Measure.cdf_map ν h h_cont.measurable.aemeasurable (h z), hpre, ← cdf_eq_real]

private theorem cdf_map_strictMono_eq_iff {ν : Measure ℝ} [IsProbabilityMeasure ν] {h : ℝ → ℝ}
    (h_cont : Continuous h) (h_strict : StrictMono h) {F F₀ : ℝ → ℝ}
    (hF_mono : Monotone F) (hF_nn : ∀ w, 0 ≤ F w) (hF_le1 : ∀ w, F w ≤ 1)
    (hF : ∀ z, F (h z) = F₀ z) :
    ⇑(cdf (ν.map h)) = F ↔ ⇑(cdf ν) = F₀ := by
  constructor
  · intro heq; ext z
    rw [← cdf_map_strictMono_apply h_cont h_strict z, heq, hF z]
  · intro heq; ext w
    by_cases hlow : ∀ z, w < h z
    · have hpre : h ⁻¹' Iic w = ∅ := by
        ext z; simp only [mem_preimage, mem_Iic, mem_empty_iff_false, iff_false, not_le]
        exact hlow z
      rw [Measure.cdf_map ν h h_cont.measurable.aemeasurable w, hpre, measureReal_empty]
      symm; refine le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (hF_nn w)
      obtain ⟨z, hz⟩ := ((tendsto_cdf_atBot ν).eventually (gt_mem_nhds hε)).exists
      have hle : F w ≤ F (h z) := hF_mono (hlow z).le
      rw [hF z, ← heq] at hle; linarith
    · by_cases hhigh : ∀ z, h z < w
      · have hpre : h ⁻¹' Iic w = univ := by
          ext z; simp only [mem_preimage, mem_Iic, mem_univ, iff_true]
          exact (hhigh z).le
        rw [Measure.cdf_map ν h h_cont.measurable.aemeasurable w, hpre, probReal_univ]
        symm; refine le_antisymm (hF_le1 w) (le_of_forall_pos_le_add fun ε hε ↦ ?_)
        obtain ⟨z, hz⟩ := ((tendsto_cdf_atTop ν).eventually (lt_mem_nhds (sub_lt_self 1 hε))).exists
        have hle : F (h z) ≤ F w := hF_mono (hhigh z).le
        rw [hF z, ← heq] at hle; linarith
      · push Not at hlow hhigh
        obtain ⟨z₁, hz₁⟩ := hlow
        obtain ⟨z₂, hz₂⟩ := hhigh
        have hz12 : z₁ ≤ z₂ := h_strict.le_iff_le.mp (le_trans hz₁ hz₂)
        obtain ⟨z, _, hzw⟩ := intermediate_value_Icc hz12 h_cont.continuousOn ⟨hz₁, hz₂⟩
        rw [← hzw, cdf_map_strictMono_apply h_cont h_strict z, hF z, heq]

/-- Every Structure 3 (`IsNuisanceFreeTransform`) upgrades directly to Structure 4
(`IsParamNuisanceFreeTransform`) with parameter-independent transformation `fun _ ↦ t` and support
`fun _ ↦ suppZ`. -/
theorem IsNuisanceFreeTransform.toParamNuisanceFreeTransform {Γ Ψ : Type*} {dom : Set (ℝ × ℝ)}
    {f : Γ → Ψ → ℝ × ℝ → ℝ} {t : ℝ × ℝ → ℝ} {suppZ : Set ℝ} {F_Z : Ψ → ℝ → ℝ}
    (H : IsNuisanceFreeTransform dom f t suppZ F_Z) :
    IsParamNuisanceFreeTransform dom f (fun _ ↦ t) (fun _ ↦ suppZ) F_Z where
  isSupportedDensity := H.isSupportedDensity
  measurable_transform _ := H.measurable_transform
  cdf_map_diag γ ψ₀ := H.cdf_map_eq γ ψ₀
  continuous_cdf := H.continuous_cdf
  monotone_cdf := H.monotone_cdf
  preimage_Ioo_eq := H.preimage_Ioo_eq
  bijOn_supp := H.bijOn_supp
  identifiable_param γ ψ_star ψ₀ hcdf := by
    rw [H.cdf_map_eq γ ψ_star] at hcdf
    obtain ⟨z₀, hz₀⟩ := H.supp_nonempty
    exact H.injective_param z₀ hz₀ (congrFun hcdf z₀)

/-- For a parameter-independent transformation `fun _ ↦ t`, `replicate4` coincides identically with
`replicate3`. -/
theorem replicate4_const_eq_replicate3 {Ψ : Type*} (t : ℝ × ℝ → ℝ) (F_Z : Ψ → ℝ → ℝ) (ψ₀ : Ψ) :
    replicate4 (fun _ ↦ t) F_Z ψ₀ = replicate3 t F_Z ψ₀ := by
  ext y; simp [replicate4_apply, replicate3_apply]

/-- For a parameter-independent transformation `fun _ ↦ t`, `equivClass4` coincides identically
with `equivClass3`. -/
theorem equivClass4_const_eq_equivClass3 {Ψ : Type*} (dom : Set (ℝ × ℝ)) (t : ℝ × ℝ → ℝ)
    (F_Z : Ψ → ℝ → ℝ) (ψ₀ : Ψ) :
    equivClass4 dom (fun _ ↦ t) F_Z ψ₀ = equivClass3 dom t F_Z ψ₀ := by
  ext g; simp [mem_equivClass4_iff, mem_equivClass3_iff]

/-- Forward construction of Structure 4 (`IsParamNuisanceFreeTransform`) from Structure 3
(`IsNuisanceFreeTransform`) via parameter-indexed continuous strictly increasing bijections
`h ψ₀ : ℝ → ℝ` with `t ψ₀ = fun y ↦ h ψ₀ (t₀ y)` and `F_Z ψ₀ (h ψ₀ z) = F_Z₀ ψ₀ z`. -/
theorem IsNuisanceFreeTransform.toParamNuisanceFreeTransform_of_equiv {Γ Ψ : Type*}
    {dom : Set (ℝ × ℝ)} {f : Γ → Ψ → ℝ × ℝ → ℝ} {t₀ : ℝ × ℝ → ℝ} {suppZ₀ : Set ℝ}
    {F_Z₀ : Ψ → ℝ → ℝ} (H : IsNuisanceFreeTransform dom f t₀ suppZ₀ F_Z₀)
    {t : Ψ → ℝ × ℝ → ℝ} {suppZ : Ψ → Set ℝ} {F_Z : Ψ → ℝ → ℝ} {h : Ψ → ℝ → ℝ}
    (h_cont : ∀ ψ₀, Continuous (h ψ₀)) (h_strict : ∀ ψ₀, StrictMono (h ψ₀))
    (h_surj : ∀ ψ₀, Function.Surjective (h ψ₀))
    (ht : ∀ ψ₀, t ψ₀ = fun y ↦ h ψ₀ (t₀ y)) (hF : ∀ ψ₀ z, F_Z ψ₀ (h ψ₀ z) = F_Z₀ ψ₀ z)
    (hsupp : ∀ ψ₀, h ψ₀ '' suppZ₀ = suppZ ψ₀) :
    IsParamNuisanceFreeTransform dom f t suppZ F_Z where
  isSupportedDensity := H.isSupportedDensity
  measurable_transform ψ₀ := by
    rw [ht ψ₀]; exact (h_cont ψ₀).measurable.comp H.measurable_transform
  cdf_map_diag γ ψ₀ := by
    have _ := isProbabilityMeasure_pairLaw
      ((isSupportedJointDensity_iff dom (f γ ψ₀)).mp (H.isSupportedDensity γ ψ₀)).1
    have _ : IsProbabilityMeasure ((pairLaw (f γ ψ₀)).map t₀) :=
      ⟨by rw [Measure.map_apply H.measurable_transform .univ, preimage_univ, measure_univ]⟩
    ext w; obtain ⟨z, rfl⟩ := h_surj ψ₀ w
    have hmap : (pairLaw (f γ ψ₀)).map (t ψ₀) = ((pairLaw (f γ ψ₀)).map t₀).map (h ψ₀) := by
      rw [Measure.map_map (h_cont ψ₀).measurable H.measurable_transform, ht ψ₀]; rfl
    rw [hmap, cdf_map_strictMono_apply (h_cont ψ₀) (h_strict ψ₀) z, H.cdf_map_eq γ ψ₀, hF ψ₀ z]
  continuous_cdf ψ₀ := by
    let e : ℝ ≃o ℝ := (h_strict ψ₀).orderIsoOfSurjective (h ψ₀) (h_surj ψ₀)
    have hcomp : F_Z ψ₀ = F_Z₀ ψ₀ ∘ e.symm := by
      ext w; simp only [Function.comp_apply]
      have hw : h ψ₀ (e.symm w) = w := e.apply_symm_apply w
      rw [← hF ψ₀ (e.symm w), hw]
    rw [hcomp]; exact (H.continuous_cdf ψ₀).comp e.toHomeomorph.symm.continuous
  monotone_cdf ψ₀ := by
    let e : ℝ ≃o ℝ := (h_strict ψ₀).orderIsoOfSurjective (h ψ₀) (h_surj ψ₀)
    have hcomp : F_Z ψ₀ = F_Z₀ ψ₀ ∘ e.symm := by
      ext w; simp only [Function.comp_apply]
      have hw : h ψ₀ (e.symm w) = w := e.apply_symm_apply w
      rw [← hF ψ₀ (e.symm w), hw]
    rw [hcomp]; exact (H.monotone_cdf ψ₀).comp e.symm.monotone
  preimage_Ioo_eq ψ₀ := by
    ext w; obtain ⟨z, rfl⟩ := h_surj ψ₀ w
    rw [mem_preimage, hF ψ₀ z, ← mem_preimage, H.preimage_Ioo_eq ψ₀, ← hsupp ψ₀]
    exact ⟨fun hz ↦ ⟨z, hz, rfl⟩, fun ⟨z', hz', heq⟩ ↦ (h_strict ψ₀).injective heq ▸ hz'⟩
  bijOn_supp ψ₀ := by
    refine ⟨fun w hw ↦ ?_, fun w₁ hw₁ w₂ hw₂ heq ↦ ?_, fun u hu ↦ ?_⟩
    · rw [← hsupp ψ₀] at hw; obtain ⟨z, hz, rfl⟩ := hw
      rw [hF ψ₀ z]; exact (H.bijOn_supp ψ₀).mapsTo hz
    · rw [← hsupp ψ₀] at hw₁ hw₂
      obtain ⟨z₁, hz₁, rfl⟩ := hw₁; obtain ⟨z₂, hz₂, rfl⟩ := hw₂
      rw [hF ψ₀ z₁, hF ψ₀ z₂] at heq
      exact congrArg (h ψ₀) ((H.bijOn_supp ψ₀).injOn hz₁ hz₂ heq)
    · obtain ⟨z, hz, hzu⟩ := (H.bijOn_supp ψ₀).surjOn hu
      exact ⟨h ψ₀ z, hsupp ψ₀ ▸ ⟨z, hz, rfl⟩, (hF ψ₀ z).trans hzu⟩
  identifiable_param γ ψ_star ψ₀ hcdf := by
    have _ := isProbabilityMeasure_pairLaw
      ((isSupportedJointDensity_iff dom (f γ ψ_star)).mp (H.isSupportedDensity γ ψ_star)).1
    have _ : IsProbabilityMeasure ((pairLaw (f γ ψ_star)).map t₀) :=
      ⟨by rw [Measure.map_apply H.measurable_transform .univ, preimage_univ, measure_univ]⟩
    obtain ⟨z₀, hz₀⟩ := H.supp_nonempty
    have hmap : (pairLaw (f γ ψ_star)).map (t ψ₀) =
        ((pairLaw (f γ ψ_star)).map t₀).map (h ψ₀) := by
      rw [Measure.map_map (h_cont ψ₀).measurable H.measurable_transform, ht ψ₀]; rfl
    have heq : F_Z₀ ψ_star z₀ = F_Z₀ ψ₀ z₀ := by
      calc F_Z₀ ψ_star z₀ = cdf ((pairLaw (f γ ψ_star)).map t₀) z₀ := by rw [H.cdf_map_eq]
        _ = cdf (((pairLaw (f γ ψ_star)).map t₀).map (h ψ₀)) (h ψ₀ z₀) :=
          (cdf_map_strictMono_apply (h_cont ψ₀) (h_strict ψ₀) z₀).symm
        _ = F_Z ψ₀ (h ψ₀ z₀) := by rw [← hmap, hcdf]
        _ = F_Z₀ ψ₀ z₀ := hF ψ₀ z₀
    exact H.injective_param z₀ hz₀ heq

/-- Backward reduction from Structure 4 (`IsParamNuisanceFreeTransform`) to Structure 3
(`IsNuisanceFreeTransform`) when the parameter-indexed transformations factor as
`t ψ₀ = fun y ↦ h ψ₀ (t₀ y)` through continuous strictly increasing maps `h ψ₀`. -/
theorem IsParamNuisanceFreeTransform.toNuisanceFreeTransform_of_factorization {Γ Ψ : Type*}
    {dom : Set (ℝ × ℝ)} {f : Γ → Ψ → ℝ × ℝ → ℝ} {t : Ψ → ℝ × ℝ → ℝ} {suppZ : Ψ → Set ℝ}
    {F_Z : Ψ → ℝ → ℝ} (H : IsParamNuisanceFreeTransform dom f t suppZ F_Z)
    {t₀ : ℝ × ℝ → ℝ} (ht₀ : Measurable t₀) {suppZ₀ : Set ℝ} {F_Z₀ : Ψ → ℝ → ℝ}
    {h : Ψ → ℝ → ℝ} (h_cont : ∀ ψ₀, Continuous (h ψ₀)) (h_strict : ∀ ψ₀, StrictMono (h ψ₀))
    (ht : ∀ ψ₀, t ψ₀ = fun y ↦ h ψ₀ (t₀ y)) (hF : ∀ ψ₀ z, F_Z ψ₀ (h ψ₀ z) = F_Z₀ ψ₀ z)
    (hsupp : ∀ ψ₀, h ψ₀ '' suppZ₀ = suppZ ψ₀) (hsupp_ne : suppZ₀.Nonempty)
    (hinj : ∀ z ∈ suppZ₀, Function.Injective (fun ψ ↦ F_Z₀ ψ z)) :
    IsNuisanceFreeTransform dom f t₀ suppZ₀ F_Z₀ where
  isSupportedDensity := H.isSupportedDensity
  measurable_transform := ht₀
  cdf_map_eq γ ψ := by
    have _ := isProbabilityMeasure_pairLaw
      ((isSupportedJointDensity_iff dom (f γ ψ)).mp (H.isSupportedDensity γ ψ)).1
    have _ : IsProbabilityMeasure ((pairLaw (f γ ψ)).map t₀) :=
      ⟨by rw [Measure.map_apply ht₀ .univ, preimage_univ, measure_univ]⟩
    have hmap : (pairLaw (f γ ψ)).map (t ψ) = ((pairLaw (f γ ψ)).map t₀).map (h ψ) := by
      rw [Measure.map_map (h_cont ψ).measurable ht₀, ht ψ]; rfl
    ext z
    rw [← cdf_map_strictMono_apply (h_cont ψ) (h_strict ψ) z, ← hmap, H.cdf_map_diag γ ψ, hF ψ z]
  continuous_cdf ψ := by
    have hcomp : F_Z₀ ψ = F_Z ψ ∘ h ψ := by ext z; exact (hF ψ z).symm
    rw [hcomp]; exact (H.continuous_cdf ψ).comp (h_cont ψ)
  monotone_cdf ψ := by
    have hcomp : F_Z₀ ψ = F_Z ψ ∘ h ψ := by ext z; exact (hF ψ z).symm
    rw [hcomp]; exact (H.monotone_cdf ψ).comp (h_strict ψ).monotone
  preimage_Ioo_eq ψ := by
    ext z
    rw [mem_preimage, ← hF ψ z, ← mem_preimage, H.preimage_Ioo_eq ψ, ← hsupp ψ]
    exact ⟨fun ⟨z', hz', heq⟩ ↦ (h_strict ψ).injective heq ▸ hz', fun hz ↦ ⟨z, hz, rfl⟩⟩
  bijOn_supp ψ := by
    refine ⟨fun z hz ↦ ?_, fun z₁ hz₁ z₂ hz₂ heq ↦ ?_, fun u hu ↦ ?_⟩
    · rw [← hF ψ z]; exact (H.bijOn_supp ψ).mapsTo (hsupp ψ ▸ ⟨z, hz, rfl⟩)
    · rw [← hF ψ z₁, ← hF ψ z₂] at heq
      exact (h_strict ψ).injective ((H.bijOn_supp ψ).injOn (hsupp ψ ▸ ⟨z₁, hz₁, rfl⟩)
        (hsupp ψ ▸ ⟨z₂, hz₂, rfl⟩) heq)
    · obtain ⟨w, hw, hwu⟩ := (H.bijOn_supp ψ).surjOn hu
      rw [← hsupp ψ] at hw; obtain ⟨z, hz, rfl⟩ := hw
      exact ⟨z, hz, (hF ψ z).symm.trans hwu⟩
  supp_nonempty := hsupp_ne
  injective_param := hinj

/-- Under the factorization `t ψ₀ = fun y ↦ h ψ₀ (t₀ y)` and `F_Z ψ₀ (h ψ₀ z) = F_Z₀ ψ₀ z`,
`replicate4 t F_Z ψ₀` coincides pointwise with `replicate3 t₀ F_Z₀ ψ₀`. -/
theorem replicate4_eq_replicate3_of_factorization {Ψ : Type*} {t : Ψ → ℝ × ℝ → ℝ}
    {t₀ : ℝ × ℝ → ℝ} {F_Z F_Z₀ : Ψ → ℝ → ℝ} {h : Ψ → ℝ → ℝ} (ψ₀ : Ψ)
    (ht : t ψ₀ = fun y ↦ h ψ₀ (t₀ y)) (hF : ∀ z, F_Z ψ₀ (h ψ₀ z) = F_Z₀ ψ₀ z) :
    replicate4 t F_Z ψ₀ = replicate3 t₀ F_Z₀ ψ₀ := by
  ext y; simp [replicate4_apply, replicate3_apply, ht, hF]

/-- Under a continuous strictly increasing factorization `t ψ₀ = fun y ↦ h ψ₀ (t₀ y)` with
`F_Z ψ₀ (h ψ₀ z) = F_Z₀ ψ₀ z`, the Structure 4 equivalence class `equivClass4 dom t F_Z ψ₀`
coincides with `equivClass3 dom t₀ F_Z₀ ψ₀`. -/
theorem equivClass4_eq_equivClass3_of_factorization {Ψ : Type*} {dom : Set (ℝ × ℝ)}
    {t : Ψ → ℝ × ℝ → ℝ} {t₀ : ℝ × ℝ → ℝ} {F_Z F_Z₀ : Ψ → ℝ → ℝ} {h : Ψ → ℝ → ℝ} (ψ₀ : Ψ)
    (ht₀ : Measurable t₀) (h_cont : Continuous (h ψ₀)) (h_strict : StrictMono (h ψ₀))
    (hF_mono : Monotone (F_Z ψ₀)) (hF_nn : ∀ w, 0 ≤ F_Z ψ₀ w) (hF_le1 : ∀ w, F_Z ψ₀ w ≤ 1)
    (ht : t ψ₀ = fun y ↦ h ψ₀ (t₀ y)) (hF : ∀ z, F_Z ψ₀ (h ψ₀ z) = F_Z₀ ψ₀ z) :
    equivClass4 dom t F_Z ψ₀ = equivClass3 dom t₀ F_Z₀ ψ₀ := by
  ext g; simp only [mem_equivClass4_iff, mem_equivClass3_iff]
  refine and_congr_right fun hg ↦ ?_
  have _ := isProbabilityMeasure_pairLaw ((isSupportedJointDensity_iff dom g).mp hg).1
  have _ : IsProbabilityMeasure ((pairLaw g).map t₀) :=
    ⟨by rw [Measure.map_apply ht₀ .univ, preimage_univ, measure_univ]⟩
  have hmap : (pairLaw g).map (t ψ₀) = ((pairLaw g).map t₀).map (h ψ₀) := by
    rw [Measure.map_map h_cont.measurable ht₀, ht]; rfl
  rw [hmap]
  exact cdf_map_strictMono_eq_iff h_cont h_strict hF_mono hF_nn hF_le1 hF

private theorem propExpRatioCDF_one_mul {ψ : ℝ} (hψ : 0 < ψ) (z : ℝ) :
    propExpRatioCDF 1 (ψ * z) = propExpRatioCDF ψ z := by
  simp [propExpRatioCDF_apply, mul_pos_iff_of_pos_left hψ]

/-- Concrete instantiation of the §6.1 reduction on `propExpPairDensity`: scaling `ratioStat` by
`ψ₀.1` yields a `ψ₀`-free distribution function `propExpRatioCDF 1` satisfying Structure 4
(`IsParamNuisanceFreeTransform`). -/
theorem isParamNuisanceFreeTransform_propExp_scaled :
    IsParamNuisanceFreeTransform (Γ := {γ : ℝ // 0 < γ}) (Ψ := {ψ : ℝ // 0 < ψ})
      (Ioi 0 ×ˢ Ioi 0) (fun γ ψ ↦ propExpPairDensity γ.1 ψ.1)
      (fun ψ₀ y ↦ ψ₀.1 * ratioStat y) (fun _ ↦ Ioi 0) (fun _ ↦ propExpRatioCDF 1) :=
  isNuisanceFreeTransform_propExp.toParamNuisanceFreeTransform_of_equiv
    (h := fun (ψ₀ : {ψ : ℝ // 0 < ψ}) z ↦ ψ₀.1 * z)
    (fun _ ↦ continuous_const.mul continuous_id)
    (fun ψ₀ ↦ strictMono_mul_left_of_pos ψ₀.2)
    (fun ψ₀ w ↦ ⟨w / ψ₀.1, mul_div_cancel₀ w ψ₀.2.ne'⟩)
    (fun _ ↦ rfl)
    (fun ψ₀ z ↦ propExpRatioCDF_one_mul ψ₀.2 z)
    (fun ψ₀ ↦ by
      ext w; simp only [mem_image, mem_Ioi]
      exact ⟨fun ⟨z, hz, hzw⟩ ↦ hzw ▸ mul_pos ψ₀.2 hz,
        fun hw ↦ ⟨w / ψ₀.1, div_pos hw ψ₀.2, mul_div_cancel₀ w ψ₀.2.ne'⟩⟩)

/-- For `propExpPairDensity`, the Structure 4 replicate built from `ψ₀.1 * ratioStat` coincides
identically with the Structure 3 replicate built from `ratioStat`. -/
theorem replicate4_propExp_scaled_eq_replicate3 (ψ₀ : {ψ : ℝ // 0 < ψ}) :
    replicate4 (fun ψ : {ψ : ℝ // 0 < ψ} ↦ fun y ↦ ψ.1 * ratioStat y)
        (fun _ ↦ propExpRatioCDF 1) ψ₀ =
      replicate3 ratioStat (fun ψ : {ψ : ℝ // 0 < ψ} ↦ propExpRatioCDF ψ.1) ψ₀ :=
  replicate4_eq_replicate3_of_factorization
    (h := fun (ψ : {ψ : ℝ // 0 < ψ}) z ↦ ψ.1 * z) ψ₀ rfl (propExpRatioCDF_one_mul ψ₀.2)

/-- For `propExpPairDensity`, the Structure 4 equivalence class built from `ψ₀.1 * ratioStat`
coincides with the Structure 3 equivalence class built from `ratioStat`. -/
theorem equivClass4_propExp_scaled_eq_equivClass3 (ψ₀ : {ψ : ℝ // 0 < ψ}) :
    equivClass4 (Ioi 0 ×ˢ Ioi 0) (fun ψ : {ψ : ℝ // 0 < ψ} ↦ fun y ↦ ψ.1 * ratioStat y)
        (fun _ ↦ propExpRatioCDF 1) ψ₀ =
      equivClass3 (Ioi 0 ×ˢ Ioi 0) ratioStat
        (fun ψ : {ψ : ℝ // 0 < ψ} ↦ propExpRatioCDF ψ.1) ψ₀ := by
  have hcdf1 := (isNuisanceFreeTransform_propExp.cdf_map_eq ⟨1, zero_lt_one⟩ ⟨1, zero_lt_one⟩).symm
  exact equivClass4_eq_equivClass3_of_factorization
    (h := fun (ψ : {ψ : ℝ // 0 < ψ}) z ↦ ψ.1 * z) ψ₀
    isNuisanceFreeTransform_propExp.measurable_transform
    (continuous_const.mul continuous_id)
    (strictMono_mul_left_of_pos ψ₀.2)
    (isNuisanceFreeTransform_propExp.monotone_cdf ⟨1, zero_lt_one⟩)
    (fun w ↦ by rw [hcdf1]; exact cdf_nonneg _ w)
    (fun w ↦ by rw [hcdf1]; exact cdf_le_one _ w)
    rfl (propExpRatioCDF_one_mul ψ₀.2)

/-! ### Section 6.1 Corollary: Multi-pair detection outside `equivClass3` and `equivClass4` -/

/-- Section 6.1 Corollary (`inducedRepl20261115.tex:587-589`) for Structure 3
(`IsNuisanceFreeTransform`): across pairs `j : Fin m`, `replicate3 t F_Z ψ₀` is standard uniform
for every pair if and only if every pair's true joint density `g_star j` belongs to
`equivClass3 dom t F_Z ψ₀`. -/
theorem forall_hasLaw_replicate3_iff_forall_mem_equivClass3 {Γ Ψ : Type*} [Nonempty Γ]
    {dom : Set (ℝ × ℝ)} {f : Γ → Ψ → ℝ × ℝ → ℝ} {t : ℝ × ℝ → ℝ} {suppZ : Set ℝ}
    {F_Z : Ψ → ℝ → ℝ} (H : IsNuisanceFreeTransform dom f t suppZ F_Z) {m : ℕ}
    {g_star : Fin m → ℝ × ℝ → ℝ} (hg : ∀ j, IsSupportedJointDensity dom (g_star j)) (ψ₀ : Ψ) :
    (∀ j, HasLaw (replicate3 t F_Z ψ₀) (uniformMeasure 0 1) (pairLaw (g_star j))) ↔
      (∀ j, g_star j ∈ equivClass3 dom t F_Z ψ₀) :=
  forall_congr' fun j ↦ hasLaw_replicate3_iff_mem_equivClass3 H ψ₀ (hg j)

/-- Contrapositive form of the Section 6.1 Corollary (`inducedRepl20261115.tex:587-589`) for
Structure 3 (`IsNuisanceFreeTransform`): if some pair `g_star j` lies outside
`equivClass3 dom t F_Z ψ₀`, then `replicate3 t F_Z ψ₀` cannot be standard uniform for all pairs.
-/
theorem not_forall_hasLaw_replicate3_of_exists_notMem {Γ Ψ : Type*} [Nonempty Γ]
    {dom : Set (ℝ × ℝ)} {f : Γ → Ψ → ℝ × ℝ → ℝ} {t : ℝ × ℝ → ℝ} {suppZ : Set ℝ}
    {F_Z : Ψ → ℝ → ℝ} (H : IsNuisanceFreeTransform dom f t suppZ F_Z) {m : ℕ}
    {g_star : Fin m → ℝ × ℝ → ℝ} (hg : ∀ j, IsSupportedJointDensity dom (g_star j)) (ψ₀ : Ψ)
    (hex : ∃ j, g_star j ∉ equivClass3 dom t F_Z ψ₀) :
    ¬ ∀ j, HasLaw (replicate3 t F_Z ψ₀) (uniformMeasure 0 1) (pairLaw (g_star j)) := by
  intro h
  obtain ⟨j, hj⟩ := hex
  exact hj ((forall_hasLaw_replicate3_iff_forall_mem_equivClass3 H hg ψ₀).mp h j)

/-- Section 6.1 Corollary (`inducedRepl20261115.tex:587-589`) for Structure 4
(`IsParamNuisanceFreeTransform`): across pairs `j : Fin m`, `replicate4 t F_Z ψ₀` is standard
uniform for every pair if and only if every pair's true joint density `g_star j` belongs to
`equivClass4 dom t F_Z ψ₀`. -/
theorem forall_hasLaw_replicate4_iff_forall_mem_equivClass4 {Γ Ψ : Type*} [Nonempty Γ]
    {dom : Set (ℝ × ℝ)} {f : Γ → Ψ → ℝ × ℝ → ℝ} {t : Ψ → ℝ × ℝ → ℝ} {suppZ : Ψ → Set ℝ}
    {F_Z : Ψ → ℝ → ℝ} (H : IsParamNuisanceFreeTransform dom f t suppZ F_Z) {m : ℕ}
    {g_star : Fin m → ℝ × ℝ → ℝ} (hg : ∀ j, IsSupportedJointDensity dom (g_star j)) (ψ₀ : Ψ) :
    (∀ j, HasLaw (replicate4 t F_Z ψ₀) (uniformMeasure 0 1) (pairLaw (g_star j))) ↔
      (∀ j, g_star j ∈ equivClass4 dom t F_Z ψ₀) :=
  forall_congr' fun j ↦ hasLaw_replicate4_iff_mem_equivClass4 H ψ₀ (hg j)

/-- Contrapositive form of the Section 6.1 Corollary (`inducedRepl20261115.tex:587-589`) for
Structure 4 (`IsParamNuisanceFreeTransform`): if some pair `g_star j` lies outside
`equivClass4 dom t F_Z ψ₀`, then `replicate4 t F_Z ψ₀` cannot be standard uniform for all pairs.
-/
theorem not_forall_hasLaw_replicate4_of_exists_notMem {Γ Ψ : Type*} [Nonempty Γ]
    {dom : Set (ℝ × ℝ)} {f : Γ → Ψ → ℝ × ℝ → ℝ} {t : Ψ → ℝ × ℝ → ℝ} {suppZ : Ψ → Set ℝ}
    {F_Z : Ψ → ℝ → ℝ} (H : IsParamNuisanceFreeTransform dom f t suppZ F_Z) {m : ℕ}
    {g_star : Fin m → ℝ × ℝ → ℝ} (hg : ∀ j, IsSupportedJointDensity dom (g_star j)) (ψ₀ : Ψ)
    (hex : ∃ j, g_star j ∉ equivClass4 dom t F_Z ψ₀) :
    ¬ ∀ j, HasLaw (replicate4 t F_Z ψ₀) (uniformMeasure 0 1) (pairLaw (g_star j)) := by
  intro h
  obtain ⟨j, hj⟩ := hex
  exact hj ((forall_hasLaw_replicate4_iff_forall_mem_equivClass4 H hg ψ₀).mp h j)

end Papers.arxiv_2603_27718
