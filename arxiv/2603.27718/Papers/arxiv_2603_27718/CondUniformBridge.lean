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

public import Papers.arxiv_2603_27718.Defs
import Mathlib.MeasureTheory.Measure.WithDensity
import Papers.arxiv_2603_27718.PairMeasures

/-!
# Conditional-Uniformity Bridge for Co-Sufficiency Structures (`k = 1, 2`)

This module formalizes the bridge theorem `condUniform_iff_ae_condDensity` (supporting Section 6.1
`structureSuff1`–`structureSuff2`, `propPairs`, and Appendix D–E, `inducedRepl20261115.tex`,
lines 540–585 and 1053–1118) from H. S. Battey and N. Reid, *Induced replication and the
assessment of models* (`arXiv:2603.27718v3`), under standard Lean axioms: almost-everywhere
equality of the conditional density of `Y₁` given a statistic `s₀` holds on positive-marginal
fibers if and only if `(FCond₀ (s₀ y) y.1, s₀ y)` has the independent product distribution
`uniformMeasure 0 1 × (pairLaw g).map s₀`.
-/

public section

namespace Papers.arxiv_2603_27718

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped ENNReal Topology

/-! ### Co-sufficiency conditional-uniformity bridge (`k = 1, 2`) -/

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

/-- Bridge between almost-everywhere conditional-density equality given a statistic `s₀` and joint
product independence `(FCond₀ (s₀ y) y.1, s₀ y) ~ uniformMeasure 0 1 × (pairLaw g).map s₀`. -/
theorem condUniform_iff_ae_condDensity {dom : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ}
    (hg : IsSupportedJointDensity dom g) {s₀ : ℝ × ℝ → ℝ} (hs₀ : Measurable s₀)
    {y₀Inv jac : ℝ → ℝ → ℝ} {suppS₀ : Set ℝ} (hsuppS : NullMeasurableSet suppS₀ volume)
    {suppY₁₀ : ℝ → Set ℝ} {fCond₀ FCond₀ : ℝ → ℝ → ℝ}
    (hFC : Measurable (fun p : ℝ × ℝ ↦ FCond₀ p.2 p.1))
    (hchange : ∀ h : ℝ × ℝ → ℝ, Measurable h → (∀ p, 0 ≤ h p) → (∀ p, h p ≤ 1) →
      ∫ y, h (y.1, s₀ y) * g y =
        ∫ sv in suppS₀, ∫ y₁ in suppY₁₀ sv, h (y₁, sv) * (g (y₁, y₀Inv sv y₁) * |jac sv y₁|))
    (hfC_nn : ∀ sv y₁, 0 ≤ fCond₀ sv y₁)
    (hfC_out : ∀ sv y₁, y₁ ∉ suppY₁₀ sv → fCond₀ sv y₁ = 0)
    (hFC_int : ∀ sv ∈ suppS₀, ∀ y₁, FCond₀ sv y₁ = ∫ w in Iic y₁, fCond₀ sv w)
    (hFC_mono : ∀ sv ∈ suppS₀, Monotone (FCond₀ sv))
    (hFC_pre : ∀ sv ∈ suppS₀, FCond₀ sv ⁻¹' Ioo 0 1 = suppY₁₀ sv)
    (hFC_bij : ∀ sv ∈ suppS₀, BijOn (FCond₀ sv) (suppY₁₀ sv) (Ioo 0 1)) :
    (∀ᵐ sv ∂(volume.restrict suppS₀),
        0 < (∫ w in suppY₁₀ sv, g (w, y₀Inv sv w) * |jac sv w|) →
        ∀ᵐ y₁ ∂(volume.restrict (suppY₁₀ sv)),
          (g (y₁, y₀Inv sv y₁) * |jac sv y₁|) /
            (∫ w in suppY₁₀ sv, g (w, y₀Inv sv w) * |jac sv w|) = fCond₀ sv y₁) ↔
      (pairLaw g).map (fun y ↦ (FCond₀ (s₀ y) y.1, s₀ y)) =
        (uniformMeasure 0 1).prod ((pairLaw g).map s₀) := by
  let q : ℝ → ℝ → ℝ := fun sv y₁ ↦ g (y₁, y₀Inv sv y₁) * |jac sv y₁|
  let m : ℝ → ℝ := fun sv ↦ ∫ w in suppY₁₀ sv, q sv w
  let U₀ : ℝ × ℝ → ℝ := fun y ↦ FCond₀ (s₀ y) y.1
  have hg_jd := ((isSupportedJointDensity_iff dom g).mp hg).1
  have hg_nn := ((isJointDensity_iff g).mp hg_jd).2.1
  have hq_nn : ∀ sv w, 0 ≤ q sv w := fun sv w ↦ mul_nonneg (hg_nn _) (abs_nonneg _)
  have hm_nn : ∀ sv, 0 ≤ m sv := fun sv ↦ integral_nonneg fun w ↦ hq_nn sv w
  have hm_int : Integrable m (volume.restrict suppS₀) := by
    have h1 := hchange (fun _ ↦ 1) measurable_const (fun _ ↦ zero_le_one) (fun _ ↦ le_rfl)
    simp only [one_mul] at h1; rw [((isJointDensity_iff g).mp hg_jd).2.2] at h1
    exact Integrable.of_integral_ne_zero (by linarith)
  have hU₀ : Measurable U₀ := hFC.comp (measurable_fst.prodMk hs₀)
  have hUS : Measurable (fun y ↦ (U₀ y, s₀ y)) := hU₀.prodMk hs₀
  have _ := isProbabilityMeasure_pairLaw hg_jd
  have _ : IsProbabilityMeasure ((pairLaw g).map (fun y ↦ (U₀ y, s₀ y))) :=
    ⟨by rw [Measure.map_apply hUS .univ, preimage_univ, measure_univ]⟩
  have _ : IsProbabilityMeasure ((pairLaw g).map s₀) :=
    ⟨by rw [Measure.map_apply hs₀ .univ, preimage_univ, measure_univ]⟩
  have h_test : ∀ (φ : ℝ → ℝ → ℝ) (_ : Measurable (fun p : ℝ × ℝ ↦ φ p.2 p.1))
      (_ : ∀ sv y₁, 0 ≤ φ sv y₁) (_ : ∀ sv y₁, φ sv y₁ ≤ 1) {B : Set ℝ} (_ : MeasurableSet B),
      ∫ y, B.indicator (fun _ ↦ (1 : ℝ)) (s₀ y) * φ (s₀ y) y.1 * g y =
        ∫ sv in suppS₀ ∩ B, ∫ y₁ in suppY₁₀ sv, φ sv y₁ * q sv y₁ := fun φ hφ hφ0 hφ1 B hB ↦ by
    let h : ℝ × ℝ → ℝ := fun p ↦ B.indicator (fun _ ↦ (1 : ℝ)) p.2 * φ p.2 p.1
    have hc := hchange h (((measurable_const.indicator hB).comp measurable_snd).mul hφ)
      (fun p ↦ mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _) (hφ0 p.2 p.1))
      (fun p ↦ by
        by_cases hp : p.2 ∈ B
        · simpa [h, hp] using hφ1 p.2 p.1
        · simp [h, hp])
    simp only [h] at hc
    rw [hc, ← integral_indicator₀ hsuppS, ← integral_indicator₀ (hsuppS.inter hB.nullMeasurableSet)]
    congr 1 with sv; by_cases hsv : sv ∈ suppS₀ <;> by_cases hBsv : sv ∈ B <;> simp [hsv, hBsv, q]
  have hS_real : ∀ {B : Set ℝ}, MeasurableSet B →
      ((pairLaw g).map s₀).real B = ∫ sv in suppS₀ ∩ B, m sv := fun {B} hB ↦ by
    rw [Measure.real, Measure.map_apply hs₀ hB, ← Measure.real,
      pairLaw_real_eq_integral_indicator hg_jd (hs₀ hB),
      show (fun y ↦ (s₀ ⁻¹' B).indicator (fun _ ↦ (1 : ℝ)) y * g y) =
        fun y ↦ B.indicator (fun _ ↦ (1 : ℝ)) (s₀ y) * 1 * g y by
        ext y; by_cases hy : s₀ y ∈ B <;> simp [hy],
      h_test (fun _ _ ↦ 1) measurable_const (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_rfl) hB]
    simp [m]
  have hU_in_Ioo : (pairLaw g) {y | U₀ y ∉ Ioo 0 1} = 0 := by
    have hr : (pairLaw g).real (U₀ ⁻¹' (Ioo 0 1)ᶜ) = 0 := by
      rw [pairLaw_real_eq_integral_indicator hg_jd (hU₀ measurableSet_Ioo.compl),
        show (fun y ↦ (U₀ ⁻¹' (Ioo 0 1)ᶜ).indicator (fun _ ↦ (1 : ℝ)) y * g y) = fun y ↦
          univ.indicator (fun _ ↦ (1 : ℝ)) (s₀ y) *
            ((Ioo (0 : ℝ) 1)ᶜ.indicator (fun _ ↦ (1 : ℝ)) (FCond₀ (s₀ y) y.1)) * g y by
          ext y; by_cases hy : U₀ y ∈ Ioo 0 1 <;> simp [U₀, hy],
        h_test (fun sv y₁ ↦ (Ioo (0 : ℝ) 1)ᶜ.indicator (fun _ ↦ (1 : ℝ)) (FCond₀ sv y₁))
          (((measurable_const (a := (1 : ℝ))).indicator measurableSet_Ioo.compl).comp hFC)
          (fun _ _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _)
          (fun _ _ ↦ by rw [indicator_apply]; split_ifs <;> norm_num) .univ, inter_univ]
      exact setIntegral_eq_zero_of_forall_eq_zero fun sv hsv ↦
        setIntegral_eq_zero_of_forall_eq_zero fun y₁ hy₁ ↦ by simp [(hFC_bij sv hsv).mapsTo hy₁]
    rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hr; exact hr.resolve_right (measure_ne_top _ _)
  have h_rect_Iic : ∀ (u : ℝ) {B : Set ℝ}, MeasurableSet B →
      ((pairLaw g).map (fun y ↦ (U₀ y, s₀ y))).real (Iic u ×ˢ B) =
        ∫ sv in suppS₀ ∩ B, ∫ y₁ in suppY₁₀ sv,
          (Iic u).indicator (fun _ ↦ (1 : ℝ)) (FCond₀ sv y₁) * q sv y₁ := fun u B hB ↦ by
    rw [Measure.real, Measure.map_apply hUS (measurableSet_Iic.prod hB), ← Measure.real,
      pairLaw_real_eq_integral_indicator hg_jd (hUS (measurableSet_Iic.prod hB)),
      show (fun y ↦ ((fun y ↦ (U₀ y, s₀ y)) ⁻¹' (Iic u ×ˢ B)).indicator (fun _ ↦ (1 : ℝ)) y *
          g y) = fun y ↦ B.indicator (fun _ ↦ (1 : ℝ)) (s₀ y) *
          (Iic u).indicator (fun _ ↦ (1 : ℝ)) (FCond₀ (s₀ y) y.1) * g y by
        ext y; by_cases hyB : s₀ y ∈ B <;> by_cases hyu : FCond₀ (s₀ y) y.1 ≤ u <;>
          simp [U₀, hyB, hyu],
      h_test (fun sv y₁ ↦ (Iic u).indicator (fun _ ↦ (1 : ℝ)) (FCond₀ sv y₁))
        (((measurable_const (a := (1 : ℝ))).indicator measurableSet_Iic).comp hFC)
        (fun _ _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _)
        (fun _ _ ↦ by rw [indicator_apply]; split_ifs <;> norm_num) hB]
  have hmeas_supp : ∀ sv ∈ suppS₀, MeasurableSet (suppY₁₀ sv) := fun sv hsv ↦ by
    rw [← hFC_pre sv hsv]
    exact (hFC.comp (measurable_id.prodMk measurable_const)) measurableSet_Ioo
  have hpre_Iic : ∀ sv ∈ suppS₀, ∀ z ∈ suppY₁₀ sv,
      Iic z ∩ suppY₁₀ sv = suppY₁₀ sv ∩ (FCond₀ sv ⁻¹' Iic (FCond₀ sv z)) := fun sv hsv z hz ↦ by
    ext y₁; simp only [mem_inter_iff, mem_Iic, mem_preimage]
    exact ⟨fun ⟨hle, hy₁⟩ ↦ ⟨hy₁, hFC_mono sv hsv hle⟩, fun ⟨hy₁, hFu⟩ ↦
      ⟨not_lt.mp fun hlt ↦ hlt.ne ((hFC_bij sv hsv).injOn hz hy₁
        (le_antisymm (hFC_mono sv hsv hlt.le) hFu)), hy₁⟩⟩
  constructor
  · intro hae
    let M : ℝ → ℝ := hm_int.1.mk m; let Z : Set ℝ := {sv | M sv ≤ 0}
    have hZ : MeasurableSet Z := hm_int.1.stronglyMeasurable_mk.measurable measurableSet_Iic
    have hSZ_zero : ((pairLaw g).map s₀) Z = 0 := by
      have hr : ((pairLaw g).map s₀).real Z = 0 := by
        rw [hS_real hZ]; refine setIntegral_eq_zero_of_ae_eq_zero ?_
        filter_upwards [ae_imp_of_ae_restrict (ae_restrict_of_ae_restrict_of_subset
          (inter_subset_left : suppS₀ ∩ Z ⊆ suppS₀) hm_int.1.ae_eq_mk)] with sv hMeq ⟨hsv, hsvZ⟩
        exact le_antisymm (by rw [hMeq ⟨hsv, hsvZ⟩]; exact hsvZ) (hm_nn sv)
      rw [Measure.real, ENNReal.toReal_eq_zero_iff] at hr
      exact hr.resolve_right (measure_ne_top _ _)
    refine Measure.ext_prod fun {A B} hA hB ↦ ?_
    have hsplit : ∀ (μ : Measure (ℝ × ℝ)) [IsProbabilityMeasure μ],
        (μ.map Prod.snd) Z = 0 → μ (A ×ˢ B) = μ (A ×ˢ (B \ Z)) := fun μ _ hZμ ↦ by
      have hu : A ×ˢ (B \ Z) ∪ A ×ˢ (B ∩ Z) = A ×ˢ B := by
        ext ⟨_, _⟩; simp only [mem_union, mem_prod, Set.mem_sdiff, mem_inter_iff]; tauto
      have hn : μ (A ×ˢ (B ∩ Z)) = 0 := measure_mono_null (fun ⟨_, _⟩ h ↦ h.2.2)
        (by rwa [← Measure.map_apply measurable_snd hZ])
      rw [← hu, measure_union (disjoint_left.mpr fun ⟨_, _⟩ h1 h2 ↦ h1.2.2 h2.2.2)
        (hA.prod (hB.inter hZ)), hn, add_zero]
    rw [hsplit _ (by rwa [Measure.map_map measurable_snd hUS]),
      hsplit _ (by simpa [Measure.map_snd_prod, measure_univ] using hSZ_zero), Measure.prod_prod]
    let B' := B \ Z; have hB' : MeasurableSet B' := hB.diff hZ
    have h_fst_eq : (((pairLaw g).map (fun y ↦ (U₀ y, s₀ y))).restrict (univ ×ˢ B')).map Prod.fst =
        ((pairLaw g).map s₀ B') • uniformMeasure 0 1 := by
      have _ : IsFiniteMeasure
          ((((pairLaw g).map (fun y ↦ (U₀ y, s₀ y))).restrict (univ ×ˢ B')).map Prod.fst) :=
        ⟨by rw [Measure.map_apply measurable_fst .univ, preimage_univ,
              Measure.restrict_apply .univ, univ_inter]
            exact lt_of_le_of_lt (measure_mono (subset_univ _)) (measure_lt_top _ _)⟩
      have _ := Measure.smul_finite (uniformMeasure 0 1) (measure_ne_top ((pairLaw g).map s₀) B')
      refine Measure.ext_of_Iic _ _ fun u ↦ ?_
      rw [Measure.map_apply measurable_fst measurableSet_Iic,
        Measure.restrict_apply (measurable_fst measurableSet_Iic),
        show Prod.fst ⁻¹' Iic u ∩ univ ×ˢ B' = Iic u ×ˢ B' by ext ⟨_, _⟩; simp, smul_apply,
        smul_eq_mul, ← ENNReal.ofReal_toReal (measure_ne_top ((pairLaw g).map s₀) B'),
        ← ENNReal.ofReal_toReal (measure_ne_top (uniformMeasure 0 1) (Iic u)),
        ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ← ENNReal.ofReal_toReal (measure_ne_top ((pairLaw g).map (fun y ↦ (U₀ y, s₀ y))) _),
        ← Measure.real_def, ← Measure.real_def, ← Measure.real_def,
        ← cdf_eq_real, cdf_uniformMeasure zero_lt_one u]
      congr 1; by_cases hu0 : u ≤ 0
      · rw [ite_eq_left_iff.mpr fun h ↦ (h hu0).elim, mul_zero, Measure.real,
          Measure.map_apply hUS (measurableSet_Iic.prod hB')]
        simp [measure_mono_null (fun y (hy : y ∈ (fun y ↦ (U₀ y, s₀ y)) ⁻¹' (Iic u ×ˢ B')) ↦
          show U₀ y ∉ Ioo 0 1 from fun h01 ↦ not_le.mpr h01.1 (le_trans hy.1 hu0)) hU_in_Ioo]
      · push Not at hu0; by_cases hu1 : 1 ≤ u
        · rw [ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hu0 h).elim,
            ite_eq_left_iff.mpr fun h ↦ (h hu1).elim, mul_one, Measure.real, Measure.real,
            Measure.map_apply hUS (measurableSet_Iic.prod hB'), Measure.map_apply hs₀ hB']
          refine congrArg ENNReal.toReal (measure_congr ?_)
          filter_upwards [compl_mem_ae_iff.mpr hU_in_Ioo] with y hy
          simp only [mem_compl_iff, mem_ofPred_eq, not_not, mem_Ioo] at hy
          simp [mem_preimage, mem_prod, mem_Iic, le_trans hy.2.le hu1]
        · push Not at hu1
          rw [ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hu0 h).elim,
            ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hu1 h).elim, sub_zero,
            h_rect_Iic u hB', hS_real hB', mul_comm, ← integral_const_mul]
          refine setIntegral_congr_ae₀ (hsuppS.inter hB'.nullMeasurableSet) ?_
          filter_upwards [ae_imp_of_ae_restrict
            (ae_restrict_of_ae_restrict_of_subset inter_subset_left hm_int.1.ae_eq_mk),
            ae_imp_of_ae_restrict (ae_restrict_of_ae_restrict_of_subset inter_subset_left hae)] with
              sv hMeq hae_sv ⟨hsv, hsvB'⟩
          have hm_pos : 0 < m sv := by
            by_contra hle; push Not at hle
            exact hsvB'.2 (show M sv ≤ 0 by dsimp [M]; rw [← hMeq ⟨hsv, hsvB'⟩]; exact hle)
          have hq_eq : (fun y₁ ↦ (Iic u).indicator (fun _ ↦ (1 : ℝ)) (FCond₀ sv y₁) * q sv y₁)
              =ᵐ[volume.restrict (suppY₁₀ sv)] fun y₁ ↦
                (Iic u).indicator (fun _ ↦ (1 : ℝ)) (FCond₀ sv y₁) * (m sv * fCond₀ sv y₁) := by
            filter_upwards [hae_sv ⟨hsv, hsvB'⟩ hm_pos] with y₁ hy₁
            have hy₁' : q sv y₁ / m sv = fCond₀ sv y₁ := hy₁
            rw [← hy₁']; field_simp [hm_pos.ne']
          rw [integral_congr_ae hq_eq]
          rcases (hFC_bij sv hsv).surjOn ⟨hu0, hu1⟩ with ⟨yu, hyu, hyu_eq⟩
          have hmeas_pre : MeasurableSet (suppY₁₀ sv ∩ (FCond₀ sv ⁻¹' Iic u)) :=
            (hmeas_supp sv hsv).inter ((hFC.comp (measurable_id.prodMk measurable_const))
              measurableSet_Iic)
          have hsub : ∫ y₁ in suppY₁₀ sv, (Iic u).indicator (fun _ ↦ (1 : ℝ)) (FCond₀ sv y₁) *
                (m sv * fCond₀ sv y₁) = m sv * ∫ y₁ in Iic yu, fCond₀ sv y₁ := by
            rw [← integral_const_mul]; symm
            rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := suppY₁₀ sv)
              (fun w hw ↦ by simp [hfC_out sv w hw]),
              Measure.restrict_restrict (hmeas_supp sv hsv), inter_comm (suppY₁₀ sv) (Iic yu),
              hpre_Iic sv hsv yu hyu, hyu_eq, ← integral_indicator hmeas_pre,
              ← integral_indicator (hmeas_supp sv hsv)]
            congr 1 with y₁; by_cases hy₁ : y₁ ∈ suppY₁₀ sv <;>
              by_cases hFu : FCond₀ sv y₁ ≤ u <;> simp [hy₁, hFu, mul_comm]
          rw [hsub, ← hFC_int sv hsv yu, hyu_eq, mul_comm]; norm_num
    have hA_eval := congrArg (fun ν : Measure ℝ ↦ ν A) h_fst_eq; dsimp only [B'] at hA_eval
    rwa [Measure.map_apply measurable_fst hA, Measure.restrict_apply (measurable_fst hA),
      show Prod.fst ⁻¹' A ∩ univ ×ˢ (B \ Z) = A ×ˢ (B \ Z) by ext ⟨_, _⟩; simp,
      smul_apply, smul_eq_mul, mul_comm] at hA_eval
  · intro hprod
    have hq_rat : ∀ r : ℚ, (r : ℝ) ∈ Ioo 0 1 → ∀ᵐ sv ∂(volume.restrict suppS₀),
        (∫ y₁ in suppY₁₀ sv, (Iic (r : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (FCond₀ sv y₁) * q sv y₁)
          = (r : ℝ) * m sv := by
      intro r hr
      let I_r : ℝ → ℝ := fun sv ↦
        ∫ y₁ in suppY₁₀ sv, (Iic (r : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (FCond₀ sv y₁) * q sv y₁
      have hI_int : Integrable I_r (volume.restrict suppS₀) := by
        have h_tot := h_test (fun sv y₁ ↦ (Iic (r : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (FCond₀ sv y₁))
          (((measurable_const (a := (1 : ℝ))).indicator measurableSet_Iic).comp hFC)
          (fun _ _ ↦ indicator_nonneg (fun _ _ ↦ zero_le_one) _)
          (fun _ _ ↦ by rw [indicator_apply]; split_ifs <;> norm_num) .univ
        rw [inter_univ] at h_tot
        have hrhs : ∫ y, univ.indicator (fun _ ↦ (1 : ℝ)) (s₀ y) *
            (Iic (r : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (FCond₀ (s₀ y) y.1) * g y = (r : ℝ) := by
          rw [show (fun y ↦ univ.indicator (fun _ ↦ (1 : ℝ)) (s₀ y) *
              (Iic (r : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (FCond₀ (s₀ y) y.1) * g y) = fun y ↦
              ((fun y ↦ (U₀ y, s₀ y)) ⁻¹' (Iic (r : ℝ) ×ˢ univ)).indicator (fun _ ↦ 1) y * g y by
              ext y; by_cases hy : U₀ y ≤ r <;> simp [U₀, hy],
            ← pairLaw_real_eq_integral_indicator hg_jd (hUS (measurableSet_Iic.prod .univ)),
            Measure.real, ← Measure.map_apply hUS (measurableSet_Iic.prod .univ), hprod,
            Measure.prod_prod, measure_univ, mul_one, ← Measure.real, ← cdf_eq_real,
            cdf_uniformMeasure zero_lt_one (r : ℝ)]
          simp [not_le.mpr hr.1, hr.2]
        rw [hrhs] at h_tot; exact Integrable.of_integral_ne_zero (by linarith [hr.1])
      refine Integrable.ae_eq_of_forall_setIntegral_eq I_r (fun sv ↦ (r : ℝ) * m sv) hI_int
        (hm_int.const_mul (r : ℝ)) fun B hB _ ↦ ?_
      rw [Measure.restrict_restrict hB, inter_comm B suppS₀, ← h_rect_Iic (r : ℝ) hB,
        integral_const_mul, ← hS_real hB, Measure.real, Measure.real, hprod, Measure.prod_prod,
        ENNReal.toReal_mul, ← Measure.real_def, ← Measure.real_def, ← cdf_eq_real,
        cdf_uniformMeasure zero_lt_one (r : ℝ)]
      simp [not_le.mpr hr.1, hr.2]
    have hq_all : ∀ᵐ sv ∂(volume.restrict suppS₀), ∀ r : ℚ, (r : ℝ) ∈ Ioo 0 1 →
        (∫ y₁ in suppY₁₀ sv, (Iic (r : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (FCond₀ sv y₁) * q sv y₁)
          = (r : ℝ) * m sv := ae_all_iff.mpr fun r ↦ by
      by_cases hr : (r : ℝ) ∈ Ioo 0 1
      · filter_upwards [hq_rat r hr] with sv hsv _; exact hsv
      · exact Eventually.of_forall fun _ h ↦ (hr h).elim
    filter_upwards [ae_restrict_mem₀ hsuppS, hq_all] with sv hsv hrat hm_pos
    have hq_int : IntegrableOn (q sv) (suppY₁₀ sv) volume :=
      Integrable.of_integral_ne_zero hm_pos.ne'
    have hq_all_real : ∀ u ∈ Ioo (0 : ℝ) 1,
        (∫ y₁ in suppY₁₀ sv, (Iic u).indicator (fun _ ↦ (1 : ℝ)) (FCond₀ sv y₁) * q sv y₁) =
          u * m sv := by
      intro u hu
      have hseq : ∀ n : ℕ, ∃ r : ℚ, (r : ℝ) ∈ Ioo u (min 1 (u + 1 / ((n : ℝ) + 2))) := fun n ↦
        exists_rat_btwn (lt_min hu.2 (by linarith [(by positivity : 0 < 1 / ((n : ℝ) + 2))]))
      choose r hr using hseq
      have htend_u : Tendsto (fun n : ℕ ↦ u + 1 / ((n : ℝ) + 2)) atTop (𝓝 u) := by
        simpa using tendsto_const_nhds.add (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1)).congr fun n ↦ by simp [one_div]; ring)
      have hr_tend : Tendsto (fun n ↦ (r n : ℝ)) atTop (𝓝 u) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend_u
          (fun n ↦ (hr n).1.le) (fun n ↦ (hr n).2.le.trans (min_le_right _ _))
      refine tendsto_nhds_unique (tendsto_integral_of_dominated_convergence (q sv) (fun n ↦
        (hq_int.bdd_mul (((measurable_const (a := (1 : ℝ))).indicator measurableSet_Iic).comp
          (hFC.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable
          (Eventually.of_forall fun y₁ ↦ show
            ‖(Iic (r n : ℝ)).indicator (fun _ ↦ (1 : ℝ)) (FCond₀ sv y₁)‖ ≤ (1 : ℝ) from by
              rw [Real.norm_of_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _),
                indicator_apply]
              split_ifs <;> norm_num)).1) hq_int
        (fun n ↦ Eventually.of_forall fun y₁ ↦ by
          dsimp only [Function.comp_apply, id_eq]
          rw [Real.norm_of_nonneg (mul_nonneg (indicator_nonneg (fun _ _ ↦ zero_le_one) _)
            (hq_nn sv y₁)), indicator_apply]; split_ifs <;> simp [hq_nn sv y₁])
        (Eventually.of_forall fun y₁ ↦ ?_) |>.congr' (Eventually.of_forall fun n ↦
          hrat (r n) ⟨lt_trans hu.1 (hr n).1, lt_of_lt_of_le (hr n).2 (min_le_left _ _)⟩))
        (hr_tend.mul_const (m sv))
      by_cases hy : FCond₀ sv y₁ ≤ u
      · exact tendsto_const_nhds.congr'
          (Eventually.of_forall fun n ↦ by simp [mem_Iic, hy, le_trans hy (hr n).1.le])
      · push Not at hy
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hr_tend ((FCond₀ sv y₁ - u) / 2) (by linarith)
        refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N, fun n hn ↦ ?_⟩)
        have hlt : (r n : ℝ) < FCond₀ sv y₁ := by have := abs_lt.mp (hN n hn); linarith
        simp [not_le.mpr hy, not_le.mpr hlt]
    have hIic_q : ∀ z ∈ suppY₁₀ sv,
        ∫ w in Iic z, (suppY₁₀ sv).indicator (fun y₁ ↦ q sv y₁ / m sv) w = FCond₀ sv z := by
      intro z hz; have hu : FCond₀ sv z ∈ Ioo (0 : ℝ) 1 := (hFC_bij sv hsv).mapsTo hz
      have hmeas_u : MeasurableSet (suppY₁₀ sv ∩ (FCond₀ sv ⁻¹' Iic (FCond₀ sv z))) :=
        (hmeas_supp sv hsv).inter
          ((hFC.comp (measurable_id.prodMk measurable_const)) measurableSet_Iic)
      rw [setIntegral_indicator (hmeas_supp sv hsv), hpre_Iic sv hsv z hz,
        ← integral_indicator hmeas_u,
        show (fun y₁ ↦ (suppY₁₀ sv ∩ (FCond₀ sv ⁻¹' Iic (FCond₀ sv z))).indicator
            (fun y₁ ↦ q sv y₁ / m sv) y₁) = fun y₁ ↦ (suppY₁₀ sv).indicator (fun y₁ ↦
            ((Iic (FCond₀ sv z)).indicator (fun _ ↦ (1 : ℝ)) (FCond₀ sv y₁) * q sv y₁) / m sv) y₁ by
          ext y₁; by_cases hy₁ : y₁ ∈ suppY₁₀ sv <;> by_cases hFu : FCond₀ sv y₁ ≤ FCond₀ sv z <;>
            simp [hy₁, hFu],
        integral_indicator (hmeas_supp sv hsv), integral_div, hq_all_real (FCond₀ sv z) hu,
        mul_div_cancel_right₀ _ hm_pos.ne']
    have hzn : ∀ n : ℕ, ∃ z ∈ suppY₁₀ sv, FCond₀ sv z = 1 - 1 / ((n : ℝ) + 2) := fun n ↦
      (hFC_bij sv hsv).surjOn ⟨sub_pos.mpr (div_lt_one (by positivity) |>.mpr (by linarith)),
        sub_lt_self 1 (by positivity)⟩
    choose zn hzn_mem hzn_eq using hzn
    have hcover : suppY₁₀ sv ⊆ ⋃ n : ℕ, Iic (zn n) := fun w hw ↦ by
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr ((hFC_bij sv hsv).mapsTo hw).2)
      refine mem_iUnion.mpr ⟨n, not_lt.mp fun hlt ↦ ?_⟩
      have hle := hzn_eq n ▸ hFC_mono sv hsv hlt.le
      have h1 : (1 : ℝ) / ((n : ℝ) + 2) ≤ 1 / ((n : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) (by linarith)
      linarith
    have hfC_int_zn : ∀ n, IntegrableOn (fCond₀ sv) (Iic (zn n)) volume := fun n ↦ by
      refine Integrable.of_integral_ne_zero ?_; rw [← hFC_int sv hsv (zn n), hzn_eq n]
      exact (sub_pos.mpr (div_lt_one (by positivity) |>.mpr (by linarith))).ne'
    have hfC_aesm : AEStronglyMeasurable (fCond₀ sv) volume := by
      rw [show fCond₀ sv = (suppY₁₀ sv).indicator (fCond₀ sv) by
        ext w; by_cases hw : w ∈ suppY₁₀ sv <;> simp [hw, hfC_out sv w]]
      exact (aestronglyMeasurable_indicator_iff (hmeas_supp sv hsv)).mpr
        ((AEStronglyMeasurable.iUnion fun n ↦ (hfC_int_zn n).aestronglyMeasurable).mono_measure
          (Measure.restrict_mono hcover le_rfl))
    have hmono_zn : ∀ n, zn n ≤ zn (n + 1) := fun n ↦ by
      by_contra hlt; push Not at hlt; have := hFC_mono sv hsv hlt.le
      rw [hzn_eq n, hzn_eq (n + 1)] at this
      have h1 : (1 : ℝ) / ((n + 1 : ℕ) + 2 : ℝ) < 1 / ((n : ℝ) + 2) :=
        one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)
      linarith
    have hlint_le : ∫⁻ w, ENNReal.ofReal (fCond₀ sv w) ≤ 1 := by
      have hsupp_ind : (fun w ↦ ENNReal.ofReal (fCond₀ sv w)) =
          fun w ↦ ⨆ n : ℕ, (Iic (zn n)).indicator (fun w ↦ ENNReal.ofReal (fCond₀ sv w)) w := by
        ext w; by_cases hw : w ∈ suppY₁₀ sv
        · obtain ⟨N, hN⟩ := mem_iUnion.mp (hcover hw)
          exact le_antisymm (le_iSup_of_le N (by simp [hN]))
            (iSup_le fun _ ↦ indicator_le_self _ _ w)
        · rw [hfC_out sv w hw, ENNReal.ofReal_zero]; exact le_antisymm bot_le (iSup_le fun n ↦ by
            by_cases hn : w ≤ zn n <;> simp [mem_Iic, hn, hfC_out sv w hw])
      rw [hsupp_ind, lintegral_iSup' (μ := (volume : Measure ℝ))
        (fun n ↦ hfC_aesm.aemeasurable.ennreal_ofReal.indicator measurableSet_Iic)
        (Eventually.of_forall fun w m n hmn ↦ by
          by_cases hm : w ≤ zn m
          · simp [mem_Iic.mpr hm, mem_Iic.mpr (le_trans hm (monotone_nat_of_le_succ hmono_zn hmn))]
          · simp [mem_Iic, hm])]
      refine iSup_le fun n ↦ ?_
      rw [lintegral_indicator measurableSet_Iic,
        ← ofReal_integral_eq_lintegral_ofReal (hfC_int_zn n) (Eventually.of_forall (hfC_nn sv)),
        ← hFC_int sv hsv (zn n), hzn_eq n]
      exact ENNReal.ofReal_le_one.mpr (by linarith [(by positivity : 0 < 1 / ((n : ℝ) + 2))])
    have hfC_int : Integrable (fCond₀ sv) volume := ⟨hfC_aesm, by
      rw [HasFiniteIntegral, show (fun w ↦ ‖fCond₀ sv w‖ₑ) = fun w ↦ ENNReal.ofReal (fCond₀ sv w) by
        ext w; exact Real.eNorm_of_nonneg (hfC_nn sv w)]
      exact lt_of_le_of_lt hlint_le ENNReal.one_lt_top⟩
    have hae_univ := withDensity_ofReal_ae_eq
      (IntegrableOn.integrable_indicator (hq_int.div_const (m sv)) (hmeas_supp sv hsv)) hfC_int
      (fun w ↦ indicator_nonneg (fun y₁ _ ↦ div_nonneg (hq_nn sv y₁) hm_pos.le) w)
      (hfC_nn sv) fun z ↦ by
        rw [← hFC_int sv hsv z]
        by_cases hz : z ∈ suppY₁₀ sv
        · exact hIic_q z hz
        · have hFC01 : 0 ≤ FCond₀ sv z ∧ FCond₀ sv z ≤ 1 := by
            rw [hFC_int sv hsv z]
            refine ⟨setIntegral_nonneg measurableSet_Iic fun w _ ↦ hfC_nn sv w, ?_⟩
            have h1_lint : ∫⁻ w in Iic z, ENNReal.ofReal (fCond₀ sv w) ≤ 1 := le_trans
              (lintegral_mono_set (subset_univ _)) (by simpa [setLIntegral_univ] using hlint_le)
            rw [← ofReal_integral_eq_lintegral_ofReal hfC_int.integrableOn
              (Eventually.of_forall (hfC_nn sv))] at h1_lint
            exact ENNReal.ofReal_le_one.mp h1_lint
          rcases show FCond₀ sv z ≤ 0 ∨ 1 ≤ FCond₀ sv z from by
              by_contra hnot; push Not at hnot; exact hz (hFC_pre sv hsv ▸ hnot) with hle0 | hge1
          · rw [le_antisymm hle0 hFC01.1]
            exact setIntegral_eq_zero_of_forall_eq_zero fun w (hw : w ≤ z) ↦ by
              by_cases hw_s : w ∈ suppY₁₀ sv
              · have := hFC_mono sv hsv hw; rw [le_antisymm hle0 hFC01.1] at this
                linarith [((hFC_bij sv hsv).mapsTo hw_s).1]
              · simp [hw_s]
          · have hF1 : FCond₀ sv z = 1 := le_antisymm hFC01.2 hge1
            have hsub : suppY₁₀ sv ⊆ Iic z := fun w hw ↦ by
              by_contra hlt; have := hFC_mono sv hsv (not_le.mp hlt).le; rw [hF1] at this
              linarith [((hFC_bij sv hsv).mapsTo hw).2]
            rw [hF1, setIntegral_indicator (hmeas_supp sv hsv), inter_eq_self_of_subset_right hsub,
              integral_div, show ∫ y₁ in suppY₁₀ sv, q sv y₁ = m sv from rfl, div_self hm_pos.ne']
    filter_upwards [ae_restrict_mem (hmeas_supp sv hsv), hae_univ.restrict] with y₁ hy₁ hEq
    simpa [hy₁] using hEq

end Papers.arxiv_2603_27718
