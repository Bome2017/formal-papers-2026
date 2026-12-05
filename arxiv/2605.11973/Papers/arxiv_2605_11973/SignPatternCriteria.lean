module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Z. Derbazi, "Stochastic Ordering under
   Weaker Likelihood-Ratio Shape Conditions", arXiv:2605.11973,
   https://arxiv.org/abs/2605.11973. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_11973.UnimodalCriteria

/-!
# Section 2.2: Sign-Pattern and Superlevel-Set Endpoint Criteria

Formalizes Section 2.2 of Zakaria Derbazi,
*"Stochastic Ordering under Weaker Likelihood-Ratio Shape Conditions"* (`arXiv:2605.11973`):

* Lemma 2.6: `conditionalTailMean`,
  `lem_tail_mean_sign_forward_real`, `lem_tail_mean_sign_backward_real`,
  `lem_tail_mean_sign_real`, `lem_tail_mean_sign_forward_int`,
  `lem_tail_mean_sign_backward_int`, `lem_tail_mean_sign_int`.
* Proposition 2.8: `prop_ylp_kernel_real`,
  `prop_ylp_kernel_int`.
* Proposition 2.9: `prop_ylp_one_sided_score_real`,
  `prop_ylp_one_sided_score_int`.
-/

@[expose] public section

open Filter Function MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace Papers.arxiv_2605_11973

/-! ### Conditional tail expectation and density-ratio score helpers -/

section TailMeanHelpers

/-- Conditional tail expectation `E_μ[φ(X) | X ≥ x] = (∫_{y ≥ x} φ dμ) / F̄_μ(x)`. -/
noncomputable def conditionalTailMean {E : Type*} [MeasurableSpace E] [Preorder E]
    (μ : Measure E) (φ : E → ℝ) (x : E) : ℝ :=
  (∫ y in Set.Ici x, φ y ∂μ) / upperTail μ x

/-- Definitional unfolding of `conditionalTailMean`. -/
theorem conditionalTailMean_def {E : Type*} [MeasurableSpace E] [Preorder E]
    (μ : Measure E) (φ : E → ℝ) (x : E) :
    conditionalTailMean μ φ x = (∫ y in Set.Ici x, φ y ∂μ) / upperTail μ x := rfl

/-- When `F̄_μ(x) > 0`, `E_μ[φ(X) | X ≥ x] ≤ 0` is equivalent to `∫_{y ≥ x} φ dμ ≤ 0`. -/
theorem conditionalTailMean_nonpos_iff {E : Type*} [MeasurableSpace E] [Preorder E]
    {μ : Measure E} {φ : E → ℝ} {x : E} (hpos : 0 < upperTail μ x) :
    conditionalTailMean μ φ x ≤ 0 ↔ ∫ y in Set.Ici x, φ y ∂μ ≤ 0 := by
  unfold conditionalTailMean
  rw [div_nonpos_iff]
  refine ⟨fun h ↦ h.elim (fun h1 ↦ False.elim (not_le_of_gt hpos h1.2)) (fun h2 ↦ h2.1),
    fun h ↦ Or.inr ⟨h, hpos.le⟩⟩

private lemma integrable_nnreal_of_isFiniteMeasure_withDensity {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {f : E → ℝ≥0} (hf : Measurable f)
    [IsFiniteMeasure (μ.withDensity fun x ↦ (f x : ℝ≥0∞))] :
    Integrable (fun x ↦ (f x : ℝ)) μ := by
  refine ⟨hf.coe_nnreal_real.aestronglyMeasurable, ?_⟩
  have hfin : (∫⁻ x, (f x : ℝ≥0∞) ∂μ) < ⊤ := by
    simpa [withDensity_apply _ MeasurableSet.univ] using
      measure_lt_top (μ.withDensity fun x ↦ (f x : ℝ≥0∞)) Set.univ
  simpa [HasFiniteIntegral, Real.eNorm_eq_ofReal_abs,
    abs_of_nonneg (NNReal.coe_nonneg _)] using hfin

private lemma setIntegral_nnreal_eq_withDensity_real {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {f : E → ℝ≥0} (hf : Measurable f)
    [IsFiniteMeasure (μ.withDensity fun x ↦ (f x : ℝ≥0∞))]
    {s : Set E} (hs : MeasurableSet s) :
    ∫ x in s, (f x : ℝ) ∂μ = (μ.withDensity fun x ↦ (f x : ℝ≥0∞)).real s := by
  have hint := (integrable_nnreal_of_isFiniteMeasure_withDensity (μ := μ) hf).integrableOn (s := s)
  rw [integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun _ ↦ NNReal.coe_nonneg _) hint.aestronglyMeasurable]
  simp only [measureReal_def, withDensity_apply _ hs]
  congr 1
  refine setLIntegral_congr_fun hs fun x _ ↦ ?_
  simp [ENNReal.ofReal]

private lemma integrable_densityRatio_sub_one {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {fP fQ : E → ℝ≥0} (hfP : Measurable fP) (hfQ : Measurable fQ)
    [IsFiniteMeasure (μ.withDensity fun x ↦ (fP x : ℝ≥0∞))]
    [IsFiniteMeasure (μ.withDensity fun x ↦ (fQ x : ℝ≥0∞))]
    (hsupp_sub : ∀ x, fP x ≠ 0 → fQ x ≠ 0) :
    Integrable (fun x ↦ (fP x : ℝ) / (fQ x : ℝ) - 1)
      (μ.withDensity fun x ↦ (fQ x : ℝ≥0∞)) := by
  rw [integrable_withDensity_iff_integrable_smul' hfQ.coe_nnreal_ennreal
    (Eventually.of_forall fun _ ↦ ENNReal.coe_lt_top)]
  have heq :
      (fun x ↦ ((fQ x : ℝ≥0∞)).toReal • ((fP x : ℝ) / (fQ x : ℝ) - 1)) =
        fun x ↦ (fP x : ℝ) - (fQ x : ℝ) := by
    ext x
    simp only [ENNReal.coe_toReal, smul_eq_mul]
    by_cases hQ0 : fQ x = 0
    · have hP0 : fP x = 0 := by
        by_contra hP_ne
        exact (hsupp_sub x hP_ne) hQ0
      simp [hP0, hQ0]
    · have hQ_coe : (fQ x : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hQ0
      field_simp [hQ_coe]
  rw [heq]
  exact (integrable_nnreal_of_isFiniteMeasure_withDensity (μ := μ) hfP).sub
    (integrable_nnreal_of_isFiniteMeasure_withDensity (μ := μ) hfQ)

private lemma setIntegral_densityRatio_sub_one {E : Type*} [MeasurableSpace E]
    {μ : Measure E} {fP fQ : E → ℝ≥0} (hfP : Measurable fP) (hfQ : Measurable fQ)
    [IsFiniteMeasure (μ.withDensity fun x ↦ (fP x : ℝ≥0∞))]
    [IsFiniteMeasure (μ.withDensity fun x ↦ (fQ x : ℝ≥0∞))]
    (hsupp_sub : ∀ x, fP x ≠ 0 → fQ x ≠ 0)
    {s : Set E} (hs : MeasurableSet s) :
    ∫ x in s, ((fP x : ℝ) / (fQ x : ℝ) - 1) ∂(μ.withDensity fun x ↦ (fQ x : ℝ≥0∞)) =
      (μ.withDensity fun x ↦ (fP x : ℝ≥0∞)).real s -
        (μ.withDensity fun x ↦ (fQ x : ℝ≥0∞)).real s := by
  rw [setIntegral_withDensity_eq_setIntegral_smul hfQ _ hs]
  have heq :
      Set.EqOn (fun x ↦ fQ x • ((fP x : ℝ) / (fQ x : ℝ) - 1))
        (fun x ↦ (fP x : ℝ) - (fQ x : ℝ)) s := by
    intro x _
    simp only [NNReal.smul_def, smul_eq_mul]
    by_cases hQ0 : fQ x = 0
    · have hP0 : fP x = 0 := by
        by_contra hP_ne
        exact (hsupp_sub x hP_ne) hQ0
      simp [hP0, hQ0]
    · have hQ_coe : (fQ x : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hQ0
      field_simp [hQ_coe]
  rw [setIntegral_congr_fun hs heq,
    integral_sub (integrable_nnreal_of_isFiniteMeasure_withDensity (μ := μ) hfP).integrableOn
      (integrable_nnreal_of_isFiniteMeasure_withDensity (μ := μ) hfQ).integrableOn,
    setIntegral_nnreal_eq_withDensity_real hfP hs,
    setIntegral_nnreal_eq_withDensity_real hfQ hs]

private lemma single_cut_of_twoSignChanges_real {φ : ℝ → ℝ} {J : Set ℝ}
    {x₀ δ : ℝ} (hx₀ : x₀ ∈ J) (hδ : 0 < δ) (hIoo : Set.Ioo x₀ (x₀ + δ) ⊆ J)
    (hsign : HasTwoSignChangesNonposTail φ J)
    (hinit : 0 < φ x₀ ∨
      (φ x₀ = 0 ∧ ∃ δ₁ > 0, ∀ z ∈ J, x₀ < z → z < x₀ + δ₁ → 0 < φ z)) :
    ∃ b : ℝ, (∀ z ∈ J, x₀ < z → z < b → 0 ≤ φ z) ∧ (∀ z ∈ J, b < z → φ z ≤ 0) := by
  obtain ⟨b₁, b₂, _, hleft, hmid, hright⟩ := hsign
  have hb₁_le : b₁ ≤ x₀ := by
    by_contra hlt
    push Not at hlt
    rcases hinit with hpos0 | ⟨_, δ₁, hδ₁, hpos_nhds⟩
    · linarith [hleft x₀ hx₀ hlt]
    · set m := min b₁ (x₀ + min δ δ₁)
      have hm_gt : x₀ < m := lt_min hlt (lt_add_of_pos_right x₀ (lt_min hδ hδ₁))
      set z := (x₀ + m) / 2
      have hz_gt : x₀ < z := by dsimp only [z]; linarith
      have hz_lt_m : z < m := by dsimp only [z]; linarith
      have hz_le_add : m ≤ x₀ + min δ δ₁ := min_le_right _ _
      have hzJ : z ∈ J := hIoo ⟨hz_gt, by linarith [min_le_left δ δ₁]⟩
      have hz_lt_b₁ : z < b₁ := hz_lt_m.trans_le (min_le_left _ _)
      have hz_lt_δ₁ : z < x₀ + δ₁ := by linarith [min_le_right δ δ₁]
      linarith [hleft z hzJ hz_lt_b₁, hpos_nhds z hzJ hz_gt hz_lt_δ₁]
  by_cases hb₂_le : b₂ ≤ x₀
  · exact ⟨x₀, fun z _ h1 h2 ↦ False.elim (lt_asymm h1 h2),
      fun z hz hgt ↦ hright z hz (hb₂_le.trans_lt hgt)⟩
  · push Not at hb₂_le
    exact ⟨b₂, fun z hz h1 h2 ↦ hmid z hz (hb₁_le.trans_lt h1) h2,
      fun z hz hgt ↦ hright z hz hgt⟩

end TailMeanHelpers

/-! ### Lemma 2.6 -/

section Lemma27

/-- **Conditional tail-mean sign criterion (continuous forward direction)**: if
`μ = volume.withDensity fμ` is a probability measure supported on an interval `J ⊆ ℝ` with left
endpoint `x₀`, `φ` has mean zero and at most two sign changes with a nonpositive right tail, and
either `φ(x₀) > 0` or `φ(x₀) = 0` with `φ > 0` on a right-neighbourhood of `x₀`, then
`E_μ[φ(X) | X ≥ x] ≤ 0` for every `x ∈ J` with `F̄_μ(x) > 0`. -/
theorem lem_tail_mean_sign_forward_real {fμ : ℝ → ℝ≥0} (hfμ : Measurable fμ)
    {J : Set ℝ} [J.OrdConnected]
    (hzero : ∀ x ∉ J, fμ x = 0)
    {x₀ δ : ℝ} (hx₀ : x₀ ∈ J) (hbot : ∀ x ∈ J, x₀ ≤ x)
    (hδ : 0 < δ) (hIoo : Set.Ioo x₀ (x₀ + δ) ⊆ J)
    {φ : ℝ → ℝ}
    (hint : Integrable φ (volume.withDensity fun x ↦ (fμ x : ℝ≥0∞)))
    (hmean : ∫ x, φ x ∂(volume.withDensity fun x ↦ (fμ x : ℝ≥0∞)) = 0)
    (hsign : HasTwoSignChangesNonposTail φ J)
    (hinit : 0 < φ x₀ ∨
      (φ x₀ = 0 ∧ ∃ δ₁ > 0, ∀ z ∈ J, x₀ < z → z < x₀ + δ₁ → 0 < φ z)) :
    ∀ x ∈ J, 0 < upperTail (volume.withDensity fun y ↦ (fμ y : ℝ≥0∞)) x →
      conditionalTailMean (volume.withDensity fun y ↦ (fμ y : ℝ≥0∞)) φ x ≤ 0 := by
  set μ : Measure ℝ := volume.withDensity fun x ↦ (fμ x : ℝ≥0∞)
  obtain ⟨b, hpos_left, hneg_right⟩ :=
    single_cut_of_twoSignChanges_real hx₀ hδ hIoo hsign hinit
  have hμ_Iio : μ (Set.Iio x₀) = 0 := by
    rw [withDensity_apply _ measurableSet_Iio]
    refine setLIntegral_eq_zero measurableSet_Iio fun z hz ↦ ?_
    have hzJ : z ∉ J := fun hmem ↦ not_lt_of_ge (hbot z hmem) hz
    simp [hzero z hzJ]
  have hμ_sing : ∀ a : ℝ, μ {a} = 0 := fun a ↦ by
    rw [withDensity_apply _ (measurableSet_singleton a), Measure.restrict_singleton,
      lintegral_smul_measure, lintegral_dirac, Real.volume_singleton]
    simp
  intro x hxJ htail_pos
  rw [conditionalTailMean_nonpos_iff htail_pos]
  by_cases hxb : x ≤ b
  · have hsplit :
        (∫ y, φ y ∂μ) =
          (∫ y in Set.Iio x₀, φ y ∂μ) +
            ((∫ y in Set.Ico x₀ x, φ y ∂μ) + (∫ y in Set.Ici x, φ y ∂μ)) := by
      have hunion1 : Set.Iio x₀ ∪ Set.Ici x₀ = Set.univ := Set.Iio_union_Ici
      have hunion2 : Set.Ico x₀ x ∪ Set.Ici x = Set.Ici x₀ := Set.Ico_union_Ici_eq_Ici (hbot x hxJ)
      rw [← setIntegral_univ, ← hunion1,
        setIntegral_union
          (Set.disjoint_left.mpr fun _ h1 h2 ↦
            not_lt_of_ge (Set.mem_Ici.mp h2) (Set.mem_Iio.mp h1))
          measurableSet_Ici hint.integrableOn hint.integrableOn,
        ← hunion2,
        setIntegral_union
          (Set.disjoint_left.mpr fun _ h1 h2 ↦
            not_lt_of_ge (Set.mem_Ici.mp h2) (Set.mem_Ico.mp h1).2)
          measurableSet_Ici hint.integrableOn hint.integrableOn]
    have hIio_zero : ∫ y in Set.Iio x₀, φ y ∂μ = 0 := by
      simp [Measure.restrict_eq_zero.mpr hμ_Iio]
    have hIco_nonneg : 0 ≤ ∫ y in Set.Ico x₀ x, φ y ∂μ := by
      have hIco_eq : ∫ y in Set.Ico x₀ x, φ y ∂μ = ∫ y in Set.Ioo x₀ x, φ y ∂μ := by
        rcases lt_or_eq_of_le (hbot x hxJ) with hlt | rfl
        · rw [← Set.Ioo_union_left hlt,
            setIntegral_union
              (Set.disjoint_singleton_right.mpr fun h ↦ lt_irrefl x₀ (Set.mem_Ioo.mp h).1)
              (measurableSet_singleton x₀) hint.integrableOn hint.integrableOn,
            Measure.restrict_eq_zero.mpr (hμ_sing x₀), integral_zero_measure, add_zero]
        · simp
      rw [hIco_eq]
      refine setIntegral_nonneg measurableSet_Ioo fun z hz ↦ ?_
      have hzJ : z ∈ J := ‹J.OrdConnected›.out hx₀ hxJ ⟨hz.1.le, hz.2.le⟩
      exact hpos_left z hzJ hz.1 (hz.2.trans_le hxb)
    linarith
  · push Not at hxb
    have hIci_eq : ∫ y in Set.Ici x, φ y ∂μ = ∫ y in Set.Ioi x, φ y ∂μ := by
      rw [← Set.Ioi_union_left,
        setIntegral_union
          (Set.disjoint_singleton_right.mpr (Set.notMem_Ioi.mpr le_rfl))
          (measurableSet_singleton x) hint.integrableOn hint.integrableOn,
        Measure.restrict_eq_zero.mpr (hμ_sing x), integral_zero_measure, add_zero]
    rw [hIci_eq]
    dsimp only [μ]
    rw [setIntegral_withDensity_eq_setIntegral_smul hfμ _ measurableSet_Ioi]
    refine setIntegral_nonpos measurableSet_Ioi fun z hz ↦ ?_
    simp only [NNReal.smul_def, smul_eq_mul]
    by_cases hzJ : z ∈ J
    · exact mul_nonpos_of_nonneg_of_nonpos (NNReal.coe_nonneg _) (hneg_right z hzJ (hxb.trans hz))
    · simp [hzero z hzJ]

/-- **Conditional tail-mean sign criterion (continuous converse direction)**: if `φ` has mean
zero and is strictly negative on a right-neighbourhood of `x₀` in `J` (which holds when `φ(x₀) < 0`
and `φ` is continuous at `x₀` within `J`) and `fμ > 0` on `(x₀, x₀ + δ)`, then
`E_μ[φ(X) | X ≥ x] > 0` for small `x > x₀`. -/
theorem lem_tail_mean_sign_backward_real {fμ : ℝ → ℝ≥0} (hfμ : Measurable fμ)
    [IsProbabilityMeasure (volume.withDensity fun x ↦ (fμ x : ℝ≥0∞))]
    {J : Set ℝ}
    (hzero : ∀ x ∉ J, fμ x = 0)
    {x₀ δ : ℝ} (hbot : ∀ x ∈ J, x₀ ≤ x)
    (hδ : 0 < δ) (hIoo : Set.Ioo x₀ (x₀ + δ) ⊆ J)
    (hfμ_pos : ∀ z ∈ Set.Ioo x₀ (x₀ + δ), 0 < fμ z)
    {φ : ℝ → ℝ}
    (hint : Integrable φ (volume.withDensity fun x ↦ (fμ x : ℝ≥0∞)))
    (hmean : ∫ x, φ x ∂(volume.withDensity fun x ↦ (fμ x : ℝ≥0∞)) = 0)
    (hall : ∀ x ∈ J, 0 < upperTail (volume.withDensity fun y ↦ (fμ y : ℝ≥0∞)) x →
      conditionalTailMean (volume.withDensity fun y ↦ (fμ y : ℝ≥0∞)) φ x ≤ 0) :
    ¬ ∃ δ₁ > 0, ∀ z ∈ J, x₀ < z → z < x₀ + δ₁ → φ z < 0 := by
  rintro ⟨δ₁, hδ₁, hneg_nhds⟩
  set μ : Measure ℝ := volume.withDensity fun x ↦ (fμ x : ℝ≥0∞)
  set x := x₀ + min (δ / 2) (δ₁ / 2)
  have hx_gt : x₀ < x := lt_add_of_pos_right x₀ (lt_min (half_pos hδ) (half_pos hδ₁))
  have hx_lt_δ : x < x₀ + δ := by
    have : min (δ / 2) (δ₁ / 2) < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
    linarith
  have hx_lt_δ₁ : x < x₀ + δ₁ := by
    have : min (δ / 2) (δ₁ / 2) < δ₁ := (min_le_right _ _).trans_lt (half_lt_self hδ₁)
    linarith
  have hxJ : x ∈ J := hIoo ⟨hx_gt, hx_lt_δ⟩
  have hμ_Iio : μ (Set.Iio x₀) = 0 := by
    rw [withDensity_apply _ measurableSet_Iio]
    refine setLIntegral_eq_zero measurableSet_Iio fun z hz ↦ ?_
    have hzJ : z ∉ J := fun hmem ↦ not_lt_of_ge (hbot z hmem) hz
    simp [hzero z hzJ]
  have hμ_sing : μ {x₀} = 0 := by
    rw [withDensity_apply _ (measurableSet_singleton x₀), Measure.restrict_singleton,
      lintegral_smul_measure, lintegral_dirac, Real.volume_singleton]
    simp
  have hIoo_pos : 0 < μ (Set.Ioo x₀ x) := by
    have hreal : 0 < μ.real (Set.Ioo x₀ x) := by
      have : IsFiniteMeasure (volume.withDensity fun _ : ℝ ↦ ((0 : ℝ≥0) : ℝ≥0∞)) := by
        simp only [ENNReal.coe_zero, withDensity_const, zero_smul]
        infer_instance
      have hlt := withDensity_real_lt_of_open_Ioo measurable_const hfμ hx_gt
        fun z hz ↦ hfμ_pos z ⟨hz.1, hz.2.trans hx_lt_δ⟩
      have h0 : (volume.withDensity fun _ : ℝ ↦ ((0 : ℝ≥0) : ℝ≥0∞)).real (Set.Ioo x₀ x) = 0 := by
        simp [measureReal_def]
      linarith
    rw [measureReal_def, ENNReal.toReal_pos_iff] at hreal
    exact hreal.1
  have hIco_neg : ∫ y in Set.Ico x₀ x, φ y ∂μ < 0 := by
    rw [← Set.Ioo_union_left hx_gt,
      setIntegral_union
        (Set.disjoint_singleton_right.mpr fun h ↦ lt_irrefl x₀ (Set.mem_Ioo.mp h).1)
        (measurableSet_singleton x₀) hint.integrableOn hint.integrableOn,
      Measure.restrict_eq_zero.mpr hμ_sing, integral_zero_measure, add_zero]
    let ψ : ℝ → ℝ := fun z ↦ -φ z
    have hpos_on : ∀ z ∈ Set.Ioo x₀ x, 0 < ψ z := fun z hz ↦
      neg_pos.mpr (hneg_nhds z (hIoo ⟨hz.1, hz.2.trans hx_lt_δ⟩) hz.1 (hz.2.trans hx_lt_δ₁))
    have hnonneg_ae : 0 ≤ᵐ[μ.restrict (Set.Ioo x₀ x)] ψ := by
      rw [EventuallyLE, ae_restrict_iff' measurableSet_Ioo]
      exact Eventually.of_forall fun z hz ↦ (hpos_on z hz).le
    have hsupp_eq : Function.support ψ ∩ Set.Ioo x₀ x = Set.Ioo x₀ x := by
      refine Set.inter_eq_right.mpr fun z hz ↦ ?_
      exact Function.mem_support.mpr (hpos_on z hz).ne'
    have hpos_neg : 0 < ∫ y in Set.Ioo x₀ x, ψ y ∂μ := by
      rw [setIntegral_pos_iff_support_of_nonneg_ae hnonneg_ae hint.neg.integrableOn, hsupp_eq]
      exact hIoo_pos
    simpa [ψ, integral_neg] using hpos_neg
  have hsplit :
      (∫ y, φ y ∂μ) =
        (∫ y in Set.Iio x₀, φ y ∂μ) +
          ((∫ y in Set.Ico x₀ x, φ y ∂μ) + (∫ y in Set.Ici x, φ y ∂μ)) := by
    have hunion1 : Set.Iio x₀ ∪ Set.Ici x₀ = Set.univ := Set.Iio_union_Ici
    have hunion2 : Set.Ico x₀ x ∪ Set.Ici x = Set.Ici x₀ := Set.Ico_union_Ici_eq_Ici hx_gt.le
    rw [← setIntegral_univ, ← hunion1,
      setIntegral_union
        (Set.disjoint_left.mpr fun _ h1 h2 ↦
          not_lt_of_ge (Set.mem_Ici.mp h2) (Set.mem_Iio.mp h1))
        measurableSet_Ici hint.integrableOn hint.integrableOn,
      ← hunion2,
      setIntegral_union
        (Set.disjoint_left.mpr fun _ h1 h2 ↦
          not_lt_of_ge (Set.mem_Ici.mp h2) (Set.mem_Ico.mp h1).2)
        measurableSet_Ici hint.integrableOn hint.integrableOn]
  have hIio_zero : ∫ y in Set.Iio x₀, φ y ∂μ = 0 := by
    simp [Measure.restrict_eq_zero.mpr hμ_Iio]
  have hIci_pos : 0 < ∫ y in Set.Ici x, φ y ∂μ := by linarith
  have htail_pos : 0 < upperTail μ x := by
    by_contra hle
    have h0 : upperTail μ x = 0 := le_antisymm (not_lt.mp hle) (upperTail_nonneg μ x)
    have hμ_Ici : μ (Set.Ici x) = 0 := by
      rw [upperTail_def] at h0
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h0
      exact h0.resolve_right (measure_ne_top μ _)
    rw [Measure.restrict_eq_zero.mpr hμ_Ici, integral_zero_measure] at hIci_pos
    exact lt_irrefl 0 hIci_pos
  have hcond := hall x hxJ htail_pos
  rw [conditionalTailMean_nonpos_iff htail_pos] at hcond
  linarith

/-- **Conditional tail-mean sign equivalence (continuous case)**: for a mean-zero score `φ`
with at most two sign changes, a nonpositive right tail, strict positivity near `x₀⁺` when
`φ(x₀) = 0`, and continuity at `x₀` within `J`,
`(∀ x ∈ J, 0 < upperTail μ x → conditionalTailMean μ φ x ≤ 0) ↔ 0 ≤ φ x₀`. -/
theorem lem_tail_mean_sign_real {fμ : ℝ → ℝ≥0} (hfμ : Measurable fμ)
    [IsProbabilityMeasure (volume.withDensity fun x ↦ (fμ x : ℝ≥0∞))]
    {J : Set ℝ} [J.OrdConnected]
    (hzero : ∀ x ∉ J, fμ x = 0)
    {x₀ δ : ℝ} (hx₀ : x₀ ∈ J) (hbot : ∀ x ∈ J, x₀ ≤ x)
    (hδ : 0 < δ) (hIoo : Set.Ioo x₀ (x₀ + δ) ⊆ J)
    (hfμ_pos : ∀ z ∈ Set.Ioo x₀ (x₀ + δ), 0 < fμ z)
    {φ : ℝ → ℝ}
    (hcont : ContinuousWithinAt φ J x₀)
    (hint : Integrable φ (volume.withDensity fun x ↦ (fμ x : ℝ≥0∞)))
    (hmean : ∫ x, φ x ∂(volume.withDensity fun x ↦ (fμ x : ℝ≥0∞)) = 0)
    (hsign : HasTwoSignChangesNonposTail φ J)
    (hzero_nhds : φ x₀ = 0 → ∃ δ₁ > 0, ∀ z ∈ J, x₀ < z → z < x₀ + δ₁ → 0 < φ z) :
    (∀ x ∈ J, 0 < upperTail (volume.withDensity fun y ↦ (fμ y : ℝ≥0∞)) x →
        conditionalTailMean (volume.withDensity fun y ↦ (fμ y : ℝ≥0∞)) φ x ≤ 0) ↔
      0 ≤ φ x₀ := by
  refine ⟨fun hall ↦ ?_, fun h0 ↦ ?_⟩
  · by_contra hlt
    push Not at hlt
    have hnhds := hcont.eventually (Iio_mem_nhds hlt)
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnhds
    obtain ⟨δ₁, hδ₁, hball⟩ := hnhds
    refine lem_tail_mean_sign_backward_real hfμ hzero hbot hδ hIoo hfμ_pos hint hmean hall ?_
    refine ⟨δ₁, hδ₁, fun z hzJ h1 h2 ↦ hball ?_ hzJ⟩
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr h1)]
    linarith
  · have hinit : 0 < φ x₀ ∨
        (φ x₀ = 0 ∧ ∃ δ₁ > 0, ∀ z ∈ J, x₀ < z → z < x₀ + δ₁ → 0 < φ z) := by
      rcases lt_or_eq_of_le h0 with hpos | heq
      · exact Or.inl hpos
      · exact Or.inr ⟨heq.symm, hzero_nhds heq.symm⟩
    exact lem_tail_mean_sign_forward_real hfμ hzero hx₀ hbot hδ hIoo hint hmean hsign hinit

/-- **Conditional tail-mean sign criterion (discrete forward direction)** on an integer
interval `J ⊆ ℤ` with least element `x₀ ∈ J`. -/
theorem lem_tail_mean_sign_forward_int {fμ : ℤ → ℝ≥0}
    {J : Set ℤ} [J.OrdConnected]
    (hzero : ∀ k ∉ J, fμ k = 0)
    {x₀ : ℤ} (hx₀ : x₀ ∈ J) (hbot : ∀ k ∈ J, x₀ ≤ k)
    {φ : ℤ → ℝ}
    (hint : Integrable φ (Measure.count.withDensity fun k ↦ (fμ k : ℝ≥0∞)))
    (hmean : ∫ k, φ k ∂(Measure.count.withDensity fun k ↦ (fμ k : ℝ≥0∞)) = 0)
    (hsign : HasTwoSignChangesNonposTail φ J)
    (hinit : 0 < φ x₀ ∨ (φ x₀ = 0 ∧ (x₀ + 1 ∈ J → 0 < φ (x₀ + 1)))) :
    ∀ k ∈ J, 0 < upperTail (Measure.count.withDensity fun n ↦ (fμ n : ℝ≥0∞)) k →
      conditionalTailMean (Measure.count.withDensity fun n ↦ (fμ n : ℝ≥0∞)) φ k ≤ 0 := by
  set μ : Measure ℤ := Measure.count.withDensity fun k ↦ (fμ k : ℝ≥0∞)
  obtain ⟨b₁, b₂, _, hleft, hmid, hright⟩ := hsign
  have hnonneg_before_b₂ : ∀ z ∈ J, x₀ ≤ z → z < b₂ → 0 ≤ φ z := by
    intro z hzJ hxz hzb₂
    rcases eq_or_lt_of_le hxz with rfl | hlt_z
    · rcases hinit with hpos0 | ⟨heq0, _⟩
      · exact hpos0.le
      · exact heq0.ge
    · by_cases hb₁_le : b₁ ≤ x₀
      · exact hmid z hzJ (hb₁_le.trans_lt hlt_z) hzb₂
      · push Not at hb₁_le
        rcases hinit with hpos0 | ⟨_, hpos1⟩
        · exact False.elim (not_lt_of_ge (hleft x₀ hx₀ hb₁_le) hpos0)
        · have hx1J : x₀ + 1 ∈ J := ‹J.OrdConnected›.out hx₀ hzJ ⟨by omega, by omega⟩
          rcases lt_or_eq_of_le (show x₀ + 1 ≤ b₁ by omega) with h1_lt | rfl
          · exact False.elim (not_lt_of_ge (hleft (x₀ + 1) hx1J h1_lt) (hpos1 hx1J))
          · rcases eq_or_lt_of_le (show x₀ + 1 ≤ z by omega) with rfl | h1_lt_z
            · exact (hpos1 hx1J).le
            · exact hmid z hzJ h1_lt_z hzb₂
  have hμ_Iio : μ (Set.Iio x₀) = 0 := by
    rw [withDensity_apply _ MeasurableSet.of_discrete]
    refine setLIntegral_eq_zero MeasurableSet.of_discrete fun z hz ↦ ?_
    have hzJ : z ∉ J := fun hmem ↦ not_lt_of_ge (hbot z hmem) hz
    simp [hzero z hzJ]
  intro k hkJ htail_pos
  rw [conditionalTailMean_nonpos_iff htail_pos]
  by_cases hkb : k ≤ b₂
  · have hsplit :
        (∫ y, φ y ∂μ) =
          (∫ y in Set.Iio x₀, φ y ∂μ) +
            ((∫ y in Set.Ico x₀ k, φ y ∂μ) + (∫ y in Set.Ici k, φ y ∂μ)) := by
      have hunion1 : Set.Iio x₀ ∪ Set.Ici x₀ = Set.univ := Set.Iio_union_Ici
      have hunion2 : Set.Ico x₀ k ∪ Set.Ici k = Set.Ici x₀ := Set.Ico_union_Ici_eq_Ici (hbot k hkJ)
      rw [← setIntegral_univ, ← hunion1,
        setIntegral_union
          (Set.disjoint_left.mpr fun _ h1 h2 ↦
            not_lt_of_ge (Set.mem_Ici.mp h2) (Set.mem_Iio.mp h1))
          MeasurableSet.of_discrete hint.integrableOn hint.integrableOn,
        ← hunion2,
        setIntegral_union
          (Set.disjoint_left.mpr fun _ h1 h2 ↦
            not_lt_of_ge (Set.mem_Ici.mp h2) (Set.mem_Ico.mp h1).2)
          MeasurableSet.of_discrete hint.integrableOn hint.integrableOn]
    have hIio_zero : ∫ y in Set.Iio x₀, φ y ∂μ = 0 := by
      simp [Measure.restrict_eq_zero.mpr hμ_Iio]
    have hIco_nonneg : 0 ≤ ∫ y in Set.Ico x₀ k, φ y ∂μ := by
      refine setIntegral_nonneg MeasurableSet.of_discrete fun z hz ↦ ?_
      have hzJ : z ∈ J := ‹J.OrdConnected›.out hx₀ hkJ ⟨hz.1, hz.2.le⟩
      exact hnonneg_before_b₂ z hzJ hz.1 (hz.2.trans_le hkb)
    linarith
  · push Not at hkb
    dsimp only [μ]
    rw [setIntegral_withDensity_eq_setIntegral_smul Measurable.of_discrete _
      MeasurableSet.of_discrete]
    refine setIntegral_nonpos MeasurableSet.of_discrete fun z hz ↦ ?_
    simp only [NNReal.smul_def, smul_eq_mul]
    by_cases hzJ : z ∈ J
    · exact mul_nonpos_of_nonneg_of_nonpos (NNReal.coe_nonneg _) (hright z hzJ (hkb.trans_le hz))
    · simp [hzero z hzJ]

/-- **Conditional tail-mean sign criterion (discrete converse direction)**: when `fμ x₀ > 0`,
`∀ k ∈ J, 0 < upperTail μ k → conditionalTailMean μ φ k ≤ 0` implies `0 ≤ φ x₀`. -/
theorem lem_tail_mean_sign_backward_int (fμ : ℤ → ℝ≥0)
    [IsProbabilityMeasure (Measure.count.withDensity fun k ↦ (fμ k : ℝ≥0∞))]
    {J : Set ℤ} [J.OrdConnected]
    (hzero : ∀ k ∉ J, fμ k = 0)
    {x₀ : ℤ} (hx₀ : x₀ ∈ J) (hbot : ∀ k ∈ J, x₀ ≤ k)
    (hfμ_x₀ : 0 < fμ x₀)
    {φ : ℤ → ℝ}
    (hint : Integrable φ (Measure.count.withDensity fun k ↦ (fμ k : ℝ≥0∞)))
    (hmean : ∫ k, φ k ∂(Measure.count.withDensity fun k ↦ (fμ k : ℝ≥0∞)) = 0)
    (hall : ∀ k ∈ J, 0 < upperTail (Measure.count.withDensity fun n ↦ (fμ n : ℝ≥0∞)) k →
      conditionalTailMean (Measure.count.withDensity fun n ↦ (fμ n : ℝ≥0∞)) φ k ≤ 0) :
    0 ≤ φ x₀ := by
  by_contra hlt
  push Not at hlt
  set μ : Measure ℤ := Measure.count.withDensity fun k ↦ (fμ k : ℝ≥0∞)
  have hμ_Iio : μ (Set.Iio x₀) = 0 := by
    rw [withDensity_apply _ MeasurableSet.of_discrete]
    refine setLIntegral_eq_zero MeasurableSet.of_discrete fun z hz ↦ ?_
    have hzJ : z ∉ J := fun hmem ↦ not_lt_of_ge (hbot z hmem) hz
    simp [hzero z hzJ]
  have hμ_sing : ∫ y in ({x₀} : Set ℤ), φ y ∂μ = (fμ x₀ : ℝ) * φ x₀ := by
    dsimp only [μ]
    rw [setIntegral_withDensity_eq_setIntegral_smul Measurable.of_discrete _
      MeasurableSet.of_discrete]
    simp [NNReal.smul_def]
  have hsing_neg : ∫ y in ({x₀} : Set ℤ), φ y ∂μ < 0 := by
    rw [hμ_sing]
    exact mul_neg_of_pos_of_neg (NNReal.coe_pos.mpr hfμ_x₀) hlt
  have hsplit :
      (∫ y, φ y ∂μ) =
        (∫ y in Set.Iio x₀, φ y ∂μ) +
          ((∫ y in ({x₀} : Set ℤ), φ y ∂μ) + (∫ y in Set.Ici (x₀ + 1), φ y ∂μ)) := by
    have hunion1 : Set.Iio x₀ ∪ Set.Ici x₀ = Set.univ := Set.Iio_union_Ici
    have hunion2 : ({x₀} : Set ℤ) ∪ Set.Ici (x₀ + 1) = Set.Ici x₀ := by
      ext z
      simp only [mem_union, mem_singleton_iff, mem_Ici]
      omega
    rw [← setIntegral_univ, ← hunion1,
      setIntegral_union
        (Set.disjoint_left.mpr fun _ h1 h2 ↦
          not_lt_of_ge (Set.mem_Ici.mp h2) (Set.mem_Iio.mp h1))
        MeasurableSet.of_discrete hint.integrableOn hint.integrableOn,
      ← hunion2,
      setIntegral_union (Set.disjoint_singleton_left.mpr (by simp))
        MeasurableSet.of_discrete hint.integrableOn hint.integrableOn]
  have hIio_zero : ∫ y in Set.Iio x₀, φ y ∂μ = 0 := by
    simp [Measure.restrict_eq_zero.mpr hμ_Iio]
  have hIci_pos : 0 < ∫ y in Set.Ici (x₀ + 1), φ y ∂μ := by linarith
  have htail_pos : 0 < upperTail μ (x₀ + 1) := by
    by_contra hle
    have h0 : upperTail μ (x₀ + 1) = 0 := le_antisymm (not_lt.mp hle) (upperTail_nonneg μ _)
    have hμ_Ici : μ (Set.Ici (x₀ + 1)) = 0 := by
      rw [upperTail_def] at h0
      rw [measureReal_def, ENNReal.toReal_eq_zero_iff] at h0
      exact h0.resolve_right (measure_ne_top μ _)
    rw [Measure.restrict_eq_zero.mpr hμ_Ici, integral_zero_measure] at hIci_pos
    exact lt_irrefl 0 hIci_pos
  have hx1J : x₀ + 1 ∈ J := by
    by_contra hx1_not
    have hμ_Ici : μ (Set.Ici (x₀ + 1)) = 0 := by
      rw [withDensity_apply _ MeasurableSet.of_discrete]
      refine setLIntegral_eq_zero MeasurableSet.of_discrete fun z hz ↦ ?_
      have hzJ : z ∉ J := fun hz_mem ↦
        hx1_not (‹J.OrdConnected›.out hx₀ hz_mem ⟨by omega, hz⟩)
      simp [hzero z hzJ]
    rw [Measure.restrict_eq_zero.mpr hμ_Ici, integral_zero_measure] at hIci_pos
    exact lt_irrefl 0 hIci_pos
  have hcond := hall (x₀ + 1) hx1J htail_pos
  rw [conditionalTailMean_nonpos_iff htail_pos] at hcond
  linarith

/-- **Conditional tail-mean sign equivalence (discrete case)** on an integer interval `J ⊆ ℤ`
with least element `x₀ ∈ J` and `fμ x₀ > 0`. -/
theorem lem_tail_mean_sign_int (fμ : ℤ → ℝ≥0)
    [IsProbabilityMeasure (Measure.count.withDensity fun k ↦ (fμ k : ℝ≥0∞))]
    {J : Set ℤ} [J.OrdConnected]
    (hzero : ∀ k ∉ J, fμ k = 0)
    {x₀ : ℤ} (hx₀ : x₀ ∈ J) (hbot : ∀ k ∈ J, x₀ ≤ k)
    (hfμ_x₀ : 0 < fμ x₀)
    {φ : ℤ → ℝ}
    (hint : Integrable φ (Measure.count.withDensity fun k ↦ (fμ k : ℝ≥0∞)))
    (hmean : ∫ k, φ k ∂(Measure.count.withDensity fun k ↦ (fμ k : ℝ≥0∞)) = 0)
    (hsign : HasTwoSignChangesNonposTail φ J)
    (hzero_nhds : φ x₀ = 0 → x₀ + 1 ∈ J → 0 < φ (x₀ + 1)) :
    (∀ k ∈ J, 0 < upperTail (Measure.count.withDensity fun n ↦ (fμ n : ℝ≥0∞)) k →
        conditionalTailMean (Measure.count.withDensity fun n ↦ (fμ n : ℝ≥0∞)) φ k ≤ 0) ↔
      0 ≤ φ x₀ := by
  refine ⟨fun hall ↦ lem_tail_mean_sign_backward_int fμ hzero hx₀ hbot hfμ_x₀ hint hmean hall,
    fun h0 ↦ lem_tail_mean_sign_forward_int hzero hx₀ hbot hint hmean hsign
      (by rcases lt_or_eq_of_le h0 with hpos | heq
          · exact Or.inl hpos
          · exact Or.inr ⟨heq.symm, hzero_nhds heq.symm⟩)⟩

end Lemma27

/-! ### Shared initial-superlevel `≤_st` / `≤_hr` engine and Propositions 2.9 & 2.10 -/

section SignPatternAndSuperlevelCriteria

private lemma stochLe_real_of_initial_superlevel {fP fQ : ℝ → ℝ≥0}
    [IsProbabilityMeasure (volume.withDensity fun x ↦ (fP x : ℝ≥0∞))]
    [IsProbabilityMeasure (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞))]
    {J : Set ℝ}
    (hzero : ∀ x ∉ J, fP x = 0 ∧ fQ x = 0)
    {x₀ : ℝ} (hbot : ∀ x ∈ J, x₀ ≤ x)
    {A : Set ℝ}
    (hA_init : ∀ x ∈ J, ∀ y ∈ A, x ≤ y → x ∈ A)
    (hA_ge : ∀ x ∈ A, (fQ x : ℝ) ≤ (fP x : ℝ))
    (hA_le : ∀ x ∈ J \ A, (fP x : ℝ) ≤ (fQ x : ℝ)) :
    StochLe (volume.withDensity fun x ↦ (fP x : ℝ≥0∞))
      (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞)) := by
  set P : Measure ℝ := volume.withDensity fun x ↦ (fP x : ℝ≥0∞)
  set Q : Measure ℝ := volume.withDensity fun x ↦ (fQ x : ℝ≥0∞)
  have hP_Iio : P (Set.Iio x₀) = 0 := by
    rw [withDensity_apply _ measurableSet_Iio]
    refine setLIntegral_eq_zero measurableSet_Iio fun z hz ↦ ?_
    simp [(hzero z (fun hmem ↦ not_lt_of_ge (hbot z hmem) hz)).1]
  have hQ_Iio : Q (Set.Iio x₀) = 0 := by
    rw [withDensity_apply _ measurableSet_Iio]
    refine setLIntegral_eq_zero measurableSet_Iio fun z hz ↦ ?_
    simp [(hzero z (fun hmem ↦ not_lt_of_ge (hbot z hmem) hz)).2]
  intro x
  rcases le_or_gt x x₀ with hle | hgt
  · have hQ1 := upperTail_eq_one_sub_Ico_of_Iio_zero Q hQ_Iio le_rfl
    simp only [Set.Ico_self, measureReal_empty, sub_zero] at hQ1
    have hP_le : upperTail P x ≤ 1 := by
      simp only [upperTail_def, measureReal_def]
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    have hQ_ge : 1 ≤ upperTail Q x := hQ1 ▸ antitone_upperTail Q hle
    exact hP_le.trans hQ_ge
  · by_cases h_all_A : ∀ z ∈ J, z < x → z ∈ A
    · rw [upperTail_eq_one_sub_Ico_of_Iio_zero P hP_Iio hgt.le,
        upperTail_eq_one_sub_Ico_of_Iio_zero Q hQ_Iio hgt.le]
      refine sub_le_sub_left ?_ 1
      refine withDensity_real_le_of_forall_le measurableSet_Ico fun z hz ↦ ?_
      by_cases hzJ : z ∈ J
      · exact NNReal.coe_le_coe.mp (hA_ge z (h_all_A z hzJ hz.2))
      · simp [(hzero z hzJ).1, (hzero z hzJ).2]
    · push Not at h_all_A
      obtain ⟨w, hwJ, hwx, hw_notA⟩ := h_all_A
      rw [upperTail_def]
      refine withDensity_real_le_of_forall_le measurableSet_Ici fun z hz ↦ ?_
      by_cases hzJ : z ∈ J
      · have hz_notA : z ∉ A := fun hzA ↦
          hw_notA (hA_init w hwJ z hzA (hwx.le.trans hz))
        exact NNReal.coe_le_coe.mp (hA_le z ⟨hzJ, hz_notA⟩)
      · simp [(hzero z hzJ).1, (hzero z hzJ).2]

private lemma hazardRateOrderLe_real_of_initial_superlevel {fP fQ : ℝ → ℝ≥0}
    [IsProbabilityMeasure (volume.withDensity fun x ↦ (fP x : ℝ≥0∞))]
    [IsProbabilityMeasure (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞))]
    {J : Set ℝ} [J.OrdConnected]
    (hzero : ∀ x ∉ J, fP x = 0 ∧ fQ x = 0)
    (hpos : ∀ x ∈ J, 0 < fP x ∧ 0 < fQ x)
    {x₀ : ℝ} (hx₀ : x₀ ∈ J) (hbot : ∀ x ∈ J, x₀ ≤ x)
    {A : Set ℝ}
    (hA_init : ∀ x ∈ J, ∀ y ∈ A, x ≤ y → x ∈ A)
    (hA_ge : ∀ x ∈ A, (fQ x : ℝ) ≤ (fP x : ℝ))
    (hA_le : ∀ x ∈ J \ A, (fP x : ℝ) ≤ (fQ x : ℝ))
    (hanti : AntitoneOn (densityRatio fP fQ) (J \ A)) :
    HazardRateOrderLe (volume.withDensity fun x ↦ (fP x : ℝ≥0∞))
      (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞)) := by
  have hsto := stochLe_real_of_initial_superlevel hzero hbot hA_init hA_ge hA_le
  set P : Measure ℝ := volume.withDensity fun x ↦ (fP x : ℝ≥0∞)
  set Q : Measure ℝ := volume.withDensity fun x ↦ (fQ x : ℝ≥0∞)
  set ℓ : ℝ → ℝ≥0∞ := densityRatio fP fQ
  have hP_Iio : P (Set.Iio x₀) = 0 := by
    rw [withDensity_apply _ measurableSet_Iio]
    refine setLIntegral_eq_zero measurableSet_Iio fun z hz ↦ ?_
    simp [(hzero z (fun hmem ↦ not_lt_of_ge (hbot z hmem) hz)).1]
  have hQ_Iio : Q (Set.Iio x₀) = 0 := by
    rw [withDensity_apply _ measurableSet_Iio]
    refine setLIntegral_eq_zero measurableSet_Iio fun z hz ↦ ?_
    simp [(hzero z (fun hmem ↦ not_lt_of_ge (hbot z hmem) hz)).2]
  have hIco_eq : ∀ (f : ℝ → ℝ≥0) (x y : ℝ),
      (volume.withDensity fun z ↦ (f z : ℝ≥0∞)) (Set.Iio x₀) = 0 → x₀ < y →
      (volume.withDensity fun z ↦ (f z : ℝ≥0∞)).real (Set.Ico x y) =
        (volume.withDensity fun z ↦ (f z : ℝ≥0∞)).real (Set.Ioo (max x x₀) y) := by
    intro f x y hIio hy_gt
    have hsing : ∀ a : ℝ, (volume.withDensity fun z ↦ (f z : ℝ≥0∞)) {a} = 0 := fun a ↦ by
      rw [withDensity_apply _ (measurableSet_singleton a), Measure.restrict_singleton,
        lintegral_smul_measure, lintegral_dirac, Real.volume_singleton]
      simp
    have hIoo_Ico : ∀ a b : ℝ,
        (volume.withDensity fun z ↦ (f z : ℝ≥0∞)).real (Set.Ico a b) =
          (volume.withDensity fun z ↦ (f z : ℝ≥0∞)).real (Set.Ioo a b) := by
      intro a b
      by_cases hab : a < b
      · simp only [measureReal_def]
        congr 1
        rw [← Set.Ioo_union_left hab,
          measure_union
            (Set.disjoint_singleton_right.mpr fun h ↦ lt_irrefl a (Set.mem_Ioo.mp h).1)
            (measurableSet_singleton a), hsing a, add_zero]
      · push Not at hab
        rw [Set.Ico_eq_empty_of_le hab, Set.Ioo_eq_empty_of_le hab]
    rw [← hIoo_Ico]
    rcases le_or_gt x x₀ with hx_le | hx_gt
    · rw [max_eq_right hx_le]
      have hunion : Set.Ico x x₀ ∪ Set.Ico x₀ y = Set.Ico x y :=
        Set.Ico_union_Ico_eq_Ico hx_le hy_gt.le
      have hdisj : Disjoint (Set.Ico x x₀) (Set.Ico x₀ y) :=
        Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h2.1 h1.2
      have hsub : (volume.withDensity fun z ↦ (f z : ℝ≥0∞)) (Set.Ico x x₀) = 0 :=
        measure_mono_null Set.Ico_subset_Iio_self hIio
      simp only [measureReal_def]
      rw [← hunion, measure_union hdisj measurableSet_Ico, hsub, zero_add]
    · rw [max_eq_left hx_gt.le]
  rw [hazardRateOrderLe_def]
  refine ⟨fun x hQx ↦ le_antisymm ((hsto x).trans hQx.le) (upperTail_nonneg P x), ?_⟩
  intro x hx y hy hxy
  have hQx_pos : 0 < upperTail Q x := hx
  have hQy_pos : 0 < upperTail Q y := hy
  dsimp only
  rw [div_le_div_iff₀ hQy_pos hQx_pos]
  have hdiff := upperTail_mul_sub_mul_eq_Ico P Q hxy
  suffices hgoal :
      Q.real (Set.Ico x y) * upperTail P y ≤ P.real (Set.Ico x y) * upperTail Q y by
    linarith
  rcases eq_or_lt_of_le hxy with rfl | hlt
  · simp
  · by_cases hyJ : y ∈ J
    · rcases eq_or_lt_of_le (hbot y hyJ) with rfl | hy_gt
      · have hP0 : P.real (Set.Ico x x₀) = 0 := by
          simp [measureReal_def, measure_mono_null Set.Ico_subset_Iio_self hP_Iio]
        have hQ0 : Q.real (Set.Ico x x₀) = 0 := by
          simp [measureReal_def, measure_mono_null Set.Ico_subset_Iio_self hQ_Iio]
        rw [hP0, hQ0]
        simp
      · by_cases hyA : y ∈ A
        · have hIco_le : Q.real (Set.Ico x y) ≤ P.real (Set.Ico x y) := by
            rw [hIco_eq fQ x y hQ_Iio hy_gt, hIco_eq fP x y hP_Iio hy_gt]
            refine withDensity_real_le_of_forall_le measurableSet_Ioo fun z hz ↦ ?_
            have hz_gt : x₀ < z := (le_max_right x x₀).trans_lt hz.1
            have hzJ : z ∈ J := ‹J.OrdConnected›.out hx₀ hyJ ⟨hz_gt.le, hz.2.le⟩
            exact NNReal.coe_le_coe.mp (hA_ge z (hA_init z hzJ y hyA hz.2.le))
          exact mul_le_mul hIco_le (hsto y) (upperTail_nonneg P y) measureReal_nonneg
        · set c : ℝ := (fP y : ℝ) / (fQ y : ℝ)
          have hc_nonneg : 0 ≤ c := by positivity
          have hIco_bound : c * Q.real (Set.Ico x y) ≤ P.real (Set.Ico x y) := by
            rw [hIco_eq fQ x y hQ_Iio hy_gt, hIco_eq fP x y hP_Iio hy_gt]
            refine mul_withDensity_real_le_of_forall_ge measurableSet_Ioo hc_nonneg fun z hz ↦ ?_
            have hz_gt : x₀ < z := (le_max_right x x₀).trans_lt hz.1
            have hzJ : z ∈ J := ‹J.OrdConnected›.out hx₀ hyJ ⟨hz_gt.le, hz.2.le⟩
            by_cases hzA : z ∈ A
            · have h1 : (fQ z : ℝ) ≤ (fP z : ℝ) := hA_ge z hzA
              have hc_le1 : c ≤ 1 := (div_le_one (NNReal.coe_pos.mpr (hpos y hyJ).2)).mpr
                (hA_le y ⟨hyJ, hyA⟩)
              nlinarith [show (0 : ℝ) ≤ fQ z from NNReal.coe_nonneg _]
            · have hly_le_lz : ℓ y ≤ ℓ z := hanti ⟨hzJ, hzA⟩ ⟨hyJ, hyA⟩ hz.2.le
              dsimp only [ℓ] at hly_le_lz
              rw [densityRatio_of_pos (hpos y hyJ).2, densityRatio_of_pos (hpos z hzJ).2,
                ENNReal.ofReal_le_ofReal_iff (by positivity)] at hly_le_lz
              exact (le_div_iff₀ (NNReal.coe_pos.mpr (hpos z hzJ).2)).mp hly_le_lz
          have htail_bound : upperTail P y ≤ c * upperTail Q y := by
            rw [upperTail_def]
            refine withDensity_real_le_mul_of_forall_le measurableSet_Ici hc_nonneg fun z hz ↦ ?_
            by_cases hzJ : z ∈ J
            · have hz_notA : z ∉ A := fun hzA ↦ hyA (hA_init y hyJ z hzA hz)
              have hlz_le_ly : ℓ z ≤ ℓ y := hanti ⟨hyJ, hyA⟩ ⟨hzJ, hz_notA⟩ hz
              dsimp only [ℓ] at hlz_le_ly
              rw [densityRatio_of_pos (hpos y hyJ).2, densityRatio_of_pos (hpos z hzJ).2,
                ENNReal.ofReal_le_ofReal_iff (by positivity)] at hlz_le_ly
              exact (div_le_iff₀ (NNReal.coe_pos.mpr (hpos z hzJ).2)).mp hlz_le_ly
            · simp [(hzero z hzJ).1, (hzero z hzJ).2]
          calc Q.real (Set.Ico x y) * upperTail P y
              ≤ Q.real (Set.Ico x y) * (c * upperTail Q y) :=
                mul_le_mul_of_nonneg_left htail_bound measureReal_nonneg
            _ = (c * Q.real (Set.Ico x y)) * upperTail Q y := by ring
            _ ≤ P.real (Set.Ico x y) * upperTail Q y :=
                mul_le_mul_of_nonneg_right hIco_bound (upperTail_nonneg Q y)
    · rcases lt_or_ge y x₀ with hy_lt | hy_ge
      · have hIco_sub : Set.Ico x y ⊆ Set.Iio x₀ := fun z hz ↦ hz.2.trans hy_lt
        have hP0 : P.real (Set.Ico x y) = 0 := by
          simp [measureReal_def, measure_mono_null hIco_sub hP_Iio]
        have hQ0 : Q.real (Set.Ico x y) = 0 := by
          simp [measureReal_def, measure_mono_null hIco_sub hQ_Iio]
        simp [hP0, hQ0]
      · have hP0 : P (Set.Ici y) = 0 := by
          rw [withDensity_apply _ measurableSet_Ici]
          refine setLIntegral_eq_zero measurableSet_Ici fun z hz ↦ ?_
          have hzJ : z ∉ J := fun hz_mem ↦
            hyJ (‹J.OrdConnected›.out hx₀ hz_mem ⟨hy_ge, hz⟩)
          simp [(hzero z hzJ).1]
        have hP_tail0 : upperTail P y = 0 := by simp [upperTail_def, measureReal_def, hP0]
        rw [hP_tail0, mul_zero]
        exact mul_nonneg measureReal_nonneg (upperTail_nonneg Q y)

private lemma stochLe_int_of_initial_superlevel {fP fQ : ℤ → ℝ≥0}
    [IsProbabilityMeasure (Measure.count.withDensity fun k ↦ (fP k : ℝ≥0∞))]
    [IsProbabilityMeasure (Measure.count.withDensity fun k ↦ (fQ k : ℝ≥0∞))]
    {J : Set ℤ}
    (hzero : ∀ k ∉ J, fP k = 0 ∧ fQ k = 0)
    {x₀ : ℤ} (hbot : ∀ k ∈ J, x₀ ≤ k)
    {A : Set ℤ}
    (hA_init : ∀ k ∈ J, ∀ m ∈ A, k ≤ m → k ∈ A)
    (hA_ge : ∀ k ∈ A, (fQ k : ℝ) ≤ (fP k : ℝ))
    (hA_le : ∀ k ∈ J \ A, (fP k : ℝ) ≤ (fQ k : ℝ)) :
    StochLe (Measure.count.withDensity fun k ↦ (fP k : ℝ≥0∞))
      (Measure.count.withDensity fun k ↦ (fQ k : ℝ≥0∞)) := by
  set P : Measure ℤ := Measure.count.withDensity fun k ↦ (fP k : ℝ≥0∞)
  set Q : Measure ℤ := Measure.count.withDensity fun k ↦ (fQ k : ℝ≥0∞)
  have hP_Iio : P (Set.Iio x₀) = 0 := by
    rw [withDensity_apply _ MeasurableSet.of_discrete]
    refine setLIntegral_eq_zero MeasurableSet.of_discrete fun z hz ↦ ?_
    simp [(hzero z (fun hmem ↦ not_lt_of_ge (hbot z hmem) hz)).1]
  have hQ_Iio : Q (Set.Iio x₀) = 0 := by
    rw [withDensity_apply _ MeasurableSet.of_discrete]
    refine setLIntegral_eq_zero MeasurableSet.of_discrete fun z hz ↦ ?_
    simp [(hzero z (fun hmem ↦ not_lt_of_ge (hbot z hmem) hz)).2]
  intro k
  rcases le_or_gt k x₀ with hle | hgt
  · have hQ1 := upperTail_eq_one_sub_Ico_of_Iio_zero Q hQ_Iio le_rfl
    simp only [Set.Ico_self, measureReal_empty, sub_zero] at hQ1
    have hP_le : upperTail P k ≤ 1 := by
      simp only [upperTail_def, measureReal_def]
      rw [← ENNReal.toReal_one]
      exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    have hQ_ge : 1 ≤ upperTail Q k := hQ1 ▸ antitone_upperTail Q hle
    exact hP_le.trans hQ_ge
  · by_cases h_all_A : ∀ z ∈ J, z < k → z ∈ A
    · rw [upperTail_eq_one_sub_Ico_of_Iio_zero P hP_Iio hgt.le,
        upperTail_eq_one_sub_Ico_of_Iio_zero Q hQ_Iio hgt.le]
      refine sub_le_sub_left ?_ 1
      refine withDensity_real_le_of_forall_le MeasurableSet.of_discrete fun z hz ↦ ?_
      by_cases hzJ : z ∈ J
      · exact NNReal.coe_le_coe.mp (hA_ge z (h_all_A z hzJ hz.2))
      · simp [(hzero z hzJ).1, (hzero z hzJ).2]
    · push Not at h_all_A
      obtain ⟨w, hwJ, hwk, hw_notA⟩ := h_all_A
      rw [upperTail_def]
      refine withDensity_real_le_of_forall_le MeasurableSet.of_discrete fun z hz ↦ ?_
      by_cases hzJ : z ∈ J
      · have hz_notA : z ∉ A := fun hzA ↦
          hw_notA (hA_init w hwJ z hzA (hwk.le.trans hz))
        exact NNReal.coe_le_coe.mp (hA_le z ⟨hzJ, hz_notA⟩)
      · simp [(hzero z hzJ).1, (hzero z hzJ).2]

private lemma hazardRateOrderLe_int_of_initial_superlevel {fP fQ : ℤ → ℝ≥0}
    [IsProbabilityMeasure (Measure.count.withDensity fun k ↦ (fP k : ℝ≥0∞))]
    [IsProbabilityMeasure (Measure.count.withDensity fun k ↦ (fQ k : ℝ≥0∞))]
    {J : Set ℤ} [J.OrdConnected]
    (hzero : ∀ k ∉ J, fP k = 0 ∧ fQ k = 0)
    (hpos : ∀ k ∈ J, 0 < fP k ∧ 0 < fQ k)
    {x₀ : ℤ} (hx₀ : x₀ ∈ J) (hbot : ∀ k ∈ J, x₀ ≤ k)
    {A : Set ℤ}
    (hA_init : ∀ k ∈ J, ∀ m ∈ A, k ≤ m → k ∈ A)
    (hA_ge : ∀ k ∈ A, (fQ k : ℝ) ≤ (fP k : ℝ))
    (hA_le : ∀ k ∈ J \ A, (fP k : ℝ) ≤ (fQ k : ℝ))
    (hanti : AntitoneOn (densityRatio fP fQ) (J \ A)) :
    HazardRateOrderLe (Measure.count.withDensity fun k ↦ (fP k : ℝ≥0∞))
      (Measure.count.withDensity fun k ↦ (fQ k : ℝ≥0∞)) := by
  have hsto := stochLe_int_of_initial_superlevel hzero hbot hA_init hA_ge hA_le
  set P : Measure ℤ := Measure.count.withDensity fun k ↦ (fP k : ℝ≥0∞)
  set Q : Measure ℤ := Measure.count.withDensity fun k ↦ (fQ k : ℝ≥0∞)
  set ℓ : ℤ → ℝ≥0∞ := densityRatio fP fQ
  have hP_Iio : P (Set.Iio x₀) = 0 := by
    rw [withDensity_apply _ MeasurableSet.of_discrete]
    refine setLIntegral_eq_zero MeasurableSet.of_discrete fun z hz ↦ ?_
    simp [(hzero z (fun hmem ↦ not_lt_of_ge (hbot z hmem) hz)).1]
  have hQ_Iio : Q (Set.Iio x₀) = 0 := by
    rw [withDensity_apply _ MeasurableSet.of_discrete]
    refine setLIntegral_eq_zero MeasurableSet.of_discrete fun z hz ↦ ?_
    simp [(hzero z (fun hmem ↦ not_lt_of_ge (hbot z hmem) hz)).2]
  rw [hazardRateOrderLe_def]
  refine ⟨fun k hQk ↦ le_antisymm ((hsto k).trans hQk.le) (upperTail_nonneg P k), ?_⟩
  intro k hk m hm hkm
  have hQk_pos : 0 < upperTail Q k := hk
  have hQm_pos : 0 < upperTail Q m := hm
  dsimp only
  rw [div_le_div_iff₀ hQm_pos hQk_pos]
  have hdiff := upperTail_mul_sub_mul_eq_Ico P Q hkm
  suffices hgoal :
      Q.real (Set.Ico k m) * upperTail P m ≤ P.real (Set.Ico k m) * upperTail Q m by
    linarith
  rcases eq_or_lt_of_le hkm with rfl | hlt
  · simp
  · by_cases hmJ : m ∈ J
    · rcases eq_or_lt_of_le (hbot m hmJ) with rfl | hm_gt
      · have hP0 : P.real (Set.Ico k x₀) = 0 := by
          simp [measureReal_def, measure_mono_null Set.Ico_subset_Iio_self hP_Iio]
        have hQ0 : Q.real (Set.Ico k x₀) = 0 := by
          simp [measureReal_def, measure_mono_null Set.Ico_subset_Iio_self hQ_Iio]
        rw [hP0, hQ0]
        simp
      · by_cases hmA : m ∈ A
        · have hIco_le : Q.real (Set.Ico k m) ≤ P.real (Set.Ico k m) := by
            refine withDensity_real_le_of_forall_le MeasurableSet.of_discrete fun n hn ↦ ?_
            by_cases hn_lt : n < x₀
            · simp [(hzero n (fun hmem ↦ not_lt_of_ge (hbot n hmem) hn_lt)).1,
                (hzero n (fun hmem ↦ not_lt_of_ge (hbot n hmem) hn_lt)).2]
            · push Not at hn_lt
              have hnJ : n ∈ J := ‹J.OrdConnected›.out hx₀ hmJ ⟨hn_lt, hn.2.le⟩
              exact NNReal.coe_le_coe.mp (hA_ge n (hA_init n hnJ m hmA hn.2.le))
          exact mul_le_mul hIco_le (hsto m) (upperTail_nonneg P m) measureReal_nonneg
        · set c : ℝ := (fP m : ℝ) / (fQ m : ℝ)
          have hc_nonneg : 0 ≤ c := by positivity
          have hIco_bound : c * Q.real (Set.Ico k m) ≤ P.real (Set.Ico k m) := by
            refine mul_withDensity_real_le_of_forall_ge MeasurableSet.of_discrete hc_nonneg
              fun n hn ↦ ?_
            by_cases hn_lt : n < x₀
            · simp [(hzero n (fun hmem ↦ not_lt_of_ge (hbot n hmem) hn_lt)).1,
                (hzero n (fun hmem ↦ not_lt_of_ge (hbot n hmem) hn_lt)).2]
            · push Not at hn_lt
              have hnJ : n ∈ J := ‹J.OrdConnected›.out hx₀ hmJ ⟨hn_lt, hn.2.le⟩
              by_cases hnA : n ∈ A
              · have h1 : (fQ n : ℝ) ≤ (fP n : ℝ) := hA_ge n hnA
                have hc_le1 : c ≤ 1 := (div_le_one (NNReal.coe_pos.mpr (hpos m hmJ).2)).mpr
                  (hA_le m ⟨hmJ, hmA⟩)
                nlinarith [show (0 : ℝ) ≤ fQ n from NNReal.coe_nonneg _]
              · have hlm_le_ln : ℓ m ≤ ℓ n := hanti ⟨hnJ, hnA⟩ ⟨hmJ, hmA⟩ hn.2.le
                dsimp only [ℓ] at hlm_le_ln
                rw [densityRatio_of_pos (hpos m hmJ).2, densityRatio_of_pos (hpos n hnJ).2,
                  ENNReal.ofReal_le_ofReal_iff (by positivity)] at hlm_le_ln
                exact (le_div_iff₀ (NNReal.coe_pos.mpr (hpos n hnJ).2)).mp hlm_le_ln
          have htail_bound : upperTail P m ≤ c * upperTail Q m := by
            rw [upperTail_def]
            refine withDensity_real_le_mul_of_forall_le MeasurableSet.of_discrete hc_nonneg
              fun z hz ↦ ?_
            by_cases hzJ : z ∈ J
            · have hz_notA : z ∉ A := fun hzA ↦ hmA (hA_init m hmJ z hzA hz)
              have hlz_le_ly : ℓ z ≤ ℓ m := hanti ⟨hmJ, hmA⟩ ⟨hzJ, hz_notA⟩ hz
              dsimp only [ℓ] at hlz_le_ly
              rw [densityRatio_of_pos (hpos m hmJ).2, densityRatio_of_pos (hpos z hzJ).2,
                ENNReal.ofReal_le_ofReal_iff (by positivity)] at hlz_le_ly
              exact (div_le_iff₀ (NNReal.coe_pos.mpr (hpos z hzJ).2)).mp hlz_le_ly
            · simp [(hzero z hzJ).1, (hzero z hzJ).2]
          calc Q.real (Set.Ico k m) * upperTail P m
              ≤ Q.real (Set.Ico k m) * (c * upperTail Q m) :=
                mul_le_mul_of_nonneg_left htail_bound measureReal_nonneg
            _ = (c * Q.real (Set.Ico k m)) * upperTail Q m := by ring
            _ ≤ P.real (Set.Ico k m) * upperTail Q m :=
                mul_le_mul_of_nonneg_right hIco_bound (upperTail_nonneg Q m)
    · rcases lt_or_ge m x₀ with hm_lt | hm_ge
      · have hIco_sub : Set.Ico k m ⊆ Set.Iio x₀ := fun z hz ↦ hz.2.trans hm_lt
        have hP0 : P.real (Set.Ico k m) = 0 := by
          simp [measureReal_def, measure_mono_null hIco_sub hP_Iio]
        have hQ0 : Q.real (Set.Ico k m) = 0 := by
          simp [measureReal_def, measure_mono_null hIco_sub hQ_Iio]
        simp [hP0, hQ0]
      · have hP0 : P (Set.Ici m) = 0 := by
          rw [withDensity_apply _ MeasurableSet.of_discrete]
          refine setLIntegral_eq_zero MeasurableSet.of_discrete fun z hz ↦ ?_
          have hzJ : z ∉ J := fun hz_mem ↦
            hmJ (‹J.OrdConnected›.out hx₀ hz_mem ⟨hm_ge, hz⟩)
          simp [(hzero z hzJ).1]
        have hP_tail0 : upperTail P m = 0 := by simp [upperTail_def, measureReal_def, hP0]
        rw [hP_tail0, mul_zero]
        exact mul_nonneg measureReal_nonneg (upperTail_nonneg Q m)

private lemma stochLe_of_forall_J_tail_pos {E : Type*} [MeasurableSpace E] [LinearOrder E]
    [TopologicalSpace E] [OrderTopology E] [OpensMeasurableSpace E]
    {μ : Measure E} {fP fQ : E → ℝ≥0} (hfP : Measurable fP) (hfQ : Measurable fQ)
    [IsProbabilityMeasure (μ.withDensity fun x ↦ (fP x : ℝ≥0∞))]
    [IsProbabilityMeasure (μ.withDensity fun x ↦ (fQ x : ℝ≥0∞))]
    {J : Set E} [J.OrdConnected]
    (hzero : ∀ x ∉ J, fP x = 0 ∧ fQ x = 0)
    (hpos : ∀ x ∈ J, 0 < fP x ∧ 0 < fQ x)
    {x₀ : E} (hx₀ : x₀ ∈ J) (hbot : ∀ x ∈ J, x₀ ≤ x)
    (hall : ∀ x ∈ J, 0 < upperTail (μ.withDensity fun y ↦ (fQ y : ℝ≥0∞)) x →
      upperTail (μ.withDensity fun y ↦ (fP y : ℝ≥0∞)) x ≤
        upperTail (μ.withDensity fun y ↦ (fQ y : ℝ≥0∞)) x) :
    StochLe (μ.withDensity fun x ↦ (fP x : ℝ≥0∞))
      (μ.withDensity fun x ↦ (fQ x : ℝ≥0∞)) := by
  set P : Measure E := μ.withDensity fun x ↦ (fP x : ℝ≥0∞)
  set Q : Measure E := μ.withDensity fun x ↦ (fQ x : ℝ≥0∞)
  have hQ_Iio : Q (Set.Iio x₀) = 0 := by
    rw [withDensity_apply _ measurableSet_Iio]
    refine setLIntegral_eq_zero measurableSet_Iio fun z hz ↦ ?_
    simp [(hzero z (fun hmem ↦ not_lt_of_ge (hbot z hmem) hz)).2]
  intro x
  by_cases hxJ : x ∈ J
  · rcases eq_or_lt_of_le (upperTail_nonneg Q x) with h0 | hpos_tail
    · have hQ0 : Q (Set.Ici x) = 0 := by
        rw [upperTail_def] at h0
        rw [measureReal_def, eq_comm, ENNReal.toReal_eq_zero_iff] at h0
        exact h0.resolve_right (measure_ne_top Q _)
      have hae : ∀ᵐ z ∂(μ.restrict (Set.Ici x)), (fQ z : ℝ≥0∞) = 0 := by
        rw [withDensity_apply _ measurableSet_Ici] at hQ0
        exact (lintegral_eq_zero_iff' hfQ.coe_nnreal_ennreal.aemeasurable).mp hQ0
      have hP0 : P (Set.Ici x) = 0 := by
        rw [withDensity_apply _ measurableSet_Ici,
          lintegral_eq_zero_iff' hfP.coe_nnreal_ennreal.aemeasurable]
        filter_upwards [hae] with z hz
        have hQz0 : fQ z = 0 := by simpa using hz
        have hzJ : z ∉ J := fun hz_mem ↦ (hpos z hz_mem).2.ne' hQz0
        simp [(hzero z hzJ).1]
      simp [upperTail_def, measureReal_def, hP0, hQ0]
    · exact hall x hxJ hpos_tail
  · rcases le_or_gt x x₀ with hle | hgt
    · have hQ1 := upperTail_eq_one_sub_Ico_of_Iio_zero Q hQ_Iio le_rfl
      simp only [Set.Ico_self, measureReal_empty, sub_zero] at hQ1
      have hP_le : upperTail P x ≤ 1 := by
        simp only [upperTail_def, measureReal_def]
        rw [← ENNReal.toReal_one]
        exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
      have hQ_ge : 1 ≤ upperTail Q x := hQ1 ▸ antitone_upperTail Q hle
      exact hP_le.trans hQ_ge
    · have hP0 : P (Set.Ici x) = 0 := by
        rw [withDensity_apply _ measurableSet_Ici]
        refine setLIntegral_eq_zero measurableSet_Ici fun z hz ↦ ?_
        have hzJ : z ∉ J := fun hz_mem ↦
          hxJ (‹J.OrdConnected›.out hx₀ hz_mem ⟨hgt.le, hz⟩)
        simp [(hzero z hzJ).1]
      have hQ0 : Q (Set.Ici x) = 0 := by
        rw [withDensity_apply _ measurableSet_Ici]
        refine setLIntegral_eq_zero measurableSet_Ici fun z hz ↦ ?_
        have hzJ : z ∉ J := fun hz_mem ↦
          hxJ (‹J.OrdConnected›.out hx₀ hz_mem ⟨hgt.le, hz⟩)
        simp [(hzero z hzJ).2]
      simp [upperTail_def, measureReal_def, hP0, hQ0]

/-- **At-most-two-sign-changes likelihood-ratio kernel criterion (continuous case)**: let
`P, Q` have common support interval `J ⊆ ℝ` with finite left endpoint `x₀ ∈ J` and suppose
`φ(x) := fP(x)/fQ(x) - 1` is continuous at `x₀` within `J`, has at most two sign changes on `J`
with a nonpositive right tail, and satisfies `φ(x₀) = 0 → φ > 0` on a right-neighbourhood of `x₀`.
Then `P ≤_st Q ↔ 1 ≤ ℓ(x₀)`. If in addition `ℓ` is nonincreasing on `{x ∈ J | φ(x) ≤ 0}`,
then `P ≤_hr Q ↔ 1 ≤ ℓ(x₀)`. -/
theorem prop_ylp_kernel_real {fP fQ : ℝ → ℝ≥0}
    (hfP : Measurable fP) (hfQ : Measurable fQ)
    [IsProbabilityMeasure (volume.withDensity fun x ↦ (fP x : ℝ≥0∞))]
    [IsProbabilityMeasure (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞))]
    {J : Set ℝ} [J.OrdConnected]
    (hzero : ∀ x ∉ J, fP x = 0 ∧ fQ x = 0)
    (hpos : ∀ x ∈ J, 0 < fP x ∧ 0 < fQ x)
    {x₀ δ : ℝ} (hx₀ : x₀ ∈ J) (hbot : ∀ x ∈ J, x₀ ≤ x)
    (hδ : 0 < δ) (hIoo : Set.Ioo x₀ (x₀ + δ) ⊆ J)
    (hcont : ContinuousWithinAt (fun x ↦ (fP x : ℝ) / (fQ x : ℝ) - 1) J x₀)
    (hsign : HasTwoSignChangesNonposTail (fun x ↦ (fP x : ℝ) / (fQ x : ℝ) - 1) J)
    (hzero_nhds : (fP x₀ : ℝ) / (fQ x₀ : ℝ) - 1 = 0 →
      ∃ δ₁ > 0, ∀ z ∈ J, x₀ < z → z < x₀ + δ₁ → 0 < (fP z : ℝ) / (fQ z : ℝ) - 1) :
    (StochLe (volume.withDensity fun x ↦ (fP x : ℝ≥0∞))
        (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞)) ↔
      1 ≤ densityRatio fP fQ x₀) ∧
    (AntitoneOn (densityRatio fP fQ) {x ∈ J | (fP x : ℝ) / (fQ x : ℝ) - 1 ≤ 0} →
      (HazardRateOrderLe (volume.withDensity fun x ↦ (fP x : ℝ≥0∞))
          (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞)) ↔
        1 ≤ densityRatio fP fQ x₀)) := by
  set P : Measure ℝ := volume.withDensity fun x ↦ (fP x : ℝ≥0∞)
  set Q : Measure ℝ := volume.withDensity fun x ↦ (fQ x : ℝ≥0∞)
  set φ : ℝ → ℝ := fun x ↦ (fP x : ℝ) / (fQ x : ℝ) - 1
  have hsupp_sub : ∀ x, fP x ≠ 0 → fQ x ≠ 0 := by
    intro x hP_ne
    by_cases hxJ : x ∈ J
    · exact (hpos x hxJ).2.ne'
    · exact False.elim (hP_ne (hzero x hxJ).1)
  have hint : Integrable φ Q := integrable_densityRatio_sub_one hfP hfQ hsupp_sub
  have hmean : ∫ x, φ x ∂Q = 0 := by
    rw [← setIntegral_univ, setIntegral_densityRatio_sub_one hfP hfQ hsupp_sub MeasurableSet.univ,
      probReal_univ, probReal_univ, sub_self]
  have hlem := lem_tail_mean_sign_real hfQ (fun x hx ↦ (hzero x hx).2) hx₀ hbot hδ hIoo
    (fun z hz ↦ (hpos z (hIoo hz)).2) hcont hint hmean hsign hzero_nhds
  have hφ₀_iff : 0 ≤ φ x₀ ↔ 1 ≤ densityRatio fP fQ x₀ := by
    dsimp only [φ]
    rw [densityRatio_of_pos (hpos x₀ hx₀).2, ← ENNReal.ofReal_one,
      ENNReal.ofReal_le_ofReal_iff (by positivity)]
    constructor <;> intro h <;> linarith
  have hsto_iff : StochLe P Q ↔ 1 ≤ densityRatio fP fQ x₀ := by
    rw [← hφ₀_iff, ← hlem]
    refine ⟨fun hsto x _ htail ↦ ?_, fun hall ↦
      stochLe_of_forall_J_tail_pos hfP hfQ hzero hpos hx₀ hbot fun x hxJ hpos_tail ↦ ?_⟩
    · rw [conditionalTailMean_nonpos_iff htail,
        setIntegral_densityRatio_sub_one hfP hfQ hsupp_sub measurableSet_Ici]
      exact sub_nonpos.mpr (hsto x)
    · have hcond := hall x hxJ hpos_tail
      rw [conditionalTailMean_nonpos_iff hpos_tail,
        setIntegral_densityRatio_sub_one hfP hfQ hsupp_sub measurableSet_Ici] at hcond
      simp only [upperTail_def]
      linarith
  refine ⟨hsto_iff, fun hanti ↦ ?_⟩
  refine ⟨fun hhr ↦ hsto_iff.mp hhr.stochLe_real, fun h1 ↦ ?_⟩
  have hφ₀_nonneg : 0 ≤ φ x₀ := hφ₀_iff.mpr h1
  obtain ⟨b, hpos_left, hneg_right⟩ :=
    single_cut_of_twoSignChanges_real hx₀ hδ hIoo hsign
      (by rcases lt_or_eq_of_le hφ₀_nonneg with hpos0 | heq0
          · exact Or.inl hpos0
          · exact Or.inr ⟨heq0.symm, hzero_nhds heq0.symm⟩)
  let A : Set ℝ := {x ∈ J | x < b ∨ (x = b ∧ 0 ≤ φ b)}
  have hA_init : ∀ x ∈ J, ∀ y ∈ A, x ≤ y → x ∈ A := by
    intro x hxJ y hyA hxy
    refine ⟨hxJ, ?_⟩
    rcases lt_or_eq_of_le hxy with hlt | rfl
    · exact Or.inl (hlt.trans_le (hyA.2.elim le_of_lt (fun h ↦ h.1.le)))
    · exact hyA.2
  have hA_ge : ∀ x ∈ A, (fQ x : ℝ) ≤ (fP x : ℝ) := by
    intro x hxA
    have hφx : 0 ≤ φ x := by
      rcases eq_or_lt_of_le (hbot x hxA.1) with rfl | hgt
      · exact hφ₀_nonneg
      · rcases hxA.2 with hlt | ⟨rfl, hφb⟩
        · exact hpos_left x hxA.1 hgt hlt
        · exact hφb
    dsimp only [φ] at hφx
    exact (one_le_div (NNReal.coe_pos.mpr (hpos x hxA.1).2)).mp (by linarith)
  have hA_le : ∀ x ∈ J \ A, (fP x : ℝ) ≤ (fQ x : ℝ) := by
    intro x hx
    have hφx : φ x ≤ 0 := by
      rcases lt_trichotomy x b with hlt | rfl | hgt
      · exact False.elim (hx.2 ⟨hx.1, Or.inl hlt⟩)
      · by_contra hpos_b
        push Not at hpos_b
        exact hx.2 ⟨hx.1, Or.inr ⟨rfl, hpos_b.le⟩⟩
      · exact hneg_right x hx.1 hgt
    dsimp only [φ] at hφx
    exact (div_le_one (NNReal.coe_pos.mpr (hpos x hx.1).2)).mp (by linarith)
  have hanti' : AntitoneOn (densityRatio fP fQ) (J \ A) := by
    refine hanti.mono fun x hx ↦ ⟨hx.1, ?_⟩
    have hle := hA_le x hx
    have := (div_le_one (NNReal.coe_pos.mpr (hpos x hx.1).2)).mpr hle
    linarith
  exact hazardRateOrderLe_real_of_initial_superlevel hzero hpos hx₀ hbot hA_init hA_ge hA_le hanti'

/-- **At-most-two-sign-changes likelihood-ratio kernel criterion (discrete case)**: let
`P, Q` have common integer support interval `J ⊆ ℤ` with least element `x₀ ∈ J` and suppose
`φ(k) := fP(k)/fQ(k) - 1` has at most two sign changes on `J` with a nonpositive right tail,
and satisfies `φ(x₀) = 0 → x₀ + 1 ∈ J → φ(x₀ + 1) > 0`. Then `P ≤_st Q ↔ 1 ≤ ℓ(x₀)`.
If in addition `ℓ` is nonincreasing on `{k ∈ J | φ(k) ≤ 0}`, then `P ≤_hr Q ↔ 1 ≤ ℓ(x₀)`. -/
theorem prop_ylp_kernel_int (fP fQ : ℤ → ℝ≥0)
    [IsProbabilityMeasure (Measure.count.withDensity fun k ↦ (fP k : ℝ≥0∞))]
    [IsProbabilityMeasure (Measure.count.withDensity fun k ↦ (fQ k : ℝ≥0∞))]
    {J : Set ℤ} [J.OrdConnected]
    (hzero : ∀ k ∉ J, fP k = 0 ∧ fQ k = 0)
    (hpos : ∀ k ∈ J, 0 < fP k ∧ 0 < fQ k)
    {x₀ : ℤ} (hx₀ : x₀ ∈ J) (hbot : ∀ k ∈ J, x₀ ≤ k)
    (hsign : HasTwoSignChangesNonposTail (fun k ↦ (fP k : ℝ) / (fQ k : ℝ) - 1) J)
    (hzero_nhds : (fP x₀ : ℝ) / (fQ x₀ : ℝ) - 1 = 0 →
      x₀ + 1 ∈ J → 0 < (fP (x₀ + 1) : ℝ) / (fQ (x₀ + 1) : ℝ) - 1) :
    (StochLe (Measure.count.withDensity fun k ↦ (fP k : ℝ≥0∞))
        (Measure.count.withDensity fun k ↦ (fQ k : ℝ≥0∞)) ↔
      1 ≤ densityRatio fP fQ x₀) ∧
    (AntitoneOn (densityRatio fP fQ) {k ∈ J | (fP k : ℝ) / (fQ k : ℝ) - 1 ≤ 0} →
      (HazardRateOrderLe (Measure.count.withDensity fun k ↦ (fP k : ℝ≥0∞))
          (Measure.count.withDensity fun k ↦ (fQ k : ℝ≥0∞)) ↔
        1 ≤ densityRatio fP fQ x₀)) := by
  set P : Measure ℤ := Measure.count.withDensity fun k ↦ (fP k : ℝ≥0∞)
  set Q : Measure ℤ := Measure.count.withDensity fun k ↦ (fQ k : ℝ≥0∞)
  set φ : ℤ → ℝ := fun k ↦ (fP k : ℝ) / (fQ k : ℝ) - 1
  have hsupp_sub : ∀ k, fP k ≠ 0 → fQ k ≠ 0 := by
    intro k hP_ne
    by_cases hkJ : k ∈ J
    · exact (hpos k hkJ).2.ne'
    · exact False.elim (hP_ne (hzero k hkJ).1)
  have hint : Integrable φ Q :=
    integrable_densityRatio_sub_one Measurable.of_discrete Measurable.of_discrete hsupp_sub
  have hmean : ∫ k, φ k ∂Q = 0 := by
    rw [← setIntegral_univ,
      setIntegral_densityRatio_sub_one Measurable.of_discrete Measurable.of_discrete
        hsupp_sub MeasurableSet.univ,
      probReal_univ, probReal_univ, sub_self]
  have hlem := lem_tail_mean_sign_int fQ (fun k hk ↦ (hzero k hk).2) hx₀ hbot (hpos x₀ hx₀).2
    hint hmean hsign hzero_nhds
  have hφ₀_iff : 0 ≤ φ x₀ ↔ 1 ≤ densityRatio fP fQ x₀ := by
    dsimp only [φ]
    rw [densityRatio_of_pos (hpos x₀ hx₀).2, ← ENNReal.ofReal_one,
      ENNReal.ofReal_le_ofReal_iff (by positivity)]
    constructor <;> intro h <;> linarith
  have hsto_iff : StochLe P Q ↔ 1 ≤ densityRatio fP fQ x₀ := by
    rw [← hφ₀_iff, ← hlem]
    refine ⟨fun hsto k _ htail ↦ ?_, fun hall ↦
      stochLe_of_forall_J_tail_pos Measurable.of_discrete Measurable.of_discrete hzero hpos hx₀ hbot
        fun k hkJ hpos_tail ↦ ?_⟩
    · rw [conditionalTailMean_nonpos_iff htail,
        setIntegral_densityRatio_sub_one Measurable.of_discrete Measurable.of_discrete
          hsupp_sub MeasurableSet.of_discrete]
      exact sub_nonpos.mpr (hsto k)
    · have hcond := hall k hkJ hpos_tail
      rw [conditionalTailMean_nonpos_iff hpos_tail,
        setIntegral_densityRatio_sub_one Measurable.of_discrete Measurable.of_discrete
          hsupp_sub MeasurableSet.of_discrete] at hcond
      simp only [upperTail_def]
      linarith
  refine ⟨hsto_iff, fun hanti ↦ ?_⟩
  refine ⟨fun hhr ↦ hsto_iff.mp hhr.stochLe_int, fun h1 ↦ ?_⟩
  have hφ₀_nonneg : 0 ≤ φ x₀ := hφ₀_iff.mpr h1
  obtain ⟨b₁, b₂, _, hleft, hmid, hright⟩ := hsign
  let A : Set ℤ := {k ∈ J | k < b₂ ∨ (k = b₂ ∧ 0 ≤ φ b₂)}
  have hA_init : ∀ k ∈ J, ∀ m ∈ A, k ≤ m → k ∈ A := by
    intro k hkJ m hmA hkm
    refine ⟨hkJ, ?_⟩
    rcases lt_or_eq_of_le hkm with hlt | rfl
    · exact Or.inl (hlt.trans_le (hmA.2.elim le_of_lt (fun h ↦ h.1.le)))
    · exact hmA.2
  have hA_ge : ∀ k ∈ A, (fQ k : ℝ) ≤ (fP k : ℝ) := by
    intro k hkA
    have hφk : 0 ≤ φ k := by
      rcases eq_or_lt_of_le (hbot k hkA.1) with rfl | hgt
      · exact hφ₀_nonneg
      · rcases hkA.2 with hlt | ⟨rfl, hφb⟩
        · by_cases hb₁_le : b₁ ≤ x₀
          · exact hmid k hkA.1 (hb₁_le.trans_lt hgt) hlt
          · push Not at hb₁_le
            rcases lt_or_eq_of_le hφ₀_nonneg with hpos0 | heq0
            · exact False.elim (not_lt_of_ge (hleft x₀ hx₀ hb₁_le) hpos0)
            · have hx1J : x₀ + 1 ∈ J := ‹J.OrdConnected›.out hx₀ hkA.1 ⟨by omega, by omega⟩
              rcases lt_or_eq_of_le (show x₀ + 1 ≤ b₁ by omega) with h1_lt | rfl
              · exact False.elim
                  (not_lt_of_ge (hleft (x₀ + 1) hx1J h1_lt) (hzero_nhds heq0.symm hx1J))
              · rcases eq_or_lt_of_le (show x₀ + 1 ≤ k by omega) with rfl | h1_lt_k
                · exact (hzero_nhds heq0.symm hx1J).le
                · exact hmid k hkA.1 h1_lt_k hlt
        · exact hφb
    dsimp only [φ] at hφk
    exact (one_le_div (NNReal.coe_pos.mpr (hpos k hkA.1).2)).mp (by linarith)
  have hA_le : ∀ k ∈ J \ A, (fP k : ℝ) ≤ (fQ k : ℝ) := by
    intro k hk
    have hφk : φ k ≤ 0 := by
      rcases lt_trichotomy k b₂ with hlt | rfl | hgt
      · exact False.elim (hk.2 ⟨hk.1, Or.inl hlt⟩)
      · by_contra hpos_b
        push Not at hpos_b
        exact hk.2 ⟨hk.1, Or.inr ⟨rfl, hpos_b.le⟩⟩
      · exact hright k hk.1 hgt
    dsimp only [φ] at hφk
    exact (div_le_one (NNReal.coe_pos.mpr (hpos k hk.1).2)).mp (by linarith)
  have hanti' : AntitoneOn (densityRatio fP fQ) (J \ A) := by
    refine hanti.mono fun k hk ↦ ⟨hk.1, ?_⟩
    have hle := hA_le k hk
    have := (div_le_one (NNReal.coe_pos.mpr (hpos k hk.1).2)).mpr hle
    linarith
  exact hazardRateOrderLe_int_of_initial_superlevel hzero hpos hx₀ hbot hA_init hA_ge hA_le hanti'

/-- **One-sided superlevel-interval criterion (continuous case)**: let `P, Q` have common
support interval `J ⊆ ℝ` with finite least element `x₀ ∈ J` (`x₀ = min J`). If `1 ≤ ℓ(x₀)` and the
superlevel set `A := {x ∈ J | 1 ≤ ℓ(x)}` is an interval (`OrdConnected`), then `P ≤_st Q`. If in
addition `ℓ` is nonincreasing on `J \ A`, then `P ≤_hr Q`. -/
theorem prop_ylp_one_sided_score_real (fP fQ : ℝ → ℝ≥0)
    [IsProbabilityMeasure (volume.withDensity fun x ↦ (fP x : ℝ≥0∞))]
    [IsProbabilityMeasure (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞))]
    {J : Set ℝ} [J.OrdConnected]
    (hzero : ∀ x ∉ J, fP x = 0 ∧ fQ x = 0)
    (hpos : ∀ x ∈ J, 0 < fP x ∧ 0 < fQ x)
    {x₀ : ℝ} (hx₀ : x₀ ∈ J) (hbot : ∀ x ∈ J, x₀ ≤ x)
    (hℓ₀ : 1 ≤ densityRatio fP fQ x₀)
    (hA_ord : {x ∈ J | 1 ≤ densityRatio fP fQ x}.OrdConnected) :
    StochLe (volume.withDensity fun x ↦ (fP x : ℝ≥0∞))
        (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞)) ∧
      (AntitoneOn (densityRatio fP fQ) (J \ {x ∈ J | 1 ≤ densityRatio fP fQ x}) →
        HazardRateOrderLe (volume.withDensity fun x ↦ (fP x : ℝ≥0∞))
          (volume.withDensity fun x ↦ (fQ x : ℝ≥0∞))) := by
  let A : Set ℝ := {x ∈ J | 1 ≤ densityRatio fP fQ x}
  have hx₀A : x₀ ∈ A := ⟨hx₀, hℓ₀⟩
  have hA_init : ∀ x ∈ J, ∀ y ∈ A, x ≤ y → x ∈ A := fun x hxJ y hyA hxy ↦
    hA_ord.out hx₀A hyA ⟨hbot x hxJ, hxy⟩
  have hA_ge : ∀ x ∈ A, (fQ x : ℝ) ≤ (fP x : ℝ) := by
    intro x hxA
    have h1 := hxA.2
    rw [densityRatio_of_pos (hpos x hxA.1).2, ← ENNReal.ofReal_one,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    exact (one_le_div (NNReal.coe_pos.mpr (hpos x hxA.1).2)).mp h1
  have hA_le : ∀ x ∈ J \ A, (fP x : ℝ) ≤ (fQ x : ℝ) := by
    intro x hx
    have hlt : densityRatio fP fQ x < 1 := lt_of_not_ge fun h1 ↦ hx.2 ⟨hx.1, h1⟩
    rw [densityRatio_of_pos (hpos x hx.1).2, ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at hlt
    exact ((div_lt_one (NNReal.coe_pos.mpr (hpos x hx.1).2)).mp hlt).le
  exact ⟨stochLe_real_of_initial_superlevel hzero hbot hA_init hA_ge hA_le,
    fun hanti ↦
      hazardRateOrderLe_real_of_initial_superlevel hzero hpos hx₀ hbot hA_init hA_ge hA_le hanti⟩

/-- **One-sided superlevel-interval criterion (discrete case)**: let `P, Q` have common
integer support interval `J ⊆ ℤ` with least element `x₀ ∈ J`. If `1 ≤ ℓ(x₀)` and the superlevel set
`A := {k ∈ J | 1 ≤ ℓ(k)}` is an interval (`OrdConnected`), then `P ≤_st Q`. If in addition `ℓ` is
nonincreasing on `J \ A`, then `P ≤_hr Q`. -/
theorem prop_ylp_one_sided_score_int (fP fQ : ℤ → ℝ≥0)
    [IsProbabilityMeasure (Measure.count.withDensity fun k ↦ (fP k : ℝ≥0∞))]
    [IsProbabilityMeasure (Measure.count.withDensity fun k ↦ (fQ k : ℝ≥0∞))]
    {J : Set ℤ} [J.OrdConnected]
    (hzero : ∀ k ∉ J, fP k = 0 ∧ fQ k = 0)
    (hpos : ∀ k ∈ J, 0 < fP k ∧ 0 < fQ k)
    {x₀ : ℤ} (hx₀ : x₀ ∈ J) (hbot : ∀ k ∈ J, x₀ ≤ k)
    (hℓ₀ : 1 ≤ densityRatio fP fQ x₀)
    (hA_ord : {k ∈ J | 1 ≤ densityRatio fP fQ k}.OrdConnected) :
    StochLe (Measure.count.withDensity fun k ↦ (fP k : ℝ≥0∞))
        (Measure.count.withDensity fun k ↦ (fQ k : ℝ≥0∞)) ∧
      (AntitoneOn (densityRatio fP fQ) (J \ {k ∈ J | 1 ≤ densityRatio fP fQ k}) →
        HazardRateOrderLe (Measure.count.withDensity fun k ↦ (fP k : ℝ≥0∞))
          (Measure.count.withDensity fun k ↦ (fQ k : ℝ≥0∞))) := by
  let A : Set ℤ := {k ∈ J | 1 ≤ densityRatio fP fQ k}
  have hx₀A : x₀ ∈ A := ⟨hx₀, hℓ₀⟩
  have hA_init : ∀ k ∈ J, ∀ m ∈ A, k ≤ m → k ∈ A := fun k hkJ m hmA hkm ↦
    hA_ord.out hx₀A hmA ⟨hbot k hkJ, hkm⟩
  have hA_ge : ∀ k ∈ A, (fQ k : ℝ) ≤ (fP k : ℝ) := by
    intro k hkA
    have h1 := hkA.2
    rw [densityRatio_of_pos (hpos k hkA.1).2, ← ENNReal.ofReal_one,
      ENNReal.ofReal_le_ofReal_iff (by positivity)] at h1
    exact (one_le_div (NNReal.coe_pos.mpr (hpos k hkA.1).2)).mp h1
  have hA_le : ∀ k ∈ J \ A, (fP k : ℝ) ≤ (fQ k : ℝ) := by
    intro k hk
    have hlt : densityRatio fP fQ k < 1 := lt_of_not_ge fun h1 ↦ hk.2 ⟨hk.1, h1⟩
    rw [densityRatio_of_pos (hpos k hk.1).2, ← ENNReal.ofReal_one,
      ENNReal.ofReal_lt_ofReal_iff zero_lt_one] at hlt
    exact ((div_lt_one (NNReal.coe_pos.mpr (hpos k hk.1).2)).mp hlt).le
  exact ⟨stochLe_int_of_initial_superlevel hzero hbot hA_init hA_ge hA_le,
    fun hanti ↦
      hazardRateOrderLe_int_of_initial_superlevel hzero hpos hx₀ hbot hA_init hA_ge hA_le hanti⟩

end SignPatternAndSuperlevelCriteria

end Papers.arxiv_2605_11973
