module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anton Malandii, Stan Uryasev, "Biased Mean
   Quadrangle and Applications", arXiv:2603.26901 (v1), https://arxiv.org/abs/2603.26901.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_26901.BMQProperties

/-!
# Biased Mean Quadrangle: Quantile Representations and `x = 0` Coherence

This module formalizes Proposition 3.2, Corollary 3.3, and Corollary 3.4 of Malandii and Uryasev
(`arXiv:2603.26901v1`),
establishing the Kusuoka-type quantile representations of `(R_x, D_x, V_x, E_x)`, the uniqueness of
the `x = 0` error projection minimizer `𝔼[X]`, and the regularity, coherence, Kusuoka
representation, and regret minimization formula for the Mean Quadrangle at `x = 0`.

## Main declarations

* `Papers.arxiv_2603_26901.isGreatest_bmqError_quantile`,
  `Papers.arxiv_2603_26901.bmqError_eq_sSup_quantileError`,
  `Papers.arxiv_2603_26901.isGreatest_bmqRegret_quantile`,
  `Papers.arxiv_2603_26901.bmqRegret_eq_sSup_quantileRegret`,
  `Papers.arxiv_2603_26901.isGreatest_bmqDeviation_quantile`,
  `Papers.arxiv_2603_26901.bmqDeviation_eq_sSup_quantileDeviation`,
  `Papers.arxiv_2603_26901.isGreatest_bmqRisk_quantile`,
  `Papers.arxiv_2603_26901.bmqRisk_eq_sSup_quantileRisk`: Proposition 3.2,
  Kusuoka-type representations of `(R_x, D_x, V_x, E_x)` in terms of the Quantile Quadrangle.
* `Papers.arxiv_2603_26901.isMinOn_bmqError_zero_iff`,
  `Papers.arxiv_2603_26901.isCoherentRiskMeasure_bmqRisk_zero`,
  `Papers.arxiv_2603_26901.isRegularRiskQuadrangle_bmq_zero`,
  `isCoherentRiskQuadrangle_bmq_zero`: Corollary 3.3, uniqueness of the mean statistic and
  regularity/coherence at
  `x = 0`.
* `Papers.arxiv_2603_26901.bmqRisk_zero_kusuoka`,
  `Papers.arxiv_2603_26901.bmqRisk_zero_eq_iInf_regret`: Corollary 3.4, Kusuoka representation and
  regret minimization formula for `R_0`.
* `Papers.arxiv_2603_26901.cvarScaled_sub_l1Const`,
  `Papers.arxiv_2603_26901.cvarScaled_continuousOn_Icc`,
  `Papers.arxiv_2603_26901.cvarScaled_concaveOn_Icc`: scaled CVaR shift, continuity, and
  concavity properties on `[0, 1]`.

## Source correspondence

* Proposition 3.2 (`\label{prop 2}`, `main.tex:769-798`): `isGreatest_bmqError_quantile`,
  `bmqError_eq_sSup_quantileError`, `isGreatest_bmqRegret_quantile`,
  `bmqRegret_eq_sSup_quantileRegret`, `isGreatest_bmqDeviation_quantile`,
  `bmqDeviation_eq_sSup_quantileDeviation`, `isGreatest_bmqRisk_quantile`,
  `bmqRisk_eq_sSup_quantileRisk`.
* Corollary 3.4 (`main.tex:806-820`): `bmqRisk_zero_kusuoka`, `bmqRisk_zero_eq_iInf_regret`.
* Corollary 3.3 (`\label{cor:reg+coherence}`, `main.tex:760-766`): `isMinOn_bmqError_zero_iff`,
  `isCoherentRiskMeasure_bmqRisk_zero`, `isRegularRiskQuadrangle_bmq_zero`,
  `isCoherentRiskQuadrangle_bmq_zero`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2603_26901

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)

/-! ### Proposition 3.2 and Corollary 3.4 (Part 1): Quantile Representations of BMQ -/

section Proposition32

private lemma integrableOn_map_quantile_Ioo [IsProbabilityMeasure P] (X : Lp ℝ 1 P) :
    IntegrableOn (P.map X).quantile (Ioo (0 : ℝ) 1) := by
  have : IsProbabilityMeasure (P.map X) := inferInstance
  exact ((P.map X).integrableOn_quantile_iff).mpr
    ((integrable_map_measure aestronglyMeasurable_id (L1.aemeasurable_coeFn X)).mpr
      (L1.integrable_coeFn X))

private lemma cvar_sub_l1Const [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Ioo (0 : ℝ) 1)
    (X : Lp ℝ 1 P) (c : ℝ) :
    cvar P α (X - l1Const P c) = cvar P α X - c := by
  have h1 := cvar_eq_iInf_ruObj P hα (X - l1Const P c)
  have h2 := cvar_eq_iInf_ruObj P hα X
  have hshift : (Set.range fun y : ℝ ↦
      y + (1 - α)⁻¹ * l1PosPartMean P ((X - l1Const P c) - l1Const P y)) =
      (fun z ↦ z - c) '' (Set.range fun u : ℝ ↦
        u + (1 - α)⁻¹ * l1PosPartMean P (X - l1Const P u)) := by
    ext z; simp only [Set.mem_range, Set.mem_image, exists_exists_eq_and]
    refine ⟨fun ⟨y, hy⟩ ↦ ⟨y + c, ?_⟩, fun ⟨u, hu⟩ ↦ ⟨u - c, ?_⟩⟩
    · have hX : (X - l1Const P c) - l1Const P y = X - l1Const P (y + c) := by
        rw [l1Const_add]; abel
      rw [← hX]; linarith
    · have hX : X - l1Const P (u - c) - l1Const P c = X - l1Const P u := by
        rw [sub_sub, ← l1Const_add P (u - c) c, sub_add_cancel]
      have hX' : (X - l1Const P c) - l1Const P (u - c) = X - l1Const P u := by
        rw [sub_right_comm]; exact hX
      rw [hX']; linarith
  rw [hshift] at h1
  refine h1.unique ⟨fun _ ⟨z, hz, h⟩ ↦ by linarith [h2.1 hz], fun b hb ↦ ?_⟩
  have hb' : b + c ≤ cvar P α X := h2.2 (fun z hz ↦ by linarith [hb ⟨z, hz, rfl⟩])
  linarith

lemma cvarScaled_sub_l1Const [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    (X : Lp ℝ 1 P) (c : ℝ) :
    cvarScaled P α (X - l1Const P c) = cvarScaled P α X - (1 - α) * c := by
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · rw [cvarScaled_zero, cvarScaled_zero, l1Mean_sub, l1Mean_l1Const, sub_zero, one_mul]
  rcases eq_or_lt_of_le hα.2 with rfl | hα1
  · rw [cvarScaled_one, cvarScaled_one, sub_self, zero_mul, sub_zero]
  rw [cvarScaled_eq_mul_cvar P (ne_of_lt hα1), cvarScaled_eq_mul_cvar P (ne_of_lt hα1),
    cvar_sub_l1Const P ⟨hα0, hα1⟩]
  ring

private lemma cvarScaled_mono [IsProbabilityMeasure P] {α : ℝ} (hα : α ∈ Icc (0 : ℝ) 1)
    {X Y : Lp ℝ 1 P} (hXY : X ≤ Y) :
    cvarScaled P α X ≤ cvarScaled P α Y := by
  rcases eq_or_lt_of_le hα.1 with rfl | hα0
  · rw [cvarScaled_zero, cvarScaled_zero, l1Mean_apply, l1Mean_apply]
    exact integral_mono_ae (L1.integrable_coeFn X) (L1.integrable_coeFn Y)
      ((Lp.coeFn_le X Y).mpr hXY)
  rcases eq_or_lt_of_le hα.2 with rfl | hα1
  · rw [cvarScaled_one, cvarScaled_one]
  rw [cvarScaled_eq_mul_cvar P (ne_of_lt hα1), cvarScaled_eq_mul_cvar P (ne_of_lt hα1),
    cvar_apply, cvar_apply]
  exact mul_le_mul_of_nonneg_left
    ((isCoherentRiskMeasure_l1ExpectedShortfall (P := P) ⟨hα0, hα1⟩).monotone hXY)
    (sub_nonneg.mpr hα.2)

lemma cvarScaled_continuousOn_Icc [IsProbabilityMeasure P] (X : Lp ℝ 1 P) :
    ContinuousOn (fun α : ℝ ↦ cvarScaled P α X) (Icc 0 1) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro u v huv
  let q := (P.map X).quantile
  have hq := integrableOn_map_quantile_Ioo P X
  let μ := volume.restrict (Ioo (0 : ℝ) 1)
  have hfn : ∀ a : Icc (0 : ℝ) 1,
      ((Icc (0 : ℝ) 1).domRestrict (fun α : ℝ ↦ cvarScaled P α X)) a =
        ∫ t, (Ioo (a : ℝ) 1).indicator q t ∂μ := by
    intro a; simp only [Set.domRestrict_apply, cvarScaled_apply, μ]
    rw [integral_indicator measurableSet_Ioo, Measure.restrict_restrict measurableSet_Ioo,
      inter_eq_left.mpr (Ioo_subset_Ioo a.2.1 le_rfl)]
  simp_rw [Function.comp_def, hfn]
  have huv_val : Tendsto (fun n ↦ (u n : ℝ)) atTop (nhds (v : ℝ)) :=
    continuous_subtype_val.continuousAt.tendsto.comp huv
  refine tendsto_integral_of_dominated_convergence (fun t ↦ ‖q t‖)
    (fun n ↦ hq.aestronglyMeasurable.indicator measurableSet_Ioo) hq.norm
    (fun n ↦ Filter.Eventually.of_forall fun t ↦ by
      by_cases ht : t ∈ Ioo (u n : ℝ) 1
      · simp [Set.indicator_of_mem ht]
      · simp [Set.indicator_of_notMem ht])
    ?_
  have hae : ∀ᵐ t ∂μ, t ≠ (v : ℝ) := by
    rw [ae_iff]
    have hsub : {t : ℝ | ¬ t ≠ (v : ℝ)} ⊆ {(v : ℝ)} := fun t ht ↦ by simpa using ht
    exact measure_mono_null hsub
      (le_antisymm ((Measure.restrict_apply_le _ _).trans_eq (measure_singleton _)) bot_le)
  filter_upwards [hae] with t ht_ne
  by_cases ht_v : t ∈ Ioo (v : ℝ) 1
  · refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [(tendsto_order.mp huv_val).2 t ht_v.1] with n hn
    simp [Set.mem_Ioo.mpr ⟨hn, ht_v.2⟩, ht_v]
  · simp only [mem_Ioo, not_and_or, not_lt] at ht_v
    rcases ht_v with hle | hge
    · have hlt : t < (v : ℝ) := lt_of_le_of_ne hle ht_ne
      refine tendsto_nhds_of_eventually_eq ?_
      filter_upwards [(tendsto_order.mp huv_val).1 t hlt] with n hn
      simp [show t ∉ Ioo (u n : ℝ) 1 from fun h ↦ not_lt_of_gt h.1 hn,
        show t ∉ Ioo (v : ℝ) 1 from fun h ↦ not_lt_of_gt h.1 hlt]
    · refine tendsto_nhds_of_eventually_eq (Filter.Eventually.of_forall fun n ↦ ?_)
      simp [show t ∉ Ioo (u n : ℝ) 1 from fun h ↦ not_lt_of_ge hge h.2,
        show t ∉ Ioo (v : ℝ) 1 from fun h ↦ not_lt_of_ge hge h.2]

lemma cvarScaled_concaveOn_Icc [IsProbabilityMeasure P] (X : Lp ℝ 1 P) :
    ConcaveOn ℝ (Icc (0 : ℝ) 1) (fun α : ℝ ↦ cvarScaled P α X) := by
  let q := (P.map X).quantile
  have hq := integrableOn_map_quantile_Ioo P X
  have hmono : MonotoneOn q (Ioo (0 : ℝ) 1) := (P.map X).monotoneOn_quantile
  have hsplit : ∀ {α β : ℝ}, 0 ≤ α → α ≤ β → β ≤ 1 →
      cvarScaled P α X = (∫ u in Ioo α β, q u) + cvarScaled P β X := by
    intro α β hα0 hαβ hβ1
    rcases eq_or_lt_of_le hαβ with rfl | hlt
    · simp [cvarScaled_apply]
    have hae_set : (Ioo α 1 : Set ℝ) =ᵐ[volume] Ioo α β ∪ Ioo β 1 := by
      rw [ae_eq_set]
      refine ⟨measure_mono_null (fun u hu ↦ ?_) (measure_singleton β),
        measure_mono_null (fun u hu ↦ ?_) (measure_singleton β)⟩
      · rw [Set.mem_sdiff, mem_Ioo, mem_union, mem_Ioo, mem_Ioo] at hu
        rw [mem_singleton_iff]; by_contra hne
        rcases lt_trichotomy u β with h1 | rfl | h2
        · exact hu.2 (Or.inl ⟨hu.1.1, h1⟩)
        · exact hne rfl
        · exact hu.2 (Or.inr ⟨h2, hu.1.2⟩)
      · rw [Set.mem_sdiff, mem_union, mem_Ioo, mem_Ioo, mem_Ioo] at hu
        exfalso; rcases hu.1 with ⟨hu1, hu2⟩ | ⟨hu1, hu2⟩
        · exact hu.2 ⟨hu1, hu2.trans_le hβ1⟩
        · exact hu.2 ⟨hlt.trans hu1, hu2⟩
    rw [cvarScaled_apply, cvarScaled_apply, setIntegral_congr_set hae_set]
    exact setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_gt h1.2 h2.1)
      measurableSet_Ioo (hq.mono_set (Ioo_subset_Ioo hα0 hβ1))
      (hq.mono_set (Ioo_subset_Ioo (hα0.trans hlt.le) le_rfl))
  have hle_case : ∀ {α β a b : ℝ}, α ∈ Icc (0 : ℝ) 1 → β ∈ Icc (0 : ℝ) 1 → α ≤ β →
      0 ≤ a → 0 ≤ b → a + b = 1 →
      a * cvarScaled P α X + b * cvarScaled P β X ≤ cvarScaled P (a * α + b * β) X := by
    intro α β a b hα hβ hαβ ha hb hab
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simp
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1; simp
    rcases eq_or_lt_of_le hαβ with rfl | hlt
    · rw [show a * α + b * α = α by linear_combination α * hab]
      linear_combination cvarScaled P α X * hab
    let γ := a * α + b * β
    have hαγ : α < γ := by
      dsimp only [γ]; calc α = a * α + b * α := by linear_combination -α * hab
        _ < a * α + b * β := by nlinarith
    have hγβ : γ < β := by
      dsimp only [γ]; calc a * α + b * β < a * β + b * β := by nlinarith
        _ = β := by linear_combination β * hab
    have hγ0 : 0 < γ := hα.1.trans_lt hαγ
    have hγ1 : γ < 1 := hγβ.trans_le hβ.2
    have h1 := hsplit hα.1 hαγ.le hγ1.le
    have h2 := hsplit hγ0.le hγβ.le hβ.2
    have hint1 : ∫ u in Ioo α γ, q u ≤ (γ - α) * q γ := by
      rw [show (γ - α) * q γ = ∫ _ in Ioo α γ, q γ by
        rw [setIntegral_const, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hαγ.le), smul_eq_mul]]
      exact setIntegral_mono_on (hq.mono_set (Ioo_subset_Ioo hα.1 hγ1.le))
        (integrableOn_const (by simp : volume (Ioo α γ) ≠ ∞)) measurableSet_Ioo
        fun u hu ↦ hmono ⟨hα.1.trans_lt hu.1, hu.2.trans hγ1⟩ ⟨hγ0, hγ1⟩ hu.2.le
    have hint2 : (β - γ) * q γ ≤ ∫ u in Ioo γ β, q u := by
      rw [show (β - γ) * q γ = ∫ _ in Ioo γ β, q γ by
        rw [setIntegral_const, Measure.real, Real.volume_Ioo,
          ENNReal.toReal_ofReal (sub_nonneg.mpr hγβ.le), smul_eq_mul]]
      exact setIntegral_mono_on (integrableOn_const (by simp : volume (Ioo γ β) ≠ ∞))
        (hq.mono_set (Ioo_subset_Ioo hγ0.le hβ.2)) measurableSet_Ioo
        fun u hu ↦ hmono ⟨hγ0, hγ1⟩ ⟨hγ0.trans hu.1, hu.2.trans_le hβ.2⟩ hu.1.le
    have hdiff1 : γ - α = b * (β - α) := by
      dsimp only [γ]; calc a * α + b * β - α = b * (β - α) + α * (a + b - 1) := by ring
        _ = b * (β - α) := by rw [hab]; ring
    have hdiff2 : β - γ = a * (β - α) := by
      dsimp only [γ]; calc β - (a * α + b * β) = a * (β - α) + β * (1 - (a + b)) := by ring
        _ = a * (β - α) := by rw [hab]; ring
    have hkey : a * (∫ u in Ioo α γ, q u) ≤ b * (∫ u in Ioo γ β, q u) := by
      have h1' : a * (∫ u in Ioo α γ, q u) ≤ a * (b * (β - α) * q γ) :=
        mul_le_mul_of_nonneg_left (hdiff1 ▸ hint1) ha_pos.le
      have h2' : b * (a * (β - α) * q γ) ≤ b * (∫ u in Ioo γ β, q u) :=
        mul_le_mul_of_nonneg_left (hdiff2 ▸ hint2) hb_pos.le
      linarith
    dsimp only [γ] at h1 h2
    have h2' : cvarScaled P β X =
        cvarScaled P (a * α + b * β) X - ∫ u in Ioo (a * α + b * β) β, q u := by linarith
    calc a * cvarScaled P α X + b * cvarScaled P β X
        = a * ((∫ u in Ioo α (a * α + b * β), q u) + cvarScaled P (a * α + b * β) X) +
            b * (cvarScaled P (a * α + b * β) X - ∫ u in Ioo (a * α + b * β) β, q u) := by
          rw [h1, h2']
      _ = (a * (∫ u in Ioo α (a * α + b * β), q u) -
            b * (∫ u in Ioo (a * α + b * β) β, q u)) +
            (a + b) * cvarScaled P (a * α + b * β) X := by ring
      _ ≤ 0 + 1 * cvarScaled P (a * α + b * β) X := by rw [hab]; linarith
      _ = cvarScaled P (a * α + b * β) X := by ring
  refine ⟨convex_Icc 0 1, fun α hα β hβ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  rcases le_total α β with hαβ | hβα
  · exact hle_case hα hβ hαβ ha hb hab
  · have hsym := hle_case hβ hα hβα hb ha (by linarith)
    rw [add_comm (b * cvarScaled P β X), add_comm (b * β)] at hsym; exact hsym

private lemma sSup_image_Ioo_eq_of_isGreatest_Icc {g : ℝ → ℝ} {M : ℝ}
    (hcont : ContinuousOn g (Icc (0 : ℝ) 1)) (hgreat : IsGreatest (g '' Icc (0 : ℝ) 1) M) :
    sSup (g '' Ioo (0 : ℝ) 1) = M := by
  have hne : (g '' Ioo (0 : ℝ) 1).Nonempty := ⟨g (1 / 2), 1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩
  have hbdd : BddAbove (g '' Ioo (0 : ℝ) 1) :=
    ⟨M, fun _ ⟨α, hα, h⟩ ↦ h ▸ hgreat.2 ⟨α, Ioo_subset_Icc_self hα, rfl⟩⟩
  refine le_antisymm (csSup_le hne fun _ ⟨α, hα, h⟩ ↦
    h ▸ hgreat.2 ⟨α, Ioo_subset_Icc_self hα, rfl⟩) (le_of_forall_lt fun z hz ↦ ?_)
  rcases hgreat.1 with ⟨α₀, hα₀, hM⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousOn_iff.mp hcont α₀ hα₀ (g α₀ - z) (by linarith)
  have hmem_of : ∀ α ∈ Ioo (0 : ℝ) 1, dist α α₀ < δ → z < g α := fun α hα hdist ↦ by
    have hdist_g := hδ α (Ioo_subset_Icc_self hα) hdist
    rw [Real.dist_eq, abs_lt] at hdist_g; linarith
  rcases eq_or_lt_of_le hα₀.1 with rfl | hα₀_pos
  · let α := min (δ / 2) (1 / 2)
    have hα_mem : α ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_min (half_pos hδ_pos) (by norm_num), (min_le_right _ _).trans_lt (by norm_num)⟩
    refine (hmem_of α hα_mem ?_).trans_le (le_csSup hbdd ⟨α, hα_mem, rfl⟩)
    rw [Real.dist_eq, sub_zero, abs_of_pos hα_mem.1]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ_pos)
  · rcases eq_or_lt_of_le hα₀.2 with rfl | hα₀_lt1
    · let α := max (1 - δ / 2) (1 / 2)
      have hα_mem : α ∈ Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le (by norm_num) (le_max_right _ _),
        max_lt (sub_lt_self _ (half_pos hδ_pos)) (by norm_num)⟩
      refine (hmem_of α hα_mem ?_).trans_le (le_csSup hbdd ⟨α, hα_mem, rfl⟩)
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hα_mem.2), neg_sub]
      linarith [le_max_left (1 - δ / 2) (1 / 2)]
    · exact (hmem_of α₀ ⟨hα₀_pos, hα₀_lt1⟩ (by simpa using hδ_pos)).trans_le
        (le_csSup hbdd ⟨α₀, ⟨hα₀_pos, hα₀_lt1⟩, rfl⟩)

/-- **Proposition 3.2 (Kusuoka representation of `E_x` on `[0, 1]`)** (`\label{prop 2}`,
`main.tex:775`): `E_x(X)` is the maximum over `α ∈ [0, 1]` of
`α 𝔼[X₊] + (1 - α) 𝔼[X₋] - (1 - α) x₊ - α x₋`. -/
theorem isGreatest_bmqError_quantile (x : ℝ) (X : Lp ℝ 1 P) :
    IsGreatest ((fun α : ℝ ↦
      (α * l1PosPartMean P X + (1 - α) * l1NegPartMean P X) - (1 - α) * posPart x -
        α * negPart x) '' Icc (0 : ℝ) 1) (bmqError P x X) := by
  refine ⟨?_, fun _ ⟨α, hα, h⟩ ↦ ?_⟩
  · rw [bmqError_apply]
    rcases le_total (l1NegPartMean P X - posPart x) (l1PosPartMean P X - negPart x) with hle | hge
    · exact ⟨1, ⟨zero_le_one, le_rfl⟩, by rw [max_eq_right hle]; ring⟩
    · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by rw [max_eq_left hge]; ring⟩
  · rw [← h, bmqError_apply]
    have h1 : l1NegPartMean P X - posPart x ≤
        max (l1NegPartMean P X - posPart x) (l1PosPartMean P X - negPart x) := le_max_left _ _
    have h2 : l1PosPartMean P X - negPart x ≤
        max (l1NegPartMean P X - posPart x) (l1PosPartMean P X - negPart x) := le_max_right _ _
    have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα.2
    have hmul := add_le_add (mul_le_mul_of_nonneg_left h2 hα.1)
      (mul_le_mul_of_nonneg_left h1 h1α)
    linarith

/-- **Proposition 3.2 (`(0, 1)` supremum representation of `E_x`)** (`\label{prop 2}`,
`main.tex:775`): `E_x(X) = sup_{α ∈ (0, 1)} { (1 - α)(E_α(X) - x₊) - α x₋ }`. -/
theorem bmqError_eq_sSup_quantileError (x : ℝ) (X : Lp ℝ 1 P) :
    bmqError P x X = sSup ((fun α : ℝ ↦
      (1 - α) * (quantileError P α X - posPart x) - α * negPart x) '' Ioo (0 : ℝ) 1) := by
  let g : ℝ → ℝ := fun α ↦
    (α * l1PosPartMean P X + (1 - α) * l1NegPartMean P X) - (1 - α) * posPart x - α * negPart x
  have himg : (fun α : ℝ ↦ (1 - α) * (quantileError P α X - posPart x) - α * negPart x) ''
      Ioo (0 : ℝ) 1 = g '' Ioo (0 : ℝ) 1 := Set.image_congr fun α hα ↦ by
    have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα.2)
    rw [quantileError_apply]; dsimp only [g]; field_simp [h1α]
  rw [himg, sSup_image_Ioo_eq_of_isGreatest_Icc (by fun_prop)
    (isGreatest_bmqError_quantile P x X)]

/-- **Proposition 3.2 (Kusuoka representation of `V_x` on `[0, 1]`)** (`\label{prop 2}`,
`main.tex:774`): `V_x(X)` is the maximum over `α ∈ [0, 1]` of
`𝔼[X₊] - (1 - α) x₊ + α (𝔼[X] - x₋)`. -/
theorem isGreatest_bmqRegret_quantile (x : ℝ) (X : Lp ℝ 1 P) :
    IsGreatest ((fun α : ℝ ↦
      l1PosPartMean P X - (1 - α) * posPart x + α * (l1Mean P X - negPart x)) '' Icc (0 : ℝ) 1)
      (bmqRegret P x X) := by
  have heq : ∀ α : ℝ,
      l1PosPartMean P X - (1 - α) * posPart x + α * (l1Mean P X - negPart x) =
        ((α * l1PosPartMean P X + (1 - α) * l1NegPartMean P X) - (1 - α) * posPart x -
          α * negPart x) + l1Mean P X := fun α ↦ by
    rw [l1Mean_eq_posPart_sub_negPart P X]; ring
  have hgreat := isGreatest_bmqError_quantile P x X
  refine ⟨?_, fun _ ⟨α, hα, h⟩ ↦ ?_⟩
  · rcases hgreat.1 with ⟨α, hα, hval⟩
    refine ⟨α, hα, ?_⟩
    dsimp only at hval ⊢
    rw [heq α, hval, bmqRegret_apply]
  · rw [← h]; dsimp only
    rw [heq α, bmqRegret_apply]; linarith [hgreat.2 ⟨α, hα, rfl⟩]

/-- **Proposition 3.2 (`(0, 1)` supremum representation of `V_x`)** (`\label{prop 2}`,
`main.tex:774`): `V_x(X) = sup_{α ∈ (0, 1)} { (1 - α)(V_α(X) - x₊) + α (𝔼[X] - x₋) }`. -/
theorem bmqRegret_eq_sSup_quantileRegret (x : ℝ) (X : Lp ℝ 1 P) :
    bmqRegret P x X = sSup ((fun α : ℝ ↦
      (1 - α) * (quantileRegret P α X - posPart x) + α * (l1Mean P X - negPart x)) ''
        Ioo (0 : ℝ) 1) := by
  let g : ℝ → ℝ := fun α ↦
    l1PosPartMean P X - (1 - α) * posPart x + α * (l1Mean P X - negPart x)
  have himg : (fun α : ℝ ↦
      (1 - α) * (quantileRegret P α X - posPart x) + α * (l1Mean P X - negPart x)) ''
      Ioo (0 : ℝ) 1 = g '' Ioo (0 : ℝ) 1 := Set.image_congr fun α hα ↦ by
    have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr (ne_of_gt hα.2)
    rw [quantileRegret_apply]; dsimp only [g]; field_simp [h1α]
  rw [himg, sSup_image_Ioo_eq_of_isGreatest_Icc (by fun_prop)
    (isGreatest_bmqRegret_quantile P x X)]

/-- **Proposition 3.2 (Kusuoka representation of `D_x` on `[0, 1]`)** (`\label{prop 2}`,
`main.tex:773`): `D_x(X)` is the maximum over `α ∈ [0, 1]` of
`(1 - α) CVaR_α(X) - (1 - α) 𝔼[X] - (1 - α) x₊ - α x₋`. -/
theorem isGreatest_bmqDeviation_quantile [IsProbabilityMeasure P] (x : ℝ) (X : Lp ℝ 1 P) :
    IsGreatest ((fun α : ℝ ↦
      cvarScaled P α X - (1 - α) * l1Mean P X - (1 - α) * posPart x - α * negPart x) ''
        Icc (0 : ℝ) 1) (bmqDeviation P x X) := by
  have heq : ∀ α ∈ Icc (0 : ℝ) 1,
      cvarScaled P α X - (1 - α) * l1Mean P X - (1 - α) * posPart x - α * negPart x =
        (α * x + cvarScaled P α (X - l1Const P (l1Mean P X))) - posPart x := fun α hα ↦ by
    rw [cvarScaled_sub_l1Const P hα]
    have hx : α * (x - posPart x) = α * (-negPart x) :=
      congrArg (α * ·) (by linarith [posPart_sub_negPart x])
    linarith
  have hgreat := isGreatest_superExp_dual P (X - l1Const P (l1Mean P X)) x
  refine ⟨?_, fun _ ⟨α, hα, h⟩ ↦ ?_⟩
  · rcases hgreat.1 with ⟨α, hα, hval⟩
    refine ⟨α, hα, ?_⟩
    dsimp only at hval ⊢
    rw [heq α hα, hval, bmqDeviation_eq_superExp_sub]
  · rw [← h]; dsimp only
    rw [heq α hα, bmqDeviation_eq_superExp_sub]; linarith [hgreat.2 ⟨α, hα, rfl⟩]

/-- **Proposition 3.2 (`(0, 1)` supremum representation of `D_x`)** (`\label{prop 2}`,
`main.tex:773`): `D_x(X) = sup_{α ∈ (0, 1)} { (1 - α)(D_α(X) - x₊) - α x₋ }`. -/
theorem bmqDeviation_eq_sSup_quantileDeviation [IsProbabilityMeasure P] (x : ℝ) (X : Lp ℝ 1 P) :
    bmqDeviation P x X = sSup ((fun α : ℝ ↦
      (1 - α) * (quantileDeviation P α X - posPart x) - α * negPart x) '' Ioo (0 : ℝ) 1) := by
  let g : ℝ → ℝ := fun α ↦
    cvarScaled P α X - (1 - α) * l1Mean P X - (1 - α) * posPart x - α * negPart x
  have hcont : ContinuousOn g (Icc (0 : ℝ) 1) :=
    ((((cvarScaled_continuousOn_Icc P X).sub (((continuous_const.sub continuous_id).mul
      continuous_const).continuousOn)).sub (((continuous_const.sub continuous_id).mul
      continuous_const).continuousOn)).sub
      ((continuous_id.mul continuous_const).continuousOn))
  have himg : (fun α : ℝ ↦ (1 - α) * (quantileDeviation P α X - posPart x) - α * negPart x) ''
      Ioo (0 : ℝ) 1 = g '' Ioo (0 : ℝ) 1 := Set.image_congr fun α hα ↦ by
    dsimp only [g]; rw [quantileDeviation_apply, cvarScaled_eq_mul_cvar P (ne_of_lt hα.2)]; ring
  rw [himg, sSup_image_Ioo_eq_of_isGreatest_Icc hcont (isGreatest_bmqDeviation_quantile P x X)]

/-- **Proposition 3.2 (Kusuoka representation of `R_x` on `[0, 1]`)** (`\label{prop 2}`,
`main.tex:772`): `R_x(X)` is the maximum over `α ∈ [0, 1]` of
`(1 - α) CVaR_α(X) - (1 - α) x₊ + α (𝔼[X] - x₋)`. -/
theorem isGreatest_bmqRisk_quantile [IsProbabilityMeasure P] (x : ℝ) (X : Lp ℝ 1 P) :
    IsGreatest ((fun α : ℝ ↦
      cvarScaled P α X - (1 - α) * posPart x + α * (l1Mean P X - negPart x)) '' Icc (0 : ℝ) 1)
      (bmqRisk P x X) := by
  have heq : ∀ α : ℝ,
      cvarScaled P α X - (1 - α) * posPart x + α * (l1Mean P X - negPart x) =
        (cvarScaled P α X - (1 - α) * l1Mean P X - (1 - α) * posPart x - α * negPart x) +
          l1Mean P X := fun α ↦ by ring
  have hgreat := isGreatest_bmqDeviation_quantile P x X
  refine ⟨?_, fun _ ⟨α, hα, h⟩ ↦ ?_⟩
  · rcases hgreat.1 with ⟨α, hα, hval⟩
    refine ⟨α, hα, ?_⟩
    dsimp only at hval ⊢
    rw [heq α, hval, bmqRisk_apply]
  · rw [← h]; dsimp only
    rw [heq α, bmqRisk_apply]; linarith [hgreat.2 ⟨α, hα, rfl⟩]

/-- **Proposition 3.2 (`(0, 1)` supremum representation of `R_x`)** (`\label{prop 2}`,
`main.tex:772`): `R_x(X) = sup_{α ∈ (0, 1)} { (1 - α)(R_α(X) - x₊) + α (𝔼[X] - x₋) }`. -/
theorem bmqRisk_eq_sSup_quantileRisk [IsProbabilityMeasure P] (x : ℝ) (X : Lp ℝ 1 P) :
    bmqRisk P x X = sSup ((fun α : ℝ ↦
      (1 - α) * (quantileRisk P α X - posPart x) + α * (l1Mean P X - negPart x)) ''
        Ioo (0 : ℝ) 1) := by
  let g : ℝ → ℝ := fun α ↦
    cvarScaled P α X - (1 - α) * posPart x + α * (l1Mean P X - negPart x)
  have hcont : ContinuousOn g (Icc (0 : ℝ) 1) :=
    (((cvarScaled_continuousOn_Icc P X).sub (((continuous_const.sub continuous_id).mul
      continuous_const).continuousOn)).add ((continuous_id.mul continuous_const).continuousOn))
  have himg : (fun α : ℝ ↦
      (1 - α) * (quantileRisk P α X - posPart x) + α * (l1Mean P X - negPart x)) ''
      Ioo (0 : ℝ) 1 = g '' Ioo (0 : ℝ) 1 := Set.image_congr fun α hα ↦ by
    dsimp only [g]; rw [quantileRisk_apply, cvarScaled_eq_mul_cvar P (ne_of_lt hα.2)]; ring
  rw [himg, sSup_image_Ioo_eq_of_isGreatest_Icc hcont (isGreatest_bmqRisk_quantile P x X)]

/-- **Corollary 3.4 (Kusuoka representation of mean-upper-semirisk `R_0`)**
(`main.tex:806-809`): `R_0(X) = max_{α ∈ [0, 1]} ((1 - α) CVaR_α(X) + α 𝔼[X])` and
`R_0(X) = sup_{α ∈ (0, 1)} ((1 - α) R_α(X) + α 𝔼[X])`. -/
theorem bmqRisk_zero_kusuoka [IsProbabilityMeasure P] (X : Lp ℝ 1 P) :
    bmqRisk P 0 X = sSup ((fun α : ℝ ↦ cvarScaled P α X + α * l1Mean P X) '' Icc (0 : ℝ) 1) ∧
      bmqRisk P 0 X =
        sSup ((fun α : ℝ ↦ (1 - α) * quantileRisk P α X + α * l1Mean P X) '' Ioo (0 : ℝ) 1) := by
  have hgreat := isGreatest_bmqRisk_quantile P 0 X
  rw [Set.image_congr (g := fun α : ℝ ↦ cvarScaled P α X + α * l1Mean P X)
    (fun _ _ ↦ by simp)] at hgreat
  have hioo := bmqRisk_eq_sSup_quantileRisk P 0 X
  rw [Set.image_congr (g := fun α : ℝ ↦ (1 - α) * quantileRisk P α X + α * l1Mean P X)
    (fun _ _ ↦ by simp)] at hioo
  exact ⟨hgreat.csSup_eq.symm, hioo⟩

end Proposition32

/-! ### Corollary 3.3 and Second Part of Corollary 3.4: Regularity and Coherence at `x = 0` -/

section Corollary33

/-- **Corollary 3.3 (Unique error projection minimizer at `x = 0`)**
(`\label{cor:reg+coherence}`, `main.tex:760-766`): for `x = 0`, `C` minimizes
`c ↦ E_0(X - c)` on `ℝ` if and only if `C = S_0(X) = 𝔼[X]`. -/
theorem isMinOn_bmqError_zero_iff [IsProbabilityMeasure P] (X : Lp ℝ 1 P) (C : ℝ) :
    IsMinOn (fun c : ℝ ↦ bmqError P 0 (X - l1Const P c)) Set.univ C ↔ C = bmqStatistic P 0 X := by
  refine ⟨fun hmin ↦ ?_, ?_⟩
  · have haux : ∀ (Y : Lp ℝ 1 P) (c : ℝ),
        IsMinOn (fun d : ℝ ↦ bmqError P 0 (Y - l1Const P d)) Set.univ c →
          c < l1Mean P Y → False := by
      intro Y c hminY hclt
      let Z := Y - l1Const P (l1Mean P Y)
      let W := Y - l1Const P c
      have hle_err : bmqError P 0 W ≤ bmqError P 0 Z := (isMinOn_univ_iff.mp hminY) (l1Mean P Y)
      have hZ_err : bmqError P 0 Z = l1PosPartMean P Z := by
        rw [bmqError_zero, l1PosPartMean_sub_l1Mean_eq_l1NegPartMean, max_self]
      have hW_ge : l1PosPartMean P W ≤ bmqError P 0 W := by
        rw [bmqError_zero]; exact le_max_right _ _
      have hZW_ae : ∀ᵐ ω ∂P, Z ω < W ω := by
        filter_upwards [coeFn_sub_l1Const P Y (l1Mean P Y), coeFn_sub_l1Const P Y c] with ω h1 h2
        rw [h1, h2]; linarith
      have hpos_le : l1PosPartMean P Z ≤ l1PosPartMean P W := by
        rw [l1PosPartMean_apply, l1PosPartMean_apply]
        refine integral_mono_ae (integrable_posPart_coeFn P Z) (integrable_posPart_coeFn P W) ?_
        filter_upwards [hZW_ae] with ω hω
        rw [posPart_apply, posPart_apply]; exact max_le_max_left 0 hω.le
      have hpos_eq : l1PosPartMean P W = l1PosPartMean P Z := by linarith
      have hdiff_zero : ∫ ω, (posPart (W ω) - posPart (Z ω)) ∂P = 0 := by
        rw [integral_sub (integrable_posPart_coeFn P W) (integrable_posPart_coeFn P Z)]
        linarith [l1PosPartMean_apply P W, l1PosPartMean_apply P Z]
      have hae_pos_eq : ∀ᵐ ω ∂P, posPart (W ω) = posPart (Z ω) := by
        have h0 := (integral_eq_zero_iff_of_nonneg_ae ?_
          ((integrable_posPart_coeFn P W).sub (integrable_posPart_coeFn P Z))).mp hdiff_zero
        · filter_upwards [h0] with ω hω; exact sub_eq_zero.mp hω
        · filter_upwards [hZW_ae] with ω hω
          rw [Pi.zero_apply, Pi.sub_apply, sub_nonneg, posPart_apply, posPart_apply]
          exact max_le_max_left 0 hω.le
      have hae_W_nonpos : ∀ᵐ ω ∂P, posPart (W ω) = 0 := by
        filter_upwards [hZW_ae, hae_pos_eq] with ω hlt heq
        by_cases hW0 : W ω ≤ 0
        · rw [posPart_apply, max_eq_left hW0]
        · push Not at hW0
          rw [posPart_apply, posPart_apply, max_eq_right hW0.le] at heq
          rcases le_total 0 (Z ω) with hZ0 | hZ0
          · rw [max_eq_right hZ0] at heq; linarith
          · rw [max_eq_left hZ0] at heq; linarith
      have hW_pos_zero : l1PosPartMean P W = 0 := by
        rw [l1PosPartMean_apply]; exact (integral_congr_ae hae_W_nonpos).trans (by simp)
      have hZ_pos_zero : l1PosPartMean P Z = 0 := by linarith
      have hZ_neg_zero : l1NegPartMean P Z = 0 := by
        rw [← l1PosPartMean_sub_l1Mean_eq_l1NegPartMean]; exact hZ_pos_zero
      have hZ_zero : Z = 0 := norm_eq_zero.mp
        (by rw [l1Norm_eq_posPart_add_negPart, hZ_pos_zero, hZ_neg_zero, add_zero])
      have hW_const : W = l1Const P (l1Mean P Y - c) := by
        have hYZ : Y = l1Const P (l1Mean P Y) := sub_eq_zero.mp hZ_zero
        have hsum : l1Const P (l1Mean P Y - c) + l1Const P c = l1Const P (l1Mean P Y) := by
          rw [← l1Const_add P (l1Mean P Y - c) c, sub_add_cancel]
        have hsub : l1Const P (l1Mean P Y) - l1Const P c = l1Const P (l1Mean P Y - c) :=
          sub_eq_of_eq_add hsum.symm
        calc W = Y - l1Const P c := rfl
          _ = l1Const P (l1Mean P Y) - l1Const P c := by rw [← hYZ]
          _ = l1Const P (l1Mean P Y - c) := hsub
      have hW_err : bmqError P 0 W = |l1Mean P Y - c| := by
        rw [bmqError_zero_eq_half_norm, hW_const, norm_l1Const, l1Mean_l1Const]; ring
      have habs_pos : 0 < |l1Mean P Y - c| := _root_.abs_pos.mpr (sub_ne_zero.mpr hclt.ne')
      linarith
    rw [bmqStatistic_zero]
    rcases lt_trichotomy C (l1Mean P X) with hlt | rfl | hgt
    · exact False.elim (haux X C hmin hlt)
    · rfl
    · refine False.elim (haux (-X) (-C) ?_ (by rw [l1Mean_neg]; linarith))
      rw [isMinOn_univ_iff] at hmin ⊢
      intro d
      have hneg : ∀ t : ℝ, bmqError P 0 (-X - l1Const P t) = bmqError P 0 (X - l1Const P (-t)) := by
        intro t
        have heq : -X - l1Const P t = -(X - l1Const P (-t)) := by
          rw [l1Const_eq_smul_one P t, l1Const_eq_smul_one P (-t)]; module
        rw [heq, bmqError_zero, bmqError_zero, l1NegPartMean_neg, l1PosPartMean_neg, max_comm]
      rw [hneg (-C), neg_neg, hneg d]; exact hmin (-d)
  · rintro rfl
    rw [bmqStatistic_zero]
    have hbranch : l1NegPartMean P (X - l1Const P (l1Mean P X)) - posPart 0 =
        l1PosPartMean P (X - l1Const P (l1Mean P X)) - negPart 0 := by
      rw [l1PosPartMean_sub_l1Mean_eq_l1NegPartMean P X, posPart_zero, negPart_zero]
    exact (isMinOn_bmqError_of_branch_eq P 0 X (l1Mean P X) hbranch).1

/-- **Corollary 3.3 (Coherence of `R_0`)** (`\label{cor:reg+coherence}`, `main.tex:760-766`):
`R_0(X) = 𝔼[(X - 𝔼[X])₊] + 𝔼[X]` is a coherent risk measure on `Lp ℝ 1 P`. -/
theorem isCoherentRiskMeasure_bmqRisk_zero [IsProbabilityMeasure P] :
    IsCoherentRiskMeasure (l1Const P 1) (bmqRisk P 0) := by
  rw [isCoherentRiskMeasure_iff, isMonetaryRiskMeasure_iff]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · intro X Y hXY
    have hX' := isGreatest_bmqRisk_quantile P 0 X
    rw [Set.image_congr (g := fun α : ℝ ↦ cvarScaled P α X + α * l1Mean P X)
      (fun _ _ ↦ by simp)] at hX'
    have hY' := isGreatest_bmqRisk_quantile P 0 Y
    rw [Set.image_congr (g := fun α : ℝ ↦ cvarScaled P α Y + α * l1Mean P Y)
      (fun _ _ ↦ by simp)] at hY'
    rcases hX'.1 with ⟨α, hα, hval⟩
    rw [← hval]
    have h2 : l1Mean P X ≤ l1Mean P Y := by
      rw [l1Mean_apply, l1Mean_apply]
      exact integral_mono_ae (L1.integrable_coeFn X) (L1.integrable_coeFn Y)
        ((Lp.coeFn_le X Y).mpr hXY)
    exact (add_le_add (cvarScaled_mono P hα hXY)
      (mul_le_mul_of_nonneg_left h2 hα.1)).trans (hY'.2 ⟨α, hα, rfl⟩)
  · intro X c
    rw [← l1Const_eq_smul_one, bmqRisk_zero_eq_half_norm, bmqRisk_zero_eq_half_norm,
      l1Mean_add, l1Mean_l1Const, l1Const_add,
      show (X + l1Const P c) - (l1Const P (l1Mean P X) + l1Const P c) =
        X - l1Const P (l1Mean P X) by abel]
    ring
  · intro c hc X
    rw [bmqRisk_zero_eq_half_norm, bmqRisk_zero_eq_half_norm, l1Mean_smul,
      l1Const_eq_smul_one P (c * l1Mean P X), l1Const_eq_smul_one P (l1Mean P X),
      show c • X - (c * l1Mean P X) • l1Const P 1 = c • (X - l1Mean P X • l1Const P 1) by module,
      norm_smul, Real.norm_of_nonneg hc]
    ring
  · intro X Y
    rw [bmqRisk_zero_eq_half_norm, bmqRisk_zero_eq_half_norm, bmqRisk_zero_eq_half_norm,
      l1Mean_add, l1Const_add,
      show (X + Y) - (l1Const P (l1Mean P X) + l1Const P (l1Mean P Y)) =
        (X - l1Const P (l1Mean P X)) + (Y - l1Const P (l1Mean P Y)) by abel]
    linarith [norm_add_le (X - l1Const P (l1Mean P X)) (Y - l1Const P (l1Mean P Y))]

/-- **Corollary 3.3 (Regularity of the Mean Quadrangle)** (`\label{cor:reg+coherence}`,
`main.tex:760-766`): for `x = 0`, `(R_0, D_0, V_0, E_0)` with statistic `S_0(X) = {𝔼[X]}` is a
regular risk quadrangle. -/
theorem isRegularRiskQuadrangle_bmq_zero [IsProbabilityMeasure P] :
    IsRegularRiskQuadrangle P (bmqRisk P 0) (bmqDeviation P 0) (bmqRegret P 0)
      (bmqError P 0) (fun X ↦ {bmqStatistic P 0 X}) := by
  have hsub := (isSubregularRiskQuadrangle_iff P).mp (isSubregularRiskQuadrangle_bmq P 0)
  have hE_reg : IsRegularError P (bmqError P 0) := by
    rw [isRegularError_iff]
    refine ⟨bmqError_continuous P 0, bmqError_convexOn P 0, bmqError_zero_val P 0, fun X hX ↦ ?_⟩
    rw [bmqError_zero_eq_half_norm]; linarith [norm_pos_iff.mpr hX, abs_nonneg (l1Mean P X)]
  have hV_reg : IsRegularRegret P (bmqRegret P 0) := by
    rw [isRegularRegret_iff]
    refine ⟨hsub.2.2.2.2.2.2.2.2.2.2.1, hsub.2.2.2.2.2.2.2.2.2.2.2.1,
      hsub.2.2.2.2.2.2.2.2.2.2.2.2.1, fun X hX ↦ ?_⟩
    rw [bmqRegret_apply]; linarith [((isRegularError_iff P).mp hE_reg).2.2.2 X hX]
  have hR_reg : IsRegularRisk P (bmqRisk P 0) := by
    rw [isRegularRisk_iff]
    refine ⟨hsub.1, hsub.2.1, hsub.2.2.1, fun X hX ↦ ?_⟩
    rw [bmqRisk_zero_eq_half_norm]
    linarith [norm_pos_iff.mpr (sub_ne_zero.mpr (hX (l1Mean P X)))]
  have hD_reg : IsRegularDeviation P (bmqDeviation P 0) := by
    rw [isRegularDeviation_iff]
    refine ⟨bmqDeviation_continuous P 0, bmqDeviation_convexOn P 0,
      bmqDeviation_l1Const P 0, fun X hX ↦ ?_⟩
    rw [bmqDeviation_zero_eq_half_norm]
    linarith [norm_pos_iff.mpr (sub_ne_zero.mpr (hX (l1Mean P X)))]
  have hquad_raw := isRiskQuadrangle_of_proj_center P (isGLB_bmqError_sub_const P 0)
    fun X ↦ ⟨bmqRisk_apply P 0 X, bmqRegret_apply P 0 X⟩
  have hS_eq : (fun X : Lp ℝ 1 P ↦
      {C : ℝ | IsMinOn (fun c : ℝ ↦ bmqError P 0 (X - l1Const P c)) Set.univ C}) =
      fun X ↦ {bmqStatistic P 0 X} := by
    ext X C; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, isMinOn_bmqError_zero_iff]
  rw [hS_eq] at hquad_raw
  rw [isRegularRiskQuadrangle_iff]
  exact ⟨hR_reg, hD_reg, hV_reg, hE_reg, hquad_raw⟩

/-- **Corollary 3.3 (Coherence of the Mean Quadrangle)** (`\label{cor:reg+coherence}`,
`main.tex:760-766`): for `x = 0`, `(R_0, D_0, V_0, E_0)` with statistic `S_0(X) = {𝔼[X]}` is a
coherent risk quadrangle. -/
theorem isCoherentRiskQuadrangle_bmq_zero [IsProbabilityMeasure P] :
    IsCoherentRiskQuadrangle P (bmqRisk P 0) (bmqDeviation P 0) (bmqRegret P 0)
      (bmqError P 0) (fun X ↦ {bmqStatistic P 0 X}) := by
  rw [isCoherentRiskQuadrangle_iff]
  exact ⟨((isRegularRiskQuadrangle_iff P).mp (isRegularRiskQuadrangle_bmq_zero P)).2.2.2.2,
    isCoherentRiskMeasure_bmqRisk_zero P⟩

/-- **Corollary 3.4 (Regret minimization formula for `R_0`)** (`main.tex:812-820`):
`R_0(X) = inf_{C ∈ ℝ} (C + V_0(X - C))`, with unique minimizer `C = S_0(X) = 𝔼[X]`. -/
theorem bmqRisk_zero_eq_iInf_regret [IsProbabilityMeasure P] (X : Lp ℝ 1 P) :
    bmqRisk P 0 X = sInf ((fun C : ℝ ↦ C + bmqRegret P 0 (X - l1Const P C)) '' Set.univ) ∧
      ∀ C : ℝ, IsMinOn (fun c : ℝ ↦ c + bmqRegret P 0 (X - l1Const P c)) Set.univ C ↔
        C = bmqStatistic P 0 X := by
  rw [Set.image_univ]
  refine ⟨((isGLB_bmqRegret_sub_const P 0 X).csInf_eq ⟨_, 0, rfl⟩).symm, fun C ↦ ?_⟩
  have hid : ∀ c : ℝ, c + bmqRegret P 0 (X - l1Const P c) =
      bmqError P 0 (X - l1Const P c) + l1Mean P X := fun c ↦ by
    rw [bmqRegret_apply, l1Mean_sub, l1Mean_l1Const]; ring
  rw [← isMinOn_bmqError_zero_iff P X C, isMinOn_univ_iff, isMinOn_univ_iff]
  simp_rw [hid]
  exact ⟨fun h d ↦ by linarith [h d], fun h d ↦ by linarith [h d]⟩

end Corollary33

end Papers.arxiv_2603_26901
