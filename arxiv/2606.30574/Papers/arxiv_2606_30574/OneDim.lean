module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sivaraman Balakrishnan, "The Fundamental
   Limits of Valid Transport Map Estimation", arXiv:2606.30574 (v1),
   https://arxiv.org/abs/2606.30574. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_30574.Defs
public import TauCeti.Probability.Quantile

import PaperLib.MeasureTheory.OptimalTransport.OneDimUniqueness
import Papers.arxiv_2606_30574.Structural
import TauCeti.MeasureTheory.OptimalTransport.GraphPlan.Basic
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Rearrangement

/-!
# The One-Dimensional Case: Monotonization and Minimax Equivalence

Formalization of Appendix A (`sec:oned`) of Balakrishnan (arXiv:2606.30574v1):
- The one-dimensional monotone rearrangement `T_ν = F_ν⁻¹ ∘ F_μ` (`monotoneRearrangement`),
  its pushforward property (`map_monotoneRearrangement`), quadratic OT optimality
  (`isQuadraticOTMap_monotoneRearrangement`), and `μ`-a.e. uniqueness under finite second moments
  (`ae_eq_monotoneRearrangement_of_isQuadraticOTMap`, `otLoss_eq_lot_monotoneRearrangement`).
- Lemma 7 (`lem:one-d-monotonization`): one-dimensional monotonization isometry
  (`one_dim_monotonization_isometry`, `one_dim_monotonization_valid`, `one_dim_monotonization`,
  `one_dim_monotonization_otLoss`).
- Equation (20) (`eq:one-d-minimax-equivalence`): minimax equivalence
  `M_OT(𝔑) = M_valid(𝔑) = M_{W_2}(𝔑)` on `ℝ` (`one_dim_minimax_equivalence`,
  `one_dim_minimax_equivalence_rot`).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal NNReal

namespace Papers.arxiv_2606_30574

section MonotoneRearrangement

/-- The one-dimensional monotone rearrangement from `μ` to `ν`:
`T_ν(x) := F_ν⁻¹(F_μ(x)) = ν.quantile (cdf μ x)`. -/
def monotoneRearrangement (μ ν : Measure ℝ) (x : ℝ) : ℝ :=
  ν.quantile (cdf μ x)

/-- Definitional unfolding of `monotoneRearrangement`. -/
theorem monotoneRearrangement_def (μ ν : Measure ℝ) :
    monotoneRearrangement μ ν = fun x ↦ ν.quantile (cdf μ x) := by rfl

/-- Pointwise evaluation of `monotoneRearrangement`. -/
@[simp]
theorem monotoneRearrangement_apply (μ ν : Measure ℝ) (x : ℝ) :
    monotoneRearrangement μ ν x = ν.quantile (cdf μ x) := by rfl

/-- The monotone rearrangement `monotoneRearrangement μ ν` is Borel measurable. -/
@[fun_prop]
theorem measurable_monotoneRearrangement (μ ν : Measure ℝ) :
    Measurable (monotoneRearrangement μ ν) :=
  (Measure.measurable_quantile ν).comp (monotone_cdf μ).measurable

/-- If `μ` is an atomless probability measure and `ν` is a probability measure on `ℝ`, then
`monotoneRearrangement μ ν` pushes `μ` forward onto `ν`. -/
theorem map_monotoneRearrangement (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] [IsProbabilityMeasure ν] :
    μ.map (monotoneRearrangement μ ν) = ν := by
  have hcomp : monotoneRearrangement μ ν = ν.quantile ∘ cdf μ := by
    ext x
    simp [monotoneRearrangement_apply]
  rw [hcomp, ← Measure.map_map (Measure.measurable_quantile ν) (monotone_cdf μ).measurable,
    Measure.cdf_map_eq_volume_restrict μ, ← MeasureTheory.restrict_Ioo_eq_restrict_Icc,
    Measure.map_quantile_volume_Ioo ν]

/-- If `μ` is an atomless probability measure and `ν` is a probability measure on `ℝ`, then
`monotoneRearrangement μ ν` is a valid transport map from `μ` to `ν`. -/
theorem isValidTransportMap_monotoneRearrangement (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] [IsProbabilityMeasure ν] :
    IsValidTransportMap μ ν (monotoneRearrangement μ ν) :=
  isValidTransportMap_iff.mpr
    ⟨measurable_monotoneRearrangement μ ν, map_monotoneRearrangement μ ν⟩

private lemma graphPlan_monotoneRearrangement (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] :
    graphPlan (monotoneRearrangement μ ν) μ = μ.quantileCoupling ν := by
  rw [graphPlan_def]
  have hae : (fun x : ℝ ↦ (x, monotoneRearrangement μ ν x)) =ᵐ[μ]
      fun x : ℝ ↦ (μ.quantile (cdf μ x), ν.quantile (cdf μ x)) := by
    filter_upwards [Measure.quantile_cdf_ae μ] with x hx
    rw [monotoneRearrangement_apply, Prod.ext_iff]
    exact ⟨hx.symm, rfl⟩
  have hmeas_pair : Measurable (fun t : ℝ ↦ (μ.quantile t, ν.quantile t)) :=
    (Measure.measurable_quantile μ).prodMk (Measure.measurable_quantile ν)
  have hcomp : (fun x : ℝ ↦ (μ.quantile (cdf μ x), ν.quantile (cdf μ x))) =
      (fun t : ℝ ↦ (μ.quantile t, ν.quantile t)) ∘ cdf μ := rfl
  rw [Measure.map_congr hae, hcomp,
    ← Measure.map_map hmeas_pair (monotone_cdf μ).measurable,
    Measure.cdf_map_eq_volume_restrict μ, ← MeasureTheory.restrict_Ioo_eq_restrict_Icc,
    ← Measure.quantileCoupling_def]

/-- For an atomless probability measure `μ` and any probability measure `ν` on `ℝ`,
`monotoneRearrangement μ ν` is a quadratic optimal transport map from `μ` to `ν`. -/
theorem isQuadraticOTMap_monotoneRearrangement (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] [IsProbabilityMeasure ν] :
    IsQuadraticOTMap μ ν (monotoneRearrangement μ ν) := by
  have hvalid := isValidTransportMap_monotoneRearrangement μ ν
  refine isQuadraticOTMap_iff.mpr ⟨(isValidTransportMap_iff.mp hvalid).1, ?_⟩
  have hc : AEMeasurable (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ))
      (graphPlan (monotoneRearrangement μ ν) μ) :=
    (measurable_edist.pow_const (2 : ℝ)).aemeasurable
  rw [isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan hvalid.hasLaw hc,
    graphPlan_monotoneRearrangement μ ν]
  exact Measure.isOptimalCoupling_quantileCoupling μ ν one_le_two

/-- Under finite second moments, every quadratic optimal transport map from an atomless
probability measure `μ` to `ν` on `ℝ` agrees `μ`-a.e. with `monotoneRearrangement μ ν`. -/
theorem ae_eq_monotoneRearrangement_of_isQuadraticOTMap {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] [IsProbabilityMeasure ν]
    (hμ : HasFiniteMoment 2 μ) (hν : HasFiniteMoment 2 ν)
    {T : ℝ → ℝ} (hT : IsQuadraticOTMap μ ν T) :
    T =ᵐ[μ] monotoneRearrangement μ ν := by
  obtain ⟨hT_meas, hT_opt⟩ := isQuadraticOTMap_iff.mp hT
  have hc_meas : Measurable (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ)) :=
    measurable_edist.pow_const (2 : ℝ)
  have hopt_gp : IsOptimalCoupling (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ))
      (graphPlan T μ) μ ν :=
    (isKantorovichOptimalTransportMap_iff_isOptimalCoupling_graphPlan
      hT.isValidTransportMap.hasLaw hc_meas.aemeasurable).mp hT_opt
  have hne_top : wassersteinEDist 2 μ ν ≠ ∞ :=
    (hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment measurable_edist hμ).mp hν
  have hfin : transportCost (fun z : ℝ × ℝ ↦ edist z.1 z.2 ^ (2 : ℝ)) μ ν ≠ ∞ := by
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [← h2, ← wassersteinEDist_rpow_eq_transportCost measurable_edist (by norm_num)
      (by norm_num)]
    exact ENNReal.rpow_ne_top_of_nonneg (by norm_num) hne_top
  have hgp_eq : graphPlan T μ = graphPlan (monotoneRearrangement μ ν) μ := by
    rw [graphPlan_monotoneRearrangement μ ν]
    exact Measure.eq_quantileCoupling_of_isOptimalCoupling_edist_rpow one_lt_two hopt_gp hfin
  exact (graphPlan_eq_graphPlan_iff hT_meas.aemeasurable
    (measurable_monotoneRearrangement μ ν).aemeasurable).mp hgp_eq

/-- Under finite second moments on `ℝ` with atomless `μ`, `otLoss μ ν T_hat` equals
`lot μ (monotoneRearrangement μ ν) T_hat`. -/
theorem otLoss_eq_lot_monotoneRearrangement {μ ν : Measure ℝ} [IsProbabilityMeasure μ]
    [NullSingletonClass μ] [IsProbabilityMeasure ν]
    (hμ : HasFiniteMoment 2 μ) (hν : HasFiniteMoment 2 ν) (T_hat : ℝ → ℝ) :
    otLoss μ ν T_hat = lot μ (monotoneRearrangement μ ν) T_hat :=
  otLoss_eq_lot T_hat (isQuadraticOTMap_monotoneRearrangement μ ν)
    fun _ hT ↦ ae_eq_monotoneRearrangement_of_isQuadraticOTMap hμ hν hT

end MonotoneRearrangement

section Monotonization

/-- **Lemma 7 (`lem:one-d-monotonization`, eq. `eq:one-d-ot-isometry`)**: for an atomless
probability measure `μ` and probability measures `ν, ν_hat` on `ℝ`, the `L²(μ)` distance between
the monotone rearrangements to `ν_hat` and `ν` equals `W₂²(ν_hat, ν)`. -/
theorem one_dim_monotonization_isometry (μ ν ν_hat : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ν_hat] :
    lot μ (monotoneRearrangement μ ν) (monotoneRearrangement μ ν_hat) =
      wassersteinEDist 2 ν_hat ν ^ (2 : ℝ) := by
  rw [lot_eq_lintegral_enorm_sub_sq]
  have hmeas : Measurable (fun t : ℝ ↦ ‖ν_hat.quantile t - ν.quantile t‖ₑ ^ (2 : ℝ)) :=
    ((Measure.measurable_quantile ν_hat).sub (Measure.measurable_quantile ν)).eNorm.pow_const 2
  have hfun : (fun x : ℝ ↦ ‖monotoneRearrangement μ ν_hat x - monotoneRearrangement μ ν x‖ₑ ^
      (2 : ℝ)) = fun x : ℝ ↦ (fun t : ℝ ↦ ‖ν_hat.quantile t - ν.quantile t‖ₑ ^ (2 : ℝ))
        (cdf μ x) := by
    ext x
    simp [monotoneRearrangement_apply]
  rw [hfun, ← lintegral_map hmeas (monotone_cdf μ).measurable,
    Measure.cdf_map_eq_volume_restrict μ, ← MeasureTheory.restrict_Ioo_eq_restrict_Icc]
  simpa using (wassersteinEDist_rpow_eq_lintegral_rpow_enorm_quantile_sub
    (p := 2) one_le_two ν_hat ν).symm

/-- **Lemma 7 (`lem:one-d-monotonization`, eq. `eq:one-d-valid-risk`)**: for an atomless
probability measure `μ` and probability measures `ν, ν_hat` on `ℝ`, the valid-map projection
loss of `monotoneRearrangement μ ν_hat` against `ν` equals `W₂²(ν_hat, ν)`. -/
theorem one_dim_monotonization_valid (μ ν ν_hat : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] [IsProbabilityMeasure ν] [IsProbabilityMeasure ν_hat] :
    lvalid μ ν (monotoneRearrangement μ ν_hat) = wassersteinEDist 2 ν_hat ν ^ (2 : ℝ) := by
  refine le_antisymm ?_ ?_
  · have hle := lvalid_le_lintegral (T_hat := monotoneRearrangement μ ν_hat)
      (isValidTransportMap_monotoneRearrangement μ ν)
    rw [← lot_def, one_dim_monotonization_isometry μ ν ν_hat] at hle
    exact hle
  · have hlow := wassersteinEDist_sq_le_lvalid μ ν (measurable_monotoneRearrangement μ ν_hat)
    rwa [map_monotoneRearrangement μ ν_hat] at hlow

/-- **Lemma 7 (`lem:one-d-monotonization`)**: replacing any measurable map `T_hat : ℝ → ℝ`
by the monotone rearrangement `T_tilde := monotoneRearrangement μ (μ.map T_hat)` preserves the
pushforward distribution `ν_hat = μ.map T_hat`, achieves OT-map error `W₂²(ν_hat, ν)` against
`monotoneRearrangement μ ν`, and achieves valid-map projection loss `W₂²(ν_hat, ν)`. -/
theorem one_dim_monotonization (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] [IsProbabilityMeasure ν] {T_hat : ℝ → ℝ}
    (hT_hat : Measurable T_hat) :
    IsValidTransportMap μ (μ.map T_hat) (monotoneRearrangement μ (μ.map T_hat)) ∧
      lot μ (monotoneRearrangement μ ν) (monotoneRearrangement μ (μ.map T_hat)) =
        wassersteinEDist 2 (μ.map T_hat) ν ^ (2 : ℝ) ∧
      lvalid μ ν (monotoneRearrangement μ (μ.map T_hat)) =
        wassersteinEDist 2 (μ.map T_hat) ν ^ (2 : ℝ) := by
  have : IsProbabilityMeasure (μ.map T_hat) :=
    (Measure.isProbabilityMeasure_map_iff hT_hat.aemeasurable).mpr inferInstance
  exact ⟨isValidTransportMap_monotoneRearrangement μ (μ.map T_hat),
    one_dim_monotonization_isometry μ ν (μ.map T_hat),
    one_dim_monotonization_valid μ ν (μ.map T_hat)⟩

/-- Under finite second moments on `ℝ` with atomless `μ`, the monotonized estimator
`monotoneRearrangement μ (μ.map T_hat)` also achieves `otLoss` equal to `W₂²(μ.map T_hat, ν)`. -/
theorem one_dim_monotonization_otLoss (μ ν : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] [IsProbabilityMeasure ν]
    (hμ : HasFiniteMoment 2 μ) (hν : HasFiniteMoment 2 ν)
    {T_hat : ℝ → ℝ} (hT_hat : Measurable T_hat) :
    otLoss μ ν (monotoneRearrangement μ (μ.map T_hat)) =
      wassersteinEDist 2 (μ.map T_hat) ν ^ (2 : ℝ) := by
  have : IsProbabilityMeasure (μ.map T_hat) :=
    (Measure.isProbabilityMeasure_map_iff hT_hat.aemeasurable).mpr inferInstance
  rw [otLoss_eq_lot_monotoneRearrangement hμ hν]
  exact one_dim_monotonization_isometry μ ν (μ.map T_hat)

end Monotonization

section MinimaxEquivalence

private lemma le_cdf_quantile_one {ν : Measure ℝ} (hne : {x : ℝ | 1 ≤ cdf ν x}.Nonempty) :
    1 ≤ cdf ν (ν.quantile 1) := by
  have key : ∀ r : Ioi (ν.quantile 1), 1 ≤ cdf ν r := by
    rintro ⟨r, hr⟩
    rw [Measure.quantile_def] at hr
    obtain ⟨y, hy, hyr⟩ := exists_lt_of_csInf_lt hne hr
    exact hy.trans (monotone_cdf ν hyr.le)
  have h := le_ciInf key
  rwa [StieltjesFunction.iInf_Ioi_eq] at h

private lemma measurable_quantile_one :
    Measurable fun P : ProbabilityMeasure ℝ ↦ (P : Measure ℝ).quantile 1 := by
  apply measurable_of_Iic
  intro a
  have hcdf : ∀ x : ℝ, Measurable fun P : ProbabilityMeasure ℝ ↦ cdf (P : Measure ℝ) x :=
    fun x ↦ by
      simp only [cdf_eq_real, Measure.real]
      exact ((Measure.measurable_coe measurableSet_Iic).comp
        measurable_subtype_coe).ennreal_toReal
  have hset : (fun P : ProbabilityMeasure ℝ ↦ (P : Measure ℝ).quantile 1) ⁻¹' Iic a =
      {P : ProbabilityMeasure ℝ | 1 ≤ cdf (P : Measure ℝ) a} ∪
        ({P : ProbabilityMeasure ℝ | ∀ r : ℚ, cdf (P : Measure ℝ) r < 1} ∩
          {P : ProbabilityMeasure ℝ | (0 : ℝ) ≤ a}) := by
    ext P
    simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_ofPred_eq]
    set ν : Measure ℝ := (P : Measure ℝ)
    by_cases hne : {x : ℝ | 1 ≤ cdf ν x}.Nonempty
    · have hnot : ¬ ∀ r : ℚ, cdf ν r < 1 := by
        obtain ⟨x, hx⟩ := hne
        obtain ⟨r, hr⟩ := exists_rat_gt x
        push Not
        exact ⟨r, hx.trans (monotone_cdf ν hr.le)⟩
      simp only [hnot, false_and, or_false]
      refine ⟨fun h ↦ (le_cdf_quantile_one hne).trans (monotone_cdf ν h), fun h ↦ ?_⟩
      rw [Measure.quantile_def]
      exact csInf_le (Measure.bddBelow_setOf_le_cdf ν zero_lt_one) h
    · have hall : ∀ r : ℚ, cdf ν r < 1 := by
        intro r
        by_contra h
        exact hne ⟨r, not_lt.mp h⟩
      have hnot_a : ¬ (1 ≤ cdf ν a) := fun h ↦ hne ⟨a, h⟩
      have hq0 : ν.quantile 1 = 0 := by
        rw [Measure.quantile_def, not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty]
      simp only [hq0, hnot_a, hall, forall_const, true_and, false_or]
  rw [hset]
  refine (measurableSet_le measurable_const (hcdf a)).union (MeasurableSet.inter ?_ ?_)
  · have hinter : {P : ProbabilityMeasure ℝ | ∀ r : ℚ, cdf (P : Measure ℝ) r < 1} =
        ⋂ r : ℚ, {P : ProbabilityMeasure ℝ | cdf (P : Measure ℝ) r < 1} := by
      ext P; simp
    rw [hinter]
    exact MeasurableSet.iInter fun r ↦ measurableSet_lt (hcdf r) measurable_const
  · by_cases ha : (0 : ℝ) ≤ a <;> simp [ha]

private lemma measurable_quantile_prod :
    Measurable fun q : ProbabilityMeasure ℝ × ℝ ↦ (q.1 : Measure ℝ).quantile q.2 := by
  let ψ : ProbabilityMeasure ℝ × ℝ → Ioo (0 : ℝ) 1 := fun q ↦
    ⟨if q.2 ∈ Ioo (0 : ℝ) 1 then q.2 else 1 / 2, by
      split_ifs with h
      · exact h
      · norm_num⟩
  have hψ : Measurable ψ :=
    (Measurable.ite (measurableSet_Ioo.preimage measurable_snd)
      measurable_snd measurable_const).subtype_mk
  let φ : ProbabilityMeasure ℝ × ℝ → ProbabilityMeasure ℝ × Ioo (0 : ℝ) 1 :=
    fun q ↦ (q.1, ψ q)
  have hφ : Measurable φ := measurable_fst.prodMk hψ
  have h_Ioo :
      Measurable fun q : ProbabilityMeasure ℝ × ℝ ↦ ((φ q).1 : Measure ℝ).quantile (φ q).2 :=
    Measure.measurable_quantile_probabilityMeasure.comp hφ
  have hfun : (fun q : ProbabilityMeasure ℝ × ℝ ↦ (q.1 : Measure ℝ).quantile q.2) =
      fun q ↦ if q.2 ∈ Ioo (0 : ℝ) 1 then ((φ q).1 : Measure ℝ).quantile (φ q).2 else
        if q.2 = 1 then (q.1 : Measure ℝ).quantile 1 else 0 := by
    ext q
    by_cases hIoo : q.2 ∈ Ioo (0 : ℝ) 1
    · simp [φ, ψ, hIoo]
    · by_cases h1 : q.2 = 1
      · simp [h1]
      · simp only [hIoo, ↓reduceIte, h1]
        rcases le_or_gt q.2 0 with h0 | h0
        · exact Measure.quantile_of_nonpos _ h0
        · have hgt : 1 < q.2 := by
            by_contra hle
            exact hIoo ⟨h0, lt_of_le_of_ne (not_lt.mp hle) h1⟩
          exact Measure.quantile_of_one_lt _ hgt
  rw [hfun]
  refine Measurable.ite (measurableSet_Ioo.preimage measurable_snd) h_Ioo ?_
  refine Measurable.ite ((measurableSet_singleton (1 : ℝ)).preimage measurable_snd)
    (measurable_quantile_one.comp measurable_fst) measurable_const

/-- **Equation (20) (`eq:one-d-minimax-equivalence`)**: in one dimension, for any atomless
source probability measure `μ` and any class `𝔑` of target probability measures on `ℝ`,
`M_OT(𝔑) = M_valid(𝔑) = M_{W_2}(𝔑)`. -/
theorem one_dim_minimax_equivalence (n : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (𝔑 : Set (Measure ℝ)) (h𝔑 : ∀ ν ∈ 𝔑, IsProbabilityMeasure ν) :
    otminimaxrisk n μ 𝔑 = validminimaxrisk n μ 𝔑 ∧
      validminimaxrisk n μ 𝔑 = wtwominimaxrisk n 𝔑 := by
  have h1 : wtwominimaxrisk n 𝔑 ≤ validminimaxrisk n μ 𝔑 :=
    wtwominimaxrisk_le_validminimaxrisk n μ 𝔑
  have h2 : validminimaxrisk n μ 𝔑 ≤ otminimaxrisk n μ 𝔑 :=
    validminimaxrisk_le_otminimaxrisk n μ 𝔑
  have h3 : otminimaxrisk n μ 𝔑 ≤ wtwominimaxrisk n 𝔑 := by
    have hstab := otminimaxrisk_le_mul_wtwominimaxrisk n μ 𝔑 1 fun ν_hat hν_hat ↦ ?_
    · simpa using hstab
    · refine ⟨fun y x ↦ monotoneRearrangement μ (ν_hat y : Measure ℝ) x, ?_, fun ν hν y ↦ ?_⟩
      · have hcomp :
            Function.uncurry (fun y x ↦ monotoneRearrangement μ (ν_hat y : Measure ℝ) x) =
              (fun q : ProbabilityMeasure ℝ × ℝ ↦ (q.1 : Measure ℝ).quantile q.2) ∘
                (fun p : (Fin n → ℝ) × ℝ ↦ (ν_hat p.1, cdf μ p.2)) := by
          ext ⟨y, x⟩
          simp [monotoneRearrangement_apply]
        rw [hcomp]
        exact measurable_quantile_prod.comp
          ((hν_hat.comp measurable_fst).prodMk ((monotone_cdf μ).measurable.comp measurable_snd))
      · have : IsProbabilityMeasure ν := h𝔑 ν hν
        have hlot : otLoss μ ν (monotoneRearrangement μ (ν_hat y : Measure ℝ)) ≤
            lot μ (monotoneRearrangement μ ν)
              (monotoneRearrangement μ (ν_hat y : Measure ℝ)) := by
          rw [otLoss_def]
          exact iInf₂_le _ (isQuadraticOTMap_monotoneRearrangement μ ν)
        rw [one_dim_monotonization_isometry μ ν (ν_hat y : Measure ℝ)] at hlot
        simpa only [ENNReal.ofReal_one, one_mul] using hlot
  exact ⟨le_antisymm (h3.trans h1) h2, le_antisymm (h2.trans h3) h1⟩

/-- Identification of `otRisk` with `rot` against `monotoneRearrangement μ ν` under finite
second moments on `ℝ` with atomless `μ`. -/
theorem otRisk_eq_rot_monotoneRearrangement {n : ℕ} {μ ν : Measure ℝ}
    [IsProbabilityMeasure μ] [NullSingletonClass μ] [IsProbabilityMeasure ν]
    (hμ : HasFiniteMoment 2 μ) (hν : HasFiniteMoment 2 ν) (T_hat : (Fin n → ℝ) → ℝ → ℝ) :
    otRisk n μ ν T_hat = rot n μ ν (monotoneRearrangement μ ν) T_hat := by
  simp only [otRisk_def, rot_def, otLoss_eq_lot_monotoneRearrangement hμ hν]

/-- **Equation (20) (`eq:one-d-minimax-equivalence`, explicit `rot` form)**: under finite second
moments on `ℝ` with atomless `μ`, the minimax OT risk measured directly against
`T_ν = monotoneRearrangement μ ν` equals `otminimaxrisk`, `validminimaxrisk`, and
`wtwominimaxrisk`. -/
theorem one_dim_minimax_equivalence_rot (n : ℕ) (μ : Measure ℝ) [IsProbabilityMeasure μ]
    [NullSingletonClass μ] (hμ : HasFiniteMoment 2 μ) (𝔑 : Set (Measure ℝ))
    (h𝔑 : ∀ ν ∈ 𝔑, IsProbabilityMeasure ν ∧ HasFiniteMoment 2 ν) :
    (⨅ (T_hat : (Fin n → ℝ) → ℝ → ℝ) (_ : Measurable (Function.uncurry T_hat)),
      ⨆ (ν : Measure ℝ) (_ : ν ∈ 𝔑), rot n μ ν (monotoneRearrangement μ ν) T_hat) =
        otminimaxrisk n μ 𝔑 ∧
      otminimaxrisk n μ 𝔑 = validminimaxrisk n μ 𝔑 ∧
        validminimaxrisk n μ 𝔑 = wtwominimaxrisk n 𝔑 := by
  have hrot :
      (⨅ (T_hat : (Fin n → ℝ) → ℝ → ℝ) (_ : Measurable (Function.uncurry T_hat)),
        ⨆ (ν : Measure ℝ) (_ : ν ∈ 𝔑), rot n μ ν (monotoneRearrangement μ ν) T_hat) =
        otminimaxrisk n μ 𝔑 := by
    rw [otminimaxrisk_def]
    refine iInf_congr fun T_hat ↦ iInf_congr fun _ ↦ iSup_congr fun ν ↦ iSup_congr fun hν ↦ ?_
    have : IsProbabilityMeasure ν := (h𝔑 ν hν).1
    exact (otRisk_eq_rot_monotoneRearrangement hμ (h𝔑 ν hν).2 T_hat).symm
  obtain ⟨h12, h23⟩ := one_dim_minimax_equivalence n μ 𝔑 fun ν hν ↦ (h𝔑 ν hν).1
  exact ⟨hrot, h12, h23⟩

end MinimaxEquivalence

end Papers.arxiv_2606_30574

end
