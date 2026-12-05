module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taiki Miyagawa, Akinori F. Ebihara,
   "Accurate Evaluation of Quickest Changepoint Detectors via Non-parametric Survival Analysis",
   arXiv:2605.18798 (v1), https://arxiv.org/abs/2605.18798. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_18798.Equivalences
public import PaperLib.Statistics.Survival.KaplanMeier.StuteBias

/-!
# Finite-Sample Bias Bounds for KM-ARL and KM-ADD

This module formalizes Section 4 (`Finite-sample bias`) and Appendix B.1–B.2 of Miyagawa and
Ebihara, *Accurate Evaluation of Quickest Changepoint Detectors via Non-parametric Survival
Analysis* (`arXiv:2605.18798v1`), proved under standard Lean axioms.

## Main declarations

- `indepFun_arlCensoringTime_of_indepFun_prod`, `indepFun_arlCensoringTime_of_mutualIndep`:
  online-QCD independent censoring justification showing that independence of counterfactual
  pre-change detection time $\tau$ from changepoint $\nu$ and horizon $T$ implies
  $\tau \perp C^{\mathrm{ARL}} = \min\{\nu, T\}$.
- `continuousAt_cdf_or_of_continuous_cdf_map_min`: continuity of the minimum CDF $H$ implies that
  $F$ and $G$ share no common discontinuities (showing Theorem 4.1/4.2 hypothesis (i) follows from
  hypothesis (iii)).
- `kmArlFiniteSampleBias_eq_ibp_sub`, `kmArl_stute_integral_bias_bounds`,
  `kmArl_stute_le_integral_bias_bounds`: Appendix B.1 integration-by-parts decomposition
  $I_1 - a I_2$ and Lemma B.2 (Stute 1994 Corollary 1.1).
- `kmArlFiniteSampleBias_bounds`, `kmArlFiniteSampleBias_le_bounds`,
  `kmArlFiniteSampleBias_bounds_online`, `kmArlFiniteSampleBias_eq_zero_of_cdf_eq_zero`: Theorem 4.1
  / B.1 finite-sample bias bounds for KM-ARL (i.i.d., weak-indicator, online counterfactual
  coupling, and uncensored unbiasedness).
- `kmAddFiniteSampleBias_bounds`, `kmAddFiniteSampleBias_le_bounds`,
  `kmAddFilteredEstimator_eq_kmAddEstimator`, `kmAddFiniteSampleBias_eq_zero_of_cdf_eq_zero`:
  Theorem 4.2 / B.3 finite-sample bias bounds for KM-ADD and uncensored unbiasedness.

## Source correspondence

- `_main.tex` (Section 4, lines 526–585; Appendix B.1–B.2, lines
  1270–1460), `arXiv:2605.18798v1`.
-/

public section

namespace Papers.arxiv_2605_18798

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

/-! ### Online QCD Independence Justification and Discontinuity Disjointness -/

section OnlineIndependence

/-- If a random variable `X` is independent of the pair `(ν, T)`, then `X` is independent of the
ARL censoring time `arlCensoringTime (ν ω) (T ω)`. -/
theorem indepFun_arlCensoringTime_of_indepFun_prod {Ω α : Type*} [MeasurableSpace Ω]
    [MeasurableSpace α] {P : Measure Ω} {X : Ω → α} {ν : Ω → WithTop ℝ} {T : Ω → ℝ}
    (hindep : X ⟂ᵢ[P] fun ω ↦ (ν ω, T ω)) :
    X ⟂ᵢ[P] fun ω ↦ arlCensoringTime (ν ω) (T ω) :=
  hindep.comp measurable_id measurable_arlCensoringTime

/-- Mutual independence of `(X, T, ν)` under a probability measure `P` (expressed via `X ⟂ᵢ[P] T`
and `(X, T) ⟂ᵢ[P] ν`) implies `X ⟂ᵢ[P] (ν, T)`. -/
theorem indepFun_prod_of_mutualIndep {Ω α : Type*} [MeasurableSpace Ω] [MeasurableSpace α]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → α} {T : Ω → ℝ} {ν : Ω → WithTop ℝ}
    (hX : Measurable X) (hT : Measurable T) (hν : Measurable ν)
    (hXT : X ⟂ᵢ[P] T) (hXTν : (fun ω ↦ (X ω, T ω)) ⟂ᵢ[P] ν) :
    X ⟂ᵢ[P] fun ω ↦ (ν ω, T ω) := by
  have hνT : ν ⟂ᵢ[P] T := (hXTν.comp measurable_snd measurable_id).symm
  let p1 : Set (Set Ω) := {s | ∃ A : Set α, MeasurableSet A ∧ X ⁻¹' A = s}
  let p2 : Set (Set Ω) :=
    {s | ∃ (B : Set (WithTop ℝ)) (C : Set ℝ),
      MeasurableSet B ∧ MeasurableSet C ∧ (fun ω ↦ (ν ω, T ω)) ⁻¹' (B ×ˢ C) = s}
  have hp1m : ∀ s ∈ p1, MeasurableSet s := by
    rintro s ⟨A, hA, rfl⟩; exact hX hA
  have hp2m : ∀ s ∈ p2, MeasurableSet s := by
    rintro s ⟨B, C, hB, hC, rfl⟩; exact (hν.prodMk hT) (hB.prod hC)
  have hp1 : IsPiSystem p1 := by
    rintro s₁ ⟨A₁, hA₁, rfl⟩ s₂ ⟨A₂, hA₂, rfl⟩ _
    exact ⟨A₁ ∩ A₂, hA₁.inter hA₂, rfl⟩
  have hp2 : IsPiSystem p2 := by
    rintro s₁ ⟨B₁, C₁, hB₁, hC₁, rfl⟩ s₂ ⟨B₂, C₂, hB₂, hC₂, rfl⟩ _
    exact ⟨B₁ ∩ B₂, C₁ ∩ C₂, hB₁.inter hB₂, hC₁.inter hC₂, by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]; tauto⟩
  have hm1 : MeasurableSpace.comap X inferInstance = MeasurableSpace.generateFrom p1 := by
    apply le_antisymm
    · rintro s ⟨A, hA, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom ⟨A, hA, rfl⟩
    · exact MeasurableSpace.generateFrom_le fun s ⟨A, hA, hs⟩ ↦ hs ▸ ⟨A, hA, rfl⟩
  have hm2 : MeasurableSpace.comap (fun ω ↦ (ν ω, T ω)) inferInstance =
      MeasurableSpace.generateFrom p2 := by
    rw [← generateFrom_prod, MeasurableSpace.comap_generateFrom]
    congr 1; ext s
    simp only [p2, Set.mem_image, Set.mem_image2, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨R, ⟨B, hB, C, hC, rfl⟩, rfl⟩; exact ⟨B, C, hB, hC, rfl⟩
    · rintro ⟨B, C, hB, hC, rfl⟩; exact ⟨B ×ˢ C, ⟨B, hB, C, hC, rfl⟩, rfl⟩
  have hind : IndepSets p1 p2 P := by
    rw [ProbabilityTheory.IndepSets_iff]
    rintro s₁ s₂ ⟨A, hA, rfl⟩ ⟨B, C, hB, hC, rfl⟩
    have hinter : X ⁻¹' A ∩ (fun ω ↦ (ν ω, T ω)) ⁻¹' (B ×ˢ C) =
        (fun ω ↦ (X ω, T ω)) ⁻¹' (A ×ˢ C) ∩ ν ⁻¹' B := by
      ext ω; simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_prod]; tauto
    have hinter2 : (fun ω ↦ (X ω, T ω)) ⁻¹' (A ×ˢ C) = X ⁻¹' A ∩ T ⁻¹' C := by
      ext ω; rfl
    have hinter3 : (fun ω ↦ (ν ω, T ω)) ⁻¹' (B ×ˢ C) = ν ⁻¹' B ∩ T ⁻¹' C := by
      ext ω; rfl
    rw [hinter, (indepFun_iff_measure_inter_preimage_eq_mul.mp hXTν) (A ×ˢ C) B (hA.prod hC) hB,
      hinter2, (indepFun_iff_measure_inter_preimage_eq_mul.mp hXT) A C hA hC, hinter3,
      (indepFun_iff_measure_inter_preimage_eq_mul.mp hνT) B C hB hC]
    ring
  exact IndepSets.indep hX.comap_le (hν.prodMk hT).comap_le hp1 hp2 hm1 hm2 hind

/-- **Online QCD independent censoring (`_main.tex:544-546, 1279-1281`)**: mutual independence of
`(τ_pre, T, ν)` implies `τ_pre ⟂ᵢ[P] arlCensoringTime ν T`. -/
theorem indepFun_arlCensoringTime_of_mutualIndep {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {τ_pre T : Ω → ℝ} {ν : Ω → WithTop ℝ} (hτ : Measurable τ_pre)
    (hT : Measurable T) (hν : Measurable ν) (hτT : τ_pre ⟂ᵢ[P] T)
    (hτTν : (fun ω ↦ (τ_pre ω, T ω)) ⟂ᵢ[P] ν) :
    τ_pre ⟂ᵢ[P] fun ω ↦ arlCensoringTime (ν ω) (T ω) :=
  indepFun_arlCensoringTime_of_indepFun_prod
    (indepFun_prod_of_mutualIndep hτ hT hν hτT hτTν)

/-- Continuity of the minimum CDF `cdf ((μF.prod μG).map min)` (Theorem 4.1/4.2 hypothesis (iii))
automatically implies hypothesis (i): `cdf μF` and `cdf μG` have no common discontinuities. -/
theorem continuousAt_cdf_or_of_continuous_cdf_map_min (μF μG : Measure ℝ)
    [IsProbabilityMeasure μF] [IsProbabilityMeasure μG]
    (hH : Continuous (ProbabilityTheory.cdf ((μF.prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2))) :
    ∀ x, ContinuousAt (ProbabilityTheory.cdf μF) x ∨
      ContinuousAt (ProbabilityTheory.cdf μG) x :=
  (ProbabilityTheory.continuousAt_cdf_or_iff_measure_singleton_eq_zero μF μG).mpr
    (ProbabilityTheory.measure_singleton_eq_zero_or_of_continuous_cdf_map_min μF μG hH)

end OnlineIndependence

/-! ### Appendix B.1 Integration by Parts and Lemma B.2 (`Stute 1994 Cor. 1.1`) -/

section AppendixB1

/-- `kmArlEstimator` coincides identically with `ProbabilityTheory.kaplanMeierRmst` under the
strict uncensored-detection indicator `decide (τ_s i < C_s i)`. -/
theorem kmArlEstimator_eq_kaplanMeierRmst {ι : Type*} [Fintype ι] (τ_s C_s : ι → ℝ) (a : ℝ) :
    kmArlEstimator τ_s C_s a =
      ProbabilityTheory.kaplanMeierRmst
        (fun i ↦ min (τ_s i) (C_s i)) (fun i ↦ decide (τ_s i < C_s i)) a := by
  rw [kmArlEstimator_def, ProbabilityTheory.kaplanMeierRmst_def]
  congr 1; ext t; exact kmArlSampleSurvival_def τ_s C_s t

/-- `kmArlEstimatorLe` coincides identically with `ProbabilityTheory.kaplanMeierRmst` under the
weak uncensored-detection indicator `decide (τ_s i ≤ C_s i)`. -/
theorem kmArlEstimatorLe_eq_kaplanMeierRmst {ι : Type*} [Fintype ι] (τ_s C_s : ι → ℝ) (a : ℝ) :
    kmArlEstimatorLe τ_s C_s a =
      ProbabilityTheory.kaplanMeierRmst
        (fun i ↦ min (τ_s i) (C_s i)) (fun i ↦ decide (τ_s i ≤ C_s i)) a := by
  rw [kmArlEstimatorLe_def, ProbabilityTheory.kaplanMeierRmst_def]
  congr 1; ext t; exact kmArlSampleSurvivalLe_def τ_s C_s t

/-- `kmAddEstimator` coincides identically with `ProbabilityTheory.kaplanMeierRmst` under the
strict uncensored-detection indicator `decide (Δτ_s i < C_s i)`. -/
theorem kmAddEstimator_eq_kaplanMeierRmst {ι : Type*} [Fintype ι] (Δτ_s C_s : ι → ℝ) (b : ℝ) :
    kmAddEstimator Δτ_s C_s b =
      ProbabilityTheory.kaplanMeierRmst
        (fun i ↦ min (Δτ_s i) (C_s i)) (fun i ↦ decide (Δτ_s i < C_s i)) b := by
  rw [kmAddEstimator_def, ProbabilityTheory.kaplanMeierRmst_def]
  congr 1; ext t; exact kmAddSampleSurvival_def Δτ_s C_s t

/-- `kmAddEstimatorLe` coincides identically with `ProbabilityTheory.kaplanMeierRmst` under the
weak uncensored-detection indicator `decide (Δτ_s i ≤ C_s i)`. -/
theorem kmAddEstimatorLe_eq_kaplanMeierRmst {ι : Type*} [Fintype ι] (Δτ_s C_s : ι → ℝ) (b : ℝ) :
    kmAddEstimatorLe Δτ_s C_s b =
      ProbabilityTheory.kaplanMeierRmst
        (fun i ↦ min (Δτ_s i) (C_s i)) (fun i ↦ decide (Δτ_s i ≤ C_s i)) b := by
  rw [kmAddEstimatorLe_def, ProbabilityTheory.kaplanMeierRmst_def]
  congr 1; ext t; exact kmAddSampleSurvivalLe_def Δτ_s C_s t

/-- Population integration-by-parts identity (`_main.tex:1331-1336`):
$\int_{[0, a]} t\,\mathrm{d}F^{\mathrm{ARL}}(t) = a F^{\mathrm{ARL}}(a) - a +
\mu_T^{\mathrm{(KM)}}(a)$ for `0 ≤ a`. -/
theorem setIntegral_id_Icc_preChange_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {τ : Ω → ℝ} {ν : Ω → WithTop ℝ} (hP : P {ω | ν ω = ⊤} ≠ 0)
    (hτ : AEMeasurable τ (preChangeCond P ν)) {a : ℝ} (ha : 0 ≤ a) :
    ∫ t in Set.Icc 0 a, t ∂((preChangeCond P ν).map τ) =
      a * ProbabilityTheory.cdf ((preChangeCond P ν).map τ) a - a + kmArlTarget P τ ν a := by
  have hprob : IsProbabilityMeasure (preChangeCond P ν) := by
    rw [preChangeCond_def]; exact cond_isProbabilityMeasure hP
  have hmap : IsProbabilityMeasure ((preChangeCond P ν).map τ) :=
    (Measure.isProbabilityMeasure_map_iff hτ).mpr hprob
  rw [kmArlTarget_def]
  exact ProbabilityTheory.setIntegral_id_Icc_eq_add_rmst ha

/-- Sample integration-by-parts identity (`_main.tex:1340`):
$\hat{\mu}_T^{\mathrm{(KM)}}(a) = \int_{[0, a]} t\,\mathrm{d}\hat{F}^{\mathrm{ARL}}(t) + a -
a \hat{F}^{\mathrm{ARL}}(a)$ for `0 ≤ a`. -/
theorem kmArlEstimator_eq_setIntegral_id_Icc_sub {ι : Type*} [Fintype ι] (τ_s C_s : ι → ℝ)
    {a : ℝ} (ha : 0 ≤ a) :
    kmArlEstimator τ_s C_s a =
      (∫ t in Set.Icc 0 a, t ∂(ProbabilityTheory.kaplanMeierCdf (fun i ↦ min (τ_s i) (C_s i))
          (fun i ↦ decide (τ_s i < C_s i))).measure) + a -
        a * ProbabilityTheory.kaplanMeierCdf (fun i ↦ min (τ_s i) (C_s i))
          (fun i ↦ decide (τ_s i < C_s i)) a := by
  rw [kmArlEstimator_eq_kaplanMeierRmst,
    ProbabilityTheory.kaplanMeierRmst_eq_setIntegral_id_Icc_add _ _ ha,
    ProbabilityTheory.kaplanMeierCdf_apply]
  ring

/-- **Appendix B.1 IBP Decomposition (`_main.tex:1344-1357`, Eq. `eq:tmp1`)**:
$\mathcal{B}_{\mathrm{FS}}(\hat{\mu}_T^{\mathrm{(KM)}}(a)) = I_1 - a I_2$ for `0 ≤ a`, where
$I_1 = \mathbb{E}[\int_{[0, a]} t\,\mathrm{d}\hat{F}^{\mathrm{ARL}}(t)] -
\int_{[0, a]} t\,\mathrm{d}F^{\mathrm{ARL}}(t)$ and
$I_2 = \mathbb{E}[\hat{F}^{\mathrm{ARL}}(a)] - F^{\mathrm{ARL}}(a)$. -/
theorem kmArlFiniteSampleBias_eq_ibp_sub {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {τ : Ω → ℝ} {ν : Ω → WithTop ℝ}
    (hP : P {ω | ν ω = ⊤} ≠ 0) (hτ : AEMeasurable τ (preChangeCond P ν))
    {τ_s C_s : ι → Ω → ℝ} (hτ_s : ∀ i, Measurable (τ_s i)) (hC_s : ∀ i, Measurable (C_s i))
    {a : ℝ} (ha : 0 ≤ a) :
    kmArlFiniteSampleBias P τ_s C_s τ ν a =
      ((∫ ω, ∫ t in Set.Icc 0 a, t ∂(ProbabilityTheory.kaplanMeierCdf
          (fun i ↦ min (τ_s i ω) (C_s i ω)) (fun i ↦ decide (τ_s i ω < C_s i ω))).measure ∂P) -
        ∫ t in Set.Icc 0 a, t ∂((preChangeCond P ν).map τ)) -
      a * ((∫ ω, ProbabilityTheory.kaplanMeierCdf (fun i ↦ min (τ_s i ω) (C_s i ω))
          (fun i ↦ decide (τ_s i ω < C_s i ω)) a ∂P) -
        ProbabilityTheory.cdf ((preChangeCond P ν).map τ) a) := by
  let Z : Ω → ι → ℝ := fun ω i ↦ min (τ_s i ω) (C_s i ω)
  let δ : Ω → ι → Bool := fun ω i ↦ decide (τ_s i ω < C_s i ω)
  have hZm : ∀ i, Measurable (fun ω ↦ Z ω i) := fun i ↦ (hτ_s i).min (hC_s i)
  have hδm : ∀ i, Measurable (fun ω ↦ δ ω i) := fun i ↦
    measurable_decide_lt.comp ((hτ_s i).prodMk (hC_s i))
  let f₁ : Ω → ℝ := fun ω ↦
    ∫ t in Set.Icc 0 a, t ∂(ProbabilityTheory.kaplanMeierCdf (Z ω) (δ ω)).measure
  let f₂ : Ω → ℝ := fun ω ↦ ProbabilityTheory.kaplanMeierCdf (Z ω) (δ ω) a
  have hf₁_eq : f₁ = fun ω ↦ ∫ t, (Set.Icc 0 a).indicator id t
      ∂(ProbabilityTheory.kaplanMeierCdf (Z ω) (δ ω)).measure := by
    ext ω; dsimp only [f₁]; rw [integral_indicator measurableSet_Icc]; rfl
  have hf₁_meas : Measurable f₁ := by
    rw [hf₁_eq]
    exact ProbabilityTheory.measurable_integral_kaplanMeierCdf hZm hδm
      (measurable_id.indicator measurableSet_Icc)
  have hf₂_meas : Measurable f₂ := ProbabilityTheory.measurable_kaplanMeierCdf_apply hZm hδm a
  have hf₁_bound : ∀ ω, ‖f₁ ω‖ ≤ a := fun ω ↦ by
    dsimp only [f₁]
    have hnn : 0 ≤ ∫ t in Set.Icc 0 a, t ∂(ProbabilityTheory.kaplanMeierCdf (Z ω) (δ ω)).measure :=
      setIntegral_nonneg measurableSet_Icc fun _ ht ↦ ht.1
    rw [Real.norm_of_nonneg hnn]
    calc ∫ t in Set.Icc 0 a, t ∂(ProbabilityTheory.kaplanMeierCdf (Z ω) (δ ω)).measure
        ≤ ∫ _ in Set.Icc 0 a, a ∂(ProbabilityTheory.kaplanMeierCdf (Z ω) (δ ω)).measure :=
          setIntegral_mono_on
            (ProbabilityTheory.integrable_kaplanMeierCdf _ _ _).integrableOn
            (ProbabilityTheory.integrable_kaplanMeierCdf _ _ _).integrableOn
            measurableSet_Icc fun _ ht ↦ ht.2
      _ = ((ProbabilityTheory.kaplanMeierCdf (Z ω) (δ ω)).measure).real (Set.Icc 0 a) * a := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ 1 * a := by
          refine mul_le_mul_of_nonneg_right ?_ ha
          have _ : IsFiniteMeasure (ProbabilityTheory.kaplanMeierCdf (Z ω) (δ ω)).measure :=
            (integrable_const_iff.mp (ProbabilityTheory.integrable_kaplanMeierCdf
              (Z ω) (δ ω) (fun _ ↦ (1 : ℝ)))).resolve_left one_ne_zero
          calc ((ProbabilityTheory.kaplanMeierCdf (Z ω) (δ ω)).measure).real (Set.Icc 0 a)
              ≤ ((ProbabilityTheory.kaplanMeierCdf (Z ω) (δ ω)).measure).real (Set.Iic a) :=
                measureReal_mono fun _ ht ↦ ht.2
            _ = ProbabilityTheory.kaplanMeierCdf (Z ω) (δ ω) a := by
                rw [← ProbabilityTheory.setIntegral_one_Iic_kaplanMeierCdf (Z ω) (δ ω) a,
                  setIntegral_const, smul_eq_mul, mul_one]
            _ ≤ 1 := ProbabilityTheory.kaplanMeierCdf_le_one (Z ω) (δ ω) a
      _ = a := one_mul a
  have hf₂_bound : ∀ ω, ‖f₂ ω‖ ≤ 1 := fun ω ↦ by
    dsimp only [f₂]
    rw [Real.norm_of_nonneg (ProbabilityTheory.kaplanMeierCdf_nonneg (Z ω) (δ ω) a)]
    exact ProbabilityTheory.kaplanMeierCdf_le_one (Z ω) (δ ω) a
  have hf₁_int : Integrable f₁ P :=
    Integrable.of_bound hf₁_meas.aestronglyMeasurable a (Filter.Eventually.of_forall hf₁_bound)
  have hf₂_int : Integrable f₂ P :=
    Integrable.of_bound hf₂_meas.aestronglyMeasurable 1 (Filter.Eventually.of_forall hf₂_bound)
  have hpop := setIntegral_id_Icc_preChange_eq hP hτ ha
  have hest : ∀ ω, kmArlEstimator (fun i ↦ τ_s i ω) (fun i ↦ C_s i ω) a =
      f₁ ω + a - a * f₂ ω := fun ω ↦ kmArlEstimator_eq_setIntegral_id_Icc_sub _ _ ha
  have hE_eq : ∫ ω, f₁ ω + a - a * f₂ ω ∂P =
      (∫ ω, f₁ ω ∂P) + a - a * ∫ ω, f₂ ω ∂P := by
    rw [integral_sub (f := fun ω ↦ f₁ ω + a) (g := fun ω ↦ a * f₂ ω)
        (hf₁_int.add (integrable_const a)) (hf₂_int.const_mul a),
      integral_add (f := f₁) (g := fun _ ↦ a) hf₁_int (integrable_const a),
      integral_const_mul, integral_const, probReal_univ, smul_eq_mul, one_mul]
  rw [kmArlFiniteSampleBias_def]
  simp_rw [hest]
  rw [hE_eq]
  change (∫ ω, f₁ ω ∂P) + a - a * (∫ ω, f₂ ω ∂P) - kmArlTarget P τ ν a = _
  linarith [hpop]
where
  measurable_decide_lt : Measurable (Function.uncurry fun x y : ℝ ↦ decide (x < y)) := by
    rw [show (Function.uncurry fun x y : ℝ ↦ decide (x < y)) =
        fun p : ℝ × ℝ ↦ if p.1 < p.2 then true else false by
      ext p; dsimp [Function.uncurry]; by_cases h : p.1 < p.2 <;> simp [h]]
    exact Measurable.ite (measurableSet_lt measurable_fst measurable_snd)
      measurable_const measurable_const

/-- **Lemma B.2 (`\label{lem:Cor.1.1 in Stute1994}`, `_main.tex:1361-1369`)**: Stute's (1994)
Corollary 1.1 finite-sample bias inequalities for Kaplan–Meier Stieltjes integrals specialized to
the pre-change detection distribution $\mu_F = P(\tau \in \cdot \mid \nu = \infty)$ and censoring
distribution $\mu_G$. -/
theorem kmArl_stute_integral_bias_bounds {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {τ : Ω → ℝ} {ν : Ω → WithTop ℝ}
    (hP : P {ω | ν ω = ⊤} ≠ 0) (hτ : AEMeasurable τ (preChangeCond P ν))
    {μG : Measure ℝ} [IsProbabilityMeasure μG] {τ_s C_s : ι → Ω → ℝ}
    (hindep : iIndepFun (fun i ω ↦ (τ_s i ω, C_s i ω)) P)
    (hτ_law : ∀ i, HasLaw (τ_s i) ((preChangeCond P ν).map τ) P)
    (hC_law : ∀ i, HasLaw (C_s i) μG P) (hτC : ∀ i, τ_s i ⟂ᵢ[P] C_s i)
    (hH : Continuous (ProbabilityTheory.cdf
      ((((preChangeCond P ν).map τ).prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2)))
    {φ : ℝ → ℝ} (hφm : Measurable φ) (hφ0 : ∀ t, 0 ≤ φ t)
    (hφ_int : Integrable φ ((preChangeCond P ν).map τ)) :
    -∫ t, φ t * ProbabilityTheory.cdf μG t *
        ProbabilityTheory.cdf
          ((((preChangeCond P ν).map τ).prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2) t ^
          (Fintype.card ι - 1) ∂((preChangeCond P ν).map τ) ≤
      (∫ ω, (∫ u, φ u ∂(ProbabilityTheory.kaplanMeierCdf (fun i ↦ min (τ_s i ω) (C_s i ω))
        (fun i ↦ decide (τ_s i ω < C_s i ω))).measure) ∂P) -
        ∫ t, φ t ∂((preChangeCond P ν).map τ) ∧
    (∫ ω, (∫ u, φ u ∂(ProbabilityTheory.kaplanMeierCdf (fun i ↦ min (τ_s i ω) (C_s i ω))
        (fun i ↦ decide (τ_s i ω < C_s i ω))).measure) ∂P) -
        ∫ t, φ t ∂((preChangeCond P ν).map τ) ≤ 0 := by
  have _ : IsProbabilityMeasure (preChangeCond P ν) := by
    rw [preChangeCond_def]; exact cond_isProbabilityMeasure hP
  have _ : IsProbabilityMeasure ((preChangeCond P ν).map τ) :=
    (Measure.isProbabilityMeasure_map_iff hτ).mpr inferInstance
  exact ProbabilityTheory.stute_kaplanMeier_bias_bounds
    hindep hτ_law hC_law hτC hH hφm hφ0 hφ_int

/-- Weak-indicator (`τ_s i ≤ C_s i`) counterpart of Lemma B.2
treating ties as uncensored detections. -/
theorem kmArl_stute_le_integral_bias_bounds {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {τ : Ω → ℝ} {ν : Ω → WithTop ℝ}
    (hP : P {ω | ν ω = ⊤} ≠ 0) (hτ : AEMeasurable τ (preChangeCond P ν))
    {μG : Measure ℝ} [IsProbabilityMeasure μG] {τ_s C_s : ι → Ω → ℝ}
    (hindep : iIndepFun (fun i ω ↦ (τ_s i ω, C_s i ω)) P)
    (hτ_law : ∀ i, HasLaw (τ_s i) ((preChangeCond P ν).map τ) P)
    (hC_law : ∀ i, HasLaw (C_s i) μG P) (hτC : ∀ i, τ_s i ⟂ᵢ[P] C_s i)
    (hH : Continuous (ProbabilityTheory.cdf
      ((((preChangeCond P ν).map τ).prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2)))
    {φ : ℝ → ℝ} (hφm : Measurable φ) (hφ0 : ∀ t, 0 ≤ φ t)
    (hφ_int : Integrable φ ((preChangeCond P ν).map τ)) :
    -∫ t, φ t * ProbabilityTheory.cdf μG t *
        ProbabilityTheory.cdf
          ((((preChangeCond P ν).map τ).prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2) t ^
          (Fintype.card ι - 1) ∂((preChangeCond P ν).map τ) ≤
      (∫ ω, (∫ u, φ u ∂(ProbabilityTheory.kaplanMeierCdf (fun i ↦ min (τ_s i ω) (C_s i ω))
        (fun i ↦ decide (τ_s i ω ≤ C_s i ω))).measure) ∂P) -
        ∫ t, φ t ∂((preChangeCond P ν).map τ) ∧
    (∫ ω, (∫ u, φ u ∂(ProbabilityTheory.kaplanMeierCdf (fun i ↦ min (τ_s i ω) (C_s i ω))
        (fun i ↦ decide (τ_s i ω ≤ C_s i ω))).measure) ∂P) -
        ∫ t, φ t ∂((preChangeCond P ν).map τ) ≤ 0 := by
  have _ : IsProbabilityMeasure (preChangeCond P ν) := by
    rw [preChangeCond_def]; exact cond_isProbabilityMeasure hP
  have _ : IsProbabilityMeasure ((preChangeCond P ν).map τ) :=
    (Measure.isProbabilityMeasure_map_iff hτ).mpr inferInstance
  exact ProbabilityTheory.stute_kaplanMeier_le_bias_bounds
    hindep hτ_law hC_law hτC hH hφm hφ0 hφ_int

end AppendixB1

/-! ### Theorem 4.1 / B.1: Finite-Sample Bias Bounds for KM-ARL -/

section Theorem41

private lemma map_measure_Iio_zero_eq_zero {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {f : Ω → ℝ} (hf : AEMeasurable f Q) (hnn : ∀ᵐ ω ∂Q, 0 ≤ f ω) :
    (Q.map f) (Set.Iio 0) = 0 := by
  rw [Measure.map_apply_of_aemeasurable hf measurableSet_Iio]
  have hsub : f ⁻¹' Set.Iio 0 ⊆ {ω | ¬ 0 ≤ f ω} := fun _ h ↦ not_le_of_gt h
  exact measure_mono_null hsub (ae_iff.mp hnn)

/-- **Theorem 4.1 / B.1 (`\label{thm:Finite-sample bias bounds for KM-ARL}`,
`_main.tex:529-540, 1309-1320`)**: finite-sample bias bounds for `kmArlEstimator` under i.i.d.
pre-change detection times $\tau_i \sim P(\tau \mid \nu = \infty)$ on $[0, \infty)$, independent
censoring $\tau_i \perp C_i$ with law $\mu_G$, and continuous observed-minimum CDF
$H^{\mathrm{ARL}}$ (which automatically entails absence of common discontinuities of
$F^{\mathrm{ARL}}$ and $G^{\mathrm{ARL}}$ via `continuousAt_cdf_or_of_continuous_cdf_map_min`). -/
theorem kmArlFiniteSampleBias_bounds {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {τ : Ω → ℝ} {ν : Ω → WithTop ℝ}
    (hP : P {ω | ν ω = ⊤} ≠ 0) (hτ : AEMeasurable τ (preChangeCond P ν))
    (hτ_nn : ∀ᵐ ω ∂preChangeCond P ν, 0 ≤ τ ω)
    {μG : Measure ℝ} [IsProbabilityMeasure μG] {τ_s C_s : ι → Ω → ℝ}
    (hindep : iIndepFun (fun i ω ↦ (τ_s i ω, C_s i ω)) P)
    (hτ_law : ∀ i, HasLaw (τ_s i) ((preChangeCond P ν).map τ) P)
    (hC_law : ∀ i, HasLaw (C_s i) μG P) (hτC : ∀ i, τ_s i ⟂ᵢ[P] C_s i)
    (hH : Continuous (ProbabilityTheory.cdf
      ((((preChangeCond P ν).map τ).prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2)))
    {a : ℝ} (ha : 0 ≤ a) :
    -∫ t in Set.Icc 0 a, t * ProbabilityTheory.cdf μG t *
        ProbabilityTheory.cdf
          ((((preChangeCond P ν).map τ).prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2) t ^
          (Fintype.card ι - 1) ∂((preChangeCond P ν).map τ) ≤
      kmArlFiniteSampleBias P τ_s C_s τ ν a ∧
    kmArlFiniteSampleBias P τ_s C_s τ ν a ≤
      ∫ t in Set.Icc 0 a, a * ProbabilityTheory.cdf μG t *
        ProbabilityTheory.cdf
          ((((preChangeCond P ν).map τ).prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2) t ^
          (Fintype.card ι - 1) ∂((preChangeCond P ν).map τ) := by
  have _ : IsProbabilityMeasure (preChangeCond P ν) := by
    rw [preChangeCond_def]; exact cond_isProbabilityMeasure hP
  have _ : IsProbabilityMeasure ((preChangeCond P ν).map τ) :=
    (Measure.isProbabilityMeasure_map_iff hτ).mpr inferInstance
  have h0 : ((preChangeCond P ν).map τ) (Set.Iio 0) = 0 := map_measure_Iio_zero_eq_zero hτ hτ_nn
  rw [kmArlFiniteSampleBias_def, kmArlTarget_def]
  simp_rw [kmArlEstimator_eq_kaplanMeierRmst]
  exact ProbabilityTheory.kaplanMeierRmst_bias_bounds_of_measure_Iio_eq_zero
    h0 hindep hτ_law hC_law hτC hH ha

/-- Weak-indicator (`τ_s i ≤ C_s i`) counterpart of Theorem 4.1 / B.1 for `kmArlEstimatorLe`. -/
theorem kmArlFiniteSampleBias_le_bounds {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {τ : Ω → ℝ} {ν : Ω → WithTop ℝ}
    (hP : P {ω | ν ω = ⊤} ≠ 0) (hτ : AEMeasurable τ (preChangeCond P ν))
    (hτ_nn : ∀ᵐ ω ∂preChangeCond P ν, 0 ≤ τ ω)
    {μG : Measure ℝ} [IsProbabilityMeasure μG] {τ_s C_s : ι → Ω → ℝ}
    (hindep : iIndepFun (fun i ω ↦ (τ_s i ω, C_s i ω)) P)
    (hτ_law : ∀ i, HasLaw (τ_s i) ((preChangeCond P ν).map τ) P)
    (hC_law : ∀ i, HasLaw (C_s i) μG P) (hτC : ∀ i, τ_s i ⟂ᵢ[P] C_s i)
    (hH : Continuous (ProbabilityTheory.cdf
      ((((preChangeCond P ν).map τ).prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2)))
    {a : ℝ} (ha : 0 ≤ a) :
    -∫ t in Set.Icc 0 a, t * ProbabilityTheory.cdf μG t *
        ProbabilityTheory.cdf
          ((((preChangeCond P ν).map τ).prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2) t ^
          (Fintype.card ι - 1) ∂((preChangeCond P ν).map τ) ≤
      (∫ ω, kmArlEstimatorLe (fun i ↦ τ_s i ω) (fun i ↦ C_s i ω) a ∂P) - kmArlTarget P τ ν a ∧
    (∫ ω, kmArlEstimatorLe (fun i ↦ τ_s i ω) (fun i ↦ C_s i ω) a ∂P) - kmArlTarget P τ ν a ≤
      ∫ t in Set.Icc 0 a, a * ProbabilityTheory.cdf μG t *
        ProbabilityTheory.cdf
          ((((preChangeCond P ν).map τ).prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2) t ^
          (Fintype.card ι - 1) ∂((preChangeCond P ν).map τ) := by
  have _ : IsProbabilityMeasure (preChangeCond P ν) := by
    rw [preChangeCond_def]; exact cond_isProbabilityMeasure hP
  have _ : IsProbabilityMeasure ((preChangeCond P ν).map τ) :=
    (Measure.isProbabilityMeasure_map_iff hτ).mpr inferInstance
  have h0 : ((preChangeCond P ν).map τ) (Set.Iio 0) = 0 := map_measure_Iio_zero_eq_zero hτ hτ_nn
  rw [kmArlTarget_def]
  simp_rw [kmArlEstimatorLe_eq_kaplanMeierRmst]
  exact ProbabilityTheory.kaplanMeierRmst_le_bias_bounds_of_measure_Iio_eq_zero
    h0 hindep hτ_law hC_law hτC hH ha

/-- **Online QCD counterfactual coupling version of Theorem 4.1 (`_main.tex:544-546, 1279-1281`)**:
for an online changepoint detector whose observed alarms `τ_obs_s i` agree with counterfactual
pre-change detection times `τ_pre_s i` whenever `τ_pre_s i < C_s i = min {ν_s i, T_s i}`, and
whose i.i.d. triples `(τ_pre_s i, ν_s i, T_s i)` are mutually independent at each sample `i`,
`kmArlFiniteSampleBias P τ_obs_s (fun i ω ↦ arlCensoringTime (ν_s i ω) (T_s i ω)) τ ν a`
satisfies the exact Theorem 4.1 bounds. -/
theorem kmArlFiniteSampleBias_bounds_online {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {τ : Ω → ℝ} {ν : Ω → WithTop ℝ}
    (hP : P {ω | ν ω = ⊤} ≠ 0) (hτ : AEMeasurable τ (preChangeCond P ν))
    (hτ_nn : ∀ᵐ ω ∂preChangeCond P ν, 0 ≤ τ ω)
    {μG : Measure ℝ} [IsProbabilityMeasure μG]
    {τ_obs_s τ_pre_s T_s : ι → Ω → ℝ} {ν_s : ι → Ω → WithTop ℝ}
    (hτ_pre_m : ∀ i, Measurable (τ_pre_s i)) (hT_m : ∀ i, Measurable (T_s i))
    (hν_m : ∀ i, Measurable (ν_s i))
    (hindep_triples : iIndepFun (fun i ω ↦ (τ_pre_s i ω, (ν_s i ω, T_s i ω))) P)
    (hτ_law : ∀ i, HasLaw (τ_pre_s i) ((preChangeCond P ν).map τ) P)
    (hC_law : ∀ i, HasLaw (fun ω ↦ arlCensoringTime (ν_s i ω) (T_s i ω)) μG P)
    (hτT : ∀ i, τ_pre_s i ⟂ᵢ[P] T_s i)
    (hτTν : ∀ i, (fun ω ↦ (τ_pre_s i ω, T_s i ω)) ⟂ᵢ[P] ν_s i)
    (hobs : ∀ i ω,
      (τ_obs_s i ω < arlCensoringTime (ν_s i ω) (T_s i ω) ↔
        τ_pre_s i ω < arlCensoringTime (ν_s i ω) (T_s i ω)) ∧
      (τ_obs_s i ω < arlCensoringTime (ν_s i ω) (T_s i ω) → τ_obs_s i ω = τ_pre_s i ω))
    (hH : Continuous (ProbabilityTheory.cdf
      ((((preChangeCond P ν).map τ).prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2)))
    {a : ℝ} (ha : 0 ≤ a) :
    -∫ t in Set.Icc 0 a, t * ProbabilityTheory.cdf μG t *
        ProbabilityTheory.cdf
          ((((preChangeCond P ν).map τ).prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2) t ^
          (Fintype.card ι - 1) ∂((preChangeCond P ν).map τ) ≤
      kmArlFiniteSampleBias P τ_obs_s (fun i ω ↦ arlCensoringTime (ν_s i ω) (T_s i ω)) τ ν a ∧
    kmArlFiniteSampleBias P τ_obs_s (fun i ω ↦ arlCensoringTime (ν_s i ω) (T_s i ω)) τ ν a ≤
      ∫ t in Set.Icc 0 a, a * ProbabilityTheory.cdf μG t *
        ProbabilityTheory.cdf
          ((((preChangeCond P ν).map τ).prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2) t ^
          (Fintype.card ι - 1) ∂((preChangeCond P ν).map τ) := by
  let C_s : ι → Ω → ℝ := fun i ω ↦ arlCensoringTime (ν_s i ω) (T_s i ω)
  have hindep_pairs : iIndepFun (fun i ω ↦ (τ_pre_s i ω, C_s i ω)) P :=
    hindep_triples.comp
      (fun _ (q : ℝ × WithTop ℝ × ℝ) ↦ (q.1, arlCensoringTime q.2.1 q.2.2))
      (fun _ ↦ measurable_fst.prodMk (measurable_arlCensoringTime.comp measurable_snd))
  have hτC : ∀ i, τ_pre_s i ⟂ᵢ[P] C_s i := fun i ↦
    indepFun_arlCensoringTime_of_mutualIndep (hτ_pre_m i) (hT_m i) (hν_m i) (hτT i) (hτTν i)
  have hest : ∀ ω,
      kmArlEstimator (fun i ↦ τ_obs_s i ω) (fun i ↦ C_s i ω) a =
        kmArlEstimator (fun i ↦ τ_pre_s i ω) (fun i ↦ C_s i ω) a := fun ω ↦
    kmArlEstimator_congr_censored (fun i ↦ hobs i ω) a
  have hbias_eq : kmArlFiniteSampleBias P τ_obs_s C_s τ ν a =
      kmArlFiniteSampleBias P τ_pre_s C_s τ ν a := by
    rw [kmArlFiniteSampleBias_def, kmArlFiniteSampleBias_def]
    simp_rw [hest]
  rw [hbias_eq]
  exact kmArlFiniteSampleBias_bounds hP hτ hτ_nn hindep_pairs hτ_law hC_law hτC hH ha

/-- **Uncensored KM-ARL unbiasedness (`_main.tex:557`)**: if no censoring occurs in `(-∞, a]`
(`cdf μG a = 0`), then the KM-ARL finite-sample bias vanishes identically. -/
theorem kmArlFiniteSampleBias_eq_zero_of_cdf_eq_zero {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {τ : Ω → ℝ} {ν : Ω → WithTop ℝ}
    (hP : P {ω | ν ω = ⊤} ≠ 0) (hτ : AEMeasurable τ (preChangeCond P ν))
    {μG : Measure ℝ} [IsProbabilityMeasure μG] {τ_s C_s : ι → Ω → ℝ}
    (hindep : iIndepFun (fun i ω ↦ (τ_s i ω, C_s i ω)) P)
    (hτ_law : ∀ i, HasLaw (τ_s i) ((preChangeCond P ν).map τ) P)
    (hC_law : ∀ i, HasLaw (C_s i) μG P) (hτC : ∀ i, τ_s i ⟂ᵢ[P] C_s i)
    (hH : Continuous (ProbabilityTheory.cdf
      ((((preChangeCond P ν).map τ).prod μG).map fun p : ℝ × ℝ ↦ min p.1 p.2)))
    {a : ℝ} (hG0 : ProbabilityTheory.cdf μG a = 0) :
    kmArlFiniteSampleBias P τ_s C_s τ ν a = 0 := by
  have _ : IsProbabilityMeasure (preChangeCond P ν) := by
    rw [preChangeCond_def]; exact cond_isProbabilityMeasure hP
  have _ : IsProbabilityMeasure ((preChangeCond P ν).map τ) :=
    (Measure.isProbabilityMeasure_map_iff hτ).mpr inferInstance
  rw [kmArlFiniteSampleBias_def, kmArlTarget_def]
  simp_rw [kmArlEstimator_eq_kaplanMeierRmst]
  exact sub_eq_zero.mpr
    (ProbabilityTheory.kaplanMeierRmst_unbiased_of_cdf_eq_zero
      hindep hτ_law hC_law hτC hH hG0)

end Theorem41

/-! ### Theorem 4.2 / B.3: Finite-Sample Bias Bounds for KM-ADD -/

section Theorem42

private lemma postChangeDelay_map_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {τ : Ω → ℝ} {ν : Ω → WithTop ℝ}
    (hτm : Measurable τ) (hνm : Measurable ν)
    (hP : P {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω} ≠ 0) :
    IsProbabilityMeasure ((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) := by
  have hprob : IsProbabilityMeasure (postChangeDelayCond P τ ν) := by
    rw [postChangeDelayCond_def]; exact cond_isProbabilityMeasure hP
  exact (Measure.isProbabilityMeasure_map_iff (measurable_detectionDelay hτm hνm).aemeasurable).mpr
    hprob

private lemma postChangeDelay_map_Iio_zero {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {τ : Ω → ℝ} {ν : Ω → WithTop ℝ} (hτm : Measurable τ) (hνm : Measurable ν) :
    ((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) (Set.Iio 0) = 0 := by
  have hΔ_meas : Measurable (detectionDelay τ ν) := measurable_detectionDelay hτm hνm
  have hΔ_nn : ∀ᵐ ω ∂postChangeDelayCond P τ ν, 0 ≤ detectionDelay τ ν ω := by
    rw [postChangeDelayCond_def]
    exact ae_cond_of_forall_mem
      ((measurableSet_lt hνm measurable_const).inter
        (measurableSet_le measurable_const hΔ_meas))
      fun _ h ↦ h.2
  exact map_measure_Iio_zero_eq_zero hΔ_meas.aemeasurable hΔ_nn

/-- **Theorem 4.2 / B.3 (`\label{thm:Finite-sample bias bounds for KM-ADD}`,
`_main.tex:563-575, 1438-1450`)**: finite-sample bias bounds for `kmAddEstimator` on valid
post-change samples `(Δτ_s, C_s)` under independent censoring `Δτ_s i ⟂ᵢ[P] C_s i` and continuous
observed-minimum CDF $H^{\mathrm{ADD}}$. -/
theorem kmAddFiniteSampleBias_bounds {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {τ : Ω → ℝ} {ν : Ω → WithTop ℝ}
    (hτm : Measurable τ) (hνm : Measurable ν)
    (hP : P {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω} ≠ 0)
    {μG : Measure ℝ} [IsProbabilityMeasure μG] {Δτ_s C_s : ι → Ω → ℝ}
    (hindep : iIndepFun (fun i ω ↦ (Δτ_s i ω, C_s i ω)) P)
    (hΔ_law : ∀ i, HasLaw (Δτ_s i)
      ((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) P)
    (hC_law : ∀ i, HasLaw (C_s i) μG P) (hΔC : ∀ i, Δτ_s i ⟂ᵢ[P] C_s i)
    (hH : Continuous (ProbabilityTheory.cdf
      ((((postChangeDelayCond P τ ν).map (detectionDelay τ ν)).prod μG).map
        fun p : ℝ × ℝ ↦ min p.1 p.2)))
    {b : ℝ} (hb : 0 ≤ b) :
    -∫ t in Set.Icc 0 b, t * ProbabilityTheory.cdf μG t *
        ProbabilityTheory.cdf
          ((((postChangeDelayCond P τ ν).map (detectionDelay τ ν)).prod μG).map
            fun p : ℝ × ℝ ↦ min p.1 p.2) t ^ (Fintype.card ι - 1)
          ∂((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) ≤
      kmAddFiniteSampleBias P Δτ_s C_s τ ν b ∧
    kmAddFiniteSampleBias P Δτ_s C_s τ ν b ≤
      ∫ t in Set.Icc 0 b, b * ProbabilityTheory.cdf μG t *
        ProbabilityTheory.cdf
          ((((postChangeDelayCond P τ ν).map (detectionDelay τ ν)).prod μG).map
            fun p : ℝ × ℝ ↦ min p.1 p.2) t ^ (Fintype.card ι - 1)
          ∂((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) := by
  have _ : IsProbabilityMeasure ((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) :=
    postChangeDelay_map_isProbabilityMeasure hτm hνm hP
  have h0 : ((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) (Set.Iio 0) = 0 :=
    postChangeDelay_map_Iio_zero hτm hνm
  rw [kmAddFiniteSampleBias_def, kmAddTarget_def]
  simp_rw [kmAddEstimator_eq_kaplanMeierRmst]
  exact ProbabilityTheory.kaplanMeierRmst_bias_bounds_of_measure_Iio_eq_zero
    h0 hindep hΔ_law hC_law hΔC hH hb

/-- Weak-indicator (`Δτ_s i ≤ C_s i`) counterpart of Theorem 4.2 / B.3 for `kmAddEstimatorLe`. -/
theorem kmAddFiniteSampleBias_le_bounds {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    {P : Measure Ω} [IsProbabilityMeasure P] {τ : Ω → ℝ} {ν : Ω → WithTop ℝ}
    (hτm : Measurable τ) (hνm : Measurable ν)
    (hP : P {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω} ≠ 0)
    {μG : Measure ℝ} [IsProbabilityMeasure μG] {Δτ_s C_s : ι → Ω → ℝ}
    (hindep : iIndepFun (fun i ω ↦ (Δτ_s i ω, C_s i ω)) P)
    (hΔ_law : ∀ i, HasLaw (Δτ_s i)
      ((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) P)
    (hC_law : ∀ i, HasLaw (C_s i) μG P) (hΔC : ∀ i, Δτ_s i ⟂ᵢ[P] C_s i)
    (hH : Continuous (ProbabilityTheory.cdf
      ((((postChangeDelayCond P τ ν).map (detectionDelay τ ν)).prod μG).map
        fun p : ℝ × ℝ ↦ min p.1 p.2)))
    {b : ℝ} (hb : 0 ≤ b) :
    -∫ t in Set.Icc 0 b, t * ProbabilityTheory.cdf μG t *
        ProbabilityTheory.cdf
          ((((postChangeDelayCond P τ ν).map (detectionDelay τ ν)).prod μG).map
            fun p : ℝ × ℝ ↦ min p.1 p.2) t ^ (Fintype.card ι - 1)
          ∂((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) ≤
      (∫ ω, kmAddEstimatorLe (fun i ↦ Δτ_s i ω) (fun i ↦ C_s i ω) b ∂P) -
        kmAddTarget P τ ν b ∧
    (∫ ω, kmAddEstimatorLe (fun i ↦ Δτ_s i ω) (fun i ↦ C_s i ω) b ∂P) - kmAddTarget P τ ν b ≤
      ∫ t in Set.Icc 0 b, b * ProbabilityTheory.cdf μG t *
        ProbabilityTheory.cdf
          ((((postChangeDelayCond P τ ν).map (detectionDelay τ ν)).prod μG).map
            fun p : ℝ × ℝ ↦ min p.1 p.2) t ^ (Fintype.card ι - 1)
          ∂((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) := by
  have _ : IsProbabilityMeasure ((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) :=
    postChangeDelay_map_isProbabilityMeasure hτm hνm hP
  have h0 : ((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) (Set.Iio 0) = 0 :=
    postChangeDelay_map_Iio_zero hτm hνm
  rw [kmAddTarget_def]
  simp_rw [kmAddEstimatorLe_eq_kaplanMeierRmst]
  exact ProbabilityTheory.kaplanMeierRmst_le_bias_bounds_of_measure_Iio_eq_zero
    h0 hindep hΔ_law hC_law hΔC hH hb

/-- When every sequence in `ι` has finite changepoint and nonnegative detection delay,
`kmAddFilteredEstimator` agrees with `kmAddEstimator` on `(detectionDelay τ ν, delayHorizon T ν)`.
-/
theorem kmAddFilteredEstimator_eq_kmAddEstimator {ι : Type*} [Fintype ι] {τ T : ι → ℝ}
    {ν : ι → WithTop ℝ} (hvalid : ∀ i, ν i < ⊤ ∧ 0 ≤ detectionDelay τ ν i) (b : ℝ) :
    kmAddFilteredEstimator τ T ν b =
      kmAddEstimator (detectionDelay τ ν) (delayHorizon T ν) b := by
  let e : {i : ι // ν i < ⊤ ∧ 0 ≤ detectionDelay τ ν i} ≃ ι := Equiv.subtypeUnivEquiv hvalid
  rw [kmAddFilteredEstimator_def, kmAddEstimator_def, kmAddEstimator_def]
  congr 1; ext t
  rw [kmAddSampleSurvival_def, kmAddSampleSurvival_def]
  exact ProbabilityTheory.kaplanMeier_comp_equiv e
    (fun i ↦ min (detectionDelay τ ν i) (delayHorizon T ν i))
    (fun i ↦ decide (detectionDelay τ ν i < delayHorizon T ν i)) t

/-- **Uncensored KM-ADD unbiasedness**: if no post-change censoring occurs in `(-∞, b]`
(`cdf μG b = 0`), then `kmAddFiniteSampleBias` vanishes identically. -/
theorem kmAddFiniteSampleBias_eq_zero_of_cdf_eq_zero {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    [Nonempty ι] {P : Measure Ω} [IsProbabilityMeasure P] {τ : Ω → ℝ} {ν : Ω → WithTop ℝ}
    (hτm : Measurable τ) (hνm : Measurable ν)
    (hP : P {ω | ν ω < ⊤ ∧ 0 ≤ detectionDelay τ ν ω} ≠ 0)
    {μG : Measure ℝ} [IsProbabilityMeasure μG] {Δτ_s C_s : ι → Ω → ℝ}
    (hindep : iIndepFun (fun i ω ↦ (Δτ_s i ω, C_s i ω)) P)
    (hΔ_law : ∀ i, HasLaw (Δτ_s i)
      ((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) P)
    (hC_law : ∀ i, HasLaw (C_s i) μG P) (hΔC : ∀ i, Δτ_s i ⟂ᵢ[P] C_s i)
    (hH : Continuous (ProbabilityTheory.cdf
      ((((postChangeDelayCond P τ ν).map (detectionDelay τ ν)).prod μG).map
        fun p : ℝ × ℝ ↦ min p.1 p.2)))
    {b : ℝ} (hG0 : ProbabilityTheory.cdf μG b = 0) :
    kmAddFiniteSampleBias P Δτ_s C_s τ ν b = 0 := by
  have _ : IsProbabilityMeasure ((postChangeDelayCond P τ ν).map (detectionDelay τ ν)) :=
    postChangeDelay_map_isProbabilityMeasure hτm hνm hP
  rw [kmAddFiniteSampleBias_def, kmAddTarget_def]
  simp_rw [kmAddEstimator_eq_kaplanMeierRmst]
  exact sub_eq_zero.mpr
    (ProbabilityTheory.kaplanMeierRmst_unbiased_of_cdf_eq_zero
      hindep hΔ_law hC_law hΔC hH hG0)

end Theorem42

end Papers.arxiv_2605_18798
