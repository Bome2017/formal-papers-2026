module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yitzchak Shmalo, "Finite-state
   counterexamples to Ross's second queueing conjecture", arXiv:2609.25084 (v1),
   https://arxiv.org/abs/2609.25084. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2609_25084.WorkloadBalance

/-!
# Dominating Homogeneous Queue Benchmarks

This module evaluates the Pollaczek–Khinchine mean workload (`\eqref{eq:pk}`), the parallel
shot-noise mean (`\eqref{eq:shotmean}`), and the mean excess workload (`\eqref{eq:meanD}`) for the
dominating homogeneous M/G/1 queue with arrival rate `ρ = ε M`.

## Main declarations

- `integral_fullWorkload_eq_pk`: Pollaczek–Khinchine mean `\eqref{eq:pk}`,
  `𝔼[V̂] = ρ b₂ / (2 (1 - ρ b₁))`.
- `integral_fullParallelWorkload_eq`: shot-noise parallel-service mean `\eqref{eq:shotmean}`,
  `𝔼[Ŝ] = ρ b₂ / 2`.
- `integral_fullWorkloadExcess_eq`: excess workload mean `\eqref{eq:meanD}`,
  `𝔼[D(Â)] = ρ² b₁ b₂ / (2 (1 - ρ b₁))`.

## Source correspondence

- `main.tex`, Section 2.3 (`\label{sec:expansion}`,
  `\eqref{eq:pk}`, `\eqref{eq:shotmean}`, `\eqref{eq:meanD}`):
  `integral_fullWorkload_eq_pk`, `integral_fullParallelWorkload_eq`,
  `integral_fullWorkloadExcess_eq`.
-/

public section

noncomputable section

open Filter Function MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology Interval

namespace Papers.arxiv_2609_25084

section DominatingQueue

/-- Pollaczek–Khinchine mean workload (`\eqref{eq:pk}`) for the dominating homogeneous queue
with arrival rate `ρ`: `𝔼[V̂(0)] = ρ b₂ / (2 (1 - ρ b₁))`. -/
theorem integral_fullWorkload_eq_pk {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    {B_max : ℝ} (hB_pos : 0 < B_max)
    (hB_supp : ∀ᵐ b ∂ν_B, b ∈ Set.Icc (0 : ℝ) B_max)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hstab : ρ * (∫ b, b ∂ν_B) < 1) :
    ∫ ω, fullWorkload 0 ω ∂(coxMeasure P_F ν_B ρ) =
      (ρ * (∫ b, b ^ 2 ∂ν_B)) / (2 * (1 - ρ * (∫ b, b ∂ν_B))) := by
  let P_unit : Measure Unit := Measure.dirac ()
  have hProb_unit : IsProbabilityMeasure P_unit := by dsimp [P_unit]; infer_instance
  let F_one : ℝ → Unit → ℝ := fun _ _ ↦ 1
  have hF_stat : IsStationaryProcess P_unit F_one :=
    ⟨measurable_const, fun _ ↦
      IdentDistrib.refl (measurable_pi_iff.mpr fun _ ↦ measurable_const).aemeasurable⟩
  have hbal := stationary_workload_balance P_unit ν_B hB_pos hB_supp hρ zero_lt_one
    (by simpa using hstab) hF_stat (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_rfl) 1
  have hret_eq (ω : CoxSampleSpace Unit) :
      retainedWorkload F_one 1 1 0 ω = fullWorkload 0 ω := by
    rw [retainedWorkload_zero, fullWorkload_zero]
    congr 1
    rw [retainedMarkedConfig_def, fullMarkedConfig_def]
    simp [F_one]
  have ha_eq : (∫ u : Unit, F_one 0 u ∂P_unit) = 1 := by simp [P_unit, F_one]
  simp_rw [hret_eq, ha_eq, F_one, mul_one] at hbal
  have hlin : (∫ u : CoxSampleSpace Unit, ρ * fullWorkload 0 u ∂coxMeasure P_unit ν_B ρ) =
      ρ * ∫ u : CoxSampleSpace Unit, fullWorkload 0 u ∂coxMeasure P_unit ν_B ρ :=
    integral_const_mul ρ _
  rw [hlin] at hbal
  have hmap_eq : (∫ ω : CoxSampleSpace Ω_F, fullWorkload 0 ω ∂coxMeasure P_F ν_B ρ) =
      ∫ u : CoxSampleSpace Unit, fullWorkload 0 u ∂coxMeasure P_unit ν_B ρ := by
    have hm_W0 : Measurable (fullWorkload 0 : CoxSampleSpace Ω_F → ℝ) :=
      (measurable_reichWorkloadAt 0).comp measurable_fullMarkedConfig
    have hm_U0 : Measurable (fullWorkload 0 : CoxSampleSpace Unit → ℝ) :=
      (measurable_reichWorkloadAt 0).comp measurable_fullMarkedConfig
    have hid : IdentDistrib (fullWorkload 0 : CoxSampleSpace Ω_F → ℝ)
        (fullWorkload 0 : CoxSampleSpace Unit → ℝ)
        (coxMeasure P_F ν_B ρ) (coxMeasure P_unit ν_B ρ) := by
      have hp1 : MeasurePreserving (Prod.snd : CoxSampleSpace Ω_F → Measure ((ℝ × ℝ) × ℝ≥0))
          (coxMeasure P_F ν_B ρ) (coxRawIntensity ν_B ρ).poissonLaw :=
        MeasureTheory.measurePreserving_snd
      have hp2 : MeasurePreserving (Prod.snd : CoxSampleSpace Unit → Measure ((ℝ × ℝ) × ℝ≥0))
          (coxMeasure P_unit ν_B ρ) (coxRawIntensity ν_B ρ).poissonLaw :=
        MeasureTheory.measurePreserving_snd
      refine {
        aemeasurable_fst := hm_W0.aemeasurable
        aemeasurable_snd := hm_U0.aemeasurable
        map_eq := ?_
      }
      let g_raw : Measure ((ℝ × ℝ) × ℝ≥0) → ℝ := fun ξ ↦
        reichWorkload ((ξ.restrict {p : (ℝ × ℝ) × ℝ≥0 | (p.2 : ℝ≥0∞) ≤ 1}).map Prod.fst)
      have hg_raw : Measurable g_raw := by
        have hA : MeasurableSet {p : (ℝ × ℝ) × ℝ≥0 | (p.2 : ℝ≥0∞) ≤ 1} :=
          measurableSet_le measurable_snd.coe_nnreal_ennreal measurable_const
        exact measurable_reichWorkload.comp ((Measure.measurable_map Prod.fst measurable_fst).comp
          (Measure.measurable_measure.mpr fun E hE ↦ by
            simpa only [Measure.restrict_apply hE, Function.comp_def] using
              Measure.measurable_coe (hE.inter hA)))
      have hf1 : (fullWorkload 0 : CoxSampleSpace Ω_F → ℝ) = g_raw ∘ Prod.snd := by
        ext ω; simp [fullWorkload_zero, fullMarkedConfig_def, g_raw]
      have hf2 : (fullWorkload 0 : CoxSampleSpace Unit → ℝ) = g_raw ∘ Prod.snd := by
        ext u; simp [fullWorkload_zero, fullMarkedConfig_def, g_raw]
      rw [hf1, hf2, ← Measure.map_map hg_raw measurable_snd,
        ← Measure.map_map hg_raw measurable_snd, hp1.map_eq, hp2.map_eq]
    exact hid.integral_eq
  rw [hmap_eq]
  have hden_pos : 0 < 1 - ρ * (∫ b, b ∂ν_B) := sub_pos.mpr hstab
  have hsolve : (1 - ρ * (∫ b, b ∂ν_B)) *
      (∫ u : CoxSampleSpace Unit, fullWorkload 0 u ∂coxMeasure P_unit ν_B ρ) =
      (ρ * (∫ b, b ^ 2 ∂ν_B)) / 2 := by
    linarith
  rw [eq_div_iff (by positivity)]
  linarith

/-- Parallel shot-noise mean workload (`\eqref{eq:shotmean}`) for the dominating homogeneous queue:
`𝔼[Ŝ(0)] = ρ b₂ / 2`. -/
theorem integral_fullParallelWorkload_eq {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    {B_max : ℝ} (hB_pos : 0 < B_max)
    (hB_supp : ∀ᵐ b ∂ν_B, b ∈ Set.Icc (0 : ℝ) B_max)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hstab : ρ * (∫ b, b ∂ν_B) < 1) :
    ∫ ω, fullParallelWorkload 0 ω ∂(coxMeasure P_F ν_B ρ) =
      (ρ * (∫ b, b ^ 2 ∂ν_B)) / 2 := by
  let P := coxMeasure P_F ν_B ρ
  have hP := isPoissonRandomMeasure_fullMarkedConfig P_F ν_B ρ
  have hb₂_int : Integrable (fun b : ℝ ↦ b ^ 2) ν_B := by
    refine Integrable.of_bound (measurable_id.pow_const 2).aestronglyMeasurable (B_max ^ 2) ?_
    filter_upwards [hB_supp] with b hb
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg b)]
    exact pow_le_pow_left₀ hb.1 hb.2 2
  have hb₂_nn : 0 ≤ ∫ b, b ^ 2 ∂ν_B := integral_nonneg fun _ ↦ sq_nonneg _
  have hm_S : Measurable (fullParallelWorkload 0 : CoxSampleSpace Ω_F → ℝ) := by
    have heq : (fullParallelWorkload 0 : CoxSampleSpace Ω_F → ℝ) =
        parallelWorkload ∘ fullMarkedConfig := by
      ext ω; simp [fullParallelWorkload_def]
    rw [heq]
    exact measurable_parallelWorkload.comp measurable_fullMarkedConfig
  have hS_le_V : ∀ᵐ ω ∂P, fullParallelWorkload 0 ω ≤ fullWorkload 0 ω := by
    filter_upwards [ae_fullMarkedConfig_isIntegerValued P_F ν_B ρ,
      ae_fullMarkedConfig_marks_mem P_F ν_B ρ B_max hB_supp,
      ae_reichWorkloadENN_fullMarkedConfig_lt_top P_F ν_B hB_pos hB_supp hρ hstab] with
      ω ⟨hintV, hlocV⟩ hmarksV hfinV
    have hD := (workloadExcess_nonneg_of_isIntegerValued hintV hfinV (fun L ↦ hlocV _ _)
      ⟨B_max, hB_pos.le, hmarksV⟩).2
    rw [workloadExcess_apply] at hD
    rw [fullParallelWorkload_def, fullWorkload_zero, Measure.markedShift_zero]
    linarith
  have hS_int : Integrable (fullParallelWorkload 0) P := by
    have hV_int : Integrable (fullWorkload 0) P := by
      simpa only [pow_one] using integrable_fullWorkload_pow P_F ν_B hB_pos hB_supp hρ hstab 0 1
    refine hV_int.mono' hm_S.aestronglyMeasurable ?_
    filter_upwards [hS_le_V] with ω hle
    rw [fullParallelWorkload_def, Real.norm_eq_abs, abs_of_nonneg (parallelWorkload_nonneg _)]
    exact hle
  have hS_lint : (∫⁻ ω, parallelWorkloadENN (fullMarkedConfig ω) ∂P) =
      ENNReal.ofReal ((ρ * (∫ b, b ^ 2 ∂ν_B)) / 2) := by
    have hm_ind : Measurable fun p : ℝ × ℝ ↦
        (Set.Iic (0 : ℝ) ×ˢ Set.univ).indicator
          (fun p : ℝ × ℝ ↦ ENNReal.ofReal (max 0 (p.2 + p.1))) p :=
      (ENNReal.measurable_ofReal.comp
        (measurable_const.max (measurable_snd.add measurable_fst))).indicator
        (measurableSet_Iic.prod MeasurableSet.univ)
    have hcamp := hP.lintegral_lintegral_eq hm_ind
    have heq_l : (∫⁻ ω, parallelWorkloadENN (fullMarkedConfig ω) ∂P) =
        ∫⁻ ω, ∫⁻ p, (Set.Iic (0 : ℝ) ×ˢ Set.univ).indicator
          (fun p : ℝ × ℝ ↦ ENNReal.ofReal (max 0 (p.2 + p.1))) p ∂(fullMarkedConfig ω) ∂P := by
      refine lintegral_congr fun ω ↦ ?_
      rw [parallelWorkloadENN_apply,
        lintegral_indicator (measurableSet_Iic.prod MeasurableSet.univ)]
    rw [heq_l, hcamp, lintegral_smul_measure, smul_eq_mul,
      lintegral_prod _ hm_ind.aemeasurable, lintegral_lintegral_swap hm_ind.aemeasurable]
    have hinner_b (b : ℝ) (hb : 0 ≤ b) :
        (∫⁻ t, (Set.Iic (0 : ℝ) ×ˢ Set.univ).indicator
          (fun p : ℝ × ℝ ↦ ENNReal.ofReal (max 0 (p.2 + p.1))) (t, b) ∂volume) =
        ENNReal.ofReal (b ^ 2 / 2) := by
      have hind : (fun t : ℝ ↦ (Set.Iic (0 : ℝ) ×ˢ Set.univ).indicator
            (fun p : ℝ × ℝ ↦ ENNReal.ofReal (max 0 (p.2 + p.1))) (t, b)) =
          (Set.Iic (0 : ℝ)).indicator (fun t ↦ ENNReal.ofReal (max 0 (b + t))) := by
        ext t; rw [Set.indicator_apply, Set.indicator_apply]
        by_cases ht : t ∈ Set.Iic (0 : ℝ) <;> simp [ht]
      rw [hind, lintegral_indicator measurableSet_Iic]
      -- Substitute `u = -t` (`MeasurePreserving.neg`) to integrate `max 0 (b - u)` on `[0, ∞)`.
      have h1 := Measure.measurePreserving_neg (volume : Measure ℝ)
      have himg : (Neg.neg '' Set.Ici (0 : ℝ) : Set ℝ) = Set.Iic (0 : ℝ) := by
        ext u; simp
      have hchange : (∫⁻ t in Set.Iic (0 : ℝ), ENNReal.ofReal (max 0 (b + t)) ∂volume) =
          ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (max 0 (b - u)) ∂volume := by
        calc (∫⁻ t in Set.Iic (0 : ℝ), ENNReal.ofReal (max 0 (b + t)) ∂volume)
            = ∫⁻ t in Neg.neg '' Set.Ici (0 : ℝ), ENNReal.ofReal (max 0 (b + t)) ∂volume := by
                rw [himg]
          _ = ∫⁻ u in Set.Ici (0 : ℝ), ENNReal.ofReal (max 0 (b + -u)) ∂volume :=
                (h1.setLIntegral_comp_emb (MeasurableEquiv.neg ℝ).measurableEmbedding
                  (fun t : ℝ ↦ ENNReal.ofReal (max 0 (b + t))) (Set.Ici (0 : ℝ))).symm
          _ = ∫⁻ u in Set.Ioi (0 : ℝ), ENNReal.ofReal (max 0 (b - u)) ∂volume := by
                rw [Measure.restrict_congr_set Ioi_ae_eq_Ici]
                simp_rw [sub_eq_add_neg]
      rw [hchange]
      have hint_u : IntegrableOn (fun u : ℝ ↦ max 0 (b - u)) (Set.Ioi (0 : ℝ)) volume := by
        have hsupp : (Set.Ioi (0 : ℝ)).indicator (fun u ↦ max 0 (b - u)) =
            (Set.Ioc (0 : ℝ) b).indicator (fun u ↦ b - u) := by
          ext u; rw [Set.indicator_apply, Set.indicator_apply]
          by_cases hu0 : 0 < u
          · by_cases hub : u ≤ b
            · simp [hu0, hub, sub_nonneg.mpr hub]
            · have hlt : b < u := lt_of_not_ge hub
              simp [hu0, hub, sub_nonpos.mpr hlt.le]
          · simp [hu0]
        rw [← integrable_indicator_iff measurableSet_Ioi, hsupp,
          integrable_indicator_iff measurableSet_Ioc]
        exact (continuous_const.sub continuous_id).integrableOn_Ioc
      rw [← ofReal_integral_eq_lintegral_ofReal hint_u (ae_of_all _ fun _ ↦ le_max_left _ _)]
      congr 1
      have hsplit : (∫ u in Set.Ioi (0 : ℝ), max 0 (b - u)) =
          ∫ u in Set.Ioc (0 : ℝ) b, (b - u) := by
        rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
        congr 1
        ext u; rw [Set.indicator_apply, Set.indicator_apply]
        by_cases hu0 : 0 < u
        · by_cases hub : u ≤ b
          · simp [hu0, hub, sub_nonneg.mpr hub]
          · have hlt : b < u := lt_of_not_ge hub
            simp [hu0, hub, sub_nonpos.mpr hlt.le]
        · simp [hu0]
      rw [hsplit, ← intervalIntegral.integral_of_le hb,
        intervalIntegral.integral_sub (f := fun _ ↦ b) (g := fun x ↦ x)
          intervalIntegrable_const (continuous_id.intervalIntegrable _ _),
        intervalIntegral.integral_const]
      simp only [integral_id, smul_eq_mul, sub_zero, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow]
      ring
    have hae_b : (fun b : ℝ ↦ ∫⁻ t, (Set.Iic (0 : ℝ) ×ˢ Set.univ).indicator
          (fun p : ℝ × ℝ ↦ ENNReal.ofReal (max 0 (p.2 + p.1))) (t, b) ∂volume) =ᵐ[ν_B]
        fun b : ℝ ↦ ENNReal.ofReal (b ^ 2 / 2) :=
      hB_supp.mono fun b hb ↦ hinner_b b hb.1
    rw [lintegral_congr_ae hae_b,
      ← ofReal_integral_eq_lintegral_ofReal (hb₂_int.div_const 2)
        (ae_of_all _ fun b ↦ div_nonneg (sq_nonneg b) zero_le_two),
      integral_div, ← ENNReal.ofReal_mul hρ]
    congr 1
    ring
  have hae_S_fin : ∀ᵐ ω ∂P, parallelWorkloadENN (fullMarkedConfig ω) ≠ ⊤ := by
    have hne_top : (∫⁻ ω, parallelWorkloadENN (fullMarkedConfig ω) ∂P) ≠ ⊤ := by
      rw [hS_lint]; exact ENNReal.ofReal_ne_top
    exact (ae_lt_top (measurable_parallelWorkloadENN.comp measurable_fullMarkedConfig)
      hne_top).mono fun _ h ↦ h.ne
  have h_enn : ENNReal.ofReal (∫ ω, fullParallelWorkload 0 ω ∂P) =
      ENNReal.ofReal ((ρ * (∫ b, b ^ 2 ∂ν_B)) / 2) := by
    rw [ofReal_integral_eq_lintegral_ofReal hS_int
      (ae_of_all _ fun ω ↦ parallelWorkload_nonneg _), ← hS_lint]
    refine lintegral_congr_ae ?_
    filter_upwards [hae_S_fin] with ω hfin
    rw [fullParallelWorkload_def, Measure.markedShift_zero, parallelWorkload_apply,
      ENNReal.ofReal_toReal hfin]
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun ω ↦ parallelWorkload_nonneg _)
    (div_nonneg (mul_nonneg hρ hb₂_nn) zero_le_two)).mp h_enn

/-- Excess workload mean (`\eqref{eq:meanD}`) for the dominating homogeneous queue:
`𝔼[D(Â)] = ρ² b₁ b₂ / (2 (1 - ρ b₁))`. -/
theorem integral_fullWorkloadExcess_eq {Ω_F : Type*} [MeasurableSpace Ω_F]
    (P_F : Measure Ω_F) [IsProbabilityMeasure P_F]
    (ν_B : Measure ℝ) [IsProbabilityMeasure ν_B]
    {B_max : ℝ} (hB_pos : 0 < B_max)
    (hB_supp : ∀ᵐ b ∂ν_B, b ∈ Set.Icc (0 : ℝ) B_max)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hstab : ρ * (∫ b, b ∂ν_B) < 1) :
    ∫ ω, workloadExcess (fullMarkedConfig ω) ∂(coxMeasure P_F ν_B ρ) =
      (ρ ^ 2 * (∫ b, b ∂ν_B) * (∫ b, b ^ 2 ∂ν_B)) / (2 * (1 - ρ * (∫ b, b ∂ν_B))) := by
  let P := coxMeasure P_F ν_B ρ
  have heq : (fun ω : CoxSampleSpace Ω_F ↦ workloadExcess (fullMarkedConfig ω)) =
      fun ω ↦ fullWorkload 0 ω - fullParallelWorkload 0 ω := by
    ext ω
    rw [workloadExcess_apply, fullWorkload_zero, fullParallelWorkload_def, Measure.markedShift_zero]
  rw [heq]
  have hV_int : Integrable (fullWorkload 0) P := by
    simpa only [pow_one] using integrable_fullWorkload_pow P_F ν_B hB_pos hB_supp hρ hstab 0 1
  have hS_int : Integrable (fullParallelWorkload 0) P := by
    have hm_S : Measurable (fullParallelWorkload 0 : CoxSampleSpace Ω_F → ℝ) := by
      have h : (fullParallelWorkload 0 : CoxSampleSpace Ω_F → ℝ) =
          parallelWorkload ∘ fullMarkedConfig := by
        ext ω; simp [fullParallelWorkload_def]
      rw [h]; exact measurable_parallelWorkload.comp measurable_fullMarkedConfig
    refine hV_int.mono' hm_S.aestronglyMeasurable ?_
    filter_upwards [ae_fullMarkedConfig_isIntegerValued P_F ν_B ρ,
      ae_fullMarkedConfig_marks_mem P_F ν_B ρ B_max hB_supp,
      ae_reichWorkloadENN_fullMarkedConfig_lt_top P_F ν_B hB_pos hB_supp hρ hstab] with
      ω ⟨hintV, hlocV⟩ hmarksV hfinV
    have hD := (workloadExcess_nonneg_of_isIntegerValued hintV hfinV (fun L ↦ hlocV _ _)
      ⟨B_max, hB_pos.le, hmarksV⟩).2
    rw [workloadExcess_apply] at hD
    rw [fullParallelWorkload_def, fullWorkload_zero, Measure.markedShift_zero,
      Real.norm_eq_abs, abs_of_nonneg (parallelWorkload_nonneg _)]
    linarith
  rw [integral_sub hV_int hS_int,
    integral_fullWorkload_eq_pk P_F ν_B hB_pos hB_supp hρ hstab,
    integral_fullParallelWorkload_eq P_F ν_B hB_pos hB_supp hρ hstab]
  have hden_ne : (1 - ρ * (∫ b, b ∂ν_B)) ≠ 0 := (sub_pos.mpr hstab).ne'
  field_simp [hden_ne]
  ring

end DominatingQueue

end Papers.arxiv_2609_25084
