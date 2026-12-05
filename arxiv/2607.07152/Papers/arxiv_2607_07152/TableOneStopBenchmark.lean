module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ning Xie, Lei Wei, Nikola Bešinović, and
   Meng Wang, "Link-Based Multimodal Traffic Dynamics Model in Continuous-Time Framework",
   arXiv:2607.07152 (v1), https://arxiv.org/abs/2607.07152. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors or copyright holders is implied. See
   Papers/arxiv_2607_07152/README.md. -/

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2607_07152.LinkModel
public import Papers.arxiv_2607_07152.TramStop

/-!
# Table 1 Benchmark Parameters and One-Node Tram Stop Case Study

This module formalizes the Table 1 SI parameter identities, piecewise road demand curve, and the
one-node unprotected tram stop disturbance scenario from Section 4.1.1 of Ning Xie, Lei Wei, Nikola
Bešinović, and Meng Wang, *Link-Based Multimodal Traffic Dynamics Model in Continuous-Time
Framework* (`arXiv:2607.07152v1`), under standard Lean axioms.

All public declarations in this module live in `namespace Papers.arxiv_2607_07152`.

## Main declarations

* `tableOneTwoLaneRoadFD`, `tableOneTwoLaneLinkGeometry`, `tableOneTriangularFD_identities`,
  `tableOneWaveTravelTimes`, `tableOneJamStorages`.
* `tableOneDemandRate`, `tableOneCumulativeDemand`,
  `tableOneCumulativeDemand_eq_integral_demandRate`, `tableOneRoadLinkCurves`,
  `generalSendingFlow_tableOneRoadLinkCurves`.
* `sec411TramSchedule`, `sec411TramSchedule_fifo`, `sec411TramSchedule_extra_waiting`,
  `sec411TramSchedule_overlap_blockage`, `sec411TramSchedule_berth_comparison`.

## Source correspondence

* Section 4.1 (, Table 1 ):
  - Two-lane Table 1 parameters and piecewise road demand: `tableOneTwoLaneRoadFD`,
    `tableOneTwoLaneLinkGeometry`, `tableOneDemandRate`, `tableOneCumulativeDemand`,
    `tableOneRoadLinkCurves`.
  - One-node tram stop disturbance scenario: `sec411TramSchedule`,
    `sec411TramSchedule_extra_waiting`, `sec411TramSchedule_overlap_blockage`,
    `sec411TramSchedule_berth_comparison`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory

namespace Papers.arxiv_2607_07152

/-! ### Section 4.1: Table 1 parameters and piecewise road demand -/

/-- Two-lane road fundamental diagram in SI units (`v_f = 14`, `w = 28/5`, `ρ_j = 1/4`, `s = 1`).
-/
noncomputable def tableOneTwoLaneRoadFD : TriangularFD :=
  TriangularFD.ofTriangular 14 (28 / 5) (1 / 4) (by norm_num) (by norm_num) (by norm_num)

/-- Unfolding equation for `tableOneTwoLaneRoadFD`. -/
theorem tableOneTwoLaneRoadFD_def :
    tableOneTwoLaneRoadFD =
      TriangularFD.ofTriangular 14 (28 / 5) (1 / 4) (by norm_num) (by norm_num) (by norm_num) := rfl

@[simp, grind =]
theorem tableOneTwoLaneRoadFD_freeFlowSpeed : tableOneTwoLaneRoadFD.freeFlowSpeed = 14 := rfl

@[simp, grind =]
theorem tableOneTwoLaneRoadFD_waveSpeed : tableOneTwoLaneRoadFD.waveSpeed = 28 / 5 := rfl

@[simp, grind =]
theorem tableOneTwoLaneRoadFD_jamDensity : tableOneTwoLaneRoadFD.jamDensity = 1 / 4 := rfl

@[simp, grind =]
theorem tableOneTwoLaneRoadFD_satFlow : tableOneTwoLaneRoadFD.satFlow = 1 := by
  rw [tableOneTwoLaneRoadFD_def, TriangularFD.ofTriangular_satFlow]; norm_num

/-- Two-lane `320` m link geometry combining `tableOneTwoLaneRoadFD` and `benchmarkTramFD`. -/
noncomputable def tableOneTwoLaneLinkGeometry : LinkGeometry where
  length := 320
  length_pos := by norm_num
  fd m := match m with | .road => tableOneTwoLaneRoadFD | .tram => benchmarkTramFD

/-- Unfolding equation for `tableOneTwoLaneLinkGeometry`. -/
theorem tableOneTwoLaneLinkGeometry_def :
    tableOneTwoLaneLinkGeometry =
      ⟨320, by norm_num, fun m ↦
        match m with | .road => tableOneTwoLaneRoadFD | .tram => benchmarkTramFD⟩ := rfl

@[simp, grind =]
theorem tableOneTwoLaneLinkGeometry_length : tableOneTwoLaneLinkGeometry.length = 320 := rfl

@[simp, grind =]
theorem tableOneTwoLaneLinkGeometry_fd_road :
    tableOneTwoLaneLinkGeometry.fd .road = tableOneTwoLaneRoadFD := rfl

@[simp, grind =]
theorem tableOneTwoLaneLinkGeometry_fd_tram :
    tableOneTwoLaneLinkGeometry.fd .tram = benchmarkTramFD := rfl

/-- Exact triangular fundamental-diagram consistency identities in SI units. -/
theorem tableOneTriangularFD_identities :
    (14 * (28 / 5) / (14 + 28 / 5)) * (1 / 8) = (1 / 2 : ℝ) ∧
      (125 : ℝ) / 1000 = 1 / 8 ∧ (1800 : ℝ) / 3600 = 1 / 2 ∧
      benchmarkRoadFD.satFlow = 1 / 2 ∧
      tableOneTwoLaneRoadFD.jamDensity = 2 * benchmarkRoadFD.jamDensity ∧
      tableOneTwoLaneRoadFD.satFlow = 2 * benchmarkRoadFD.satFlow ∧
      tableOneTwoLaneRoadFD.satFlow = 1 := by
  simp only [benchmarkRoadFD_satFlow, benchmarkRoadFD_jamDensity,
    tableOneTwoLaneRoadFD_jamDensity, tableOneTwoLaneRoadFD_satFlow]; norm_num

/-- Exact link wave travel times for road free flow (`160/7` s), tram (`40` s), and backward wave
(`400/7` s). -/
theorem tableOneWaveTravelTimes :
    benchmarkLinkGeometry.length / (benchmarkLinkGeometry.fd .road).freeFlowSpeed = 160 / 7 ∧
      benchmarkLinkGeometry.length / (benchmarkLinkGeometry.fd .tram).freeFlowSpeed = 40 ∧
      benchmarkLinkGeometry.length / (benchmarkLinkGeometry.fd .road).waveSpeed = 400 / 7 ∧
      tableOneTwoLaneLinkGeometry.length /
          (tableOneTwoLaneLinkGeometry.fd .road).freeFlowSpeed = 160 / 7 ∧
      tableOneTwoLaneLinkGeometry.length /
          (tableOneTwoLaneLinkGeometry.fd .tram).freeFlowSpeed = 40 ∧
      tableOneTwoLaneLinkGeometry.length /
          (tableOneTwoLaneLinkGeometry.fd .road).waveSpeed = 400 / 7 := by
  simp only [benchmarkLinkGeometry_length, benchmarkLinkGeometry_fd_road,
    benchmarkLinkGeometry_fd_tram, benchmarkRoadFD_freeFlowSpeed, benchmarkRoadFD_waveSpeed,
    benchmarkTramFD_freeFlowSpeed, tableOneTwoLaneLinkGeometry_length,
    tableOneTwoLaneLinkGeometry_fd_road, tableOneTwoLaneLinkGeometry_fd_tram,
    tableOneTwoLaneRoadFD_freeFlowSpeed, tableOneTwoLaneRoadFD_waveSpeed]; norm_num

/-- Exact link jam storage capacities: `40` vehicles per lane (`80` across two lanes). -/
theorem tableOneJamStorages :
    benchmarkRoadFD.jamDensity * benchmarkLinkGeometry.length = 40 ∧
      tableOneTwoLaneRoadFD.jamDensity * tableOneTwoLaneLinkGeometry.length = 80 ∧
      generalReceivingFlow benchmarkLinkGeometry .road LinkCurves.empty 0 = 40 ∧
      generalReceivingFlow tableOneTwoLaneLinkGeometry .road LinkCurves.empty 0 = 80 := by
  rw [generalReceivingFlow_of_lt _ _ _ (benchmarkLinkGeometry.waveTravelTime_pos .road),
    generalReceivingFlow_of_lt _ _ _ (tableOneTwoLaneLinkGeometry.waveTravelTime_pos .road)]
  simp only [benchmarkRoadFD_jamDensity, benchmarkLinkGeometry_length,
    benchmarkLinkGeometry_fd_road, tableOneTwoLaneRoadFD_jamDensity,
    tableOneTwoLaneLinkGeometry_length, tableOneTwoLaneLinkGeometry_fd_road]; norm_num

/-- Piecewise road traffic demand rate (veh/s) over `[0, 3600]`: `1/5`, `2/5`, `3/10`. -/
noncomputable def tableOneDemandRate (t : ℝ) : ℝ :=
  if t < 0 then 0
  else if t ≤ 1200 then 1 / 5
  else if t ≤ 2400 then 2 / 5
  else if t ≤ 3600 then 3 / 10
  else 0

/-- Unfolding equation for `tableOneDemandRate`. -/
theorem tableOneDemandRate_def (t : ℝ) :
    tableOneDemandRate t =
      if t < 0 then 0
      else if t ≤ 1200 then 1 / 5
      else if t ≤ 2400 then 2 / 5
      else if t ≤ 3600 then 3 / 10
      else 0 := rfl

/-- `tableOneDemandRate` is nonnegative everywhere. -/
theorem tableOneDemandRate_nonneg (t : ℝ) : 0 ≤ tableOneDemandRate t := by
  rw [tableOneDemandRate_def]; split_ifs <;> norm_num

/-- `tableOneDemandRate` never exceeds the peak demand rate `2 / 5` veh/s (`1440` veh/h). -/
theorem tableOneDemandRate_le (t : ℝ) : tableOneDemandRate t ≤ 2 / 5 := by
  rw [tableOneDemandRate_def]; split_ifs <;> norm_num

/-- Exact cumulative road demand curve (veh) integrating `tableOneDemandRate` from `0` to `t`. -/
noncomputable def tableOneCumulativeDemand (t : ℝ) : ℝ :=
  if t ≤ 0 then 0
  else if t ≤ 1200 then (1 / 5) * t
  else if t ≤ 2400 then 240 + (2 / 5) * (t - 1200)
  else if t ≤ 3600 then 720 + (3 / 10) * (t - 2400)
  else 1080

/-- Unfolding equation for `tableOneCumulativeDemand`. -/
theorem tableOneCumulativeDemand_def (t : ℝ) :
    tableOneCumulativeDemand t =
      if t ≤ 0 then 0
      else if t ≤ 1200 then (1 / 5) * t
      else if t ≤ 2400 then 240 + (2 / 5) * (t - 1200)
      else if t ≤ 3600 then 720 + (3 / 10) * (t - 2400)
      else 1080 := rfl

@[simp, grind =]
theorem tableOneCumulativeDemand_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    tableOneCumulativeDemand t = 0 := by
  rw [tableOneCumulativeDemand_def, ite_eq_left ht]

@[simp, grind =]
theorem tableOneCumulativeDemand_of_mem_Icc_one {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1200) :
    tableOneCumulativeDemand t = (1 / 5) * t := by
  rw [tableOneCumulativeDemand_def]; split_ifs <;> linarith

@[simp, grind =]
theorem tableOneCumulativeDemand_of_mem_Icc_two {t : ℝ} (h1 : 1200 ≤ t) (h2 : t ≤ 2400) :
    tableOneCumulativeDemand t = 240 + (2 / 5) * (t - 1200) := by
  rw [tableOneCumulativeDemand_def]; split_ifs <;> linarith

@[simp, grind =]
theorem tableOneCumulativeDemand_of_mem_Icc_three {t : ℝ} (h2 : 2400 ≤ t) (h3 : t ≤ 3600) :
    tableOneCumulativeDemand t = 720 + (3 / 10) * (t - 2400) := by
  rw [tableOneCumulativeDemand_def]; split_ifs <;> linarith

@[simp, grind =]
theorem tableOneCumulativeDemand_of_ge {t : ℝ} (h3 : 3600 ≤ t) :
    tableOneCumulativeDemand t = 1080 := by
  rw [tableOneCumulativeDemand_def]; split_ifs <;> linarith

/-- Nonnegativity of `tableOneCumulativeDemand`. -/
theorem tableOneCumulativeDemand_nonneg (t : ℝ) : 0 ≤ tableOneCumulativeDemand t := by
  rw [tableOneCumulativeDemand_def]; split_ifs <;> linarith

/-- Monotonicity of `tableOneCumulativeDemand`. -/
theorem tableOneCumulativeDemand_mono : Monotone tableOneCumulativeDemand := by
  intro a b hab; rw [tableOneCumulativeDemand_def, tableOneCumulativeDemand_def]
  split_ifs <;> linarith

/-- Global `2 / 5`-Lipschitz bound for `tableOneCumulativeDemand` when `a ≤ b`. -/
theorem tableOneCumulativeDemand_lipschitz {a b : ℝ} (hab : a ≤ b) :
    tableOneCumulativeDemand b - tableOneCumulativeDemand a ≤ (2 / 5) * (b - a) := by
  rw [tableOneCumulativeDemand_def, tableOneCumulativeDemand_def]; split_ifs <;> linarith

/-- Continuity of `tableOneCumulativeDemand` on `ℝ`. -/
theorem continuous_tableOneCumulativeDemand : Continuous tableOneCumulativeDemand := by
  have h4 : Continuous (fun t : ℝ ↦
      if t ≤ 3600 then 720 + (3 / 10) * (t - 2400) else 1080) :=
    continuous_if_le continuous_id continuous_const
      (by fun_prop) continuous_const.continuousOn fun t ht ↦ by linarith
  have h3 : Continuous (fun t : ℝ ↦
      if t ≤ 2400 then 240 + (2 / 5) * (t - 1200)
      else if t ≤ 3600 then 720 + (3 / 10) * (t - 2400) else 1080) :=
    continuous_if_le continuous_id continuous_const
      (by fun_prop) h4.continuousOn fun t ht ↦ by rw [ite_eq_left (by linarith)]; linarith
  have h2 : Continuous (fun t : ℝ ↦
      if t ≤ 1200 then (1 / 5) * t else if t ≤ 2400 then 240 + (2 / 5) * (t - 1200)
      else if t ≤ 3600 then 720 + (3 / 10) * (t - 2400) else 1080) :=
    continuous_if_le continuous_id continuous_const
      (by fun_prop) h3.continuousOn fun t ht ↦ by rw [ite_eq_left (by linarith)]; linarith
  exact continuous_if_le continuous_id continuous_const
    continuous_const.continuousOn h2.continuousOn fun t ht ↦ by
      rw [ite_eq_left (by linarith)]; linarith

private lemma intervalIntegrable_tableOneDemandRate_on_Icc {a b : ℝ}
    (ha : 0 ≤ a) (hb : b ≤ 3600) (hab : a ≤ b) :
    IntervalIntegrable tableOneDemandRate volume a b := by
  have h01 : IntervalIntegrable tableOneDemandRate volume 0 1200 :=
    (intervalIntegrable_const (c := (1 / 5 : ℝ))).congr fun t ht ↦ by
      rw [Set.uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1200)] at ht
      rw [tableOneDemandRate_def, ite_eq_right (not_lt_of_gt ht.1), ite_eq_left ht.2]
  have h12 : IntervalIntegrable tableOneDemandRate volume 1200 2400 :=
    (intervalIntegrable_const (c := (2 / 5 : ℝ))).congr fun t ht ↦ by
      rw [Set.uIoc_of_le (by norm_num : (1200 : ℝ) ≤ 2400)] at ht
      rw [tableOneDemandRate_def, ite_eq_right (by linarith [ht.1]),
        ite_eq_right (not_le_of_gt ht.1), ite_eq_left ht.2]
  have h23 : IntervalIntegrable tableOneDemandRate volume 2400 3600 :=
    (intervalIntegrable_const (c := (3 / 10 : ℝ))).congr fun t ht ↦ by
      rw [Set.uIoc_of_le (by norm_num : (2400 : ℝ) ≤ 3600)] at ht
      rw [tableOneDemandRate_def, ite_eq_right (by linarith [ht.1]),
        ite_eq_right (by linarith [ht.1]), ite_eq_right (not_le_of_gt ht.1), ite_eq_left ht.2]
  exact ((h01.trans h12).trans h23).mono_set (Set.uIcc_subset_uIcc
    (Set.mem_uIcc_of_le ha (hab.trans hb)) (Set.mem_uIcc_of_le (ha.trans hab) hb))

/-- `tableOneDemandRate` is interval-integrable on `[0, t]` for every `t ∈ [0, 3600]`. -/
theorem tableOneDemandRate_intervalIntegrable {t : ℝ} (ht0 : 0 ≤ t) (ht3 : t ≤ 3600) :
    IntervalIntegrable tableOneDemandRate volume 0 t :=
  intervalIntegrable_tableOneDemandRate_on_Icc le_rfl ht3 ht0

private lemma integral_tableOneDemandRate_const_on {a b c : ℝ} (hab : a ≤ b)
    (hconst : ∀ τ ∈ Set.Ioc a b, tableOneDemandRate τ = c) :
    (∫ τ in a..b, tableOneDemandRate τ) = c * (b - a) := by
  have heq : (∫ τ in a..b, tableOneDemandRate τ) = ∫ _ in a..b, c :=
    intervalIntegral.integral_congr_ae <| Filter.Eventually.of_forall fun τ hτ ↦
      hconst τ (by rwa [Set.uIoc_of_le hab] at hτ)
  rw [heq, intervalIntegral.integral_const, smul_eq_mul]; ring

/-- For `t ∈ [0, 3600]`, `∫ τ in 0..t, tableOneDemandRate τ = tableOneCumulativeDemand t`. -/
theorem tableOneCumulativeDemand_eq_integral_demandRate {t : ℝ} (ht0 : 0 ≤ t) (ht3 : t ≤ 3600) :
    (∫ τ in (0 : ℝ)..t, tableOneDemandRate τ) = tableOneCumulativeDemand t := by
  by_cases ht1 : t ≤ 1200
  · rw [tableOneCumulativeDemand_of_mem_Icc_one ht0 ht1,
      integral_tableOneDemandRate_const_on ht0 fun τ hτ ↦ by
        rw [tableOneDemandRate_def, ite_eq_right (not_lt_of_gt hτ.1),
          ite_eq_left (hτ.2.trans ht1)]]
    ring
  · have ht1_gt : 1200 < t := lt_of_not_ge ht1
    have h01 : (∫ τ in (0 : ℝ)..1200, tableOneDemandRate τ) = 240 := by
      rw [integral_tableOneDemandRate_const_on (by norm_num) fun τ hτ ↦ by
        rw [tableOneDemandRate_def, ite_eq_right (not_lt_of_gt hτ.1), ite_eq_left hτ.2]]; norm_num
    by_cases ht2 : t ≤ 2400
    · rw [tableOneCumulativeDemand_of_mem_Icc_two ht1_gt.le ht2,
        ← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_tableOneDemandRate_on_Icc le_rfl (by norm_num) (by norm_num))
          (intervalIntegrable_tableOneDemandRate_on_Icc (by norm_num) ht3 ht1_gt.le), h01,
        integral_tableOneDemandRate_const_on ht1_gt.le fun τ hτ ↦ by
          rw [tableOneDemandRate_def, ite_eq_right (by linarith [hτ.1]),
            ite_eq_right (not_le_of_gt hτ.1), ite_eq_left (hτ.2.trans ht2)]]
    · have ht2_gt : 2400 < t := lt_of_not_ge ht2
      have h12 : (∫ τ in (1200 : ℝ)..2400, tableOneDemandRate τ) = 480 := by
        rw [integral_tableOneDemandRate_const_on (by norm_num) fun τ hτ ↦ by
          rw [tableOneDemandRate_def, ite_eq_right (by linarith [hτ.1]),
            ite_eq_right (not_le_of_gt hτ.1), ite_eq_left hτ.2]]; norm_num
      rw [tableOneCumulativeDemand_of_mem_Icc_three ht2_gt.le ht3,
        ← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_tableOneDemandRate_on_Icc le_rfl (by norm_num) (by norm_num))
          (intervalIntegrable_tableOneDemandRate_on_Icc (by norm_num) ht3 ht1_gt.le),
        ← intervalIntegral.integral_add_adjacent_intervals
          (intervalIntegrable_tableOneDemandRate_on_Icc (by norm_num) (by norm_num) (by norm_num))
          (intervalIntegrable_tableOneDemandRate_on_Icc (by norm_num) ht3 ht2_gt.le), h01, h12,
        integral_tableOneDemandRate_const_on ht2_gt.le fun τ hτ ↦ by
          rw [tableOneDemandRate_def, ite_eq_right (by linarith [hτ.1]),
            ite_eq_right (by linarith [hτ.1]), ite_eq_right (not_le_of_gt hτ.1),
            ite_eq_left (hτ.2.trans ht3)]]
      ring

/-- Total cumulative demand over `[0, 3600]` is `1080` veh (average rate `3 / 10` veh/s). -/
theorem tableOneCumulativeDemand_total :
    tableOneCumulativeDemand 3600 = 1080 ∧
      (∫ τ in (0 : ℝ)..3600, tableOneDemandRate τ) = 1080 ∧
      (1200 : ℝ) * (720 / 3600 + 1440 / 3600 + 1080 / 3600) = 1080 ∧
      tableOneCumulativeDemand 3600 / 3600 = 3 / 10 ∧
      (3600 : ℝ) * (tableOneCumulativeDemand 3600 / 3600) = 1080 := by
  have hint := tableOneCumulativeDemand_eq_integral_demandRate (t := 3600) (by norm_num) le_rfl
  have hval : tableOneCumulativeDemand 3600 = 1080 := tableOneCumulativeDemand_of_ge le_rfl
  refine ⟨hval, hint.trans hval, by norm_num, by rw [hval]; norm_num, by rw [hval]; norm_num⟩

/-- Free-flow road `LinkCurves` generated by `tableOneCumulativeDemand` with lag `320 / 14` s. -/
noncomputable def tableOneRoadLinkCurves : LinkCurves where
  inflow := tableOneCumulativeDemand
  outflow t := tableOneCumulativeDemand (t - 320 / 14)
  inflow_nonneg_of_nonneg t _ := tableOneCumulativeDemand_nonneg t
  outflow_nonneg_of_nonneg t _ := tableOneCumulativeDemand_nonneg _
  inflow_mono := tableOneCumulativeDemand_mono
  outflow_mono _ _ hab := tableOneCumulativeDemand_mono (sub_le_sub_right hab _)
  outflow_le_inflow t := tableOneCumulativeDemand_mono (by linarith)

/-- Unfolding projections for `tableOneRoadLinkCurves`. -/
theorem tableOneRoadLinkCurves_def :
    tableOneRoadLinkCurves.inflow = tableOneCumulativeDemand ∧
      tableOneRoadLinkCurves.outflow = (fun t ↦ tableOneCumulativeDemand (t - 320 / 14)) :=
  ⟨rfl, rfl⟩

@[simp, grind =]
theorem tableOneRoadLinkCurves_inflow (t : ℝ) :
    tableOneRoadLinkCurves.inflow t = tableOneCumulativeDemand t := rfl

@[simp, grind =]
theorem tableOneRoadLinkCurves_outflow (t : ℝ) :
    tableOneRoadLinkCurves.outflow t = tableOneCumulativeDemand (t - 320 / 14) := rfl

/-- On `tableOneTwoLaneLinkGeometry`, `generalSendingFlow` tracks `tableOneRoadLinkCurves.outflow`.
-/
theorem generalSendingFlow_tableOneRoadLinkCurves (t : ℝ) :
    generalSendingFlow tableOneTwoLaneLinkGeometry .road tableOneRoadLinkCurves t =
      tableOneRoadLinkCurves.outflow t := by
  have hτ : tableOneTwoLaneLinkGeometry.length /
      (tableOneTwoLaneLinkGeometry.fd .road).freeFlowSpeed = 320 / 14 := by
    simp only [tableOneTwoLaneLinkGeometry_length, tableOneTwoLaneLinkGeometry_fd_road,
      tableOneTwoLaneRoadFD_freeFlowSpeed]
  by_cases ht : t < 320 / 14
  · rw [generalSendingFlow_of_lt _ _ _ (hτ ▸ ht), tableOneRoadLinkCurves_outflow,
      tableOneCumulativeDemand_of_nonpos (by linarith)]
  · push Not at ht
    rw [generalSendingFlow_of_le _ _ _ (hτ ▸ ht), hτ]
    simp only [tableOneRoadLinkCurves_inflow, tableOneRoadLinkCurves_outflow,
      tableOneTwoLaneLinkGeometry_fd_road, tableOneTwoLaneRoadFD_satFlow, one_mul]
    linarith [tableOneCumulativeDemand_lipschitz (a := t - 320 / 14 - 320 / 14)
      (b := t - 320 / 14) (by linarith), min_eq_left
      (show tableOneCumulativeDemand (t - 320 / 14) ≤
          tableOneCumulativeDemand (t - 320 / 14 - 320 / 14) + 320 / 14 by
        linarith [tableOneCumulativeDemand_lipschitz (a := t - 320 / 14 - 320 / 14)
          (b := t - 320 / 14) (by linarith)])]

/-! ### Section 4.1.1: One-node tram stop disturbance scenario -/

/-- Four-tram disturbance schedule (`360`, `410`, delayed `720 + 120`, `890` s). -/
def sec411TramSchedule : List ScheduledTram :=
  [{ arrivalTime := 360, dwellDuration := 150, dwellDuration_nonneg := by norm_num },
   { arrivalTime := 410, dwellDuration := 100, dwellDuration_nonneg := by norm_num },
   { arrivalTime := 720 + 120, dwellDuration := 150, dwellDuration_nonneg := by norm_num },
   { arrivalTime := 890, dwellDuration := 100, dwellDuration_nonneg := by norm_num }]

/-- Unfolding equation for `sec411TramSchedule`. -/
theorem sec411TramSchedule_def :
    sec411TramSchedule =
      [{ arrivalTime := 360, dwellDuration := 150, dwellDuration_nonneg := by norm_num },
       { arrivalTime := 410, dwellDuration := 100, dwellDuration_nonneg := by norm_num },
       { arrivalTime := 720 + 120, dwellDuration := 150, dwellDuration_nonneg := by norm_num },
       { arrivalTime := 890, dwellDuration := 100, dwellDuration_nonneg := by norm_num }] := rfl

/-- Both `tramDepartureDwell` and `roadWaitingTime` satisfy `IsFIFODwell` on `sec411TramSchedule`.
-/
theorem sec411TramSchedule_fifo :
    IsFIFODwell (tramDepartureDwell benchmarkTwoBerthStop sec411TramSchedule) ∧
      IsFIFODwell (roadWaitingTime sec411TramSchedule) :=
  ⟨isFIFODwell_tramDepartureDwell _ _, isFIFODwell_roadWaitingTime _⟩

/-- Exact `50` s extra waiting extension under the FIFO dwell update in `sec411TramSchedule`. -/
theorem sec411TramSchedule_extra_waiting :
    roadWaitingTime sec411TramSchedule 840 = 0 ∧
      (∀ t' ∈ Set.Ioc (840 : ℝ) 990, roadWaitingTime sec411TramSchedule t' = t' - 840) ∧
      tramDepartureDwell benchmarkTwoBerthStop sec411TramSchedule 990 = 100 + 50 ∧
      roadWaitingTime sec411TramSchedule 990 = 100 + 50 ∧
      roadWaitingTime sec411TramSchedule 940 = 50 + 50 := by
  have hclear : roadWaitingTime sec411TramSchedule 840 = 0 := by
    have h1 : (840 : ℝ) ∉ Set.Ioc 360 (360 + 150) := fun ⟨_, h⟩ ↦ by linarith
    have h2 : (840 : ℝ) ∉ Set.Ioc 410 (410 + 100) := fun ⟨_, h⟩ ↦ by linarith
    have h3 : (840 : ℝ) ∉ Set.Ioc (720 + 120) ((720 + 120) + 150) := fun ⟨h, _⟩ ↦ by linarith
    have h4 : (840 : ℝ) ∉ Set.Ioc 890 (890 + 100) := fun ⟨h, _⟩ ↦ by linarith
    rw [sec411TramSchedule_def, roadWaitingTime_cons, dwellUpdate_of_notMem_Ioc _ h1,
      roadWaitingTime_cons, dwellUpdate_of_notMem_Ioc _ h2, roadWaitingTime_cons,
      dwellUpdate_of_notMem_Ioc _ h3, roadWaitingTime_cons, dwellUpdate_of_notMem_Ioc _ h4,
      roadWaitingTime_nil]
  let tr3 : ScheduledTram :=
    { arrivalTime := 720 + 120, dwellDuration := 150, dwellDuration_nonneg := by norm_num }
  have hmem3 : tr3 ∈ sec411TramSchedule := by simp [sec411TramSchedule_def, tr3]
  have hclear3 : roadWaitingTime sec411TramSchedule tr3.arrivalTime = 0 := by
    simpa [tr3, show (720 : ℝ) + 120 = 840 by norm_num] using hclear
  have hIoc : ∀ t' ∈ Set.Ioc (840 : ℝ) 990, roadWaitingTime sec411TramSchedule t' = t' - 840 := by
    intro t' ht'
    have ht'' : t' ∈ Set.Ioc tr3.arrivalTime (tr3.arrivalTime + tr3.dwellDuration) := by
      simpa [tr3, show (720 : ℝ) + 120 = 840 by norm_num,
        show (840 : ℝ) + 150 = 990 by norm_num] using ht'
    simpa [tr3, show (720 : ℝ) + 120 = 840 by norm_num] using
      roadWaitingTime_eq_sub_of_mem_Ioc hmem3 hclear3 ht''
  have h990 : roadWaitingTime sec411TramSchedule 990 = 100 + 50 := by
    rw [hIoc 990 ⟨by norm_num, le_rfl⟩]; norm_num
  have h940 : roadWaitingTime sec411TramSchedule 940 = 50 + 50 := by
    rw [hIoc 940 ⟨by norm_num, by norm_num⟩]; norm_num
  have htram990 : tramDepartureDwell benchmarkTwoBerthStop sec411TramSchedule 990 = 100 + 50 := by
    rw [tramDepartureDwell_eq_max_roadWaitingTime, h990,
      show benchmarkTwoBerthStop.minHeadway = 10 from rfl]; norm_num
  exact ⟨hclear, hIoc, htram990, h990, h940⟩

/-- Exact road traffic blockage across `(840, 990]` under steady demand `1 / 5` veh/s. -/
theorem sec411TramSchedule_overlap_blockage :
    let τ₀ := tableOneTwoLaneLinkGeometry.length /
      (tableOneTwoLaneLinkGeometry.fd .road).freeFlowSpeed
    let C := LinkCurves.steadyFreeFlow (1 / 5) τ₀ (by norm_num)
      (tableOneTwoLaneLinkGeometry.freeFlowTravelTime_pos .road).le
    let sendRoad := generalSendingFlow tableOneTwoLaneLinkGeometry .road C
    let recvRoad := generalReceivingFlow tableOneTwoLaneLinkGeometry .road C
    (∀ t : ℝ, sendRoad t = C.outflow t) ∧
      ∀ t' ∈ Set.Ioc (840 : ℝ) 990,
        stopRoadTransfer benchmarkTwoBerthStop (roadWaitingTime sec411TramSchedule)
          sendRoad recvRoad C.outflow t' = (1 / 5) * (840 - 160 / 7) := by
  intro τ₀ C sendRoad recvRoad
  have hqs : (1 / 5 : ℝ) ≤ (tableOneTwoLaneLinkGeometry.fd .road).satFlow := by
    simp only [tableOneTwoLaneLinkGeometry_fd_road, tableOneTwoLaneRoadFD_satFlow]; norm_num
  have hsend_eq : ∀ t : ℝ, sendRoad t = C.outflow t := fun t ↦
    generalSendingFlow_steadyFreeFlow tableOneTwoLaneLinkGeometry .road (by norm_num) hqs t
  refine ⟨hsend_eq, ?_⟩
  let tr3 : ScheduledTram :=
    { arrivalTime := 720 + 120, dwellDuration := 150, dwellDuration_nonneg := by norm_num }
  have hmem3 : tr3 ∈ sec411TramSchedule := by simp [sec411TramSchedule_def, tr3]
  have hclear3 : roadWaitingTime sec411TramSchedule tr3.arrivalTime = 0 := by
    simpa [tr3, show (720 : ℝ) + 120 = 840 by norm_num] using sec411TramSchedule_extra_waiting.1
  have hτ₀_val : τ₀ = 160 / 7 := by
    simp only [τ₀, tableOneTwoLaneLinkGeometry_length, tableOneTwoLaneLinkGeometry_fd_road,
      tableOneTwoLaneRoadFD_freeFlowSpeed]; norm_num
  have hnode : min (sendRoad tr3.arrivalTime) (recvRoad tr3.arrivalTime) ≤
      C.outflow tr3.arrivalTime := by rw [hsend_eq tr3.arrivalTime]; exact min_le_left _ _
  have hrecv_ge : C.outflow tr3.arrivalTime ≤ recvRoad tr3.arrivalTime := by
    have htw : tableOneTwoLaneLinkGeometry.length /
        (tableOneTwoLaneLinkGeometry.fd .road).waveSpeed ≤ tr3.arrivalTime := by
      simp only [tableOneTwoLaneLinkGeometry_length, tableOneTwoLaneLinkGeometry_fd_road,
        tableOneTwoLaneRoadFD_waveSpeed, tr3]; norm_num
    rw [show recvRoad tr3.arrivalTime = generalReceivingFlow tableOneTwoLaneLinkGeometry .road C
        tr3.arrivalTime from rfl, generalReceivingFlow_of_le _ _ _ htw]
    simp only [C, LinkCurves.steadyFreeFlow_outflow, tr3, hτ₀_val,
      tableOneTwoLaneLinkGeometry_length, tableOneTwoLaneLinkGeometry_fd_road,
      tableOneTwoLaneRoadFD_waveSpeed, tableOneTwoLaneRoadFD_jamDensity]; norm_num
  intro t' ht'
  have ht'' : t' ∈ Set.Ioc tr3.arrivalTime (tr3.arrivalTime + tr3.dwellDuration) := by
    simpa [tr3, show (720 : ℝ) + 120 = 840 by norm_num,
      show (840 : ℝ) + 150 = 990 by norm_num] using ht'
  have hsub : 0 ≤ tr3.arrivalTime - roadWaitingTime sec411TramSchedule tr3.arrivalTime := by
    rw [hclear3, sub_zero]; dsimp [tr3]; norm_num
  rw [stopRoadTransfer_frozen_during_dwell benchmarkTwoBerthStop hmem3 hclear3 hnode ht'',
    stopRoadTransfer_of_sub_nonneg _ _ _ _ _ hsub, hclear3, sub_zero, mul_zero, add_zero,
    min_eq_left hnode, hsend_eq, min_eq_left hrecv_ge]
  simp only [C, LinkCurves.steadyFreeFlow_outflow, tr3, hτ₀_val]
  rw [max_eq_right (by norm_num : (0 : ℝ) ≤ (1 / 5) * (720 + 120 - 160 / 7))]; norm_num

/-- Berth-capacity comparison at `t = 890` s: single-berth caps at `3`, two-berth admits `4`. -/
theorem sec411TramSchedule_berth_comparison :
    let inLinkSend : ℝ → ℝ := fun t ↦ if t < 890 then 3 else 4
    let inLinkOutflow : ℝ → ℝ := fun _ ↦ 3
    let outLinkInflow : ℝ → ℝ := fun _ ↦ 2
    stopTramInLinkOutflow benchmarkSingleBerthStop inLinkSend inLinkOutflow outLinkInflow 890 =
        3 ∧
      stopTramInLinkOutflow benchmarkTwoBerthStop inLinkSend inLinkOutflow outLinkInflow 890 =
        4 := by
  intro inLinkSend inLinkOutflow outLinkInflow
  have hsingle : benchmarkSingleBerthStop.minHeadway = 10 := rfl
  have hsingle_cap : benchmarkSingleBerthStop.stopCapacity = 1 := rfl
  have htwo : benchmarkTwoBerthStop.minHeadway = 10 := rfl
  have htwo_cap : benchmarkTwoBerthStop.stopCapacity = 2 := rfl
  constructor
  · rw [stopTramInLinkOutflow_def,
      tramStopReceivingFlow_of_sub_nonneg _ _ _ (by rw [hsingle]; norm_num)]
    simp only [inLinkSend, inLinkOutflow, outLinkInflow, hsingle_cap, lt_irrefl, ↓reduceIte]
    norm_num
  · rw [stopTramInLinkOutflow_def,
      tramStopReceivingFlow_of_sub_nonneg _ _ _ (by rw [htwo]; norm_num)]
    simp only [inLinkSend, inLinkOutflow, outLinkInflow, htwo_cap, lt_irrefl, ↓reduceIte]
    norm_num


end Papers.arxiv_2607_07152
