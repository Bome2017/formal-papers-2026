module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huaning Liu, Gokce Dayanikli, "Modeling
   Epidemic Spread with Strategic Vaccination and Socialization: a Mean Field Game Analysis",
   arXiv:2604.22946, https://arxiv.org/abs/2604.22946. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.Caratheodory
public import Papers.arxiv_2604_22946.Defs

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Short-Time Bounds, Simplex Flow Space, and Sub-FBODE Primitives

Explicit a priori value bounds, short-time contraction and interior-socialization thresholds,
the complete simplex flow space `ℳ = C([0, T], Δ_E^K)`, and the Carathéodory Lipschitz primitives
(`nuSub`, `subFBODEValI`, `clampUnit`, `clampU`, `alphaOf`, `backRHS`, `aggOfFlow`) underlying the
sub-FBODE fixed-point operator with exogenously fixed vaccination switching times `t₁ : Fin K → ℝ`.

## Main declarations

All public declarations live in `namespace Papers.arxiv_2604_22946`:

- **Short-time parameters and bounds**: `subFBODEValueBound`, `subFBODEValueBound_pos`,
  `subFBODELipU`, `subFBODELipU_nonneg`, `subFBODEPertU`, `subFBODEPertU_nonneg`,
  `subFBODEContractionCoeff`, `subFBODEContractionCoeff_nonneg`, `subFBODEJumpLip`,
  `subFBODEJumpLip_nonneg`, `IsShortTimeContraction`, `IsShortTimePosAlpha`,
  `MultiPopSIR.withHorizon`, `exists_shortTime_bounds`.
- **Simplex flow space and primitives**: `SimplexFlowSpace`, `mem_simplexFlowSpace_iff`,
  `isClosed_simplexFlowSpace`, `completeSpace_simplexFlowSpace`, `nonempty_simplexFlowSpace`,
  `nuSub`, `nuSub_l1_dist_le`, `subFBODEValI`, `clampUnit`, `clampU`, `alphaOf`,
  `quad_clamp_le_guideline`, `backRHS`, `isCaratheodoryLipschitzOn_backRHS`, `aggOfFlow`.
- **A priori backward bounds and measurability**: `intervalIntegrable_abs_sub_nuSub`,
  `backwardSol_backRHS_nonneg`, `backwardSol_backRHS_le`, `aesm_aggOfFlow`.

## Source correspondence

Anchored to `main_bb_arxiv.tex` (`arXiv:2604.22946`):
- Section 2.3 and Appendix (`\label{lemma:sub_wellposedness}`, lines 424–427 & 783–861):
  `SimplexFlowSpace`, `subFBODEValueBound`, `subFBODEContractionCoeff`, `subFBODEValI`,
  `backRHS`, `aggOfFlow`, and `exists_shortTime_bounds`.
- Appendix (`\label{sec:appendix_sub_continuity}`, lines 863–1039): `nuSub_l1_dist_le`,
  `backRHS_abs_sub_z`, `backRHS_abs_sub_t₁`, `aggOfFlow_abs_sub_le`.

## Formalization Notes

None.
-/

open Filter MeasureTheory Set
open scoped BigOperators NNReal Topology

public section

namespace Papers.arxiv_2604_22946

/-! ### Explicit Short-Time Contraction and Positivity Bounds -/

section ShortTimeBounds

/-- Upper bound `G.maxAggregateBound ≤ 1` from `w(k, l) ≤ 1` and `∑ l, m^l = 1`. -/
theorem maxAggregateBound_le_one {K : ℕ} (G : MultiPopSIR K) : G.maxAggregateBound ≤ 1 := by
  let _ : Nonempty (Fin K) := G.nonempty_groups
  refine Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ ?_
  calc ∑ l, G.connectivity k l * G.groupMass l
    _ ≤ ∑ l, 1 * G.groupMass l := Finset.sum_le_sum fun l _ ↦
        mul_le_mul_of_nonneg_right (G.connectivity_mem_Icc k l).2 (G.groupMass_pos l).le
    _ = 1 := by simp [G.groupMass_sum]

/-- Explicit a priori value-function bound `Ū = T (c̄ + β̄ Z̄ c̄ T)` on `[0, G.horizon]`. -/
@[expose] noncomputable def subFBODEValueBound {K : ℕ} (G : MultiPopSIR K) : ℝ :=
  G.horizon *
    (G.maxCostCoeff + G.maxTransmissionRate * G.maxAggregateBound * G.maxCostCoeff * G.horizon)

/-- Unfolding lemma for `subFBODEValueBound`. -/
theorem subFBODEValueBound_def {K : ℕ} (G : MultiPopSIR K) :
    subFBODEValueBound G = G.horizon * (G.maxCostCoeff +
      G.maxTransmissionRate * G.maxAggregateBound * G.maxCostCoeff * G.horizon) := rfl

/-- Positivity of the a priori value bound `subFBODEValueBound G`. -/
theorem subFBODEValueBound_pos {K : ℕ} (G : MultiPopSIR K) : 0 < subFBODEValueBound G := by
  have := G.horizon_pos; have := G.maxCostCoeff_pos
  have := G.maxTransmissionRate_pos.le; have := G.maxAggregateBound_nonneg
  dsimp only [subFBODEValueBound]; positivity

/-- Lipschitz constant of the backward scalar HJB vector field in `u_S`. -/
@[expose] noncomputable def subFBODELipU {K : ℕ} (G : MultiPopSIR K) : ℝ :=
  let β := G.maxTransmissionRate; let Z := G.maxAggregateBound
  let U := subFBODEValueBound G; let cMax := G.maxCostCoeff; let cMin := G.minCostCoeff
  β * Z * (U * (β * Z / (2 * cMin)) + 1) + G.maxVaccineEfficacy + (cMax / cMin) * β * Z

/-- Nonnegativity of `subFBODELipU G`. -/
theorem subFBODELipU_nonneg {K : ℕ} (G : MultiPopSIR K) : 0 ≤ subFBODELipU G := by
  have := G.maxTransmissionRate_pos.le; have := G.maxAggregateBound_nonneg
  have := (subFBODEValueBound_pos G).le; have := G.maxCostCoeff_pos.le
  have := G.minCostCoeff_pos.le; have := G.maxVaccineEfficacy_pos.le
  dsimp only [subFBODELipU]; positivity

/-- Sensitivity constant of the backward scalar HJB vector field with respect to `Z`. -/
@[expose] noncomputable def subFBODEPertU {K : ℕ} (G : MultiPopSIR K) : ℝ :=
  let β := G.maxTransmissionRate; let Z := G.maxAggregateBound
  let U := subFBODEValueBound G; let cMax := G.maxCostCoeff; let cMin := G.minCostCoeff
  β * U * (Z * (β * U / (2 * cMin)) + 1) + (cMax / cMin) * β * U

/-- Nonnegativity of `subFBODEPertU G`. -/
theorem subFBODEPertU_nonneg {K : ℕ} (G : MultiPopSIR K) : 0 ≤ subFBODEPertU G := by
  have := G.maxTransmissionRate_pos.le; have := G.maxAggregateBound_nonneg
  have := (subFBODEValueBound_pos G).le; have := G.maxCostCoeff_pos.le
  have := G.minCostCoeff_pos.le; dsimp only [subFBODEPertU]; positivity

/-- Explicit contraction factor for the sub-FBODE fixed-point operator on `SimplexFlowSpace G`. -/
@[expose] noncomputable def subFBODEContractionCoeff {K : ℕ} (G : MultiPopSIR K) : ℝ :=
  let T := G.horizon; let β := G.maxTransmissionRate; let Z := G.maxAggregateBound
  let U := subFBODEValueBound G; let cMin := G.minCostCoeff
  T * (2 * β * Z *
    (1 + β * U / (2 * cMin) + (β * Z / (2 * cMin)) * T * subFBODEPertU G *
      Real.exp (subFBODELipU G * T)) * Real.exp (3 * G.maxDepartureRateBound * T))

/-- Unfolding lemma for `subFBODEContractionCoeff`. -/
theorem subFBODEContractionCoeff_def {K : ℕ} (G : MultiPopSIR K) :
    subFBODEContractionCoeff G = G.horizon * (2 * G.maxTransmissionRate * G.maxAggregateBound *
      (1 + G.maxTransmissionRate * subFBODEValueBound G / (2 * G.minCostCoeff) +
        (G.maxTransmissionRate * G.maxAggregateBound / (2 * G.minCostCoeff)) * G.horizon *
          subFBODEPertU G * Real.exp (subFBODELipU G * G.horizon)) *
      Real.exp (3 * G.maxDepartureRateBound * G.horizon)) := rfl

/-- Nonnegativity of `subFBODEContractionCoeff G`. -/
theorem subFBODEContractionCoeff_nonneg {K : ℕ} (G : MultiPopSIR K) :
    0 ≤ subFBODEContractionCoeff G := by
  have := G.horizon_pos.le; have := G.maxTransmissionRate_pos.le
  have := G.maxAggregateBound_nonneg; have := (subFBODEValueBound_pos G).le
  have := G.minCostCoeff_pos.le; have := subFBODEPertU_nonneg G
  dsimp only [subFBODEContractionCoeff]; positivity

/-- Explicit Lipschitz constant of `subFBODEFixedPtMap G · p` in the jump-time vector `t₁`. -/
@[expose] noncomputable def subFBODEJumpLip {K : ℕ} (G : MultiPopSIR K) : ℝ :=
  let T := G.horizon; let β := G.maxTransmissionRate; let Z := G.maxAggregateBound
  let cν := G.maxVaccineEfficacy * subFBODEValueBound G + G.maxCostCoeff
  (T * (2 * β * Z * ((β * Z / (2 * G.minCostCoeff)) * (cν * Real.exp (subFBODELipU G * T)))) +
    2 * G.maxVaccineEfficacy) * Real.exp (3 * G.maxDepartureRateBound * T)

/-- Unfolding lemma for `subFBODEJumpLip`. -/
theorem subFBODEJumpLip_def {K : ℕ} (G : MultiPopSIR K) :
    subFBODEJumpLip G =
      (G.horizon * (2 * G.maxTransmissionRate * G.maxAggregateBound *
          ((G.maxTransmissionRate * G.maxAggregateBound / (2 * G.minCostCoeff)) *
            ((G.maxVaccineEfficacy * subFBODEValueBound G + G.maxCostCoeff) *
              Real.exp (subFBODELipU G * G.horizon)))) +
        2 * G.maxVaccineEfficacy) * Real.exp (3 * G.maxDepartureRateBound * G.horizon) := rfl

/-- Nonnegativity of `subFBODEJumpLip G`. -/
theorem subFBODEJumpLip_nonneg {K : ℕ} (G : MultiPopSIR K) : 0 ≤ subFBODEJumpLip G := by
  have := G.horizon_pos.le; have := G.maxTransmissionRate_pos.le
  have := G.maxAggregateBound_nonneg; have := (subFBODEValueBound_pos G).le
  have := G.minCostCoeff_pos.le; have := G.maxVaccineEfficacy_pos.le
  have := G.maxCostCoeff_pos.le; dsimp only [subFBODEJumpLip]; positivity

/-- Explicit short-time contraction hypothesis ensuring `subFBODEContractionCoeff G < 1`. -/
@[expose] def IsShortTimeContraction {K : ℕ} (G : MultiPopSIR K) : Prop :=
  subFBODEContractionCoeff G < 1

/-- Unfolding characterization of `IsShortTimeContraction`. -/
theorem isShortTimeContraction_iff {K : ℕ} {G : MultiPopSIR K} :
    IsShortTimeContraction G ↔ subFBODEContractionCoeff G < 1 := Iff.rfl

/-- Explicit short-time positivity hypothesis ensuring `0 < unclampedOptAlpha` everywhere on
`[0, G.horizon]`. -/
@[expose] def IsShortTimePosAlpha {K : ℕ} (G : MultiPopSIR K) : Prop :=
  ∀ k : Fin K, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
    G.transmissionRate k * G.maxAggregateBound * (G.infectionCost k * G.horizon) /
      (2 * G.socialCost k) < G.guideline k .S t

/-- Unfolding characterization of `IsShortTimePosAlpha`. -/
theorem isShortTimePosAlpha_iff {K : ℕ} {G : MultiPopSIR K} :
    IsShortTimePosAlpha G ↔
      ∀ k : Fin K, ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
        G.transmissionRate k * G.maxAggregateBound * (G.infectionCost k * G.horizon) /
          (2 * G.socialCost k) < G.guideline k .S t := Iff.rfl

/-- Restricting the time horizon of a `MultiPopSIR K` game to `T ∈ (0, G.horizon]` while keeping
all other parameters fixed. -/
@[expose] def MultiPopSIR.withHorizon {K : ℕ} (G : MultiPopSIR K) {T : ℝ} (hT : 0 < T)
    (hTG : T ≤ G.horizon) : MultiPopSIR K where
  horizon := T
  horizon_pos := hT
  groupMass := G.groupMass
  groupMass_pos := G.groupMass_pos
  groupMass_sum := G.groupMass_sum
  transmissionRate := G.transmissionRate
  transmissionRate_pos := G.transmissionRate_pos
  vaccineEfficacy := G.vaccineEfficacy
  vaccineEfficacy_pos := G.vaccineEfficacy_pos
  recoveryRate := G.recoveryRate
  recoveryRate_pos := G.recoveryRate_pos
  socialCost := G.socialCost
  socialCost_pos := G.socialCost_pos
  vaccineCost := G.vaccineCost
  vaccineCost_pos := G.vaccineCost_pos
  infectionCost := G.infectionCost
  infectionCost_pos := G.infectionCost_pos
  connectivity := G.connectivity
  connectivity_mem_Icc := G.connectivity_mem_Icc
  guideline := G.guideline
  guideline_mem_Ioc := fun k e t ht ↦ G.guideline_mem_Ioc k e t ⟨ht.1, ht.2.trans hTG⟩
  guideline_continuousOn := fun k e ↦
    (G.guideline_continuousOn k e).mono (Set.Icc_subset_Icc_right hTG)
  initDist := G.initDist
  initDist_mem_simplex := G.initDist_mem_simplex

/-- Horizon field of `G.withHorizon`. -/
@[simp] theorem MultiPopSIR.withHorizon_horizon {K : ℕ} (G : MultiPopSIR K) {T : ℝ}
    (hT : 0 < T) (hTG : T ≤ G.horizon) : (G.withHorizon hT hTG).horizon = T := rfl

private lemma withHorizon_params {K : ℕ} (G : MultiPopSIR K) {T : ℝ} (hT : 0 < T)
    (hTG : T ≤ G.horizon) :
    (G.withHorizon hT hTG).maxTransmissionRate = G.maxTransmissionRate ∧
    (G.withHorizon hT hTG).maxAggregateBound = G.maxAggregateBound ∧
    (G.withHorizon hT hTG).maxVaccineEfficacy = G.maxVaccineEfficacy ∧
    (G.withHorizon hT hTG).maxRecoveryRate = G.maxRecoveryRate ∧
    (G.withHorizon hT hTG).maxCostCoeff = G.maxCostCoeff ∧
    (G.withHorizon hT hTG).minCostCoeff = G.minCostCoeff ∧
    (G.withHorizon hT hTG).maxDepartureRateBound = G.maxDepartureRateBound :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `ModelRegularity` is invariant under `MultiPopSIR.withHorizon`. -/
theorem modelRegularity_withHorizon_iff {K : ℕ} (G : MultiPopSIR K) {T : ℝ}
    (hT : 0 < T) (hTG : T ≤ G.horizon) :
    ModelRegularity (G.withHorizon hT hTG) ↔ ModelRegularity G := Iff.rfl

/-- Shrinking `G.horizon` below an explicit positive threshold satisfies `IsShortTimeContraction`,
`IsShortTimePosAlpha`, and the recovery-logarithm horizon bound whenever `c_ν^k < c_I^k`. -/
theorem exists_shortTime_bounds {K : ℕ} (G : MultiPopSIR K) :
    ∃ T₀ : ℝ, ∃ hT₀ : T₀ ∈ Set.Ioc (0 : ℝ) G.horizon,
      ∀ {T : ℝ} (hT : 0 < T) (hTT₀ : T ≤ T₀),
        let G' := G.withHorizon hT (hTT₀.trans hT₀.2)
        IsShortTimeContraction G' ∧ IsShortTimePosAlpha G' ∧
        (∀ k, G.vaccineCost k < G.infectionCost k →
          T < (1 / G.recoveryRate k) * Real.log (G.infectionCost k / G.vaccineCost k)) := by
  classical
  let _ : Nonempty (Fin K) := G.nonempty_groups
  let Tcap : ℝ := min G.horizon 1
  have hTcap_pos : 0 < Tcap := lt_min G.horizon_pos zero_lt_one
  have hTcap_le : Tcap ≤ G.horizon := min_le_left _ _
  let Gcap := G.withHorizon hTcap_pos hTcap_le
  have hβ := G.maxTransmissionRate_pos.le; have hZ := G.maxAggregateBound_nonneg
  have hcMax := G.maxCostCoeff_pos.le; have hcMin := G.minCostCoeff_pos.le
  have hUcap := (subFBODEValueBound_pos Gcap).le
  have hMucap := subFBODEPertU_nonneg Gcap; have hLucap := subFBODELipU_nonneg Gcap
  let C₀ : ℝ := 2 * G.maxTransmissionRate * G.maxAggregateBound *
    (1 + G.maxTransmissionRate * subFBODEValueBound Gcap / (2 * G.minCostCoeff) +
      (G.maxTransmissionRate * G.maxAggregateBound / (2 * G.minCostCoeff)) *
        Tcap * subFBODEPertU Gcap * Real.exp (subFBODELipU Gcap * Tcap)) *
    Real.exp (3 * G.maxDepartureRateBound * Tcap)
  have hC₀_nn : 0 ≤ C₀ := by positivity
  let Tcontr : ℝ := 1 / (2 * (C₀ + 1))
  have hminGuid : ∀ k : Fin K, ∃ m > 0,
      ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, m ≤ G.guideline k .S t := fun k ↦ by
    obtain ⟨tmin, htmin_mem, htmin⟩ := isCompact_Icc.exists_isMinOn
      ⟨0, Set.left_mem_Icc.mpr G.horizon_pos.le⟩ (G.guideline_continuousOn k .S)
    exact ⟨G.guideline k .S tmin, (G.guideline_mem_Ioc k .S tmin htmin_mem).1, fun t ht ↦ htmin ht⟩
  choose mGuid hmGuid_pos hmGuid_le using hminGuid
  let slopeAlpha : Fin K → ℝ := fun k ↦
    G.transmissionRate k * G.maxAggregateBound * G.infectionCost k / (2 * G.socialCost k)
  let Talpha_k : Fin K → ℝ := fun k ↦ mGuid k / (2 * (slopeAlpha k + 1))
  let Tlog_k : Fin K → ℝ := fun k ↦
    if G.vaccineCost k < G.infectionCost k then
      (1 / 2) * ((1 / G.recoveryRate k) * Real.log (G.infectionCost k / G.vaccineCost k))
    else Tcap
  have hslope_nn : ∀ k, 0 ≤ slopeAlpha k := fun k ↦
    div_nonneg (mul_nonneg (mul_nonneg (G.transmissionRate_pos k).le hZ)
      (G.infectionCost_pos k).le) (by linarith [G.socialCost_pos k])
  have hTalpha_pos : 0 < Finset.univ.inf' Finset.univ_nonempty Talpha_k :=
    (Finset.lt_inf'_iff _).mpr fun k _ ↦ by
      have := hmGuid_pos k; have := hslope_nn k; dsimp only [Talpha_k]; positivity
  have hTlog_pos : 0 < Finset.univ.inf' Finset.univ_nonempty Tlog_k :=
    (Finset.lt_inf'_iff _).mpr fun k _ ↦ by
      dsimp only [Tlog_k]; split_ifs with h
      · have := Real.log_pos ((one_lt_div (G.vaccineCost_pos k)).mpr h)
        have := one_div_pos.mpr (G.recoveryRate_pos k); positivity
      · exact hTcap_pos
  let T₀ : ℝ := min Tcap (min Tcontr (min (Finset.univ.inf' Finset.univ_nonempty Talpha_k)
    (Finset.univ.inf' Finset.univ_nonempty Tlog_k)))
  have hT₀_pos : 0 < T₀ := lt_min hTcap_pos (lt_min (by positivity) (lt_min hTalpha_pos hTlog_pos))
  refine ⟨T₀, ⟨hT₀_pos, (min_le_left _ _).trans hTcap_le⟩, fun {T} hT hTT₀ ↦ ?_⟩
  have hTTcap : T ≤ Tcap := hTT₀.trans (min_le_left _ _)
  have hTTcontr : T ≤ Tcontr := hTT₀.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hTTalpha : T ≤ Finset.univ.inf' Finset.univ_nonempty Talpha_k :=
    hTT₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hTTlog : T ≤ Finset.univ.inf' Finset.univ_nonempty Tlog_k :=
    hTT₀.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  let G' := G.withHorizon hT (hTT₀.trans ((min_le_left _ _).trans hTcap_le))
  obtain ⟨hpβ, hpZ, hpκ, hpγ, hpcX, hpcM, hpD⟩ := withHorizon_params G hT
    (hTT₀.trans ((min_le_left _ _).trans hTcap_le))
  obtain ⟨hcβ, hcZ, hcκ, hcγ, hccX, hccM, hcD⟩ := withHorizon_params G hTcap_pos hTcap_le
  have hU_le : subFBODEValueBound G' ≤ subFBODEValueBound Gcap := by
    dsimp only [subFBODEValueBound]
    rw [hpβ, hpZ, hpcX, hcβ, hcZ, hccX, MultiPopSIR.withHorizon_horizon,
      MultiPopSIR.withHorizon_horizon]
    gcongr
  have hLu_le : subFBODELipU G' ≤ subFBODELipU Gcap := by
    dsimp only [subFBODELipU]
    rw [hpβ, hpZ, hpκ, hpcX, hpcM, hcβ, hcZ, hcκ, hccX, hccM]; gcongr
  have hMu_le : subFBODEPertU G' ≤ subFBODEPertU Gcap := by
    have hU' := (subFBODEValueBound_pos G').le
    dsimp only [subFBODEPertU]
    rw [hpβ, hpZ, hpcX, hpcM, hcβ, hcZ, hccX, hccM]; gcongr
  refine ⟨?_, ?_, ?_⟩
  · change T * (2 * G'.maxTransmissionRate * G'.maxAggregateBound *
        (1 + G'.maxTransmissionRate * subFBODEValueBound G' / (2 * G'.minCostCoeff) +
          (G'.maxTransmissionRate * G'.maxAggregateBound / (2 * G'.minCostCoeff)) *
            T * subFBODEPertU G' * Real.exp (subFBODELipU G' * T)) *
        Real.exp (3 * G'.maxDepartureRateBound * T)) < 1
    rw [hpβ, hpZ, hpcM, hpD]
    have hLu' := subFBODELipU_nonneg G'; have hMu' := subFBODEPertU_nonneg G'
    have hLp : 0 ≤ 3 * G.maxDepartureRateBound := by linarith [G.maxDepartureRateBound_pos]
    have hcoeff_le : 2 * G.maxTransmissionRate * G.maxAggregateBound *
        (1 + G.maxTransmissionRate * subFBODEValueBound G' / (2 * G.minCostCoeff) +
          (G.maxTransmissionRate * G.maxAggregateBound / (2 * G.minCostCoeff)) *
            T * subFBODEPertU G' * Real.exp (subFBODELipU G' * T)) *
        Real.exp (3 * G.maxDepartureRateBound * T) ≤ C₀ := by
      dsimp only [C₀]; gcongr
    have hlt : Tcontr * C₀ < 1 := by
      dsimp only [Tcontr]; rw [one_div_mul_eq_div, div_lt_one (by linarith)]; linarith
    exact (mul_le_mul_of_nonneg_left hcoeff_le hT.le).trans_lt
      ((mul_le_mul_of_nonneg_right hTTcontr hC₀_nn).trans_lt hlt)
  · intro k t ht
    have hm_le := hmGuid_le k t ⟨ht.1, ht.2.trans (hTT₀.trans ((min_le_left _ _).trans hTcap_le))⟩
    have hT_le_k : T ≤ Talpha_k k := hTTalpha.trans (Finset.inf'_le Talpha_k (Finset.mem_univ k))
    have hlt2 : slopeAlpha k * Talpha_k k < mGuid k := by
      dsimp only [Talpha_k]; rw [mul_div_assoc', div_lt_iff₀ (by linarith [hslope_nn k])]
      nlinarith [hmGuid_pos k, hslope_nn k]
    have hlt := ((mul_le_mul_of_nonneg_left hT_le_k (hslope_nn k)).trans_lt hlt2).trans_le hm_le
    dsimp only [slopeAlpha] at hlt
    change G.transmissionRate k * G.maxAggregateBound * (G.infectionCost k * T) /
      (2 * G.socialCost k) < G.guideline k .S t
    linarith [show G.transmissionRate k * G.maxAggregateBound * (G.infectionCost k * T) /
        (2 * G.socialCost k) =
      G.transmissionRate k * G.maxAggregateBound * G.infectionCost k / (2 * G.socialCost k) * T by
      ring]
  · intro k hk
    have hT_le_k : T ≤ Tlog_k k := hTTlog.trans (Finset.inf'_le Tlog_k (Finset.mem_univ k))
    dsimp only [Tlog_k] at hT_le_k; rw [ite_eq_left hk] at hT_le_k
    have hpos : 0 < (1 / G.recoveryRate k) * Real.log (G.infectionCost k / G.vaccineCost k) :=
      mul_pos (one_div_pos.mpr (G.recoveryRate_pos k))
        (Real.log_pos ((one_lt_div (G.vaccineCost_pos k)).mpr hk))
    linarith

end ShortTimeBounds

/-! ### Simplex Flow Space and Primitive Functions -/

section SimplexAndPrimitives

/-- Complete metric space `ℳ = C([0, T], Δ_E^K)` of continuous simplex-valued state flows across
all `K` population groups. -/
@[expose] def SimplexFlowSpace {K : ℕ} (G : MultiPopSIR K) :
    Set C(Set.Icc (0 : ℝ) G.horizon, Fin K → EuclideanSpace ℝ EpidemicState) :=
  {p | ∀ t k, p t k ∈ epidemicSimplex}

/-- Membership characterization for `SimplexFlowSpace G`. -/
theorem mem_simplexFlowSpace_iff {K : ℕ} {G : MultiPopSIR K}
    {p : C(Set.Icc (0 : ℝ) G.horizon, Fin K → EuclideanSpace ℝ EpidemicState)} :
    p ∈ SimplexFlowSpace G ↔ ∀ t k, p t k ∈ epidemicSimplex := Iff.rfl

/-- `SimplexFlowSpace G` is closed inside `C([0, G.horizon], Fin K → ℝ^E)`. -/
theorem isClosed_simplexFlowSpace {K : ℕ} (G : MultiPopSIR K) :
    IsClosed (SimplexFlowSpace G) := by
  have heq : SimplexFlowSpace G =
      ⋂ t : Set.Icc (0 : ℝ) G.horizon, ⋂ k : Fin K,
        (fun p : C(Set.Icc (0 : ℝ) G.horizon, Fin K → EuclideanSpace ℝ EpidemicState) ↦ p t k) ⁻¹'
          epidemicSimplex := by ext p; simp [mem_simplexFlowSpace_iff]
  rw [heq]
  exact isClosed_iInter fun t ↦ isClosed_iInter fun k ↦
    (ODE.isClosed_massSimplex EpidemicState 1).preimage
      ((continuous_apply k).comp (continuous_eval_const t))

/-- Completeness of `SimplexFlowSpace G` as a closed subset of a complete metric space. -/
instance completeSpace_simplexFlowSpace {K : ℕ} (G : MultiPopSIR K) :
    CompleteSpace (SimplexFlowSpace G) :=
  (isClosed_simplexFlowSpace G).completeSpace_coe

/-- Nonemptiness of `SimplexFlowSpace G`, witnessed by the constant initial distribution flow. -/
instance nonempty_simplexFlowSpace {K : ℕ} (G : MultiPopSIR K) :
    Nonempty (SimplexFlowSpace G) :=
  ⟨⟨ContinuousMap.const _ G.initDist, fun _ k ↦ G.initDist_mem_simplex k⟩⟩

/-- Exogenous indicator vaccination control `ν̃_t^k = 1_{t < t₁^k}` of the sub-FBODE. -/
@[expose] noncomputable def nuSub {K : ℕ} (t₁ : Fin K → ℝ) (k : Fin K) (t : ℝ) : ℝ :=
  if t < t₁ k then 1 else 0

/-- Evaluation lemma for `nuSub`. -/
theorem nuSub_apply {K : ℕ} (t₁ : Fin K → ℝ) (k : Fin K) (t : ℝ) :
    nuSub t₁ k t = if t < t₁ k then 1 else 0 := rfl

/-- Measurability of `t ↦ nuSub t₁ k t`. -/
theorem measurable_nuSub {K : ℕ} (t₁ : Fin K → ℝ) (k : Fin K) : Measurable (nuSub t₁ k) :=
  Measurable.ite measurableSet_Iio measurable_const measurable_const

/-- Pointwise `[0, 1]`-boundedness of `nuSub t₁ k`. -/
theorem nuSub_mem_Icc {K : ℕ} (t₁ : Fin K → ℝ) (k : Fin K) (t : ℝ) :
    nuSub t₁ k t ∈ Set.Icc (0 : ℝ) 1 := by
  dsimp only [nuSub]; split_ifs <;> norm_num

private lemma indicator_lt_l1_dist_le_of_le {T a b : ℝ} (hT : 0 ≤ T) (hab : a ≤ b) :
    (∫ s in (0 : ℝ)..T, |(if s < a then (1 : ℝ) else 0) - (if s < b then 1 else 0)|) ≤ b - a := by
  have heq : (fun s : ℝ ↦ |(if s < a then (1 : ℝ) else 0) - (if s < b then 1 else 0)|) =
      (Set.Ico a b).indicator (fun _ ↦ (1 : ℝ)) := by
    ext s; by_cases h1 : s < a
    · have hnot : s ∉ Set.Ico a b := fun h ↦ not_lt.mpr h.1 h1
      simp [h1, h1.trans_le hab, hnot]
    · push Not at h1; by_cases h2 : s < b
      · simp [not_lt.mpr h1, h2, show s ∈ Set.Ico a b from ⟨h1, h2⟩]
      · simp [not_lt.mpr h1, h2, show s ∉ Set.Ico a b from fun h ↦ h2 h.2]
  rw [heq, intervalIntegral.integral_of_le hT]
  have hint : Integrable ((Set.Ico a b).indicator (fun _ : ℝ ↦ (1 : ℝ))) volume :=
    (integrableOn_const (hs := measure_Ico_lt_top.ne)).integrable_indicator measurableSet_Ico
  have hle : (∫ s in Set.Ioc 0 T, (Set.Ico a b).indicator (fun _ ↦ (1 : ℝ)) s) ≤
      ∫ s : ℝ, (Set.Ico a b).indicator (fun _ ↦ (1 : ℝ)) s :=
    setIntegral_le_integral hint
      (Eventually.of_forall fun s ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) s)
  have hvol : (∫ s : ℝ, (Set.Ico a b).indicator (fun _ ↦ (1 : ℝ)) s) = b - a := by
    rw [integral_indicator_const _ measurableSet_Ico, smul_eq_mul, mul_one,
      Measure.real_def, Real.volume_Ico, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  linarith

/-- $L^1$ stability of threshold indicator controls over `[0, G.horizon]`:
`∫_0^T |1_{s < a} - 1_{s < b}| ds ≤ |a - b|`. -/
theorem nuSub_l1_dist_le {K : ℕ} (G : MultiPopSIR K) (a b : ℝ) :
    (∫ s in (0 : ℝ)..G.horizon, |(if s < a then (1 : ℝ) else 0) - (if s < b then 1 else 0)|) ≤
      |a - b| := by
  rcases le_total a b with hab | hba
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)]
    exact indicator_lt_l1_dist_le_of_le G.horizon_pos.le hab
  · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
    simpa only [abs_sub_comm] using indicator_lt_l1_dist_le_of_le G.horizon_pos.le hba

/-- Interval integrability of `|nuSub t₁ k - nuSub t₂ k|` on `[0, G.horizon]`. -/
theorem intervalIntegrable_abs_sub_nuSub {K : ℕ} (G : MultiPopSIR K) (t₁ t₂ : Fin K → ℝ)
    (k : Fin K) :
    IntervalIntegrable (fun s ↦ |nuSub t₁ k s - nuSub t₂ k s|) volume 0 G.horizon := by
  refine (intervalIntegrable_iff_integrableOn_Icc_of_le G.horizon_pos.le).mpr ?_
  refine (integrableOn_const (C := (2 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
    (((measurable_nuSub t₁ k).sub (measurable_nuSub t₂ k)).norm.aestronglyMeasurable) ?_
  filter_upwards with r
  have h1 := nuSub_mem_Icc t₁ k r; have h2 := nuSub_mem_Icc t₂ k r
  rw [Real.norm_eq_abs, abs_abs]
  exact abs_le.mpr ⟨by linarith [h1.1, h2.2], by linarith [h1.2, h2.1]⟩

/-- Closed-form infected value function `u_t^k(I) = (c_I^k / γ^k) (1 - e^{-γ^k (T - t)})`. -/
@[expose] noncomputable def subFBODEValI {K : ℕ} (G : MultiPopSIR K) (k : Fin K) (t : ℝ) : ℝ :=
  (G.infectionCost k / G.recoveryRate k) *
    (1 - Real.exp (-G.recoveryRate k * (G.horizon - t)))

/-- Evaluation lemma for `subFBODEValI`. -/
theorem subFBODEValI_apply {K : ℕ} (G : MultiPopSIR K) (k : Fin K) (t : ℝ) :
    subFBODEValI G k t = (G.infectionCost k / G.recoveryRate k) *
      (1 - Real.exp (-G.recoveryRate k * (G.horizon - t))) := rfl

/-- Terminal boundary condition `subFBODEValI G k G.horizon = 0`. -/
theorem subFBODEValI_terminal {K : ℕ} (G : MultiPopSIR K) (k : Fin K) :
    subFBODEValI G k G.horizon = 0 := by simp [subFBODEValI]

/-- Nonnegativity of `subFBODEValI G k t` for `t ≤ G.horizon`. -/
theorem subFBODEValI_nonneg {K : ℕ} (G : MultiPopSIR K) (k : Fin K) {t : ℝ}
    (ht : t ≤ G.horizon) : 0 ≤ subFBODEValI G k t :=
  mul_nonneg (div_nonneg (G.infectionCost_pos k).le (G.recoveryRate_pos k).le)
    (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (G.recoveryRate_pos k).le) (sub_nonneg.mpr ht))))

/-- Linear upper bound `subFBODEValI G k t ≤ c_I^k * T` on `[0, G.horizon]`. -/
theorem subFBODEValI_le {K : ℕ} (G : MultiPopSIR K) (k : Fin K) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) G.horizon) :
    subFBODEValI G k t ≤ G.infectionCost k * G.horizon := by
  have hγ := G.recoveryRate_pos k; have hc := G.infectionCost_pos k
  have hexp : 1 - Real.exp (-G.recoveryRate k * (G.horizon - t)) ≤
      G.recoveryRate k * (G.horizon - t) := by
    linarith [Real.add_one_le_exp (-G.recoveryRate k * (G.horizon - t))]
  have h2 := mul_le_mul_of_nonneg_left hexp (div_nonneg hc.le hγ.le)
  have h3 : (G.infectionCost k / G.recoveryRate k) * (G.recoveryRate k * (G.horizon - t)) =
      G.infectionCost k * (G.horizon - t) := by field_simp [hγ.ne']
  exact h2.trans (h3.symm ▸ mul_le_mul_of_nonneg_left (sub_le_self _ ht.1) hc.le)

/-- Uniform bound `subFBODEValI G k t ≤ subFBODEValueBound G` on `[0, G.horizon]`. -/
theorem subFBODEValI_le_valueBound {K : ℕ} (G : MultiPopSIR K) (k : Fin K) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) G.horizon) :
    subFBODEValI G k t ≤ subFBODEValueBound G := by
  refine (subFBODEValI_le G k ht).trans ?_
  have := G.infectionCost_le_maxCostCoeff k; have := G.horizon_pos.le
  have := G.maxTransmissionRate_pos.le; have := G.maxAggregateBound_nonneg
  have := G.maxCostCoeff_pos.le
  have : 0 ≤ G.maxTransmissionRate * G.maxAggregateBound * G.maxCostCoeff * G.horizon := by
    positivity
  dsimp only [subFBODEValueBound]; nlinarith

/-- Derivative of `subFBODEValI G k` solving the infected HJB equation. -/
theorem hasDerivAt_subFBODEValI {K : ℕ} (G : MultiPopSIR K) (k : Fin K) (t : ℝ) :
    HasDerivAt (subFBODEValI G k)
      (G.recoveryRate k * (subFBODEValI G k t - 0) - G.infectionCost k) t := by
  have hlin : HasDerivAt (fun s : ℝ ↦ -G.recoveryRate k * (G.horizon - s))
      (G.recoveryRate k) t := by
    have h1 : HasDerivAt (fun s : ℝ ↦ G.horizon - s) (-1) t := by
      simpa only [zero_sub] using (hasDerivAt_id' t).const_sub G.horizon
    simpa only [mul_neg_one, neg_neg] using h1.const_mul (-G.recoveryRate k)
  refine (((hasDerivAt_const t (1 : ℝ)).sub hlin.exp).const_mul
    (G.infectionCost k / G.recoveryRate k)).congr_deriv ?_
  have hγ := (G.recoveryRate_pos k).ne'; dsimp only [subFBODEValI]; field_simp [hγ]; ring

/-- Continuity of `subFBODEValI G k`. -/
theorem continuous_subFBODEValI {K : ℕ} (G : MultiPopSIR K) (k : Fin K) :
    Continuous (subFBODEValI G k) :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_subFBODEValI G k t).continuousAt

/-- Absolute continuity of `subFBODEValI G k` on `[0, G.horizon]`. -/
theorem ac_subFBODEValI {K : ℕ} (G : MultiPopSIR K) (k : Fin K) :
    AbsolutelyContinuousOnInterval (subFBODEValI G k) 0 G.horizon :=
  (ContDiff.mul contDiff_const (ContDiff.sub contDiff_const (ContDiff.exp
    (ContDiff.mul contDiff_const (ContDiff.sub contDiff_const contDiff_id))))).contDiffOn
    |>.absolutelyContinuousOnInterval

/-- Projection onto the unit interval `[0, 1]`. -/
@[expose] noncomputable def clampUnit (x : ℝ) : ℝ := (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ)

/-- Evaluation lemma for `clampUnit`. -/
theorem clampUnit_apply (x : ℝ) : clampUnit x = (Set.projIcc (0 : ℝ) 1 zero_le_one x : ℝ) := rfl

/-- `clampUnit x` always belongs to `[0, 1]`. -/
theorem clampUnit_mem_Icc (x : ℝ) : clampUnit x ∈ Set.Icc (0 : ℝ) 1 :=
  (Set.projIcc 0 1 zero_le_one x).2

/-- `clampUnit` is 1-Lipschitz. -/
theorem lipschitzWith_one_clampUnit : LipschitzWith 1 clampUnit :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [NNReal.coe_one, one_mul, clampUnit, Subtype.dist_eq] using
      (LipschitzWith.projIcc zero_le_one).dist_le_mul x y

/-- Projection onto the a priori value interval `[0, subFBODEValueBound G]`. -/
@[expose] noncomputable def clampU {K : ℕ} (G : MultiPopSIR K) (x : ℝ) : ℝ :=
  (Set.projIcc (0 : ℝ) (subFBODEValueBound G) (subFBODEValueBound_pos G).le x : ℝ)

/-- `clampU G x` always belongs to `[0, subFBODEValueBound G]`. -/
theorem clampU_mem_Icc {K : ℕ} (G : MultiPopSIR K) (x : ℝ) :
    clampU G x ∈ Set.Icc (0 : ℝ) (subFBODEValueBound G) :=
  (Set.projIcc 0 (subFBODEValueBound G) (subFBODEValueBound_pos G).le x).2

/-- `clampU G x = x` whenever `x ∈ [0, subFBODEValueBound G]`. -/
theorem clampU_eq_self {K : ℕ} (G : MultiPopSIR K) {x : ℝ}
    (hx : x ∈ Set.Icc (0 : ℝ) (subFBODEValueBound G)) : clampU G x = x :=
  congrArg Subtype.val (Set.projIcc_of_mem (subFBODEValueBound_pos G).le hx)

/-- `clampU G x = 0` whenever `x ≤ 0`. -/
theorem clampU_eq_zero_of_nonpos {K : ℕ} (G : MultiPopSIR K) {x : ℝ} (hx : x ≤ 0) :
    clampU G x = 0 :=
  congrArg Subtype.val (Set.projIcc_of_le_left (subFBODEValueBound_pos G).le hx)

/-- `clampU G` is 1-Lipschitz. -/
theorem lipschitzWith_one_clampU {K : ℕ} (G : MultiPopSIR K) : LipschitzWith 1 (clampU G) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    simpa only [NNReal.coe_one, one_mul, clampU, Subtype.dist_eq] using
      (LipschitzWith.projIcc (subFBODEValueBound_pos G).le).dist_le_mul x y

/-- Clamped optimal susceptible socialization feedback as a function of `(z, t, x)` with `x`
clamped to `[0, subFBODEValueBound G]`. -/
@[expose] noncomputable def alphaOf {K : ℕ} (G : MultiPopSIR K) (k : Fin K) (z : ℝ → ℝ)
    (t x : ℝ) : ℝ :=
  clampUnit (G.guideline k .S t +
    G.transmissionRate k * z t * (clampU G x - subFBODEValI G k t) / (2 * G.socialCost k))

/-- Evaluation lemma for `alphaOf`. -/
theorem alphaOf_apply {K : ℕ} (G : MultiPopSIR K) (k : Fin K) (z : ℝ → ℝ) (t x : ℝ) :
    alphaOf G k z t x = clampUnit (G.guideline k .S t +
      G.transmissionRate k * z t * (clampU G x - subFBODEValI G k t) / (2 * G.socialCost k)) :=
  rfl

/-- `alphaOf G k z t x` lies in `[0, 1]`. -/
theorem alphaOf_mem_Icc {K : ℕ} (G : MultiPopSIR K) (k : Fin K) (z : ℝ → ℝ) (t x : ℝ) :
    alphaOf G k z t x ∈ Set.Icc (0 : ℝ) 1 := clampUnit_mem_Icc _

/-- Lipschitz bound of `alphaOf G k z t ·` in the value argument `x`. -/
theorem alphaOf_abs_sub_x {K : ℕ} (G : MultiPopSIR K) (k : Fin K) {z : ℝ → ℝ}
    {t : ℝ} (hz : z t ∈ Set.Icc (0 : ℝ) G.maxAggregateBound) (x y : ℝ) :
    |alphaOf G k z t x - alphaOf G k z t y| ≤
      (G.maxTransmissionRate * G.maxAggregateBound / (2 * G.minCostCoeff)) * |x - y| := by
  have hd := lipschitzWith_one_clampUnit.dist_le_mul
    (G.guideline k .S t +
      G.transmissionRate k * z t * (clampU G x - subFBODEValI G k t) / (2 * G.socialCost k))
    (G.guideline k .S t +
      G.transmissionRate k * z t * (clampU G y - subFBODEValI G k t) / (2 * G.socialCost k))
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at hd
  have h1 : |alphaOf G k z t x - alphaOf G k z t y| ≤
      |G.transmissionRate k * z t / (2 * G.socialCost k)| * |clampU G x - clampU G y| :=
    (hd.trans_eq (congrArg abs (by ring))).trans_eq (abs_mul _ _)
  have hcoef_le : G.transmissionRate k * z t / (2 * G.socialCost k) ≤
      G.maxTransmissionRate * G.maxAggregateBound / (2 * G.minCostCoeff) :=
    div_le_div₀ (mul_nonneg G.maxTransmissionRate_pos.le G.maxAggregateBound_nonneg)
      (mul_le_mul (G.transmissionRate_le_max k) hz.2 hz.1 G.maxTransmissionRate_pos.le)
      (by linarith [G.minCostCoeff_pos])
      (mul_le_mul_of_nonneg_left (G.minCostCoeff_le_socialCost k) zero_le_two)
  have hclamp : |clampU G x - clampU G y| ≤ |x - y| := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
      (lipschitzWith_one_clampU G).dist_le_mul x y
  refine h1.trans ?_
  rw [abs_of_nonneg (div_nonneg (mul_nonneg (G.transmissionRate_pos k).le hz.1)
    (by linarith [G.socialCost_pos k]))]
  exact mul_le_mul hcoef_le hclamp (abs_nonneg _)
    (div_nonneg (mul_nonneg G.maxTransmissionRate_pos.le G.maxAggregateBound_nonneg)
      (by linarith [G.minCostCoeff_pos]))

/-- Lipschitz bound of `alphaOf G k · t x` in the aggregate value `z t`. -/
theorem alphaOf_abs_sub_z {K : ℕ} (G : MultiPopSIR K) (k : Fin K) {z₁ z₂ : ℝ → ℝ}
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) G.horizon) (x : ℝ) :
    |alphaOf G k z₁ t x - alphaOf G k z₂ t x| ≤
      (G.maxTransmissionRate * subFBODEValueBound G / (2 * G.minCostCoeff)) * |z₁ t - z₂ t| := by
  have hd := lipschitzWith_one_clampUnit.dist_le_mul
    (G.guideline k .S t +
      G.transmissionRate k * z₁ t * (clampU G x - subFBODEValI G k t) / (2 * G.socialCost k))
    (G.guideline k .S t +
      G.transmissionRate k * z₂ t * (clampU G x - subFBODEValI G k t) / (2 * G.socialCost k))
  rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at hd
  have h1 : |alphaOf G k z₁ t x - alphaOf G k z₂ t x| ≤
      |G.transmissionRate k * (clampU G x - subFBODEValI G k t) / (2 * G.socialCost k)| *
        |z₁ t - z₂ t| := (hd.trans_eq (congrArg abs (by ring))).trans_eq (abs_mul _ _)
  have hcx := clampU_mem_Icc G x
  have hU_abs : |clampU G x - subFBODEValI G k t| ≤ subFBODEValueBound G :=
    abs_le.mpr ⟨by linarith [hcx.1, subFBODEValI_le_valueBound G k ht],
      by linarith [hcx.2, subFBODEValI_nonneg G k ht.2]⟩
  have hcoef_le :
      |G.transmissionRate k * (clampU G x - subFBODEValI G k t) / (2 * G.socialCost k)| ≤
        G.maxTransmissionRate * subFBODEValueBound G / (2 * G.minCostCoeff) := by
    rw [abs_div, abs_mul, abs_of_pos (G.transmissionRate_pos k),
      abs_of_pos (mul_pos two_pos (G.socialCost_pos k))]
    exact div_le_div₀ (mul_nonneg G.maxTransmissionRate_pos.le (subFBODEValueBound_pos G).le)
      (mul_le_mul (G.transmissionRate_le_max k) hU_abs (abs_nonneg _) G.maxTransmissionRate_pos.le)
      (by linarith [G.minCostCoeff_pos])
      (mul_le_mul_of_nonneg_left (G.minCostCoeff_le_socialCost k) zero_le_two)
  exact h1.trans (mul_le_mul_of_nonneg_right hcoef_le (abs_nonneg _))

private lemma social_sq_sub_le {K : ℕ} (G : MultiPopSIR K) (k : Fin K) {t : ℝ}
    (ht : t ∈ Set.Icc (0 : ℝ) G.horizon) {α₁ α₂ : ℝ}
    (hα₁ : α₁ ∈ Set.Icc (0 : ℝ) 1) (hα₂ : α₂ ∈ Set.Icc (0 : ℝ) 1) :
    |G.socialCost k * (G.guideline k .S t - α₁) ^ 2 -
      G.socialCost k * (G.guideline k .S t - α₂) ^ 2| ≤ 2 * G.maxCostCoeff * |α₁ - α₂| := by
  have hlam := G.guideline_mem_Ioc k .S t ht
  have hlam_abs : |2 * G.guideline k .S t - α₁ - α₂| ≤ 2 :=
    abs_le.mpr ⟨by linarith [hlam.1, hα₁.2, hα₂.2], by linarith [hlam.2, hα₁.1, hα₂.1]⟩
  rw [show G.socialCost k * (G.guideline k .S t - α₁) ^ 2 -
      G.socialCost k * (G.guideline k .S t - α₂) ^ 2 =
      G.socialCost k * (2 * G.guideline k .S t - α₁ - α₂) * (α₂ - α₁) by ring,
    abs_mul, abs_mul, abs_of_pos (G.socialCost_pos k), abs_sub_comm α₂ α₁]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  linarith [mul_le_mul_of_nonneg_left hlam_abs (G.socialCost_pos k).le,
    G.socialCost_le_maxCostCoeff k]

/-- Optimality comparison of the clamped quadratic minimizer `clampUnit (lam - b / (2a))`
against the feasible benchmark `lam ∈ [0, 1]`. -/
theorem quad_clamp_le_guideline {a b lam : ℝ} (ha : 0 < a) (hlam : lam ∈ Set.Icc (0 : ℝ) 1) :
    let α := clampUnit (lam - b / (2 * a))
    a * (lam - α) ^ 2 + b * α ≤ b * lam := by
  intro α; set x₀ := lam - b / (2 * a)
  have hb : b = 2 * a * (lam - x₀) := by dsimp only [x₀]; field_simp [ha.ne']; ring
  have habs : |α - x₀| ≤ |lam - x₀| := by
    dsimp only [α, clampUnit]
    rcases le_or_gt x₀ 0 with hx0 | hx0
    · rw [Set.projIcc_of_le_left zero_le_one hx0,
        abs_of_nonneg (by linarith), abs_of_nonneg (by linarith [hlam.1])]; linarith [hlam.1]
    · rcases le_or_gt x₀ 1 with hx1 | hx1
      · rw [Set.projIcc_of_mem zero_le_one ⟨hx0.le, hx1⟩, sub_self, abs_zero]
        exact abs_nonneg _
      · rw [Set.projIcc_of_right_le zero_le_one hx1.le,
          abs_of_nonpos (by linarith), abs_of_nonpos (by linarith [hlam.2])]; linarith [hlam.2]
  have hsq : (α - x₀) ^ 2 ≤ (lam - x₀) ^ 2 := by
    rw [← sq_abs (α - x₀), ← sq_abs (lam - x₀)]
    nlinarith [abs_nonneg (α - x₀), abs_nonneg (lam - x₀)]
  have hid : a * (lam - α) ^ 2 + b * α - b * lam = a * ((α - x₀) ^ 2 - (lam - x₀) ^ 2) := by
    rw [hb]; ring
  nlinarith

/-- Clamped scalar backward HJB right-hand side for `u_t^k(S)` with fixed jump time `t₁`. -/
@[expose] noncomputable def backRHS {K : ℕ} (G : MultiPopSIR K) (k : Fin K) (t₁ : Fin K → ℝ)
    (z : ℝ → ℝ) (t x : ℝ) : ℝ :=
  G.transmissionRate k * alphaOf G k z t x * z t * (clampU G x - subFBODEValI G k t) +
    G.vaccineEfficacy k * nuSub t₁ k t * clampU G x -
    G.socialCost k * (G.guideline k .S t - alphaOf G k z t x) ^ 2 -
    G.vaccineCost k * nuSub t₁ k t

/-- Evaluation lemma for `backRHS`. -/
theorem backRHS_apply {K : ℕ} (G : MultiPopSIR K) (k : Fin K) (t₁ : Fin K → ℝ)
    (z : ℝ → ℝ) (t x : ℝ) :
    backRHS G k t₁ z t x =
      G.transmissionRate k * alphaOf G k z t x * z t * (clampU G x - subFBODEValI G k t) +
        G.vaccineEfficacy k * nuSub t₁ k t * clampU G x -
        G.socialCost k * (G.guideline k .S t - alphaOf G k z t x) ^ 2 -
        G.vaccineCost k * nuSub t₁ k t := rfl

/-- Lipschitz bound of `backRHS G k t₁ z t` in the state argument `x`. -/
theorem backRHS_lipschitz_x {K : ℕ} (G : MultiPopSIR K) (k : Fin K) (t₁ : Fin K → ℝ)
    {z : ℝ → ℝ} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) G.horizon)
    (hz : z t ∈ Set.Icc (0 : ℝ) G.maxAggregateBound) (x y : ℝ) :
    ‖backRHS G k t₁ z t x - backRHS G k t₁ z t y‖ ≤ subFBODELipU G * ‖x - y‖ := by
  rw [Real.norm_eq_abs, Real.norm_eq_abs]
  set β := G.maxTransmissionRate; set Z := G.maxAggregateBound
  set U := subFBODEValueBound G; set cMin := G.minCostCoeff
  set αx := alphaOf G k z t x; set αy := alphaOf G k z t y
  set ux := clampU G x; set uy := clampU G y; set uI := subFBODEValI G k t
  have hαx := alphaOf_mem_Icc G k z t x; have hαy := alphaOf_mem_Icc G k z t y
  have hux := clampU_mem_Icc G x; have hν := nuSub_mem_Icc t₁ k t
  have hux_abs : |ux - uI| ≤ U :=
    abs_le.mpr ⟨by linarith [hux.1, subFBODEValI_le_valueBound G k ht],
      by linarith [hux.2, subFBODEValI_nonneg G k ht.2]⟩
  have hα_diff := alphaOf_abs_sub_x G k hz x y
  have hu_diff : |ux - uy| ≤ |x - y| := by
    simpa only [Real.dist_eq, NNReal.coe_one, one_mul] using
      (lipschitzWith_one_clampU G).dist_le_mul x y
  have ht1 : |G.transmissionRate k * z t * ((αx - αy) * (ux - uI) + αy * (ux - uy))| ≤
      β * Z * (U * (β * Z / (2 * cMin)) + 1) * |x - y| := by
    rw [abs_mul, abs_mul, abs_of_pos (G.transmissionRate_pos k), abs_of_nonneg hz.1]
    have hmul1 : |αx - αy| * |ux - uI| ≤ ((β * Z / (2 * cMin)) * |x - y|) * U :=
      mul_le_mul hα_diff hux_abs (abs_nonneg _) (mul_nonneg (div_nonneg
        (mul_nonneg G.maxTransmissionRate_pos.le G.maxAggregateBound_nonneg)
        (by linarith [G.minCostCoeff_pos])) (abs_nonneg _))
    have hmul2 : |αy| * |ux - uy| ≤ 1 * |x - y| :=
      mul_le_mul (by rw [abs_of_nonneg hαy.1]; exact hαy.2) hu_diff (abs_nonneg _) zero_le_one
    have hinner : |(αx - αy) * (ux - uI) + αy * (ux - uy)| ≤
        (U * (β * Z / (2 * cMin)) + 1) * |x - y| :=
      ((abs_add_le _ _).trans (by rw [abs_mul, abs_mul])).trans
        ((add_le_add hmul1 hmul2).trans_eq (by ring))
    have hβz := mul_le_mul (G.transmissionRate_le_max k) hz.2 hz.1 G.maxTransmissionRate_pos.le
    exact (mul_le_mul hβz hinner (abs_nonneg _)
      (mul_nonneg G.maxTransmissionRate_pos.le G.maxAggregateBound_nonneg)).trans_eq (by ring)
  have ht2 : |G.vaccineEfficacy k * nuSub t₁ k t * (ux - uy)| ≤ G.maxVaccineEfficacy * |x - y| := by
    rw [abs_mul, abs_mul, abs_of_pos (G.vaccineEfficacy_pos k), abs_of_nonneg hν.1]
    exact mul_le_mul ((mul_le_of_le_one_right (G.vaccineEfficacy_pos k).le hν.2).trans
      (G.vaccineEfficacy_le_max k)) hu_diff (abs_nonneg _) G.maxVaccineEfficacy_pos.le
  have ht3 : |G.socialCost k * (G.guideline k .S t - αx) ^ 2 -
      G.socialCost k * (G.guideline k .S t - αy) ^ 2| ≤
      (G.maxCostCoeff / cMin) * β * Z * |x - y| := by
    have hcMin := G.minCostCoeff_pos.ne'
    refine (social_sq_sub_le G k ht hαx hαy).trans ?_
    calc 2 * G.maxCostCoeff * |αx - αy|
      _ ≤ 2 * G.maxCostCoeff * ((β * Z / (2 * cMin)) * |x - y|) :=
          mul_le_mul_of_nonneg_left hα_diff (by linarith [G.maxCostCoeff_pos])
      _ = (G.maxCostCoeff / cMin) * β * Z * |x - y| := by field_simp [hcMin]
  rw [show backRHS G k t₁ z t x - backRHS G k t₁ z t y =
      G.transmissionRate k * z t * ((αx - αy) * (ux - uI) + αy * (ux - uy)) +
        G.vaccineEfficacy k * nuSub t₁ k t * (ux - uy) -
        (G.socialCost k * (G.guideline k .S t - αx) ^ 2 -
          G.socialCost k * (G.guideline k .S t - αy) ^ 2) by dsimp only [backRHS]; ring]
  have htr1 := abs_sub
    (G.transmissionRate k * z t * ((αx - αy) * (ux - uI) + αy * (ux - uy)) +
      G.vaccineEfficacy k * nuSub t₁ k t * (ux - uy))
    (G.socialCost k * (G.guideline k .S t - αx) ^ 2 -
      G.socialCost k * (G.guideline k .S t - αy) ^ 2)
  have htr2 := abs_add_le
    (G.transmissionRate k * z t * ((αx - αy) * (ux - uI) + αy * (ux - uy)))
    (G.vaccineEfficacy k * nuSub t₁ k t * (ux - uy))
  dsimp only [subFBODELipU]; linarith

/-- Sensitivity bound of `backRHS G k t₁ · t x` with respect to the aggregate `z`. -/
theorem backRHS_abs_sub_z {K : ℕ} (G : MultiPopSIR K) (k : Fin K) (t₁ : Fin K → ℝ)
    {z₁ z₂ : ℝ → ℝ} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) G.horizon)
    (hz₁ : z₁ t ∈ Set.Icc (0 : ℝ) G.maxAggregateBound) (x : ℝ) :
    |backRHS G k t₁ z₁ t x - backRHS G k t₁ z₂ t x| ≤ subFBODEPertU G * |z₁ t - z₂ t| := by
  set β := G.maxTransmissionRate; set Z := G.maxAggregateBound
  set U := subFBODEValueBound G; set cMin := G.minCostCoeff
  set α₁ := alphaOf G k z₁ t x; set α₂ := alphaOf G k z₂ t x
  set ux := clampU G x; set uI := subFBODEValI G k t
  have hα₁ := alphaOf_mem_Icc G k z₁ t x; have hα₂ := alphaOf_mem_Icc G k z₂ t x
  have hux := clampU_mem_Icc G x
  have hux_abs : |ux - uI| ≤ U :=
    abs_le.mpr ⟨by linarith [hux.1, subFBODEValI_le_valueBound G k ht],
      by linarith [hux.2, subFBODEValI_nonneg G k ht.2]⟩
  have hα_diff := alphaOf_abs_sub_z G k (z₁ := z₁) (z₂ := z₂) ht x
  have ht1 : |G.transmissionRate k * (ux - uI) * ((α₁ - α₂) * z₁ t + α₂ * (z₁ t - z₂ t))| ≤
      β * U * (Z * (β * U / (2 * cMin)) + 1) * |z₁ t - z₂ t| := by
    rw [abs_mul, abs_mul, abs_of_pos (G.transmissionRate_pos k)]
    have hpre := mul_le_mul (G.transmissionRate_le_max k) hux_abs
      (abs_nonneg _) G.maxTransmissionRate_pos.le
    have hmul1 : |α₁ - α₂| * |z₁ t| ≤ ((β * U / (2 * cMin)) * |z₁ t - z₂ t|) * Z :=
      mul_le_mul hα_diff (by rw [abs_of_nonneg hz₁.1]; exact hz₁.2) (abs_nonneg _)
        (mul_nonneg (div_nonneg (mul_nonneg G.maxTransmissionRate_pos.le
          (subFBODEValueBound_pos G).le) (by linarith [G.minCostCoeff_pos])) (abs_nonneg _))
    have hmul2 : |α₂| * |z₁ t - z₂ t| ≤ 1 * |z₁ t - z₂ t| :=
      mul_le_mul (by rw [abs_of_nonneg hα₂.1]; exact hα₂.2) le_rfl (abs_nonneg _) zero_le_one
    have hinner : |(α₁ - α₂) * z₁ t + α₂ * (z₁ t - z₂ t)| ≤
        (Z * (β * U / (2 * cMin)) + 1) * |z₁ t - z₂ t| :=
      ((abs_add_le _ _).trans (by rw [abs_mul, abs_mul])).trans
        ((add_le_add hmul1 hmul2).trans_eq (by ring))
    exact (mul_le_mul hpre hinner (abs_nonneg _)
      (mul_nonneg G.maxTransmissionRate_pos.le (subFBODEValueBound_pos G).le)).trans_eq (by ring)
  have ht2 : |G.socialCost k * (G.guideline k .S t - α₁) ^ 2 -
      G.socialCost k * (G.guideline k .S t - α₂) ^ 2| ≤
      (G.maxCostCoeff / cMin) * β * U * |z₁ t - z₂ t| := by
    have hcMin := G.minCostCoeff_pos.ne'
    refine (social_sq_sub_le G k ht hα₁ hα₂).trans ?_
    calc 2 * G.maxCostCoeff * |α₁ - α₂|
      _ ≤ 2 * G.maxCostCoeff * ((β * U / (2 * cMin)) * |z₁ t - z₂ t|) :=
          mul_le_mul_of_nonneg_left hα_diff (by linarith [G.maxCostCoeff_pos])
      _ = (G.maxCostCoeff / cMin) * β * U * |z₁ t - z₂ t| := by field_simp [hcMin]
  rw [show backRHS G k t₁ z₁ t x - backRHS G k t₁ z₂ t x =
      G.transmissionRate k * (ux - uI) * ((α₁ - α₂) * z₁ t + α₂ * (z₁ t - z₂ t)) -
        (G.socialCost k * (G.guideline k .S t - α₁) ^ 2 -
          G.socialCost k * (G.guideline k .S t - α₂) ^ 2) by dsimp only [backRHS]; ring]
  have htr := abs_sub
    (G.transmissionRate k * (ux - uI) * ((α₁ - α₂) * z₁ t + α₂ * (z₁ t - z₂ t)))
    (G.socialCost k * (G.guideline k .S t - α₁) ^ 2 -
      G.socialCost k * (G.guideline k .S t - α₂) ^ 2)
  dsimp only [subFBODEPertU]; linarith

/-- Sensitivity bound of `backRHS G k · z t x` with respect to the jump-time vector `t₁`. -/
theorem backRHS_abs_sub_t₁ {K : ℕ} (G : MultiPopSIR K) (k : Fin K) (t₁ t₂ : Fin K → ℝ)
    (z : ℝ → ℝ) (t x : ℝ) :
    |backRHS G k t₁ z t x - backRHS G k t₂ z t x| ≤
      (G.maxVaccineEfficacy * subFBODEValueBound G + G.maxCostCoeff) *
        |nuSub t₁ k t - nuSub t₂ k t| := by
  rw [show backRHS G k t₁ z t x - backRHS G k t₂ z t x =
      (G.vaccineEfficacy k * clampU G x - G.vaccineCost k) *
        (nuSub t₁ k t - nuSub t₂ k t) by dsimp only [backRHS]; ring, abs_mul]
  have hcx := clampU_mem_Icc G x
  have hκu : |G.vaccineEfficacy k * clampU G x| ≤ G.maxVaccineEfficacy * subFBODEValueBound G := by
    rw [abs_of_nonneg (mul_nonneg (G.vaccineEfficacy_pos k).le hcx.1)]
    exact mul_le_mul (G.vaccineEfficacy_le_max k) hcx.2 hcx.1 G.maxVaccineEfficacy_pos.le
  have hcν : |G.vaccineCost k| ≤ G.maxCostCoeff := by
    rw [abs_of_pos (G.vaccineCost_pos k)]; exact G.vaccineCost_le_maxCostCoeff k
  exact mul_le_mul_of_nonneg_right ((abs_sub _ _).trans (add_le_add hκu hcν)) (abs_nonneg _)

/-- `backRHS G k t₁ z` is $L^1$-Carathéodory-Lipschitz on `[0, G.horizon]`. -/
theorem isCaratheodoryLipschitzOn_backRHS {K : ℕ} (G : MultiPopSIR K) (k : Fin K)
    (t₁ : Fin K → ℝ) {z : ℝ → ℝ}
    (hz_meas : AEStronglyMeasurable z (volume.restrict (Set.Icc (0 : ℝ) G.horizon)))
    (hz_mem : ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, z t ∈ Set.Icc (0 : ℝ) G.maxAggregateBound) :
    ODE.IsCaratheodoryLipschitzOn (backRHS G k t₁ z) 0 G.horizon (fun _ ↦ subFBODELipU G) := by
  have hlam_m : AEStronglyMeasurable (G.guideline k .S)
      (volume.restrict (Set.Icc (0 : ℝ) G.horizon)) :=
    (G.guideline_continuousOn k .S).aestronglyMeasurable measurableSet_Icc
  have huI_m : AEStronglyMeasurable (subFBODEValI G k)
      (volume.restrict (Set.Icc (0 : ℝ) G.horizon)) :=
    (continuous_subFBODEValI G k).aestronglyMeasurable
  have hν_m : AEStronglyMeasurable (nuSub t₁ k)
      (volume.restrict (Set.Icc (0 : ℝ) G.horizon)) := (measurable_nuSub t₁ k).aestronglyMeasurable
  have hf_meas : ∀ x, AEStronglyMeasurable (fun t ↦ backRHS G k t₁ z t x)
      (volume.restrict (Set.Icc (0 : ℝ) G.horizon)) := fun x ↦ by
    have hα_m : AEStronglyMeasurable (fun t ↦ alphaOf G k z t x)
        (volume.restrict (Set.Icc (0 : ℝ) G.horizon)) :=
      lipschitzWith_one_clampUnit.continuous.comp_aestronglyMeasurable <|
        hlam_m.add (((hz_meas.const_mul (G.transmissionRate k)).mul
          (aestronglyMeasurable_const.sub huI_m)).mul_const (2 * G.socialCost k)⁻¹)
    exact (((((hα_m.const_mul (G.transmissionRate k)).mul hz_meas).mul
        (aestronglyMeasurable_const.sub huI_m)).add
        ((hν_m.const_mul (G.vaccineEfficacy k)).mul aestronglyMeasurable_const)).sub
        (((hlam_m.sub hα_m).pow 2).const_mul (G.socialCost k))).sub
        (hν_m.const_mul (G.vaccineCost k))
  refine ⟨G.horizon_pos.le, integrableOn_const (hs := measure_Icc_lt_top.ne),
    Eventually.of_forall fun _ ↦ subFBODELipU_nonneg G, hf_meas, ?_, ?_⟩
  · let C : ℝ := G.maxTransmissionRate * G.maxAggregateBound * subFBODEValueBound G +
      G.maxVaccineEfficacy * subFBODEValueBound G + G.maxCostCoeff + G.maxCostCoeff
    refine (integrableOn_const (C := C) (hs := measure_Icc_lt_top.ne)).mono' (hf_meas 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have hα0 := alphaOf_mem_Icc G k z t 0; have hc0 := clampU_mem_Icc G 0
    have hν := nuSub_mem_Icc t₁ k t; have hz := hz_mem t ht
    have hlam := G.guideline_mem_Ioc k .S t ht
    have h0_abs : |clampU G 0 - subFBODEValI G k t| ≤ subFBODEValueBound G :=
      abs_le.mpr ⟨by linarith [hc0.1, subFBODEValI_le_valueBound G k ht],
        by linarith [hc0.2, subFBODEValI_nonneg G k ht.2]⟩
    have hsq : (G.guideline k .S t - alphaOf G k z t 0) ^ 2 ≤ 1 := by
      have habs : |G.guideline k .S t - alphaOf G k z t 0| ≤ 1 :=
        abs_le.mpr ⟨by linarith [hlam.1, hα0.2], by linarith [hlam.2, hα0.1]⟩
      rw [← sq_abs]; nlinarith [abs_nonneg (G.guideline k .S t - alphaOf G k z t 0)]
    rw [Real.norm_eq_abs]; dsimp only [backRHS]
    have h1 : |G.transmissionRate k * alphaOf G k z t 0 * z t *
        (clampU G 0 - subFBODEValI G k t)| ≤
        G.maxTransmissionRate * G.maxAggregateBound * subFBODEValueBound G := by
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (G.transmissionRate_pos k),
        abs_of_nonneg hα0.1, abs_of_nonneg hz.1]
      exact mul_le_mul (mul_le_mul ((mul_le_of_le_one_right (G.transmissionRate_pos k).le
        hα0.2).trans (G.transmissionRate_le_max k)) hz.2 hz.1 G.maxTransmissionRate_pos.le)
        h0_abs (abs_nonneg _) (mul_nonneg G.maxTransmissionRate_pos.le G.maxAggregateBound_nonneg)
    have h2 : |G.vaccineEfficacy k * nuSub t₁ k t * clampU G 0| ≤
        G.maxVaccineEfficacy * subFBODEValueBound G := by
      rw [abs_mul, abs_mul, abs_of_pos (G.vaccineEfficacy_pos k), abs_of_nonneg hν.1,
        abs_of_nonneg hc0.1]
      exact mul_le_mul ((mul_le_of_le_one_right (G.vaccineEfficacy_pos k).le hν.2).trans
        (G.vaccineEfficacy_le_max k)) hc0.2 hc0.1 G.maxVaccineEfficacy_pos.le
    have h3 : |G.socialCost k * (G.guideline k .S t - alphaOf G k z t 0) ^ 2| ≤ G.maxCostCoeff := by
      rw [abs_mul, abs_of_pos (G.socialCost_pos k), abs_of_nonneg (sq_nonneg _)]
      exact (mul_le_of_le_one_right (G.socialCost_pos k).le hsq).trans
        (G.socialCost_le_maxCostCoeff k)
    have h4 : |G.vaccineCost k * nuSub t₁ k t| ≤ G.maxCostCoeff := by
      rw [abs_mul, abs_of_pos (G.vaccineCost_pos k), abs_of_nonneg hν.1]
      exact (mul_le_of_le_one_right (G.vaccineCost_pos k).le hν.2).trans
        (G.vaccineCost_le_maxCostCoeff k)
    have ht1 := abs_sub (G.transmissionRate k * alphaOf G k z t 0 * z t *
      (clampU G 0 - subFBODEValI G k t) + G.vaccineEfficacy k * nuSub t₁ k t * clampU G 0 -
      G.socialCost k * (G.guideline k .S t - alphaOf G k z t 0) ^ 2)
      (G.vaccineCost k * nuSub t₁ k t)
    have ht2 := abs_sub (G.transmissionRate k * alphaOf G k z t 0 * z t *
      (clampU G 0 - subFBODEValI G k t) + G.vaccineEfficacy k * nuSub t₁ k t * clampU G 0)
      (G.socialCost k * (G.guideline k .S t - alphaOf G k z t 0) ^ 2)
    have ht3 := abs_add_le (G.transmissionRate k * alphaOf G k z t 0 * z t *
      (clampU G 0 - subFBODEValI G k t)) (G.vaccineEfficacy k * nuSub t₁ k t * clampU G 0)
    dsimp only [C]; linarith
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht x y
    exact backRHS_lipschitz_x G k t₁ ht (hz_mem t ht) x y

/-- Nonnegativity of any continuous integral solution of the clamped backward `backRHS` ODE
with zero terminal value on `[0, G.horizon]`. -/
theorem backwardSol_backRHS_nonneg {K : ℕ} (G : MultiPopSIR K) (k : Fin K)
    (t₁ : Fin K → ℝ) {z : ℝ → ℝ}
    (hz_meas : AEStronglyMeasurable z (volume.restrict (Set.Icc (0 : ℝ) G.horizon)))
    (hz_mem : ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, z t ∈ Set.Icc (0 : ℝ) G.maxAggregateBound)
    {uS : ℝ → ℝ} (hu_cont : ContinuousOn uS (Set.Icc 0 G.horizon)) (huT : uS G.horizon = 0)
    (hu_eq : ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
      uS t = 0 - ∫ s in t..G.horizon, backRHS G k t₁ z s (uS s)) :
    ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, 0 ≤ uS t := by
  intro t ht; by_contra hlt; push Not at hlt
  let S₀ : Set ℝ := Set.Icc t G.horizon ∩ uS ⁻¹' {0}
  have hS₀_closed : IsClosed S₀ :=
    (hu_cont.mono (Set.Icc_subset_Icc_left ht.1)).preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_singleton
  have hS₀_bdd : BddBelow S₀ := ⟨t, fun _ hs ↦ hs.1.1⟩
  set τ : ℝ := sInf S₀
  have hτ_mem : τ ∈ S₀ := hS₀_closed.csInf_mem ⟨G.horizon, ⟨ht.2, le_rfl⟩, huT⟩ hS₀_bdd
  have htτ : t ≤ τ := hτ_mem.1.1; have hτT : τ ≤ G.horizon := hτ_mem.1.2
  have hneg : ∀ s ∈ Set.Ico t τ, uS s < 0 := fun s hs ↦ by_contra fun hge ↦ by
    obtain ⟨r, hr_mem, hr0⟩ := intermediate_value_Icc hs.1
      (hu_cont.mono (Set.Icc_subset_Icc ht.1 (hs.2.le.trans hτT))) ⟨hlt.le, not_lt.mp hge⟩
    have := csInf_le hS₀_bdd ⟨⟨hr_mem.1, hr_mem.2.trans (hs.2.le.trans hτT)⟩, hr0⟩
    linarith [hr_mem.2, hs.2]
  have hf_int := (isCaratheodoryLipschitzOn_backRHS G k t₁ hz_meas hz_mem).integrableOn_comp hu_cont
  have hf_ii : IntervalIntegrable (fun s ↦ backRHS G k t₁ z s (uS s)) volume t τ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le htτ).mpr
      (hf_int.mono_set (Set.Icc_subset_Icc ht.1 hτT))
  have hdiff_eq : uS τ - uS t = ∫ s in t..τ, backRHS G k t₁ z s (uS s) := by
    have h1 := hu_eq t ht; have h2 := hu_eq τ ⟨ht.1.trans htτ, hτT⟩
    have hsp := intervalIntegral.integral_add_adjacent_intervals hf_ii
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hτT).mpr
        (hf_int.mono_set (Set.Icc_subset_Icc (ht.1.trans htτ) le_rfl)))
    linarith
  have hint_nonpos : ∫ s in t..τ, backRHS G k t₁ z s (uS s) ≤ 0 := by
    rw [← intervalIntegral.integral_zero (a := t) (b := τ)]
    refine intervalIntegral.integral_mono_ae_restrict htτ hf_ii intervalIntegrable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hu_le : uS s ≤ 0 :=
      (lt_or_eq_of_le hs.2).elim (fun h ↦ (hneg s ⟨hs.1, h⟩).le) (fun h ↦ h ▸ hτ_mem.2.le)
    have hs_Icc : s ∈ Set.Icc (0 : ℝ) G.horizon := ⟨ht.1.trans hs.1, hs.2.trans hτT⟩
    dsimp only [backRHS]; rw [clampU_eq_zero_of_nonpos G hu_le, zero_sub, mul_zero, add_zero]
    have h1 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (mul_nonneg (G.transmissionRate_pos k).le
      (alphaOf_mem_Icc G k z s (uS s)).1) (hz_mem s hs_Icc).1)
      (neg_nonpos.mpr (subFBODEValI_nonneg G k hs_Icc.2))
    have h2 : 0 ≤ G.socialCost k * (G.guideline k .S s - alphaOf G k z s (uS s)) ^ 2 :=
      mul_nonneg (G.socialCost_pos k).le (sq_nonneg _)
    have h3 : 0 ≤ G.vaccineCost k * nuSub t₁ k s :=
      mul_nonneg (G.vaccineCost_pos k).le (nuSub_mem_Icc t₁ k s).1
    linarith
  have hτ0 : uS τ = 0 := hτ_mem.2
  linarith

/-- Upper bound `uS t ≤ subFBODEValueBound G` for any continuous integral solution of the clamped
backward `backRHS` ODE on `[0, G.horizon]`. -/
theorem backwardSol_backRHS_le {K : ℕ} (G : MultiPopSIR K) (k : Fin K)
    (t₁ : Fin K → ℝ) {z : ℝ → ℝ}
    (hz_meas : AEStronglyMeasurable z (volume.restrict (Set.Icc (0 : ℝ) G.horizon)))
    (hz_mem : ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, z t ∈ Set.Icc (0 : ℝ) G.maxAggregateBound)
    {uS : ℝ → ℝ} (hu_cont : ContinuousOn uS (Set.Icc 0 G.horizon))
    (hu_eq : ∀ t ∈ Set.Icc (0 : ℝ) G.horizon,
      uS t = 0 - ∫ s in t..G.horizon, backRHS G k t₁ z s (uS s)) :
    ∀ t ∈ Set.Icc (0 : ℝ) G.horizon, uS t ≤ subFBODEValueBound G := by
  intro t ht
  have hf_int := (isCaratheodoryLipschitzOn_backRHS G k t₁ hz_meas hz_mem).integrableOn_comp hu_cont
  have hf_ii : IntervalIntegrable (fun s ↦ -backRHS G k t₁ z s (uS s)) volume t G.horizon :=
    ((intervalIntegrable_iff_integrableOn_Icc_of_le ht.2).mpr
      (hf_int.mono_set (Set.Icc_subset_Icc_left ht.1))).neg
  let B : ℝ := G.maxCostCoeff +
    G.maxTransmissionRate * G.maxAggregateBound * G.maxCostCoeff * G.horizon
  have hu_neg : uS t = ∫ s in t..G.horizon, -backRHS G k t₁ z s (uS s) := by
    rw [intervalIntegral.integral_neg, ← zero_sub, ← hu_eq t ht]
  have hint_le : ∫ s in t..G.horizon, -backRHS G k t₁ z s (uS s) ≤ ∫ _ in t..G.horizon, B := by
    refine intervalIntegral.integral_mono_ae_restrict ht.2 hf_ii intervalIntegrable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
    have hs_Icc : s ∈ Set.Icc (0 : ℝ) G.horizon := ⟨ht.1.trans hs.1, hs.2⟩
    have hz := hz_mem s hs_Icc; have hlam := G.guideline_mem_Ioc k .S s hs_Icc
    have hν := nuSub_mem_Icc t₁ k s; have hcx := clampU_mem_Icc G (uS s)
    set b := G.transmissionRate k * z s * (subFBODEValI G k s - clampU G (uS s))
    have hquad := quad_clamp_le_guideline (a := G.socialCost k) (b := b)
      (lam := G.guideline k .S s) (G.socialCost_pos k) ⟨hlam.1.le, hlam.2⟩
    rw [show clampUnit (G.guideline k .S s - b / (2 * G.socialCost k)) =
      alphaOf G k z s (uS s) by dsimp only [alphaOf, b]; congr 1; ring] at hquad
    have h0 : 0 ≤ G.maxTransmissionRate * G.maxAggregateBound * G.maxCostCoeff * G.horizon := by
      have := G.maxTransmissionRate_pos.le; have := G.maxAggregateBound_nonneg
      have := G.maxCostCoeff_pos.le; have := G.horizon_pos.le; positivity
    have hquad_bound : b * G.guideline k .S s ≤
        G.maxTransmissionRate * G.maxAggregateBound * G.maxCostCoeff * G.horizon := by
      rcases le_total b 0 with hb0 | hb0
      · linarith [mul_nonpos_of_nonpos_of_nonneg hb0 hlam.1.le]
      · refine (mul_le_of_le_one_right hb0 hlam.2).trans ?_
        have hdiff_le : subFBODEValI G k s - clampU G (uS s) ≤ G.maxCostCoeff * G.horizon := by
          linarith [mul_le_mul_of_nonneg_right (G.infectionCost_le_maxCostCoeff k) G.horizon_pos.le,
            subFBODEValI_le G k hs_Icc, hcx.1]
        have hβz := mul_le_mul (G.transmissionRate_le_max k) hz.2 hz.1 G.maxTransmissionRate_pos.le
        rcases le_total (subFBODEValI G k s - clampU G (uS s)) 0 with hle | hge
        · linarith [mul_nonpos_of_nonneg_of_nonpos
            (mul_nonneg (G.transmissionRate_pos k).le hz.1) hle]
        · exact (mul_le_mul hβz hdiff_le hge
            (mul_nonneg G.maxTransmissionRate_pos.le G.maxAggregateBound_nonneg)).trans_eq (by ring)
    have hκν : 0 ≤ G.vaccineEfficacy k * nuSub t₁ k s * clampU G (uS s) :=
      mul_nonneg (mul_nonneg (G.vaccineEfficacy_pos k).le hν.1) hcx.1
    have hcν : G.vaccineCost k * nuSub t₁ k s ≤ G.maxCostCoeff :=
      (mul_le_of_le_one_right (G.vaccineCost_pos k).le hν.2).trans (G.vaccineCost_le_maxCostCoeff k)
    rw [show -backRHS G k t₁ z s (uS s) =
        (G.socialCost k * (G.guideline k .S s - alphaOf G k z s (uS s)) ^ 2 +
          b * alphaOf G k z s (uS s)) +
        G.vaccineCost k * nuSub t₁ k s - G.vaccineEfficacy k * nuSub t₁ k s * clampU G (uS s) by
      dsimp only [backRHS, b]; ring]
    dsimp only [B]; linarith
  have hconst : ∫ _ in t..G.horizon, B = (G.horizon - t) * B := by
    rw [intervalIntegral.integral_const, smul_eq_mul]
  have hB_nn : 0 ≤ B := by
    have := G.maxCostCoeff_pos.le; have := G.maxTransmissionRate_pos.le
    have := G.maxAggregateBound_nonneg; have := G.horizon_pos.le; dsimp only [B]; positivity
  calc uS t ≤ (G.horizon - t) * B := by linarith
    _ ≤ G.horizon * B := mul_le_mul_of_nonneg_right (sub_le_self _ ht.1) hB_nn
    _ = subFBODEValueBound G := rfl

/-- Mean-field aggregate `Z_t^k` induced by a continuous simplex flow `p ∈ SimplexFlowSpace G`. -/
@[expose] noncomputable def aggOfFlow {K : ℕ} (G : MultiPopSIR K)
    (p : SimplexFlowSpace G) (k : Fin K) (t : ℝ) : ℝ :=
  meanFieldAggregate G (fun l ↦ G.guideline l .I)
    (fun l s ↦ Set.IccExtend G.horizon_pos.le p.1 s l) t k

/-- Evaluation lemma for `aggOfFlow`. -/
theorem aggOfFlow_apply {K : ℕ} (G : MultiPopSIR K) (p : SimplexFlowSpace G) (k : Fin K) (t : ℝ) :
    aggOfFlow G p k t = meanFieldAggregate G (fun l ↦ G.guideline l .I)
      (fun l s ↦ Set.IccExtend G.horizon_pos.le p.1 s l) t k := rfl

/-- Continuity of `aggOfFlow G p k` on `[0, G.horizon]`. -/
theorem continuousOn_aggOfFlow {K : ℕ} (G : MultiPopSIR K)
    (p : SimplexFlowSpace G) (k : Fin K) :
    ContinuousOn (aggOfFlow G p k) (Set.Icc (0 : ℝ) G.horizon) := by
  change ContinuousOn (fun t ↦ ∑ l : Fin K, G.connectivity k l * G.guideline l .I t *
      Set.IccExtend G.horizon_pos.le p.1 t l .I * G.groupMass l) (Set.Icc (0 : ℝ) G.horizon)
  refine continuousOn_finsetSum _ fun l _ ↦ ?_
  have hp_cont : Continuous (fun s : ℝ ↦ Set.IccExtend G.horizon_pos.le p.1 s l .I) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := EpidemicState) .I).continuous.comp
      ((continuous_apply l).comp p.1.continuous.Icc_extend')
  exact ((continuousOn_const.mul (G.guideline_continuousOn l .I)).mul
    hp_cont.continuousOn).mul continuousOn_const

/-- Almost-everywhere strong measurability of `aggOfFlow G p k` on `[0, G.horizon]`. -/
theorem aesm_aggOfFlow {K : ℕ} (G : MultiPopSIR K) (p : SimplexFlowSpace G) (k : Fin K) :
    AEStronglyMeasurable (aggOfFlow G p k) (volume.restrict (Set.Icc (0 : ℝ) G.horizon)) :=
  (continuousOn_aggOfFlow G p k).aestronglyMeasurable measurableSet_Icc

/-- `aggOfFlow G p k t` lies in `[0, G.maxAggregateBound]` on `[0, G.horizon]`. -/
theorem aggOfFlow_mem_Icc {K : ℕ} (G : MultiPopSIR K) (p : SimplexFlowSpace G)
    (k : Fin K) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) G.horizon) :
    aggOfFlow G p k t ∈ Set.Icc (0 : ℝ) G.maxAggregateBound := by
  have hα : ∀ l, G.guideline l .I t ∈ Set.Icc (0 : ℝ) 1 := fun l ↦
    ⟨(G.guideline_mem_Ioc l .I t ht).1.le, (G.guideline_mem_Ioc l .I t ht).2⟩
  have hp : ∀ l, Set.IccExtend G.horizon_pos.le p.1 t l .I ∈ Set.Icc (0 : ℝ) 1 := fun l ↦ by
    rw [Set.IccExtend_of_mem G.horizon_pos.le p.1 ht]
    exact ⟨(p.2 ⟨t, ht⟩ l).1 .I, ODE.coord_le_of_mem_massSimplex (p.2 ⟨t, ht⟩ l) .I⟩
  exact ⟨meanFieldAggregate_nonneg G (fun l ↦ (hα l).1) (fun l ↦ (hp l).1) k,
    meanFieldAggregate_le_maxAggregateBound G hα hp k⟩

/-- Lipschitz dependence of `aggOfFlow G · k t` on `p ∈ SimplexFlowSpace G`. -/
theorem aggOfFlow_abs_sub_le {K : ℕ} (G : MultiPopSIR K)
    (p₁ p₂ : SimplexFlowSpace G) (k : Fin K) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) G.horizon) :
    |aggOfFlow G p₁ k t - aggOfFlow G p₂ k t| ≤ G.maxAggregateBound * dist p₁ p₂ := by
  have hsub : aggOfFlow G p₁ k t - aggOfFlow G p₂ k t =
      ∑ l : Fin K, G.connectivity k l * G.guideline l .I t *
        (Set.IccExtend G.horizon_pos.le p₁.1 t l .I -
          Set.IccExtend G.horizon_pos.le p₂.1 t l .I) * G.groupMass l := by
    change (∑ l : Fin K, G.connectivity k l * G.guideline l .I t *
        Set.IccExtend G.horizon_pos.le p₁.1 t l .I * G.groupMass l) -
      (∑ l : Fin K, G.connectivity k l * G.guideline l .I t *
        Set.IccExtend G.horizon_pos.le p₂.1 t l .I * G.groupMass l) = _
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hsub]
  calc |∑ l : Fin K, _| ≤ ∑ l : Fin K, |G.connectivity k l * G.guideline l .I t *
          (Set.IccExtend G.horizon_pos.le p₁.1 t l .I -
            Set.IccExtend G.horizon_pos.le p₂.1 t l .I) * G.groupMass l| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l : Fin K, G.connectivity k l * dist p₁ p₂ * G.groupMass l := by
        refine Finset.sum_le_sum fun l _ ↦ ?_
        have hlam := G.guideline_mem_Ioc l .I t ht
        have hcoord : |Set.IccExtend G.horizon_pos.le p₁.1 t l .I -
            Set.IccExtend G.horizon_pos.le p₂.1 t l .I| ≤ dist p₁ p₂ := by
          rw [Set.IccExtend_of_mem G.horizon_pos.le p₁.1 ht,
            Set.IccExtend_of_mem G.horizon_pos.le p₂.1 ht]
          have h1 : |((p₁.1 ⟨t, ht⟩ l - p₂.1 ⟨t, ht⟩ l) : EuclideanSpace ℝ EpidemicState) .I| ≤
              ‖p₁.1 ⟨t, ht⟩ l - p₂.1 ⟨t, ht⟩ l‖ := by
            simpa only [Real.norm_eq_abs] using
              PiLp.norm_apply_le (p₁.1 ⟨t, ht⟩ l - p₂.1 ⟨t, ht⟩ l) .I
          have h2 : ‖p₁.1 ⟨t, ht⟩ l - p₂.1 ⟨t, ht⟩ l‖ ≤ ‖p₁.1 ⟨t, ht⟩ - p₂.1 ⟨t, ht⟩‖ :=
            norm_le_pi_norm (p₁.1 ⟨t, ht⟩ - p₂.1 ⟨t, ht⟩) l
          exact h1.trans (h2.trans (by
            rw [← dist_eq_norm]
            exact ContinuousMap.dist_apply_le_dist (f := p₁.1) (g := p₂.1) ⟨t, ht⟩))
        rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (G.connectivity_mem_Icc k l).1,
          abs_of_pos hlam.1, abs_of_pos (G.groupMass_pos l)]
        exact mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_of_le_one_right
          (G.connectivity_mem_Icc k l).1 hlam.2) hcoord (abs_nonneg _)
          (G.connectivity_mem_Icc k l).1) (G.groupMass_pos l).le
    _ = (∑ l : Fin K, G.connectivity k l * G.groupMass l) * dist p₁ p₂ := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun l _ ↦ by ring
    _ ≤ G.maxAggregateBound * dist p₁ p₂ :=
        mul_le_mul_of_nonneg_right (G.sum_connectivity_mul_le_maxAggregateBound k) dist_nonneg

end SimplexAndPrimitives


end Papers.arxiv_2604_22946
